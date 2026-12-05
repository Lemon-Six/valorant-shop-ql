#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
无畏契约（国服）每日商店 —— 青龙面板版
cron: 5 9 * * *
new Env('无畏契约每日商店')

移植自 https://github.com/milinluo/valorant-shop-fetcher （MIT）
原项目是「本机扫码 + 本地 HTTP 服务 + 网页」的 Windows 小工具。
这里只保留它的核心链路，去掉本地服务、网页和全部 Windows 专用代码：
    QQ 扫码授权 -> 换取 userId/tid -> POST 商店接口 -> 输出/推送今日 4 个皮肤

环境变量（青龙 -> 环境变量）
    WS_AUTH          凭证，格式 userId|tid（也认 userId,tid）
                     多账号换行分隔；可加备注：备注@userId|tid
                     例：主号@123456789|AbCdEfGh...
    WS_FORCE_LOGIN   设为 1 则忽略已有凭证强制重新扫码，结果写回 auth.json
    WS_AUTO_RELOGIN  默认开启；凭证失效时自动发二维码。设 0 则只发提示文字
    WS_STORE_HISTORY 设为 0 则不写 shop_history.json
    QYWX_KEY         企业微信群机器人 key（支持 base64 图片直传）
    WECHAT_CORP_ID   企业微信应用：企业 ID    ┐
    WECHAT_APP_SECRET  企业微信应用：应用 Secret ├ 四项齐全即可发图片
    WECHAT_AGENT_ID    企业微信应用：AgentId   │ （需先上传临时素材）
    WECHAT_TO_USER     企业微信应用：接收人     ┘ 默认 @all
    PUSH_PLUS_TOKEN  PushPlus token
    TG_BOT_TOKEN / TG_CHAT_ID   Telegram（支持推送二维码图片）
    WEBHOOK_URL      通用 JSON webhook，POST {"title":..,"content":..}

首次使用
    不填 WS_AUTH，先手动跑一次任务：日志里会给出 qr_login.png 的路径
    （青龙「文件管理」里能看到这个文件），手机 QQ 扫码后凭证自动写入同目录
    auth.json，之后的定时任务就不用再管。凭证失效时按同样方式再来一次。

注意
    本脚本只读取你自己账号的每日商店，不修改任何游戏数据。凭证等于登录态，
    请勿分享 auth.json。频繁调用接口有被风控的可能，建议一天一次。
"""

import base64
import hashlib
import io
import ipaddress
import json
import os
import random
import re
import socket
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from http.cookies import SimpleCookie
from pathlib import Path

# ---------------------------------------------------------------- 常量

HERE = Path(__file__).resolve().parent
AUTH_FILE = HERE / "auth.json"
QR_FILE = HERE / "qr_login.png"
HISTORY_FILE = HERE / "shop_history.json"

LOGIN_URL_TEMPLATE = (
    "https://xui.ptlogin2.qq.com/cgi-bin/xlogin?pt_enable_pwd=1&appid=716027609"
    "&pt_3rd_aid=102061775&daid=381&pt_skey_valid=0&style=35&force_qr=1&autorefresh=1"
    "&s_url=http%3A%2F%2Fconnect.qq.com&refer_cgi=m_authorize&ucheck=1&fall_to_wv=1"
    "&status_os=12&redirect_uri=auth%3A%2F%2Ftauth.qq.com%2F&client_id=102061775"
    "&pf=openmobile_android&response_type=token&scope=all&sdkp=a&sdkv=3.5.17.lite"
    "&sign=a6479455d3e49b597350f13f776a6288&status_machine=MjMxMTdSSzY2Qw%3D%3D"
    "&switch=1&time=1763280194&show_download_ui=true&h5sig=trobryxo8IPM0GaSQH12mowKG"
    "-CY65brFzkK7_-9EW4&loginty=6"
)
PTQR_SHOW_URL = "https://xui.ptlogin2.qq.com/ssl/ptqrshow"
PTQR_LOGIN_URL = "https://xui.ptlogin2.qq.com/ssl/ptqrlogin"
OPENMOBILE_REDIRECT_URL = "https://openmobile.qq.com/oauth2.0/m_get_redirect_url"
LOGIN_BY_QQ_URL = "https://app.mval.qq.com/go/auth/login_by_qq?source_game_zone=agame&game_zone=agame"
STORE_API_URL = "https://app.mval.qq.com/go/mlol_store/agame/user_store"

PTQR_AID = "716027609"
PTQR_DAID = "381"
PTQR_THIRD_AID = "102061775"

UA_GAME = (
    "Mozilla/5.0 (Linux; Android 12; 23117RK66C Build/V417IR; wv) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 "
    "Chrome/101.0.4951.61 Mobile Safari/537.36 tencent_game_emulator"
)
UA_MVAL = (
    "mval/2.4.0.10053 Channel/10068 Manufacturer/Redmi  Mozilla/5.0 (Linux; Android 12; "
    "23117RK66C Build/V417IR; wv) AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 "
    "Chrome/101.0.4951.61 Mobile Safari/537.36"
)


def log(msg):
    print(time.strftime("[%H:%M:%S] ") + str(msg), flush=True)


def env(name, default=""):
    return (os.environ.get(name) or default).strip()


# ---------------------------------------------------------------- URL 校验

def assert_safe_url(url):
    """只允许 http/https，且拒绝 localhost、环回、私有、保留地址。

    用于校验来自环境变量的 webhook 地址，避免把凭证/通知内容发到内网。
    硬编码的腾讯接口不经过这里。
    """
    parsed = urllib.parse.urlparse(url or "")
    if parsed.scheme not in ("http", "https"):
        raise ValueError("仅支持 http/https: %s" % url)
    host = parsed.hostname or ""
    if not host:
        raise ValueError("URL 缺少主机名: %s" % url)
    if host.lower() in ("localhost", "localhost.localdomain", "ip6-localhost"):
        raise ValueError("拒绝访问本机地址: %s" % host)
    try:
        infos = socket.getaddrinfo(host, None)
    except OSError as exc:
        raise ValueError("域名解析失败 %s: %s" % (host, exc))
    for info in infos:
        addr = info[4][0].split("%")[0]
        try:
            ip = ipaddress.ip_address(addr)
        except ValueError:
            continue
        if (ip.is_private or ip.is_loopback or ip.is_reserved
                or ip.is_link_local or ip.is_multicast or ip.is_unspecified):
            raise ValueError("拒绝访问内网/保留地址 %s -> %s" % (host, addr))


# ---------------------------------------------------------------- 图片卡片

# 青龙容器里通常没有中文字体，找不到就只能退回纯文字推送。
FONT_CANDIDATES = [
    "/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc",
    "/usr/share/fonts/truetype/wqy/wqy-microhei.ttc",
    "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/opentype/noto/NotoSansCJKsc-Regular.otf",
    "/usr/share/fonts/truetype/droid/DroidSansFallbackFull.ttf",
    "/usr/share/fonts/truetype/arphic/uming.ttc",
    "C:/Windows/Fonts/msyh.ttc",
    "C:/Windows/Fonts/simhei.ttf",
    "/System/Library/Fonts/PingFang.ttc",
]

_FONT_PATH = None
_FONT_TRIED = False


def find_cjk_font():
    """找一个能渲染中文的字体，找不到返回 None。"""
    global _FONT_PATH, _FONT_TRIED
    if _FONT_TRIED:
        return _FONT_PATH
    _FONT_TRIED = True

    override = env("WS_FONT_PATH")
    candidates = ([override] if override else []) + FONT_CANDIDATES
    for path in candidates:
        if path and os.path.exists(path):
            _FONT_PATH = path
            log("图片卡片字体: %s" % path)
            return _FONT_PATH

    import glob
    for pattern in ("/usr/share/fonts/**/*.ttc", "/usr/share/fonts/**/*.otf",
                    "/usr/share/fonts/**/*.ttf"):
        for path in glob.glob(pattern, recursive=True):
            name = os.path.basename(path).lower()
            if any(k in name for k in ("cjk", "wqy", "noto", "droid",
                                       "han", "hei", "song", "yahei")):
                _FONT_PATH = path
                log("图片卡片字体(自动发现): %s" % path)
                return _FONT_PATH

    log("未找到中文字体，图片卡片将退化为文字推送；"
        "可设置 WS_FONT_PATH 指向一个 .ttf/.ttc，或安装 fonts-wqy-zenhei")
    return None


def _load_font(size):
    from PIL import ImageFont
    path = find_cjk_font()
    if path:
        try:
            return ImageFont.truetype(path, size)
        except Exception as exc:
            log("字体加载失败(%s)，改用默认字体: %s" % (path, exc))
    return ImageFont.load_default()


def _download_image(url, timeout=15):
    """下载皮肤图。只允许 https 的腾讯图床域名。"""
    if not url:
        return None
    try:
        parsed = urllib.parse.urlparse(url)
        if parsed.scheme not in ("http", "https"):
            return None
        host = (parsed.hostname or "").lower()
        allowed = ("game.gtimg.cn", "ossweb-img.qq.com", "imgcache.qq.com",
                   "shp.qpic.cn", "thirdqq.qlogo.cn")
        if not any(host == h or host.endswith("." + h) for h in allowed):
            log("跳过非白名单图床: %s" % host)
            return None
        req = urllib.request.Request(url, headers={"User-Agent": UA_MVAL})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = resp.read(4 * 1024 * 1024)
        return data or None
    except Exception as exc:
        log("皮肤图下载失败: %s" % exc)
        return None


def _prepare_pic(url, target_w):
    """下载并按宽度等比缩放，返回 RGBA 图或 None。"""
    raw = _download_image(url)
    if not raw:
        return None
    try:
        from PIL import Image
        img = Image.open(io.BytesIO(raw))
        img.load()
        if img.mode not in ("RGBA", "RGB"):
            img = img.convert("RGBA")
        elif img.mode == "RGB":
            img = img.convert("RGBA")
        if img.width <= 0:
            return None
        ratio = target_w / float(img.width)
        return img.resize((target_w, max(1, int(img.height * ratio))),
                          Image.LANCZOS)
    except Exception as exc:
        log("皮肤图处理失败: %s" % exc)
        return None


def build_shop_card(date, results):
    """把当日商店渲染成一张 PNG（含皮肤原画与价格）。

    没有 PIL 或中文字体时返回 None，由调用方退回文字推送。
    """
    try:
        from PIL import Image, ImageDraw
    except ImportError:
        log("未安装 Pillow，跳过图片卡片（青龙可装依赖 Pillow）")
        return None

    if not find_cjk_font():
        return None

    W = 720
    PAD = 40
    PIC_W = 520
    TITLE_H = 96

    # 先抓图，拿到每件商品的实际高度后再算总高
    entries = []
    for item in results:
        if item.get("error"):
            entries.append({"kind": "error", "name": item["name"],
                            "msg": item["error"]})
            continue
        for idx, skin in enumerate(item.get("skins") or [], 1):
            entries.append({"kind": "skin", "idx": idx, "name": item["name"],
                            "skin": skin,
                            "pic": _prepare_pic(skin.get("pic"), PIC_W)})

    if not entries:
        return None

    def entry_height(e):
        if e["kind"] == "error":
            return 56
        h = 92                      # 序号+名称行 + 价格行
        if e["pic"] is not None:
            h += e["pic"].height + 14
        return h + 22

    H = TITLE_H + sum(entry_height(e) for e in entries) + 56
    img = Image.new("RGB", (W, H), "#f2f2f2")
    draw = ImageDraw.Draw(img)

    f_head = _load_font(32)
    f_name = _load_font(30)
    f_price = _load_font(20)
    f_note = _load_font(17)
    f_err = _load_font(22)

    draw.text((PAD, 28), "无畏契约国服每日商店 · %s" % date,
              font=f_head, fill="#1a1a1a")

    y = TITLE_H
    for e in entries:
        if e["kind"] == "error":
            draw.text((PAD, y + 8), "%s：%s" % (e["name"], e["msg"]),
                      font=f_err, fill="#c0392b")
            y += 56
            continue

        label = "%d. %s" % (e["idx"], e["skin"]["name"])
        draw.text((PAD, y), label, font=f_name, fill="#1a1a1a")
        y += 46

        price = e["skin"].get("price") or ""
        if price:
            draw.text((PAD, y), "¥%s" % price, font=f_price, fill="#666666")
        y += 46

        if e["pic"] is not None:
            img.paste(e["pic"], (PAD, y), e["pic"])
            y += e["pic"].height + 14
        y += 22

    # 页脚：说明文字
    draw.text((PAD, H - 40),
              "价格按掌上无畏契约接口原样展示，以游戏内商店为准；图片加载失败不影响文字",
              font=f_note, fill="#999999")

    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return buf.getvalue()


def send_qywx_image(raw):
    """企业微信机器人图片消息。返回 True 表示发送成功。"""
    key = env("QYWX_KEY")
    if not key or not raw:
        return False
    try:
        # 企微协议强制要求 md5 字段，换成 sha256 会被服务端拒收。
        # 这里仅用于协议校验，不承担安全职责。
        _, body = _post_json(
            "https://qyapi.weixin.qq.com/cgi-bin/webhook/send?key=" + key,
            {"msgtype": "image", "image": {
                "base64": base64.b64encode(raw).decode(),
                "md5": hashlib.md5(raw).hexdigest()}})
        # 企微出错时 HTTP 仍是 200，必须看 errcode，否则会把失败当成成功。
        try:
            payload = json.loads(body.decode("utf-8", errors="ignore"))
        except Exception:
            payload = {}
        errcode = payload.get("errcode")
        if errcode not in (0, None):
            log("图片推送企业微信失败: errcode=%s %s"
                % (errcode, payload.get("errmsg", "")))
            return False
        log("图片已推送到企业微信")
        return True
    except Exception as exc:
        log("图片推送企业微信失败: %s" % exc)
        return False


# ------------------------------------------------- 企业微信「应用」发图
# 面板上若已有 WECHAT_CORP_ID / APP_SECRET / AGENT_ID / TO_USER，就走应用消息。
# 应用不能像群机器人那样 base64 直传，必须先上传临时素材换 media_id。

WECOM_API = "https://qyapi.weixin.qq.com"


def _wecom_checked(path_with_query):
    """只允许访问企微官方 API 域名，防止凭证被发到别处。"""
    url = WECOM_API + path_with_query
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme != "https" or parsed.hostname != "qyapi.weixin.qq.com":
        raise ValueError("拒绝非企微官方地址: %s" % url)
    return url


def wecom_app_config():
    """读应用配置，四项齐了才返回 dict。"""
    corp = env("WECHAT_CORP_ID") or env("QYWX_APP_CORP_ID")
    secret = env("WECHAT_APP_SECRET") or env("QYWX_APP_SECRET")
    agent = env("WECHAT_AGENT_ID") or env("QYWX_APP_AGENT_ID")
    touser = env("WECHAT_TO_USER") or env("QYWX_APP_TO_USER") or "@all"
    if not (corp and secret and agent):
        return None
    return {"corp": corp, "secret": secret, "agent": agent, "touser": touser}


def _wecom_token(cfg):
    url = _wecom_checked("/cgi-bin/gettoken?" + urllib.parse.urlencode(
        {"corpid": cfg["corp"], "corpsecret": cfg["secret"]}))
    with urllib.request.urlopen(url, timeout=20) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="ignore"))
    if data.get("errcode") not in (0, None) or not data.get("access_token"):
        raise RuntimeError("获取 access_token 失败: errcode=%s %s"
                           % (data.get("errcode"), data.get("errmsg", "")))
    return data["access_token"]


def _wecom_upload_image(token, raw):
    """上传临时图片素材，返回 media_id。"""
    boundary = "----ql" + uuid.uuid4().hex
    body = b"".join([
        ("--%s\r\nContent-Disposition: form-data; name=\"media\"; "
         "filename=\"card.png\"; filelength=%d\r\n"
         "Content-Type: image/png\r\n\r\n" % (boundary, len(raw))).encode(),
        raw, b"\r\n", ("--%s--\r\n" % boundary).encode(),
    ])
    url = _wecom_checked("/cgi-bin/media/upload?access_token=%s&type=image"
                         % urllib.parse.quote(token))
    req = urllib.request.Request(
        url, data=body,
        headers={"Content-Type": "multipart/form-data; boundary=" + boundary})
    with urllib.request.urlopen(req, timeout=30) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="ignore"))
    if data.get("errcode") not in (0, None) or not data.get("media_id"):
        raise RuntimeError("上传素材失败: errcode=%s %s"
                           % (data.get("errcode"), data.get("errmsg", "")))
    return data["media_id"]


def send_wecom_app_image(raw):
    """通过企业微信应用发图片。返回 True 表示成功。"""
    cfg = wecom_app_config()
    if not cfg or not raw:
        return False
    try:
        token = _wecom_token(cfg)
        media_id = _wecom_upload_image(token, raw)
        payload = {"touser": cfg["touser"], "msgtype": "image",
                   "agentid": int(cfg["agent"]),
                   "image": {"media_id": media_id}, "safe": 0}
        url = _wecom_checked("/cgi-bin/message/send?access_token="
                             + urllib.parse.quote(token))
        req = urllib.request.Request(
            url, data=json.dumps(payload).encode(),
            headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            res = json.loads(resp.read().decode("utf-8", errors="ignore"))
        if res.get("errcode") not in (0, None):
            log("应用图片推送失败: errcode=%s %s (invaliduser=%s)"
                % (res.get("errcode"), res.get("errmsg", ""),
                   res.get("invaliduser", "")))
            return False
        log("图片已推送到企业微信（应用消息）")
        return True
    except Exception as exc:
        log("应用图片推送失败: %s" % exc)
        return False


def send_wecom_app_text(title, content):
    """应用发文字，作为图片失败时的兜底。"""
    cfg = wecom_app_config()
    if not cfg:
        return False
    try:
        token = _wecom_token(cfg)
        payload = {"touser": cfg["touser"], "msgtype": "text",
                   "agentid": int(cfg["agent"]),
                   "text": {"content": title + "\n" + content}, "safe": 0}
        url = _wecom_checked("/cgi-bin/message/send?access_token="
                             + urllib.parse.quote(token))
        req = urllib.request.Request(
            url, data=json.dumps(payload).encode(),
            headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            res = json.loads(resp.read().decode("utf-8", errors="ignore"))
        if res.get("errcode") not in (0, None):
            log("应用文字推送失败: errcode=%s %s"
                % (res.get("errcode"), res.get("errmsg", "")))
            return False
        log("通知已发送（企业微信应用）")
        return True
    except Exception as exc:
        log("应用文字推送失败: %s" % exc)
        return False


def send_image_any(raw):
    """群机器人优先（base64 直传最省事），没有就退回应用消息。"""
    if env("QYWX_KEY"):
        return send_qywx_image(raw)
    return send_wecom_app_image(raw)


# ---------------------------------------------------------------- 通知

def _post_json(url, obj, timeout=20):
    body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(
        url, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.status, resp.read()


def notify(title, content):
    """多通道通知。优先用青龙自带的 notify.py，没有就按环境变量直连。"""
    try:
        from notify import send as ql_send  # 青龙内置，存在就用
        ql_send(title, content)
        log("通知已发送（青龙内置渠道）")
        return
    except Exception:
        pass

    sent = False
    qywx = env("QYWX_KEY")
    if qywx:
        try:
            _, body = _post_json(
                "https://qyapi.weixin.qq.com/cgi-bin/webhook/send?key=" + qywx,
                {"msgtype": "text", "text": {"content": title + "\n" + content}})
            payload = json.loads(body.decode("utf-8", errors="ignore"))
            if payload.get("errcode") in (0, None):
                log("通知已发送（企业微信）")
                sent = True
            else:
                log("企业微信通知失败: errcode=%s %s"
                    % (payload.get("errcode"), payload.get("errmsg", "")))
        except Exception as exc:
            log("企业微信通知失败: %s" % exc)

    ppl = env("PUSH_PLUS_TOKEN")
    if ppl:
        try:
            _post_json("https://www.pushplus.plus/send",
                       {"token": ppl, "title": title, "content": content})
            log("通知已发送（PushPlus）")
            sent = True
        except Exception as exc:
            log("PushPlus 通知失败: %s" % exc)

    tg_token, tg_chat = env("TG_BOT_TOKEN"), env("TG_CHAT_ID")
    if tg_token and tg_chat:
        try:
            _post_json("https://api.telegram.org/bot%s/sendMessage" % tg_token,
                       {"chat_id": tg_chat, "text": title + "\n" + content})
            log("通知已发送（Telegram）")
            sent = True
        except Exception as exc:
            log("Telegram 通知失败: %s" % exc)

    hook = env("WEBHOOK_URL")
    if hook:
        try:
            assert_safe_url(hook)
            _post_json(hook, {"title": title, "content": content})
            log("通知已发送（Webhook）")
            sent = True
        except Exception as exc:
            log("Webhook 通知失败: %s" % exc)

    if not sent:
        log("未配置通知渠道，结果仅输出到日志")


def notify_qr_image(path):
    """把二维码图片推给用户，省得去文件管理里翻。失败只记日志。"""
    if not path.exists():
        return
    raw = path.read_bytes()

    if send_image_any(raw):
        return

    tg_token, tg_chat = env("TG_BOT_TOKEN"), env("TG_CHAT_ID")
    if tg_token and tg_chat:
        try:
            boundary = "----ql" + uuid.uuid4().hex
            body = b"".join([
                ("--%s\r\nContent-Disposition: form-data; name=\"chat_id\"\r\n\r\n%s\r\n"
                 % (boundary, tg_chat)).encode("utf-8"),
                ("--%s\r\nContent-Disposition: form-data; name=\"photo\"; "
                 "filename=\"qr.png\"\r\nContent-Type: image/png\r\n\r\n" % boundary
                 ).encode("utf-8"),
                raw, b"\r\n", ("--%s--\r\n" % boundary).encode("utf-8"),
            ])
            req = urllib.request.Request(
                "https://api.telegram.org/bot%s/sendPhoto" % tg_token, data=body,
                headers={"Content-Type":
                         "multipart/form-data; boundary=" + boundary})
            urllib.request.urlopen(req, timeout=30).read()
            log("二维码已推送到 Telegram")
            return
        except Exception as exc:
            log("二维码推送 Telegram 失败: %s" % exc)

    log("二维码未推送，请到青龙「文件管理」下载: %s" % path)


# ---------------------------------------------------------------- HTTP

class Http:
    """带 cookie 罐的极简客户端，登录链路需要保持会话。"""

    def __init__(self):
        self.cookies = {}

    def _fill_cookies(self, headers):
        if self.cookies:
            headers["Cookie"] = "; ".join(
                "%s=%s" % (k, v) for k, v in self.cookies.items())

    def update_cookies(self, resp_headers):
        for name, value in resp_headers.items():
            if name.lower() == "set-cookie":
                for key, morsel in SimpleCookie(value).items():
                    self.cookies[key] = morsel.value

    def request(self, url, params=None, headers=None, data=None, timeout=20):
        full = url
        if params:
            full = url + ("&" if "?" in url else "?") + urllib.parse.urlencode(params)
        headers = dict(headers or {})
        headers.setdefault("User-Agent", UA_GAME)
        self._fill_cookies(headers)
        body = None
        if data is not None:
            body = json.dumps(data).encode("utf-8")
            headers.setdefault("Content-Type", "application/json")
        req = urllib.request.Request(full, data=body, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                self.update_cookies(resp.headers)
                return resp.status, resp.read()
        except urllib.error.HTTPError as exc:
            self.update_cookies(exc.headers)
            return exc.code, exc.read()


# ---------------------------------------------------------------- QQ 扫码登录

def _calc_ptqrtoken(qrsig):
    token = 0
    for ch in qrsig:
        token += (token << 5) + ord(ch)
    return token & 2147483647


def _parse_ptui_callback(text):
    m = re.search(r"ptuiCB\('([^']*)','([^']*)','([^']*)','([^']*)','([^']*)'", text)
    if not m:
        return None
    return {
        "code": m.group(1),
        "redirect_url": m.group(3).replace("\\/", "/").replace("\\x26", "&"),
        "message": m.group(5),
    }


def _extract_login_data(success_url):
    """从回调 URL 里提取 openid/access_token，处理多层嵌套跳转。"""
    merged = {}

    def normalize(u):
        return (u or "").replace("\\/", "/").replace("\\x26", "&").strip()

    def parse_part(raw):
        part = raw.replace("#&", "&").lstrip("&")
        for k, v in urllib.parse.parse_qs(part, keep_blank_values=True).items():
            if v and k not in merged:
                merged[k] = v[0]

    nested_keys = {"u1", "url", "jump_url", "redirect_uri", "redirect_url",
                   "target_url", "s_url", "f_url", "qtarget", "jump", "ru"}
    queue = [normalize(success_url)]
    visited = set()
    while queue:
        candidate = queue.pop(0)
        if not candidate or candidate in visited:
            continue
        visited.add(candidate)
        decoded = candidate
        for _ in range(3):
            nxt = urllib.parse.unquote(decoded)
            if nxt == decoded:
                break
            decoded = nxt
        parsed = urllib.parse.urlparse(decoded)
        for raw in (parsed.query, parsed.fragment):
            parse_part(raw)
        if not merged and ("openid=" in decoded or "access_token=" in decoded):
            parse_part(decoded)
        for nk in nested_keys:
            nv = merged.get(nk, "")
            if nv and nv not in visited:
                queue.append(normalize(nv))
    return {
        "openid": merged.get("openid", ""),
        "appid": merged.get("appid", ""),
        "access_token": merged.get("access_token", ""),
        "pay_token": merged.get("pay_token", ""),
        "key": merged.get("key", ""),
        "redirect_uri_key": merged.get("redirect_uri_key", ""),
    }


def _extract_auth_url(text):
    m = re.search(r"(auth://tauth\.qq\.com/[^\s\"'<>]+)", text or "")
    if m:
        return m.group(1)
    m2 = re.search(r"_Callback\s*\(\s*(\{.*?\})\s*\)\s*;?", text or "", re.DOTALL)
    if m2:
        try:
            payload = json.loads(m2.group(1))
            u = str(payload.get("url", "") or "")
            if u.startswith("auth://"):
                return u
        except Exception:
            pass
    return ""


def _build_pt_openlogin_data(query_map):
    tid = str(int(time.time()))
    auth_time = str(int(time.time() * 1000))
    items = [
        ("which", ""), ("refer_cgi", query_map.get("refer_cgi", ["m_authorize"])[0]),
        ("response_type", query_map.get("response_type", ["token"])[0]),
        ("client_id", query_map.get("client_id", [PTQR_THIRD_AID])[0]),
        ("state", ""), ("display", ""), ("openapi", "1011"),
        ("switch", query_map.get("switch", ["1"])[0]), ("src", "1"),
        ("sdkv", query_map.get("sdkv", ["3.5.17.lite"])[0]),
        ("sdkp", query_map.get("sdkp", ["a"])[0]),
        ("tid", tid), ("pf", query_map.get("pf", ["openmobile_android"])[0]),
        ("need_pay", "0"), ("browser", "0"), ("browser_error", ""), ("serial", ""),
        ("token_key", ""),
        ("redirect_uri", query_map.get("redirect_uri", ["auth://tauth.qq.com/"])[0]),
        ("sign", query_map.get("sign", [""])[0]), ("time", query_map.get("time", [""])[0]),
        ("status_version", ""), ("status_os", query_map.get("status_os", ["12"])[0]),
        ("status_machine", query_map.get("status_machine", [""])[0]), ("page_type", "1"),
        ("has_auth", "1"), ("update_auth", "1"), ("auth_time", auth_time),
        ("loginfrom", ""), ("h5sig", query_map.get("h5sig", [""])[0]),
        ("loginty", query_map.get("loginty", ["6"])[0]),
    ]
    return urllib.parse.urlencode(items)


def qq_login(timeout_sec=300):
    """扫码登录，返回 {userId, tid, openid}。二维码落到 qr_login.png 并尽量推送。

    默认给 5 分钟：企微消息推到手机后，用户往往过一会儿才点开。
    """
    http = Http()
    login_url = LOGIN_URL_TEMPLATE
    headers = {
        "Accept": ("text/html,application/xhtml+xml,application/xml;q=0.9,"
                   "image/avif,image/webp,*/*;q=0.8"),
        "Accept-Language": "zh-CN,zh;q=0.9",
        "Referer": "https://openmobile.qq.com/",
        "X-Requested-With": "com.tencent.apps.valorant",
    }
    # 1. 初始化会话，拿 login_sig / jsver
    _, body = http.request(login_url, headers=headers)
    page = body.decode("utf-8", errors="ignore")
    login_sig = ""
    m = re.search(r"g_login_sig=encodeURIComponent\(\"([^\"]+)\"\)", page)
    if m:
        login_sig = m.group(1)
    login_sig = login_sig or http.cookies.get("pt_login_sig", "")

    query_map = urllib.parse.parse_qs(
        urllib.parse.urlparse(login_url).query, keep_blank_values=True)
    u1 = query_map.get("s_url", ["http://connect.qq.com"])[0]
    pt_uistyle = query_map.get("style", ["35"])[0]
    ptlang = query_map.get("ptlang", ["2052"])[0]
    jsver = "28d22679"
    m2 = re.search(r"/monorepo/([0-9A-Za-z]+)/ptlogin/js/", page)
    if m2:
        jsver = m2.group(1)
    pt_openlogin_data = _build_pt_openlogin_data(query_map)

    # 2. 取二维码
    # random.random() 只用于 t/r 参数打散 CDN 缓存，不参与凭证或加密，无需 secrets。
    _, qr_bytes = http.request(
        PTQR_SHOW_URL,
        params={"s": "8", "e": "0", "appid": PTQR_AID, "type": "0",
                "t": str(random.random()), "u1": u1, "daid": PTQR_DAID,
                "pt_3rd_aid": PTQR_THIRD_AID},
        headers={"Referer": login_url, "Accept": "image/*,*/*;q=0.8",
                 "X-Requested-With": "com.tencent.apps.valorant"})
    if not qr_bytes:
        raise RuntimeError("二维码获取失败")
    qrsig = http.cookies.get("qrsig", "")
    if not qrsig:
        raise RuntimeError("未获取到 qrsig")
    QR_FILE.write_bytes(qr_bytes)
    ptqrtoken = _calc_ptqrtoken(qrsig)
    log("二维码已保存: %s" % QR_FILE)
    log("请在 %d 秒内用绑定无畏契约的 QQ 扫码" % timeout_sec)
    notify_qr_image(QR_FILE)

    # 3. 轮询扫码状态
    poll_headers = {"Referer": login_url, "Accept": "*/*",
                    "X-Requested-With": "com.tencent.apps.valorant"}
    start = time.time()
    while time.time() - start < timeout_sec:
        params = {
            "u1": u1, "from_ui": "1", "type": "1", "ptlang": ptlang,
            "ptqrtoken": str(ptqrtoken), "daid": PTQR_DAID, "aid": PTQR_AID,
            "pt_3rd_aid": PTQR_THIRD_AID, "pt_openlogin_data": pt_openlogin_data,
            "device": "2", "ptopt": "1", "pt_uistyle": pt_uistyle,
            "jsver": jsver, "r": str(random.random()),
        }
        if login_sig:
            params["login_sig"] = login_sig
        _, body = http.request(PTQR_LOGIN_URL, params=params, headers=poll_headers)
        cb = _parse_ptui_callback(body.decode("utf-8", errors="ignore"))
        if not cb:
            time.sleep(2)
            continue
        code = cb["code"]
        if code == "0":
            log("扫码成功，正在换取凭证…")
            data = _extract_login_data(cb["redirect_url"])
            if not (data.get("openid") and data.get("access_token")):
                # 用 keystr 再补一次
                for key in ("redirect_uri_key", "keystr", "key"):
                    keystr = data.get(key, "")
                    if not keystr:
                        continue
                    try:
                        _, b2 = http.request(
                            OPENMOBILE_REDIRECT_URL, params={"keystr": keystr},
                            headers={"Referer": "https://imgcache.qq.com/"})
                        auth_url = _extract_auth_url(b2.decode("utf-8", errors="ignore"))
                        if auth_url:
                            extra = _extract_login_data(auth_url)
                            for k in ("openid", "access_token", "appid", "pay_token"):
                                if not data.get(k) and extra.get(k):
                                    data[k] = extra[k]
                    except Exception:
                        pass
            if data.get("openid") and data.get("access_token"):
                return _exchange_token(http, data)
            raise RuntimeError("登录成功但未取得 openid/access_token")
        if code == "65":
            raise RuntimeError("二维码已失效，请重新运行")
        time.sleep(2)
    raise RuntimeError("扫码超时")


def _exchange_token(http, login_data):
    """openid/access_token -> userId/tid。"""
    headers = {
        "Cookie": "clientType=9; openid=null; access_token=null;",
        "User-Agent": UA_MVAL,
        "Host": "app.mval.qq.com",
        "Connection": "Keep-Alive",
    }
    data = {
        "clienttype": 9,
        "config_params": {"client_dev_name": "23117RK66C", "lang_type": 0},
        "login_info": {
            "appid": int(login_data.get("appid") or 102061775),
            "openid": login_data["openid"],
            "qq_info_type": 5,
            "sig": login_data["access_token"],
            "uin": 0,
        },
        "mappid": 10200,
        "mcode": "132f0a77d34402abc8463d60100011d19b0e",
        "source_game_zone": "agame",
        "game_zone": "agame",
    }
    _, body = http.request(LOGIN_BY_QQ_URL, headers=headers, data=data)
    result = json.loads(body.decode("utf-8", errors="ignore"))
    if result.get("result") != 0:
        raise RuntimeError("换取凭证失败: %s" % (result.get("msg") or result))
    info = result.get("data", {}).get("login_info", {})
    user_id = str(info.get("user_id", ""))
    tid = str(info.get("wt", ""))
    if not user_id or not tid:
        raise RuntimeError("凭证为空")
    return {"userId": user_id, "tid": tid,
            "openid": login_data.get("openid", ""),
            # 留着重续期用：access_token 通常比 tid(wt) 活得久，
            # 拿它可以直接换新 wt，不必重新扫码。
            "access_token": login_data.get("access_token", ""),
            "appid": str(login_data.get("appid") or "")}


# ---------------------------------------------------------------- 商店

def fetch_today_shop(auth):
    """获取今日商店，返回商品列表（含名称/图片/价格/品质）。"""
    headers = {
        "Accept": "*/*",
        "Accept-Language": "zh-CN,zh;q=0.9",
        "Content-Type": "application/json",
        "User-Agent": UA_MVAL,
        "Connection": "keep-alive",
        "Cache-Control": "no-cache",
        "Cookie": (
            "clientType=9; uin=o0; appid=102061775; acctype=qc; openid=null; "
            "access_token=null; userId=%s; accountType=5; tid=%s;"
            % (auth["userId"], auth["tid"])
        ),
    }
    body = json.dumps({"_t": int(time.time())}).encode("utf-8")
    req = urllib.request.Request(STORE_API_URL, data=body, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            raw = resp.read()
    except urllib.error.HTTPError as exc:
        raw = exc.read()

    result = json.loads(raw.decode("utf-8", errors="ignore"))
    code = result.get("result")
    if code != 0:
        msg = result.get("errMsg") or result.get("msg") or result.get("err_msg") or "未知错误"
        if code in (1001, 1003, 999999) or "expire" in str(msg).lower():
            raise PermissionError("登录凭证已失效，需要重新扫码")
        raise RuntimeError(str(msg))

    goods = result.get("data")
    if isinstance(goods, list):
        goods = goods[0] if goods else {}
    items = goods.get("list", []) if isinstance(goods, dict) else []

    out = []
    for it in items:
        name = it.get("goods_name")
        if not name:
            continue
        out.append({
            "name": str(name),
            "pic": str(it.get("goods_pic") or ""),
            "price": str(it.get("rmb_price") or ""),
            "quality": str(it.get("quality") or ""),
            "bg": str(it.get("bg_image") or ""),
        })
    return out


# ---------------------------------------------------------------- 凭证存取

def renew_tid(account):
    """用保存的 openid/access_token 换一个新的 tid(wt)，不需要扫码。

    tid 通常几天就失效，但 access_token 活得久得多。
    续期成功返回新凭证 dict，失败返回 None（调用方再退回扫码）。
    """
    openid = account.get("openid") or ""
    access_token = account.get("access_token") or ""
    if not (openid and access_token):
        log("缺少 openid/access_token，无法静默续期（旧版凭证需重扫一次）")
        return None
    try:
        return _exchange_token(Http(), {
            "openid": openid,
            "access_token": access_token,
            "appid": account.get("appid") or "",
        })
    except Exception as exc:
        log("静默续期失败: %s" % exc)
        return None


def account_from_login(name, auth):
    """把 login 返回的凭证整理成账号结构，带上续期所需字段。"""
    acc = {"name": name, "userId": auth["userId"], "tid": auth["tid"]}
    for key in ("openid", "access_token", "appid"):
        if auth.get(key):
            acc[key] = auth[key]
    return acc


def credential_age(account):
    """凭证已经存了多久，返回可读字符串或 None。"""
    saved = account.get("saved_at")
    try:
        secs = int(time.time()) - int(saved)
    except (TypeError, ValueError):
        return None
    if secs < 0:
        return None
    return "%.1f 天" % (secs / 86400.0)


def parse_accounts(raw):
    """解析 WS_AUTH：每行一个账号，支持 备注@userId|tid。"""
    accounts = []
    for line in re.split(r"[\r\n&]+", raw or ""):
        line = line.strip()
        if not line:
            continue
        name = ""
        if "@" in line:
            name, line = line.split("@", 1)
            name = name.strip()
        parts = [p for p in re.split(r"[|,\s]+", line.strip()) if p]
        if len(parts) < 2:
            log("跳过无法解析的凭证行: %s" % line)
            continue
        accounts.append({"name": name or ("账号" + str(len(accounts) + 1)),
                         "userId": parts[0], "tid": parts[1]})
    return accounts


def load_auth_file():
    if not AUTH_FILE.exists():
        return []
    try:
        data = json.loads(AUTH_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        log("auth.json 读取失败: %s" % exc)
        return []
    items = data if isinstance(data, list) else [data]
    out = []
    for item in items:
        if isinstance(item, dict) and item.get("userId") and item.get("tid"):
            acc = {"name": item.get("name") or "账号%d" % (len(out) + 1),
                   "userId": str(item["userId"]), "tid": str(item["tid"])}
            for key in ("openid", "access_token", "appid", "saved_at"):
                if item.get(key):
                    acc[key] = item[key]
            out.append(acc)
    return out


def save_auth_file(accounts):
    payload = []
    for a in accounts:
        item = {"name": a["name"], "userId": a["userId"], "tid": a["tid"],
                "saved_at": int(time.time())}
        # 保留续期所需的字段，缺失就不写，避免存空值
        for key in ("openid", "access_token", "appid"):
            if a.get(key):
                item[key] = a[key]
        payload.append(item)
    try:
        AUTH_FILE.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        log("凭证已写入 %s" % AUTH_FILE)
    except Exception as exc:
        log("凭证写入失败: %s" % exc)


def save_history(date, results):
    if env("WS_STORE_HISTORY") == "0":
        return
    try:
        history = {}
        if HISTORY_FILE.exists():
            history = json.loads(HISTORY_FILE.read_text(encoding="utf-8"))
        for item in results:
            if item.get("skins"):
                history.setdefault(item["name"], {})[date] = [
                    {"name": s["name"], "price": s.get("price") or ""}
                    for s in item["skins"]
                ]
        HISTORY_FILE.write_text(
            json.dumps(history, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception as exc:
        log("历史记录写入失败: %s" % exc)


# ---------------------------------------------------------------- 主流程

def main():
    force_login = env("WS_FORCE_LOGIN") == "1"
    # 默认开启：凭证失效时自动发二维码，省得手动清空凭证再跑一次。
    # 想关掉（比如多账号时只想收到提示）设 WS_AUTO_RELOGIN=0。
    auto_relogin = env("WS_AUTO_RELOGIN", "1") != "0"

    accounts = [] if force_login else parse_accounts(env("WS_AUTH"))
    if accounts:
        log("使用环境变量 WS_AUTH 中的 %d 个账号" % len(accounts))
    else:
        accounts = [] if force_login else load_auth_file()
        if accounts:
            log("使用 auth.json 中的 %d 个账号" % len(accounts))

    if not accounts:
        log("没有可用凭证，开始扫码登录…")
        try:
            auth = qq_login()
        except Exception as exc:
            log("登录失败: %s" % exc)
            notify("无畏契约商店｜登录失败", str(exc))
            return 1
        accounts = [account_from_login("主账号", auth)]
        save_auth_file(accounts)

    today = time.strftime("%Y-%m-%d")
    results = []
    need_relogin = []

    for account in accounts:
        label = account["name"]
        log("—— %s (userId=%s…)" % (label, account["userId"][:6]))
        try:
            skins = fetch_today_shop(account)
        except PermissionError as exc:
            age = credential_age(account)
            log("%s 凭证失效: %s%s" % (label, exc,
                                     "（已用 %s）" % age if age else ""))
            # 先试静默续期：tid 会过期，但 access_token 通常还活着
            renewed = renew_tid(account)
            if renewed:
                log("%s 静默续期成功，无需扫码" % label)
                account["tid"] = renewed["tid"]
                if renewed.get("userId"):
                    account["userId"] = renewed["userId"]
                for key in ("openid", "access_token", "appid"):
                    if renewed.get(key):
                        account[key] = renewed[key]
                try:
                    skins = fetch_today_shop(account)
                except Exception as retry_exc:
                    log("%s 续期后仍失败: %s" % (label, retry_exc))
                    need_relogin.append(label)
                    results.append({"name": label, "error": str(retry_exc)})
                    continue
                # 续期成功，把新 tid 落到文件
                renewed_accounts = [
                    account if a["name"] == label else a for a in accounts]
                save_auth_file(renewed_accounts)
                log("%s 今日商店（%d 件）:" % (label, len(skins)))
                for idx, skin in enumerate(skins, 1):
                    log("  %d. %s  ¥%s"
                        % (idx, skin["name"], skin.get("price") or "-"))
                results.append({"name": label, "skins": skins})
                continue

            need_relogin.append(label)
            results.append({"name": label, "error": str(exc)})
            continue
        except Exception as exc:
            log("%s 获取失败: %s" % (label, exc))
            results.append({"name": label, "error": "获取失败：%s" % exc})
            continue

        if not skins:
            log("%s 商店为空（接口返回成功但没有商品）" % label)
            results.append({"name": label, "skins": [], "error": "商店为空"})
            continue

        log("%s 今日商店（%d 件）:" % (label, len(skins)))
        for idx, skin in enumerate(skins, 1):
            log("  %d. %s  ¥%s" % (idx, skin["name"], skin.get("price") or "-"))
        results.append({"name": label, "skins": skins})

    # 失效账号：自动重新扫码（默认开启）
    if need_relogin and auto_relogin:
        log("检测到凭证失效，自动发起扫码登录（设 WS_AUTO_RELOGIN=0 可关闭）…")
        try:
            auth = qq_login()
            new_account = account_from_login("主账号", auth)
            # 只替换失效的账号，保留其他账号凭证，避免多账号场景丢数据
            kept = [a for a in accounts if a["name"] not in need_relogin]
            merged = kept + [new_account]
            save_auth_file(merged)

            skins = fetch_today_shop(new_account)
            log("重新登录后获取成功（%d 件）" % len(skins))
            for idx, skin in enumerate(skins, 1):
                log("  %d. %s  ¥%s" % (idx, skin["name"], skin.get("price") or "-"))

            # 只替换失效账号对应的结果，保留其他账号已取到的数据
            results = [r for r in results if r["name"] not in need_relogin]
            results.append({"name": new_account["name"], "skins": skins})
            need_relogin = []
        except Exception as exc:
            log("重新扫码失败: %s" % exc)

    # 汇总输出
    lines = []
    for item in results:
        if item.get("error"):
            lines.append("%s：%s" % (item["name"], item["error"]))
        elif item.get("skins"):
            parts = ["%s ¥%s" % (s["name"], s.get("price") or "-")
                     for s in item["skins"]]
            lines.append("%s：%s" % (item["name"], " / ".join(parts)))
    if need_relogin:
        lines.append("凭证已失效，请清空 WS_AUTH 后手动跑一次任务重新扫码")
    content = "\n".join(lines) if lines else "本次没有获取到商店数据"

    save_history(today, [r for r in results if r.get("skins")])

    title = "无畏契约商店 %s" % today
    # 只有在真拿到皮肤时才发图片卡片。
    # 全是错误（比如凭证失效）时生成卡片没意义，直接走文字。
    has_skins = any(r.get("skins") for r in results)
    sent_image = False
    if has_skins and env("WS_IMAGE", "1") != "0":
        card = build_shop_card(today, results)
        if card:
            sent_image = send_image_any(card)
    if not sent_image:
        if not (wecom_app_config() and send_wecom_app_text(title, content)):
            notify(title, content)
    elif need_relogin:
        # 图片已承载商店内容，这里只补一条失效提示，避免重复推送皮肤列表
        notice = "以下账号凭证已失效，需要重新扫码：" + "、".join(need_relogin)
        if not send_wecom_app_text(title + "｜需要重新登录", notice):
            notify(title + "｜需要重新登录", notice)

    log("完成")
    return 0 if any(r.get("skins") for r in results) else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        log("未捕获异常: %s" % exc)
        notify("无畏契约商店｜运行异常", str(exc))
        sys.exit(1)
