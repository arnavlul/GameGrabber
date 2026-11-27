"""
GameGrabber - Universal Browser Game Scraper
Supports web game portals, direct iframes, Ren'Py Web, SugarCube/Twine, RPG Maker, Construct, and HTML5.
Features:
  * Automatic version detection and clean '<Game_Name>-<Version>' directory naming.
  * Corruption-safe resumability with atomic .part files and Range requests.
  * Self-healing startup: automatically purges fake captive-portal / corrupt files on resume.
  * --play-now mode: on-demand caching proxy server allowing immediate gameplay while downloading.
"""

import os
import sys
import re
import io
import zlib
import time
import json
import html
import struct
import shutil
import base64
import hashlib
import zipfile
import argparse
import subprocess
import mimetypes
import urllib3
import requests
import webbrowser
import threading
import http.server
import socketserver
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime, formatdate
from urllib.parse import urlparse, urljoin, unquote, quote, urlunparse
from concurrent.futures import ThreadPoolExecutor, as_completed, wait, FIRST_COMPLETED
from tqdm import tqdm
from bs4 import BeautifulSoup
from playwright.sync_api import sync_playwright

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# Standard media and web asset extensions
MEDIA_EXTENSIONS = {
    'png', 'jpg', 'jpeg', 'gif', 'webp', 'svg', 'ico', 'bmp', 'avif',
    'mp3', 'ogg', 'wav', 'm4a', 'flac', 'aac', 'opus',
    'mp4', 'webm', 'ogv', 'avi', 'mov', 'mkv', 'm4v',
    'wasm', 'data', 'mem', 'zip', 'rpa', 'pak', 'symbols',
    'woff', 'woff2', 'ttf', 'otf', 'eot',
    'json', 'xml', 'txt', 'csv',
    'rpgmvp', 'rpgmvo', 'rpgmvm', 'png_', 'ogg_', 'm4a_'
}

PURE_MEDIA_EXTENSIONS = {
    'png', 'jpg', 'jpeg', 'gif', 'webp', 'svg', 'ico', 'bmp', 'avif',
    'mp3', 'ogg', 'wav', 'm4a', 'flac', 'aac', 'opus',
    'mp4', 'webm', 'ogv', 'avi', 'mov', 'mkv', 'm4v',
    'woff', 'woff2', 'ttf', 'otf', 'eot'
}

CODE_EXTENSIONS = {'js', 'css', 'html', 'htm'}

ALL_EXTENSIONS = MEDIA_EXTENSIONS | CODE_EXTENSIONS

AUTO_AUDIO_SCRIPT = """<script id="auto-audio-manager">
/* ==========================================================
   Auto-Audio & In-Viewport Playback Manager
   - Ensures videos only play when in viewport with audio.
   - Automatically pauses and mutes videos when out of view.
   - Prevents silent background playback on mute.
   - Handles modern browser autoplay policy via user interaction unlock.
   ========================================================== */
(function () {
	let userInteracted = false;
	let activeVideo = null;

	function unlockAudio() {
		if (!userInteracted) {
			userInteracted = true;
			updateActiveVideo();
		}
	}

	window.addEventListener("click", unlockAudio, { passive: true, capture: true });
	window.addEventListener("keydown", unlockAudio, { passive: true, capture: true });
	window.addEventListener("touchstart", unlockAudio, { passive: true, capture: true });
	window.addEventListener("pointerdown", unlockAudio, { passive: true, capture: true });

	function getVisibleArea(v) {
		if (!v || v.nodeType !== 1) return 0;
		const rect = v.getBoundingClientRect();
		const vh = window.innerHeight || document.documentElement.clientHeight;
		const vw = window.innerWidth || document.documentElement.clientWidth;
		if (rect.width <= 0 || rect.height <= 0) return 0;
		const visibleWidth = Math.max(0, Math.min(rect.right, vw) - Math.max(rect.left, 0));
		const visibleHeight = Math.max(0, Math.min(rect.bottom, vh) - Math.max(rect.top, 0));
		if (visibleWidth < 40 || visibleHeight < 40) return 0;
		return visibleWidth * visibleHeight;
	}

	function updateActiveVideo() {
		const videos = Array.from(document.querySelectorAll("video"));
		if (!videos.length) {
			activeVideo = null;
			return;
		}

		let bestVideo = null;
		let maxVisibleArea = 0;

		videos.forEach(function (v) {
			if (!v._autoAudioHooked) {
				v._autoAudioHooked = true;
				v.addEventListener("play", function () {
					if (v !== activeVideo) {
						const area = getVisibleArea(v);
						if (area <= 0) {
							v.pause();
							v.muted = true;
						}
					}
				});
			}

			const visibleArea = getVisibleArea(v);
			if (visibleArea > maxVisibleArea) {
				maxVisibleArea = visibleArea;
				bestVideo = v;
			}
		});

		activeVideo = maxVisibleArea > 0 ? bestVideo : null;

		videos.forEach(function (v) {
			if (v === activeVideo) {
				// Video is in view: ensure audio is on
				v.muted = false;
				if (v.volume === 0) v.volume = 1.0;

				if (userInteracted) {
					if (v.paused) {
						var playPromise = v.play();
						if (playPromise && playPromise.catch) {
							playPromise.catch(function () {});
						}
					}
				} else {
					// Attempt unmuted play before interaction
					var p = v.play();
					if (p && p.catch) {
						p.catch(function () {
							// Browser blocked unmuted autoplay: wait paused until interaction
							if (!v.paused) v.pause();
						});
					}
				}
			} else {
				// Out of view: MUST STAY PAUSED and muted
				if (!v.paused) {
					v.pause();
				}
				v.muted = true;
			}
		});
	}

	// SugarCube passage transition hook
	if (window.jQuery) {
		$(document).on(":passagedisplay.autoVideoAudio", function () {
			setTimeout(updateActiveVideo, 50);
			setTimeout(updateActiveVideo, 250);
			setTimeout(updateActiveVideo, 700);
		});
	}

	// MutationObserver for any dynamic HTML/DOM updates
	try {
		const observer = new MutationObserver(function (mutations) {
			mutations.forEach(function (m) {
				m.addedNodes.forEach(function (node) {
					if (node.nodeType === 1) {
						const vids = node.tagName === "VIDEO" ? [node] : Array.from(node.querySelectorAll ? node.querySelectorAll("video") : []);
						vids.forEach(function (v) {
							if (getVisibleArea(v) <= 0) {
								v.removeAttribute("autoplay");
								if (!v.paused) v.pause();
								v.muted = true;
							}
						});
					}
				});
			});
			updateActiveVideo();
		});

		const targetNode = document.body || document.documentElement;
		if (targetNode) {
			observer.observe(targetNode, { childList: true, subtree: true });
		} else {
			document.addEventListener("DOMContentLoaded", function () {
				observer.observe(document.body || document.documentElement, { childList: true, subtree: true });
			});
		}
	} catch (e) {}

	setInterval(updateActiveVideo, 500);
	window.addEventListener("scroll", updateActiveVideo, { passive: true });
	window.addEventListener("resize", updateActiveVideo, { passive: true });
}());
</script>
"""

def strip_auto_audio(html_text):
    """Strips the injected Auto-Audio manager script from HTML text for clean content comparison."""
    if not html_text:
        return ""
    return re.sub(r'<script\s+id=["\']auto-audio-manager["\']>.*?</script>\s*', '', html_text, flags=re.DOTALL)

def normalize_html_for_comparison(html_text):
    """Normalizes HTML by removing auto-audio scripts, hotlink blockers, analytics, and normalizing whitespace for pure game content comparison."""
    if not html_text:
        return ""
    text = strip_auto_audio(html_text)
    text = re.sub(r'<!--\s*starthotlinking\s*-->.*?<!--\s*endhotlinking\s*-->\s*', '', text, flags=re.DOTALL)
    text = re.sub(r'<!--\s*startAnalytics\s*-->.*?<!--\s*endAnalytics\s*-->\s*', '', text, flags=re.DOTALL)
    text = text.replace('\r\n', '\n')
    return text.strip()

AD_DOMAINS = [
    'doubleclick', 'googlesyndication', 'adtng', 'crme7srv', 'digitalclickstime',
    'exo-right', 'yandex', 'google-analytics',
    'magsrv', 'ad-score'
]

def normalize_url(raw_url):
    """Cleans up typos in URL strings, such as thttps:// or missing scheme, and sanitizes invalid domain characters."""
    raw = raw_url.strip('\'" \t\r\n')
    if re.match(r'^[a-z]+https?://', raw, re.I):
        raw = re.sub(r'^[a-z]+(?=https?://)', '', raw, flags=re.I)
    elif re.match(r'^https?:/([^/])', raw, re.I):
        raw = re.sub(r'^(https?:)/', r'\1//', raw, flags=re.I)
    elif raw.startswith('//'):
        raw = 'https:' + raw
    elif not raw.startswith(('http://', 'https://')):
        raw = 'https://' + raw

    try:
        parsed = urlparse(raw)
        host = parsed.netloc or ""
        lower_host = host.lower()
        new_host = host
        if lower_host.endswith(".fgn.cdn.serverable.com") or lower_host.endswith(".serverable.com"):
            new_host = "fgn.cdn.serverable.com"
        elif lower_host.endswith(".discretehosting.com"):
            new_host = "discretehosting.com"
        elif "_" in host:
            new_host = host.replace("_", "-")
        if new_host != host:
            raw = urlunparse((parsed.scheme, new_host, parsed.path, parsed.params, parsed.query, parsed.fragment))
    except Exception:
        pass

    return raw

def parse_version_tuple(v_str):
    """Parses a version string like 'v1.10', 'v_3.1', 'v0.05', 'vch.3' into a comparable tuple."""
    if not v_str:
        return ()
    clean = re.sub(r'^[vV_]+', '', str(v_str).strip())
    parts = []
    for token in re.split(r'[\.\-_]', clean):
        if token.isdigit():
            parts.append(int(token))
        else:
            m = re.search(r'\d+', token)
            if m:
                prefix = token[:m.start()]
                num = int(m.group(0))
                parts.extend([prefix, num])
            else:
                parts.append(token)
    return tuple(parts)

def clean_mojibake(text: str) -> str:
    """
    Detects and fixes UTF-8 -> Latin-1 mojibake (e.g. 'â€™' -> '’', 'Î¡' -> '\ue821', etc.)
    caused when web servers omit charset headers or decode UTF-8 as ISO-8859-1.
    """
    if not text:
        return text

    signatures = ('\u00e2\u0080', '\u00ee\u00a0', '\u00c3\u0082', '\u00c3\u0083', '\u00c2\u00a0\u00c2\u00a0', 'â\x80')
    if any(sig in text for sig in signatures):
        # 1. Try full string reversal
        try:
            return text.encode('latin1').decode('utf-8')
        except (UnicodeEncodeError, UnicodeDecodeError):
            pass

        # 2. Fallback: regex replace high-byte sequences in mixed content
        def repl(m):
            chunk = m.group(0)
            try:
                return chunk.encode('latin1').decode('utf-8')
            except (UnicodeEncodeError, UnicodeDecodeError):
                return chunk

        return re.sub(r'[\u0080-\u00ff]{2,}', repl, text)

    return text

def sanitize_name(name):
    clean = re.sub(r'[<>:"/\\|?*]+', '_', name).strip('. _')
    clean = re.sub(r'\s+', '_', clean)
    return clean if clean else "Game"

def extract_game_identity(title, url, html_content=""):
    """
    Extracts (clean_title, version, folder_name).
    Folder name format: <Game_Name>-<Version>
    """
    raw_title = title.strip() if title else ""

    # Strip portal/aggregator suffixes
    fluff_patterns = [
        r'[-|–]\s*(?:Play\s+)?(?:Free\s+)?Online(?:\s+Game)?.*$',
        r'[-|–]\s*(?:Play\s+on\s+)?(?:[a-z0-9-]*core\b).*$',
        r'[-|–]\s*Download.*$',
        r'\|.*$'
    ]
    for pat in fluff_patterns:
        raw_title = re.sub(pat, '', raw_title, flags=re.I).strip()

    version = None

    # 1. Search title for version pattern: v0.12, ver 1.4, (v2.0), [build 102]
    v_match = re.search(r'[\(\[\{]?(?:v(?:er)?\.?\s*|build\s*)([0-9]+(?:\.[0-9a-zA-Z_\-]+)*)[\)\]\}]?', raw_title, re.I)
    if v_match:
        version = "v" + v_match.group(1).lstrip('vV')
        clean_title = raw_title[:v_match.start()] + raw_title[v_match.end():]
        clean_title = re.sub(r'[\(\[\{\)\]\}]', '', clean_title).strip(' -_')
    else:
        clean_title = raw_title

    # 2. Check URL path FIRST for explicit game version segments (e.g. /v_0.79/, /v1.08/, /v_ch.3/, /episode_1/)
    # This prevents catching internal framework library versions (e.g. SugarCube 2.36.1 / 2.6.2) from HTML text
    if not version and url:
        parsed_url = urlparse(url)
        path_segs = [s for s in parsed_url.path.strip('/').split('/') if s]
        for seg in reversed(path_segs):
            m_seg = re.match(r'^(?:v_?|ver_?|build_?)([0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', seg, re.I)
            if m_seg:
                version = "v" + m_seg.group(1)
                break
            m_ch = re.match(r'^(?:v_?)?(?:ch|chapter|ep|episode)[-_\.]?([0-9a-zA-Z_\-]+)$', seg, re.I)
            if m_ch:
                version = "v_ch." + m_ch.group(1)
                break

    # 3. Check URL slug for version pattern: /game-name-v0.12/
    if not version and url:
        u_match = re.search(r'[-_](?:v|ver)?([0-9]+(?:\.[0-9a-zA-Z_\-]+)+)', url, re.I)
        if u_match:
            version = "v" + u_match.group(1).lstrip('vV')

    # 4. Search html_content for explicit author game version variables
    if not version and html_content:
        m_var = re.search(r'(?:game_version|gameVersion|build_num)\s*[:=]\s*["\']v?([0-9]+(?:\.[0-9a-zA-Z_\-]+)*)["\']', html_content, re.I)
        if m_var:
            version = "v" + m_var.group(1).lstrip('vV')

    if not version:
        version = "v1.0"

    # If title is empty or generic, extract from URL slug (avoiding filenames like index.html or version folders)
    generic_titles = {
        'untitled game', 'game', 'index', 'home', 'player',
        'play', 'default', 'fullscreen', 'web_game', 'framework', 'webgl',
        "ren'py web game", 'renpy web game'
    }
    if not clean_title or clean_title.lower().strip() in generic_titles:
        parsed_url = urlparse(url)
        path_segs = [s for s in parsed_url.path.strip('/').split('/') if s]
        slug = ""
        # Find the segment that is the game slug (skip index.html, version folders, nf, flashes, etc.)
        for seg in reversed(path_segs):
            seg_clean = re.sub(r'\.(?:html?|php|aspx?)$', '', seg, flags=re.I)
            if seg_clean.lower() in generic_titles:
                continue
            if re.match(r'^(?:v_?|ver_?|ch|chapter|ep|episode)[0-9_\.]*$', seg_clean, re.I):
                continue
            if seg_clean.lower() in ['nf', 'flashes', 'common', 'games']:
                continue
            slug = seg_clean
            break
        if slug:
            clean_title = slug.replace('-', '_').title()
        else:
            clean_title = "Game"

    clean_title = sanitize_name(clean_title)
    folder_name = f"{clean_title}-{version}"
    return clean_title, version, folder_name

def clean_relative_path(path):
    if not path:
        return None
    path = html.unescape(str(path)).strip('\'" \t\r\n')
    if not path:
        return None

    lower_start = path.lower()
    if lower_start.startswith(('data:', 'blob:', 'javascript:', 'mailto:', '#', 'about:', 'http://', 'https://', '//')):
        return None

    if any(c in path for c in ['<', '>', '$', '{', '}', '[', ']', ';', '*', '\n', '\r', '|', '"']):
        return None
    if any(op in path for op in ['==', '!=', '+=', 'typeof ', 'setup.', 'window.']):
        return None

    path = path.split('?')[0].split('#')[0].strip()
    path = path.replace('\\', '/')
    if not path:
        return None

    # Safe percent-decoding preserving '+'
    path = unquote(path.replace('+', '%2B')).replace('\\', '/').strip()
    norm_segs = []
    for seg in path.split('/'):
        if not seg or seg == '.':
            continue
        if seg == '..':
            if norm_segs:
                norm_segs.pop()
        else:
            norm_segs.append(seg)
    if not norm_segs:
        return None

    # Protect against Windows reserved device names or empty file stems like ".png"
    stem = norm_segs[-1].rsplit('.', 1)[0] if '.' in norm_segs[-1] else norm_segs[-1]
    if not stem:
        return None
    base_name = os.path.splitext(norm_segs[-1])[0].upper()
    if re.match(r'^(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])$', base_name):
        norm_segs[-1] = '_' + norm_segs[-1]

    path = '/'.join(norm_segs)

    # Filter dummy placeholders
    lower = path.lower()
    if lower in ['movie.ogg', 'movie.mp4', 'dummy.mp4', 'video.ogg'] or lower.endswith(('/movie.ogg', '/movie.mp4')):
        return None

    if '.' not in lower:
        return None
    ext = lower.rsplit('.', 1)[-1]
    if ext not in ALL_EXTENSIONS:
        return None

    return path

def auto_purge_corrupted_files(target_folder):
    """
    Scans the download folder and automatically purges fake captive portal HTML block pages
    or truncated 0-byte media files so they get cleanly re-downloaded on resume.
    """
    if not os.path.exists(target_folder):
        return 0

    purged = 0
    portal_signatures = [b"httpclient.html", b"portal_url", b"blocked site", b"<html", b"<!doctype html>"]

    for root, dirs, files in os.walk(target_folder):
        for f in files:
            if f in ["index.html", "game_meta.json", "run_game.bat", "run_game.py"]:
                continue
            path = os.path.join(root, f)
            ext = f.rsplit('.', 1)[-1].lower() if '.' in f else ''

            try:
                size = os.path.getsize(path)
                if size == 0 and f.endswith(".part"):
                    os.remove(path)
                    continue

                if ext in MEDIA_EXTENSIONS and ext not in ['json', 'xml', 'txt', 'csv']:
                    if size == 0 or size == 715:
                        os.remove(path)
                        purged += 1
                        continue
                    if size < 4096:
                        with open(path, "rb") as fp:
                            header = fp.read(1024).lower()
                        if any(sig in header for sig in portal_signatures):
                            os.remove(path)
                            purged += 1
            except Exception:
                pass

    if purged > 0:
        print(f"[+] Self-Healing: Automatically purged {purged} corrupt/captive-portal files for clean re-download.")
    return purged

def file_md5(file_path, chunk_size=65536):
    """Computes the MD5 hex digest of a local file."""
    try:
        h = hashlib.md5()
        with open(file_path, "rb") as f:
            while chunk := f.read(chunk_size):
                h.update(chunk)
        return h.hexdigest().lower()
    except Exception:
        return None

def load_asset_manifest(folder):
    """
    Loads persistent asset manifest from game_meta.json if present.
    Returns:
        dict: {rel_path: {"etag": str, "size": int, "mtime": float}}
    """
    if not folder:
        return {}
    meta_path = os.path.join(folder, "game_meta.json")
    if os.path.exists(meta_path):
        try:
            with open(meta_path, "r", encoding="utf-8") as f:
                meta = json.load(f)
                return meta.get("assets_manifest", {})
        except Exception:
            pass
    return {}

def save_asset_manifest(folder, manifest):
    """
    Saves/updates persistent asset manifest inside game_meta.json.
    """
    if not folder or not manifest:
        return
    meta_path = os.path.join(folder, "game_meta.json")
    meta = {}
    if os.path.exists(meta_path):
        try:
            with open(meta_path, "r", encoding="utf-8") as f:
                meta = json.load(f)
        except Exception:
            pass
    meta["assets_manifest"] = manifest
    try:
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)
    except Exception:
        pass

def build_asset_index(folder, manifest=None, max_workers=8):
    """
    Builds in-memory lookup indexes for fast differential updates:
      - etag_index: mapping from etag (hex MD5) -> local_abs_path
      - size_index: mapping from file_size -> [local_abs_path, ...]
      - manifest: {rel_path: {"etag": ..., "size": ..., "mtime": ...}}
    Reuses existing manifest data for instant zero-overhead lookups,
    and parallel-hashes un-indexed files across worker threads.
    """
    if manifest is None:
        manifest = load_asset_manifest(folder)

    etag_index = {}
    size_index = {}
    skip_files = {"index.html", "game_meta.json", "run_game.bat", "run_game.py"}

    if not folder or not os.path.isdir(folder):
        return etag_index, size_index, manifest

    unindexed_files = []

    for root, dirs, files in os.walk(folder):
        for f in files:
            if f in skip_files or f.endswith(".part"):
                continue
            abs_p = os.path.join(root, f)
            rel_p = os.path.relpath(abs_p, folder).replace("\\", "/")
            try:
                st = os.stat(abs_p)
                sz = st.st_size
                mtime = st.st_mtime
            except Exception:
                continue

            if sz > 0:
                if sz > 10240:
                    size_index.setdefault(sz, []).append(abs_p)

                cached_entry = manifest.get(rel_p)
                if cached_entry and cached_entry.get("size") == sz and abs(cached_entry.get("mtime", 0) - mtime) < 1.0:
                    etag = cached_entry.get("etag")
                    if etag:
                        etag_index[etag.strip('"').lower()] = abs_p
                else:
                    if sz < 100 * 1024 * 1024:
                        unindexed_files.append((abs_p, rel_p, sz, mtime))

    if unindexed_files:
        def worker(item):
            ap, rp, s, mt = item
            h = file_md5(ap)
            return ap, rp, s, mt, h

        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            for ap, rp, s, mt, h in ex.map(worker, unindexed_files):
                if h:
                    manifest[rp] = {"etag": h, "size": s, "mtime": mt}
                    etag_index[h.strip('"').lower()] = ap

        save_asset_manifest(folder, manifest)

    return etag_index, size_index, manifest

def seed_existing_assets(source_folder, dest_folder):
    """
    Seeds dest_folder with media assets from source_folder using fast hardlinks (or copy fallback).
    Copies source manifest to dest folder for instant zero-overhead ETag lookups.
    Returns:
        seeded_count (int): number of seeded files
        etag_index (dict): mapping from etag -> local_abs_path
        size_index (dict): mapping from file_size -> [local_abs_path, ...]
        manifest (dict): asset manifest
    """
    if not source_folder or not os.path.isdir(source_folder) or os.path.abspath(source_folder) == os.path.abspath(dest_folder):
        return 0, {}, {}, {}

    os.makedirs(dest_folder, exist_ok=True)
    seeded_count = 0
    skip_files = {"index.html", "game_meta.json", "run_game.bat", "run_game.py"}

    src_manifest = load_asset_manifest(source_folder)
    dest_manifest = {}

    for root, dirs, files in os.walk(source_folder):
        for f in files:
            if f in skip_files or f.endswith(".part"):
                continue
            src_path = os.path.join(root, f)
            rel_path = os.path.relpath(src_path, source_folder)
            rel_posix = rel_path.replace("\\", "/")
            dst_path = os.path.join(dest_folder, rel_path)

            if not os.path.exists(dst_path):
                os.makedirs(os.path.dirname(dst_path), exist_ok=True)
                try:
                    os.link(src_path, dst_path)
                except Exception:
                    try:
                        shutil.copy2(src_path, dst_path)
                    except Exception:
                        continue
                seeded_count += 1

            if rel_posix in src_manifest:
                dest_manifest[rel_posix] = dict(src_manifest[rel_posix])

    etag_index, size_index, manifest = build_asset_index(dest_folder, manifest=dest_manifest)
    return seeded_count, etag_index, size_index, manifest

def find_existing_game_folder(clean_title, current_target_folder, base_dir="downloads"):
    """
    Finds an existing downloaded folder for clean_title to seed from.
    Searches downloads/html, downloads/renpy, and downloads root. Excludes current_target_folder.
    """
    candidates = []
    norm_title = re.sub(r'[^a-zA-Z0-9]', '', clean_title).lower()
    abs_target = os.path.abspath(current_target_folder) if current_target_folder else ""

    search_roots = [
        os.path.join(base_dir, "html"),
        os.path.join(base_dir, "renpy"),
        base_dir
    ]

    for s_root in search_roots:
        if not os.path.isdir(s_root):
            continue
        try:
            for entry in os.listdir(s_root):
                full_p = os.path.join(s_root, entry)
                if not os.path.isdir(full_p) or os.path.abspath(full_p) == abs_target:
                    continue
                if entry in ["html", "renpy", "temp"]:
                    continue

                norm_entry = re.sub(r'[^a-zA-Z0-9]', '', entry).lower()
                is_match = False
                if norm_entry.startswith(norm_title):
                    is_match = True

                meta_p = os.path.join(full_p, "game_meta.json")
                if not is_match and os.path.exists(meta_p):
                    try:
                        with open(meta_p, "r", encoding="utf-8") as f:
                            m = json.load(f)
                            m_name = m.get("game_name", "")
                            if re.sub(r'[^a-zA-Z0-9]', '', m_name).lower() == norm_title:
                                is_match = True
                    except Exception:
                        pass

                if is_match and GameUpdateChecker.is_game_directory(full_p):
                    candidates.append(full_p)
        except Exception:
            pass

    if not candidates:
        return None

    candidates = list(set(candidates))
    candidates.sort(key=lambda p: os.path.getmtime(p), reverse=True)
    return candidates[0]

def get_remote_file_info(session, url, referer=None, verify_ssl=True):
    """
    Queries remote asset metadata (status_code, content_length, etag, last_modified)
    using HTTP HEAD with fallback to GET Range bytes=0-0.
    """
    headers = {"Referer": referer} if referer else {}
    parsed_url = urlparse(url)
    safe_path = quote(unquote(parsed_url.path.replace('+', '%2B')), safe="/()'!~,-_.@")
    safe_url = urlunparse((parsed_url.scheme, parsed_url.netloc, safe_path, parsed_url.params, parsed_url.query, parsed_url.fragment))

    try:
        r = session.head(safe_url, headers=headers, verify=verify_ssl, timeout=8, allow_redirects=True)
        if r.status_code in [200, 206]:
            cl = int(r.headers.get("Content-Length", 0) or 0)
            etag = r.headers.get("ETag", "").strip('"')
            lm = r.headers.get("Last-Modified")
            return r.status_code, cl, etag, lm
        elif r.status_code in [404, 403]:
            return r.status_code, 0, None, None
    except requests.exceptions.SSLError:
        try:
            r = session.head(safe_url, headers=headers, verify=False, timeout=8, allow_redirects=True)
            if r.status_code in [200, 206]:
                cl = int(r.headers.get("Content-Length", 0) or 0)
                etag = r.headers.get("ETag", "").strip('"')
                lm = r.headers.get("Last-Modified")
                return r.status_code, cl, etag, lm
            elif r.status_code in [404, 403]:
                return r.status_code, 0, None, None
        except Exception:
            pass
    except Exception:
        pass

    try:
        h = dict(headers)
        h["Range"] = "bytes=0-0"
        r = session.get(safe_url, headers=h, verify=verify_ssl, timeout=8, stream=True)
        if r.status_code == 206:
            cr = r.headers.get("Content-Range", "")
            cl = 0
            if "/" in cr:
                try:
                    cl = int(cr.rsplit("/", 1)[1].strip())
                except Exception:
                    pass
            etag = r.headers.get("ETag", "").strip('"')
            lm = r.headers.get("Last-Modified")
            return 200, cl, etag, lm
        elif r.status_code == 200:
            cl = int(r.headers.get("Content-Length", 0) or 0)
            etag = r.headers.get("ETag", "").strip('"')
            lm = r.headers.get("Last-Modified")
            return 200, cl, etag, lm
        return r.status_code, 0, None, None
    except requests.exceptions.SSLError:
        try:
            h = dict(headers)
            h["Range"] = "bytes=0-0"
            r = session.get(safe_url, headers=h, verify=False, timeout=8, stream=True)
            if r.status_code in [200, 206]:
                cl = int(r.headers.get("Content-Length", 0) or 0)
                etag = r.headers.get("ETag", "").strip('"')
                lm = r.headers.get("Last-Modified")
                return 200, cl, etag, lm
        except Exception:
            pass
        return 0, 0, None, None
    except Exception:
        return 0, 0, None, None

# ==============================================================================
# IFRAME & GAME URL EXTRACTOR
# ==============================================================================

class GameURLExtractor:
    """Extracts game iframe URL from game portal pages."""

    @staticmethod
    def is_portal_url(url):
        parsed = urlparse(url)
        return bool(re.search(r'gam-?core\.com$', parsed.netloc, re.I)) or '/games/' in parsed.path.lower()

    @staticmethod
    def extract_game_url(page, initial_url):
        print(f"[*] Connecting to portal: {initial_url} ...")
        for attempt in range(2):
            try:
                page.goto(initial_url, wait_until="domcontentloaded", timeout=60000)
                time.sleep(2)
                break
            except Exception as e:
                if attempt == 0:
                    time.sleep(1.5)
                    continue
                print(f"[!] Note while loading portal page: {e}")

        # Check for Sophos or Network block page
        title = page.title() or ""
        body_text = ""
        try:
            body_text = page.inner_text("body")[:300]
        except Exception:
            pass

        if "Blocked site" in title or "website is blocked" in body_text:
            print("\n" + "!" * 70)
            print("[!] ALERT: This network's firewall is blocking access to this website!")
            print("[!] Please switch to your unblocked Wi-Fi network or mobile hotspot.")
            print("!" * 70 + "\n")
            raise ConnectionError("Network firewall blocked access to the target website.")

        play_selectors = [
            "button:has-text('Play')", "a:has-text('Play')",
            "button:has-text('Start')", "a:has-text('Start')",
            "#play-btn", ".play-button", ".start-button",
            "button:has-text('I agree')", "button:has-text('Continue')"
        ]
        for sel in play_selectors:
            try:
                el = page.query_selector(sel)
                if el and el.is_visible():
                    print(f"[*] Clicking prompt button ({sel})...")
                    el.click(timeout=3000)
                    time.sleep(2)
                    break
            except Exception:
                pass

        iframes = page.query_selector_all("iframe")
        candidates = []
        for ifr in iframes:
            try:
                src = ifr.get_attribute("src")
                if not src:
                    continue
                full_src = urljoin(initial_url, src)
                if full_src.startswith('chrome-error:') or 'chromewebdata' in full_src:
                    continue
                if any(ad in full_src.lower() for ad in AD_DOMAINS):
                    continue
                score = 0
                box = ifr.bounding_box()
                if box and box['width'] > 200 and box['height'] > 200:
                    score += 10
                if any(kw in full_src.lower() for kw in ['game', 'play', 'embed', 'discretehosting', 'content', 'html5', 'index.html']):
                    score += 10
                candidates.append((score, full_src))
            except Exception:
                continue

        if candidates:
            candidates.sort(key=lambda x: x[0], reverse=True)
            chosen_url = normalize_url(candidates[0][1])
            print(f"[+] Found Game Frame URL: {chosen_url}")
            return chosen_url

        for frame in page.frames:
            f_url = frame.url
            if f_url and f_url != initial_url and f_url != 'about:blank':
                if f_url.startswith('chrome-error:') or 'chromewebdata' in f_url:
                    continue
                if not any(ad in f_url.lower() for ad in AD_DOMAINS):
                    norm_f = normalize_url(f_url)
                    print(f"[+] Found Frame in page tree: {norm_f}")
                    return norm_f

        print("[*] No separate iframe detected. Treating initial URL as game entry point.")
        return normalize_url(initial_url)

# ==============================================================================
# ENGINE DETECTOR & INTROSPECTOR
# ==============================================================================

class EngineIntrospector:
    """Introspects the live browser context to identify game engine and metadata."""

    @staticmethod
    def inspect(page, captured_urls):
        result = {
            "engine": "unknown",
            "metadata": {}
        }

        renpy_match = any(
            re.search(r'(renpy|game\.zip|renpy\.wasm|renpy-pre\.js)', u, re.I)
            for u in captured_urls
        )
        if renpy_match:
            result["engine"] = "renpy"
            result["metadata"]["has_wasm"] = any('wasm' in u for u in captured_urls)
            result["metadata"]["game_zip"] = next((u for u in captured_urls if 'game.zip' in u.lower()), None)
            return result

        try:
            js_info = page.evaluate("""() => {
                const info = {};
                if (window.SugarCube) {
                    info.engine = "sugarcube";
                    info.version = window.SugarCube.version ? String(window.SugarCube.version) : null;
                    info.title = document.title || "";
                    info.hasStory = !!window.SugarCube.Story;
                    info.setup = window.setup ? {
                        ImagePath: window.setup.ImagePath ? String(window.setup.ImagePath) : null,
                        SoundPath: window.setup.SoundPath ? String(window.setup.SoundPath) : null,
                        Path: window.setup.Path ? String(window.setup.Path) : null
                    } : null;
                    return info;
                }
                if (document.querySelector('tw-storydata')) {
                    info.engine = "twine";
                    info.format = document.querySelector('tw-storydata').getAttribute('format') || "";
                    info.title = document.querySelector('tw-storydata').getAttribute('name') || document.title || "";
                    return info;
                }
                if (window.DataManager && (window.$dataSystem !== undefined || window.SceneManager)) {
                    info.engine = "rpgmaker";
                    info.type = window.rmmz_core ? "MZ" : "MV";
                    return info;
                }
                if (window.c2runtime || window.c3_runtime || window.cr_setSuspended) {
                    info.engine = "construct";
                    return info;
                }
                if (window.Phaser) {
                    info.engine = "phaser";
                    return info;
                }
                if (window.Engine && window.Godot) {
                    info.engine = "godot";
                    return info;
                }
                return { engine: "html5" };
            }""")
            result["engine"] = js_info.get("engine", "html5")
            result["metadata"] = js_info
            return result
        except Exception as e:
            print(f"[!] Warning during browser introspection: {e}")
            result["engine"] = "html5"
            return result

# ==============================================================================
# ENGINE HANDLERS
# ==============================================================================

class RenPyHandler:
    """Handles Ren'Py Web games: ensures game.zip, wasm, engine scripts, and progressive assets are grabbed."""

    @staticmethod
    def _extract_zip_progressive_assets(zip_bytes_or_path, game_url, session, verify_ssl):
        """Extracts progressive asset paths from game.zip (_placeholders/ and decompressed .rpyc/.rpy scripts)."""
        discovered = set()
        try:
            z = zipfile.ZipFile(zip_bytes_or_path)
        except Exception:
            return discovered

        names = z.namelist()
        # 1. _placeholders/<subpath> and game/renpyweb_remote_files.txt map to game/<subpath>
        ph_count = 0
        for n in names:
            if n.startswith('_placeholders/') and not n.endswith('/'):
                rel = 'game/' + n[len('_placeholders/'):]
                c = clean_relative_path(rel)
                if c:
                    discovered.add(c)
                    ph_count += 1
        if ph_count:
            print(f"  [+] Discovered {ph_count} progressive placeholder mappings from game.zip")

        rf_name = next((n for n in names if n == 'game/renpyweb_remote_files.txt' or n == 'renpyweb_remote_files.txt'), None)
        if rf_name:
            try:
                rf_lines = z.read(rf_name).decode('utf-8', 'ignore').splitlines()
                rf_count = 0
                for raw_ln in rf_lines:
                    ln = raw_ln.strip()
                    if not ln or ln.endswith(' -') or '.' not in ln:
                        continue
                    rel = ln if ln.startswith('game/') else 'game/' + ln.lstrip('/')
                    c = clean_relative_path(rel)
                    if c:
                        discovered.add(c)
                        rf_count += 1
                if rf_count:
                    print(f"  [+] Discovered {rf_count} remote progressive entries in {rf_name}")
            except Exception:
                pass

        # 2. Decompress RENPY RPC2 (.rpyc) and read .rpy scripts for audio/video/image references
        ext_pat = '|'.join(PURE_MEDIA_EXTENSIONS)
        media_re = re.compile(rb'([a-zA-Z0-9_\-/ \.\(\)\']+\.(?:' + ext_pat.encode('ascii') + rb'))', re.I)
        candidates = set()
        for n in names:
            if not n.startswith('game/') or not (n.endswith('.rpyc') or n.endswith('.rpy')):
                continue
            try:
                raw = z.read(n)
            except Exception:
                continue
            chunks = [raw]
            if raw.startswith(b'RENPY RPC2'):
                pos = 10
                while pos + 12 <= len(raw):
                    slot, start, length = struct.unpack('<III', raw[pos:pos + 12])
                    if slot == 0:
                        break
                    if start + length <= len(raw):
                        try:
                            chunks.append(zlib.decompress(raw[start:start + length]))
                        except Exception:
                            pass
                    pos += 12
            for chunk in chunks:
                for m in media_re.findall(chunk):
                    s = m.decode('utf-8', 'ignore').strip()
                    if s and not s.startswith(('renpy/', '_placeholder/', '.')):
                        candidates.add(s)

        z.close()

        # Resolve candidate prefixes (direct game/... vs bare audio/video names like 'track.mp3')
        bare_candidates = []
        known_subdirs = ('audio/', 'music/', 'sound/', 'sounds/', 'voice/', 'movies/', 'video/', 'videos/', 'images/', 'gui/')
        for s in candidates:
            s_clean = s.lstrip('/')
            if s_clean.startswith('game/'):
                c = clean_relative_path(s_clean)
                if c:
                    discovered.add(c)
            elif s_clean.lower().startswith(known_subdirs):
                c = clean_relative_path('game/' + s_clean)
                if c:
                    discovered.add(c)
            elif '/' not in s_clean and s_clean.lower().endswith(('.mp3', '.ogg', '.wav', '.opus', '.m4a', '.flac', '.aac', '.webm', '.mp4', '.ogv', '.avi', '.mov', '.mkv', '.m4v')):
                bare_candidates.append(s_clean)

        # Verify bare media filenames against common Ren'Py media folders via parallel HEAD probes
        if bare_candidates and session:
            probe_prefixes = ('game/audio/', 'game/music/', 'game/sound/', 'game/sounds/', 'game/voice/', 'game/movies/', 'game/videos/', 'game/')
            to_probe = []
            for fname in set(bare_candidates):
                for pfx in probe_prefixes:
                    cand = clean_relative_path(pfx + fname)
                    if cand and cand not in discovered:
                        to_probe.append((fname, cand))

            resolved_bare = set()
            def _probe_one(pair):
                fname, cand = pair
                if fname in resolved_bare:
                    return None
                safe_rel = quote(unquote(cand.replace('+', '%2B')), safe="/()'!~,-_.@")
                try:
                    h = session.head(urljoin(game_url, safe_rel), verify=verify_ssl, timeout=5)
                    if h.status_code == 200:
                        return fname, cand
                except Exception:
                    pass
                return None

            with ThreadPoolExecutor(max_workers=16) as ex:
                for res in ex.map(_probe_one, to_probe):
                    if res:
                        resolved_bare.add(res[0])
                        discovered.add(res[1])
            if resolved_bare:
                print(f"  [+] Resolved {len(resolved_bare)} progressive audio/video files from game scripts")

        return discovered

    @staticmethod
    def discover_assets(game_url, captured_urls, session, verify_ssl, page_html=None, captured_responses=None, local_folder=None):
        assets = set()
        captured_responses = captured_responses or {}
        print("[*] Ren'Py Web detected. Probing for Ren'Py web package files and progressive catalogs...")

        standard_renpy_files = [
            'game.zip', 'game.zip.001', 'game.zip.002',
            'renpy.js', 'renpy-pre.js', 'renpy.wasm', 'renpy.data',
            'pyapp-data.js', 'pythonhome-data.js',
            'pwa_catalog.json', 'package.json', 'progressive_download.txt',
            'manifest.json', 'service-worker.js', 'index.html.symbols',
            'web-presplash.png', 'web-presplash.jpg',
            'renpy.png', 'icons/icon-192x192.png', 'icons/icon-512x512.png'
        ]

        base_parsed = urlparse(game_url)
        base_dir = os.path.dirname(base_parsed.path)
        if not base_dir.endswith('/'):
            base_dir += '/'

        for url in captured_urls:
            p = urlparse(url)
            if p.netloc == base_parsed.netloc and p.path.startswith(base_dir):
                rel = p.path[len(base_dir):].lstrip('/')
                c = clean_relative_path(rel)
                if c:
                    assets.add(c)

        # Extract icons/manifest/scripts referenced directly in index.html
        if page_html:
            for ref in re.findall(r'<(?:link|script|img)[^>]+(?:href|src)=[\'"]([^\'"]+)[\'"]', page_html, re.I):
                c = clean_relative_path(ref)
                if c:
                    assets.add(c)

        for fname in standard_renpy_files:
            if fname not in assets:
                probe_url = urljoin(game_url, fname)
                try:
                    r = session.head(probe_url, verify=verify_ssl, timeout=5)
                    if r.status_code == 200:
                        print(f"  [+] Found Ren'Py asset: {fname}")
                        assets.add(fname)
                except Exception:
                    pass

        # Extract icons from manifest.json if available
        if 'manifest.json' in assets:
            try:
                r = session.get(urljoin(game_url, "manifest.json"), verify=verify_ssl, timeout=5)
                if r.status_code == 200:
                    mdata = r.json()
                    for icon in mdata.get("icons", []):
                        if isinstance(icon, dict) and icon.get("src"):
                            c = clean_relative_path(icon["src"])
                            if c:
                                assets.add(c)
            except Exception:
                pass

        # 1. Probe & parse pwa_catalog.json (modern Ren'Py 7.5+ / 8+ PWA progressive web builds)
        pwa_count = 0
        pwa_url = urljoin(game_url, "pwa_catalog.json")
        try:
            r = session.get(pwa_url, verify=verify_ssl, timeout=10)
            if r.status_code == 200:
                assets.add("pwa_catalog.json")
                data = r.json()
                files = data.get("files", []) if isinstance(data, dict) else (data if isinstance(data, list) else [])
                for item in files:
                    raw_path = item if isinstance(item, str) else (item.get("url") if isinstance(item, dict) else None)
                    c = clean_relative_path(raw_path.lstrip('/') if isinstance(raw_path, str) else None)
                    if c:
                        assets.add(c)
                        pwa_count += 1
                if pwa_count:
                    print(f"  [+] Discovered {pwa_count} progressive game assets in pwa_catalog.json")
        except Exception:
            pass

        # 2. Probe & parse progressive_download.txt (note: RenPyWeb uses rule lines like '+ image game/**')
        prog_url = urljoin(game_url, "progressive_download.txt")
        try:
            r = session.get(prog_url, verify=verify_ssl, timeout=10)
            if r.status_code == 200:
                assets.add("progressive_download.txt")
                prog_count = 0
                for line in r.text.splitlines():
                    line = line.strip()
                    # Skip comments and RenPyWeb filter rules ('+ type glob', '- type glob')
                    if not line or line.startswith(('#', '+', '-')) or '*' in line:
                        continue
                    c = clean_relative_path(line.lstrip('/'))
                    if c:
                        assets.add(c)
                        prog_count += 1
                if prog_count:
                    print(f"  [+] Discovered {prog_count} progressive assets from progressive_download.txt")
        except Exception:
            pass

        # 3. Probe & parse package.json (Emscripten / pyapp Ren'Py builds)
        pkg_url = urljoin(game_url, "package.json")
        try:
            r = session.get(pkg_url, verify=verify_ssl, timeout=5)
            if r.status_code == 200:
                assets.add("package.json")
                data = r.json()
                for key in ["files", "assets", "preload"]:
                    for item in data.get(key, []):
                        c = clean_relative_path(item.lstrip('/') if isinstance(item, str) else None)
                        if c:
                            assets.add(c)
        except Exception:
            pass

        # 4. Fallback for non-PWA RenPyWeb builds: inspect game.zip (_placeholders/ & .rpyc scripts)
        if pwa_count == 0 and 'game.zip' in assets:
            zip_source = None
            local_zip = os.path.join(local_folder, "game.zip") if local_folder else None
            if local_zip and os.path.exists(local_zip) and zipfile.is_zipfile(local_zip):
                zip_source = local_zip
            else:
                for cap_u, cap_body in captured_responses.items():
                    if urlparse(cap_u).path.endswith('/game.zip') and zipfile.is_zipfile(io.BytesIO(cap_body)):
                        zip_source = io.BytesIO(cap_body)
                        break

            if zip_source is None and session:
                print("  [*] No pwa_catalog.json found; inspecting game.zip for progressive assets...")
                try:
                    r_zip = session.get(urljoin(game_url, "game.zip"), verify=verify_ssl, timeout=60)
                    if r_zip.status_code == 200 and zipfile.is_zipfile(io.BytesIO(r_zip.content)):
                        if local_zip:
                            os.makedirs(os.path.dirname(local_zip), exist_ok=True)
                            part_zip = local_zip + ".part"
                            with open(part_zip, "wb") as f:
                                f.write(r_zip.content)
                            os.replace(part_zip, local_zip)
                            zip_source = local_zip
                        else:
                            zip_source = io.BytesIO(r_zip.content)
                except Exception:
                    pass

            if zip_source is not None:
                zip_assets = RenPyHandler._extract_zip_progressive_assets(zip_source, game_url, session, verify_ssl)
                assets.update(zip_assets)

        return assets

class SugarCubeHandler:
    """Handles SugarCube / Twine games: resolves passages, story graph, choices, and macros."""

    @staticmethod
    def extract_js_object(text, var_name):
        """Finds `var_name = { ... }` or `setup.var_name = { ... }` and parses the first valid non-empty dict."""
        fallback_empty = None
        pattern = r'(?:(?:var|let|const|setup\.)\s*)?(?:\w+\.)*' + re.escape(var_name) + r'\s*=\s*(\{)'
        for m in re.finditer(pattern, text):
            start = m.start(1)
            depth = 0
            in_string = False
            quote_char = ''
            end = -1
            for i in range(start, len(text)):
                ch = text[i]
                if in_string:
                    if ch == quote_char and text[i-1] != '\\':
                        in_string = False
                else:
                    if ch in ('"', "'", '`'):
                        in_string = True
                        quote_char = ch
                    elif ch == '{':
                        depth += 1
                    elif ch == '}':
                        depth -= 1
                        if depth == 0:
                            end = i + 1
                            break
            if end == -1:
                continue
            obj_str = text[start:end]
            parsed = None
            try:
                parsed = json.loads(obj_str)
            except Exception:
                cleaned = re.sub(r'//[^\n]*', '', obj_str)
                cleaned = re.sub(r'/\*.*?\*/', '', cleaned, flags=re.DOTALL)
                cleaned = re.sub(r'(?<=[\{,\n\r\t ])([a-zA-Z0-9_$]+)\s*:', r'"\1":', cleaned)
                cleaned = re.sub(r"'([^'\\]*(?:\\.[^'\\]*)*)'", r'"\1"', cleaned)
                cleaned = re.sub(r',\s*([\}\]])', r'\1', cleaned)
                try:
                    parsed = json.loads(cleaned)
                except Exception:
                    parsed = None
            if isinstance(parsed, dict):
                if parsed:
                    return parsed
                fallback_empty = parsed
        return fallback_empty

    @staticmethod
    def discover_dynamic_assets(html_content, extra_text="", image_prefix="images/"):
        dynamic_assets = set()
        unescaped = html.unescape(html_content)
        combined = unescaped + ("\n" + extra_text if extra_text else "")
        img_base = (image_prefix or "images/").lstrip('/')
        if img_base and not img_base.endswith('/'):
            img_base += '/'

        # 1. Look for character/entity count pools (e.g. npcPools)
        pool_vars = re.findall(r'(?:setup\.)?(\w*Pools?)\s*=\s*\{', combined)
        for p_var in set(pool_vars):
            pool_dict = SugarCubeHandler.extract_js_object(combined, p_var)
            if isinstance(pool_dict, dict):
                base_category = p_var.replace("Pools", "").replace("pools", "").replace("Pool", "").replace("pool", "")
                base_category = "Tribe" if "tribe" in base_category.lower() else (base_category.capitalize() or "NPC")
                for origin, data in pool_dict.items():
                    if isinstance(data, dict):
                        o_lower = origin.lower()
                        m_count = data.get("maleImgCount", 0) or data.get("maleCount", 0)
                        f_count = data.get("femaleImgCount", 0) or data.get("femaleCount", 0)
                        gen_count = data.get("imgCount", 0) or data.get("count", 0)
                        for i in range(1, int(m_count) + 1):
                            dynamic_assets.add(f"images/NPC/{base_category}/male/{o_lower}/{i}.webp")
                        for i in range(1, int(f_count) + 1):
                            dynamic_assets.add(f"images/NPC/{base_category}/female/{o_lower}/{i}.webp")
                        for i in range(1, int(gen_count) + 1):
                            dynamic_assets.add(f"images/NPC/{base_category}/{o_lower}/{i}.webp")

        # 2. Look for structured scene/action dictionaries (e.g. SugarCube.setup.actions)
        act_obj = SugarCubeHandler.extract_js_object(combined, "actions")
        if isinstance(act_obj, dict):
            for morph, locs in act_obj.items():
                if not isinstance(locs, dict):
                    continue
                for loc, acts in locs.items():
                    if not isinstance(acts, dict):
                        continue
                    for act_name, files in acts.items():
                        if isinstance(files, list):
                            for fn in files:
                                if isinstance(fn, str) and '.' in fn:
                                    rel = f"{img_base}actions/{morph}/{loc}/{act_name}/{fn}".replace('//', '/')
                                    c = clean_relative_path(rel)
                                    if c:
                                        dynamic_assets.add(c)

        # 3. Look for structured portrait count dictionaries (e.g. SugarCube.setup.portraits)
        port_obj = SugarCubeHandler.extract_js_object(combined, "portraits")
        if isinstance(port_obj, dict):
            port_dir = "custom_portraits/" if "custom_portraits/" in combined else ("portraits/" if "portraits/" in combined else "")
            if port_dir:
                for group, sub_dict in port_obj.items():
                    if not isinstance(sub_dict, dict):
                        continue
                    for sub_key, count in sub_dict.items():
                        if isinstance(count, (int, float)) and 0 < int(count) <= 1000:
                            for idx in range(1, int(count) + 1):
                                c = clean_relative_path(f"{img_base}{port_dir}{group}/{sub_key}/{idx}.png")
                                if c:
                                    dynamic_assets.add(c)

        # 4. Scoped dynamic concatenation, loop, array, helper-prefix, and template-literal expansion
        ext_pattern = '|'.join(sorted(PURE_MEDIA_EXTENSIONS, key=len, reverse=True))
        std_media_prefixes = (
            'images/', 'img/', 'videos/', 'video/', 'sounds/', 'sound/', 'audio/',
            'media/', 'assets/', 'ressources/', 'resource/', 'resources/', 'res/',
            'pictures/', 'pics/', 'characters/', 'scenes/', 'cg/'
        )

        # Build clean lexical scopes (each passage + each script block + imported JS)
        scopes = []
        for pm in re.finditer(r'<tw-passagedata[^>]*>(.*?)</tw-passagedata>', html_content, re.DOTALL | re.I):
            scopes.append(html.unescape(pm.group(1)))
        for sm in re.finditer(r'<script[^>]*>(.*?)</script>', html_content, re.DOTALL | re.I):
            s_body = sm.group(1)
            # Exclude huge Twine passage container or SugarCube core engine bundle
            if len(s_body) > 1000 and '<tw-passagedata' not in s_body and 'SugarCube (v' not in s_body[:1500]:
                scopes.append(html.unescape(s_body))
        if extra_text:
            scopes.append(extra_text)
        if not scopes:
            scopes = [combined]

        # Collect global setup/object properties and helper root wrappers (e.g. `imgPath(rel) { var base = "img/" + rel; }`)
        global_prop_vals = {}
        for mv in re.finditer(r'\b([A-Za-z_]\w*)\s*:\s*[\'"]([A-Za-z0-9_./-]{1,60})[\'"]', combined):
            p_name, p_val = mv.group(1), mv.group(2).strip()
            if p_name in ('cat', 'icon', 'title', 'desc', 'caption', 'note', 'text', 't', 'c', 'h', 's', 'l', 'old', 'new', 'err', 'prompt', 'name'):
                continue
            vals_list = global_prop_vals.setdefault(p_name, [])
            if p_val not in vals_list and len(vals_list) < 150:
                vals_list.append(p_val)

        helper_roots = set()
        for mh in re.finditer(r'(?:var|let|const)\s+\w+\s*=\s*[\'"]([a-zA-Z0-9_-]+/)[\'"]\s*\+\s*\w+', combined):
            hr = mh.group(1).lstrip('/')
            if hr.lower().startswith(std_media_prefixes):
                helper_roots.add(hr)

        # Single O(N) pass collecting $storyVar string values and State.variables.<var> array assignments
        global_story_vars = {}
        def _add_global_sv(sv_name, val):
            if not sv_name:
                return
            lst = global_story_vars.setdefault(sv_name, [])
            if val not in lst and len(lst) < 50:
                lst.append(val)

        for mv in re.finditer(r'(?:<<set\s+\$([A-Za-z_]\w*)\s+to|\$([A-Za-z_]\w*)\s*(?:=|===|==|to|is)|State\.variables\.([A-Za-z_]\w*)\s*=)\s*[\'"]([A-Za-z0-9_./-]{0,40})[\'"]', combined):
            sv_n = '$' + (mv.group(1) or mv.group(2) or mv.group(3))
            _add_global_sv(sv_n, mv.group(4))

        # Propagate array choices assigned to State.variables.<var> inside individual scopes (e.g. `outcomes = [...]; resultKey = outcomes[idx]; State.variables.x = resultKey`)
        for sc in scopes:
            if 'State.variables.' not in sc or '[' not in sc:
                continue
            sc_arrays = {}
            for ma in re.finditer(r'(?:const|let|var)\s+([A-Za-z_]\w*)\s*=\s*\[([^\]]{1,1000})\]', sc):
                sc_arrays[ma.group(1)] = re.findall(r'[\'"]([A-Za-z0-9_./-]{1,40})[\'"]', ma.group(2))
            sc_arr_vars = {}
            for mav in re.finditer(r'(?:const|let|var)\s+([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)(?:\.random\(\)|\[)', sc):
                if mav.group(2) in sc_arrays:
                    sc_arr_vars[mav.group(1)] = sc_arrays[mav.group(2)]
            for m_sv in re.finditer(r'State\.variables\.([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)\b', sc):
                sv_n = '$' + m_sv.group(1)
                src = m_sv.group(2)
                for val in sc_arr_vars.get(src, []) or sc_arrays.get(src, []):
                    _add_global_sv(sv_n, val)

        def _collect_scope_bindings(scope_text):
            vars_map = {}
            arrays_map = {}
            obj_props = {}

            def _add_var(vname, val):
                if not vname:
                    return
                lst = vars_map.setdefault(vname, [])
                if val not in lst and len(lst) < 60:
                    lst.append(val)

            # Array literals: const/let/var arr = ['a', 'b'] or <<set _arr to ['a', 'b']>>
            for ma in re.finditer(r'(?:(?:const|let|var)\s+|<<set\s+)([$_A-Za-z][\w$]*)\s*(?:=|to)\s*\[([^\]]{1,2000})\]', scope_text):
                aname = ma.group(1)
                items = re.findall(r'[\'"]([A-Za-z0-9_./-]{1,60})[\'"]', ma.group(2))
                if items:
                    arr_list = arrays_map.setdefault(aname, [])
                    for it in items:
                        if it not in arr_list and len(arr_list) < 80:
                            arr_list.append(it)

            # Array .push("a", "b", ...)
            for mp in re.finditer(r'([$_A-Za-z][\w$]*)\.push\(([^)\r\n]{1,1000})\)', scope_text):
                aname = mp.group(1)
                args_str = mp.group(2)
                if '+' in args_str or '(' in args_str:
                    continue
                items = re.findall(r'[\'"]([A-Za-z0-9_./-]{1,60})[\'"]', args_str)
                if items:
                    arr_list = arrays_map.setdefault(aname, [])
                    for it in items:
                        if it not in arr_list and len(arr_list) < 80:
                            arr_list.append(it)

            # Bounded numeric loops: for (let i = 1; i <= 13; i++) and <<for _i to 1; _i <= 50; _i++>>
            for ml in re.finditer(r'for\s*\(\s*(?:let|var|const)?\s*([A-Za-z_$][\w$]*)\s*=\s*(\d+)\s*;\s*\1\s*(<=|<)\s*(\d+)\b', scope_text):
                vname, lo, op, hi = ml.group(1), int(ml.group(2)), ml.group(3), int(ml.group(4))
                hi_incl = hi if op == '<=' else hi - 1
                if 0 <= lo <= hi_incl and (hi_incl - lo) <= 60:
                    for n in range(lo, hi_incl + 1):
                        _add_var(vname, str(n))

            for ml in re.finditer(r'<<for\s+([$_][A-Za-z0-9_]+)\s+to\s+(\d+)\s*;\s*\1\s*(?:<=|lte|<|lt)\s*(\d+)\b', scope_text):
                vname, lo, hi = ml.group(1), int(ml.group(2)), int(ml.group(3))
                if 0 <= lo <= hi and (hi - lo) <= 60:
                    for n in range(lo, hi + 1):
                        _add_var(vname, str(n))

            # Ternary assignments: const pre = cond ? "rn" : "an"
            for mt in re.finditer(r'(?:(?:const|let|var)\s+|<<set\s+)([$_A-Za-z][\w$]*)\s*(?:=|to)\s*[^;?\r\n]+\?\s*[\'"]([A-Za-z0-9_./-]{0,40})[\'"]\s*:\s*[\'"]([A-Za-z0-9_./-]{0,40})[\'"]', scope_text):
                _add_var(mt.group(1), mt.group(2))
                _add_var(mt.group(1), mt.group(3))

            # Direct string/numeric assignments: var x = "abc" / <<set _x to "abc">>
            for ms in re.finditer(r'(?:(?:const|let|var)\s+|<<set\s+)([$_A-Za-z][\w$.]*)\s*(?:=|to)\s*[\'"]([A-Za-z0-9_./-]{0,60})[\'"]', scope_text):
                _add_var(ms.group(1), ms.group(2))

            # Conditional comparisons: if ($var is "abc") / x === "abc"
            for mc in re.finditer(r'([$_A-Za-z][\w$.]*)\s*(?:is|===|==)\s*[\'"]([A-Za-z0-9_./-]{1,40})[\'"]', scope_text):
                _add_var(mc.group(1), mc.group(2))

            # Propagate array random()/index selections: $cur = _arr.random() or arr[...] or State.variables.foo = arr[...]
            for mr in re.finditer(r'(?:(?:const|let|var)\s+|<<set\s+)?(?:State\.variables\.([A-Za-z_]\w*)|([$_A-Za-z][\w$.]*))\s*(?:=|to)\s*([$_A-Za-z][\w$]*)(?:\.random\(\)|\[[^\]]+\])', scope_text):
                dst_v = ('$' + mr.group(1)) if mr.group(1) else mr.group(2)
                src_arr = mr.group(3)
                for it in arrays_map.get(src_arr, []):
                    _add_var(dst_v, it)
                # Follow one-hop alias if src_arr is assigned from another var, e.g. resultKey = outcomes[idx]; State.variables.x = resultKey
            for ms_alias in re.finditer(r'State\.variables\.([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)\s*;', scope_text):
                dst_v, src_v = '$' + ms_alias.group(1), ms_alias.group(2)
                for sv in vars_map.get(src_v, []):
                    _add_var(dst_v, sv)

            # Collect JS object keys where values look like sprites/assets or nested objects (e.g. sprites: { walk_down: ..., idle_down: ... })
            for m_sp in re.finditer(r'\bsprites\s*:\s*\{([^}]{1,1500})\}', scope_text):
                for sk in re.findall(r'\b([A-Za-z0-9_-]{2,30})\s*:', m_sp.group(1)):
                    for kv in ('spriteName', 'sprite', 'key', 'name'):
                        if kv in scope_text:
                            _add_var(kv, sk)

            # Simple prefix+index variable derivations: <<set _itemID to "item" + _i>>
            for md in re.finditer(r'(?:(?:const|let|var)\s+|<<set\s+)([$_A-Za-z][\w$]*)\s*(?:=|to)\s*[\'"]([A-Za-z0-9_-]{1,24})[\'"]\s*\+\s*([$_A-Za-z][\w$]*)\b', scope_text):
                dst_v, pfx_lit, src_v = md.group(1), md.group(2), md.group(3)
                for sv in vars_map.get(src_v, []):
                    _add_var(dst_v, pfx_lit + sv)

            # Call-site arguments for helper functions in the same scope: function getImg(name, type) { ... }
            for mf in re.finditer(r'function\s+([A-Za-z_]\w*)\s*\(([^)]+)\)', scope_text):
                fname = mf.group(1)
                params = [p.strip() for p in mf.group(2).split(',') if p.strip()]
                if not params or len(params) > 4:
                    continue
                for mcall in re.finditer(r'\b' + re.escape(fname) + r'\s*\(([^()\r\n]{1,200})\)', scope_text):
                    raw_args = [a.strip() for a in mcall.group(1).split(',')]
                    if len(raw_args) != len(params):
                        continue
                    for param_name, arg_expr in zip(params, raw_args):
                        m_q = re.match(r'^[\'"]([A-Za-z0-9_./-]{1,60})[\'"]$', arg_expr)
                        if m_q:
                            _add_var(param_name, m_q.group(1))
                        elif re.match(r'^[A-Za-z_]\w*\s*\+\s*\d+$', arg_expr):
                            # e.g. i + 1 over data array
                            pass
                        elif '.' in arg_expr:
                            prop_k = arg_expr.split('.')[-1].strip()
                            for pv in obj_props.get(prop_k, []) or global_prop_vals.get(prop_k, []):
                                _add_var(param_name, pv)

            # Local object properties in scope: prop: "val"
            for mv in re.finditer(r'\b([A-Za-z_]\w*)\s*:\s*[\'"]([A-Za-z0-9_./-]{1,60})[\'"]', scope_text):
                pn, pv = mv.group(1), mv.group(2).strip()
                if pn in ('cat', 'icon', 'title', 'desc', 'caption', 'note', 'text', 't', 'c', 'h', 's', 'l', 'old', 'new', 'err', 'prompt'):
                    continue
                if pn == 'name' and (' ' in pv or len(pv) > 25):
                    continue
                lst = obj_props.setdefault(pn, [])
                if pv not in lst and len(lst) < 120:
                    lst.append(pv)

            # Variable aliases like `var idx = i;` or `<<set _act to $selected_outcome>>`
            for mal in re.finditer(r'(?:\b(?:var|let|const)\s+([A-Za-z_]\w*)\s*=|<<set\s+([$_A-Za-z]\w*)\s+to)\s*([$_A-Za-z][\w$]*)\s*(?:;|>>)', scope_text):
                dst_v = mal.group(1) or mal.group(2)
                src_v = mal.group(3)
                if src_v in vars_map:
                    for sv in vars_map[src_v]:
                        _add_var(dst_v, sv)
                elif src_v in global_story_vars:
                    for sv in global_story_vars[src_v]:
                        _add_var(dst_v, sv)

            # Re-run function call arg propagation now that obj_props & vars_map are populated
            fn_defs = list(re.finditer(r'(?:function\s+([A-Za-z_]\w*)|(?:window\.|setup\.|(?:var|let|const)\s+)([A-Za-z_]\w*)\s*=\s*function)\s*\(([^)]+)\)', scope_text))
            for mf in fn_defs:
                fname = mf.group(1) or mf.group(2)
                params = [p.strip() for p in mf.group(3).split(',') if p.strip()]
                if not params or len(params) > 4:
                    continue
                for mcall in re.finditer(r'\b' + re.escape(fname) + r'\s*\(([^()\r\n]{1,200})\)', scope_text):
                    raw_args = [a.strip() for a in mcall.group(1).split(',')]
                    if len(raw_args) != len(params):
                        continue
                    for param_name, arg_expr in zip(params, raw_args):
                        m_prop_arg = re.match(r'^[\w$.\[\]]+\.([A-Za-z_]\w*)$', arg_expr)
                        if m_prop_arg:
                            pk = m_prop_arg.group(1)
                            for pv in obj_props.get(pk, []) or global_prop_vals.get(pk, []):
                                _add_var(param_name, pv)
                        elif re.match(r'^[\w$]+\s*\+\s*1$', arg_expr):
                            for n in range(1, 21):
                                _add_var(param_name, str(n))
                        elif arg_expr in vars_map:
                            for sv in vars_map[arg_expr]:
                                _add_var(param_name, sv)

            # Common numeric count props like `count: 10` or `for (var i = 1; i <= g.count; i++)`
            for mcnt in re.finditer(r'\bcount\s*:\s*(\d+)\b', scope_text):
                hi = int(mcnt.group(1))
                if 1 <= hi <= 40:
                    for idx_v in ('i', 'idx', '_i', 'num'):
                        if idx_v in scope_text:
                            for n in range(1, hi + 1):
                                _add_var(idx_v, str(n))
            for mcnt_loop in re.finditer(r'for\s*\(\s*(?:var|let|const)?\s*([A-Za-z_]\w*)\s*=\s*(\d+)\s*;\s*\1\s*<=\s*[A-Za-z_$][\w$]*\.count\b', scope_text):
                lv, lo = mcnt_loop.group(1), int(mcnt_loop.group(2))
                max_c = max((int(x) for x in global_prop_vals.get('count', []) if x.isdigit()), default=15)
                if 0 <= lo <= min(max_c, 30):
                    for n in range(lo, min(max_c, 30) + 1):
                        _add_var(lv, str(n))
                        if 'idx' in scope_text:
                            _add_var('idx', str(n))

            return vars_map, arrays_map, obj_props

        def _split_plus_expr(expr_line):
            parts = []
            buf = []
            in_q = None
            paren_depth = 0
            for ch in expr_line:
                if in_q:
                    buf.append(ch)
                    if ch == in_q and (len(buf) < 2 or buf[-2] != '\\'):
                        in_q = None
                else:
                    if ch in ('"', "'", '`'):
                        in_q = ch
                        buf.append(ch)
                    elif ch == '(':
                        paren_depth += 1
                        buf.append(ch)
                    elif ch == ')':
                        paren_depth = max(0, paren_depth - 1)
                        buf.append(ch)
                    elif ch == '+' and paren_depth == 0:
                        parts.append(''.join(buf).strip())
                        buf = []
                    else:
                        buf.append(ch)
            if buf:
                parts.append(''.join(buf).strip())
            return parts

        def _resolve_token_options(tok, vars_map, obj_props, scope_text):
            tok = tok.strip()
            if not tok:
                return []
            # Skip known runtime CDN prefix expressions so relative path stays clean
            if re.match(r'^(?:setup|S|SugarCube\.setup)\.(?:Image|Video|Sound)Path$|^(?:_urlPre|_urlSuf)$', tok):
                return [""]
            # Quoted literal
            m_q = re.match(r'^([\'"])(.*?)\1$', tok)
            if m_q:
                return [m_q.group(2)]
            # Strip trailing .toLowerCase() / .toUpperCase() / .toUpperFirst()
            tok_clean = re.sub(r'\.(?:toLowerCase|toUpperCase|toUpperFirst|trim)\(\)$', '', tok)
            # Inline ternary (cond ? "a" : "b")
            m_ter = re.match(r'^\(?[^?()]+\?\s*[\'"]([A-Za-z0-9_./-]{0,30})[\'"]\s*:\s*[\'"]([A-Za-z0-9_./-]{0,30})[\'"]\)?$', tok_clean)
            if m_ter:
                return list(dict.fromkeys([m_ter.group(1), m_ter.group(2)]))
            # random(a, b) or randomInteger(a, b)
            m_rnd = re.match(r'^(?:random|randomInteger)\(\s*(\d+)\s*,\s*(\d+)\s*\)$', tok_clean, re.I)
            if m_rnd:
                lo, hi = int(m_rnd.group(1)), int(m_rnd.group(2))
                if 0 <= hi - lo <= 100:
                    return [str(n) for n in range(lo, hi + 1)]
            # (1 + Math.floor(Math.random() * N)) or Math.floor(Math.random() * N) + 1
            m_mr1 = re.match(r'^\(?\s*1\s*\+\s*Math\.floor\(\s*Math\.random\(\)\s*\*\s*(\d+)\s*\)\s*\)?$', tok_clean)
            if m_mr1:
                n = int(m_mr1.group(1))
                if 1 <= n <= 50:
                    return [str(i) for i in range(1, n + 1)]
            # Property access obj.prop -> scope obj_props then global_prop_vals
            m_prop = re.match(r'^[A-Za-z_$][\w$]*\.([A-Za-z_]\w*)$', tok_clean)
            if m_prop:
                pk = m_prop.group(1)
                vals = obj_props.get(pk) or global_prop_vals.get(pk) or []
                if '.toLowerCase()' in tok:
                    vals = [v.lower() for v in vals]
                elif '.toUpperCase()' in tok:
                    vals = [v.upper() for v in vals]
                return vals[:80]
            # Direct variable lookup
            if tok_clean in vars_map:
                vals = vars_map[tok_clean]
                if '.toLowerCase()' in tok:
                    vals = [v.lower() for v in vals]
                elif '.toUpperCase()' in tok:
                    vals = [v.upper() for v in vals]
                return vals[:60]
            # Case-insensitive or bare-underscore lookup fallback in global or scope
            if re.match(r'^[\$A-Za-z_][\w$.]*$', tok_clean):
                # Check if bare loop var i without explicit for-header bound
                if tok_clean in ('i', '_i', 'idx', 'num') and tok_clean not in vars_map:
                    return []
                # Fallback: check precomputed global $storyVars lookup (O(1))
                if tok_clean in global_story_vars:
                    found = list(global_story_vars[tok_clean])
                    if '.toLowerCase()' in tok:
                        found = [v.lower() for v in found]
                    elif '.toUpperCase()' in tok:
                        found = [v.upper() for v in found]
                    return found
            return []

        def _expand_options_product(slot_lists, limit=400):
            total = 1
            for s in slot_lists:
                if not s:
                    return []
                total *= len(s)
                if total > limit:
                    return []
            res = [""]
            for s in slot_lists:
                res = [pfx + opt for pfx in res for opt in s]
            return res

        def _extract_concat_branches(raw_expr):
            expr = re.sub(r'^.*?(?:=|return|@?src\s*=|<<(?:set|print)\s+[^\'"`(+]+(?:to)?)\s*', '', raw_expr.strip(), flags=re.I)
            expr = expr.strip(' \t')
            # Strip trailing backtick or parens from SugarCube macro args like <<sceneImg `"img/..." + x + ".webp"` ...>>
            if expr.startswith('`') and expr.endswith('`'):
                expr = expr[1:-1].strip()
            # Peel leading function wrapper calls like push(...) or getImagePath(...)
            for _ in range(3):
                m_fn = re.match(r'^[A-Za-z_$][\w$.]*\((.*)\)$', expr)
                if m_fn:
                    expr = m_fn.group(1).strip()
                    continue
                m_open_fn = re.match(r'^[A-Za-z_$][\w$.]*\((.+)$', expr)
                if m_open_fn and expr.count('(') > expr.count(')'):
                    expr = m_open_fn.group(1).strip()
                    continue
                if expr.startswith('`') and expr.endswith('`'):
                    expr = expr[1:-1].strip()
                    continue
                break

            # Split top-level ternary (cond ? branchA : branchB) outside quotes/parens
            def _find_top_level_char(s, target_ch):
                q = None
                pd = 0
                for idx_c, ch in enumerate(s):
                    if q:
                        if ch == q and (idx_c == 0 or s[idx_c - 1] != '\\'):
                            q = None
                    else:
                        if ch in ('"', "'", '`'):
                            q = ch
                        elif ch == '(':
                            pd += 1
                        elif ch == ')':
                            pd = max(0, pd - 1)
                        elif ch == target_ch and pd == 0:
                            return idx_c
                return -1

            branches = []
            q_idx = _find_top_level_char(expr, '?')
            if q_idx != -1:
                rest = expr[q_idx + 1:].strip()
                c_idx = _find_top_level_char(rest, ':')
                if c_idx != -1:
                    branches = [rest[:c_idx].strip(), rest[c_idx + 1:].strip()]
            if not branches:
                branches = [expr]

            cleaned = []
            for b in branches:
                b = b.strip()
                while len(b) >= 2 and ((b[0] == '(' and b[-1] == ')') or (b[0] == '`' and b[-1] == '`')):
                    b = b[1:-1].strip()
                if b and '+' in b:
                    cleaned.append(b)
            return cleaned

        # Run scoped discovery across every passage/script scope
        ext_tail_re = re.compile(r'([^\r\n;={}`]*?\+\s*(?:[\'"][^\'"\r\n]*?\.(?:' + ext_pattern + r')(?:\?[^\'"]*)?[\'"]))', re.I)
        bt_concat_re = re.compile(r'`([^`\r\n]*?\+\s*[\'"][^\'"\r\n]*?\.(?:' + ext_pattern + r')[\'"])`', re.I)
        for scope_text in scopes:
            if '.' not in scope_text:
                continue
            vars_map, arrays_map, obj_props = _collect_scope_bindings(scope_text)

            # Collect folder base prefixes mentioned in this scope (e.g. "img/scenes/chapter1/", "characters/avatars/")
            scope_dirs = set()
            for md in re.finditer(r'[\'"]([A-Za-z0-9_./-]+/)[\'"]', scope_text):
                d_str = md.group(1).lstrip('/')
                if d_str.startswith(('http://', 'https://', 'data:', '//')):
                    continue
                if d_str.lower().startswith(std_media_prefixes):
                    scope_dirs.add(d_str)
                elif any(d_str.lower().startswith(sub) for sub in ('locked/', 'scenes/', 'headshots/', 'portraits/', 'characters/', 'avatars/', 'sprites/', 'bg/', 'ui/', 'cg/', 'events/')) and helper_roots:
                    for hr in helper_roots:
                        scope_dirs.add(hr + d_str)

            # Multi-part `+` concatenation chains ending in a media extension (normal + backtick-wrapped SugarCube args)
            expr_matches = [m.group(1) for m in bt_concat_re.finditer(scope_text)] + [m.group(1) for m in ext_tail_re.finditer(scope_text)]
            for m_raw in expr_matches:
                for raw_expr in _extract_concat_branches(m_raw):
                    parts = _split_plus_expr(raw_expr)
                    if len(parts) < 2 or len(parts) > 7:
                        continue
                    slot_lists = [_resolve_token_options(pt, vars_map, obj_props, scope_text) for pt in parts]
                    expanded = _expand_options_product(slot_lists, limit=400)
                    for cand in expanded:
                        cand_clean = cand.split('?')[0].split('#')[0].replace('//', '/').lstrip('/')
                        if '/' in cand_clean:
                            # Handle helper-prefixed paths like "locked/riley/selfies/..." when helper prepends "img/"
                            if not cand_clean.lower().startswith(std_media_prefixes) and helper_roots:
                                for hr in helper_roots:
                                    c_hr = clean_relative_path(hr + cand_clean)
                                    if c_hr:
                                        dynamic_assets.add(c_hr)
                            c = clean_relative_path(cand_clean)
                            if c:
                                dynamic_assets.add(c)
                        else:
                            # Bare filename generated inside scope (e.g. "rn" + i + ".webp"): combine with scope media directories
                            for sd in scope_dirs:
                                c = clean_relative_path(sd + cand_clean)
                                if c:
                                    dynamic_assets.add(c)

            # Template literals inside scope: `img/.../${var}-...webp`
            tmpl_regex = re.compile(r'`([^`\r\n]{3,260}\.(?:' + ext_pattern + r'))`', re.I)
            for tm in tmpl_regex.finditer(scope_text):
                raw_tmpl = tm.group(1).strip()
                if '${' not in raw_tmpl or '<' in raw_tmpl or '>' in raw_tmpl or raw_tmpl.startswith(('http://', 'https://')):
                    continue
                placeholders = list(re.finditer(r'\$\{([^}\r\n]+)\}', raw_tmpl))
                if not placeholders or len(placeholders) > 4:
                    continue
                options_per_slot = []
                possible = True
                for ph in placeholders:
                    expr = ph.group(1).strip()
                    slot_opts = _resolve_token_options(expr, vars_map, obj_props, scope_text)
                    if not slot_opts and ('?' in expr or ':' in expr):
                        lits = re.findall(r'[\'"]([A-Za-z0-9_./-]{0,40})[\'"]', expr)
                        slot_opts = list(dict.fromkeys(lits))
                    if "" in slot_opts:
                        slot_opts.remove("")
                        slot_opts.insert(0, "")
                    if not slot_opts:
                        possible = False
                        break
                    options_per_slot.append(slot_opts)
                if not possible:
                    continue
                total_combos = 1
                for opts in options_per_slot:
                    total_combos *= len(opts)
                    if total_combos > 400:
                        possible = False
                        break
                if not possible:
                    continue
                expanded = [raw_tmpl]
                for ph, opts in zip(placeholders, options_per_slot):
                    token = ph.group(0)
                    expanded = [b.replace(token, o, 1) for b in expanded for o in opts]
                for cand in expanded:
                    c = clean_relative_path(cand.replace('//', '/'))
                    if c:
                        dynamic_assets.add(c)

            # Single-quoted helper-root relative calls with property values, e.g. artPath("locked/riley/joi/" + g.still) or imgPath(...)
            # Already handled above when `+` concat runs, plus check bare object property media files paired with scope dirs
            for prop_k in ('still', 'file', 'img', 'sprite', 'image'):
                if prop_k in obj_props:
                    for pv in obj_props[prop_k]:
                        if '.' in pv and pv.rsplit('.', 1)[-1].lower() in PURE_MEDIA_EXTENSIONS:
                            if '/' in pv:
                                c = clean_relative_path(pv)
                                if c:
                                    dynamic_assets.add(c)
                            else:
                                for sd in scope_dirs:
                                    c = clean_relative_path(sd + pv)
                                    if c:
                                        dynamic_assets.add(c)

        # 5. Look for explicit img/video properties in setup or object presets
        for m in re.finditer(r'(?:img|video|profile|fight|image|bg|sound|audio)\s*:\s*[\'"]([^\'"\r\n\t<>]+)[\'"]', combined):
            val = m.group(1).strip()
            if "." in val and ("/" in val or any(val.lower().endswith(ext) for ext in ['.webp', '.png', '.jpg', '.webm', '.mp4', '.ogg', '.mp3'])):
                dynamic_assets.add(val.replace('\\', '/').lstrip('/'))

        return dynamic_assets

    @staticmethod
    def _extract_replace_transforms(combined_text):
        """Detects path variant .replace() transforms (e.g. `-real`, `/real/`)."""
        ext_suffixes = []   # list of (ext_or_none, suffix) e.g. (None, '-real'), ('.webp', '-real')
        dir_swaps = []      # list of (src_dir, dst_dir) e.g. ('img/headshots/', 'img/headshots/real/')
        seen_suf = set()
        seen_dir = set()

        # Regex extension suffix insertion: .replace(/(\.[a-z]+)/i, "-real$1") or .replace(/\.webp$/, "-real.webp")
        for m in re.finditer(r'\.replace\(\s*/\(\\?\.[a-zA-Z0-9\[\]_-]+\)/[a-z]*\s*,\s*[\'"]([A-Za-z0-9_-]{1,20})\$1[\'"]\s*\)', combined_text):
            suf = m.group(1)
            if (None, suf) not in seen_suf:
                seen_suf.add((None, suf))
                ext_suffixes.append((None, suf))

        for m in re.finditer(r'\.replace\(\s*/\\(\.[a-z]{2,5})\$?/[a-z]*\s*,\s*[\'"]([A-Za-z0-9_-]{1,20})(\.[a-z]{2,5})[\'"]\s*\)', combined_text, re.I):
            ext, suf, ext2 = m.group(1).lower(), m.group(2), m.group(3).lower()
            if ext == ext2 and (ext, suf) not in seen_suf:
                seen_suf.add((ext, suf))
                ext_suffixes.append((ext, suf))

        # Literal extension suffix insertion: .replace(".webp", "-real.webp")
        for m in re.finditer(r'\.replace\(\s*[\'"](\.[a-z]{2,5})[\'"]\s*,\s*[\'"]([A-Za-z0-9_-]{1,20})\1[\'"]\s*\)', combined_text, re.I):
            ext, suf = m.group(1).lower(), m.group(2)
            if (ext, suf) not in seen_suf:
                seen_suf.add((ext, suf))
                ext_suffixes.append((ext, suf))

        # Directory path swaps: .replace("img/headshots/", "img/headshots/real/")
        for m in re.finditer(r'\.replace\(\s*[\'"]([A-Za-z0-9_./-]+/)[\'"]\s*,\s*[\'"]([A-Za-z0-9_./-]+/)[\'"]\s*\)', combined_text):
            src_d, dst_d = m.group(1).lstrip('/'), m.group(2).lstrip('/')
            if src_d != dst_d and (src_d, dst_d) not in seen_dir:
                seen_dir.add((src_d, dst_d))
                dir_swaps.append((src_d, dst_d))

        return ext_suffixes, dir_swaps

    @staticmethod
    def _apply_replace_transforms(assets_list, ext_suffixes, dir_swaps):
        """Generates variant paths for discovered assets based on detected .replace() rules."""
        if not ext_suffixes and not dir_swaps:
            return []
        variants = []
        seen = set(assets_list)
        img_exts = ('.png', '.jpg', '.jpeg', '.webp', '.gif', '.avif')
        for rel in assets_list:
            rel_lower = rel.lower()
            if '/' not in rel:
                continue
            for src_d, dst_d in dir_swaps:
                if rel.startswith(src_d):
                    cand = dst_d + rel[len(src_d):]
                    if cand not in seen:
                        seen.add(cand)
                        variants.append(cand)
            if rel_lower.endswith(img_exts):
                stem, ext = os.path.splitext(rel)
                for target_ext, suf in ext_suffixes:
                    if target_ext and ext.lower() != target_ext:
                        continue
                    if stem.lower().endswith(suf.lower()):
                        continue
                    cand = f"{stem}{suf}{ext}"
                    if cand not in seen:
                        seen.add(cand)
                        variants.append(cand)
        return variants

    @staticmethod
    def parse_story(html_content, game_url, metadata, session=None, verify_ssl=True):
        discovered_assets = []
        external_assets = {}
        unescaped = html.unescape(html_content)

        image_prefix = ""
        sound_prefix = ""
        video_prefix = ""

        setup_meta = metadata.get("metadata", {}).get("setup", {}) if isinstance(metadata, dict) else {}
        if setup_meta:
            if setup_meta.get("ImagePath"):
                image_prefix = setup_meta["ImagePath"].lstrip('/')
            if setup_meta.get("SoundPath"):
                sound_prefix = setup_meta["SoundPath"].lstrip('/')
            if setup_meta.get("VideoPath"):
                video_prefix = setup_meta["VideoPath"].lstrip('/')

        m_img = re.search(r'(?:setup\.ImagePath|window\.imageBaseUrl|imageBaseUrl)\s*=\s*(?:setup\.Path\s*\+\s*)?[\'"]([^\'"]*)[\'"]', unescaped, re.I)
        if m_img:
            image_prefix = m_img.group(1).lstrip('/')

        m_vid = re.search(r'(?:setup\.VideoPath|window\.videoBaseUrl|videoBaseUrl)\s*=\s*(?:setup\.Path\s*\+\s*)?[\'"]([^\'"]*)[\'"]', unescaped, re.I)
        if m_vid:
            video_prefix = m_vid.group(1).lstrip('/')

        m_snd = re.search(r'(?:setup\.SoundPath|window\.soundBaseUrl|window\.audioBaseUrl|soundBaseUrl|audioBaseUrl)\s*=\s*(?:setup\.Path\s*\+\s*)?[\'"]([^\'"]*)[\'"]', unescaped, re.I)
        if m_snd:
            sound_prefix = m_snd.group(1).lstrip('/')

        for pfx_name, pfx_val in [("image_prefix", image_prefix), ("video_prefix", video_prefix), ("sound_prefix", sound_prefix)]:
            if pfx_val and not pfx_val.endswith('/'):
                if pfx_name == "image_prefix":
                    image_prefix = pfx_val + '/'
                elif pfx_name == "video_prefix":
                    video_prefix = pfx_val + '/'
                else:
                    sound_prefix = pfx_val + '/'

        print(f"[+] SugarCube Setup paths -> imagePrefix: '{image_prefix}', videoPrefix: '{video_prefix}', soundPrefix: '{sound_prefix}'")

        # Fetch dynamically imported local scripts (e.g. importScripts(setup.Path + "js/actions.js?v=..."))
        extra_script_texts = []
        imported_script_paths = []
        for m in re.finditer(r'importScripts\s*\(\s*(?:setup\.Path\s*\+\s*)?[\'"]([^\'"]+\.js(?:\?[^\'"]*)?)[\'"]', unescaped, re.I):
            raw_js = m.group(1).split('?')[0].split('#')[0].lstrip('/')
            c_js = clean_relative_path(raw_js)
            if c_js and c_js not in imported_script_paths:
                imported_script_paths.append(c_js)
        for m in re.finditer(r'<script[^>]+src=[\'"]([^\'"]+)[\'"]', html_content, re.I):
            c_js = clean_relative_path(m.group(1).strip())
            if c_js and c_js.lower().endswith('.js') and c_js not in imported_script_paths:
                imported_script_paths.append(c_js)

        if session and imported_script_paths:
            for js_rel in imported_script_paths[:20]:
                try:
                    rj = session.get(urljoin(game_url, quote(js_rel, safe="/()'!~,-_.@")), verify=verify_ssl, timeout=10)
                    if rj.status_code == 200 and len(rj.text) > 10:
                        extra_script_texts.append(rj.text)
                except Exception:
                    pass

        extra_text = "\n".join(extra_script_texts)

        # 1. Parse passages with PID and Name
        passages_raw = re.findall(r'<tw-passagedata[^>]*pid="([^"]*)"[^>]*name="([^"]*)"[^>]*>(.*?)</tw-passagedata>', html_content, re.DOTALL)
        if not passages_raw:
            passages_raw = [(str(i+1), n, b) for i, (n, b) in enumerate(re.findall(r'<tw-passagedata[^>]*name="([^"]*)"[^>]*>(.*?)</tw-passagedata>', html_content, re.DOTALL))]
        if not passages_raw:
            # Twine 1 / Sugarcane / Jonah / Responsive tiddler support
            tiddlers = re.findall(r'<div[^>]*tiddler="([^"]*)"[^>]*>(.*?)</div>', html_content, re.DOTALL)
            passages_raw = [(str(i+1), n, b) for i, (n, b) in enumerate(tiddlers)]
        print(f"[+] Extracted {len(passages_raw)} passages from story data.")

        pid_to_name = {pid: name for pid, name, _ in passages_raw}
        name_to_passage = {name: (pid, p_body) for pid, name, p_body in passages_raw}

        # 2. Build Story Graph
        all_passage_names = set(name_to_passage.keys())
        story_graph = {}
        for pid, name, p_text in passages_raw:
            p_unescaped = html.unescape(p_text)
            links = []

            # 2a. Twine standard and setter links [[text|target][$var=1]] or [[target][$var=1]]
            for l_match in re.finditer(r'\[\[(.*?)\]\]', p_unescaped):
                link_content = l_match.group(1).strip()
                if '[' in link_content:
                    link_content = link_content.split('[', 1)[0].rstrip(']').strip()
                if '->' in link_content:
                    target = link_content.split('->', 1)[1].strip()
                elif '<-' in link_content:
                    target = link_content.split('<-', 1)[0].strip()
                elif '|' in link_content:
                    target = link_content.split('|', 1)[1].strip()
                else:
                    target = link_content
                if target and target in all_passage_names and target not in links:
                    links.append(target)

            # 2b. SugarCube <<button>> and <<link>> macros with explicit targets or nested <<goto>>
            for m_link in re.finditer(r'<<(?:link|button)\s+[\'"][^\'"]+[\'"](?:\s+[\'"]([^\'"]+)[\'"])?', p_unescaped):
                if m_link.group(1):
                    t = m_link.group(1).strip()
                    if t in all_passage_names and t not in links:
                        links.append(t)

            for m_goto in re.finditer(r'<<(?:goto|include|display)\s+[\'"]([^\'"]+)[\'"]', p_unescaped):
                t = m_goto.group(1).strip()
                if t in all_passage_names and t not in links:
                    links.append(t)

            # 2c. HTML data-passage attributes on buttons, links, divs, and spans
            for m_data in re.finditer(r'data-passage=[\'"]([^\'"]+)[\'"]', p_unescaped):
                t = m_data.group(1).strip()
                if t in all_passage_names and t not in links:
                    links.append(t)

            # 2d. JavaScript programmatic navigation calls (Engine.play, SugarCube.Engine.play, state.display, Story.get)
            for m_js in re.finditer(r'(?:Engine\.play|SugarCube\.Engine\.play|state\.display|Story\.get)\s*\(\s*[\'"]([^\'"]+)[\'"]\s*\)', p_unescaped):
                t = m_js.group(1).strip()
                if t in all_passage_names and t not in links:
                    links.append(t)

            # 2e. Quoted identifier fallback matching known story passage names
            for m_str in re.finditer(r'[\'"]([a-zA-Z0-9_\- ]{3,45})[\'"]', p_unescaped):
                cand = m_str.group(1).strip()
                if cand in all_passage_names and cand != name and cand not in links:
                    links.append(cand)

            story_graph[name] = links

        # 3. Determine story start node
        start_m = re.search(r'startnode="(\d+)"', html_content)
        start_pid = start_m.group(1) if start_m else "1"
        start_name = pid_to_name.get(start_pid, "Lets Go")

        # 4. BFS story progression traversal
        ordered_passages = []
        visited_passages = set()

        # Special UI passages first (StoryBanner, StoryInit, StoryCaption, StoryMenu, etc.)
        special_passages = ["StoryInit", "StoryBanner", "StoryCaption", "StoryMenu", "PassageHeader", "PassageFooter"]
        for sp in special_passages:
            if sp in name_to_passage and sp not in visited_passages:
                visited_passages.add(sp)
                ordered_passages.append(sp)

        # BFS queue from start
        queue = [start_name]
        if start_name in name_to_passage:
            visited_passages.add(start_name)

        while queue:
            curr = queue.pop(0)
            ordered_passages.append(curr)
            for nxt in story_graph.get(curr, []):
                if nxt in name_to_passage and nxt not in visited_passages:
                    visited_passages.add(nxt)
                    queue.append(nxt)

        # Append any unreached / dynamic passages
        for pid, name, _ in passages_raw:
            if name not in visited_passages:
                visited_passages.add(name)
                ordered_passages.append(name)

        vid_exts = ('.mp4', '.webm', '.avi', '.mov', '.mkv', '.m4v')
        img_exts = ('.png', '.jpg', '.jpeg', '.webp', '.svg', '.gif', '.bmp', '.ico', '.avif')
        snd_exts = ('.mp3', '.ogg', '.wav', '.flac', '.m4a', '.aac', '.opus')

        std_media_roots = ('images/', 'img/', 'videos/', 'video/', 'sounds/', 'sound/', 'audio/', 'media/', 'assets/', 'ressources/', 'resource/', 'resources/', 'res/', 'meta/', 'favicon/')
        std_img_prefixes = ('images/', 'img/', 'media/', 'assets/', 'pictures/', 'pics/')
        std_vid_prefixes = ('videos/', 'video/', 'movies/', 'media/', 'assets/')
        std_snd_prefixes = ('sounds/', 'sound/', 'audio/', 'music/', 'media/', 'assets/')

        local_img_pfx = "" if image_prefix.lower().startswith(('http://', 'https://')) else image_prefix
        local_vid_pfx = "" if video_prefix.lower().startswith(('http://', 'https://')) else video_prefix
        local_snd_pfx = "" if sound_prefix.lower().startswith(('http://', 'https://')) else sound_prefix

        def resolve_media_path(raw_path, allow_prefix=False):
            c = clean_relative_path(raw_path)
            if not c:
                return None
            c_lower = c.lower()
            is_bare = '/' not in c
            has_std_root = c_lower.startswith(std_media_roots)
            if c_lower.endswith(vid_exts):
                use_pfx = allow_prefix or is_bare or (not has_std_root and local_vid_pfx.lower() in std_vid_prefixes)
                if use_pfx and local_vid_pfx and not c_lower.startswith(local_vid_pfx.lower()):
                    c = (local_vid_pfx + c).replace('\\', '/')
            elif c_lower.endswith(img_exts):
                use_pfx = allow_prefix or is_bare or (not has_std_root and local_img_pfx.lower() in std_img_prefixes)
                if use_pfx and local_img_pfx and not c_lower.startswith(local_img_pfx.lower()):
                    c = (local_img_pfx + c).replace('\\', '/')
            elif c_lower.endswith(snd_exts):
                use_pfx = allow_prefix or is_bare or (not has_std_root and local_snd_pfx.lower() in std_snd_prefixes)
                if use_pfx and local_snd_pfx and not c_lower.startswith(local_snd_pfx.lower()):
                    c = (local_snd_pfx + c).replace('\\', '/')
            return c

        # 5. Extract assets per passage in story progression order
        def extract_passage_media(text):
            imgs = []
            vids = []

            # HTML tags (img, video, audio, source, etc.)
            for m in re.finditer(r'<(?:video|audio|source|img|script|link)[^>]+(?:src|href)=[\'"]([^\'"]+)[\'"]', text, re.I):
                val = m.group(1).strip()
                if val.startswith(('http://', 'https://')):
                    p = urlparse(val)
                    external_assets[val] = f"external/{p.netloc}{p.path}"
                else:
                    c = resolve_media_path(val)
                    if c:
                        if c.lower().endswith(vid_exts):
                            vids.append(c)
                        else:
                            imgs.append(c)

            # SugarCube [img[...]] syntax
            for raw in re.findall(r'\[img\[(.*?)\]\]', text):
                for part in raw.split(']['):
                    part = part.strip()
                    if '[img[' in part:
                        part = part.split('[img[')[-1].strip()
                    if '|' in part:
                        part = part.split('|', 1)[1].strip()
                    # Handle inline JS concatenation like setup.ImagePath+'path.png'
                    m_concat = re.match(r'setup\.(Image|Sound|Video)Path\s*\+\s*[\'"]([^\'"]+)[\'"]', part)
                    if m_concat:
                        c = resolve_media_path(m_concat.group(2).lstrip('/'), allow_prefix=True)
                    else:
                        c = resolve_media_path(part)
                    if c:
                        if c.lower().endswith(vid_exts):
                            vids.append(c)
                        else:
                            imgs.append(c)

            # SugarCube custom macro tags like ImageSingle / ImageDouble
            for m in re.finditer(r'<<ImageSingle\s+["\']([^"\']+)["\']\s+["\']([^"\']+)["\']>>', text, re.I):
                c_char = clean_relative_path(f"images/char/{m.group(1).strip()}.png")
                c_bg = clean_relative_path(f"images/bg/{m.group(2).strip()}.jpg")
                if c_char:
                    imgs.append(c_char)
                if c_bg:
                    imgs.append(c_bg)

            for m in re.finditer(r'<<ImageDouble\s+["\']([^"\']+)["\']\s+["\']([^"\']+)["\']\s+["\']([^"\']+)["\']>>', text, re.I):
                for ch_val in (m.group(1), m.group(2)):
                    c_char = clean_relative_path(f"images/char/{ch_val.strip()}.png")
                    if c_char:
                        imgs.append(c_char)
                c_bg = clean_relative_path(f"images/bg/{m.group(3).strip()}.jpg")
                if c_bg:
                    imgs.append(c_bg)

            # SugarCube macro tags (<<video>>, <<imgbg>>, <<videobg>>, <<char>>, etc.)
            for m in re.finditer(r'<<(?:video|vid|videobg)\s+[\'"]([^\'"]+)[\'"](?:\s+[\'"]([^\'"]+)[\'"])?', text, re.I):
                raw_v = m.group(1).strip()
                ext_arg = m.group(2).strip().lstrip('.').lower() if m.group(2) else ''
                if not raw_v.lower().endswith(vid_exts):
                    raw_v = f"{raw_v}.{ext_arg if ext_arg in ('mp4', 'webm', 'm4v', 'mov', 'avi', 'mkv') else 'mp4'}"
                c = resolve_media_path(raw_v, allow_prefix=True)
                if c:
                    vids.append(c)

            for m in re.finditer(r'<<(?:audio|img|imgbg|char|instapost)\s+[\'"]([^\'"]+)[\'"]', text, re.I):
                c = resolve_media_path(m.group(1))
                if c:
                    if c.lower().endswith(vid_exts):
                        vids.append(c)
                    else:
                        imgs.append(c)

            # Quoted or parenthesized strings with pure media/font extensions inside the passage
            ext_pattern = '|'.join(sorted(PURE_MEDIA_EXTENSIONS, key=len, reverse=True))
            for m in re.finditer(r'[\'"`\(]([^\'"`\(\)\r\n\t<>]+\.(?:' + ext_pattern + r'))[\'"`\)]', text, re.I):
                val = m.group(1).strip()
                if val.startswith(('http://', 'https://')):
                    p = urlparse(val)
                    external_assets[val] = f"external/{p.netloc}{p.path}"
                else:
                    c = resolve_media_path(val)
                    if c:
                        if c.lower().endswith(vid_exts):
                            vids.append(c)
                        else:
                            imgs.append(c)

            # Audio macros
            for m in re.finditer(r'<<cacheaudio\s+[\'"][^\'"]+[\'"]\s+[\'"]([^\'"]+)[\'"]', text):
                c = resolve_media_path(m.group(1))
                if c:
                    imgs.append(c)

            # Explicit setup.*Path concatenations
            for m in re.finditer(r'setup\.(?:Image|Sound|Video)Path\s*\+\s*[\'"]([^\'"]+)[\'"]', text, re.I):
                c = resolve_media_path(m.group(1).lstrip('/'), allow_prefix=True)
                if c:
                    if c.lower().endswith(vid_exts):
                        vids.append(c)
                    else:
                        imgs.append(c)

            return imgs, vids

        seen_assets = set()
        ext_pattern = '|'.join(sorted(PURE_MEDIA_EXTENSIONS, key=len, reverse=True))
        dynamic_candidates = SugarCubeHandler.discover_dynamic_assets(html_content, extra_text=extra_text, image_prefix=image_prefix)

        # Step A0: Collect global UI, icons, logos, avatars, and profile pictures first so UI loads on frame 1
        ui_keywords = ('profilpicture', 'profil', 'avatar', 'icon', 'logo', 'button', 'menu', 'ui/', 'hud/', 'subscribestar', 'banner', 'favicon', 'fast-travel', '/face.')
        for m in re.finditer(r'[\'"`\(]([^\'"`\(\)\r\n\t<>]+\.(?:' + ext_pattern + r'))[\'"`\)]', unescaped, re.I):
            tok = m.group(1).strip('\'"`() \t\r\n')
            tok_lower = tok.lower()
            if any(k in tok_lower for k in ui_keywords) and not tok.startswith(('http://', 'https://')):
                c = resolve_media_path(tok)
                if c and c not in seen_assets:
                    seen_assets.add(c)
                    discovered_assets.append(c)

        # Promote dynamic UI/avatar assets (e.g., setup.portraitSrc, _od face portraits, fast-travel) into Step A0
        # Sort primary assets ahead of '/old/' alternate skin directories
        ui_dynamic = []
        for dyn in dynamic_candidates:
            c = resolve_media_path(dyn)
            if c and any(k in c.lower() for k in ui_keywords):
                ui_dynamic.append(c)
        ui_dynamic.sort(key=lambda p: (1 if '/old/' in p.lower() else 0, p))
        for c in ui_dynamic:
            if c not in seen_assets:
                seen_assets.add(c)
                discovered_assets.append(c)

        # Step A: Collect story passages in priority order (images/audio first, then videos)
        for p_name in ordered_passages:
            _, p_body = name_to_passage[p_name]
            p_text = html.unescape(p_body)
            p_imgs, p_vids = extract_passage_media(p_text)
            for img in p_imgs:
                if img not in seen_assets:
                    seen_assets.add(img)
                    discovered_assets.append(img)
            for vid in p_vids:
                if vid not in seen_assets:
                    seen_assets.add(vid)
                    discovered_assets.append(vid)

        # Include imported JS scripts themselves
        for js_rel in imported_script_paths:
            if js_rel not in seen_assets:
                seen_assets.add(js_rel)
                discovered_assets.append(js_rel)

        # Step A2: Remaining dynamic asset templates (pools, action maps, setup dictionaries, random/var expansions)
        for dyn in sorted(dynamic_candidates):
            c = resolve_media_path(dyn)
            if c and c not in seen_assets:
                seen_assets.add(c)
                discovered_assets.append(c)

        # Step B: Fallback regex scan across global unescaped HTML/scripts and qualified paths in imported JS
        ext_pattern = '|'.join(sorted(PURE_MEDIA_EXTENSIONS, key=len, reverse=True))
        for corpus, require_slash in ((unescaped, False), (extra_text, True)):
            if not corpus:
                continue
            for m in re.finditer(r'setup\.(?:Image|Sound|Video)Path\s*\+\s*[\'"]([^\'"]+)[\'"]', corpus, re.I):
                c = resolve_media_path(m.group(1).lstrip('/'), allow_prefix=True)
                if c and c not in seen_assets:
                    seen_assets.add(c)
                    discovered_assets.append(c)

            for m in re.finditer(r'[\'"`\(]([^\'"`\(\)\r\n\t<>]+\.(?:' + ext_pattern + r'))[\'"`\)]', corpus, re.I):
                token = m.group(1).strip('\'"`() \t\r\n')
                if token.startswith(('http://', 'https://')):
                    p = urlparse(token)
                    external_assets[token] = f"external/{p.netloc}{p.path}"
                else:
                    if require_slash and '/' not in token and '\\' not in token:
                        continue
                    c = resolve_media_path(token)
                    if c and c not in seen_assets:
                        seen_assets.add(c)
                        discovered_assets.append(c)

        # Also extract external <script src> and <link href> tags from root HTML
        for m in re.finditer(r'<(?:script|link)[^>]+(?:src|href)=[\'"]([^\'"]+)[\'"]', html_content, re.I):
            c = clean_relative_path(m.group(1).strip())
            if c and c not in seen_assets:
                seen_assets.add(c)
                discovered_assets.append(c)

        # Apply detected path variant .replace() transforms (e.g. `-real` art style or `/real/` folder variants)
        combined_text = unescaped + ("\n" + extra_text if extra_text else "")
        ext_suffixes, dir_swaps = SugarCubeHandler._extract_replace_transforms(combined_text)
        if ext_suffixes or dir_swaps:
            replace_variants = SugarCubeHandler._apply_replace_transforms(discovered_assets, ext_suffixes, dir_swaps)
            for rv in replace_variants:
                if rv not in seen_assets:
                    seen_assets.add(rv)
                    discovered_assets.append(rv)

        print(f"[+] SugarCube story traversal prioritized {len(discovered_assets)} assets sequentially.")
        return discovered_assets, external_assets

class RPGMakerHandler:
    """Handles RPG Maker MV/MZ games: parses data/*.json for assets."""

    @staticmethod
    def discover_assets(game_url, session, verify_ssl):
        assets = set()
        print("[*] RPG Maker detected. Fetching data/*.json database manifests...")
        data_files = [
            'System.json', 'Actors.json', 'Classes.json', 'Skills.json',
            'Items.json', 'Weapons.json', 'Armors.json', 'Enemies.json',
            'Troops.json', 'States.json', 'Animations.json', 'Tilesets.json',
            'CommonEvents.json', 'MapInfos.json'
        ]

        # Check for encrypted assets
        encrypted = False
        sys_url = urljoin(game_url, "data/System.json")
        try:
            r = session.get(sys_url, verify=verify_ssl, timeout=5)
            if r.status_code == 200:
                sys_data = r.json()
                if sys_data.get("hasEncryptedImages") or sys_data.get("hasEncryptedAudio") or "encryptionKey" in sys_data:
                    encrypted = True
                    print("  [+] RPG Maker encrypted asset container detected.")
        except Exception:
            pass

        for df in data_files:
            rel = f"data/{df}"
            assets.add(rel)
            url = urljoin(game_url, rel)
            try:
                r = session.get(url, verify=verify_ssl, timeout=5)
                if r.status_code == 200:
                    text = r.text
                    for m in re.finditer(r'[\'"]([a-zA-Z0-9_\-]+)\.(?:png|rpgmvp)[\'"]', text, re.I):
                        name = m.group(1)
                        for sub in ['characters', 'faces', 'pictures', 'sv_actors', 'sv_enemies', 'system', 'tilesets', 'titles1', 'titles2']:
                            assets.add(f"img/{sub}/{name}.png")
                            if encrypted:
                                assets.add(f"img/{sub}/{name}.rpgmvp")
                                assets.add(f"img/{sub}/{name}.png_")
                    for m in re.finditer(r'[\'"]name[\'"]\s*:\s*[\'"]([a-zA-Z0-9_\-]+)[\'"]', text):
                        name = m.group(1)
                        if name:
                            for sub in ['bgm', 'bgs', 'me', 'se']:
                                assets.add(f"audio/{sub}/{name}.ogg")
                                assets.add(f"audio/{sub}/{name}.m4a")
                                if encrypted:
                                    assets.add(f"audio/{sub}/{name}.rpgmvo")
                                    assets.add(f"audio/{sub}/{name}.rpgmvm")
                                    assets.add(f"audio/{sub}/{name}.ogg_")
                                    assets.add(f"audio/{sub}/{name}.m4a_")
            except Exception:
                pass

        return assets

class ConstructHandler:
    """Handles Construct 2/3 games: parses data.json manifest."""

    @staticmethod
    def discover_assets(game_url, session, verify_ssl):
        assets = set()
        print("[*] Construct engine detected. Checking project manifests...")
        manifest_urls = [urljoin(game_url, "data.json"), urljoin(game_url, "scripts/c3runtime.js")]
        for u in manifest_urls:
            try:
                r = session.get(u, verify=verify_ssl, timeout=5)
                if r.status_code == 200:
                    for m in re.finditer(r'[\'"]([a-zA-Z0-9_\-./]+\.(?:' + '|'.join(MEDIA_EXTENSIONS) + r'))[\'"]', r.text, re.I):
                        c = clean_relative_path(m.group(1))
                        if c:
                            assets.add(c)
            except Exception:
                pass
        return assets

class HTML5Handler:
    """Handles generic HTML5, PixiJS, Phaser, custom WebGL, and Visual Novel engines:
    Recursively discovers scripts, stylesheets, and JSON databases, and extracts static and dynamic media assets."""

    @staticmethod
    def discover_assets(game_url, page_html, session, verify_ssl, captured_urls=None, captured_responses=None):
        discovered = set()
        scanned_files = set()
        queue = []
        captured_responses = captured_responses or {}
        captured_urls = captured_urls or set()

        print("[*] HTML5 engine: Performing deep recursive script and database inspection...")

        # 1. Start with the root HTML page
        queue.append(("index.html", page_html))

        # 2. Add any script, json, or css files already captured in runtime memory
        parsed_game_url = urlparse(game_url)
        base_game_dir = os.path.dirname(parsed_game_url.path)
        if not base_game_dir.endswith('/'):
            base_game_dir += '/'

        for u, body in captured_responses.items():
            pu = urlparse(u)
            if pu.netloc == parsed_game_url.netloc and pu.path.startswith(base_game_dir):
                rel = pu.path[len(base_game_dir):].lstrip('/')
                clean_rel = clean_relative_path(rel)
                ext = clean_rel.rsplit('.', 1)[-1].lower() if '.' in clean_rel else ''
                if ext in ['js', 'json', 'css', 'html', 'txt']:
                    try:
                        text = body.decode('utf-8', errors='ignore')
                        queue.append((clean_rel, text))
                    except Exception:
                        pass

        # Also find all scripts and stylesheets in the HTML
        scripts = re.findall(r'<script[^>]+src=[\'"]([^\'"]+)[\'"]', page_html, re.I)
        styles = re.findall(r'<link[^>]+(?:href|src)=[\'"]([^\'"]+)[\'"]', page_html, re.I)
        for s in scripts + styles:
            c = clean_relative_path(s)
            if c:
                discovered.add(c)
                if c not in scanned_files:
                    queue.append((c, None))

        img_vid_exts = ('.gif', '.png', '.jpg', '.jpeg', '.webp', '.mp4', '.webm', '.mov', '.m4v')
        ext_pattern = '|'.join(sorted(ALL_EXTENSIONS, key=len, reverse=True))
        file_records = []
        global_media_roots = set()

        while queue:
            # Prefetch any uncached URLs in the current queue in parallel for fast multi-script games
            if session:
                to_fetch = [
                    fname for fname, txt in queue
                    if txt is None and fname not in scanned_files
                    and not any(u.split('?')[0].endswith(fname.lstrip('/')) for u in captured_responses)
                ]
                if len(to_fetch) > 4:
                    def _fetch_script(fname):
                        try:
                            r = session.get(urljoin(game_url, fname), verify=verify_ssl, timeout=5)
                            return fname, (r.text if r.status_code == 200 else None)
                        except Exception:
                            return fname, None
                    prefetched = {}
                    with ThreadPoolExecutor(max_workers=16) as pf_exec:
                        for fn, body_txt in pf_exec.map(_fetch_script, to_fetch):
                            if body_txt:
                                prefetched[fn] = body_txt
                    queue = [(fn, prefetched.get(fn, txt)) for fn, txt in queue]

            file_name, text = queue.pop(0)
            if file_name in scanned_files:
                continue
            scanned_files.add(file_name)

            # If text is None, attempt to fetch the file content
            if text is None:
                matched_body = None
                for u, body in captured_responses.items():
                    if u.split('?')[0].endswith(file_name.lstrip('/')):
                        matched_body = body
                        break
                if matched_body:
                    try:
                        text = matched_body.decode('utf-8', errors='ignore')
                    except Exception:
                        text = None
                elif session:
                    try:
                        full_cand_url = urljoin(game_url, file_name)
                        r = session.get(full_cand_url, verify=verify_ssl, timeout=5)
                        if r.status_code == 200:
                            text = r.text
                    except Exception:
                        pass

            if not text:
                continue

            # Auto-unpack XOR-packed / base64-encoded JS payloads (e.g. Bayview var k=[...]; var u="..."; eval(...))
            m_k = re.search(r'var\s+k\s*=\s*\[([0-9, ]+)\];', text)
            m_u = re.search(r'var\s+u\s*=\s*["\']([A-Za-z0-9+/=]{100,})["\'];', text)
            if m_k and m_u:
                try:
                    k_bytes = [int(x.strip()) for x in m_k.group(1).split(',') if x.strip()]
                    u_b64 = m_u.group(1)
                    raw_s = base64.b64decode(u_b64)
                    unpacked_js = bytes([b ^ k_bytes[i % len(k_bytes)] for i, b in enumerate(raw_s)]).decode('utf-8', errors='ignore')
                    if unpacked_js:
                        text = text + "\n" + unpacked_js
                except Exception:
                    pass

            # Detect character layer tables and synthesized creator assets (e.g. Bayview characterLayers.js / LIGHT_LAYER_ROOT)
            if 'characterlayers' in file_name.lower() or 'light_layer_root' in text.lower() or 'buildcreatorfiles' in text.lower():
                discovered.add("res/images/characters/player/male.png")
                discovered.add("res/images/characters/player/female.png")
                l_root = "res/images/characters/light/"

                skin_tones = ["light-skin", "caramel-skin"]
                eye_colors = ["brown", "hazel", "blue"]
                hair_colors = ["brown", "blonde"]
                clothes_colors = ["black", "white"]

                genders = ["female", "male"]
                hairs = {"female": ["bob", "long-straight"], "male": ["crop", "textured"]}
                tops = {"female": ["polo", "henley", "hoodie"], "male": ["polo", "henley", "hoodie"]}
                bottoms = {"female": ["jeans", "trousers", "skirt"], "male": ["jeans", "trousers", "shorts"]}

                for g in genders:
                    for tone in skin_tones:
                        discovered.add(f"{l_root}colors/{g}-ref-{tone}.png")
                        discovered.add(f"{l_root}{g}-base-{tone}.png")
                    for eye in eye_colors:
                        discovered.add(f"{l_root}colors/{g}-eyes-blue-{eye}.png")
                    for h_slug in hairs.get(g, []):
                        discovered.add(f"{l_root}{g}-hair-{h_slug}.png")
                        discovered.add(f"{l_root}{g}-hair-{h_slug}-front.png")
                        for h_col in hair_colors:
                            discovered.add(f"{l_root}colors/{g}-hair-{h_slug}-{h_col}.png")
                            discovered.add(f"{l_root}colors/{g}-hair-{h_slug}-front-{h_col}.png")
                    for t_slug in tops.get(g, []):
                        discovered.add(f"{l_root}{g}-top-{t_slug}.png")
                        discovered.add(f"{l_root}{g}-top-{t_slug}-front.png")
                        for c_col in clothes_colors:
                            discovered.add(f"{l_root}colors/modern/{g}-top-{t_slug}-{c_col}.png")
                            discovered.add(f"{l_root}colors/{g}-top-{t_slug}-{c_col}.png")
                    for b_slug in bottoms.get(g, []):
                        discovered.add(f"{l_root}{g}-bottom-{b_slug}.png")
                        discovered.add(f"{l_root}{g}-bottom-{b_slug}-front.png")
                        for c_col in clothes_colors:
                            discovered.add(f"{l_root}colors/modern/{g}-bottom-{b_slug}-{c_col}.png")
                            discovered.add(f"{l_root}colors/{g}-bottom-{b_slug}-{c_col}.png")

            # Detect deep multi-segment and single-segment media root directories in this file
            file_roots = set(re.findall(
                r'[\'"]((?:res|assets|images|img|videos|media|audio|sounds|ressources|resources|pics|sprites)/(?:[a-zA-Z0-9_.\-]{1,40}/){0,6})[\'"]',
                text, re.I
            ))
            file_roots.update(re.findall(r'[\'"]([a-zA-Z0-9_\-]{1,40}/(?:videos|media|scenes|movies|images|audio|sounds)/)[\'"]', text, re.I))
            file_roots = {
                rf.lstrip('/') for rf in file_roots
                if not any(seg in f"/{rf.lower()}" for seg in ('/js/', '/css/', '/fonts/', '/scripts/', '/styles/', '/node_modules/'))
                and rf.lower() != 'res/'
            }
            global_media_roots.update(file_roots)

            # A. Scan for quoted paths with known extensions (bounded length, allow spaces in media names)
            bare_media = set()
            for m in re.finditer(r'[\'"]([a-zA-Z0-9_\-/\\][a-zA-Z0-9_\-/\\. ]{0,120}\.(?:' + ext_pattern + r'))[\'"]', text, re.I):
                val = m.group(1).strip().replace('\\', '/').lstrip('/')
                if not val or val.startswith(('-', 'http://', 'https://', 'data:')) or '  ' in val or '. ' in val:
                    continue
                c = clean_relative_path(val)
                if not c:
                    continue
                c_ext = c.rsplit('.', 1)[-1].lower() if '.' in c else ''
                if ' ' in c and c_ext not in PURE_MEDIA_EXTENSIONS:
                    continue
                discovered.add(c)
                if '/' not in c and c_ext in PURE_MEDIA_EXTENSIONS:
                    bare_media.add(c)
                elif c_ext in ['json', 'js', 'css'] and c not in scanned_files and len(scanned_files) < 350:
                    queue.append((c, None))

            # B. Extract extensionless or dynamic media object references (common in VN engines)
            vid_matches = re.findall(r'\b(?:video|clip|anim|media|scene|image|img|sound|audio)\s*:\s*[\'"]([^\'"\r\n\t<>]+)[\'"]', text, re.I)
            vid_assigns = re.findall(r'(?:\.video|\.image|\.src)\s*=\s*[\'"]([^\'"\r\n\t<>]+)[\'"]', text, re.I)
            file_records.append((file_roots, bare_media, set(vid_matches + vid_assigns)))

        default_roots = {"assets/videos/", "videos/", "assets/", "images/"}
        root_media_dirs = ('res/', 'assets/', 'images/', 'img/', 'videos/', 'media/', 'audio/', 'sounds/', 'ressources/', 'resources/', 'pics/', 'sprites/')

        # Second pass: resolve bare media filenames and extensionless IDs against local or global discovered roots
        for file_roots, bare_media, all_media_ids in file_records:
            target_roots = file_roots or global_media_roots or default_roots

            for bm in bare_media:
                for bf in target_roots:
                    discovered.add(f"{bf}{bm}")

            for v_id in all_media_ids:
                v_clean = v_id.replace('\\', '/').strip('/')
                if not v_clean or v_clean.startswith(('http://', 'https://', 'data:', '-')) or len(v_clean) > 120:
                    continue
                already_qualified = v_clean.lower().startswith(root_media_dirs)
                if v_clean.lower().endswith(img_vid_exts):
                    discovered.add(v_clean)
                    if not already_qualified:
                        for bf in target_roots:
                            if not v_clean.lower().startswith(bf.lower()):
                                discovered.add(f"{bf}{v_clean}")
                else:
                    # Extensionless ID: candidate for common visual media containers
                    for ext in ['.mp4', '.webm', '.webp', '.png']:
                        cand = f"{v_clean}{ext}"
                        discovered.add(cand)
                        if not already_qualified:
                            for bf in target_roots:
                                if not cand.lower().startswith(bf.lower()):
                                    discovered.add(f"{bf}{cand}")

        print(f"[+] HTML5 deep inspection discovered {len(discovered)} assets across {len(scanned_files)} files.")
        return discovered

# ==============================================================================
# ATOMIC & RESUMABLE MULTI-THREADED ASSET DOWNLOADER
# ==============================================================================

class AssetDownloader:
    """Downloads files with streaming, multi-threading, Range-resuming, data-limit caps, atomic .part renaming, RFC 7232 conditional updates, and cryptographic ETag reuse."""

    def __init__(self, base_url, download_folder, session, verify_ssl=True, max_workers=8, max_mb=None, diff_check=False, etag_index=None, size_index=None, manifest=None):
        self.base_url = base_url
        self.download_folder = download_folder
        self.session = session
        self.verify_ssl = verify_ssl
        self.max_workers = max_workers
        self.max_mb = max_mb
        self.max_bytes = int(max_mb * 1024 * 1024) if (max_mb and max_mb > 0) else None
        self.total_downloaded_bytes = 0
        self.stop_requested = False
        self._lock = threading.Lock()
        self.diff_check = diff_check
        self.etag_index = etag_index if etag_index is not None else {}
        self.size_index = size_index if size_index is not None else {}
        self.manifest = manifest if manifest is not None else {}
        self.cached_count = 0
        self.reused_count = 0
        self.updated_count = 0
        self.downloaded_count = 0

    def _handle_index_html_update(self, local_path, r, ret_etag, rel_p):
        """Prevents false modification detections on index.html due to injected Auto-Audio manager,
        and re-applies Auto-Audio manager if index.html was genuinely updated on the server."""
        try:
            with open(local_path, "r", encoding="utf-8", errors="replace") as lf:
                local_text = lf.read()
            remote_text = r.content.decode('utf-8', errors='replace')
            if normalize_html_for_comparison(local_text) == normalize_html_for_comparison(remote_text):
                with self._lock:
                    self.cached_count += 1
                return True, 0, "cached"
            had_auto_audio = "auto-audio-manager" in local_text
            if had_auto_audio and "auto-audio-manager" not in remote_text:
                if "</body>" in remote_text:
                    remote_text = remote_text.replace("</body>", AUTO_AUDIO_SCRIPT + "\n</body>", 1)
                elif "</html>" in remote_text:
                    remote_text = remote_text.replace("</html>", AUTO_AUDIO_SCRIPT + "\n</html>", 1)
                else:
                    remote_text += "\n" + AUTO_AUDIO_SCRIPT
            part_path = local_path + ".part"
            with open(part_path, "w", encoding="utf-8") as f:
                f.write(remote_text)
            os.replace(part_path, local_path)
            with self._lock:
                self.updated_count += 1
                self.manifest[rel_p] = {"etag": ret_etag, "size": os.path.getsize(local_path), "mtime": time.time()}
            return True, len(remote_text.encode('utf-8')), "updated"
        except Exception:
            return None

    def download_file(self, full_url, local_path):
        if self.stop_requested:
            return False, 0, "limit_reached"

        # Security: Prevent path traversal outside download_folder
        try:
            canonical_target = os.path.abspath(self.download_folder)
            canonical_local = os.path.abspath(local_path)
            if not canonical_local.startswith(canonical_target + os.sep):
                return False, 0, "path_traversal_rejected"
        except Exception:
            return False, 0, "path_traversal_rejected"

        folder = os.path.dirname(local_path)
        if folder:
            os.makedirs(folder, exist_ok=True)

        rel_p = os.path.relpath(local_path, self.download_folder).replace("\\", "/")
        is_modified = False

        # 1. Existing local file handling
        if os.path.exists(local_path):
            size = os.path.getsize(local_path)
            if size == 715 or size == 0:
                try:
                    os.remove(local_path)
                except Exception:
                    pass
            elif self.diff_check:
                # RFC 7232 HTTP Conditional Request (1 network round trip)
                entry = self.manifest.get(rel_p, {})
                known_etag = entry.get("etag")
                mtime = entry.get("mtime")

                if not known_etag:
                    try:
                        st = os.stat(local_path)
                        mtime = st.st_mtime
                        if st.st_size < 100 * 1024 * 1024:
                            known_etag = file_md5(local_path)
                            if known_etag:
                                with self._lock:
                                    self.manifest[rel_p] = {"etag": known_etag, "size": st.st_size, "mtime": mtime}
                                    self.etag_index[known_etag.strip('"').lower()] = local_path
                    except Exception:
                        pass

                headers = {}
                if self.base_url:
                    headers["Referer"] = self.base_url
                if known_etag:
                    headers["If-None-Match"] = f'"{known_etag.strip(chr(34))}"'
                if mtime:
                    headers["If-Modified-Since"] = formatdate(mtime, usegmt=True)

                parsed_url = urlparse(full_url)
                safe_path = quote(unquote(parsed_url.path.replace('+', '%2B')), safe="/()'!~,-_.@")
                safe_request_url = urlunparse((parsed_url.scheme, parsed_url.netloc, safe_path, parsed_url.params, parsed_url.query, parsed_url.fragment))

                try:
                    r = self.session.get(safe_request_url, headers=headers, verify=self.verify_ssl, stream=True, timeout=25)
                    if r.status_code == 304:
                        # 100% verified unchanged by server
                        with self._lock:
                            self.cached_count += 1
                        return True, 0, "cached"
                    elif r.status_code == 200:
                        ret_etag = r.headers.get("ETag", "").strip('"').lower()
                        ret_len = int(r.headers.get("Content-Length", 0) or 0)
                        local_size = os.path.getsize(local_path)
                        # Serverable/S3 multipart ETags end with -<part_count> and do not equal standard local MD5.
                        # If sizes match and server returned 200 with an identical size, the asset is unchanged!
                        if (known_etag and ret_etag == known_etag.lower() and ret_len == local_size) or (ret_len > 0 and ret_len == local_size):
                            with self._lock:
                                self.cached_count += 1
                                if ret_etag:
                                    self.manifest[rel_p] = {"etag": ret_etag, "size": local_size, "mtime": mtime}
                            return True, 0, "cached"

                        if rel_p.lower() == "index.html":
                            html_res = self._handle_index_html_update(local_path, r, ret_etag, rel_p)
                            if html_res is not None:
                                return html_res

                        # File was modified! Stream new content to .part file
                        is_modified = True
                        part_path = local_path + ".part"
                        downloaded_bytes = 0
                        with open(part_path, "wb") as f:
                            for chunk in r.iter_content(chunk_size=65536):
                                if chunk:
                                    f.write(chunk)
                                    downloaded_bytes += len(chunk)
                                    with self._lock:
                                        self.total_downloaded_bytes += len(chunk)
                        os.replace(part_path, local_path)
                        new_etag = ret_etag or (file_md5(local_path) if downloaded_bytes < 100 * 1024 * 1024 else None)
                        with self._lock:
                            self.updated_count += 1
                            self.manifest[rel_p] = {"etag": new_etag, "size": downloaded_bytes, "mtime": time.time()}
                        return True, downloaded_bytes, "updated"
                    elif r.status_code in [404, 403]:
                        return False, 0, f"http_{r.status_code}"
                except requests.exceptions.SSLError:
                    self.verify_ssl = False
                    try:
                        r = self.session.get(safe_request_url, headers=headers, verify=False, stream=True, timeout=25)
                        if r.status_code == 304:
                            with self._lock:
                                self.cached_count += 1
                            return True, 0, "cached"
                        elif r.status_code == 200:
                            ret_etag = r.headers.get("ETag", "").strip('"').lower()
                            ret_len = int(r.headers.get("Content-Length", 0) or 0)
                            if known_etag and ret_etag == known_etag.lower() and ret_len == os.path.getsize(local_path):
                                with self._lock:
                                    self.cached_count += 1
                                return True, 0, "cached"

                            if rel_p.lower() == "index.html":
                                html_res = self._handle_index_html_update(local_path, r, ret_etag, rel_p)
                                if html_res is not None:
                                    return html_res
                            is_modified = True
                            part_path = local_path + ".part"
                            downloaded_bytes = 0
                            with open(part_path, "wb") as f:
                                for chunk in r.iter_content(chunk_size=65536):
                                    if chunk:
                                        f.write(chunk)
                                        downloaded_bytes += len(chunk)
                                        with self._lock:
                                            self.total_downloaded_bytes += len(chunk)
                            os.replace(part_path, local_path)
                            new_etag = ret_etag or (file_md5(local_path) if downloaded_bytes < 100 * 1024 * 1024 else None)
                            with self._lock:
                                self.updated_count += 1
                                self.manifest[rel_p] = {"etag": new_etag, "size": downloaded_bytes, "mtime": time.time()}
                            return True, downloaded_bytes, "updated"
                        elif r.status_code in [404, 403]:
                            return False, 0, f"http_{r.status_code}"
                    except Exception:
                        with self._lock:
                            self.cached_count += 1
                        return True, 0, "cached"
                except Exception:
                    with self._lock:
                        self.cached_count += 1
                    return True, 0, "cached"
            else:
                with self._lock:
                    self.cached_count += 1
                return True, 0, "cached"

        # 2. Rename & relocation detection (Cryptographic MD5 Matching)
        if not os.path.exists(local_path) and not is_modified:
            status_code, remote_len, remote_etag, remote_lm = get_remote_file_info(
                self.session, full_url, referer=self.base_url, verify_ssl=self.verify_ssl
            )
            clean_etag = (remote_etag or "").strip('"').lower()

            # Strategy 1: Direct cryptographic MD5 ETag match (0% error)
            if clean_etag and len(clean_etag) == 32 and clean_etag in self.etag_index:
                cand_path = self.etag_index[clean_etag]
                if os.path.exists(cand_path):
                    os.makedirs(os.path.dirname(local_path), exist_ok=True)
                    try:
                        os.link(cand_path, local_path)
                    except Exception:
                        shutil.copy2(cand_path, local_path)
                    with self._lock:
                        self.reused_count += 1
                        self.manifest[rel_p] = {"etag": clean_etag, "size": os.path.getsize(local_path), "mtime": time.time()}
                    return True, 0, "reused_rename"

            # Strategy 2: Size match + 8KB byte prefix match (Fallback for non-MD5 ETags)
            if remote_len > 10240 and remote_len in self.size_index:
                cand_paths = self.size_index[remote_len]
                for cand_path in cand_paths:
                    if os.path.exists(cand_path) and os.path.getsize(cand_path) == remote_len:
                        try:
                            with open(cand_path, 'rb') as cf:
                                cand_prefix = cf.read(8192)
                            parsed_u = urlparse(full_url)
                            sp = quote(unquote(parsed_u.path.replace('+', '%2B')), safe="/()'!~,-_.@")
                            su = urlunparse((parsed_u.scheme, parsed_u.netloc, sp, parsed_u.params, parsed_u.query, parsed_u.fragment))
                            rh = {"Range": "bytes=0-8191"}
                            if self.base_url:
                                rh["Referer"] = self.base_url
                            rr = self.session.get(su, headers=rh, verify=self.verify_ssl, timeout=8)
                            if rr.status_code in [200, 206] and len(rr.content) > 0 and rr.content[:len(cand_prefix)] == cand_prefix:
                                os.makedirs(os.path.dirname(local_path), exist_ok=True)
                                try:
                                    os.link(cand_path, local_path)
                                except Exception:
                                    shutil.copy2(cand_path, local_path)
                                with self._lock:
                                    self.reused_count += 1
                                    self.manifest[rel_p] = {"etag": clean_etag, "size": remote_len, "mtime": time.time()}
                                return True, 0, "reused_rename"
                        except Exception:
                            pass

        if self.max_bytes:
            with self._lock:
                if self.total_downloaded_bytes >= self.max_bytes:
                    self.stop_requested = True
                    return False, 0, "limit_reached"

        # 3. Use .part file for atomic download and safe resuming
        part_path = local_path + ".part"
        downloaded_bytes = 0
        resume_offset = 0

        if os.path.exists(part_path):
            resume_offset = os.path.getsize(part_path)

        ext = local_path.rsplit('.', 1)[-1].lower() if '.' in local_path else ''
        is_media = ext in MEDIA_EXTENSIONS and ext not in ['json', 'xml', 'txt', 'csv']

        parsed_url = urlparse(full_url)
        safe_path = quote(unquote(parsed_url.path.replace('+', '%2B')), safe="/()'!~,-_.@")
        safe_request_url = urlunparse((parsed_url.scheme, parsed_url.netloc, safe_path, parsed_url.params, parsed_url.query, parsed_url.fragment))

        for attempt in range(5):
            if self.stop_requested:
                return False, 0, "limit_reached"

            try:
                headers = {}
                if self.base_url:
                    headers["Referer"] = self.base_url
                if resume_offset > 0:
                    headers["Range"] = f"bytes={resume_offset}-"

                r = self.session.get(safe_request_url, headers=headers, verify=self.verify_ssl, stream=True, timeout=25)

                content_type = r.headers.get("Content-Type", "").lower()
                if is_media and "text/html" in content_type:
                    if os.path.exists(part_path):
                        try:
                            os.remove(part_path)
                        except Exception:
                            pass
                    return False, 0, "captive_portal_intercept"

                if r.status_code == 206:
                    expected_total = -1
                    cr = r.headers.get("Content-Range", "")
                    if "/" in cr:
                        try:
                            cr_total = int(cr.rsplit("/", 1)[1].strip())
                            if cr_total > 0:
                                expected_total = cr_total
                        except Exception:
                            pass
                    cl = int(r.headers.get("Content-Length", 0) or 0)
                    if expected_total <= 0 and cl > 0:
                        expected_total = resume_offset + cl

                    with open(part_path, 'ab') as f:
                        for chunk in r.iter_content(chunk_size=65536):
                            if chunk:
                                f.write(chunk)
                                downloaded_bytes += len(chunk)
                                with self._lock:
                                    self.total_downloaded_bytes += len(chunk)
                                    if self.max_bytes and self.total_downloaded_bytes >= self.max_bytes:
                                        self.stop_requested = True
                                        break
                    if self.stop_requested:
                        return False, downloaded_bytes, "limit_reached"

                    if expected_total > 0 and os.path.exists(part_path) and os.path.getsize(part_path) < expected_total:
                        raise IOError(f"Truncated stream ({os.path.getsize(part_path)}/{expected_total})")

                    os.replace(part_path, local_path)
                    status_name = "updated" if is_modified else "resumed"
                    new_etag = r.headers.get("ETag", "").strip('"').lower() or (file_md5(local_path) if os.path.getsize(local_path) < 100 * 1024 * 1024 else None)
                    with self._lock:
                        if is_modified:
                            self.updated_count += 1
                        self.manifest[rel_p] = {"etag": new_etag, "size": os.path.getsize(local_path), "mtime": time.time()}
                    return True, downloaded_bytes, status_name

                elif r.status_code == 200:
                    if rel_p.lower() == "index.html" and os.path.exists(local_path):
                        html_res = self._handle_index_html_update(local_path, r, r.headers.get("ETag", "").strip('"').lower(), rel_p)
                        if html_res is not None:
                            return html_res

                    cl = int(r.headers.get("Content-Length", 0) or 0)
                    expected_total = cl if cl > 0 else -1

                    with open(part_path, 'wb') as f:
                        for chunk in r.iter_content(chunk_size=65536):
                            if chunk:
                                f.write(chunk)
                                downloaded_bytes += len(chunk)
                                with self._lock:
                                    self.total_downloaded_bytes += len(chunk)
                                    if self.max_bytes and self.total_downloaded_bytes >= self.max_bytes:
                                        self.stop_requested = True
                                        break
                    if self.stop_requested:
                        return False, downloaded_bytes, "limit_reached"

                    if expected_total > 0 and os.path.exists(part_path) and os.path.getsize(part_path) < expected_total:
                        raise IOError(f"Truncated stream ({os.path.getsize(part_path)}/{expected_total})")

                    os.replace(part_path, local_path)
                    status_name = "updated" if is_modified else "downloaded"
                    new_etag = r.headers.get("ETag", "").strip('"').lower() or (file_md5(local_path) if os.path.getsize(local_path) < 100 * 1024 * 1024 else None)
                    with self._lock:
                        if is_modified:
                            self.updated_count += 1
                        else:
                            self.downloaded_count += 1
                        self.manifest[rel_p] = {"etag": new_etag, "size": os.path.getsize(local_path), "mtime": time.time()}
                    return True, downloaded_bytes, status_name

                elif r.status_code == 416:
                    if os.path.exists(part_path) and os.path.getsize(part_path) > 715:
                        os.replace(part_path, local_path)
                        status_name = "updated" if is_modified else "completed"
                        new_etag = file_md5(local_path) if os.path.getsize(local_path) < 100 * 1024 * 1024 else None
                        with self._lock:
                            if is_modified:
                                self.updated_count += 1
                            self.manifest[rel_p] = {"etag": new_etag, "size": os.path.getsize(local_path), "mtime": time.time()}
                        return True, 0, status_name
                    elif os.path.exists(part_path):
                        os.remove(part_path)
                        resume_offset = 0
                        continue

                elif r.status_code in [404, 403]:
                    if os.path.exists(part_path):
                        try:
                            os.remove(part_path)
                        except Exception:
                            pass
                    return False, 0, f"http_{r.status_code}"

            except requests.exceptions.SSLError:
                self.verify_ssl = False
                continue
            except Exception:
                time.sleep(1)

        return False, 0, "failed"

    def download_batch(self, asset_map):
        success_count = 0
        failed_count = 0
        resumed_count = 0
        total = len(asset_map)
        limit_hit = False

        limit_info = f" (Max download limit: {self.max_mb:.1f} MB)" if self.max_mb else ""
        print(f"[*] Starting download of {total} assets with {self.max_workers} worker threads{limit_info}...")

        sorted_items = sorted(
            asset_map.items(),
            key=lambda item: 0 if os.path.exists(os.path.join(self.download_folder, item[0]) + ".part") else 1
        )
        items_iter = iter(sorted_items)
        active_futures = {}

        with ThreadPoolExecutor(max_workers=self.max_workers) as executor:
            for _ in range(self.max_workers):
                try:
                    rel_path, url = next(items_iter)
                    fut = executor.submit(self.download_file, url, os.path.join(self.download_folder, rel_path))
                    active_futures[fut] = rel_path
                except StopIteration:
                    break

            with tqdm(
                total=total,
                unit="file",
                desc="Processing Game Assets",
                bar_format="{desc}: {percentage:3.0f}%|{bar}| {n}/{total} files [{elapsed}<{remaining}, {rate_fmt}, {postfix}]"
            ) as pbar:
                while active_futures:
                    done, _ = wait(active_futures.keys(), return_when=FIRST_COMPLETED)
                    for future in done:
                        rel = active_futures.pop(future)
                        try:
                            ok, bytes_down, status = future.result()
                            if status == "limit_reached":
                                limit_hit = True
                            elif ok:
                                success_count += 1
                                if status == "resumed":
                                    resumed_count += 1
                            else:
                                failed_count += 1
                        except Exception:
                            failed_count += 1

                        mb_down = self.total_downloaded_bytes / (1024 * 1024)
                        if self.max_mb:
                            status_parts = [f"{mb_down:.1f}/{self.max_mb:.0f} MB"]
                        else:
                            status_parts = [f"{mb_down:.1f} MB"]

                        if self.cached_count:
                            status_parts.append(f"{self.cached_count} cached")
                        if self.reused_count:
                            status_parts.append(f"{self.reused_count} reused")
                        if self.updated_count:
                            status_parts.append(f"{self.updated_count} updated")
                        if self.downloaded_count:
                            status_parts.append(f"{self.downloaded_count} new")
                        if failed_count:
                            status_parts.append(f"{failed_count} skipped")

                        pbar.set_postfix_str(", ".join(status_parts))
                        pbar.update(1)

                        if not self.stop_requested:
                            try:
                                nxt_rel, nxt_url = next(items_iter)
                                nxt_fut = executor.submit(self.download_file, nxt_url, os.path.join(self.download_folder, nxt_rel))
                                active_futures[nxt_fut] = nxt_rel
                            except StopIteration:
                                pass

        # Persist updated asset manifest to game_meta.json
        save_asset_manifest(self.download_folder, self.manifest)

        mb_down = self.total_downloaded_bytes / (1024 * 1024)
        print("\n" + "=" * 75)
        print(" [+] Asset Transfer & Update Summary:")
        print(f"     * Total Assets Processed : {total}")
        print(f"     * Unchanged / Cached     : {self.cached_count}")
        if self.reused_count:
            print(f"     * Reused (Name Changes)  : {self.reused_count}")
        if self.updated_count:
            print(f"     * Modified / Updated     : {self.updated_count}")
        print(f"     * Newly Downloaded       : {self.downloaded_count}")
        if failed_count:
            print(f"     * Skipped / 404 Missing  : {failed_count}")
        print(f"     * Total Data Transferred : {mb_down:.2f} MB")
        print("=" * 75 + "\n")

        # Post-download disk verification audit
        verified_count = 0
        missing_count = 0
        for rel in asset_map:
            lp = os.path.join(self.download_folder, rel)
            if os.path.exists(lp) and os.path.getsize(lp) > 715:
                verified_count += 1
            else:
                missing_count += 1

        audit_msg = f"[AUDIT] Verified on disk: {verified_count}/{total} files intact."
        if missing_count > 0:
            audit_msg += f" ({missing_count} files not present on disk)"
        print(audit_msg)

        return success_count, failed_count, (limit_hit or self.stop_requested)

# ==============================================================================
# LOCAL SERVERS & ON-DEMAND PROXY (PLAY-NOW MODE)
# ==============================================================================

class ThreadingTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    daemon_threads = True
    allow_reuse_address = True

class RangeRequestHandler(http.server.SimpleHTTPRequestHandler):
    def guess_type(self, path):
        ctype = super().guess_type(path)
        if ctype and (ctype.startswith('text/') or ctype in ('application/javascript', 'application/json')):
            if 'charset=' not in ctype:
                ctype += '; charset=utf-8'
        return ctype

    def end_headers(self):
        self.send_header('Accept-Ranges', 'bytes')
        super().end_headers()

    def do_GET(self):
        parsed = urlparse(self.path)
        rel_path = unquote(parsed.path.replace('+', '%2B')).replace('\\', '/').lstrip('/')
        if not rel_path:
            rel_path = 'index.html'

        local_path = os.path.join(os.getcwd(), *rel_path.split('/'))
        canonical_cwd = os.path.abspath(os.getcwd())
        canonical_local = os.path.abspath(local_path)
        if not (canonical_local == canonical_cwd or canonical_local.startswith(canonical_cwd + os.sep)):
            self.send_error(403, "Access denied")
            return

        if not os.path.isfile(local_path):
            return super().do_GET()

        file_size = os.path.getsize(local_path)
        content_type, _ = mimetypes.guess_type(local_path)
        if not content_type:
            content_type = 'application/octet-stream'
        elif content_type.startswith('text/') or content_type in ('application/javascript', 'application/json'):
            if 'charset=' not in content_type:
                content_type += '; charset=utf-8'

        range_header = self.headers.get('Range')
        if range_header and range_header.startswith('bytes='):
            try:
                ranges = range_header[6:].split('-')
                start = int(ranges[0]) if ranges[0] else 0
                end = int(ranges[1]) if ranges[1] else file_size - 1
                if end >= file_size:
                    end = file_size - 1
                length = end - start + 1

                self.send_response(206)
                self.send_header('Content-Type', content_type)
                self.send_header('Content-Range', f'bytes {start}-{end}/{file_size}')
                self.send_header('Content-Length', str(length))
                self.send_header('Accept-Ranges', 'bytes')
                self.end_headers()

                with open(local_path, 'rb') as f:
                    f.seek(start)
                    remaining = length
                    while remaining > 0:
                        chunk = f.read(min(remaining, 65536))
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                        remaining -= len(chunk)
                return
            except Exception:
                pass

        return super().do_GET()

class OnDemandCachingServer:
    """
    HTTP server that serves local files instantly and intercepts missing requests
    to fetch them on-demand from the CDN and save them to disk.
    """
    @staticmethod
    def create_handler(target_folder, game_url, session, verify_ssl):
        canonical_target = os.path.abspath(target_folder)

        class Handler(http.server.SimpleHTTPRequestHandler):
            def __init__(self, *args, **kwargs):
                super().__init__(*args, directory=target_folder, **kwargs)

            def guess_type(self, path):
                ctype = super().guess_type(path)
                if ctype and (ctype.startswith('text/') or ctype in ('application/javascript', 'application/json')):
                    if 'charset=' not in ctype:
                        ctype += '; charset=utf-8'
                return ctype

            def log_message(self, format, *args):
                pass  # Suppress routine GET logging

            def serve_local_file(self, local_path):
                if not os.path.isfile(local_path):
                    self.send_error(404, "File not found")
                    return

                try:
                    file_size = os.path.getsize(local_path)
                except OSError:
                    self.send_error(404, "File not accessible")
                    return

                content_type, _ = mimetypes.guess_type(local_path)
                if not content_type:
                    content_type = "application/octet-stream"
                elif content_type.startswith("text/") or content_type in ("application/javascript", "application/json"):
                    if "charset=" not in content_type:
                        content_type += "; charset=utf-8"

                range_header = self.headers.get("Range")
                if range_header and range_header.startswith("bytes="):
                    try:
                        ranges = range_header[6:].split("-")
                        start = int(ranges[0]) if ranges[0] else 0
                        end = int(ranges[1]) if ranges[1] else file_size - 1
                        if end >= file_size:
                            end = file_size - 1
                        length = end - start + 1

                        self.send_response(206)
                        self.send_header("Content-Type", content_type)
                        self.send_header("Content-Range", f"bytes {start}-{end}/{file_size}")
                        self.send_header("Content-Length", str(length))
                        self.send_header("Accept-Ranges", "bytes")
                        self.end_headers()

                        with open(local_path, "rb") as f:
                            f.seek(start)
                            remaining = length
                            while remaining > 0:
                                chunk = f.read(min(remaining, 65536))
                                if not chunk:
                                    break
                                self.wfile.write(chunk)
                                remaining -= len(chunk)
                        return
                    except Exception:
                        return

                self.send_response(200)
                self.send_header("Content-Type", content_type)
                self.send_header("Content-Length", str(file_size))
                self.send_header("Accept-Ranges", "bytes")
                self.end_headers()

                try:
                    with open(local_path, "rb") as f:
                        while True:
                            chunk = f.read(65536)
                            if not chunk:
                                break
                            self.wfile.write(chunk)
                except Exception:
                    pass

            def do_GET(self):
                parsed = urlparse(self.path)
                rel_path = unquote(parsed.path.replace('+', '%2B')).replace('\\', '/').lstrip('/')

                if not rel_path or rel_path == "index.html":
                    return self.serve_local_file(os.path.join(target_folder, "index.html"))

                local_path = os.path.join(target_folder, *rel_path.split('/'))

                # Security: Canonical path traversal check
                try:
                    canonical_local = os.path.abspath(local_path)
                    if not (canonical_local == canonical_target or canonical_local.startswith(canonical_target + os.sep)):
                        self.send_error(403, "Access denied")
                        return
                except Exception:
                    self.send_error(403, "Access denied")
                    return

                # 1. Serve directly if valid and complete
                if os.path.exists(local_path) and os.path.getsize(local_path) > 715:
                    return self.serve_local_file(local_path)

                # 2. On-demand fetch from remote CDN
                safe_rel = quote(unquote(rel_path.replace('+', '%2B')), safe="/()'!~,-_.@")
                full_url = urljoin(game_url, safe_rel)
                try:
                    headers = {"Referer": game_url} if game_url else {}
                    r = session.get(full_url, headers=headers, verify=verify_ssl, stream=True, timeout=25)
                    content_type = r.headers.get("Content-Type", "").lower()
                    if r.status_code == 200 and "text/html" not in content_type:
                        os.makedirs(os.path.dirname(local_path), exist_ok=True)
                        part_path = local_path + ".part"
                        cl = int(r.headers.get("Content-Length", 0) or 0)
                        expected_total = cl if cl > 0 else -1

                        with open(part_path, "wb") as f:
                            for chunk in r.iter_content(chunk_size=65536):
                                if chunk:
                                    f.write(chunk)

                        # Truncation verification
                        if expected_total > 0 and os.path.exists(part_path) and os.path.getsize(part_path) < expected_total:
                            try:
                                os.remove(part_path)
                            except Exception:
                                pass
                            self.send_error(502, f"Incomplete transfer from CDN for {rel_path}")
                            return

                        os.replace(part_path, local_path)
                        return self.serve_local_file(local_path)
                except Exception:
                    pass

                self.send_error(404, f"File not found: {rel_path}")

        return Handler

# ==============================================================================
# GAME CATALOG & ARCHIVE MANAGER
# ==============================================================================

class GameCatalog:
    """
    Manages persistent game registry in 'game_catalog.json' and syncs with 'DOWNLOADED_GAMES.md'.
    Tracks games whether active on disk, archived (files deleted to save space), or discarded.
    Enables update checking, version detection, and re-downloading without local files.
    """
    CATALOG_FILE = "game_catalog.json"
    MARKDOWN_FILE = "DOWNLOADED_GAMES.md"

    @classmethod
    def load_catalog(cls):
        if os.path.exists(cls.CATALOG_FILE):
            try:
                with open(cls.CATALOG_FILE, "r", encoding="utf-8") as f:
                    return json.load(f)
            except Exception:
                pass
        return {}

    @classmethod
    def save_catalog(cls, catalog):
        try:
            with open(cls.CATALOG_FILE, "w", encoding="utf-8") as f:
                json.dump(catalog, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"[!] Warning: Could not save catalog: {e}")

    @classmethod
    def detect_version_from_folder(cls, folder_path):
        """
        Multi-layered version detection inspecting internal game files rather than just folder name:
        1. Explicit 'game_version' / 'version' inside game_meta.json (filtering out Twine/SugarCube engine strings)
        2. Remote CDN / Source URLs in game_meta.json (e.g. /v_1.10/, /v_0.79/, /v_ch.3/, /episode_1/)
        3. <title> tag in index.html (e.g. 'Space Adventure 0.3' -> 'v0.3', 'Game Title v1.0.3.1' -> 'v1.0.3.1')
        4. Folder name suffix (-v1.10, -v0.79)
        """
        folder_name = os.path.basename(folder_path)

        # 1. Inspect game_meta.json
        meta_path = os.path.join(folder_path, "game_meta.json")
        meta = {}
        if os.path.exists(meta_path):
            try:
                with open(meta_path, "r", encoding="utf-8") as f:
                    meta = json.load(f)
            except Exception:
                pass

        # Check URLs in meta for CDN version segments
        for u_key in ["cdn_url", "source_url", "game_url"]:
            u = meta.get(u_key)
            if u:
                m_v = re.search(r'/(?:v_|v|ver_?)([\d]+(?:\.[\d\w\-]+)+)/', u, re.I)
                if m_v:
                    return "v" + m_v.group(1).lstrip('vV')
                m_ch = re.search(r'/(v_ch\.?[\d\w]+)/', u, re.I)
                if m_ch:
                    return m_ch.group(1).replace('_', '')
                m_ep = re.search(r'/(episode_[\d\w]+)/', u, re.I)
                if m_ep:
                    return m_ep.group(1)

        # 2. Inspect index.html <title>
        index_path = os.path.join(folder_path, "index.html")
        if os.path.exists(index_path):
            try:
                with open(index_path, "r", encoding="utf-8", errors="ignore") as f:
                    head = f.read(30000)
                m_title = re.search(r'<title>([^<]+)</title>', head, re.I)
                if m_title:
                    t = m_title.group(1).strip()
                    m_v = re.search(r'[\(\[\{]?(?:v(?:er)?\.?\s*|build\s*|\b)([0-9]+(?:\.[0-9a-zA-Z_\-]+)+)[\)\]\}]?', t, re.I)
                    if m_v:
                        val = m_v.group(1)
                        if val not in ["2.37.3", "2.36.1", "2.9.2"]:
                            return "v" + val.lstrip('vV')
            except Exception:
                pass

        # 3. Check folder name suffix
        m_fv = re.search(r'-(v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', folder_name, re.I)
        if m_fv:
            return m_fv.group(1)

        # 4. Check if meta had an unflagged valid version
        v = meta.get("version")
        if v and v not in ["2.37.3", "2.36.1", "2.9.2", "v2.9.2", "v2.10.0", "v2.12.0"]:
            return v if v.startswith("v") else f"v{v}"

        return "v1.0"

    @classmethod
    def parse_markdown_metadata(cls):
        """Extracts existing human-entered tracking info from DOWNLOADED_GAMES.md."""
        if not os.path.exists(cls.MARKDOWN_FILE):
            return {}
        try:
            with open(cls.MARKDOWN_FILE, "r", encoding="utf-8") as f:
                text = f.read()
        except Exception:
            return {}

        entries = {}
        # HTML Games table: | Game Title | Play Status | Last Downloaded | Directory | Portal URL | CDN Base URL |
        html_sec = re.search(r'### HTML Games.*?(?=###|\Z)', text, re.DOTALL)
        if html_sec:
            for line in html_sec.group(0).splitlines():
                if not line.startswith('|') or 'Game Title' in line or ':---' in line:
                    continue
                parts = [p.strip() for p in line.split('|')[1:-1]]
                if len(parts) >= 6:
                    title = re.sub(r'[*_]', '', parts[0]).strip()
                    entries[title] = {
                        "engine": "html",
                        "status": parts[1].strip(),
                        "last_downloaded": parts[2].strip(),
                        "directory": parts[3].strip('` '),
                        "portal_url": parts[4].strip('` '),
                        "cdn_url": parts[5].strip('` ')
                    }

        # Ren'Py Games table: | Game Title | Last Downloaded | Directory | Portal URL | CDN Base URL |
        renpy_sec = re.search(r'### Ren\'Py Games.*?(?=##|\Z)', text, re.DOTALL)
        if renpy_sec:
            for line in renpy_sec.group(0).splitlines():
                if not line.startswith('|') or 'Game Title' in line or ':---' in line:
                    continue
                parts = [p.strip() for p in line.split('|')[1:-1]]
                if len(parts) >= 5:
                    title = re.sub(r'[*_]', '', parts[0]).strip()
                    is_deleted = "deleted" in parts[1].lower()
                    entries[title] = {
                        "engine": "renpy",
                        "status": "🚫 Deleted / Discarded" if is_deleted else "⏳ Unplayed",
                        "last_downloaded": parts[1].strip(),
                        "directory": parts[2].strip('` '),
                        "portal_url": parts[3].strip('` '),
                        "cdn_url": parts[4].strip('` ')
                    }

        # Discarded games section
        disc_sec = re.search(r'## 🚫 Deleted / Discarded Games.*?(?=##|\Z)', text, re.DOTALL)
        if disc_sec:
            for line in disc_sec.group(0).splitlines():
                m = re.match(r'\d+\.\s+\*\*([^*]+)\*\*(?:\s*\(([^)]+)\))?\s*—\s*(.*)', line)
                if m:
                    t = m.group(1).strip()
                    v = m.group(2) or "v1.0"
                    reason = m.group(3).strip()
                    m_v_in_t = re.search(r'\s*\((v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)\)$', t, re.I)
                    if m_v_in_t:
                        v = m_v_in_t.group(1)
                        t = t[:m_v_in_t.start()].strip()
                    if t not in entries:
                        entries[t] = {
                            "status": "🚫 Deleted / Discarded",
                            "version": v,
                            "notes": reason
                        }
                    else:
                        entries[t]["status"] = "🚫 Deleted / Discarded"
                        entries[t]["notes"] = reason

        return entries

    @classmethod
    def sync_catalog(cls, scan_dir="downloads"):
        """
        Scans disk and markdown to populate or refresh 'game_catalog.json'.
        Keeps all local files completely untouched.
        """
        print("\n" + "=" * 80)
        print(" GameGrabber - Catalog Synchronization")
        print("=" * 80)
        catalog = cls.load_catalog()
        md_data = cls.parse_markdown_metadata()

        game_paths = GameUpdateChecker.find_game_directories(scan_dir) if os.path.exists(scan_dir) else []
        print(f"[*] Found {len(game_paths)} game folder(s) on disk.")
        print(f"[*] Found {len(md_data)} tracked entry/entries in {cls.MARKDOWN_FILE}.\n")

        # 1. Ingest active disk folders
        for gp in game_paths:
            folder_name = os.path.basename(gp)
            parent = os.path.basename(os.path.dirname(gp))
            engine = parent if parent in ["html", "renpy"] else "game"

            meta_file = os.path.join(gp, "game_meta.json")
            meta = {}
            if os.path.exists(meta_file):
                try:
                    with open(meta_file, "r", encoding="utf-8") as f:
                        meta = json.load(f)
                except Exception:
                    pass

            version = cls.detect_version_from_folder(gp)
            raw_title = meta.get("game_name") or re.sub(r'-(v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', '', folder_name, flags=re.I)
            raw_title = re.sub(r'[\s\-_]v?\d+(?:\.[\d\w\-]+)+$', '', raw_title, flags=re.I)
            clean_title = raw_title.replace('_', ' ').strip()

            # Find matching md entry
            md_match = None
            for md_t, md_entry in md_data.items():
                if md_t.lower() == clean_title.lower() or folder_name.lower().startswith(md_t.lower().replace(' ', '_')) or md_t.lower().replace(' ', '_') in folder_name.lower():
                    md_match = md_entry
                    clean_title = md_t
                    break

            portal_url = (md_match.get("portal_url") if md_match else None) or ""
            cdn_url = meta.get("cdn_url") or meta.get("game_url") or meta.get("source_url") or (md_match.get("cdn_url") if md_match else "") or ""
            status = (md_match.get("status") if md_match else None) or "🎮 Active on Disk"

            # Each folder on disk has its own distinct key in catalog
            key = folder_name
            for k, ex in catalog.items():
                if k.lower() == folder_name.lower() or (ex.get("directory", "").replace('\\', '/').rstrip('/') == gp.replace('\\', '/').rstrip('/')):
                    key = k
                    break

            catalog[key] = {
                "title": clean_title,
                "version": version,
                "engine": engine,
                "directory": gp.replace('\\', '/'),
                "portal_url": portal_url,
                "cdn_url": cdn_url,
                "status": status if "Archived" not in status else "🎮 Active on Disk",
                "on_disk": True,
                "last_downloaded": (md_match.get("last_downloaded") if md_match else None) or datetime.fromtimestamp(os.path.getmtime(gp), tz=timezone.utc).strftime('%Y-%m-%d'),
                "last_checked": datetime.now(timezone.utc).strftime('%Y-%m-%d')
            }
            print(f"  [+] Synced: {clean_title:<32} ({version}) -> {gp}")

        # 2. Ingest markdown-only or discarded entries not on disk
        for md_t, md_entry in md_data.items():
            already = False
            for k, ex in catalog.items():
                if ex.get("title", "").lower() == md_t.lower() and ex.get("version", "v1.0") == md_entry.get("version", "v1.0"):
                    already = True
                    break
            if not already:
                key = f"{md_t.replace(' ', '_')}-{md_entry.get('version', 'v1.0')}"
                catalog[key] = {
                    "title": md_t,
                    "version": md_entry.get("version", "v1.0"),
                    "engine": md_entry.get("engine", "html"),
                    "directory": md_entry.get("directory", ""),
                    "portal_url": md_entry.get("portal_url", ""),
                    "cdn_url": md_entry.get("cdn_url", ""),
                    "status": md_entry.get("status", "📦 Archived (Deleted Locally)"),
                    "on_disk": False,
                    "last_downloaded": md_entry.get("last_downloaded", "Unknown"),
                    "last_checked": datetime.now(timezone.utc).strftime('%Y-%m-%d')
                }
                print(f"  [+] Added from log: {md_t:<32} ({md_entry.get('version', 'v1.0')}) [Archived / Not on disk]")

        cls.save_catalog(catalog)
        cls.sync_markdown(catalog)
        print("=" * 80)
        print(f"[+] Catalog successfully synchronized! Total tracked games: {len(catalog)}")
        print("=" * 80 + "\n")
        return catalog

    @classmethod
    def register_game(cls, target, portal_url=None, cdn_url=None):
        """
        Explicitly registers a game into the catalog without deleting local files.
        Can register an existing folder, or an online URL.
        """
        catalog = cls.load_catalog()
        portal_arg = portal_url

        # Check if target is a local directory
        local_dir = None
        for cand in [target, os.path.join("downloads", "html", target), os.path.join("downloads", "renpy", target), os.path.join("downloads", target)]:
            if os.path.isdir(cand):
                local_dir = cand
                break

        if local_dir:
            folder_name = os.path.basename(local_dir)
            parent = os.path.basename(os.path.dirname(local_dir))
            engine = parent if parent in ["html", "renpy"] else "html"
            version = cls.detect_version_from_folder(local_dir)

            meta_file = os.path.join(local_dir, "game_meta.json")
            meta = {}
            if os.path.exists(meta_file):
                try:
                    with open(meta_file, "r", encoding="utf-8") as f:
                        meta = json.load(f)
                except Exception:
                    pass

            raw_title = meta.get("game_name") or re.sub(r'-(v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', '', folder_name, flags=re.I)
            clean_title = raw_title.replace('_', ' ').strip()
            g_url = portal_arg or ""
            c_url = cdn_url or meta.get("cdn_url") or meta.get("game_url") or meta.get("source_url") or ""

            catalog[folder_name] = {
                "title": clean_title,
                "version": version,
                "engine": engine,
                "directory": local_dir.replace('\\', '/'),
                "portal_url": g_url,
                "cdn_url": c_url,
                "status": "🎮 Active on Disk",
                "on_disk": True,
                "last_downloaded": datetime.fromtimestamp(os.path.getmtime(local_dir), tz=timezone.utc).strftime('%Y-%m-%d'),
                "last_checked": datetime.now(timezone.utc).strftime('%Y-%m-%d')
            }
            cls.save_catalog(catalog)
            cls.sync_markdown(catalog)
            print("\n" + "=" * 80)
            print(f"[+] Successfully registered '{clean_title}' ({version}) into catalog!")
            print(f"[*] Directory : {local_dir}")
            print(f"[*] Status    : 🎮 Active on Disk (Files completely preserved)")
            print("=" * 80 + "\n")
            return

        # Target is a URL
        if target.startswith(("http://", "https://")):
            clean_title, version, folder_name = extract_game_identity("", target)
            g_url = target if GameURLExtractor.is_portal_url(target) else ""
            c_url = "" if g_url else target

            catalog[folder_name] = {
                "title": clean_title.replace('_', ' '),
                "version": version,
                "engine": "html",
                "directory": "",
                "portal_url": g_url,
                "cdn_url": c_url,
                "status": "📋 Tracked (Not Downloaded)",
                "on_disk": False,
                "last_downloaded": "Never",
                "last_checked": datetime.now(timezone.utc).strftime('%Y-%m-%d')
            }
            cls.save_catalog(catalog)
            cls.sync_markdown(catalog)
            print("\n" + "=" * 80)
            print(f"[+] Successfully registered online game '{clean_title}' ({version}) into catalog!")
            print(f"[*] Tracked URL : {target}")
            print(f"[*] Status      : 📋 Tracked (Not Downloaded)")
            print("=" * 80 + "\n")
            return

        print(f"[X] Error: Could not resolve target '{target}' to a local game folder or valid URL.")

    @classmethod
    def find_matching_disk_games(cls, target, scan_dir="downloads"):
        """
        Discovers all local game installations matching target by:
        1. Exact directory path or folder name
        2. Catalog title (e.g. "Space Adventure")
        3. Normalized title / slug
        4. Title + version string (e.g. "Space Adventure v1.10")
        Returns a list of dicts sorted with newest version first:
        [{"dir": path, "folder": name, "title": title, "version": ver, "size": size, "ver_match": bool, "meta": dict}, ...]
        """
        if not target:
            return []
        raw_target = target.strip('\'" \t\r\n')
        target_norm = re.sub(r'[^a-zA-Z0-9]', '', raw_target).lower()

        # Check if user specified a version in target string (e.g. "Game Title v1.10" or "Game_Folder-v3.1")
        m_ver = re.search(r'[\s\-_]v?(\d+(?:\.[\d\w\-]+)+)', raw_target, re.I)
        target_ver = m_ver.group(1).lower() if m_ver else None
        target_base = re.sub(r'[\s\-_]+v?\d+(?:\.[\d\w\-]+)+.*$', '', raw_target, flags=re.I).strip() if target_ver else raw_target
        target_base_norm = re.sub(r'[^a-zA-Z0-9]', '', target_base).lower()

        disk_dirs = GameUpdateChecker.find_game_directories(scan_dir) if os.path.exists(scan_dir) else []
        for cand in [raw_target, os.path.join(scan_dir, "html", raw_target), os.path.join(scan_dir, "renpy", raw_target), os.path.join(scan_dir, raw_target)]:
            if os.path.isdir(cand) and cand not in disk_dirs:
                disk_dirs.append(cand)

        catalog = cls.load_catalog()
        matches = []
        seen_dirs = set()

        for d_path in disk_dirs:
            norm_d = os.path.abspath(d_path)
            if norm_d in seen_dirs:
                continue
            seen_dirs.add(norm_d)

            folder_name = os.path.basename(d_path)
            ver = cls.detect_version_from_folder(d_path)

            meta_file = os.path.join(d_path, "game_meta.json")
            meta = {}
            if os.path.exists(meta_file):
                try:
                    with open(meta_file, "r", encoding="utf-8") as f:
                        meta = json.load(f)
                except Exception:
                    pass

            cat_title = catalog.get(folder_name, {}).get("title")
            raw_title = cat_title or meta.get("game_name") or re.sub(r'-(v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', '', folder_name, flags=re.I)
            raw_title = re.sub(r'[\s\-_]v?\d+(?:\.[\d\w\-]+)+$', '', raw_title, flags=re.I)
            clean_title = raw_title.replace('_', ' ').strip()

            title_norm = re.sub(r'[^a-zA-Z0-9]', '', clean_title).lower()
            folder_norm = re.sub(r'[^a-zA-Z0-9]', '', folder_name).lower()
            ver_clean = ver.lstrip('vV').lower()

            is_match = False
            ver_match = False

            if os.path.abspath(d_path) == os.path.abspath(raw_target) or folder_name.lower() == raw_target.lower():
                is_match = True
                ver_match = True
            elif clean_title.lower() == raw_target.lower() or title_norm == target_norm:
                is_match = True
            elif clean_title.lower() == target_base.lower() or title_norm == target_base_norm:
                is_match = True
            elif target_base_norm and len(target_base_norm) >= 3 and (target_base_norm in folder_norm or target_base_norm in title_norm):
                is_match = True

            if is_match:
                if target_ver and (target_ver in ver_clean or target_ver in folder_norm):
                    ver_match = True
                try:
                    d_size = GameCompactor.get_directory_size(d_path)
                except Exception:
                    d_size = 0
                matches.append({
                    "dir": d_path,
                    "folder": folder_name,
                    "title": clean_title,
                    "version": ver,
                    "size": d_size,
                    "ver_match": ver_match,
                    "meta": meta
                })

        # Sort matches so newest version is first
        matches.sort(key=lambda x: parse_version_tuple(x["version"]), reverse=True)
        return matches

    @classmethod
    def _execute_archive_single(cls, match, catalog):
        """Helper to archive a single matched game directory."""
        local_dir = match["dir"]
        folder_name = match["folder"]
        clean_title = match["title"]
        version = match["version"]
        dir_size = match["size"]
        meta = match.get("meta", {})
        size_str = f"{dir_size / (1024 * 1024):.1f} MB" if dir_size < 1024 * 1024 * 1024 else f"{dir_size / (1024 * 1024 * 1024):.2f} GB"

        cat_entry = catalog.get(folder_name, {})
        portal_url = cat_entry.get("portal_url") or ""
        cdn_url = meta.get("cdn_url") or meta.get("game_url") or meta.get("source_url") or cat_entry.get("cdn_url") or ""

        if not portal_url:
            md_data = cls.parse_markdown_metadata()
            for md_t, md_e in md_data.items():
                if md_t.lower() == clean_title.lower():
                    portal_url = md_e.get("portal_url", "")
                    if not cdn_url:
                        cdn_url = md_e.get("cdn_url", "")
                    break

        catalog[folder_name] = {
            "title": clean_title,
            "version": version,
            "engine": cat_entry.get("engine", "html"),
            "directory": local_dir.replace('\\', '/'),
            "portal_url": portal_url,
            "cdn_url": cdn_url,
            "status": "📦 Archived (Deleted Locally)",
            "on_disk": False,
            "last_downloaded": cat_entry.get("last_downloaded") or datetime.fromtimestamp(os.path.getmtime(local_dir), tz=timezone.utc).strftime('%Y-%m-%d'),
            "last_checked": datetime.now(timezone.utc).strftime('%Y-%m-%d'),
            "archived_date": datetime.now(timezone.utc).strftime('%Y-%m-%d')
        }
        cls.save_catalog(catalog)

        try:
            shutil.rmtree(local_dir)
            print(f"[+] Successfully deleted '{local_dir}'! Freed {size_str} of disk space.")
        except Exception as e:
            print(f"[!] Warning: Error while deleting directory: {e}")

        cls.sync_markdown(catalog)
        print(f"[+] Catalog updated: '{clean_title}' ({version}) -> 📦 Archived (Deleted Locally).\n")
        return True

    @classmethod
    def _prompt_and_archive_single(cls, match, catalog, auto_yes):
        local_dir = match["dir"]
        clean_title = match["title"]
        version = match["version"]
        dir_size = match["size"]
        meta = match.get("meta", {})
        folder_name = match["folder"]
        size_str = f"{dir_size / (1024 * 1024):.1f} MB" if dir_size < 1024 * 1024 * 1024 else f"{dir_size / (1024 * 1024 * 1024):.2f} GB"

        cat_entry = catalog.get(folder_name, {})
        portal_url = cat_entry.get("portal_url") or ""
        cdn_url = meta.get("cdn_url") or meta.get("game_url") or meta.get("source_url") or cat_entry.get("cdn_url") or ""

        if not portal_url:
            md_data = cls.parse_markdown_metadata()
            for md_t, md_e in md_data.items():
                if md_t.lower() == clean_title.lower():
                    portal_url = md_e.get("portal_url", "")
                    if not cdn_url:
                        cdn_url = md_e.get("cdn_url", "")
                    break

        print("\n" + "=" * 80)
        print(" GameGrabber - Archive & Reclaim Storage")
        print("=" * 80)
        print(f"[*] Game Title       : {clean_title}")
        print(f"[*] Detected Version : {version}")
        print(f"[*] Local Directory  : {os.path.abspath(local_dir)}")
        print(f"[*] Disk Space Freed : {size_str}")
        print(f"[*] Portal URL       : {portal_url or 'N/A'}")
        print(f"[*] Direct CDN URL   : {cdn_url or 'N/A'}")
        print("-" * 80)
        print("[!] All version and URL metadata will be preserved in 'game_catalog.json' & 'DOWNLOADED_GAMES.md'.")
        print("[!] You can check updates and re-download fresh anytime with `scraper.py --updateall`.")
        print("=" * 80)

        if not auto_yes:
            try:
                ans = input(f"\n[?] Are you sure you want to archive '{clean_title}' ({version}) and delete this folder? [y/N]: ").strip().lower()
                if ans not in ['y', 'yes']:
                    print("[*] Archiving cancelled by user.")
                    return False
            except (KeyboardInterrupt, EOFError):
                print("\n[*] Aborted.")
                return False

        return cls._execute_archive_single(match, catalog)

    @classmethod
    def archive_game(cls, target, auto_yes=False):
        """
        Saves metadata & version into catalog as Archived, then safely deletes local files to reclaim disk space.
        Supports:
        - The name displayed in the catalog (e.g. "Game Title")
        - Exact folder names (e.g. "Folder name")
        - Directory paths (e.g. "downloads/html/Game_Folder-v1.0")
        If multiple versions exist on disk, displays all versions and prompts which one to archive.
        """
        catalog = cls.load_catalog()
        matches = cls.find_matching_disk_games(target)

        if not matches:
            target_norm = re.sub(r'[^a-zA-Z0-9]', '', target).lower()
            cat_matches = [e for k, e in catalog.items() if e.get("title", "").lower() == target.lower() or target_norm == re.sub(r'[^a-zA-Z0-9]', '', e.get("title", "")).lower() or target_norm in k.lower()]
            if cat_matches:
                print("\n" + "=" * 80)
                print(" GameGrabber - Archive Status")
                print("=" * 80)
                print(f"[*] Target '{target}' is already archived in the catalog (files not present on disk):")
                for cm in cat_matches:
                    print(f"    * {cm.get('title')} ({cm.get('version')}) - {cm.get('status')}")
                    if cm.get('portal_url'):
                        print(f"      Portal URL : {cm.get('portal_url')}")
                    if cm.get('cdn_url'):
                        print(f"      CDN URL    : {cm.get('cdn_url')}")
                print("-" * 80)
                print("[!] Re-download anytime using: python scraper.py \"<URL>\"")
                print("=" * 80 + "\n")
                return False

            print(f"[X] Error: No local game installation found matching '{target}'.")
            all_disk = cls.find_matching_disk_games("")
            if all_disk:
                print("[*] Active games on disk:")
                for ad in all_disk[:5]:
                    print(f"    * {ad['title']} ({ad['version']}) -> {ad['dir']}")
            print()
            return False

        # Check if user specified an exact version in the target string
        ver_matches = [m for m in matches if m["ver_match"]]
        if len(ver_matches) == 1 and len(matches) > 1:
            chosen = ver_matches[0]
            return cls._prompt_and_archive_single(chosen, catalog, auto_yes)

        if len(matches) == 1:
            return cls._prompt_and_archive_single(matches[0], catalog, auto_yes)

        # Multiple versions detected on disk!
        title = matches[0]["title"]
        print("\n" + "=" * 85)
        print(f" GameGrabber - Multiple Versions Detected for '{title}'")
        print("=" * 85)
        print(f"[*] Found {len(matches)} installed versions on disk:")
        print("-" * 85)
        total_size = sum(m["size"] for m in matches)
        tot_sz_str = f"{total_size / (1024 * 1024):.1f} MB" if total_size < 1024 * 1024 * 1024 else f"{total_size / (1024 * 1024 * 1024):.2f} GB"

        for i, m in enumerate(matches):
            d_sz = m["size"]
            sz_str = f"{d_sz / (1024 * 1024):.1f} MB" if d_sz < 1024 * 1024 * 1024 else f"{d_sz / (1024 * 1024 * 1024):.2f} GB"
            tag = "(Latest Version)" if i == 0 else "(Older Version)"
            print(f"  [{i+1}] Version: {m['version']:<10} | Size: {sz_str:>9} | Directory: {m['dir']} {tag}")

        print("-" * 85)
        print(f"  [A] Archive ALL {len(matches)} versions (Reclaim {tot_sz_str} total)")
        print(f"  [Q] Cancel / Quit")
        print("=" * 85)

        if auto_yes:
            print("[*] -y provided: archiving ALL versions...")
            for m in matches:
                cls._execute_archive_single(m, catalog)
            return True

        try:
            choice = input(f"\n[?] Which version do you want to archive? [1-{len(matches)}, A, or Q]: ").strip().lower()
        except (KeyboardInterrupt, EOFError):
            print("\n[*] Aborted.")
            return False

        if choice in ['q', 'quit', 'exit', '']:
            print("[*] Archiving cancelled by user.")
            return False

        if choice in ['a', 'all']:
            print(f"\n[*] Archiving all {len(matches)} versions of '{title}'...")
            for m in matches:
                cls._execute_archive_single(m, catalog)
            return True

        if choice.isdigit() and 1 <= int(choice) <= len(matches):
            selected = matches[int(choice) - 1]
            cls._execute_archive_single(selected, catalog)
            return True

        print("[*] Invalid selection. Archiving cancelled.")
        return False

    @classmethod
    def list_catalog(cls, sort_by_size=False):
        """Displays formatted catalog table with multi-version differences, disk sizes, and status breakdown."""
        catalog = cls.load_catalog()
        if not catalog:
            catalog = cls.sync_catalog()

        # Compute disk size for on-disk entries
        disk_sizes = {}
        for key, entry in catalog.items():
            d = entry.get("directory")
            if entry.get("on_disk") and d and os.path.exists(d):
                try:
                    disk_sizes[key] = GameCompactor.get_directory_size(d)
                except Exception:
                    disk_sizes[key] = 0
            else:
                disk_sizes[key] = 0

        # Group entries by normalized game title to analyze version differences
        title_groups = {}
        for key, entry in catalog.items():
            t = entry.get("title", key)
            t_norm = re.sub(r'[^a-zA-Z0-9]', '', t).lower()
            title_groups.setdefault(t_norm, []).append((key, entry))

        # Generate version notes per entry
        version_notes = {}
        for t_norm, entries in title_groups.items():
            on_disk_entries = [e for _, e in entries if e.get("on_disk", False)]
            archived_entries = [e for _, e in entries if not e.get("on_disk", False) and "Archived" in e.get("status", "")]
            all_versions = [e.get("version", "v1.0") for _, e in entries]

            on_disk_entries.sort(key=lambda x: parse_version_tuple(x.get("version")), reverse=True)
            archived_entries.sort(key=lambda x: parse_version_tuple(x.get("version")), reverse=True)

            if len(on_disk_entries) > 1:
                latest_v = on_disk_entries[0].get("version")
                for key, e in entries:
                    if e.get("on_disk", False):
                        if e.get("version") == latest_v:
                            other_vers = [od.get("version") for od in on_disk_entries if od.get("version") != latest_v]
                            version_notes[key] = f"Latest ({', '.join(other_vers)} also on disk)"
                        else:
                            version_notes[key] = f"Older version (latest on disk: {latest_v})"
                    else:
                        version_notes[key] = f"Archived prior version (active: {latest_v})"
            elif len(on_disk_entries) == 1 and archived_entries:
                active_v = on_disk_entries[0].get("version")
                arch_v_str = ", ".join(ae.get("version") for ae in archived_entries)
                for key, e in entries:
                    if e.get("on_disk", False):
                        version_notes[key] = f"Active on disk (prior {arch_v_str} archived)"
                    else:
                        version_notes[key] = f"Archived prior version (superseded by {active_v})"
            elif len(entries) > 1:
                for key, e in entries:
                    version_notes[key] = f"Tracked: {', '.join(set(all_versions))}"

        def _fmt_size(b):
            if not b:
                return "-"
            if b < 1024 * 1024:
                return f"{b / 1024:.1f} KB"
            elif b < 1024 * 1024 * 1024:
                return f"{b / (1024 * 1024):.1f} MB"
            else:
                return f"{b / (1024 * 1024 * 1024):.2f} GB"

        if sort_by_size:
            sorted_items = sorted(catalog.items(), key=lambda x: (disk_sizes.get(x[0], 0), x[1].get('title', '')), reverse=True)
        else:
            sorted_items = sorted(catalog.items(), key=lambda x: (not x[1].get('on_disk', False), x[1].get('title', '')))

        print("\n" + "=" * 115)
        sort_note = " (Sorted by Disk Size Descending)" if sort_by_size else ""
        print(f" GameGrabber - Persistent Game Catalog ({len(catalog)} Tracked Games){sort_note}")
        print("=" * 115)
        print(f"{'Game Title':<28} | {'Version':<9} | {'Status':<22} | {'Disk Size':<10} | {'On Disk':<7} | {'Version Details'}")
        print("-" * 115)
        for key, entry in sorted_items:
            title = entry.get("title", key)
            ver = entry.get("version", "v1.0")
            st = entry.get("status", "Unknown")
            sz_str = _fmt_size(disk_sizes.get(key, 0)) if entry.get("on_disk") else "Archived"
            on_d = "YES" if entry.get("on_disk", False) else "NO"
            v_note = version_notes.get(key, "")
            print(f"{title[:28]:<28} | {ver:<9} | {st[:22]:<22} | {sz_str:<10} | {on_d:<7} | {v_note}")
        print("=" * 115)

        # Highlight multi-version games on disk
        multi_disk = {t: ents for t, ents in title_groups.items() if len([e for _, e in ents if e.get("on_disk", False)]) > 1}
        if multi_disk:
            print("\n" + "-" * 115)
            print(" 📌 MULTI-VERSION GAMES DETECTED ON DISK:")
            for t_norm, ents in multi_disk.items():
                title_name = ents[0][1].get("title")
                active_list = [e for _, e in ents if e.get("on_disk", False)]
                active_list.sort(key=lambda x: parse_version_tuple(x.get("version")), reverse=True)
                print(f"  * {title_name}:")
                for idx, e in enumerate(active_list):
                    tag = "(Latest)" if idx == 0 else "(Older)"
                    print(f"    - {e.get('version'):<10} {tag:<8} -> {e.get('directory', 'N/A')}")
                print(f"    💡 To archive an older version and reclaim space: python scraper.py --archive \"{title_name}\"")
            print("-" * 115)
        print()

    @classmethod
    def report_size(cls, target=None, probe_remote=False, verify_ssl=True, max_workers=8):
        """
        Reports total download and disk size for a game, folder, category, or all downloads without downloading.
        """
        def _fmt_size(b):
            if not b:
                return "0 B"
            if b < 1024 * 1024:
                return f"{b / 1024:.1f} KB"
            elif b < 1024 * 1024 * 1024:
                return f"{b / (1024 * 1024):.1f} MB"
            else:
                return f"{b / (1024 * 1024 * 1024):.2f} GB"

        # Case 1: Remote URL
        if target and target.startswith(("http://", "https://")):
            grab_game(
                url=target,
                estimate_size=True,
                no_verify=not verify_ssl,
                max_workers=max_workers
            )
            return

        # Case 2: Matching local game or catalog game
        if target and target not in ["downloads", "downloads/", "downloads/html", "downloads/renpy", "html", "renpy"]:
            matches = cls.find_matching_disk_games(target)
            if matches:
                m = matches[0]
                d_path = m["dir"]
                title = m["title"]
                ver = m["version"]
                size_bytes = m["size"]
                file_count = sum(len(f_list) for _, _, f_list in os.walk(d_path))
                print("\n" + "=" * 80)
                print(" GameGrabber - Local Game Size & Storage Breakdown")
                print("=" * 80)
                print(f"[*] Game Title       : {title}")
                print(f"[*] Detected Version : {ver}")
                print(f"[*] Directory        : {os.path.abspath(d_path)}")
                print(f"[+] Local Disk Size  : {_fmt_size(size_bytes)} across {file_count:,} files")

                # Check for remote URL
                meta = m.get("meta", {})
                cat = cls.load_catalog()
                cat_e = cat.get(m["folder"], {})
                remote_url = meta.get("game_url") or meta.get("cdn_url") or meta.get("source_url") or cat_e.get("cdn_url") or cat_e.get("portal_url")
                if remote_url:
                    print(f"[*] Remote Origin URL: {remote_url}")
                    if probe_remote:
                        print("-" * 80)
                        print("[*] Probing remote asset size from origin CDN...")
                        try:
                            grab_game(
                                url=remote_url,
                                estimate_size=True,
                                no_verify=not verify_ssl,
                                max_workers=max_workers
                            )
                        except Exception as ex:
                            print(f"[!] Remote size probe error: {ex}\n")
                    else:
                        print(f"[*] To probe remote CDN download size: python scraper.py \"{remote_url}\" --size")
                print("=" * 80 + "\n")
                return

        # Case 3: Scan directory (defaults to downloads/ or target directory)
        scan_dir = target if (target and os.path.isdir(target)) else "downloads"
        print("\n" + "=" * 90)
        print(f" GameGrabber - Local Game Sizes & Storage Report ({scan_dir})")
        print("=" * 90)

        disk_dirs = GameUpdateChecker.find_game_directories(scan_dir) if os.path.exists(scan_dir) else []
        if not disk_dirs:
            print(f"[!] No downloaded game installations found in '{scan_dir}'.\n")
            return

        game_sizes = []
        total_disk_bytes = 0
        total_files = 0
        for gp in disk_dirs:
            folder = os.path.basename(gp)
            try:
                sz = GameCompactor.get_directory_size(gp)
                cnt = sum(len(f_list) for _, _, f_list in os.walk(gp))
            except Exception:
                sz = 0
                cnt = 0
            ver = cls.detect_version_from_folder(gp)
            raw_t = re.sub(r'-(v[0-9]+(?:\.[0-9a-zA-Z_\-]+)*)$', '', folder, flags=re.I)
            raw_t = re.sub(r'[\s\-_]v?\d+(?:\.[\d\w\-]+)+$', '', raw_t, flags=re.I)
            title = raw_t.replace('_', ' ').strip()
            game_sizes.append((sz, cnt, title, ver, folder, gp))
            total_disk_bytes += sz
            total_files += cnt

        game_sizes.sort(key=lambda x: x[0], reverse=True)

        print(f"{'Game Title':<32} | {'Version':<9} | {'Disk Size':<11} | {'Files':<8} | {'Folder'}")
        print("-" * 90)
        for sz, cnt, title, ver, folder, gp in game_sizes:
            print(f"{title[:32]:<32} | {ver:<9} | {_fmt_size(sz):<11} | {cnt:<8,} | {folder}")
        print("=" * 90)
        print(f"[+] Total Storage Used : {_fmt_size(total_disk_bytes)} across {len(game_sizes)} game(s) ({total_files:,} total files)")
        print("=" * 90 + "\n")

    @classmethod
    def sync_markdown(cls, catalog=None):
        """Regenerates or updates DOWNLOADED_GAMES.md from catalog."""
        if catalog is None:
            catalog = cls.load_catalog()
        if not catalog:
            return

        lines = [
            "# Game Library & Download Tracking\n",
            "This document maintains a permanent log of all downloaded, archived, and tracked games in `GameGrabber`.\n",
            f"**Last Updated:** {datetime.now(timezone.utc).strftime('%Y-%m-%d')}  ",
            "**Strict Preference:** Male MC (Protagonist) Only.\n",
            "---\n",
            "## 🚫 Deleted / Discarded Games (DO NOT RE-DOWNLOAD)\n"
        ]

        # 1. Discarded
        disc_count = 1
        for k, e in sorted(catalog.items(), key=lambda x: x[1].get('title', '')):
            if "Discarded" in e.get("status", "") or "DO NOT RE-DOWNLOAD" in e.get("notes", ""):
                reason = e.get("notes") or "Deleted by user (DO NOT RE-DOWNLOAD)"
                lines.append(f"{disc_count}. **{e.get('title')} ({e.get('version', 'v1.0')})** — *{reason}*\n")
                disc_count += 1

        lines.extend([
            "---\n",
            "## 📦 Archived Games (Files Deleted to Free Space - Monitored for Updates)\n",
            "| Game Title | Last Version | Portal URL | CDN Base URL | Archived Date |\n",
            "| :--- | :---: | :--- | :--- | :---: |\n"
        ])
        for k, e in sorted(catalog.items(), key=lambda x: x[1].get('title', '')):
            if "Archived" in e.get("status", ""):
                p_u = e.get('portal_url') or 'N/A'
                lines.append(f"| **{e.get('title')}** | {e.get('version', 'v1.0')} | {p_u} | {e.get('cdn_url') or 'N/A'} | {e.get('archived_date', e.get('last_checked', ''))} |\n")

        lines.extend([
            "---\n",
            "## 🎮 Active Games on Disk\n",
            "| Game Title | Version | Play Status | Directory | Portal URL | CDN Base URL |\n",
            "| :--- | :---: | :---: | :--- | :--- | :--- |\n"
        ])
        for k, e in sorted(catalog.items(), key=lambda x: x[1].get('title', '')):
            if e.get("on_disk", False):
                p_u = e.get('portal_url') or 'N/A'
                lines.append(f"| **{e.get('title')}** | {e.get('version', 'v1.0')} | {e.get('status', '🎮 Active')} | `{e.get('directory', '')}` | {p_u} | {e.get('cdn_url') or 'N/A'} |\n")

        lines.append("\n---\n")
        try:
            with open(cls.MARKDOWN_FILE, "w", encoding="utf-8") as f:
                f.writelines(lines)
        except Exception as ex:
            print(f"[!] Warning: Could not update {cls.MARKDOWN_FILE}: {ex}")


# ==============================================================================
# GAME UPDATE CHECKER & CDN INTROSPECTOR
# ==============================================================================

class GameUpdateChecker:
    """Checks for game updates using lightweight HTTP HEAD requests, ETag/Last-Modified comparisons,
    and version path inspection without downloading heavy game files."""

    @staticmethod
    def generate_version_candidates(version_str):
        """Generates likely next version strings given an existing version."""
        candidates = []
        m_ch = re.match(r'v_ch\.?(\d+)', version_str, re.IGNORECASE)
        if m_ch:
            curr = int(m_ch.group(1))
            candidates.extend([f"v_ch.{curr+1}", f"v_ch.{curr+2}", f"v_ch{curr+1}"])
            return candidates

        m = re.match(r'v_?(\d+)(?:\.(\d+))?(?:\.(\d+))?', version_str, re.IGNORECASE)
        if m:
            major = int(m.group(1))
            minor = int(m.group(2)) if m.group(2) is not None else None
            patch = int(m.group(3)) if m.group(3) is not None else None
            prefix = "v_" if version_str.startswith("v_") else "v"

            if patch is not None:
                candidates.append(f"{prefix}{major}.{minor}.{patch+1}")
                candidates.append(f"{prefix}{major}.{minor+1}.0")
            elif minor is not None:
                m_str = m.group(2)
                if len(m_str) == 2 and m_str.startswith('0'):
                    candidates.append(f"{prefix}{major}.{minor+1:02d}")
                    candidates.append(f"{prefix}{major}.{minor+2:02d}")
                    candidates.append(f"{prefix}{major}.10")
                else:
                    candidates.append(f"{prefix}{major}.{minor+1}")
                    candidates.append(f"{prefix}{major}.{minor+2}")
                candidates.append(f"{prefix}{major+1}.0")
                candidates.append(f"{prefix}{major+1}.00")
            else:
                candidates.append(f"{prefix}{major+1}")
                candidates.append(f"{prefix}{major+1}.0")
        return candidates

    @classmethod
    def check_single_url(cls, target_url, local_mtime=None, local_etag=None, local_index_path=None, verify_ssl=True):
        """Checks if a remote game URL or CDN build has an update available."""
        target_url = normalize_url(target_url)
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
        }
        portal_iframe_url = None
        if GameURLExtractor.is_portal_url(target_url):
            try:
                r = requests.get(target_url, headers=headers, timeout=8, verify=verify_ssl)
                if r.status_code == 200:
                    soup = BeautifulSoup(r.text, 'html.parser')
                    iframe = soup.find('iframe')
                    if iframe and iframe.get('src'):
                        src = iframe.get('src')
                        if src.startswith('//'):
                            src = 'https:' + src
                        portal_iframe_url = normalize_url(src)
            except Exception:
                pass

        resolved_url = portal_iframe_url or target_url
        resolved_url = normalize_url(resolved_url)
        clean_url = resolved_url.split('?')[0]
        if clean_url.endswith('/'):
            clean_url += 'index.html'

        try:
            r = requests.head(clean_url, headers=headers, timeout=6, verify=verify_ssl)
            if r.status_code not in [200, 206, 301, 302] and clean_url.endswith('index.html'):
                zip_url = clean_url[:-10] + 'game.zip'
                r2 = requests.head(zip_url, headers=headers, timeout=6, verify=verify_ssl)
                if r2.status_code in [200, 206, 301, 302]:
                    r = r2
                    clean_url = zip_url

            if r.status_code not in [200, 206, 301, 302]:
                return {
                    "has_update": False,
                    "update_type": "error",
                    "status_code": r.status_code,
                    "message": f"Server returned HTTP {r.status_code}"
                }

            last_mod_str = r.headers.get("Last-Modified")
            remote_mtime = None
            if last_mod_str:
                try:
                    remote_mtime = parsedate_to_datetime(last_mod_str)
                except Exception:
                    pass
            remote_etag = r.headers.get("ETag")

            # Check for newer version folder on CDN
            v_match = re.search(r'/(v_[\d\.\w]+)/', clean_url, re.IGNORECASE)
            if v_match:
                current_v = v_match.group(1)
                candidates = cls.generate_version_candidates(current_v)
                for cand in candidates:
                    test_url = clean_url.replace(f"/{current_v}/", f"/{cand}/")
                    try:
                        probe = requests.head(test_url, headers=headers, timeout=4, verify=verify_ssl)
                        if probe.status_code in [200, 206]:
                            return {
                                "has_update": True,
                                "update_type": "version_bump",
                                "remote_url": test_url,
                                "new_version": cand,
                                "remote_mtime": remote_mtime,
                                "remote_etag": remote_etag,
                                "message": f"New version '{cand}' detected on CDN!"
                            }
                    except Exception:
                        pass

            # If timestamp or ETag changed on an HTML entry point, verify whether content actually changed (ignoring auto-audio)
            is_html_entry = clean_url.endswith('.html') or clean_url.endswith('/')
            if local_index_path and os.path.exists(local_index_path) and is_html_entry:
                if (remote_mtime and local_mtime and (remote_mtime - local_mtime).total_seconds() > 86400) or (remote_etag and local_etag and remote_etag != local_etag):
                    try:
                        r_content = requests.get(clean_url, headers=headers, timeout=6, verify=verify_ssl)
                        if r_content.status_code == 200:
                            with open(local_index_path, "r", encoding="utf-8", errors="replace") as lf:
                                loc_html = lf.read()
                            if normalize_html_for_comparison(loc_html) == normalize_html_for_comparison(r_content.text):
                                return {
                                    "has_update": False,
                                    "update_type": "none",
                                    "remote_url": clean_url,
                                    "new_version": None,
                                    "remote_mtime": remote_mtime,
                                    "remote_etag": remote_etag,
                                    "message": "Game is up to date (code verified identical; auto-audio manager preserved)."
                                }
                    except Exception:
                        pass

            # Check if remote build timestamp is newer than local download
            if remote_mtime and local_mtime:
                diff_seconds = (remote_mtime - local_mtime).total_seconds()
                if diff_seconds > 86400:  # Over 1 day newer
                    return {
                        "has_update": True,
                        "update_type": "timestamp_newer",
                        "remote_url": clean_url,
                        "new_version": None,
                        "remote_mtime": remote_mtime,
                        "remote_etag": remote_etag,
                        "message": f"Remote build updated on {remote_mtime.strftime('%Y-%m-%d')} (newer than local build)"
                    }

            # Check ETag changes
            if remote_etag and local_etag and remote_etag != local_etag:
                return {
                    "has_update": True,
                    "update_type": "etag_changed",
                    "remote_url": clean_url,
                    "new_version": None,
                    "remote_mtime": remote_mtime,
                    "remote_etag": remote_etag,
                    "message": "Remote ETag checksum changed (assets refreshed on CDN)"
                }

            return {
                "has_update": False,
                "update_type": "none",
                "remote_url": clean_url,
                "new_version": None,
                "remote_mtime": remote_mtime,
                "remote_etag": remote_etag,
                "message": "Game is up to date."
            }

        except Exception as e:
            return {
                "has_update": False,
                "update_type": "error",
                "message": f"Connection error: {e}"
            }

    @staticmethod
    def is_game_directory(path):
        """Determines if a directory contains a game (Ren'Py, Twine, HTML5, etc.)."""
        if not os.path.isdir(path):
            return False
        try:
            entries = set(os.listdir(path))
        except Exception:
            return False
        if "game_meta.json" in entries:
            return True
        if any(f in entries for f in ["game.zip", "renpy.wasm", "renpy.js", "renpy.data"]):
            return True
        if "index.html" in entries:
            return True
        if any(f in entries for f in ["data.js", "c2runtime.js", "c3runtime.js"]):
            return True
        return False

    @classmethod
    def find_game_directories(cls, root_dir):
        """Recursively walks root_dir to discover all game directories without descending into discovered games."""
        game_dirs = []
        if not os.path.exists(root_dir):
            return game_dirs

        if cls.is_game_directory(root_dir):
            return [root_dir]

        for root, dirs, files in os.walk(root_dir):
            keep_dirs = []
            for d in list(dirs):
                full_d = os.path.join(root, d)
                if cls.is_game_directory(full_d):
                    game_dirs.append(full_d)
                else:
                    keep_dirs.append(d)
            dirs[:] = keep_dirs

        return sorted(list(set(game_dirs)))

    @classmethod
    def check_all_downloaded_games(cls, target_dir="downloads", verify_ssl=True, max_workers=8):
        """Recursively discovers all games inside target_dir and checks for updates, integrating with catalog."""
        catalog = GameCatalog.load_catalog()

        game_paths = cls.find_game_directories(target_dir) if os.path.exists(target_dir) else []
        seen_folders = set()

        games_to_check = []
        for folder_path in game_paths:
            folder_name = os.path.basename(folder_path)
            seen_folders.add(folder_name.lower())
            parent_name = os.path.basename(os.path.dirname(folder_path))
            cat = parent_name if parent_name in ["html", "renpy"] else "game"

            meta_file = os.path.join(folder_path, "game_meta.json")
            meta = {}
            if os.path.exists(meta_file):
                try:
                    with open(meta_file, "r", encoding="utf-8") as f:
                        meta = json.load(f)
                except Exception:
                    pass

            local_mtime = None
            index_file = os.path.join(folder_path, "index.html")
            if os.path.exists(index_file):
                local_mtime = datetime.fromtimestamp(os.path.getmtime(index_file), tz=timezone.utc)
            elif os.path.exists(meta_file):
                local_mtime = datetime.fromtimestamp(os.path.getmtime(meta_file), tz=timezone.utc)

            # Robust internal version detection
            local_ver = GameCatalog.detect_version_from_folder(folder_path)

            url = meta.get("game_url") or meta.get("cdn_url") or meta.get("source_url")
            # If no URL in folder meta, check catalog
            if not url and folder_name in catalog:
                url = catalog[folder_name].get("portal_url") or catalog[folder_name].get("cdn_url")

            games_to_check.append({
                "folder": folder_name,
                "title": catalog.get(folder_name, {}).get("title", folder_name),
                "category": cat,
                "path": folder_path,
                "url": url,
                "local_version": local_ver,
                "local_etag": meta.get("etag"),
                "local_mtime": local_mtime,
                "archived": False
            })

        # Also check archived games from catalog that aren't on disk
        for cat_k, cat_e in catalog.items():
            if cat_e.get("status") and "Archived" in cat_e.get("status") and cat_k.lower() not in seen_folders:
                c_url = cat_e.get("portal_url") or cat_e.get("cdn_url")
                if c_url:
                    games_to_check.append({
                        "folder": cat_k,
                        "title": cat_e.get("title", cat_k),
                        "category": cat_e.get("engine", "archived"),
                        "path": None,
                        "url": c_url,
                        "local_version": cat_e.get("version", "v1.0"),
                        "local_etag": cat_e.get("etag"),
                        "local_mtime": None,
                        "archived": True
                    })

        if not games_to_check:
            print(f"[*] No game installations found inside '{target_dir}' or catalog.")
            return []

        print("=" * 95)
        print(f" Checking updates for {len(games_to_check)} game(s) ({len(game_paths)} active, {len(games_to_check)-len(game_paths)} archived)...")
        print("=" * 95)

        def worker(game):
            index_p = os.path.join(game["path"], "index.html") if game.get("path") else None
            res = cls.check_single_url(
                game["url"],
                local_mtime=game["local_mtime"],
                local_etag=game["local_etag"],
                local_index_path=index_p,
                verify_ssl=verify_ssl
            ) if game["url"] else {"has_update": False, "update_type": "no_url", "message": "No remote URL configured"}
            return game, res

        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            results = list(ex.map(worker, games_to_check))

        updates_found = []
        print(f"{'Game Title':<32} | {'Type':<8} | {'Version':<9} | {'Status':<16} | {'Details'}")
        print("-" * 95)
        for game, res in results:
            ver_str = game["local_version"] or "Unknown"
            type_str = f"📦 {game['category']}" if game["archived"] else game["category"]

            if res.get("has_update"):
                status_str = "[UPDATE AVAIL]"
                updates_found.append((game, res))
            elif res.get("update_type") == "none":
                status_str = "[UP TO DATE]"
            elif res.get("update_type") == "error":
                status_str = "[CHECK ERROR]"
            else:
                status_str = f"[{res.get('update_type', 'UNKNOWN').upper()}]"

            disp_title = game["title"][:30] + ".." if len(game["title"]) > 32 else game["title"]
            print(f"{disp_title:<32} | {type_str:<8} | {ver_str:<9} | {status_str:<16} | {res.get('message', '')}")

        print("=" * 95)
        if updates_found:
            print(f"\n[+] {len(updates_found)} game(s) have updates available:")
            for g, r in updates_found:
                new_tgt = r.get("remote_url", g["url"])
                arch_tag = " (Archived)" if g["archived"] else ""
                print(f"    * {g['title']}{arch_tag} [{g['local_version']}] -> {r.get('message')}")
        else:
            print("\n[+] All checked games are up to date!")
        print("=" * 95 + "\n")
        return updates_found

# ==============================================================================
# MAIN GAME GRABBER ORCHESTRATOR
# ==============================================================================

def grab_game(url, output_folder=None, headed=False, no_verify=False, wait_idle=8, serve=False, play_now=False, max_workers=8, proxy=None, no_videos=False, stream_only=False, limit_mb=None, diff_check=False, seed_folder=None, estimate_size=False):
    verify_ssl = not no_verify
    url = normalize_url(url)

    print("=" * 75)
    print(" GameGrabber - Universal Browser Game Scraper ")
    print("=" * 75)
    print(f"[*] Target URL : {url}")
    print(f"[*] Headless   : {not headed}")
    print(f"[*] SSL Verify : {verify_ssl}")
    if play_now:
        print("[*] Mode       : PLAY-NOW (Live On-Demand Streaming + Background Caching)")

    captured_responses = {}
    captured_urls = set()

    with sync_playwright() as p:
        launch_args = ["--disable-web-security", "--allow-running-insecure-content"]
        proxy_settings = {"server": proxy} if proxy else None
        browser = p.chromium.launch(
            headless=not headed,
            args=launch_args,
            proxy=proxy_settings
        )
        context = browser.new_context(
            user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
            ignore_https_errors=no_verify
        )
        page = context.new_page()

        def on_response(response):
            try:
                r_url = response.url
                if any(ad in r_url.lower() for ad in AD_DOMAINS):
                    return
                captured_urls.add(r_url)
                if response.status in [200, 206]:
                    content_len = response.headers.get("content-length")
                    if content_len and int(content_len) < 50 * 1024 * 1024:
                        body = response.body()
                        captured_responses[r_url] = body
            except Exception:
                pass

        page.on("response", on_response)

        # 1. Resolve Game URL if Portal
        game_url = url
        if GameURLExtractor.is_portal_url(url):
            try:
                game_url = GameURLExtractor.extract_game_url(page, url)
            except ConnectionError:
                browser.close()
                return

        game_url = normalize_url(game_url)
        print(f"[+] Final Game Target: {game_url}")

        # 2. Navigate to Game URL and sniff runtime network
        print("[*] Booting game in browser and intercepting network traffic...")
        try:
            page.goto(game_url, wait_until="domcontentloaded", timeout=45000)
        except Exception as e:
            print(f"[!] Warning on initial load: {e}")

        # Loading progress bar with ETA countdown and live network stats
        with tqdm(
            total=wait_idle,
            desc="Booting & Loading Assets",
            unit="s",
            bar_format="{desc}: {percentage:3.0f}%|{bar}| {n:.1f}/{total:.1f}s [{elapsed}<{remaining}, {postfix}]"
        ) as pbar:
            start_time = time.time()
            last_update = start_time
            while True:
                elapsed = time.time() - start_time
                if elapsed >= wait_idle:
                    pbar.n = wait_idle
                    pbar.refresh()
                    break
                step = time.time() - last_update
                if step >= 0.2:
                    pbar.n = min(elapsed, wait_idle)
                    cached_mb = sum(len(b) for b in captured_responses.values()) / (1024 * 1024)
                    pbar.set_postfix_str(f"{len(captured_urls)} requests, {cached_mb:.1f} MB cached")
                    pbar.refresh()
                    last_update = time.time()
                time.sleep(0.1)

        # Grab DOM content & title
        page_html = page.content()
        title = page.title() or ""

        # 3. Determine Game Title & Version for folder naming
        clean_title, detected_version, default_folder = extract_game_identity(title, url, page_html)
        print(f"[+] Game Title : {clean_title}")
        print(f"[+] Detected Version : {detected_version}")

        # 4. Introspect Game Engine
        engine_info = EngineIntrospector.inspect(page, captured_urls)
        detected_engine = engine_info.get("engine", "html5")
        print(f"[+] Engine Detected: {detected_engine.upper()}")

        # Extract Cookies and Headers for Python requests session
        cookies = context.cookies()
        session = requests.Session()
        if proxy:
            session.proxies.update({"http": proxy, "https": proxy})
        for c in cookies:
            session.cookies.set(c['name'], c['value'], domain=c['domain'], path=c['path'])
        session.headers.update({
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
            "Referer": game_url
        })

        browser.close()

    # 5. Determine output folder and check for version compatibility
    base_download_dir = "downloads"
    category = "renpy" if detected_engine == "renpy" else "html"
    category_dir = os.path.join(base_download_dir, category)
    os.makedirs(category_dir, exist_ok=True)

    if output_folder:
        target_folder = os.path.normpath(output_folder)
    else:
        cat_target = os.path.join(category_dir, default_folder)
        legacy_target = os.path.join(base_download_dir, default_folder)
        if not os.path.exists(cat_target) and os.path.exists(legacy_target) and os.path.isdir(legacy_target):
            target_folder = legacy_target
        else:
            target_folder = cat_target

    meta_path = os.path.join(target_folder, "game_meta.json")

    detected_prior_folder = None
    if os.path.exists(meta_path):
        try:
            with open(meta_path, "r", encoding="utf-8") as f:
                prev_meta = json.load(f)
            prev_version = prev_meta.get("version", "v1.0")

            if prev_version != detected_version:
                print("\n" + "=" * 75)
                print(f"[!] VERSION MISMATCH DETECTED:")
                print(f"    Existing download in '{target_folder}' is version: {prev_version}")
                print(f"    Remote game is newer version: {detected_version}")
                if output_folder:
                    new_folder = target_folder
                else:
                    new_folder = os.path.join(category_dir, f"{clean_title}-{detected_version}")
                print(f"[*] Resuming in folder '{new_folder}' to prevent data corruption!")
                print("=" * 75 + "\n")
                detected_prior_folder = target_folder
                target_folder = new_folder
                meta_path = os.path.join(target_folder, "game_meta.json")
            else:
                print(f"[+] Found existing '{prev_version}' download in '{target_folder}'. Resuming missing assets...")
        except Exception:
            pass

    # Look for an existing version folder to seed from if not supplied
    if not seed_folder:
        seed_folder = detected_prior_folder or find_existing_game_folder(clean_title, target_folder, base_dir=base_download_dir)

    etag_index = {}
    size_index = {}
    manifest = {}

    if not estimate_size:
        if seed_folder and os.path.abspath(seed_folder) != os.path.abspath(target_folder):
            print(f"[*] Previous version detected at: {seed_folder}")
            print(f"[*] Seeding assets into '{target_folder}' via hardlinks for instant differential update...")
            seeded_count, etag_index, size_index, manifest = seed_existing_assets(seed_folder, target_folder)
            print(f"[+] Fast-seeded {seeded_count} assets from previous version (0 extra disk space).")
            diff_check = True
        elif os.path.exists(target_folder):
            etag_index, size_index, manifest = build_asset_index(target_folder)

        os.makedirs(target_folder, exist_ok=True)
        print(f"[+] Output Directory: {os.path.abspath(target_folder)}")

        # Self-healing: automatically purge any corrupt / captive-portal files from previous dropped sessions
        auto_purge_corrupted_files(target_folder)

        # Initialize/update metadata
        meta = {
            "game_name": clean_title,
            "version": detected_version,
            "source_url": url,
            "game_url": game_url,
            "engine": detected_engine,
            "auto_audio": True,
            "status": "in_progress",
            "last_started": datetime.now().isoformat()
        }
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)
    else:
        print(f"[*] Sizing Mode: Inspecting remote assets without modifying '{target_folder}'.")

    # 6. Engine-Specific Asset Discovery (preserve sequential order rather than hashing via set())
    discovered_assets = []
    _discovered_seen = set()

    def _add_discovered_asset(rel_p):
        if rel_p and rel_p not in _discovered_seen:
            _discovered_seen.add(rel_p)
            discovered_assets.append(rel_p)

    external_assets = {}

    # Queue runtime-captured boot assets first so startup scripts/styles/images never lag behind
    parsed_game_url = urlparse(game_url)
    base_game_dir = os.path.dirname(parsed_game_url.path)
    if not base_game_dir.endswith('/'):
        base_game_dir += '/'

    for cap_url in captured_urls:
        p = urlparse(cap_url)
        if p.netloc == parsed_game_url.netloc and p.path.startswith(base_game_dir):
            rel = p.path[len(base_game_dir):].lstrip('/')
            c = clean_relative_path(rel)
            _add_discovered_asset(c)

    if detected_engine == "renpy":
        renpy_assets = RenPyHandler.discover_assets(
            game_url,
            captured_urls,
            session,
            verify_ssl,
            page_html=page_html,
            captured_responses=captured_responses,
            local_folder=None if estimate_size else target_folder
        )
        for a in sorted(renpy_assets):
            _add_discovered_asset(a)

    elif detected_engine in ["sugarcube", "twine"]:
        sc_assets, sc_external = SugarCubeHandler.parse_story(page_html, game_url, engine_info, session=session, verify_ssl=verify_ssl)
        for a in sc_assets:
            _add_discovered_asset(a)
        external_assets.update(sc_external)

    elif detected_engine == "rpgmaker":
        rpg_assets = RPGMakerHandler.discover_assets(game_url, session, verify_ssl)
        for a in sorted(rpg_assets):
            _add_discovered_asset(a)

    elif detected_engine == "construct":
        c_assets = ConstructHandler.discover_assets(game_url, session, verify_ssl)
        for a in sorted(c_assets):
            _add_discovered_asset(a)

    else:
        html5_assets = HTML5Handler.discover_assets(
            game_url=game_url,
            page_html=page_html,
            session=session,
            verify_ssl=verify_ssl,
            captured_urls=captured_urls,
            captured_responses=captured_responses
        )
        for a in sorted(html5_assets):
            _add_discovered_asset(a)

    # 9. Build Download Queue (Preserving Story Order and Filtering if requested)
    asset_map = {}
    video_exts = ('.mp4', '.webm', '.avi', '.mov', '.mkv', '.m4v')
    skip_download_assets = {"index.html", "game_meta.json", "run_game.bat", "run_game.py"}
    for rel_path in discovered_assets:
        if rel_path.lower() in skip_download_assets:
            continue
        if no_videos and rel_path.lower().endswith(video_exts):
            continue
        safe_rel = quote(unquote(rel_path.replace('+', '%2B')), safe="/()'!~,-_.@")
        full_url = urljoin(game_url, safe_rel)
        asset_map[rel_path] = full_url

    for ext_url, local_rel in external_assets.items():
        if local_rel.lower() in skip_download_assets:
            continue
        if no_videos and local_rel.lower().endswith(video_exts):
            continue
        asset_map[local_rel] = ext_url

    # If --size or --estimate requested, probe remote sizes across assets and exit without touching disk
    if estimate_size:
        print("\n" + "=" * 75)
        print(" GameGrabber - Remote Asset Sizing & Bandwidth Estimation")
        print("=" * 75)
        print(f"[*] Total Discovered Assets: {len(asset_map)}")
        print("[*] Probing remote Content-Length across assets...")

        def _probe_asset_size(item):
            _, full_u = item
            try:
                h = session.head(full_u, verify=verify_ssl, timeout=6, allow_redirects=True)
                if h.status_code == 200:
                    cl = h.headers.get('Content-Length')
                    if cl:
                        return int(cl), True
            except Exception:
                pass
            return 0, False

        total_bytes = len(page_html.encode('utf-8', errors='ignore')) if page_html else 0
        valid_count = 0
        with ThreadPoolExecutor(max_workers=min(32, max_workers * 2)) as ex:
            probe_results = list(ex.map(_probe_asset_size, asset_map.items()))

        for sz, ok in probe_results:
            if ok:
                valid_count += 1
                total_bytes += sz

        mb = total_bytes / (1024 * 1024)
        gb = mb / 1024
        print(f"[+] Valid Remote Assets : {valid_count} / {len(asset_map)}")
        print(f"[+] Total Size Estimate : {mb:.2f} MB ({gb:.2f} GB)")
        print("=" * 75 + "\n")
        return

    # Save captured response buffers directly if already downloaded by browser
    saved_from_cache = 0
    for cap_url, body in captured_responses.items():
        p = urlparse(cap_url)
        if p.netloc == parsed_game_url.netloc and p.path.startswith(base_game_dir):
            rel = p.path[len(base_game_dir):].lstrip('/')
            clean = clean_relative_path(rel)
            if clean:
                local_dest = os.path.join(target_folder, clean)
                if not os.path.exists(local_dest) or os.path.getsize(local_dest) <= 715:
                    os.makedirs(os.path.dirname(local_dest), exist_ok=True)
                    with open(local_dest, "wb") as f:
                        f.write(body)
                    saved_from_cache += 1

    if saved_from_cache > 0:
        print(f"[+] Saved {saved_from_cache} runtime assets directly from browser cache.")

    # 7. Save Main index.html and rewrite external CDN URLs for offline use
    # Fetch pristine source HTML to prevent saving mutated runtime DOM (which breaks SugarCube UIBar)
    pristine_html = None
    try:
        r_orig = session.get(game_url, verify=verify_ssl, timeout=10)
        if r_orig.status_code == 200 and len(r_orig.content) > 1000:
            # Modern HTML5 and SugarCube web games are encoded in UTF-8.
            # Avoid r_orig.text as requests defaults to ISO-8859-1 when headers omit charset.
            try:
                pristine_html = r_orig.content.decode('utf-8')
            except UnicodeDecodeError:
                pristine_html = r_orig.content.decode(r_orig.apparent_encoding or 'utf-8', errors='replace')
    except Exception:
        pass

    final_html = pristine_html if pristine_html else page_html
    final_html = clean_mojibake(final_html)

    # Strip any injected CDN anti-hotlinking locks and analytics
    final_html = re.sub(r'<!--\s*starthotlinking\s*-->.*?<!--\s*endhotlinking\s*-->\s*', '', final_html, flags=re.DOTALL)
    final_html = re.sub(r'<!--\s*startAnalytics\s*-->.*?<!--\s*endAnalytics\s*-->\s*', '', final_html, flags=re.DOTALL)

    # Ensure <meta charset="utf-8"> is in <head>
    if "<head" in final_html.lower() and "charset" not in final_html[:3000].lower():
        final_html = re.sub(r'(<head[^>]*>)', r'\1\n  <meta charset="utf-8">', final_html, count=1, flags=re.I)

    for ext_url, local_rel in external_assets.items():
        final_html = final_html.replace(ext_url, local_rel)

    # Normalize backslashes in Twine/SugarCube image and media references
    if detected_engine in ["sugarcube", "twine"]:
        final_html = re.sub(r'\[img\[(.*?)\]\]', lambda m: m.group(0).replace('\\', '/'), final_html)
        final_html = re.sub(r'((?:src|href)=[\'"][^\'"]*?)\\(.*?[\'"])', lambda m: m.group(0).replace('\\', '/'), final_html)

    # Automatically inject or update Auto-Audio in-viewport focus manager
    if "auto-audio-manager" in final_html:
        final_html = re.sub(r'<script\s+id=["\']auto-audio-manager["\']>.*?</script>', AUTO_AUDIO_SCRIPT.strip(), final_html, flags=re.DOTALL)
        print("  [+] Updated Auto-Audio in-viewport focus manager in index.html")
    else:
        if "</body>" in final_html:
            final_html = final_html.replace("</body>", AUTO_AUDIO_SCRIPT + "\n</body>", 1)
        elif "</html>" in final_html:
            final_html = final_html.replace("</html>", AUTO_AUDIO_SCRIPT + "\n</html>", 1)
        else:
            final_html += "\n" + AUTO_AUDIO_SCRIPT
        print("  [+] Injected Auto-Audio in-viewport focus manager into index.html")

    index_path = os.path.join(target_folder, "index.html")
    with open(index_path, "w", encoding="utf-8") as f:
        f.write(final_html)
    print(f"[+] Saved offline entry point: {index_path}")

    # 8. Create Offline Runner Scripts
    bat_path = os.path.join(target_folder, "run_game.bat")
    with open(bat_path, "w") as f:
        f.write("@echo off\n")
        f.write("echo Starting local game server with HTML5 video streaming support...\n")
        f.write("python run_game.py\n")

    py_runner = os.path.join(target_folder, "run_game.py")
    with open(py_runner, "w", encoding="utf-8") as f:
        f.write('''import os
import sys
import json
import mimetypes
import http.server
import socketserver
import webbrowser
from urllib.parse import urlparse, unquote

# Register essential MIME types for WebAssembly & modern engines
mimetypes.add_type('application/wasm', '.wasm')
mimetypes.add_type('application/octet-stream', '.data')
mimetypes.add_type('application/zip', '.zip')
mimetypes.add_type('application/javascript', '.js')
mimetypes.add_type('image/webp', '.webp')
mimetypes.add_type('video/webm', '.webm')
mimetypes.add_type('video/mp4', '.mp4')

CDN_BASE = None
if os.path.exists('game_meta.json'):
    try:
        with open('game_meta.json', 'r', encoding='utf-8') as f:
            meta = json.load(f)
            CDN_BASE = meta.get('cdn_url') or meta.get('source_url') or meta.get('game_url')
            if CDN_BASE and not CDN_BASE.endswith('/'):
                if CDN_BASE.endswith('.html') or CDN_BASE.endswith('.jpg'):
                    CDN_BASE = CDN_BASE.rsplit('/', 1)[0] + '/'
                else:
                    CDN_BASE += '/'
    except Exception:
        pass

class RangeRequestHandler(http.server.SimpleHTTPRequestHandler):
    def guess_type(self, path):
        ctype = super().guess_type(path)
        if ctype and (ctype.startswith('text/') or ctype in ('application/javascript', 'application/json')):
            if 'charset=' not in ctype:
                ctype += '; charset=utf-8'
        return ctype

    def end_headers(self):
        self.send_header('Accept-Ranges', 'bytes')
        # Crucial for Ren'Py Web SharedArrayBuffer and WASM multi-threading
        self.send_header('Cross-Origin-Opener-Policy', 'same-origin')
        self.send_header('Cross-Origin-Embedder-Policy', 'credentialless')
        super().end_headers()

    def do_GET(self):
        parsed = urlparse(self.path)
        rel_path = unquote(parsed.path.replace('+', '%2B')).replace('\\\\', '/').lstrip('/')
        if not rel_path:
            rel_path = 'index.html'

        local_path = os.path.join(os.getcwd(), *rel_path.split('/'))
        canonical_cwd = os.path.abspath(os.getcwd())
        canonical_local = os.path.abspath(local_path)
        if not (canonical_local == canonical_cwd or canonical_local.startswith(canonical_cwd + os.sep)):
            self.send_error(403, "Access denied")
            return

        # Auto-fetch missing progressive asset from CDN if available
        if not os.path.isfile(local_path) and CDN_BASE and not rel_path.endswith('.html'):
            try:
                import requests
                r = requests.get(CDN_BASE + rel_path, headers={'User-Agent': 'Mozilla/5.0'}, verify=False, timeout=8)
                if r.status_code == 200:
                    os.makedirs(os.path.dirname(local_path), exist_ok=True)
                    with open(local_path, 'wb') as f:
                        f.write(r.content)
            except Exception:
                pass

        if not os.path.isfile(local_path):
            return super().do_GET()

        file_size = os.path.getsize(local_path)
        content_type, _ = mimetypes.guess_type(local_path)
        if not content_type:
            content_type = 'application/octet-stream'
        elif content_type.startswith('text/') or content_type in ('application/javascript', 'application/json'):
            if 'charset=' not in content_type:
                content_type += '; charset=utf-8'

        range_header = self.headers.get('Range')
        if range_header and range_header.startswith('bytes='):
            try:
                ranges = range_header[6:].split('-')
                start = int(ranges[0]) if ranges[0] else 0
                end = int(ranges[1]) if ranges[1] else file_size - 1
                if end >= file_size:
                    end = file_size - 1
                length = end - start + 1

                self.send_response(206)
                self.send_header('Content-Type', content_type)
                self.send_header('Content-Range', f'bytes {start}-{end}/{file_size}')
                self.send_header('Content-Length', str(length))
                self.send_header('Accept-Ranges', 'bytes')
                self.end_headers()

                with open(local_path, 'rb') as f:
                    f.seek(start)
                    remaining = length
                    while remaining > 0:
                        chunk = f.read(min(remaining, 65536))
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                        remaining -= len(chunk)
                return
            except Exception:
                pass

        return super().do_GET()

class ThreadingTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    daemon_threads = True
    allow_reuse_address = True

def main():
    import argparse
    parser = argparse.ArgumentParser(description="Run local game server with HTTP Range & WebAssembly support.")
    parser.add_argument("--port", type=int, default=8080, help="Port to listen on (default: 8080)")
    parser.add_argument("--no-browser", action="store_true", help="Do not open browser automatically")
    args = parser.parse_args()

    port = args.port
    httpd = None
    for p in range(port, port + 50):
        try:
            httpd = ThreadingTCPServer(("", p), RangeRequestHandler)
            port = p
            break
        except OSError:
            continue

    if not httpd:
        print("Error: Could not find an open port.")
        sys.exit(1)

    url = f"http://localhost:{port}/index.html"
    print("=" * 60)
    print(f"Local Game Server running at: {url}")
    if CDN_BASE:
        print(f"Auto-caching enabled from CDN: {CDN_BASE}")
    print("Keep this window open while playing!")
    print("=" * 60)

    if not args.no_browser:
        webbrowser.open(url)

    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\\nShutting down server...")

if __name__ == "__main__":
    main()
''')

    print("[+] Generated 'run_game.bat' and 'run_game.py' for instant local offline play.")
    print(f"[*] Queued {len(asset_map)} assets for download into '{target_folder}'...")

    # 10. If PLAY-NOW mode is enabled, launch On-Demand Caching Server immediately!
    httpd = None
    if play_now:
        port = 8080
        handler_cls = OnDemandCachingServer.create_handler(target_folder, game_url, session, verify_ssl)
        for p in range(8080, 8100):
            try:
                httpd = ThreadingTCPServer(("", p), handler_cls)
                port = p
                break
            except OSError:
                continue

        if not httpd:
            print("[!] Could not bind to any port between 8080 and 8100.")
            return

        server_thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        server_thread.start()
        print("\n" + "=" * 75)
        print(f"[+] PLAY-NOW SERVER STARTED at http://localhost:{port}/index.html")
        print("[+] Opening game in your browser! Any missing assets will stream live on-demand.")
        print("=" * 75 + "\n")
        webbrowser.open(f"http://localhost:{port}/index.html")

        if stream_only:
            print("[*] Stream-only mode active: background pre-downloading disabled to save Wi-Fi quota.")
            print("[*] Assets stream purely on-demand as you play. Press Ctrl+C in terminal when finished.")
            try:
                while True:
                    time.sleep(1)
            except KeyboardInterrupt:
                print("\n[*] Stopping stream server...")
                httpd.shutdown()
            return

    # 11. Execute Background Downloads with Safe Resumability & Limit Caps
    downloader = AssetDownloader(
        base_url=game_url,
        download_folder=target_folder,
        session=session,
        verify_ssl=verify_ssl,
        max_workers=max_workers,
        max_mb=limit_mb,
        diff_check=diff_check,
        etag_index=etag_index,
        size_index=size_index,
        manifest=manifest
    )
    success_count, failed_count, limit_reached = downloader.download_batch(asset_map)

    mb_transferred = downloader.total_downloaded_bytes / (1024 * 1024)
    if limit_reached:
        meta["status"] = "paused_limit"
        meta["downloaded_mb"] = mb_transferred
        meta["last_paused"] = datetime.now().isoformat()
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)

        print("\n" + "=" * 75)
        print(f" [!] DOWNLOAD LIMIT REACHED: {mb_transferred:.2f} MB transferred (limit: {limit_mb:.1f} MB).")
        print(" [!] Download safely paused to protect your Wi-Fi quota.")
        print(" [+] All finished files and partial chunk .part files are preserved.")
        print(" [+] Run the command again anytime to resume where you left off,")
        print("     or launch with --play-now to play immediately with live on-demand streaming!")
        print("=" * 75)
    else:
        # Mark metadata completed
        meta["status"] = "completed"
        meta["completed_at"] = datetime.now().isoformat()
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)

        # Register completed download into persistent catalog
        try:
            GameCatalog.register_game(target_folder, portal_url=url if GameURLExtractor.is_portal_url(url) else None, cdn_url=game_url)
        except Exception:
            pass

        print("=" * 75)
        print(" [+] 100% of prioritized game assets have been downloaded and cached locally! ")
        print(" [+] The game is now fully offline-playable anytime via run_game.bat. ")
        print("=" * 75)

    if play_now and httpd:
        print("[*] Game server is actively running. Press Ctrl+C in terminal when finished playing.")
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            print("\n[*] Stopping game server...")
            httpd.shutdown()
    elif serve:
        os.chdir(target_folder)
        port = 8080
        serve_httpd = None
        for p in range(8080, 8100):
            try:
                serve_httpd = ThreadingTCPServer(("", p), RangeRequestHandler)
                port = p
                break
            except OSError:
                continue
        if serve_httpd:
            print(f"[*] Launching game locally at http://localhost:{port}/index.html ...")
            webbrowser.open(f"http://localhost:{port}/index.html")
            try:
                serve_httpd.serve_forever()
            except KeyboardInterrupt:
                print("\n[*] Stopping server...")
                serve_httpd.shutdown()

# ==============================================================================
# CLI INTERFACE WITH CUSTOM FORMATTED HELP
# ==============================================================================

class GameCompactor:
    """Recursively discovers game directories and optimizes high-bitrate video assets via FFmpeg."""

    @staticmethod
    def is_ffmpeg_available():
        try:
            res = subprocess.run(["ffmpeg", "-version"], capture_output=True, text=True)
            return res.returncode == 0
        except Exception:
            return False

    @staticmethod
    def get_directory_size(dir_path):
        total = 0
        for root, dirs, files in os.walk(dir_path):
            for f in files:
                p = os.path.join(root, f)
                try:
                    total += os.path.getsize(p)
                except OSError:
                    pass
        return total

    @classmethod
    def get_video_info(cls, file_path):
        cmd = [
            'ffprobe', '-v', 'quiet',
            '-print_format', 'json',
            '-show_format', '-show_streams',
            str(file_path)
        ]
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
            if res.returncode != 0:
                return None
            data = json.loads(res.stdout)
            v_stream = next((s for s in data.get('streams', []) if s.get('codec_type') == 'video'), None)
            if not v_stream:
                return None

            bitrate = int(data.get('format', {}).get('bit_rate', 0)) // 1000
            if bitrate == 0 and v_stream.get('bit_rate'):
                bitrate = int(v_stream['bit_rate']) // 1000

            duration = float(data.get('format', {}).get('duration', 0))
            if bitrate == 0 and duration > 0:
                sz_bits = os.path.getsize(file_path) * 8
                bitrate = int(sz_bits / duration / 1000)

            return {
                'codec': v_stream.get('codec_name', '').lower(),
                'width': int(v_stream.get('width', 0)),
                'height': int(v_stream.get('height', 0)),
                'bitrate_kbps': bitrate,
                'duration': duration
            }
        except Exception:
            return None

    @classmethod
    def optimize_video(cls, file_path, min_bitrate=2500):
        ext = os.path.splitext(file_path)[1].lower()
        if ext not in ('.mp4', '.webm'):
            return None

        try:
            orig_size = os.path.getsize(file_path)
        except OSError:
            return None

        if orig_size < 500 * 1024:
            return None

        info = cls.get_video_info(file_path)
        if not info:
            return None

        bitrate = info['bitrate_kbps']
        codec = info['codec']

        effective_thresh = min_bitrate
        if info['height'] > 0 and info['height'] <= 720:
            effective_thresh = int(min_bitrate * 0.7)

        needs_reencode = False
        if bitrate > effective_thresh:
            needs_reencode = True
        elif codec in ('vp8', 'mpeg4', 'msmpeg4v3'):
            needs_reencode = True

        if not needs_reencode:
            return None

        tmp_path = file_path + ".tmp" + ext

        if ext == '.mp4':
            ffmpeg_cmd = [
                'ffmpeg', '-y', '-v', 'error',
                '-i', str(file_path),
                '-c:v', 'libx264',
                '-crf', '23',
                '-preset', 'veryfast',
                '-pix_fmt', 'yuv420p',
                '-movflags', '+faststart',
                '-c:a', 'copy',
                str(tmp_path)
            ]
        else:
            ffmpeg_cmd = [
                'ffmpeg', '-y', '-v', 'error',
                '-i', str(file_path),
                '-c:v', 'libvpx-vp9',
                '-crf', '31',
                '-b:v', '0',
                '-row-mt', '1',
                '-cpu-used', '4',
                '-threads', '2',
                '-c:a', 'copy',
                str(tmp_path)
            ]

        try:
            ret = subprocess.run(ffmpeg_cmd, capture_output=True, text=True, timeout=180)
            if ret.returncode == 0 and os.path.exists(tmp_path):
                new_size = os.path.getsize(tmp_path)
                if new_size < (orig_size * 0.95):
                    os.replace(tmp_path, file_path)
                    return orig_size - new_size
                else:
                    try:
                        os.remove(tmp_path)
                    except OSError:
                        pass
                    return 0
            else:
                if os.path.exists(tmp_path):
                    try:
                        os.remove(tmp_path)
                    except OSError:
                        pass
                return None
        except Exception:
            if os.path.exists(tmp_path):
                try:
                    os.remove(tmp_path)
                except OSError:
                    pass
            return None

    @classmethod
    def compact_directory(cls, target_dir="downloads", max_workers=4, min_bitrate=2500):
        if not cls.is_ffmpeg_available():
            print("\n" + "=" * 75)
            print(" [X] ERROR: FFmpeg is not installed or not found in system PATH.")
            print(" [*] FFmpeg is required for the --compact feature.")
            print(" [*] Please install FFmpeg (https://ffmpeg.org or winget install Gyan.FFmpeg) and try again.")
            print("=" * 75)
            return

        print("\n" + "=" * 75, flush=True)
        print(f"[*] GameGrabber Compactor: Scanning '{target_dir}' for games...", flush=True)
        print("=" * 75, flush=True)

        game_paths = GameUpdateChecker.find_game_directories(target_dir)
        if not game_paths and GameUpdateChecker.is_game_directory(target_dir):
            game_paths = [target_dir]

        if not game_paths:
            print(f"[*] No game installations found in '{target_dir}'.", flush=True)
            return

        print(f"[*] Discovered {len(game_paths)} game installation(s) to inspect.\n", flush=True)

        total_orig_bytes = 0
        total_saved_bytes = 0
        total_vids_optimized = 0
        game_summaries = []

        for g_idx, game_dir in enumerate(game_paths, 1):
            folder_name = os.path.basename(game_dir)
            size_before = cls.get_directory_size(game_dir)
            total_orig_bytes += size_before

            # Find all videos
            vids = []
            for root, dirs, files in os.walk(game_dir):
                for f in files:
                    if f.lower().endswith(('.mp4', '.webm')):
                        vids.append(os.path.join(root, f))

            if not vids:
                game_summaries.append({
                    "name": folder_name,
                    "before": size_before,
                    "after": size_before,
                    "saved": 0,
                    "vids": 0
                })
                continue

            print(f"[{g_idx}/{len(game_paths)}] Checking '{folder_name}' ({len(vids)} videos, {size_before / (1024*1024):.1f} MB)...", flush=True)
            game_saved = 0
            game_vids_opt = 0

            with ThreadPoolExecutor(max_workers=max_workers) as executor:
                futures = {executor.submit(cls.optimize_video, v, min_bitrate): v for v in vids}
                for f in as_completed(futures):
                    saved = f.result()
                    if saved and saved > 0:
                        game_saved += saved
                        game_vids_opt += 1

            size_after = cls.get_directory_size(game_dir)
            total_saved_bytes += game_saved
            total_vids_optimized += game_vids_opt

            if game_saved > 0:
                pct = (game_saved / size_before) * 100 if size_before else 0
                print(f"  [+] Compressed: {size_before / (1024*1024):.1f} MB -> {size_after / (1024*1024):.1f} MB (Saved: {game_saved / (1024*1024):.1f} MB / -{pct:.1f}% | {game_vids_opt} videos)", flush=True)
            else:
                print(f"  [*] Already optimal ({size_after / (1024*1024):.1f} MB).", flush=True)

            game_summaries.append({
                "name": folder_name,
                "before": size_before,
                "after": size_after,
                "saved": game_saved,
                "vids": game_vids_opt
            })

        # Final Report
        print("\n" + "=" * 80)
        print("                  COMPACTION SUMMARY & STORAGE SAVINGS")
        print("=" * 80)
        print(f"{'Game Name':<38} | {'Before':>10} | {'After':>10} | {'Saved':>10} | {'Reduction':>9}")
        print("-" * 80)
        for s in game_summaries:
            b_mb = s['before'] / (1024 * 1024)
            a_mb = s['after'] / (1024 * 1024)
            s_mb = s['saved'] / (1024 * 1024)
            pct = (s['saved'] / s['before'] * 100) if s['before'] > 0 else 0
            b_str = f"{b_mb:.1f} MB" if b_mb < 1024 else f"{b_mb/1024:.2f} GB"
            a_str = f"{a_mb:.1f} MB" if a_mb < 1024 else f"{a_mb/1024:.2f} GB"
            s_str = f"{s_mb:.1f} MB" if s_mb < 1024 else f"{s_mb/1024:.2f} GB"
            print(f"{s['name'][:38]:<38} | {b_str:>10} | {a_str:>10} | {s_str:>10} | {pct:>8.1f}%")
        print("-" * 80)

        tot_b = total_orig_bytes / (1024 * 1024)
        tot_a = (total_orig_bytes - total_saved_bytes) / (1024 * 1024)
        tot_s = total_saved_bytes / (1024 * 1024)
        tot_pct = (total_saved_bytes / total_orig_bytes * 100) if total_orig_bytes else 0
        tot_b_str = f"{tot_b:.1f} MB" if tot_b < 1024 else f"{tot_b/1024:.2f} GB"
        tot_a_str = f"{tot_a:.1f} MB" if tot_a < 1024 else f"{tot_a/1024:.2f} GB"
        tot_s_str = f"{tot_s:.1f} MB" if tot_s < 1024 else f"{tot_s/1024:.2f} GB"
        print(f"{'TOTAL':<38} | {tot_b_str:>10} | {tot_a_str:>10} | {tot_s_str:>10} | {tot_pct:>8.1f}%")
        print(f"[*] Videos optimized: {total_vids_optimized}")
        print("=" * 80 + "\n")

class GameAudioFixer:
    """Recursively discovers game directories, inspects index.html, and injects/upgrades Auto-Audio Focus Manager."""

    @classmethod
    def fix_game(cls, game_dir):
        """
        Inspects index.html in game_dir.
        Returns:
            ("injected", message) if injected
            ("updated", message) if upgraded from previous version
            ("skipped", message) if already present
            ("no_html", message) if index.html is missing
            ("error", message) if read/write failed
        """
        index_path = os.path.join(game_dir, "index.html")
        if not os.path.exists(index_path):
            return "no_html", "No index.html found"

        try:
            st = os.stat(index_path)
            orig_atime = st.st_atime
            orig_mtime = st.st_mtime
            with open(index_path, "r", encoding="utf-8", errors="replace") as f:
                content = f.read()
        except Exception as e:
            return "error", f"Read error: {e}"

        # If auto-audio-manager is already present in content:
        if "auto-audio-manager" in content:
            updated = re.sub(
                r'<script\s+id=["\']auto-audio-manager["\']>.*?</script>',
                AUTO_AUDIO_SCRIPT.strip(),
                content,
                flags=re.DOTALL
            )
            if updated != content:
                try:
                    with open(index_path, "w", encoding="utf-8") as f:
                        f.write(updated)
                    os.utime(index_path, (orig_atime, orig_mtime))
                    cls._mark_meta(game_dir)
                    return "updated", "Upgraded to In-Viewport Pause & Audio Manager"
                except Exception as e:
                    return "error", f"Write error: {e}"
            else:
                return "skipped", "Already up to date"

        # Not present: inject before </body>, </html>, or at EOF
        if "</body>" in content:
            updated = content.replace("</body>", AUTO_AUDIO_SCRIPT + "\n</body>", 1)
        elif "</html>" in content:
            updated = content.replace("</html>", AUTO_AUDIO_SCRIPT + "\n</html>", 1)
        else:
            updated = content + "\n" + AUTO_AUDIO_SCRIPT

        try:
            with open(index_path, "w", encoding="utf-8") as f:
                f.write(updated)
            os.utime(index_path, (orig_atime, orig_mtime))
            cls._mark_meta(game_dir)
            return "injected", "Injected successfully"
        except Exception as e:
            return "error", f"Write error: {e}"

    @classmethod
    def _mark_meta(cls, game_dir):
        meta_path = os.path.join(game_dir, "game_meta.json")
        if os.path.exists(meta_path):
            try:
                st = os.stat(meta_path)
                with open(meta_path, "r", encoding="utf-8") as f:
                    meta = json.load(f)
                meta["auto_audio"] = True
                with open(meta_path, "w", encoding="utf-8") as f:
                    json.dump(meta, f, indent=2)
                os.utime(meta_path, (st.st_atime, st.st_mtime))
            except Exception:
                pass

    @classmethod
    def fix_directory(cls, target_dir="downloads"):
        print("\n" + "=" * 80)
        print(" GameGrabber - Auto-Audio & In-Viewport Playback Manager Injector")
        print("=" * 80)
        print(f"[*] Scanning '{target_dir}' for downloaded games...\n")

        # Resolve target if single folder passed
        for cand in [
            target_dir,
            os.path.join("downloads", "html", target_dir),
            os.path.join("downloads", "renpy", target_dir),
            os.path.join("downloads", target_dir)
        ]:
            if os.path.isdir(cand):
                target_dir = cand
                break

        game_paths = GameUpdateChecker.find_game_directories(target_dir)
        if not game_paths and GameUpdateChecker.is_game_directory(target_dir):
            game_paths = [target_dir]

        if not game_paths:
            print(f"[*] No game installations found in '{target_dir}'.")
            return

        print(f"[*] Discovered {len(game_paths)} game installation(s) to inspect.\n")

        counts = {"injected": 0, "updated": 0, "skipped": 0, "no_html": 0, "error": 0}

        for p in game_paths:
            name = os.path.basename(p)
            status, msg = cls.fix_game(p)
            counts[status] = counts.get(status, 0) + 1
            if status == "injected":
                print(f"  [+] {name:<45} -> Injected In-Viewport Audio Manager")
            elif status == "updated":
                print(f"  [+] {name:<45} -> Upgraded to In-Viewport Pause & Audio Manager")
            elif status == "skipped":
                print(f"  [=] {name:<45} -> Already Up to Date (Skipped)")
            elif status == "no_html":
                print(f"  [-] {name:<45} -> No index.html found (Skipped)")
            else:
                print(f"  [!] {name:<45} -> Error: {msg}")

        print("\n" + "=" * 80)
        print("                   AUTO-AUDIO INJECTION SUMMARY")
        print("=" * 80)
        print(f"[*] Total Games Inspected : {len(game_paths)}")
        print(f"[+] Newly Injected        : {counts['injected']}")
        print(f"[^] Upgraded              : {counts['updated']}")
        print(f"[=] Already Up to Date    : {counts['skipped']}")
        if counts['no_html'] > 0:
            print(f"[-] Missing index.html    : {counts['no_html']}")
        if counts['error'] > 0:
            print(f"[!] Errors Encountered    : {counts['error']}")
        print("=" * 80 + "\n")
        print("=" * 80 + "\n")

class CustomHelpFormatter(argparse.RawDescriptionHelpFormatter):
    def _format_action_invocation(self, action):
        if not action.option_strings or action.nargs == 0:
            return super()._format_action_invocation(action)
        default = self._get_default_metavar_for_optional(action)
        args_string = self._format_args(action, default)
        return ', '.join(action.option_strings) + ' ' + args_string

def main():
    parser = argparse.ArgumentParser(
        prog="scraper.py",
        formatter_class=CustomHelpFormatter,
        description="""
================================================================================
 GameGrabber - Universal Browser & Web Game Downloader
================================================================================
Download and preserve browser games for complete offline play:
  * Automatically detects game engines (Ren'Py Web, SugarCube/Twine, RPG Maker, Construct, HTML5).
  * Automatically unpacks / inspects portal iframe embeds and resolves direct CDN/game URLs.
  * Captures runtime WebAssembly/WASM assets and game.zip packages.
  * Resolves hidden choice branches, dynamic asset paths, and localizes external CDN assets.
  * Formats folder names cleanly as '<Game_Name>-<Version>'.
  * Safe resumability with Range requests and atomic .part renaming (prevents corruption).
  * Self-healing: automatically detects and purges corrupt/captive-portal block pages on resume.
  * --play-now mode: on-demand caching proxy server allowing instant play while streaming.
  * Generates instant offline runners (run_game.bat / run_game.py).
""",
        epilog="""
Examples:
  # Play immediately while downloading in the background (on-demand streaming):
  python scraper.py "https://game-portal.com/games/space-adventure" --play-now

  # Scrape a web game directly (saved into <Game_Name>-<Version>):
  python scraper.py "https://game-portal.com/games/space-adventure"

  # Download to a specific custom directory (e.g. current directory '.', 'my_game', or 'special_downloads/here'):
  python scraper.py "https://game-portal.com/games/space-adventure" .
  python scraper.py "https://game-portal.com/games/space-adventure" my_game
  python scraper.py "https://game-portal.com/games/space-adventure" special_downloads/here

  # Resume an interrupted download (automatically purges corrupt files and skips cached ones):
  python scraper.py "https://game-portal.com/games/space-adventure"

  # Conserve bandwidth: download text & images only, skipping heavy videos:
  python scraper.py "https://game-portal.com/games/space-adventure" --no-videos

  # Check for updates across all downloaded games (or specific directory):
  python scraper.py --updateall
  python scraper.py --updateall "downloads/html"
  python scraper.py --updateall -y

  # Check if a specific game has an update:
  python scraper.py "Folder name" --update
  python scraper.py "Folder name" --update -y
  python scraper.py "URL" --update

  # Force differential verification / check on existing assets:
  python scraper.py "Folder name" --diff

  # Estimate total download size and asset count before downloading:
  python scraper.py "URL" --size

  # Report total storage size of all downloads or specific category (sorted descending):
  python scraper.py --size
  python scraper.py --size "downloads/html"

  # Report size for a specific game folder or catalog game:
  python scraper.py "Folder name" --size

  # Stop after 250 MB downloaded (safe for limited data plans, resumable anytime):
  python scraper.py "URL" --limit 250

  # Compress videos with FFmpeg across all downloaded games (or specific directory):
  python scraper.py --compact
  python scraper.py --compact "downloads/html"
  python scraper.py --compact "Folder name"

  # Detect and inject Auto-Audio focus manager across all games (or specific game/dir):
  python scraper.py --audio-fix
  python scraper.py --audio-fix "downloads/html"
  python scraper.py --audio-fix "Folder name"

  # Archive a game to reclaim disk space (keeps version and URLs in catalog, deletes local folder):
  python scraper.py --archive "Folder name"
  python scraper.py --archive "Folder name" -y

  # Register a game in catalog WITHOUT deleting files on disk:
  python scraper.py --register "Folder name"
  python scraper.py --register "URL"

  # Sync all existing downloads & tracking log into game_catalog.json:
  python scraper.py --sync-catalog

  # View all tracked games and statuses in catalog:
  python scraper.py --catalog

  # Scrape with custom threads and proxy:
  python scraper.py "https://game-host.com/game/index.html" --threads 12 --proxy socks5://127.0.0.1:1080
================================================================================
"""
    )

    parser.add_argument("url", nargs="?", default=None, help="Target URL (Game portal page URL or direct game iframe/CDN URL) or local downloaded game directory")
    parser.add_argument("dest", nargs="?", default=None, help="Optional custom destination directory (e.g. '.', 'my_game', 'special_downloads/here'). Overrides default 'downloads/<engine>/<name>' path.")
    parser.add_argument("--register", "--track", dest="register", type=str, metavar="TARGET", default=None, help="Explicitly register a game folder or online URL into the persistent catalog WITHOUT deleting local files.")
    parser.add_argument("--archive", dest="archive", type=str, metavar="TARGET", default=None, help="Archive a game: records versions and URLs into catalog/DOWNLOADED_GAMES.md, then safely deletes local files to reclaim disk space.")
    parser.add_argument("--sync-catalog", dest="sync_catalog", action="store_true", help="Scans existing downloads and tracking log to synchronize 'game_catalog.json' and 'DOWNLOADED_GAMES.md'.")
    parser.add_argument("--catalog", "--list-catalog", dest="list_catalog", action="store_true", help="Display all games tracked in the persistent catalog with version, status, and disk presence.")
    parser.add_argument("--sort-size", dest="sort_size", action="store_true", help="When viewing --catalog, sort games by disk size in descending order.")
    parser.add_argument("--audio-fix", "--fix-audio", dest="audio_fix", nargs="?", const="downloads", default=None, metavar="DIR", help="Detect and inject Auto-Audio Focus Manager into downloaded games. Checks index.html; skips games that already have it. Scans DIR (defaults to 'downloads/'), or can be pointed to a specific game directory.")
    parser.add_argument("--compact", "--optimize", dest="compact", nargs="?", const="downloads", default=None, metavar="DIR", help="Recursively discovers downloaded games in DIR (defaults to 'downloads/'), re-encodes high-bitrate videos via FFmpeg, and reports before/after storage sizes and savings.")
    parser.add_argument("--update", "--check-updates", "--check-update", dest="update", action="store_true", help="Check for game updates via CDN headers, ETags, and version probing. Scans all games if no URL is given, or checks a specific game.")
    parser.add_argument("--updateall", dest="updateall", nargs="?", const="downloads", default=None, metavar="DIR", help="Recursively discovers and checks all game installations inside DIR (defaults to 'downloads/').")
    parser.add_argument("-y", "--yes", dest="auto_yes", action="store_true", help="Automatically accept update prompts and download detected updates without confirmation.")
    parser.add_argument("--diff", "--differential", action="store_true", help="Perform differential update check on existing assets (re-verifies remote sizes/hashes and re-downloads modified files).")
    parser.add_argument("--size", "--estimate", dest="estimate_size", action="store_true", help="Report total download and disk size without downloading files (e.g. 'scraper.py <URL> --size', 'scraper.py <game> --size', or 'scraper.py --size' to scan all downloads sorted descending).")
    parser.add_argument("-o", "--folder", "--out", dest="folder", type=str, metavar="DIR", help="Custom output directory name (e.g. '.', 'my_game', 'special_downloads/here'). Overrides default 'downloads/<engine>/<name>' path.")
    parser.add_argument("--play-now", "--stream", dest="play_now", action="store_true", help="Play immediately! Starts an on-demand caching server and streams missing assets live while downloading in background")
    parser.add_argument("--stream-only", "--lazy", dest="stream_only", action="store_true", help="Conserve bandwidth: launches game server and streams assets ONLY on-demand as you play (disables background pre-downloading)")
    parser.add_argument("--no-videos", "--images-only", dest="no_videos", action="store_true", help="Conserve bandwidth: downloads all images/audio/text but skips heavy video files (.mp4/.webm)")
    parser.add_argument("--headed", action="store_true", help="Launch browser with GUI visible (headed mode)")
    parser.add_argument("--no-verify", action="store_true", help="Disable SSL certificate verification")
    parser.add_argument("--wait", type=int, default=8, metavar="SEC", help="Seconds to wait after game boots for WASM/assets to settle (default: 8)")
    parser.add_argument("--threads", type=int, default=8, metavar="N", help="Number of parallel worker threads for asset downloads (default: 8)")
    parser.add_argument("--serve", action="store_true", help="Start local server and open game in browser immediately after downloading")
    parser.add_argument("--limit", "--max-mb", dest="limit", type=float, default=None, metavar="MB", help="Stop downloading after transferring this many megabytes (safe for limited Wi-Fi; resumable anytime)")
    parser.add_argument("--proxy", type=str, metavar="URL", help="Optional HTTP/SOCKS5 proxy (e.g. http://127.0.0.1:8080 or socks5://127.0.0.1:1080)")

    args = parser.parse_args()
    custom_dest = args.dest if args.dest is not None else args.folder

    if not args.url and not args.update and args.updateall is None and args.compact is None and args.audio_fix is None and not args.sync_catalog and not args.list_catalog and args.archive is None and args.register is None and not args.estimate_size:
        parser.print_help()
        sys.exit(0)

    # Handle --sync-catalog
    if args.sync_catalog:
        GameCatalog.sync_catalog()
        return

    # Handle --catalog / --list-catalog
    if args.list_catalog:
        GameCatalog.list_catalog(sort_by_size=args.sort_size)
        return

    # Handle --size / --estimate
    if args.estimate_size:
        target = args.url or custom_dest
        GameCatalog.report_size(target=target, verify_ssl=not args.no_verify, max_workers=args.threads)
        return

    # Handle --register
    if args.register:
        GameCatalog.register_game(args.register)
        return

    # Handle --archive
    if args.archive:
        GameCatalog.archive_game(args.archive, auto_yes=args.auto_yes)
        return

    # Handle --audio-fix
    if args.audio_fix is not None:
        GameAudioFixer.fix_directory(target_dir=args.audio_fix)
        return

    # Handle --compact
    if args.compact is not None:
        target = args.compact
        # If user passed a game name without full path
        for cand in [target, os.path.join("downloads", "html", target), os.path.join("downloads", "renpy", target), os.path.join("downloads", target)]:
            if os.path.isdir(cand):
                target = cand
                break
        GameCompactor.compact_directory(target_dir=target, max_workers=args.threads)
        return

    play_now = args.play_now or args.stream_only

    # Handle --updateall or --update without URL
    if args.updateall is not None or (args.update and not args.url):
        scan_dir = args.updateall if args.updateall is not None else "downloads"
        updates_found = GameUpdateChecker.check_all_downloaded_games(
            target_dir=scan_dir,
            verify_ssl=not args.no_verify,
            max_workers=args.threads
        )
        if updates_found:
            proceed = False
            if args.auto_yes:
                print(f"[*] -y / --yes provided: automatically downloading {len(updates_found)} update(s)...")
                proceed = True
            else:
                try:
                    ans = input(f"[?] {len(updates_found)} update(s) available. Download updates now? [y/N]: ").strip().lower()
                    if ans in ['y', 'yes']:
                        proceed = True
                    else:
                        print("[*] Update download skipped by user.")
                except (KeyboardInterrupt, EOFError):
                    print("\n[*] Aborted.")
                    return

            if proceed:
                for g, r in updates_found:
                    new_tgt = r.get("remote_url", g["url"])
                    print("\n" + "=" * 80)
                    print(f"[*] Updating '{g['folder']}' from: {new_tgt}")
                    print("=" * 80)
                    grab_game(
                        url=new_tgt,
                        output_folder=custom_dest,
                        headed=args.headed,
                        no_verify=args.no_verify,
                        wait_idle=args.wait,
                        serve=False,
                        play_now=False,
                        max_workers=args.threads,
                        proxy=args.proxy,
                        no_videos=args.no_videos,
                        stream_only=args.stream_only,
                        limit_mb=args.limit,
                        diff_check=True,
                        seed_folder=g["path"]
                    )
        return

    # Handle --update on a specific game or URL
    if args.update:
        target = args.url
        local_path = None
        for candidate in [
            target,
            os.path.join("downloads", "html", target),
            os.path.join("downloads", "renpy", target),
            os.path.join("downloads", target)
        ]:
            if os.path.isdir(candidate):
                local_path = candidate
                break

        remote_url = target
        local_mtime = None
        local_etag = None
        if local_path:
            meta_file = os.path.join(local_path, "game_meta.json")
            if os.path.exists(meta_file):
                try:
                    with open(meta_file, "r", encoding="utf-8") as f:
                        meta = json.load(f)
                    remote_url = meta.get("game_url") or meta.get("cdn_url") or meta.get("source_url") or target
                    local_etag = meta.get("etag")
                except Exception:
                    pass
            index_file = os.path.join(local_path, "index.html")
            if os.path.exists(index_file):
                local_mtime = datetime.fromtimestamp(os.path.getmtime(index_file), tz=timezone.utc)
            elif os.path.exists(meta_file):
                local_mtime = datetime.fromtimestamp(os.path.getmtime(meta_file), tz=timezone.utc)

        # If not found on disk, check if it's an archived game in catalog
        catalog = GameCatalog.load_catalog()
        cat_match = None
        if not local_path:
            for k, e in catalog.items():
                if k.lower() == target.lower() or e.get("title", "").lower() == target.lower():
                    cat_match = e
                    remote_url = e.get("cdn_url") or e.get("portal_url") or target
                    break

        print("=" * 80)
        print(" GameGrabber - Update Verification")
        print("=" * 80)
        print(f"[*] Target             : {target}")
        if local_path:
            print(f"[*] Local Installation : {os.path.abspath(local_path)}")
        elif cat_match:
            print(f"[*] Catalog Status     : {cat_match.get('status')} [Version: {cat_match.get('version')}]")
        print(f"[*] Remote Origin URL  : {remote_url}")

        res = GameUpdateChecker.check_single_url(
            remote_url,
            local_mtime=local_mtime,
            local_etag=local_etag,
            local_index_path=index_file if (local_path and os.path.exists(index_file)) else None,
            verify_ssl=not args.no_verify
        )

        if res.get("has_update"):
            print("\n" + "=" * 80)
            print(f"[!] UPDATE DETECTED: {res.get('message')}")
            download_url = res.get("remote_url", remote_url)
            print(f"[*] Update Origin URL  : {download_url}")
            print("=" * 80)

            proceed = False
            if args.auto_yes:
                print("[*] -y / --yes provided: proceeding with download automatically.")
                proceed = True
            else:
                try:
                    ans = input("\n[?] An update is available. Download this update now? [y/N]: ").strip().lower()
                    if ans in ['y', 'yes']:
                        proceed = True
                    else:
                        print("[*] Update download skipped by user.")
                except (KeyboardInterrupt, EOFError):
                    print("\n[*] Aborted.")
                    return

            if proceed:
                print(f"[*] Proceeding to download updated version from: {download_url}\n")
                grab_game(
                    url=download_url,
                    output_folder=custom_dest,
                    headed=args.headed,
                    no_verify=args.no_verify,
                    wait_idle=args.wait,
                    serve=args.serve,
                    play_now=play_now,
                    max_workers=args.threads,
                    proxy=args.proxy,
                    no_videos=args.no_videos,
                    stream_only=args.stream_only,
                    limit_mb=args.limit,
                    diff_check=True,
                    seed_folder=local_path,
                    estimate_size=args.estimate_size
                )
        else:
            print("\n" + "-" * 80)
            print(f"[+] Status: {res.get('message', 'Game is up to date.')}")
            if res.get("remote_mtime"):
                print(f"[+] Remote Last-Modified: {res['remote_mtime'].strftime('%Y-%m-%d %H:%M:%S UTC')}")
            if res.get("remote_etag"):
                print(f"[+] Remote ETag: {res['remote_etag']}")
            print("-" * 80 + "\n")
        return

    grab_game(
        url=args.url,
        output_folder=custom_dest,
        headed=args.headed,
        no_verify=args.no_verify,
        wait_idle=args.wait,
        serve=args.serve,
        play_now=play_now,
        max_workers=args.threads,
        proxy=args.proxy,
        no_videos=args.no_videos,
        stream_only=args.stream_only,
        limit_mb=args.limit,
        diff_check=args.diff,
        estimate_size=args.estimate_size
    )

if __name__ == "__main__":
    main()
