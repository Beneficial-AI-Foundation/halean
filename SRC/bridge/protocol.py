"""Shaping automations for the engine protocol (no dependencies, so the
test runners can import it too)."""

from __future__ import annotations

import json

_NESTED_SCRIPTS = ("then", "else", "sequence", "default", "parallel")


def _pairs(mapping):
    return [[k, v] for k, v in mapping.items()] if isinstance(mapping, dict) else mapping


def _order_actions(actions):
    for a in actions if isinstance(actions, list) else [actions]:
        if not isinstance(a, dict):
            continue
        if isinstance(a.get("variables"), dict):
            a["variables"] = _pairs(a["variables"])
        for key in _NESTED_SCRIPTS:
            if key in a:
                _order_actions(a[key])
        # `choose` is one option or a list of them (HA's `ensure_list`)
        options = a.get("choose")
        for opt in options if isinstance(options, list) else [options]:
            if isinstance(opt, dict):
                _order_actions(opt.get("sequence"))
        if isinstance(a.get("repeat"), dict):
            _order_actions(a["repeat"].get("sequence"))


# What shaping one entry can raise for a value the engine cannot be given: see
# `_json_copy` and `_check_keys`; `RecursionError` for a YAML alias that
# contains itself, or a value nested too deeply.
_SHAPE_ERRORS = (TypeError, ValueError, RecursionError)


def _text(value, fallback: str = "a value too long to print") -> str:
    """`str(value)`, which fails for a whole number of more than 4,300 digits."""
    try:
        return str(value)
    except ValueError:
        return fallback


def _check_keys(value) -> None:
    """Raise `TypeError` for a mapping key that is not text, anywhere in
    `value`. JSON has only text keys: `json.dumps` would turn the key `1` into
    `"1"` (and merge it with a key `"1"`), and `on` (YAML's `true`) into
    `"true"`, so a template reading `rules[1]` would find nothing."""
    if isinstance(value, dict):
        for k, v in value.items():
            if not isinstance(k, str):
                raise TypeError(f"a mapping key is not text: {_text(k)}")
            _check_keys(v)
    elif isinstance(value, (list, tuple)):
        for v in value:
            _check_keys(v)


def _json_copy(value):
    """A deep copy through strict JSON. Raises `TypeError` or `ValueError` for a
    value JSON cannot carry: a date or a set (PyYAML reads `2026-10-04` as a
    date), NaN / Infinity (`allow_nan=False`: the engine parses strict JSON),
    or a mapping key that is not text (`_check_keys`)."""
    _check_keys(value)
    return json.loads(json.dumps(value, allow_nan=False))


def label(config, position: int) -> str:
    """How an automation is named in the bridge's reports: its `id`; else its
    alias, in quotes, with its position; else its position. So an id and an
    alias never read the same, and no label is empty."""
    if isinstance(config, dict):
        ident = config.get("id")
        if isinstance(ident, (str, int)) and not isinstance(ident, bool) and (text := _text(ident, "")):
            return text
        if isinstance(alias := config.get("alias"), str) and alias:
            return f'"{alias}" (automation #{position})'
    return f"automation #{position}"


# The trigger platform of the entry sent in place of an automation the bridge
# refuses. No engine supports it, so the engine reports the entry as
# `unsupported` and never runs it.
PLACEHOLDER_PLATFORM = "halean_bridge_refused"


def _placeholder(config) -> dict:
    """What is sent in place of an automation the bridge refuses: its `id` and
    `alias` (when JSON can carry them) and a trigger no engine supports. The
    engine refuses it, but still counts it, so the automations after it keep
    their position, and with it Home Assistant's default name
    (`automation <n>`) and entity id."""
    out: dict = {"triggers": [{"trigger": PLACEHOLDER_PLATFORM}]}
    if isinstance(config, dict):
        for key in ("id", "alias"):
            if key in config:
                try:
                    out[key] = _json_copy(config[key])
                except _SHAPE_ERRORS:
                    pass
    return out


def is_placeholder_refusal(cmd) -> bool:
    """Whether an engine command is its refusal of a `_placeholder`: the
    bridge has already reported that automation, with its own reason."""
    return (isinstance(cmd, dict) and cmd.get("type") == "unsupported"
            and PLACEHOLDER_PLATFORM in str(cmd.get("reason", "")))


def protocol_automations(automations: list, refused: list | None = None, check=None) -> list:
    """Automations as the engine protocol expects them.

    JSON objects are unordered once parsed in Lean, but `variables` are
    rendered in the order they are written. So `variables` and
    `trigger_variables` mappings are sent as ordered [key, value] lists.

    Each automation is shaped on its own. One that cannot be sent as JSON, or
    for which `check(copy)` returns a reason, is replaced by a placeholder the
    engine refuses (`_placeholder`), and `[label, reason]` is appended to
    `refused`: the others still reach the engine, at their own positions. The
    engine's refusals of the placeholders are told apart with
    `is_placeholder_refusal`. Without a `refused` list the error is raised
    (and `check` is not used).
    """
    out = []
    for position, config in enumerate(automations if isinstance(automations, list) else [automations]):
        try:
            auto = _json_copy(config)
            if isinstance(auto, dict):
                for key in ("variables", "trigger_variables"):
                    if key in auto:
                        auto[key] = _pairs(auto[key])
                _order_actions(auto.get("actions", auto.get("action")))
            why = check(auto) if refused is not None and check is not None else None
        except _SHAPE_ERRORS as err:
            if refused is None:
                raise
            why = f"cannot be sent to the engine as JSON: {_text(err) or type(err).__name__}"
        if why:
            refused.append([label(config, position), why])
            auto = _placeholder(config)
        out.append(auto)
    return out


def protocol_scripts(scripts: dict | None, refused: list | None = None, check=None) -> list:
    """scripts.yaml (`object_id: config`) as the script service expects it:
    ordered [object_id, config] pairs, with `variables` mappings (the
    script's and those of `variables` actions) as ordered [key, value] lists.
    A script that cannot be sent as JSON, or for which `check(copy)` returns a
    reason, is left out and reported in `refused` (scripts are named by their
    key, so leaving one out renames no other)."""
    out = []
    for key, config in (scripts or {}).items():
        try:
            if not isinstance(key, str):
                raise TypeError(f"the script's key is not text: {_text(key)}")
            cfg = _json_copy(config)
            if isinstance(cfg, dict):
                if isinstance(cfg.get("variables"), dict):
                    cfg["variables"] = _pairs(cfg["variables"])
                _order_actions(cfg.get("sequence"))
            why = check(cfg) if refused is not None and check is not None else None
        except _SHAPE_ERRORS as err:
            if refused is None:
                raise
            why = f"cannot be sent to the engine as JSON: {_text(err) or type(err).__name__}"
        if why:
            refused.append([_text(key), why])
            continue
        out.append([key, cfg])
    return out


_POST_METHODS = {"PATCH", "POST", "PUT", "TRACE", "DELETE"}


def _content_type(raw: str | None) -> tuple[str, dict]:
    """aiohttp's `parse_content_type` (`HeaderParser(EnsureOctetStream,
    policy=HTTP)`): the lower-cased media type, `application/octet-stream`
    when missing or malformed, and the parameters."""
    if raw is None:
        return "application/octet-stream", {}
    from email.message import EmailMessage
    from email.parser import HeaderParser
    from email.policy import HTTP

    class _EnsureOctetStream(EmailMessage):
        def get_content_type(self) -> str:
            ctype = self.get("content-type", "").lower().partition(";")[0].strip()
            return ctype if ctype.count("/") == 1 else "application/octet-stream"

    msg = HeaderParser(_EnsureOctetStream, policy=HTTP).parsestr(f"Content-Type: {raw}")
    return msg.get_content_type(), dict(msg.get_params(())[1:])


def webhook_input(webhook_id: str, method: str = "POST", headers: dict | None = None,
                  body: str = "", query: str = "", local: bool = True) -> dict:
    """A request to /api/webhook/<webhook_id> as the engine's `webhook` input:
    what `_handle_webhook` reads from aiohttp's `Request` (`text()`, `post()`,
    `query`), computed the way aiohttp does for a body sent as UTF-8.

    `query` is split with `urllib.parse.parse_qsl` (yarl's parser agrees on
    ordinary query strings). Multipart bodies are not supported."""
    from urllib.parse import parse_qsl

    hdrs = {k.lower(): v for k, v in (headers or {}).items()}
    raw_ct = hdrs.get("content-type")
    ctype, params = _content_type(raw_ct)
    charset = params.get("charset") or "utf-8"
    raw = body.encode("utf-8")
    data: list = []
    # `Request.post()`
    if method in _POST_METHODS and ctype in ("", "application/x-www-form-urlencoded",
                                             "multipart/form-data"):
        if ctype == "multipart/form-data":
            raise NotImplementedError("multipart webhook bodies are not supported")
        if raw:
            text = raw.rstrip().decode(charset)
            data = [list(p) for p in parse_qsl(text, keep_blank_values=True, encoding=charset)]
    return {"type": "webhook", "webhook_id": webhook_id, "method": method,
            "content_type": raw_ct, "body": raw.decode(charset),  # `Request.text()`
            "data": data, "query": [list(p) for p in parse_qsl(query, keep_blank_values=True)],
            "local": local}
