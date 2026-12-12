#!/usr/bin/env python3
"""Export a Claude Code session transcript (.jsonl) to readable text.

Keeps user and assistant text plus one line per tool call. Drops tool outputs,
system notes and meta messages. Redacts email addresses.

usage: python3 -I tools/export_conversation.py <transcript.jsonl> <out.txt>
"""
import json
import re
import sys

EMAIL = re.compile(r'[\w.+-]+@[\w-]+\.[\w.]+')
STRIP = [re.compile(r'<system-reminder.*?</system-reminder[^>]*>', re.S),
         re.compile(r'<local-command-caveat>.*?</local-command-caveat>', re.S),
         re.compile(r'<memory_prefetched[^>]*/>')]


def clean(t):
    for r in STRIP:
        t = r.sub('', t)
    return EMAIL.sub('[email redacted]', t).strip()


def main(src, out):
    blocks = []
    for raw in open(src):
        try:
            m = json.loads(raw)
        except ValueError:
            continue
        if m.get('type') not in ('user', 'assistant') or m.get('isMeta'):
            continue
        msg = m.get('message', {})
        c = msg.get('content')
        ts = (m.get('timestamp') or '')[:19].replace('T', ' ')
        parts = []
        if isinstance(c, str):
            if clean(c):
                parts.append(clean(c))
        elif isinstance(c, list):
            for b in c:
                if not isinstance(b, dict):
                    continue
                if b.get('type') == 'text' and clean(b.get('text', '')):
                    parts.append(clean(b['text']))
                elif b.get('type') == 'tool_use':
                    i = b.get('input', {})
                    d = i.get('description') or i.get('file_path') or i.get('query') or ''
                    parts.append(f"[tool call: {b.get('name')}{' - ' + clean(str(d)) if d else ''}]")
        if not parts:
            continue
        who = 'USER' if msg.get('role') == 'user' else 'ASSISTANT'
        if m.get('isCompactSummary'):
            who = 'COMPACTION SUMMARY'
        blocks.append(f"===== {who} {ts} =====\n" + "\n".join(parts) + "\n")
    hdr = ("Conversation export: abc / shtuka-height Lean session\n"
           "Source: Claude Code session transcript. User and assistant text plus one line per tool call;\n"
           "tool outputs and system notes omitted; email addresses redacted.\n\n")
    with open(out, 'w') as f:
        f.write(hdr + "\n".join(blocks))
    print(f"{len(blocks)} messages -> {out}")


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
