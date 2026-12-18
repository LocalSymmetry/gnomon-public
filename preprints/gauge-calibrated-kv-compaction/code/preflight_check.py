#!/usr/bin/env python3
r"""
Static arXiv preflight validator and source-only zip builder for Paper 2.
"""

import re
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TEX_PATH = ROOT / "main.tex"
META_PATH = ROOT / "arxiv_metadata.txt"
ZIP_PATH = ROOT / "paper2_arxiv_source.zip"


def strip_comments(tex: str) -> str:
    out_lines = []
    for line in tex.splitlines():
        i = 0
        while i < len(line):
            if line[i] == "%":
                bs = 0
                j = i - 1
                while j >= 0 and line[j] == "\\":
                    bs += 1
                    j -= 1
                if bs % 2 == 0:
                    line = line[:i]
                    break
            i += 1
        out_lines.append(line)
    return "\n".join(out_lines)


def check_preflight() -> int:
    errors = []
    warnings = []

    if not TEX_PATH.exists():
        print(f"FATAL: {TEX_PATH} not found.")
        return 1

    raw = TEX_PATH.read_text(encoding="utf-8")
    clean = strip_comments(raw)

    for idx, ch in enumerate(raw):
        code = ord(ch)
        if code < 32 and ch not in ("\n", "\r", "\t"):
            errors.append(f"Control character U+{code:04X} at byte offset {idx}")
        elif code > 127:
            line_no = raw.count("\n", 0, idx) + 1
            errors.append(f"Non-ASCII character {ch!r} (U+{code:04X}) on line {line_no}")

    path_patterns = [
        (r"[A-Za-z]:\\", "Windows drive path"),
        (r"[A-Za-z]:/", "Windows forward-slash drive path"),
        (r"file://", "file:// URI"),
        (r"local-workspace", "local repository name"),
        (r"C:/Users", "local home path"),
        (r"/Users/", "macOS home path"),
        (r"/home/", "Linux home path"),
    ]
    for pat, desc in path_patterns:
        for m in re.finditer(pat, raw, flags=re.IGNORECASE):
            line_no = raw.count("\n", 0, m.start()) + 1
            errors.append(f"Forbidden {desc} ({m.group(0)!r}) on line {line_no}")

    for pat, desc in [
        (r"\bTODO\b", "TODO marker"),
        (r"\bFIXME\b", "FIXME marker"),
        (r"\bXXX\b", "XXX marker"),
        (r"\bsk-[A-Za-z0-9]{16,}", "API key pattern"),
        (r"\bghp_[A-Za-z0-9]{20,}", "GitHub token pattern"),
        (r"\bAIza[0-9A-Za-z\-_]{20,}", "Google API key pattern"),
    ]:
        for m in re.finditer(pat, raw):
            line_no = raw.count("\n", 0, m.start()) + 1
            errors.append(f"Forbidden {desc} ({m.group(0)!r}) on line {line_no}")

    for m in re.finditer(r"(?<!`)`([^`\n]+)`(?!`)", clean):
        line_no = clean.count("\n", 0, m.start()) + 1
        errors.append(f"Possible stray Markdown backticks ({m.group(0)!r}) on line {line_no}")

    brace_depth = 0
    i = 0
    while i < len(clean):
        if clean[i] == "\\" and i + 1 < len(clean):
            i += 2
            continue
        if clean[i] == "{":
            brace_depth += 1
        elif clean[i] == "}":
            brace_depth -= 1
            if brace_depth < 0:
                line_no = clean.count("\n", 0, i) + 1
                errors.append(f"Unmatched closing brace '}}' on line {line_no}")
                brace_depth = 0
        i += 1
    if brace_depth != 0:
        errors.append(f"Unbalanced braces at EOF: net depth {brace_depth}")

    env_stack = []
    for m in re.finditer(r"\\(begin|end)\{([^\}]+)\}", clean):
        kind, env = m.group(1), m.group(2)
        line_no = clean.count("\n", 0, m.start()) + 1
        if kind == "begin":
            env_stack.append((env, line_no))
        else:
            if not env_stack:
                errors.append(f"Unmatched \\end{{{env}}} on line {line_no}")
            else:
                top_env, top_line = env_stack.pop()
                if top_env != env:
                    errors.append(
                        f"Environment mismatch: \\begin{{{top_env}}} (line {top_line}) "
                        f"closed by \\end{{{env}}} (line {line_no})"
                    )
    for env, line_no in env_stack:
        errors.append(f"Unclosed \\begin{{{env}}} opened on line {line_no}")

    dollar_count = 0
    i = 0
    while i < len(clean):
        if clean[i] == "\\" and i + 1 < len(clean):
            i += 2
            continue
        if clean[i] == "$":
            if i + 1 < len(clean) and clean[i + 1] == "$":
                warnings.append(f"Display math $$ used on line {clean.count(chr(10), 0, i) + 1}")
                i += 2
                continue
            dollar_count += 1
        i += 1
    if dollar_count % 2 != 0:
        errors.append(f"Unbalanced inline math '$' count: {dollar_count}")

    disp_open = len(re.findall(r"(?<!\\)\\\[", clean))
    disp_close = len(re.findall(r"(?<!\\)\\\]", clean))
    if disp_open != disp_close:
        errors.append(f"Unbalanced display math \\[ ({disp_open}) vs \\] ({disp_close})")

    labels = re.findall(r"\\label\{([^\}]+)\}", clean)
    seen_labels = set()
    for lbl in labels:
        if lbl in seen_labels:
            errors.append(f"Duplicate \\label{{{lbl}}}")
        seen_labels.add(lbl)

    refs = re.findall(r"\\(?:eq)?ref\{([^\}]+)\}", clean)
    for r in refs:
        if r not in seen_labels:
            errors.append(f"Unresolved reference: \\ref{{{r}}}")

    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^\}]+)\}", clean))
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^\}]+)\}", clean):
        for key in m.group(1).split(","):
            k = key.strip()
            if k:
                cited.add(k)
                if k not in bibitems:
                    errors.append(f"Unresolved citation: \\cite{{{k}}}")
    unused_bib = sorted(bibitems - cited)
    if unused_bib:
        warnings.append(f"Unused bibitems: {unused_bib}")

    graphics = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^\}]+)\}", clean)
    pdf_files_referenced = []
    if not graphics:
        errors.append("No \\includegraphics found in main.tex")
    for g in graphics:
        gpath = ROOT / g
        if not gpath.exists():
            errors.append(f"Missing graphic file referenced in main.tex: {g}")
        elif gpath.stat().st_size == 0:
            errors.append(f"Empty graphic file referenced in main.tex: {g}")
        elif gpath.suffix.lower() != ".pdf":
            errors.append(f"Graphic is not vector PDF: {g}")
        else:
            pdf_files_referenced.append(gpath)

    if META_PATH.exists():
        meta_txt = META_PATH.read_text(encoding="utf-8")
        m_abs = re.search(r"Abstract[^\n]*:\n(.+)", meta_txt, flags=re.DOTALL)
        if m_abs:
            abs_len = len(m_abs.group(1).strip())
            print(f"[INFO] arxiv_metadata.txt abstract length: {abs_len} chars (arXiv limit: 1920)")
            if abs_len > 1920:
                errors.append(f"arxiv_metadata.txt abstract exceeds 1920 chars ({abs_len})")
    else:
        errors.append("Missing arxiv_metadata.txt")

    print("=" * 72)
    print("PAPER 2 STATIC arXiv PREFLIGHT CHECK")
    print("=" * 72)
    print(f"  main.tex size       : {TEX_PATH.stat().st_size:,} bytes ({len(raw.splitlines())} lines)")
    print(f"  Labels defined      : {len(seen_labels)}  (refs checked: {len(refs)})")
    print(f"  Bibitems defined    : {len(bibitems)}  (unique cited: {len(cited)})")
    print(f"  Vector PDF figures  : {len(pdf_files_referenced)} verified")
    print(f"  Errors              : {len(errors)}")
    print(f"  Warnings            : {len(warnings)}")

    for w in warnings:
        print(f"  [WARN]  {w}")
    for e in errors:
        print(f"  [ERROR] {e}")

    if errors:
        print("PREFLIGHT FAILED — archive not built.")
        return 1

    pdf_disk = sorted((ROOT / "figures").glob("*.pdf"))
    with zipfile.ZipFile(ZIP_PATH, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.write(TEX_PATH, arcname="main.tex")
        for pdf in pdf_disk:
            zf.write(pdf, arcname=f"figures/{pdf.name}")

    with zipfile.ZipFile(ZIP_PATH, "r") as zf:
        names = zf.namelist()
        assert names[0] == "main.tex", f"Unexpected first entry: {names[0]}"
        for nm in names:
            assert nm == "main.tex" or (nm.startswith("figures/") and nm.endswith(".pdf")), \
                f"Disallowed file in source-only archive: {nm}"
        print(f"\n[OK] Built clean source-only archive: {ZIP_PATH.name} ({ZIP_PATH.stat().st_size:,} bytes)")
        for info in zf.infolist():
            print(f"     - {info.filename} ({info.file_size:,} bytes)")

    print("\nPREFLIGHT PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(check_preflight())
