"""
audit_qwen38_27b_gguf_ops.py — Pure-stdlib EXT-4 GGUF Operator & Symmetry Audit for Qwen3.8-27B.
Reads ONLY the GGUF v3 header (metadata + tensor directory) without loading tensor weights.
"""
import collections
import json
import os
import struct
import sys
from pathlib import Path

GGUF_TYPES = {
    0: "F32", 1: "F16", 2: "Q4_0", 3: "Q4_1", 6: "Q5_0", 7: "Q5_1", 8: "Q8_0", 9: "Q8_1",
    10: "Q2_K", 11: "Q3_K", 12: "Q4_K", 13: "Q5_K", 14: "Q6_K", 15: "Q8_K",
    16: "IQ2_XXS", 17: "IQ2_XS", 18: "IQ3_XXS", 19: "IQ1_S", 20: "IQ4_NL",
    21: "IQ3_S", 22: "IQ2_S", 23: "IQ4_XS", 24: "I8", 25: "I16", 26: "I32",
    27: "I64", 28: "F64", 29: "IQ1_M", 30: "BF16", 34: "TQ1_0", 35: "TQ2_0",
    36: "IQ4_NL_4_4", 39: "MXFP4",
}

def read_str(f):
    n = struct.unpack("<Q", f.read(8))[0]
    return f.read(n).decode("utf-8", errors="replace")

def read_val(f, vtype):
    if vtype == 0: return struct.unpack("<B", f.read(1))[0]
    if vtype == 1: return struct.unpack("<b", f.read(1))[0]
    if vtype == 2: return struct.unpack("<H", f.read(2))[0]
    if vtype == 3: return struct.unpack("<h", f.read(2))[0]
    if vtype == 4: return struct.unpack("<I", f.read(4))[0]
    if vtype == 5: return struct.unpack("<i", f.read(4))[0]
    if vtype == 6: return struct.unpack("<f", f.read(4))[0]
    if vtype == 7: return bool(struct.unpack("<B", f.read(1))[0])
    if vtype == 8: return read_str(f)
    if vtype == 9:
        et, n = struct.unpack("<IQ", f.read(12))
        if n > 200 and et == 8:
            # skip huge tokenizer vocab strings fast
            for _ in range(n):
                ln = struct.unpack("<Q", f.read(8))[0]
                f.seek(ln, 1)
            return f"<str_array len={n}>"
        if n > 200 and et in (4, 5, 6):
            f.seek(4 * n, 1)
            return f"<num_array len={n}>"
        return [read_val(f, et) for _ in range(n)]
    if vtype == 10: return struct.unpack("<Q", f.read(8))[0]
    if vtype == 11: return struct.unpack("<q", f.read(8))[0]
    if vtype == 12: return struct.unpack("<d", f.read(8))[0]
    raise ValueError(f"Unknown GGUF vtype {vtype}")

def audit_gguf(path: Path):
    with path.open("rb") as f:
        magic = f.read(4)
        assert magic == b"GGUF", f"Bad magic: {magic}"
        ver, n_tensors, n_kv = struct.unpack("<IQQ", f.read(20))
        meta = {}
        for _ in range(n_kv):
            k = read_str(f)
            vt = struct.unpack("<I", f.read(4))[0]
            v = read_val(f, vt)
            if not k.startswith("tokenizer."):
                meta[k] = v
        tensors = []
        for _ in range(n_tensors):
            name = read_str(f)
            nd = struct.unpack("<I", f.read(4))[0]
            dims = struct.unpack(f"<{nd}Q", f.read(8 * nd))
            ttype, offset = struct.unpack("<IQ", f.read(12))
            tensors.append({"name": name, "dims": list(dims), "type": GGUF_TYPES.get(ttype, str(ttype)), "offset": offset})
        align = int(meta.get("general.alignment", 32))
        pos = f.tell()
        data_start = ((pos + align - 1) // align) * align
        norm_stats = {}
        for t in tensors:
            if t["name"] in ("blk.0.attn_norm.weight", "blk.3.attn_norm.weight", "blk.0.post_attention_norm.weight", "output_norm.weight", "blk.0.ssm_norm.weight", "blk.3.attn_q_norm.weight"):
                n = t["dims"][0]
                f.seek(data_start + t["offset"])
                vals = struct.unpack(f"<{n}f", f.read(4 * n))
                norm_stats[t["name"]] = {
                    "min": round(min(vals), 4),
                    "mean": round(sum(vals) / n, 4),
                    "max": round(max(vals), 4),
                    "pct_neg": round(100.0 * sum(1 for v in vals if v < 0) / n, 2),
                }
    return {"version": ver, "n_tensors": n_tensors, "meta": meta, "tensors": tensors, "norm_stats": norm_stats}

def main():
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(os.environ.get("QWEN38_27B_GGUF", "Qwen3.8-27B-UD-Q2_K_XL.gguf"))
    info = audit_gguf(p)
    print(f"File: {p.name} | GGUF v{info['version']} | tensors={info['n_tensors']}")
    print("Key metadata:")
    for k, v in sorted(info["meta"].items()):
        if any(s in k for s in ("arch", "block_count", "embedding", "feed_forward", "head_count", "ssm", "full_attention", "rope", "rms", "quant", "name")):
            print(f"  {k}: {v}")

    # Group tensor suffixes by layer type (blk.0 = DeltaNet, blk.3 = Full Attn, blk.64 = MTP, top-level)
    top = [t for t in info["tensors"] if not t["name"].startswith("blk.")]
    b0 = [t for t in info["tensors"] if t["name"].startswith("blk.0.")]
    b3 = [t for t in info["tensors"] if t["name"].startswith("blk.3.")]
    b64 = [t for t in info["tensors"] if t["name"].startswith("blk.64.")]
    print("\nTop-level tensors:")
    for t in top:
        print(f"  {t['name']:35s} dims={str(t['dims']):16s} type={t['type']}")
    print("\nblk.0 (DeltaNet layer) tensors:")
    for t in b0:
        print(f"  {t['name']:35s} dims={str(t['dims']):16s} type={t['type']}")
    print("\nblk.3 (Full-Attention layer) tensors:")
    for t in b3:
        print(f"  {t['name']:35s} dims={str(t['dims']):16s} type={t['type']}")
    print(f"\nblk.64 (MTP head) tensors ({len(b64)}):")
    for t in b64:
        print(f"  {t['name']:35s} dims={str(t['dims']):16s} type={t['type']}")

    # Count suffix x quant_type across blk.0..63
    by_suffix = collections.defaultdict(collections.Counter)
    params_by_suffix = collections.Counter()
    for t in info["tensors"]:
        nm = t["name"]
        if nm.startswith("blk.64."):
            continue
        suf = ".".join(nm.split(".")[2:]) if nm.startswith("blk.") else nm
        by_suffix[suf][t["type"]] += 1
        p_cnt = 1
        for d in t["dims"]:
            p_cnt *= d
        params_by_suffix[suf] += p_cnt

    tot_p = sum(params_by_suffix.values())
    print(f"\nActive parameters (blk.0..63 + top): {tot_p/1e9:.3f}B")
    for suf, cnts in sorted(by_suffix.items(), key=lambda kv: -params_by_suffix[kv[0]]):
        frac = 100.0 * params_by_suffix[suf] / tot_p
        print(f"  {suf:30s} {params_by_suffix[suf]/1e9:6.3f}B ({frac:5.2f}%)  types={dict(cnts)}")

    print("\nRMSNorm F32 weight distributions (testing Llama w vs Gemma 1+w!):")
    for k, st in info["norm_stats"].items():
        print(f"  {k:34s} min={st['min']:7.4f}  mean={st['mean']:7.4f}  max={st['max']:7.4f}  neg={st['pct_neg']:5.1f}%")

    out_path = Path(__file__).resolve().parent / "qwen38_27b_ext4_operator_audit.json"
    out_path.write_text(json.dumps({
        "file": str(p),
        "meta": info["meta"],
        "top_tensors": top,
        "blk0_deltanet": b0,
        "blk3_full_attn": b3,
        "blk64_mtp": b64,
        "active_params_total": tot_p,
        "active_params_by_suffix": dict(params_by_suffix),
        "quant_types_by_suffix": {k: dict(v) for k, v in by_suffix.items()},
    }, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path.name}")

if __name__ == "__main__":
    main()
