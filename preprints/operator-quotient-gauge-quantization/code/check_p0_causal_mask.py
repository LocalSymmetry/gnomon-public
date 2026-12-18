"""
check_p0_causal_mask.py — P0 Causal Mask Check #1 (pure CPU, 2s):
Tests whether calling HuggingFace `Qwen3DecoderLayer(x, position_ids=pos, position_embeddings=cos_sin, use_cache=False)`
directly WITHOUT `attention_mask` is genuinely CAUSAL or accidentally BIDIRECTIONAL!
"""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import torch
from transformers import Qwen3Config, Qwen3ForCausalLM

torch.manual_seed(0)
cfg = Qwen3Config(
    vocab_size=256, hidden_size=128, intermediate_size=256,
    num_hidden_layers=2, num_attention_heads=4, num_key_value_heads=2, head_dim=32,
)
model = Qwen3ForCausalLM(cfg).float().eval()
print("Attention implementation:", getattr(model.config, "_attn_implementation", "unknown"))

x_ids = torch.randint(0, 256, (1, 32))
with torch.no_grad():
    h0 = model.model.embed_tokens(x_ids)
    pos = torch.arange(32).unsqueeze(0)
    cos_sin = model.model.rotary_emb(h0, pos)

    # Suffix perturbation test on direct layer call WITHOUT attention_mask
    h1 = h0.clone()
    h2 = h0.clone()
    h2[:, 16:, :] = torch.randn_like(h2[:, 16:, :]) * 10.0

    y1 = model.model.layers[0](h1, position_ids=pos, position_embeddings=cos_sin, use_cache=False)
    y2 = model.model.layers[0](h2, position_ids=pos, position_embeddings=cos_sin, use_cache=False)
    y1 = y1[0] if isinstance(y1, tuple) else y1
    y2 = y2[0] if isinstance(y2, tuple) else y2

    prefix_err = float((y1[:, :16, :] - y2[:, :16, :]).abs().max().item())
    suffix_err = float((y1[:, 16:, :] - y2[:, 16:, :]).abs().max().item())
    print(f"Direct layer call (NO attention_mask): prefix_err={prefix_err:.3e} | suffix_err={suffix_err:.3e}")

    # Compare direct call vs full model forward on layer 0!
    full_y0 = []
    hk = model.model.layers[0].register_forward_hook(lambda m, i, o: full_y0.append(o[0] if isinstance(o, tuple) else o))
    _ = model(input_ids=x_ids, use_cache=False)
    hk.remove()
    direct_vs_full = float((y1 - full_y0[0]).abs().max().item())
    print(f"Direct call vs Full model layer 0 output max|diff| = {direct_vs_full:.3e}")
    if prefix_err < 1e-5 and direct_vs_full < 1e-5:
        print("P0 CAUSAL MASKING CHECK: PASSED (100% CAUSAL!)")
    else:
        print("P0 CAUSAL MASKING CHECK: FAILED (BIDIRECTIONAL LEAK DETECTED!!)")
