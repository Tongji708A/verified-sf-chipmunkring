import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 8.5,
    "axes.titlesize": 9.1,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(BASE, "experiments", "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

if os.path.isdir(os.path.join(BASE, "paper")):
    fig_dir = os.path.join(BASE, "paper", "figures")
else:
    fig_dir = os.path.join(BASE, "figures")
os.makedirs(fig_dir, exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(10.6, 3.10), dpi=300)
fig.subplots_adjust(left=0.06, right=0.99, top=0.84, bottom=0.23, wspace=0.31)

trials = float(data["trials"])
crin = data["crin_v2_d128_q3168257_model"]
mring = data["mring_v1_full_reimpl"]
sf = data["sf_chipmunkring_1row_profile"]
spec = data["spec_v1_gamma6"]

# --- Panel (a): Confirmed Wire Issues & Wrapper Mismatch (1,000 Local C11 Trials) ---
ax = axes[0]
labels_a = [
    "CRIN/v2\nHdr Forgery",
    "CRIN/v2\nTag Bypass",
    "MRNG/v1\n1/16 Y_pk",
    "MRNG/v1\n32/64 Seed",
    "Anon Wrap\nX-Ring Tag",
]
orig_rates = [
    100.0 * crin["header_bound_override_accept_without_sk"] / trials,
    100.0 * crin["unbound_key_image_unlinkable_accept"] / trials,
    100.0 * mring["single_ypk_deanonymized"] / trials,
    100.0 * mring["fold_seed_subset_recovered_n64_t32"] / trials,
    100.0 * (trials - mring["anon_wrapper_cross_ring_linked"]) / trials,
]
sf_rates = [
    100.0 * sf["forged_without_sk_accepted"] / trials,
    100.0 * (trials - sf["cross_ring_tag_linked"]) / trials,
    100.0 * sf["ypk_match_rate_n16"] / trials,
    100.0 * sf["fold_subset_recovered_n64_t32"] / trials,
    100.0 * (trials - sf["cross_ring_tag_linked"]) / trials,
]
x_a = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x_a - w / 2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7,
            label="Baseline (CRIN/v2 or MRNG/v1)")
b2 = ax.bar(x_a + w / 2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7,
            label="Candidate SF-ChipmunkRing")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 2.5, "100%",
            ha="center", va="bottom", fontsize=6.9, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width() / 2, 2.5, "0%",
            ha="center", va="bottom", fontsize=6.9, color="#154360", fontweight="bold")
ax.set_ylim(0, 138)
ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=7.0)
ax.set_ylabel("Observed Failure / Exposure (%)")
ax.set_title("(a) SDK Wire Issues vs. Candidate Repair")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.8)

# --- Panel (b): Wire Signature Size Scaling Across Ring Size N ---
ax = axes[1]
N_vals = [8, 16, 32, 64, 128, 256]
crin_kb = [N * 8672.0 / 1024.0 for N in N_vals]
paper_kb = [(5500.0 + N * 4400.0) / 1024.0 for N in N_vals]
mring_kb = [b / 1024.0 for b in mring["wire_bytes_N_8_16_32_64_128_256"]]
sf_kb = [b / 1024.0 for b in sf["wire_bytes_N_8_16_32_64_128_256"]]

ax.plot(N_vals, crin_kb, marker="^", linestyle=":", linewidth=1.3, markersize=4.5, color="#8E44AD", label="dap-sdk CRIN/v2")
ax.plot(N_vals, paper_kb, marker="s", linestyle="--", linewidth=1.3, markersize=4.5, color="#D35400", label="Paper (arXiv:2510.09617v1)")
ax.plot(N_vals, mring_kb, marker="o", linestyle="-.", linewidth=1.4, markersize=4.5, color="#C0392B", label="dap-sdk MRNG/v1")
ax.plot(N_vals, sf_kb, marker="D", linestyle="-", linewidth=1.8, markersize=4.8, color="#1F618D", label="Candidate SF-ChipmunkRing (1-row)")

ax.set_xscale("log", base=2)
ax.set_yscale("log")
ax.set_xticks(N_vals)
ax.set_xticklabels([str(n) for n in N_vals])
ax.set_ylim(32, 3600)
ax.set_xlabel("Ring Size N (log2 scale)")
ax.set_ylabel("Signature Wire Size (KiB, log scale)")
ax.set_title("(b) Signature Wire Size (N = 8..256)")
ax.grid(True, which="both", linestyle="--", alpha=0.32)
ax.annotate("88.4 vs. 148.2 KiB\n(-40.3% @ N=64)", xy=(64, sf_kb[3]), xytext=(34, 38),
            fontsize=6.8, color="#154360", fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#154360", lw=0.7))
ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.6)

# --- Panel (c): Local C11 Extraction & Verification Runtime ---
ax = axes[2]
cats = [
    "HOTS Reuse\nSolve (k=6)",
    "MRNG Seed\nOpen+Solve",
    "MRNG Verify\n(1-of-16)",
    "SF Verify\n(1-of-16)",
    "SF Verify\n(32-of-64)",
]
times_ms = [
    spec["two_sig_solve_gamma6_ms"],
    mring["seed_extract_n64_ms"],
    mring["verify_n16_ms"],
    sf["verify_n16_ms"],
    sf["verify_n64_ms"],
]
colors_c = ["#D35400", "#C0392B", "#7F8C8D", "#1F618D", "#148F77"]
x_c = np.arange(len(cats))
bars_c = ax.bar(x_c, times_ms, width=0.52, color=colors_c, edgecolor="#2C3E50", linewidth=0.7)
for rect, val in zip(bars_c, times_ms):
    lbl = f"{val:.3f} ms" if val < 0.5 else f"{val:.2f} ms"
    ax.text(rect.get_x() + rect.get_width() / 2, val * 1.18, lbl,
            ha="center", va="bottom", fontsize=6.8, fontweight="bold", color="#1B2631")
ax.set_yscale("log")
ax.set_ylim(0.12, 42.0)
ax.set_xticks(x_c)
ax.set_xticklabels(cats, fontsize=6.8)
ax.set_ylabel("Single-Core C11 Time (ms, log)")
ax.set_title("(c) Local C11 Extraction & Verify Time")
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)

pdf_path = os.path.join(fig_dir, "fig_sf_chipmunkring_eval.pdf")
png_path = os.path.join(fig_dir, "fig_sf_chipmunkring_eval.png")
with open(pdf_path, "wb") as fp_pdf:
    fig.savefig(fp_pdf, format="pdf")
    fp_pdf.flush()
    os.fsync(fp_pdf.fileno())
with open(png_path, "wb") as fp_png:
    fig.savefig(fp_png, format="png", dpi=300)
    fp_png.flush()
    os.fsync(fp_png.fileno())
plt.close(fig)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
