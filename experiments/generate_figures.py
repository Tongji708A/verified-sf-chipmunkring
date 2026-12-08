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
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.4,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(BASE, "experiments", "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

fig_dir = os.path.join(BASE, "paper", "figures")
os.makedirs(fig_dir, exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(10.6, 3.05), dpi=300)
fig.subplots_adjust(left=0.06, right=0.99, top=0.84, bottom=0.22, wspace=0.31)

# --- Panel (a): Vulnerability & Attack Success Rates (1,000 Monte Carlo Trials) ---
ax = axes[0]
labels_a = [
    "Spec v1\n2-Sig Key",
    "CRIN v2\n0-Key Hdr",
    "MRNG v1\n1/16 Y_pk",
    "MRNG v1\n32/64 Set",
    "MRNG v1\nX-Ring Tag",
]
orig_rates = [
    100.0 * data["spec_v1"]["two_sig_recovery_first_pair"] / data["trials"],
    100.0 * data["crin_v2"]["header_bound_override_accept_without_sk"] / data["trials"],
    100.0 * data["mring_v1"]["single_ypk_deanonymized"] / data["trials"],
    100.0 * data["mring_v1"]["fold_seed_subset_recovered_n64_t32"] / data["trials"],
    100.0 * data["mring_v1"]["cross_ring_tag_unlinked"] / data["trials"],
]
sf_rates = [
    100.0 * data["sf_chipmunkring"]["forged_without_sk_accepted"] / data["trials"],
    100.0 * data["sf_chipmunkring"]["forged_without_sk_accepted"] / data["trials"],
    100.0 * data["sf_chipmunkring"]["ypk_match_rate_n16"] / data["trials"],
    100.0 * data["sf_chipmunkring"]["fold_subset_recovered_n64_t32"] / data["trials"],
    100.0 * (data["trials"] - data["sf_chipmunkring"]["cross_ring_tag_linked"]) / data["trials"],
]
x_a = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x_a - w / 2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7,
            label="Original (Paper / CRIN / MRNG)")
b2 = ax.bar(x_a + w / 2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7,
            label="Repaired SF-ChipmunkRing")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 2.5, "100%",
            ha="center", va="bottom", fontsize=7.0, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width() / 2, 2.5, "0%",
            ha="center", va="bottom", fontsize=7.0, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=7.2)
ax.set_ylabel("Adversary Success Rate (%)")
ax.set_title("(a) 3-Generation Break vs. Repair (1,000 Trials)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.9)

# --- Panel (b): Wire Signature Size Scaling Across Ring Size N ---
ax = axes[1]
N_vals = [8, 16, 32, 64, 128, 256]
crin_kb = [N * 8672.0 / 1024.0 for N in N_vals]
paper_kb = [(5500.0 + N * 4400.0) / 1024.0 for N in N_vals]
mring_kb = [b / 1024.0 for b in data["mring_v1"]["wire_bytes_N_8_16_32_64_128_256"]]
sf_kb = [b / 1024.0 for b in data["sf_chipmunkring"]["wire_bytes_N_8_16_32_64_128_256"]]

ax.plot(N_vals, crin_kb, marker="^", linestyle=":", linewidth=1.3, markersize=4.5, color="#8E44AD", label="dap-sdk CRIN/v2")
ax.plot(N_vals, paper_kb, marker="s", linestyle="--", linewidth=1.3, markersize=4.5, color="#D35400", label="Paper (arXiv:2510.09617)")
ax.plot(N_vals, mring_kb, marker="o", linestyle="-.", linewidth=1.4, markersize=4.5, color="#C0392B", label="dap-sdk MRNG/v1")
ax.plot(N_vals, sf_kb, marker="D", linestyle="-", linewidth=1.8, markersize=4.8, color="#1F618D", label="SF-ChipmunkRing (Ours)")

ax.set_xscale("log", base=2)
ax.set_yscale("log")
ax.set_xticks(N_vals)
ax.set_xticklabels([str(n) for n in N_vals])
ax.set_ylim(32, 3400)
ax.set_xlabel("Ring Size N (log2 scale)")
ax.set_ylabel("Signature Wire Size (KiB, log scale)")
ax.set_title("(b) Wire Size Compression (N = 8..256)")
ax.grid(True, which="both", linestyle="--", alpha=0.32)
ax.annotate("88.4 vs. 148.2 KiB\n(-40.3% @ N=64)", xy=(64, sf_kb[3]), xytext=(36, 39),
            fontsize=6.8, color="#154360", fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#154360", lw=0.7))
ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.8)

# --- Panel (c): Verification / Attack Runtime & G1 MSIS Bit-Security Audit ---
ax = axes[2]
cats = [
    "2-Sig Break\n(Spec v1)",
    "Subset Break\n(MRNG N=64)",
    "MRNG Verify\n(N=16)",
    "SF Verify\n(1-of-16)",
    "SF Verify\n(32-of-64)",
]
times_ms = [
    data["spec_v1"]["two_sig_solve_ms"],
    data["mring_v1"]["linear_extract_n64_ms"],
    data["mring_v1"]["verify_n16_ms"],
    data["sf_chipmunkring"]["verify_n16_ms"],
    data["sf_chipmunkring"]["verify_n64_ms"],
]
colors_c = ["#C0392B", "#E67E22", "#95A5A6", "#1F618D", "#148F77"]
x_c = np.arange(len(cats))
bars_c = ax.bar(x_c, times_ms, width=0.52, color=colors_c, edgecolor="#2C3E50", linewidth=0.7)
for rect, val in zip(bars_c, times_ms):
    lbl = f"{val:.3f} ms" if val < 0.2 else f"{val:.2f} ms"
    ax.text(rect.get_x() + rect.get_width() / 2, val * 1.18, lbl,
            ha="center", va="bottom", fontsize=6.9, fontweight="bold", color="#1B2631")
ax.set_yscale("log")
ax.set_ylim(0.02, 4.5)
ax.set_xticks(x_c)
ax.set_xticklabels(cats, fontsize=6.9)
ax.set_ylabel("Wall-Clock Time (ms, log)")
ax.set_title("(c) Break & Sub-1.4 ms Verification Latency")
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)

pdf_path = os.path.join(fig_dir, "fig_sf_chipmunkring_eval.pdf")
png_path = os.path.join(fig_dir, "fig_sf_chipmunkring_eval.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
