"""Generate publication-grade 2-panel vector figure for the Universal Parity-Barrier Theorem."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from fractions import Fraction
import pathlib

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

# Panel A: 2D Cone of (r, k) showing strict improvement (2k - r - 3)/(k r (r+2)) > 0
rs = list(range(5, 22, 2))
xs_win, ys_win, vals_win = [], [], []
xs_obs, ys_obs = [], []
for r in range(3, 22):
    for k in range(3, r + 2):
        if r % 2 == 1 and k % 2 == 0 and 2 * k >= r + 5 and k <= r - 1:
            gap = (2 * k - r - 3) / (k * r * (r + 2))
            xs_win.append(r); ys_win.append(k); vals_win.append(gap * 1000.0)
        elif ((r + 2) * (k - 1)) % 2 == 0 and k <= r - 1:
            xs_obs.append(r); ys_obs.append(k)

ax1.scatter(xs_obs, ys_obs, s=22, marker="x", color="#b0b8c4", linewidths=0.9,
            label=r"Even $(r+2)(k-1)$ (regular obstruction)")
sc = ax1.scatter(xs_win, ys_win, c=vals_win, cmap="viridis", s=58, edgecolors="#111111",
                 linewidths=0.6, zorder=4,
                 label=r"Strict improvement cone ($k \leq r-1$)")
r_line = np.linspace(3, 21.5, 100)
ax1.plot(r_line, (r_line + 3) / 2.0, "--", color="#c0392b", lw=1.3,
         label=r"Threshold $k = (r+3)/2$")
ax1.plot(r_line, r_line - 1, ":", color="#2c3e50", lw=1.1, label=r"$H_{r-1}^r$ ($k = r-1$)")
cb = fig.colorbar(sc, ax=ax1, pad=0.02, shrink=0.9)
cb.set_label(r"Gain $\Delta(r,k) \times 10^{3}$", fontsize=8.5)
ax1.set_xlabel(r"Uniformity $r$")
ax1.set_ylabel(r"Edge count $k$ in $H_k^r$")
ax1.set_title(r"(a) Strict-improvement cone ($r$ odd, $k$ even, $\frac{r+3}{2} < k \leq r-1$)")
ax1.set_xlim(2.5, 22)
ax1.set_ylim(2.5, 21)
ax1.grid(True, alpha=0.25, ls="--")
ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)

# Panel B: H_{r-1}^r gain Delta(r, r-1) = (r-5)/(r(r+2)(r-1)) vs r, plus finite-N envelope for H_6^7
r_odd = np.arange(7, 33, 2)
gain_rm1 = (r_odd - 5) / (r_odd * (r_odd + 2) * (r_odd - 1)) * 1000.0
r_odd3 = np.arange(11, 33, 2)
gain_rm3 = (r_odd3 - 9) / (r_odd3 * (r_odd3 + 2) * (r_odd3 - 3)) * 1000.0
r_odd5 = np.arange(15, 33, 2)
gain_rm5 = (r_odd5 - 13) / (r_odd5 * (r_odd5 + 2) * (r_odd5 - 5)) * 1000.0

ax2.plot(r_odd, gain_rm1, "o-", color="#1b4f72", lw=1.8, ms=5,
         label=r"$H_{r-1}^r$: $\frac{r-5}{r(r+2)(r-1)}$ ($r \geq 7$)")
ax2.plot(r_odd3, gain_rm3, "s--", color="#d35400", lw=1.6, ms=4.5,
         label=r"$H_{r-3}^r$: $\frac{r-9}{r(r+2)(r-3)}$ ($r \geq 11$)")
ax2.plot(r_odd5, gain_rm5, "^:", color="#1e8449", lw=1.6, ms=5,
         label=r"$H_{r-5}^r$: $\frac{r-13}{r(r+2)(r-5)}$ ($r \geq 15$)")
ax2.annotate(r"$H_6^7$: $\frac{1}{189} \approx 5.29\times 10^{-3}$",
             xy=(7, 1000.0 / 189.0), xytext=(10.5, 5.15),
             arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=0.9),
             fontsize=8.2, color="#1b4f72")
ax2.annotate(r"$H_8^9$: $\frac{1}{198} \approx 5.05\times 10^{-3}$",
             xy=(9, 1000.0 / 198.0), xytext=(13.5, 4.35),
             arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=0.9),
             fontsize=8.2, color="#1b4f72")
ax2.set_xlabel(r"Odd uniformity $r$")
ax2.set_ylabel(r"Deficit below Sidorenko $(k-2)/r$ ($\times 10^{3}$)")
ax2.set_title(r"(b) Exact closed-form deficit $\Delta(r, k) = \frac{2k-r-3}{kr(r+2)}$")
ax2.set_xlim(6, 32)
ax2.set_ylim(0, 5.85)
ax2.grid(True, alpha=0.25, ls="--")
ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.0)

out = pathlib.Path(__file__).resolve().parent.parent / "figures" / "parity_cone_bounds.pdf"
fig.savefig(out, format="pdf")
print("Saved figure:", out, out.stat().st_size, "bytes")
