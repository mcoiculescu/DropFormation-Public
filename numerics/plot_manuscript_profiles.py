"""Generate the manuscript plots from the profile law and published markers."""

from pathlib import Path

import matplotlib as mpl
import numpy as np
from scipy.integrate import cumulative_simpson, quad
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq, minimize_scalar

mpl.use("Agg")
import matplotlib.pyplot as plt


HERE = Path(__file__).resolve().parent
FIGURES = HERE / "figures"
DELTA_BRACKET = (2.1748717006384, 2.1748717006661)
DELTA = sum(DELTA_BRACKET) / 2
CHI = 1 / (12 * (DELTA - 1))
BLUE = "#1d5278"
METADATA = {"CreationDate": None, "ModDate": None}


def coordinates(root, delta):
    """Return y and f(y) using root = sqrt(f(y) - 1), for y >= 0."""
    base = root**2 + 2 * delta
    return root * base ** (delta - 0.5), 1 + root**2


def xi_integrand(root):
    base = root**2 + 2 * DELTA
    return CHI**-2 * 2 * DELTA * base ** (DELTA - 1.5) / (1 + root**2)


def eulerian_profile(grid_size):
    root = np.linspace(0, 4, grid_size)
    xi = cumulative_simpson(xi_integrand(root), x=root, initial=0)
    return PchipInterpolator(xi, CHI * (1 + root**2), extrapolate=False)


def format_axis(ax, xlabel, ylabel):
    ax.set(xlabel=xlabel, ylabel=ylabel)
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(direction="out", length=3)


def plot_volume_profile():
    limit = brentq(lambda root: coordinates(root, DELTA)[0] - 80, 0, 8)
    y, f = coordinates(np.linspace(-limit, limit, 1201), DELTA)
    fig, ax = plt.subplots(figsize=(4.65, 1.62), layout="constrained")
    ax.plot(y, f, color=BLUE, lw=1.7)
    ax.set_xlim(-80, 80)
    ax.set_yticks(range(1, int(max(f)) + 1))
    format_axis(ax, r"$y$", r"$f_{\delta_0}(y)$")
    fig.savefig(FIGURES / "volume-profile.pdf", metadata=METADATA)
    plt.close(fig)


def plot_eulerian_comparison(profile):
    # Linear calibrations from the labeled ticks of Rothert et al., Fig. 5(a).
    markers = np.loadtxt(HERE / "rothert-2001-fig5a.csv", delimiter=",", skiprows=1)
    z = 1.05 - 0.30 * (markers[:, 0] - 377.512) / (541.062 - 377.512)
    radius = 130 + 10 * (markers[:, 1] - 332.434) / (378.534 - 332.434)

    # Estimate the neck from the seven markers nearest the sampled minimum.
    closest = np.argsort(abs(z - z[np.argmin(radius)]))[:7]
    origin = np.mean(z[closest])
    quadratic, linear, constant = np.polyfit(z[closest] - origin, radius[closest], 2)
    center = origin - linear / (2 * quadratic)
    minimum = constant - linear**2 / (4 * quadratic)

    def radius_fit(z, width):
        return (minimum / CHI) * profile(abs(z - center) / width)

    def error(width):
        return np.mean((radius - radius_fit(z, width)) ** 2)

    # Keep every datum in the tabulated domain. At the upper endpoint
    # the largest similarity coordinate is one.
    span = max(abs(z - center))
    width_min = 1.001 * span / profile.x[-1]
    fit = minimize_scalar(error, bounds=(width_min, span), method="bounded",
                          options={"xatol": 1e-12})
    assert fit.success and width_min < fit.x < span
    print(f"27 markers, center {center:.6f} mm, minimum {minimum:.4f} µm, "
          f"axial dilation {fit.x:.7f} mm, RMS residual {fit.fun**0.5:.4f} µm")

    fig, (theory, comparison) = plt.subplots(1, 2, figsize=(6.05, 1.85),
                                             layout="constrained")
    xi = np.linspace(-800, 800, 1201)
    theory.plot(xi, profile(abs(xi)), color=BLUE, lw=1.7)
    theory.set_xticks([-800, -400, 0, 400, 800])
    format_axis(theory, r"$\xi$", r"$\Phi(\xi)$")

    sample = np.linspace(min(z), max(z), 1201)
    comparison.plot(sample, radius_fit(sample, fit.x), color=BLUE, lw=1.6,
                    label=r"Fitted $\Phi$")
    comparison.plot(z, radius, "o", color="#303030", mfc="white", ms=3,
                    mew=0.8, label="Experiment")
    comparison.legend(frameon=False, loc="upper center", borderaxespad=0.2)
    format_axis(comparison, r"$z$ (mm)", r"$h$ ($\mu$m)")
    for ax, label in zip((theory, comparison), ("(a)", "(b)")):
        ax.text(0.02, 1.01, label, transform=ax.transAxes, va="bottom")
    fig.savefig(FIGURES / "eulerian-comparison.pdf", metadata=METADATA)
    plt.close(fig)

    # Use the same fit as the dimensional panel, expressed on shared axes.
    xi_points = (z - center) / fit.x
    xi_curve = np.linspace(xi_points.min(), xi_points.max(), 1201)
    fig, ax = plt.subplots(figsize=(4.65, 1.72), layout="constrained")
    ax.plot(xi_curve, profile(abs(xi_curve)) / CHI, color=BLUE, lw=1.7,
            label=r"Theory: $\Phi(\xi)/\Phi(0)$")
    ax.plot(xi_points, radius / minimum, "o", color="#303030", mfc="white",
            ms=3.5, mew=0.8, label="Experiment")
    ax.legend(frameon=False, loc="upper center", borderaxespad=0.25)
    format_axis(ax, r"$\xi=(z-z_c)/b$", r"Radius / neck radius")
    fig.savefig(FIGURES / "dimensionless-overlay.pdf", metadata=METADATA)
    plt.close(fig)


def main():
    FIGURES.mkdir(exist_ok=True)
    mpl.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm",
                         "font.size": 9, "pdf.fonttype": 42})
    profile = eulerian_profile(16001)
    coarse = eulerian_profile(8001)
    test = np.linspace(0, 800, 301)
    assert np.max(abs(profile(test) - coarse(test))) < 1e-8
    for root in (0.1, 0.5, 1.0, 2.0):
        xi = quad(xi_integrand, 0, root, epsabs=1e-10)[0]
        np.testing.assert_allclose(profile(xi), CHI * (1 + root**2), atol=1e-9)
    print(f"delta = {DELTA:.13f}, beta = {DELTA - 2:.10f}, chi = {CHI:.10f}, "
          f"experimental coefficient = {45.3 * 0.099 / 64.6:.6f}")
    plot_volume_profile()
    plot_eulerian_comparison(profile)


if __name__ == "__main__":
    main()
