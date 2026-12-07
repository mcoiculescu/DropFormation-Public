# DropFormation

This repository accompanies *Self-Similar Pinch-Off for Axisymmetric Stokes Flow*. It contains the Lean proof and the numerical code for the similarity profile and its comparison with published viscous-thread measurements.

## Lean proof

[Theorem 1.1](formalization/DropFormation/Manuscript/S01/Theorem01.lean) proves finite-time self-similar pinch-off for a nonempty open set of positive periodic profiles in the axisymmetric free-boundary Stokes problem. The proof gives the minimum-radius law, convergence to the selected Eulerian profile at a fixed point, and smooth convergence to a positive limit away from that point.

The [42-page reference](reference/stokes-pinch-off.pdf) fixes the mathematical statements and numbering for Lean. Its [TeX sources](reference/manuscript) and the [claim map](formalization/claim-map.tsv) locate the 34 numbered results and their Lean declarations. Later manuscript versions will be posted on arXiv.

Install [Elan](https://github.com/leanprover/elan) and use Python 3. Run the following commands from the repository root.

```sh
cd formalization
lake exe cache get
python3 check_claim_map.py --complete
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Verify.lean
```

The toolchain and all Lake dependencies are pinned. The complete check builds every Lean module with warnings treated as errors, checks the TeX-to-Lean map, and audits every compiled project declaration by its module of origin. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Formalization guide](formalization/README.md)

## Numerical reproduction

Run the following commands from the repository root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install python-flint numpy scipy matplotlib
python numerics/A_arb_delta0_direct.py
python numerics/plot_manuscript_profiles.py
```

The Arb script evaluates the original consistency equation by enclosing its two moments. It integrates the finite part using the substitution \(x=1+t^2\) and integrates a binomial series on the tail with an explicit remainder bound. At 160 bits it gives opposite signs at the endpoints of \((2.1748717006384,\,2.1748717006661)\). Proposition 3.1 proves the uniqueness of the root and verifies the bracket in Lean.

The plotting script evaluates the volume and Eulerian profiles using the midpoint of that bracket. It fits the axial dilation to 27 markers from a published viscous-stage profile, then uses the same fit in dimensional and dimensionless coordinates. It writes `volume-profile.pdf`, `eulerian-comparison.pdf`, and `dimensionless-overlay.pdf` under `numerics/figures/`. The figure calculation is floating point. The reproduction was checked with python-flint 0.9.0, NumPy 2.3.1, SciPy 1.16.0, and Matplotlib 3.10.3. [Data and methods](numerics/README.md)

Third-party Lean code is credited in the [source notices](formalization/vendor-notices).
