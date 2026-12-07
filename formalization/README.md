# DropFormation in Lean

The formalization proves Theorem 1.1 of the [frozen manuscript](../reference/stokes-pinch-off.pdf). The theorem gives stable self-similar pinch-off from an open set of positive periodic profiles, with finite maximal time for the classical free-boundary Stokes evolution, the stated similarity limit, and smooth exterior convergence.

The [claim map](claim-map.tsv) gives the unique Lean module for each numbered manuscript result. Each of the 34 target modules provides its numbered statement as a declaration named `result`. The verification commands build and audit all mapped results. Helper modules are named separately.

**Proposition 2.1** is proved by `DropFormation.Manuscript.S02.Prop01.result` for the normalized classical Stokes problem. It gives the slab balances, transported volume labels, and exact radius and period laws. **Proposition 3.1** is proved by `DropFormation.Manuscript.S03.Prop01.result` on the full finite-moment tension domain. Its proof follows the half-moment formula, beta recurrence and binomial expansion, exact rational signs and analytic tail, continuity, and density tilt in the manuscript. **Lemma 4.1** is proved by `DropFormation.Manuscript.S04.Lemma01.result`, using the signed kernel, covariance identity, and exponential decay. **Lemma A.4** is proved by `DropFormation.Manuscript.AppA.Lemma04.result`, including the complex sector estimate with the principal square root.

**Proposition 4.2** is proved by `DropFormation.Manuscript.S04.Prop02.result` for the signed chart and physical-period hypotheses. `Prop02Selected.result` fixes its response weight from Lemma 4.1. **Proposition G.1** is proved by `DropFormation.Manuscript.AppG.Prop01.result` for the normalized volume evolution, including local fourth-order convergence and bounded Eulerian mean velocity. `Prop01StokesState.exists_volumeEvolution` constructs that state from the classical Stokes fields and Proposition 2.1.

**Proposition 6.1** is proved by [`DropFormation.Manuscript.S06.Prop01.result`](DropFormation/Manuscript/S06/Prop01.lean), with the intrinsic derivative bounds on the closed core. It gives both modulation jets, the signed forcing estimate, and the period tension correction.

**Lemma A.1** is proved by [`DropFormation.Manuscript.AppA.Lemma01.result`](DropFormation/Manuscript/AppA/Lemma01.lean). It gives the bounded linear divergence inverse on mean-zero data in a star-shaped domain with the stated gradient exponent, and the inverse on arbitrary scalar $L^2$ data in a fixed periodic tube.

**Lemma A.3** is proved by [`DropFormation.Manuscript.AppA.Lemma03.result`](DropFormation/Manuscript/AppA/Lemma03.lean). It bundles the bounded linear graph-chart trace with the physical wall trace at either end of a tube segment and the periodic cut estimate.

**Lemma D.1** is proved by [`DropFormation.Manuscript.AppD.Lemma01.result`](DropFormation/Manuscript/AppD/Lemma01.lean). It bounds the angular-frequency cylinder propagator uniformly on $L^\infty(\mathbb R)$. The same file constructs the bounded distributional evolution with a jointly measurable representative and proves uniqueness through its weak time traces.

**Lemma F.2** is proved by [`DropFormation.Manuscript.AppF.Lemma02.result`](DropFormation/Manuscript/AppF/Lemma02.lean). The proof uses the four provisional neck jets and the period bounds to obtain the envelope, the estimates on the shorter natural arc, and the screened weight inequality.

**Lemma F.6** is proved by [`DropFormation.Manuscript.AppF.Lemma06.result`](DropFormation/Manuscript/AppF/Lemma06.lean). It recovers the positive-time endpoint chart and its normalized inverse through the critical label and both neck endpoints, with the same two derivative bounds.

The selected exponent and Eulerian profile are constructed and used directly in [`DropFormation.Theorem11Statement`](DropFormation/Manuscript/S01/Theorem01.lean). The proof is [`DropFormation.Manuscript.S01.Theorem01.result`](DropFormation/Manuscript/S01/Theorem01.lean).

The definitions cover the classical periodic Stokes equations, the Hölder and periodic Sobolev spaces, and time regularity. The supporting analysis includes local weak Sobolev approximation, the material derivative and damping identities used in Lemma E.1, and the smooth model profile and strict jet bounds in Proposition F.1. The local pressure bound in Appendix C follows from Lemma A.1 on the physical radius slabs. The decay argument uses the uniform mean-subtracted Korn estimate. The order-one cylinder multiplier and its order-zero frequency derivative have Hölder bounds in the manuscript’s angular Fourier convention. The cylinder Duhamel kernel has the stated spatial derivative bounds on the high blocks. The derivative conversion in Lemma F.4 gives the pointwise bounds for the physical closure terms from their window estimates.

The compact embedding of weak $H^1$ into $L^2$ on a fixed bounded Lipschitz domain is verified. The fixed-domain Korn estimates use this embedding and the zero-trace divergence inverse. The physical wall trace on one periodic tube is bounded on the weak $H^1$ fields and agrees with their classical wall values. The periodic weak Stokes inverse uses that trace, and its boundedness, uniqueness, and axial resultant follow under the periodic Korn and averaging inputs.

In §8, the period law and the relaxed closure bound give the strict initial scalar inequalities. Proposition 6.1 gives the three forcing budgets on a bootstrap interval, with the exterior term bounded by the uniform upper height and the quadratic closure estimate. The scalar improvement uses those budgets and the hypotheses of Proposition 4.2. The minimum law gives the duration used to improve the exterior jets through order four under the material law and graded closure bounds. The central-neck argument improves the third and fourth normalized derivatives along the retained characteristics. The bootstrap also proves the signed-branch and whole-period modulus improvements.

The fixed-label velocity has its rescaled sawtooth integral formula, and the odd limiting integrand gives the center estimate. The physical clock gives the exact factors relating the scalar and physical times. The Eulerian similarity profile follows from the center estimate and the locally uniform label-profile and scale limits. Compactness of the bounded periodic $C^4$ profiles in $c^{3,\alpha}$ gives the terminal continuation contradiction under the local Stokes existence and bootstrap estimates. The cutoff pullback and the lower-jet remainder in the exterior smoothing argument are also formalized. The Stokes bootstrap and the higher-order exterior estimates supply the inputs to the terminal and exterior convergence arguments.

## Build

From this directory, run the following commands.

```sh
lake exe cache get
python3 check_claim_map.py --complete
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Verify.lean
```

The project pins Lean and mathlib in `lean-toolchain` and `lake-manifest.json`. The complete check builds every Lean module. It checks that all 34 mapped `result` declarations are theorems and audits the transitive axioms of every project declaration by module of origin. It allows `propext`, `Classical.choice`, and `Quot.sound`. The statement map was checked against the exact hypotheses and conclusions of the pinned TeX.

Run `python3 check_claim_map.py` for the TeX map check alone.

The Fourier–Plancherel bridge adapts code from Scott Armstrong's public WaveTurbulence repository. The license and pinned revision are in [the source notice](vendor-notices/WaveTurbulence-dev.md). The target manuscript and TeX sources live in [`reference/`](../reference/).
