import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppC.Lemma04
import DropFormation.Manuscript.AppC.Prop01HolderRestriction
import DropFormation.Manuscript.AppC.Prop01Perturbation

/-!
# Statement of Proposition C.1 (`win:operator-estimates`)

Reference manuscript, `reference/manuscript/proof-window.tex`, lines 29--46,
with the fixed-force capillary graph operator of §C.1 (`proof-window.tex`,
lines 5--13, shared via `AppC.WindowSetting`).

Fix `R ∈ [1/2, 2]`, `|T| ≤ K`, `e = (T - R)/(3R²)`, `0 < σ < 1`, integer `k ≥ 1`,
and `M ≥ 1`. For `w` and directions supported in `[-M, M]` with
`‖w‖_{2+σ} ≤ r_M / 4` (`r_M = c₀ (1 + M)^{-3/2}`), `h = R + w`:
* (a) `𝒱` is analytic into `C^{1+σ}(ℝ)` with
  `‖D^m 𝒱(h)[f_i]‖_{1+σ} ≤ P_* ∏_i ‖f_i‖_{2+σ}` for `1 ≤ m ≤ k + 2`, and
  `D𝒱(R) = A_{R,e}`;
* (b) for `w ∈ C^{3+σ}`, `‖(D𝒱(h) - A_{R,e})f‖_σ ≤ P_* ‖w‖_{3+σ} ‖f‖_{1+σ}`;
* (c) for `1 ≤ m ≤ k + 2`, if one direction vanishes on `I_d = [a - d, a + d]`,
  `‖D^m 𝒱(h)[f_i]‖_{C^σ(I_{d/2})} ≤ P_* e^{-c_* d} ∏_i ‖f_i‖_{2+σ}`.

All constants `c₀, C_*, p_*, c_*` depend only on `K, k, σ`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace DropFormation.Manuscript.AppC.Prop01Statement

open WindowSetting
open Lemma04AngularKernelBounds (cylinderAngularSymbol)
open Lemma04DyadicMultiplier (lineMultiplier)
open Lemma04HolderInput (realProfileLInf)
open Prop01HolderRestriction (restrictLineHolder)
open Prop01Perturbation (perturbationRadius)

noncomputable section

/-- Proposition C.1 (`win:operator-estimates`), `reference/manuscript/proof-window.tex`
lines 29--46. -/
def statement : Prop :=
  ∀ (K σ : ℝ) (k : ℕ), 0 ≤ K → ∀ (hσ : 0 < σ) (hσ₁ : σ < 1), 1 ≤ k →
    ∃ c₀ > (0 : ℝ), ∃ Cstar > (0 : ℝ), ∃ pstar : ℝ, 0 ≤ pstar ∧ ∃ cstar > (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ (R : ℝ), R ∈ Icc (1 / 2 : ℝ) 2 → ∀ (T : ℝ), |T| ≤ K →
        let rM := perturbationRadius c₀ M
        let Pstar := Cstar * (1 + M) ^ pstar
        ∃ V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ,
          -- realization of the fixed-force graph velocity `𝒱(R + w)`
          (∀ w : LineSupportedHolderProfile 2 σ M, ‖w‖ ≤ rM / 4 →
            (∃ u p, IsRegularFixedForceSolution R T (fun z => R + w.onReal z) u p) ∧
            (V w).onReal = graphOperator R T (fun z => R + w.onReal z)) ∧
          -- (a) analyticity into `C^{1+σ}` and derivative bounds
          AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)) ∧
          (∀ w : LineSupportedHolderProfile 2 σ M, ‖w‖ ≤ rM / 4 →
            ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 →
            ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
              ‖iteratedFDeriv ℝ m V w f‖ ≤ Pstar * ∏ i, ‖f i‖) ∧
          -- (a) cylinder derivative `D𝒱(R) = A_{R,e}`
          (∀ g : LineSupportedHolderProfile 2 σ M,
            Lp.toTemperedDistribution
                (realProfileLInf (fderiv ℝ V 0 g).contDiff.continuous (fderiv ℝ V 0 g).abs_apply_le) =
              lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T))
                (Lp.toTemperedDistribution
                  (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le))) ∧
          -- (b) perturbation of the cylinder derivative for `w ∈ C^{3+σ}`
          (∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ rM / 4 →
            ∀ (w₃ : LineHolderProfile 3 σ), w₃.onReal = w.onReal →
            ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
              f₁.onReal = f.onReal →
              ∃ (dVf₀ Af : LineHolderProfile 0 σ),
                dVf₀.onReal = (fderiv ℝ V w f).onReal ∧
                Lp.toTemperedDistribution (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
                  lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T))
                    (Lp.toTemperedDistribution
                      (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
                ‖dVf₀ - Af‖ ≤ Pstar * ‖w₃‖ * ‖f₁‖) ∧
          -- (c) remote localization in `C^σ(I_{d/2})`
          (∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ rM / 4 →
            ∀ (a d : ℝ) (hd : 0 ≤ d), ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 →
            ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
              (∃ i : Fin m, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
              ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith)
                  hσ.le hσ₁.le
                  (iteratedFDeriv ℝ m V w f)‖ ≤
                Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖)

end

end DropFormation.Manuscript.AppC.Prop01Statement
