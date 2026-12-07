import DropFormation.Manuscript.AppC.Lemma05Dilation
import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.S05.Theorem02HolderNorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Recovery of the tenth derivative on the terminal unit chart

The time and space cutoffs equal one on the terminal chart, and the
dilation is normalized to one there. The terminal endpoint of the
cutoff equation therefore recovers the actual tenth graph derivative.
-/

namespace DropFormation.Manuscript.S05.WindowTerminalDerivative

open Filter Set
open scoped Topology
open AppC.Lemma05Dilation AppC.Lemma06Cutoff Theorem02HolderNorm

/-- The fixed spatial cutoff equals one through radius `4/3` and
vanishes from radius two onwards. -/
noncomputable def spatialCutoff : ℝ → ℝ := windowCutoff (8 / 3)

theorem spatialCutoff_eq_one {x : ℝ} (hx : |x| ≤ 4 / 3) : spatialCutoff x = 1 := by
  apply windowCutoff_eq_one (by norm_num : (0 : ℝ) < 8 / 3)
  exact hx.trans (by norm_num)

theorem spatialCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : spatialCutoff x = 0 := by
  apply windowCutoff_eq_zero (by norm_num : (0 : ℝ) < 8 / 3)
  simpa only [show (3 / 4 : ℝ) * (8 / 3) = 2 by norm_num] using hx

/-- The actual localized, dilated ninth derivative with the two cutoffs. -/
noncomputable def cutoffState (ψ e : ℝ → ℝ) (M : ℝ) (b : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  ψ s * spatialCutoff y * iteratedDeriv 9 (localizedRadius M (b s)) (dilation e s * y)

/-- The tenth derivative of the original chart is the first spatial
derivative of the cutoff state at time zero, including at the chart ends. -/
theorem deriv_cutoffState_eq {ψ e : ℝ → ℝ} {M : ℝ} {b : ℝ → ℝ → ℝ}
    (hM : 2 < M) (hψ : ψ 0 = 1) {x : ℝ} (hx : x ∈ UnitChart) :
    deriv (cutoffState ψ e M b 0) x = iteratedDeriv 10 (b 0) x := by
  have hφNear : {y : ℝ | |y| < 4 / 3} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      ((abs_le.mpr hx).trans_lt (by norm_num))
  have hInner : {y : ℝ | |y| < M / 2} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      ((abs_le.mpr hx).trans_lt (by linarith only [hM]))
  have hEq : cutoffState ψ e M b 0 =ᶠ[𝓝 x] iteratedDeriv 9 (b 0) := by
    filter_upwards [hφNear, hInner] with y hyφ hy
    have hRadius := localizedRadius_eventuallyEq (by linarith only [hM]) (b 0) hy
    simp only [cutoffState, hψ, spatialCutoff_eq_one (le_of_lt hyφ), dilation_zero, one_mul]
    exact Filter.EventuallyEq.iteratedDeriv_eq 9 hRadius
  exact hEq.deriv_eq.trans (congrFun (iteratedDeriv_succ (n := 9) (f := b 0)) x).symm

/-- Add the homogeneous and Duhamel derivative bounds in the fixed chart
and recover the tenth derivative of the original profile. -/
theorem holderNorm_tenth_of_endpoint_decomposition {ψ e initial forced : ℝ → ℝ}
    {b : ℝ → ℝ → ℝ} {M σ I F : ℝ}
    (hM : 2 < M) (hψ : ψ 0 = 1) (hI : 0 ≤ I) (hF : 0 ≤ F)
    (hEndpoint : cutoffState ψ e M b 0 = fun x => initial x + forced x)
    (hDiffI : Differentiable ℝ initial) (hDiffF : Differentiable ℝ forced)
    (hValI : ∀ x, |deriv initial x| ≤ I) (hValF : ∀ x, |deriv forced x| ≤ F)
    (hIncI : ∀ x y, |deriv initial x - deriv initial y| ≤ I * |x - y| ^ σ)
    (hIncF : ∀ x y, |deriv forced x - deriv forced y| ≤ F * |x - y| ^ σ) :
    holderNorm σ (iteratedDeriv 10 (b 0)) ≤ 2 * (I + F) := by
  have hD (x : ℝ) (hx : x ∈ UnitChart) :
      iteratedDeriv 10 (b 0) x = deriv initial x + deriv forced x := by
    rw [← deriv_cutoffState_eq hM hψ hx, hEndpoint]
    exact ((hDiffI x).hasDerivAt.fun_add (hDiffF x).hasDerivAt).deriv
  apply holderNorm_le_of_bounds (add_nonneg hI hF)
  · intro x hx
    rw [hD x hx]
    exact (abs_add_le _ _).trans (add_le_add (hValI x) (hValF x))
  · intro x hx y hy
    rw [hD x hx, hD y hy, show deriv initial x + deriv forced x - (deriv initial y + deriv forced y) =
      (deriv initial x - deriv initial y) + (deriv forced x - deriv forced y) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hIncI x y) (hIncF x y))

end DropFormation.Manuscript.S05.WindowTerminalDerivative
