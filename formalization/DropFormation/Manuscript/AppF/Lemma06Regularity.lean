import DropFormation.Manuscript.AppF.Lemma06Stationary
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regularity of the Taylor factor in the limiting chart

Each spatial derivative of a compact weighted average puts one additional
factor of the integration variable in the weight. The Taylor factor
therefore retains as many derivatives as the integrand has.
-/

namespace DropFormation.Manuscript.AppF.Lemma06ChartLimit

open Filter MeasureTheory Set Similarity
open scoped ContDiff Topology
open DropFormation.Manuscript.AppF.Lemma06Taylor
open DropFormation.Manuscript.S02.Prop01Slab (hasDerivAt_unitIntegral)

private noncomputable def weightedAverage (w f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, w v * f (c + v * (x - c))

private theorem continuous_weightedAverage {w f : ℝ → ℝ} (hw : Continuous w) (hf : Continuous f)
    (c : ℝ) : Continuous (weightedAverage w f c) := by
  have hFamily : Continuous (Function.uncurry
      (fun x v : ℝ => w v * f (c + v * (x - c)))) := by
    change Continuous (fun p : ℝ × ℝ => w p.2 * f (c + p.2 * (p.1 - c)))
    fun_prop
  have hInt := continuous_parametric_integral_of_continuous
    (μ := volume) hFamily (s := Icc (0 : ℝ) 1) isCompact_Icc
  change Continuous (fun x => ∫ v in (0 : ℝ)..1, w v * f (c + v * (x - c)))
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using hInt

private theorem hasDerivAt_weightedAverage {w f : ℝ → ℝ} (hw : Continuous w) (hf : ContDiff ℝ 1 f)
    (c x : ℝ) : HasDerivAt (weightedAverage w f c)
      (weightedAverage (fun v => w v * v) (deriv f) c x) x := by
  change HasDerivAt (fun y => ∫ v in (0 : ℝ)..1, w v * f (c + v * (y - c)))
    (∫ v in (0 : ℝ)..1, (w v * v) * deriv f (c + v * (x - c))) x
  refine hasDerivAt_unitIntegral
    (F := fun y v => w v * f (c + v * (y - c)))
    (F' := fun y v => (w v * v) * deriv f (c + v * (y - c))) x ?_ ?_ ?_
  · fun_prop
  · have hCont := hf.continuous_deriv_one
    fun_prop
  · intro y v
    have hInner : HasDerivAt (fun z => c + v * (z - c)) v y := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id y).sub_const c).const_mul v).const_add c
    have hOuter : HasDerivAt f (deriv f (c + v * (y - c))) (c + v * (y - c)) :=
      (hf.differentiable one_ne_zero _).hasDerivAt
    have hComp : HasDerivAt (fun z => f (c + v * (z - c))) (deriv f (c + v * (y - c)) * v) y :=
      hOuter.comp y hInner
    have h := hComp.const_mul (w v)
    rw [show w v * (deriv f (c + v * (y - c)) * v) = (w v * v) * deriv f (c + v * (y - c)) by ring] at h
    exact h

private theorem contDiff_weightedAverage (n : ℕ) {w f : ℝ → ℝ} (hw : Continuous w)
    (hf : ContDiff ℝ n f) (c : ℝ) : ContDiff ℝ n (weightedAverage w f c) := by
  induction n generalizing w f with
  | zero => exact contDiff_zero.mpr (continuous_weightedAverage hw hf.continuous c)
  | succ n ih =>
    have hSucc : ContDiff ℝ ((n : ℕ∞ω) + 1) f := by
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hf
    have hfDeriv := hSucc.deriv'
    have hfOne : ContDiff ℝ 1 f := hSucc.of_le (le_add_of_nonneg_left (zero_le : (0 : ℕ∞ω) ≤ n))
    have hD := fun x => hasDerivAt_weightedAverage hw hfOne c x
    have hEq : deriv (weightedAverage w f c) = weightedAverage (fun v => w v * v) (deriv f) c :=
      funext fun x => (hD x).deriv
    have hA : ContDiff ℝ ((n : ℕ∞ω) + 1) (weightedAverage w f c) :=
      contDiff_succ_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt,
        fun h => ((WithTop.natCast_ne_top n) h).elim, by rw [hEq]; exact ih (hw.mul continuous_id) hfDeriv⟩
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hA

/-- The stationary point admits the same `C⁴` signed chart as the rest of
the neck by the quadratic Taylor factor. -/
theorem contDiffAt_signedChart_at_minimum {δ center : ℝ} {X : ℝ → ℝ} (hδ : 2 < δ)
    (hX : ContDiff ℝ 6 X) (hMin : X center = 1) (hCritical : deriv X center = 0)
    (hCurv : 0 < deriv (deriv X) center) :
    ContDiffAt ℝ 4 (fun x => signedChart δ center (X x) x) center := by
  let R := weightedQuadraticFactor (deriv (deriv X)) center
  let B (x : ℝ) := Real.sqrt (R x) * (X x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)
  have hX₅ : ContDiff ℝ 5 (deriv X) := hX.deriv'
  have hX₄ : ContDiff ℝ 4 (deriv (deriv X)) := hX₅.deriv'
  have hR : ContDiff ℝ 4 R :=
    contDiff_weightedAverage 4 (continuous_const.sub continuous_id) hX₄ center
  have hR₀ : 0 < R center := by rw [show R center = _ from weightedQuadraticFactor_same _ _]; linarith
  have hB : ContDiffAt ℝ 4 B center := by
    unfold B
    apply (hR.contDiffAt.sqrt hR₀.ne').mul
    have hBase : 0 < X center + (2 * δ - 1) := by rw [hMin]; linarith
    have hX₄' : ContDiff ℝ 4 X := hX.of_le (by norm_num)
    exact (hX₄'.contDiffAt.add contDiffAt_const).rpow_const_of_ne hBase.ne'
  have hEq (x : ℝ) : signedChart δ center (X x) x = (x - center) * B x :=
    signedChart_eq_displacement_mul_sqrt (hX.of_le (by norm_num)) hMin hCritical x
  exact ((contDiffAt_id.sub contDiffAt_const).mul hB).congr_of_eventuallyEq
    (Eventually.of_forall hEq)

/-- Away from the minimum the square root is smooth with a fixed sign. -/
theorem contDiffAt_signedChart_of_one_lt {δ center y : ℝ} {n : ℕ∞ω} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiffAt ℝ n X y) (hne : y ≠ center) (hAbove : 1 < X y) :
    ContDiffAt ℝ n (fun x => signedChart δ center (X x) x) y := by
  have hBase : 0 < X y + (2 * δ - 1) := by linarith
  have hBranch : ContDiffAt ℝ n (fun x => heightCoordinate δ (X x)) y :=
    ((hX.sub contDiffAt_const).sqrt (sub_pos.mpr hAbove).ne').mul
      ((hX.add contDiffAt_const).rpow_const_of_ne hBase.ne')
  rcases lt_or_gt_of_ne hne with h | h
  · refine hBranch.neg.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ite_eq_left (show x < center from hx)
  · refine hBranch.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact ite_eq_right (show ¬ x < center from (show center < x from hx).not_gt)

/-- A continuous chart inverse agrees near each label with the local
`C^n` inverse including at the two endpoints of the closed chart range. -/
theorem contDiffOn_chartInverse {Λ Z : ℝ → ℝ} {K : Set ℝ} {n : ℕ∞ω}
    (hn : n ≠ 0) (hMaps : MapsTo Z (Λ '' K) K) (hRight : RightInvOn Z Λ (Λ '' K))
    (hZ : ContinuousOn Z (Λ '' K))
    (hF : ∀ x ∈ K, ContDiffAt ℝ n Λ x ∧ deriv Λ x ≠ 0) : ContDiffOn ℝ n Z (Λ '' K) := by
  intro y hy
  obtain ⟨hC, hNe⟩ := hF (Z y) (hMaps hy)
  have hD := ((hC.differentiableAt hn).hasDerivAt).hasFDerivAt_equiv hNe
  let W := hC.localInverse hD hn
  have hWC : ContDiffAt ℝ n W (Λ (Z y)) := hC.to_localInverse hD hn
  rw [hRight hy] at hWC
  have hNear := (hZ y hy).eventually (hC.hasStrictFDerivAt' hD hn).eventually_left_inverse
  have hEq : Z =ᶠ[𝓝[Λ '' K] y] W := by
    filter_upwards [hNear, self_mem_nhdsWithin] with z hz hJ
    change W (Λ (Z z)) = Z z at hz
    rw [hRight hJ] at hz
    exact hz.symm
  exact hWC.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEq hy

end DropFormation.Manuscript.AppF.Lemma06ChartLimit
