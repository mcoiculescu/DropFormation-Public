import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The flat-collar calculation in the proof of Lemma A.3. The functions are
already cut off at the inner edge of the collar. No change of chart or
extension to weak Sobolev data is involved in these lemmas.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma03FlatTrace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Apply the fundamental theorem of calculus along one normal fibre. -/
theorem fibre_trace_bound {v d : ℝ → F} {L : ℝ} (hL : 0 ≤ L)
    (hEnd : v L = 0)
    (hv : ∀ s ∈ Icc 0 L, HasDerivAt v (d s) s)
    (hd : ContinuousOn d (Icc 0 L)) :
    ‖v 0‖ ^ 2 ≤ 2 * ∫ s in 0..L, ‖v s‖ * ‖d s‖ := by
  have hvCont : ContinuousOn v (Icc 0 L) := fun s hs =>
    (hv s hs).continuousAt.continuousWithinAt
  have hInner : ContinuousOn (fun s => 2 * ⟪v s, d s⟫_ℝ) (Icc 0 L) :=
    continuousOn_const.mul (hvCont.inner hd)
  have hProduct : ContinuousOn (fun s => 2 * (‖v s‖ * ‖d s‖)) (Icc 0 L) :=
    continuousOn_const.mul (hvCont.norm.mul hd.norm)
  have hFTC : (∫ s in 0..L, 2 * ⟪v s, d s⟫_ℝ) = ‖v L‖ ^ 2 - ‖v 0‖ ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hInner.intervalIntegrable_of_Icc hL)
    intro s hs
    rw [uIcc_of_le hL] at hs
    exact (hv s hs).norm_sq
  have hOrder : (∫ s in 0..L, -(2 * ⟪v s, d s⟫_ℝ)) ≤
      ∫ s in 0..L, 2 * (‖v s‖ * ‖d s‖) := by
    apply intervalIntegral.integral_mono hL
      (hInner.intervalIntegrable_of_Icc hL).neg (hProduct.intervalIntegrable_of_Icc hL)
    intro s
    have hCS : -⟪v s, d s⟫_ℝ ≤ ‖v s‖ * ‖d s‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    change -(2 * ⟪v s, d s⟫_ℝ) ≤ 2 * (‖v s‖ * ‖d s‖)
    linarith only [hCS]
  rw [intervalIntegral.integral_neg, hFTC, hEnd, intervalIntegral.integral_const_mul] at hOrder
  simpa using hOrder

variable {X : Type*} [MeasurableSpace X]

/-- Smooth normal slices with square-integrable field and normal derivative
    have a square-integrable trace on the flat boundary. The integrals on the
    right are over the product of the base with the finite normal interval. -/
theorem flat_collar_trace (μ : Measure X) [SFinite μ] (L : ℝ) (hL : 0 ≤ L)
    (v d : X × ℝ → F)
    (hv : MemLp v 2 (μ.prod (volume.restrict (Ioc 0 L))))
    (hd : MemLp d 2 (μ.prod (volume.restrict (Ioc 0 L))))
    (hMeas : AEStronglyMeasurable (fun x => v (x, 0)) μ)
    (hEnd : ∀ x, v (x, L) = 0)
    (hDeriv : ∀ x s, s ∈ Icc 0 L → HasDerivAt (fun z => v (x, z)) (d (x, s)) s)
    (hCont : ∀ x, ContinuousOn (fun s => d (x, s)) (Icc 0 L)) :
    MemLp (fun x => v (x, 0)) 2 μ ∧
      (∫ x, ‖v (x, 0)‖ ^ 2 ∂μ) ≤
        2 * Real.sqrt (∫ y, ‖v y‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) *
          Real.sqrt (∫ y, ‖d y‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 L)
  let g : X × ℝ → ℝ := fun y => ‖v y‖ * ‖d y‖
  let G : X → ℝ := fun x => ∫ s, g (x, s) ∂ν
  have hg : Integrable g (μ.prod ν) := hv.norm.integrable_mul hd.norm
  have hG : Integrable G μ := hg.integral_prod_left
  have hPoint (x : X) : ‖v (x, 0)‖ ^ 2 ≤ 2 * G x := by
    simpa only [G, g, ν, intervalIntegral.integral_of_le hL] using
      fibre_trace_bound hL (hEnd x) (hDeriv x) (hCont x)
  have hSq : Integrable (fun x => ‖v (x, 0)‖ ^ 2) μ := by
    have hSqMeas : AEStronglyMeasurable (fun x => ‖v (x, 0)‖ ^ 2) μ := by
      simpa only [pow_two, Pi.mul_def] using hMeas.norm.mul hMeas.norm
    exact (hG.const_mul 2).mono_nonneg hSqMeas
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hPoint)
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).2 hSq, ?_⟩
  have hInt : (∫ x, ‖v (x, 0)‖ ^ 2 ∂μ) ≤ 2 * ∫ y, g y ∂μ.prod ν := by
    calc
      _ ≤ ∫ x, 2 * G x ∂μ := integral_mono hSq (hG.const_mul 2) hPoint
      _ = _ := by rw [integral_const_mul, integral_prod g hg]
  have hv' : MemLp v (ENNReal.ofReal 2) (μ.prod ν) := by simpa using hv
  have hd' : MemLp d (ENNReal.ofReal 2) (μ.prod ν) := by simpa using hd
  have hCS : (∫ y, g y ∂μ.prod ν) ≤
      Real.sqrt (∫ y, ‖v y‖ ^ 2 ∂μ.prod ν) * Real.sqrt (∫ y, ‖d y‖ ^ 2 ∂μ.prod ν) := by
    simpa only [g, Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hv' hd'
  simpa only [mul_assoc] using hInt.trans (mul_le_mul_of_nonneg_left hCS (by norm_num))

/-- In particular the flat estimate applies to compactly supported
    continuous fields and continuous normal derivatives. Taking the base
    to be the Euclidean tangent plane with its volume gives the
    flat half-space calculation on a finite collar. -/
theorem compact_support_flat_collar_trace [TopologicalSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (L : ℝ) (hL : 0 ≤ L) (v d : X × ℝ → F)
    (hv : Continuous v) (hd : Continuous d)
    (hvs : HasCompactSupport v) (hds : HasCompactSupport d)
    (hEnd : ∀ x, v (x, L) = 0)
    (hDeriv : ∀ x s, s ∈ Icc 0 L → HasDerivAt (fun z => v (x, z)) (d (x, s)) s) :
    MemLp (fun x => v (x, 0)) 2 μ ∧
      (∫ x, ‖v (x, 0)‖ ^ 2 ∂μ) ≤
        2 * Real.sqrt (∫ y, ‖v y‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) *
          Real.sqrt (∫ y, ‖d y‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) := by
  have hMeas : AEStronglyMeasurable (fun x => v (x, 0)) μ :=
    (hv.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hCont (x : X) : ContinuousOn (fun s => d (x, s)) (Icc 0 L) :=
    (hd.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact flat_collar_trace μ L hL v d (hv.memLp_of_hasCompactSupport hvs)
    (hd.memLp_of_hasCompactSupport hds) hMeas hEnd hDeriv hCont

end DropFormation.Manuscript.AppA.Lemma03FlatTrace
