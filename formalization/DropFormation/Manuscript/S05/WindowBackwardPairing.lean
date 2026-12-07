import DropFormation.Manuscript.S05.WindowBackwardTime
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The moving backward test in the cutoff equation

The compact support of the cutoff state permits differentiation of the
spatial pairing. The two adjoint cylinder terms cancel, leaving the
actual whole-line forcing paired with the backward test.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardPairing

open Filter MeasureTheory Set
open scoped Interval NNReal Topology
open WindowBackwardTime

/-- The bilinear distribution pairing at one time. -/
noncomputable def spatialPairing (z χ : ℝ → ℂ) : ℂ := ∫ x, z x * χ x

/-- Time-Lipschitz estimates for the two factors give a time-Lipschitz
estimate for their pointwise pairing integrand. -/
theorem lipschitzOnWith_pairing_product {z χ : ℝ → ℂ} {J : Set ℝ} {A B C D : ℝ≥0}
    (hz : LipschitzOnWith A z J) (hχ : LipschitzOnWith B χ J)
    (hzBound : ∀ r ∈ J, ‖z r‖ ≤ (C : ℝ)) (hχBound : ∀ r ∈ J, ‖χ r‖ ≤ (D : ℝ)) :
    LipschitzOnWith (A * D + B * C) (fun r => z r * χ r) J := by
  rw [lipschitzOnWith_iff_norm_sub_le] at hz hχ ⊢
  intro r hr q hq
  calc
    _ = ‖(z r - z q) * χ r + z q * (χ r - χ q)‖ := by congr 1; ring
    _ ≤ ‖(z r - z q) * χ r‖ + ‖z q * (χ r - χ q)‖ := norm_add_le _ _
    _ ≤ ((A : ℝ) * ‖r - q‖) * D + (C : ℝ) * ((B : ℝ) * ‖r - q‖) := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hz hr hq) (hχBound r hr) (norm_nonneg _) (by positivity))
        (mul_le_mul (hzBound q hq) (hχ hr hq) (norm_nonneg _) C.coe_nonneg)
    _ = _ := by push_cast; ring

/-- Uniform time-Lipschitz control of the integrand on the fixed compact
support gives absolute continuity of the spatial pairing. -/
theorem absolutelyContinuous_spatialPairing {z χ : ℝ → ℝ → ℂ} {a s t : ℝ} {L : ℝ≥0}
    (hSupport : ∀ r ∈ uIcc s t, ∀ x ∉ Icc (-a) a, z r x = 0)
    (hInt : ∀ r ∈ uIcc s t, Integrable (fun x => z r x * χ r x))
    (hLip : ∀ x ∈ Icc (-a) a, LipschitzOnWith L (fun r => z r x * χ r x) (uIcc s t)) :
    AbsolutelyContinuousOnInterval (fun r => spatialPairing (z r) (χ r)) s t := by
  let S := Icc (-a) a
  let μ := volume.restrict S
  let W : ℝ≥0 := (μ.real univ).toNNReal
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have hW : (W : ℝ) = μ.real univ := Real.coe_toNNReal _ (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)
  have hPair (r : ℝ) (hr : r ∈ uIcc s t) :
      (∫ x, z r x * χ r x ∂μ) = spatialPairing (z r) (χ r) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hSupport r hr x hx, zero_mul]
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L * W)
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro r hr q hq
  rw [← hPair r hr, ← hPair q hq, ← integral_sub (hInt r hr).integrableOn (hInt q hq).integrableOn]
  have hB : ∀ᵐ x ∂μ, ‖z r x * χ r x - z q x * χ q x‖ ≤ (L : ℝ) * ‖r - q‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact lipschitzOnWith_iff_norm_sub_le.mp (hLip x hx) hr hq
  refine (norm_integral_le_of_norm_le_const hB).trans_eq ?_
  rw [NNReal.coe_mul, hW]
  ring

/-- A uniform bound on the spatial integral of the backward test is
enough for the bounded forcing to be integrable in the time pairing. -/
theorem intervalIntegrable_forcing_pairing {F χ : ℝ → ℝ → ℂ} {s t H L : ℝ}
    (hst : s ≤ t) (hH : 0 ≤ H)
    (hF : Measurable (Function.uncurry F)) (hχ : Measurable (Function.uncurry χ))
    (hForceBound : ∀ r ∈ Icc s t, ∀ x, ‖F r x‖ ≤ H)
    (hTest : ∀ r ∈ Icc s t, Integrable (χ r) ∧ (∫ x, ‖χ r x‖) ≤ L) :
    IntervalIntegrable (fun r => spatialPairing (F r) (χ r)) volume s t := by
  have hMeas : Measurable (fun r => spatialPairing (F r) (χ r)) :=
    (hF.mul hχ).stronglyMeasurable.integral_prod_right'.measurable
  have hConst : Integrable (fun _ : ℝ => H * L) (volume.restrict (Ioc s t)) := integrable_const _
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 (hConst.mono' hMeas.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr' : r ∈ Icc s t := Ioc_subset_Icc_self hr
  have hL1 := (hTest r hr').1
  have hFm := hF.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => (r, x)))
  have hBound (x : ℝ) : ‖F r x * χ r x‖ ≤ H * ‖χ r x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hForceBound r hr' x) (norm_nonneg _)
  have hMul : Integrable (fun x => F r x * χ r x) :=
    (hL1.norm.const_mul H).mono' (hFm.aestronglyMeasurable.mul hL1.aestronglyMeasurable)
      (Eventually.of_forall hBound)
  calc
    ‖spatialPairing (F r) (χ r)‖ ≤ ∫ x, ‖F r x * χ r x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, H * ‖χ r x‖ := integral_mono hMul.norm (hL1.norm.const_mul H) hBound
    _ ≤ H * L := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hTest r hr').2 hH

/-- Compact support controls the derivative of a moving spatial pairing
from the pointwise product rule and a common local time-Lipschitz bound. -/
theorem hasDerivAt_spatialPairing {z χ : ℝ → ℝ → ℂ} {dz dχ : ℝ → ℂ} {t a : ℝ}
    {J : Set ℝ} {L : ℝ≥0} (hJ : J ∈ 𝓝 t)
    (hSupport : ∀ r x, x ∉ Icc (-a) a → z r x = 0)
    (hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => z r x * χ r x) volume)
    (hInt : Integrable (fun x => z t x * χ t x))
    (hDerivMeas : AEStronglyMeasurable (fun x => dz x * χ t x + z t x * dχ x) volume)
    (hLip : ∀ x ∈ Icc (-a) a, LipschitzOnWith L (fun r => z r x * χ r x) J)
    (hDz : ∀ x, HasDerivAt (fun r => z r x) (dz x) t)
    (hDχ : ∀ᵐ x ∂volume, HasDerivAt (fun r => χ r x) (dχ x) t) :
    HasDerivAt (fun r => spatialPairing (z r) (χ r))
      (∫ x, dz x * χ t x + z t x * dχ x) t := by
  let S := Icc (-a) a
  let μ := volume.restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have hMeas' : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => z r x * χ r x) μ :=
    hMeas.mono fun _ hr => hr.mono_measure Measure.restrict_le_self
  have hLip' : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (L : ℝ)) (fun r => z r x * χ r x) J := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa only [Real.nnabs_coe] using hLip x hx
  obtain ⟨_, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (bound := fun _ => (L : ℝ)) hJ hMeas' (hInt.mono_measure Measure.restrict_le_self)
    (hDerivMeas.mono_measure Measure.restrict_le_self) hLip' (integrable_const _)
    ((ae_restrict_of_ae hDχ).mono fun x hx => (hDz x).fun_mul hx)
  have hValue (r : ℝ) : (∫ x, z r x * χ r x ∂μ) = spatialPairing (z r) (χ r) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hSupport r x hx, zero_mul]
  have hJet : (∫ x, dz x * χ t x + z t x * dχ x ∂μ) =
      ∫ x, dz x * χ t x + z t x * dχ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hPath : (fun r => z r x) = fun _ : ℝ => (0 : ℂ) := funext fun r => hSupport r x hx
    have hZero : dz x = 0 := (hDz x).unique (by rw [hPath]; exact hasDerivAt_const t (0 : ℂ))
    simp only [hZero, hSupport t x hx, zero_mul, add_zero]
  rwa [show (fun r => ∫ x, z r x * χ r x ∂μ) = fun r => spatialPairing (z r) (χ r) from funext hValue,
    hJet] at hD

/-- Cancellation of the forward and adjoint cylinder terms in the exact
backward pairing. The test is allowed to vary throughout the time interval. -/
theorem integral_eq_of_backwardPairing {z χ F A U : ℝ → ℝ → ℂ} {s t : ℝ}
    (hAC : AbsolutelyContinuousOnInterval (fun r => spatialPairing (z r) (χ r)) s t)
    (hForce : IntervalIntegrable (fun r => spatialPairing (F r) (χ r)) volume s t)
    (hDeriv : ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt (fun q => spatialPairing (z q) (χ q))
        (∫ x, (A r x + F r x) * χ r x + z r x * (-U r x)) r)
    (hInt : ∀ᵐ r ∂volume.restrict (uIcc s t),
      Integrable (fun x => A r x * χ r x) ∧ Integrable (fun x => F r x * χ r x) ∧
        Integrable (fun x => z r x * U r x))
    (hAdjoint : ∀ᵐ r ∂volume.restrict (uIcc s t), spatialPairing (A r) (χ r) = spatialPairing (z r) (U r)) :
    spatialPairing (z t) (χ t) = spatialPairing (z s) (χ s) +
      ∫ r in s..t, spatialPairing (F r) (χ r) := by
  have hDiff : ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt (fun q => spatialPairing (z q) (χ q)) (spatialPairing (F r) (χ r)) r := by
    filter_upwards [hDeriv, hInt, hAdjoint] with r hr hI hAdj
    have hNeg : Integrable (fun x => -(z r x * U r x)) := hI.2.2.neg
    apply hr.congr_deriv
    simp_rw [add_mul, mul_neg]
    calc
      _ = (∫ x, A r x * χ r x + F r x * χ r x) + ∫ x, -(z r x * U r x) :=
        integral_add (hI.1.add hI.2.1) hNeg
      _ = spatialPairing (A r) (χ r) + spatialPairing (F r) (χ r) - spatialPairing (z r) (U r) := by
        rw [integral_add hI.1 hI.2.1, integral_neg]
        rfl
      _ = _ := by rw [hAdj, add_sub_cancel_left]
  rw [integral_eq_sub_of_ae_hasDerivAt hAC hForce hDiff]
  abel

end DropFormation.Manuscript.S05.WindowBackwardPairing
