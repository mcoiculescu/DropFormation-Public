import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The dilation associated to measurable strain in Lemma C.5

On the backward unit interval, the strain primitive controls a positive
dilation with uniform bounds. Its almost-everywhere derivative gives the
coefficient used in the transport cancellation.
-/

namespace DropFormation.Manuscript.AppC.Lemma05Dilation

open Filter MeasureTheory Set

noncomputable section

/-- The dilation is normalized to one at the terminal time zero. -/
def dilation (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ r in 0..t, e r)

@[simp] theorem dilation_zero (e : ℝ → ℝ) : dilation e 0 = 1 := by
  simp [dilation]

theorem dilation_pos (e : ℝ → ℝ) (t : ℝ) : 0 < dilation e t :=
  Real.exp_pos _

/-- Measurable bounded strain is integrable on the backward unit interval. -/
theorem intervalIntegrable_strain {e : ℝ → ℝ} {K : ℝ} (he : Measurable e)
    (hBound : ∀ t ∈ Icc (-1 : ℝ) 0, |e t| ≤ K) :
    IntervalIntegrable e volume (-1) 0 := by
  have hOrder : (-1 : ℝ) ≤ 0 := neg_nonpos.mpr zero_le_one
  have hConst : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc (-1 : ℝ) 0)) :=
    ((continuous_const : Continuous (fun _ : ℝ => K)).intervalIntegrable (-1) 0).1
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hOrder).2 ?_
  refine hConst.mono' he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact hBound t (Ioc_subset_Icc_self ht)

/-- The integral of strain is bounded by its amplitude on the unit interval. -/
theorem dilation_bounds {e : ℝ → ℝ} {K t : ℝ}
    (hBound : ∀ r ∈ Icc (-1 : ℝ) 0, |e r| ≤ K) (ht : t ∈ Icc (-1 : ℝ) 0) :
    Real.exp (-K) ≤ dilation e t ∧ dilation e t ≤ Real.exp K := by
  have hK : 0 ≤ K := (abs_nonneg (e t)).trans (hBound t ht)
  have hTime : |t| ≤ 1 := by
    rw [abs_of_nonpos ht.2]
    simpa only [neg_neg] using neg_le_neg ht.1
  have hIntegral : |∫ r in 0..t, e r| ≤ K * |t| := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := e)
        (C := K) (fun r hr => by
          rw [Real.norm_eq_abs]
          have hr' : r ∈ uIcc 0 t := uIoc_subset_uIcc hr
          rw [uIcc_comm 0 t, uIcc_of_le ht.2] at hr'
          exact hBound r ⟨ht.1.trans hr'.1, hr'.2⟩))
  have hExp := abs_le.mp (hIntegral.trans (mul_le_of_le_one_right hK hTime))
  exact ⟨Real.exp_le_exp.mpr hExp.1, Real.exp_le_exp.mpr hExp.2⟩

theorem continuousOn_dilation {e : ℝ → ℝ}
    (he : IntervalIntegrable e volume (-1) 0) :
    ContinuousOn (dilation e) (Icc (-1 : ℝ) 0) := by
  have hOrder : (-1 : ℝ) ≤ 0 := neg_nonpos.mpr zero_le_one
  unfold dilation
  rw [← uIcc_of_le hOrder]
  exact Real.continuous_exp.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval' he right_mem_uIcc)

theorem aestronglyMeasurable_dilation {e : ℝ → ℝ}
    (he : IntervalIntegrable e volume (-1) 0) :
    AEStronglyMeasurable (dilation e) (volume.restrict (Icc (-1 : ℝ) 0)) :=
  (continuousOn_dilation he).aestronglyMeasurable measurableSet_Icc

/-- The strain is the logarithmic derivative of the dilation almost everywhere. -/
theorem ae_hasDerivAt_dilation {e : ℝ → ℝ}
    (he : IntervalIntegrable e volume (-1) 0) :
    ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 0)),
      HasDerivAt (dilation e) (e t * dilation e t) t := by
  have hOrder : (-1 : ℝ) ≤ 0 := neg_nonpos.mpr zero_le_one
  filter_upwards [ae_restrict_of_ae he.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Icc] with t hDeriv ht
  have ht' : t ∈ uIcc (-1 : ℝ) 0 := by
    simpa only [uIcc_of_le hOrder] using ht
  unfold dilation
  simpa only [mul_comm] using (hDeriv ht' 0 right_mem_uIcc).exp

/-- The moving dilation cancels the linear strain drift in the time derivative. -/
theorem hasDerivAt_dilation_cancels_strain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → E} {e : ℝ → ℝ} {t y : ℝ} {A : E} {D : (ℝ × ℝ) →L[ℝ] E}
    (hDilation : HasDerivAt (dilation e) (e t * dilation e t) t)
    (hu : HasFDerivAt u D (dilation e t * y, t))
    (hModel : D (0, 1) = A - (e t * (dilation e t * y)) • D (1, 0)) :
    HasDerivAt (fun s => u (dilation e s * y, s)) A t := by
  have hPath : HasDerivAt (fun s : ℝ => (dilation e s * y, s))
      (e t * dilation e t * y, 1) t :=
    HasDerivAt.prodMk (hDilation.mul_const y) (hasDerivAt_id t)
  refine (hu.comp_hasDerivAt_of_eq t hPath rfl).congr_deriv ?_
  let c := e t * (dilation e t * y)
  have hPoint : ((e t * dilation e t * y, 1) : ℝ × ℝ) = c • (1, 0) + (0, 1) := by
    ext <;> simp [c, mul_assoc]
  rw [hPoint, map_add, map_smul, hModel, ← add_sub_assoc, add_sub_cancel_left]

end

end DropFormation.Manuscript.AppC.Lemma05Dilation
