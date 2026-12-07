import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
The Bochner integral in the finite normal factor of a collar is a bounded
linear map on product (L^2). This lets the normal fundamental theorem
of calculus pass through the completed graph of first derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03FiberIntegral

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [IsFiniteMeasure ν]

omit [NormedSpace ℝ F] [SFinite μ] [IsFiniteMeasure ν] in
private theorem integrable_squares {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun p => ‖f p‖ ^ 2) (μ.prod ν) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

omit [NormedSpace ℝ F] in
private theorem ae_slice_memLp {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have hm := hf.aestronglyMeasurable
  filter_upwards [Measure.ae_ae_of_ae_prod hm.ae_eq_mk, (integrable_squares hf).prod_right_ae]
    with x hfm hfi
  have hStrong := hm.stronglyMeasurable_mk.comp_measurable (measurable_prodMk_left (x := x))
  have hEq : (fun y => f (x, y)) =ᵐ[ν] (fun y => hm.mk f (x, y)) := hfm
  exact (memLp_two_iff_integrable_sq_norm (hStrong.aestronglyMeasurable.congr hEq.symm)).2 hfi

private theorem sq_integral_le {f : Y → F} (hf : MemLp f 2 ν) :
    ‖∫ y, f y ∂ν‖ ^ 2 ≤ ν.real univ * ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have hOne : MemLp (fun _ : Y => (1 : ℝ)) (ENNReal.ofReal 2) ν := memLp_const _
  have hf' : MemLp (fun y => ‖f y‖) (ENNReal.ofReal 2) ν := by
    simpa using hf.norm
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.HolderConjugate.two_two) (ae_of_all ν fun y => norm_nonneg (f y))
    (ae_of_all ν fun _ => zero_le_one) hf' hOne
  have hb : ‖∫ y, f y ∂ν‖ ≤ Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂ν) * Real.sqrt (ν.real univ) := by
    apply (norm_integral_le_integral_norm f).trans
    simpa [Real.rpow_two, Real.sqrt_eq_rpow, div_eq_mul_inv] using hCauchy
  calc
    _ ≤ (Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂ν) * Real.sqrt (ν.real univ)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (measureReal_nonneg : 0 ≤ ν.real univ), mul_comm]

theorem memLp_fiberIntegral {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x, y) ∂ν) 2 μ := by
  have hm := hf.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hR := ((integrable_squares hf).integral_prod_left).const_mul (ν.real univ)
  apply hR.mono (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_slice_memLp hf] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_integral_le hx).trans (le_abs_self _)

omit [NormedSpace ℝ F] in
private theorem norm_toLp_two {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {f : Z → F} (hf : MemLp f 2 ρ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂ρ) := by
  rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem norm_fiberIntegral_le (f : Lp F 2 (μ.prod ν)) :
    ‖(memLp_fiberIntegral (Lp.memLp f)).toLp _‖ ≤ Real.sqrt (ν.real univ) * ‖f‖ := by
  have hf := Lp.memLp f
  have hi := memLp_fiberIntegral hf
  have hR := ((integrable_squares hf).integral_prod_left).const_mul (ν.real univ)
  have hsq : (∫ x, ‖∫ y, f (x, y) ∂ν‖ ^ 2 ∂μ) ≤
      ν.real univ * (∫ p, ‖f p‖ ^ 2 ∂μ.prod ν) := by
    rw [integral_prod _ (integrable_squares hf), ← integral_const_mul]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).1 hi) hR ?_
    exact (ae_slice_memLp hf).mono fun _ hx => sq_integral_le hx
  have hnorm : ‖f‖ = Real.sqrt (∫ p, ‖f p‖ ^ 2 ∂μ.prod ν) := by
    calc
      ‖f‖ = ‖hf.toLp f‖ := congrArg norm (Lp.toLp_coeFn f hf).symm
      _ = _ := norm_toLp_two hf
  rw [norm_toLp_two, hnorm, ← Real.sqrt_mul measureReal_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Bochner integration in the finite normal factor. -/
noncomputable def fiberIntegral : Lp F 2 (μ.prod ν) →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_fiberIntegral (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp (f + g))),
          MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp f)),
          MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp g)),
          Lp.coeFn_add ((memLp_fiberIntegral (Lp.memLp f)).toLp _)
            ((memLp_fiberIntegral (Lp.memLp g)).toLp _),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g),
          ae_slice_memLp (Lp.memLp f), ae_slice_memLp (Lp.memLp g)]
          with x hsum hf hg hsum' hx hfx hgx
        rw [hsum, hsum', Pi.add_apply, hf, hg, integral_congr_ae hx]
        simp only [Pi.add_apply]
        exact integral_add (hfx.integrable (by norm_num)) (hgx.integrable (by norm_num))
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp (c • f))),
          MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp f)),
          Lp.coeFn_smul c ((memLp_fiberIntegral (Lp.memLp f)).toLp _),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with x hcf hf hcf' hx
        rw [RingHom.id_apply, hcf, hcf', Pi.smul_apply, hf, integral_congr_ae hx]
        exact integral_smul c (fun y => f (x, y)) }
    (Real.sqrt (ν.real univ)) norm_fiberIntegral_le

/-- The operator norm is controlled by the mass of the normal fiber. -/
theorem norm_fiberIntegralCLM_le :
    ‖fiberIntegral (F := F) (μ := μ) (ν := ν)‖ ≤ Real.sqrt (ν.real univ) := by
  unfold fiberIntegral
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) norm_fiberIntegral_le

theorem fiberIntegral_ae (f : Lp F 2 (μ.prod ν)) :
    fiberIntegral f =ᵐ[μ] fun x => ∫ y, f (x, y) ∂ν :=
  MemLp.coeFn_toLp (memLp_fiberIntegral (Lp.memLp f))

theorem fiberIntegral_toLp_ae {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    fiberIntegral (hf.toLp f) =ᵐ[μ] fun x => ∫ y, f (x, y) ∂ν :=
  (fiberIntegral_ae (hf.toLp f)).trans
    ((Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp hf)).mono fun _ h => integral_congr_ae h)

end DropFormation.Manuscript.AppA.Lemma03FiberIntegral
