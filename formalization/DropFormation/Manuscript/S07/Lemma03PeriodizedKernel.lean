import DropFormation.Manuscript.S07.Lemma03Kernel
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodizing the kernels in Lemma 7.3

The inverse Fourier kernel on the line is periodized without increasing
its L¹ norm. The circle uses probability Haar measure, so the periodized
kernel contains a factor of the period. Its Fourier coefficients are the
samples of the real-line symbol at integer frequencies divided by the period.
-/

open MeasureTheory Set ContinuousMap TopologicalSpace Filter
open scoped FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03PeriodizedKernel

private noncomputable def asContinuousMap (f : SchwartzMap ℝ ℂ) : C(ℝ, ℂ) :=
  ⟨f, f.continuous⟩

private theorem summable_schwartz_translates (f : SchwartzMap ℝ ℂ) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖((asContinuousMap f).comp (ContinuousMap.addRight n)).restrict K‖ := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((isBigO_norm_restrict_cocompact (asContinuousMap f) (by norm_num : (0 : ℝ) < 2)
      (by simpa only [Real.norm_eq_abs, asContinuousMap, ContinuousMap.coe_mk] using
        f.isBigO_cocompact_rpow (-2)) K).comp_tendsto
      Int.tendsto_coe_cofinite)

private noncomputable def unitPeriodization {E : Type*} [NormedAddCommGroup E]
    (f : C(ℝ, E)) : C(UnitAddCircle, E) :=
  ⟨(f.periodic_tsum_comp_add_zsmul 1).lift,
    continuous_coinduced_dom.mpr (map_continuous _)⟩

private theorem unitPeriodization_apply {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : C(ℝ, E))
    (hf : ∀ K : Compacts ℝ, Summable fun n : ℤ =>
      ‖(f.comp (ContinuousMap.addRight n)).restrict K‖) (x : ℝ) :
    unitPeriodization f (x : UnitAddCircle) = ∑' n : ℤ, f (x + n) := by
  simp only [unitPeriodization, ContinuousMap.coe_mk, Function.Periodic.lift_coe, zsmul_one]
  simp_rw [← ContinuousMap.tsum_apply (summable_of_locally_summable_norm hf),
    ContinuousMap.comp_apply, ContinuousMap.coe_addRight]

private theorem unitPeriodization_L1_le (f : SchwartzMap ℝ ℂ) :
    (∫ x : UnitAddCircle, ‖unitPeriodization (asContinuousMap f) x‖ ∂AddCircle.haarAddCircle) ≤
      ∫ x : ℝ, ‖f x‖ := by
  let g : C(ℝ, ℝ) := ⟨fun x => ‖f x‖, f.continuous.norm⟩
  have hg (K : Compacts ℝ) : Summable fun n : ℤ =>
      ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ := by
    have h (n : ℤ) : ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ =
        ‖((asContinuousMap f).comp (ContinuousMap.addRight n)).restrict K‖ := by
      simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.restrict_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_addRight, asContinuousMap,
        g, ContinuousMap.coe_mk, norm_norm]
    simpa only [h] using summable_schwartz_translates f K
  have hpoint (x : ℝ) : ‖unitPeriodization (asContinuousMap f) (x : UnitAddCircle)‖ ≤
      unitPeriodization g (x : UnitAddCircle) := by
    have hs : Summable fun n : ℤ => ‖f (x + n)‖ := by
      let K : Compacts ℝ := ⟨{x}, isCompact_singleton⟩
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_schwartz_translates f K)
      let y : K := ⟨x, mem_singleton x⟩
      exact ContinuousMap.norm_coe_le_norm
        (((asContinuousMap f).comp (ContinuousMap.addRight (n : ℝ))).restrict K) y
    rw [unitPeriodization_apply (asContinuousMap f) (summable_schwartz_translates f),
      unitPeriodization_apply g hg]
    exact norm_tsum_le_tsum_norm hs
  have hc : Continuous (fun x : ℝ => ‖unitPeriodization (asContinuousMap f) (x : UnitAddCircle)‖) :=
    ((unitPeriodization (asContinuousMap f)).continuous.comp
      (AddCircle.continuous_mk' 1)).norm
  have hd : Continuous (fun x : ℝ => unitPeriodization g (x : UnitAddCircle)) :=
    (unitPeriodization g).continuous.comp (AddCircle.continuous_mk' 1)
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 0 (fun x => ‖unitPeriodization (asContinuousMap f) x‖),
    zero_add]
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, unitPeriodization g (x : UnitAddCircle) :=
      intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (fun x _ => hpoint x)
    _ = ∑' n : ℤ, ∫ x in (0 : ℝ)..1, ‖f (x + n)‖ := by
      simp_rw [unitPeriodization_apply g hg, g, ContinuousMap.coe_mk]
      symm
      exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (hg _)
    _ = _ := f.integrable.norm.hasSum_intervalIntegral_comp_add_int.tsum_eq

private noncomputable def rescaledSchwartz (L : ℝ) [Fact (0 < L)]
    (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (L : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L (Fact.out : 0 < L).ne'))) f

private theorem rescaledSchwartz_apply (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    rescaledSchwartz L f x = L • f (x * L) := by
  simp [rescaledSchwartz, Complex.real_smul]

private noncomputable def toUnitCircle (L : ℝ) [Fact (0 < L)] : AddCircle L ≃ₜ UnitAddCircle :=
  AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero

private theorem toUnitCircle_apply_coe (L : ℝ) [Fact (0 < L)] (x : ℝ) :
    toUnitCircle L (x : AddCircle L) = ((x * L⁻¹ : ℝ) : UnitAddCircle) := by
  simp [toUnitCircle]

/-- The periodization for convolution against probability Haar measure. -/
noncomputable def periodizedKernel (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) :
    C(AddCircle L, ℂ) :=
  (unitPeriodization (asContinuousMap (rescaledSchwartz L f))).comp
    ⟨toUnitCircle L, (toUnitCircle L).continuous⟩

/-- The kernel is the sum of its translates with the Haar normalization factor. -/
theorem periodizedKernel_apply (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    periodizedKernel L f (x : AddCircle L) = ∑' n : ℤ, L • f (x + (n : ℝ) * L) := by
  have hL : 0 < L := Fact.out
  change unitPeriodization (asContinuousMap (rescaledSchwartz L f))
    (toUnitCircle L (x : AddCircle L)) = _
  rw [toUnitCircle_apply_coe,
    unitPeriodization_apply _ (summable_schwartz_translates _)]
  simp only [asContinuousMap, ContinuousMap.coe_mk, rescaledSchwartz_apply,
    add_mul, mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]

private theorem integral_toUnitCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) [Fact (0 < L)] (g : UnitAddCircle → E) :
    (∫ x : AddCircle L, g (toUnitCircle L x) ∂AddCircle.haarAddCircle) =
      ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle := by
  have hL : 0 < L := Fact.out
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage L 0 (fun x => g (toUnitCircle L x)),
    ← AddCircle.intervalIntegral_preimage 1 0 g]
  simp only [zero_add, toUnitCircle_apply_coe]
  rw [intervalIntegral.integral_comp_mul_right (fun x : ℝ => g (x : UnitAddCircle))
    (inv_ne_zero hL.ne')]
  simp [hL.ne', smul_smul]

/-- Periodization preserves the bound on the L¹ norm of the kernel. -/
theorem periodizedKernel_L1_le (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) :
    (∫ x : AddCircle L, ‖periodizedKernel L f x‖ ∂AddCircle.haarAddCircle) ≤ ∫ x : ℝ, ‖f x‖ := by
  have hL : 0 < L := Fact.out
  change (∫ x : AddCircle L, ‖unitPeriodization (asContinuousMap (rescaledSchwartz L f))
    (toUnitCircle L x)‖ ∂AddCircle.haarAddCircle) ≤ _
  rw [integral_toUnitCircle L (fun y => ‖unitPeriodization (asContinuousMap (rescaledSchwartz L f)) y‖)]
  calc
    _ ≤ ∫ x : ℝ, ‖rescaledSchwartz L f x‖ := unitPeriodization_L1_le _
    _ = _ := by
      simp_rw [rescaledSchwartz_apply, norm_smul, Real.norm_of_nonneg hL.le,
        integral_const_mul, Measure.integral_comp_mul_right (fun x : ℝ => ‖f x‖) L]
      simp [abs_of_pos (inv_pos.mpr hL), hL.ne']

private theorem fourier_toUnitCircle (L : ℝ) [Fact (0 < L)] (n : ℤ) (x : AddCircle L) :
    fourier n x = fourier n (toUnitCircle L x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [toUnitCircle_apply_coe, fourier_coe_apply, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  ring

private theorem fourier_rescaledSchwartz (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) (n : ℝ) :
    (𝓕 (rescaledSchwartz L f)) n = (𝓕 f) (n / L) := by
  have hL : 0 < L := Fact.out
  let g : ℝ → ℂ := fun x => Complex.exp ((-2 * Real.pi * x * (n / L) : ℝ) * Complex.I) • f x
  have hphase (x : ℝ) :
      (Complex.exp ((-2 * Real.pi * x * n : ℝ) * Complex.I) • rescaledSchwartz L f x) =
        L • g (x * L) := by
    have harg : -2 * Real.pi * (x * L) * (n / L) = -2 * Real.pi * x * n := by
      field_simp [hL.ne']
    rw [rescaledSchwartz_apply, smul_comm]
    simp only [g, harg]
  simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, hphase]
  change (∫ x : ℝ, L • g (x * L)) = ∫ x, g x
  rw [integral_smul, Measure.integral_comp_mul_right g L,
    abs_of_pos (inv_pos.mpr hL), smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

/-- Under normalized Haar measure the coefficient is the real-line sample at `n/L`. -/
theorem fourierCoeff_periodizedKernel (L : ℝ) [Fact (0 < L)] (f : SchwartzMap ℝ ℂ) (n : ℤ) :
    fourierCoeff (periodizedKernel L f) n = (𝓕 f) ((n : ℝ) / L) := by
  let Q := asContinuousMap (rescaledSchwartz L f)
  have h : fourierCoeff (periodizedKernel L f) n = fourierCoeff (unitPeriodization Q) n := by
    simp only [fourierCoeff, periodizedKernel, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, fourier_toUnitCircle L (-n)]
    exact integral_toUnitCircle L (fun y => fourier (-n) y • unitPeriodization Q y)
  rw [h]
  change fourierCoeff ((Q.periodic_tsum_comp_add_zsmul 1).lift) n = (𝓕 f) ((n : ℝ) / L)
  rw [Real.fourierCoeff_tsum_comp_add (summable_schwartz_translates (rescaledSchwartz L f)) n]
  exact fourier_rescaledSchwartz L f n

/-- Sampling the line symbol after taking the inverse Fourier transform. -/
theorem fourierCoeff_periodizedInverse (L : ℝ) [Fact (0 < L)] (m : SchwartzMap ℝ ℂ) (n : ℤ) :
    fourierCoeff (periodizedKernel L (𝓕⁻ m)) n = m ((n : ℝ) / L) := by
  rw [fourierCoeff_periodizedKernel, FourierTransform.fourier_fourierInv_eq]

/-- The H¹ estimate on the symbol also bounds the periodic multiplier kernel. -/
theorem periodizedInverse_L1_le_H1 (L : ℝ) [Fact (0 < L)] (m : SchwartzMap ℝ ℂ) :
    (∫ x : AddCircle L, ‖periodizedKernel L (𝓕⁻ m) x‖ ∂AddCircle.haarAddCircle) ≤
      Real.sqrt Real.pi *
        Real.sqrt (‖m.toLp 2‖ ^ 2 +
          (‖(SchwartzMap.derivCLM ℂ ℂ m).toLp 2‖ / (2 * Real.pi)) ^ 2) := by
  refine (periodizedKernel_L1_le L (𝓕⁻ m)).trans ?_
  rw [← SchwartzMap.norm_toLp_one]
  exact Lemma03Kernel.inverse_fourier_L1_le_H1 m

end DropFormation.Manuscript.S07.Lemma03PeriodizedKernel
