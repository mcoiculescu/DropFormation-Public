import DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
import DropFormation.Manuscript.AppA.Lemma01LateKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel

/-!
# Truncation of the segment operator in Lemma A.1

For positive lower truncation, the change of variables in the centre
variable gives a differentiable integral kernel. The derivative can be
passed under the integral, and the field is supported in the compact set
swept out by the segments.
-/

namespace DropFormation.Manuscript.AppA.Lemma01TruncatedKernel

open Filter Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01LateKernel (derivativeKernel)
open scoped Topology

noncomputable section

def parameterMeasure (S : Set ℝ) : Measure (ℝ × Cartesian) :=
  (volume.restrict S).prod volume

/-- The centre variable expressed in terms of the source and evaluation points. -/
def centreArgument (t : ℝ) (x y : Cartesian) : Cartesian :=
  t⁻¹ • (x - (1 - t) • y)

theorem segmentPoint_centreArgument {t : ℝ} (ht : t ≠ 0) (x y : Cartesian) :
    segmentPoint y (centreArgument t x y) t = x := by
  simp only [segmentPoint, centreArgument, smul_smul, mul_inv_cancel₀ ht, one_smul]
  abel

/-- Changing the centre variable to the evaluation point yields the
physical kernel and its factor $t^{-3}$. -/
theorem integral_kernel_mul_test (φ ψ : Cartesian → ℝ)
    {t : ℝ} (ht : 0 < t) (y : Cartesian) :
    (∫ x : Cartesian, (t ^ 3)⁻¹ * φ (centreArgument t x y) * ψ x) =
      ∫ z : Cartesian, φ z * ψ (segmentPoint y z t) := by
  let f := fun z : Cartesian ↦ φ z * ψ (segmentPoint y z t)
  have hPoint (x : Cartesian) : φ (centreArgument t x y) * ψ x =
      f (t⁻¹ • (x - (1 - t) • y)) := by
    change _ = φ (centreArgument t x y) * ψ (segmentPoint y (centreArgument t x y) t)
    rw [segmentPoint_centreArgument ht.ne']
  have hShift : (∫ x : Cartesian, f (t⁻¹ • (x - (1 - t) • y))) =
      ∫ x : Cartesian, f (t⁻¹ • x) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun x : Cartesian ↦ f (t⁻¹ • x)) (-((1 - t) • y)) (μ := volume))
  simp_rw [mul_assoc, hPoint]
  rw [integral_const_mul, hShift,
    Measure.integral_comp_inv_smul_of_nonneg volume f (R := t) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change (t ^ 3)⁻¹ * (t ^ 3 * ∫ z : Cartesian, f z) = ∫ z : Cartesian, f z
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

/-- A scalar product term from the (z)-first segment formula. -/
def truncatedComponent (S : Set ℝ) (g φ : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  ∫ p, (g p.2 * (p.1 ^ 3)⁻¹) * φ (centreArgument p.1 x p.2) ∂parameterMeasure S

/-- A differentiated scalar component with a positive lower truncation. -/
def truncatedDerivative (S : Set ℝ) (g ρ : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  ∫ p, g p.2 * derivativeKernel ρ p.1 x p.2 ∂parameterMeasure S

private def integrandDerivative (g φ : Cartesian → ℝ) (x : Cartesian)
    (p : ℝ × Cartesian) : Cartesian →L[ℝ] ℝ :=
  (g p.2 * (p.1 ^ 4)⁻¹) • fderiv ℝ φ (centreArgument p.1 x p.2)

private theorem ae_parameter_time {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ p ∂parameterMeasure S, p.1 ∈ S := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst hS)).2
  exact (ae_restrict_mem hS).mono fun _ ht ↦ Eventually.of_forall fun _ ↦ ht

private theorem integrable_parameter_source {S : Set ℝ}
    (hS : (volume : Measure ℝ) S < ⊤) {g : Cartesian → ℝ} (hg : Integrable g) :
    Integrable (fun p : ℝ × Cartesian ↦ g p.2) (parameterMeasure S) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  simpa only [parameterMeasure, one_mul] using
    (integrable_const (μ := (volume : Measure ℝ).restrict S) (1 : ℝ)).mul_prod hg

private theorem measurable_centreArgument (x : Cartesian) :
    Measurable (fun p : ℝ × Cartesian ↦ centreArgument p.1 x p.2) :=
  measurable_fst.inv.smul (measurable_const.sub ((measurable_const.sub measurable_fst).smul measurable_snd))

private theorem continuous_centreArgument (t : ℝ) (y : Cartesian) :
    Continuous (fun x : Cartesian ↦ centreArgument t x y) := by
  unfold centreArgument
  fun_prop

private theorem hasFDerivAt_integrand {g φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : Cartesian) (p : ℝ × Cartesian) (ht : 0 < p.1) :
    HasFDerivAt (fun x ↦ (g p.2 * (p.1 ^ 3)⁻¹) * φ (centreArgument p.1 x p.2))
      (integrandDerivative g φ x p) x := by
  have hArg : HasFDerivAt (fun x : Cartesian ↦ centreArgument p.1 x p.2)
      (p.1⁻¹ • ContinuousLinearMap.id ℝ Cartesian) x :=
    ((hasFDerivAt_id x).sub_const ((1 - p.1) • p.2)).const_smul p.1⁻¹
  have hComp := (hφ.differentiable one_ne_zero (centreArgument p.1 x p.2)).hasFDerivAt.comp x hArg
  have h := hComp.const_mul (g p.2 * (p.1 ^ 3)⁻¹)
  have hEq : (g p.2 * (p.1 ^ 3)⁻¹) • ((fderiv ℝ φ (centreArgument p.1 x p.2)).comp
        (p.1⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) = integrandDerivative g φ x p := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [integrandDerivative, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    field_simp [ht.ne']
  rw [hEq] at h
  exact h

private theorem norm_compact_bound {E : Type*} [NormedAddCommGroup E] {f : Cartesian → E}
    (hf : Continuous f) (hfK : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Cartesian, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hfK.norm
  exact ⟨C, (norm_nonneg (f 0)).trans (hC (mem_range_self 0)), fun x ↦ hC (mem_range_self x)⟩

private theorem inv_pow_le_of_le {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (n : ℕ) :
    (t ^ n)⁻¹ ≤ (a ^ n)⁻¹ :=
  (inv_le_inv₀ (pow_pos (ha.trans_le ht) _) (pow_pos ha _)).2 (pow_le_pow_left₀ ha.le ht _)

set_option maxHeartbeats 600000 in
/-- The truncated kernel is continuously differentiable, and its derivative
is the integral of the differentiated bump. -/
theorem contDiff_and_fderiv_truncatedComponent {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : (volume : Measure ℝ) S < ⊤) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ t ∈ S, a ≤ t) {g φ : Cartesian → ℝ}
    (hg : Measurable g) (hg₁ : Integrable g)
    (hφ : ContDiff ℝ 1 φ) (hφK : HasCompactSupport φ) :
    ContDiff ℝ 1 (truncatedComponent S g φ) ∧
      ∀ x e : Cartesian, fderiv ℝ (truncatedComponent S g φ) x e =
        truncatedDerivative S g (fun z ↦ fderiv ℝ φ z e) x := by
  let H := fun x (p : ℝ × Cartesian) ↦ (g p.2 * (p.1 ^ 3)⁻¹) * φ (centreArgument p.1 x p.2)
  let μ := parameterMeasure S
  have hG := integrable_parameter_source hSfin hg₁
  have hTime := ae_parameter_time hS
  obtain ⟨C₀, _, hφ₀⟩ := norm_compact_bound hφ.continuous hφK
  have hcφ := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C₁, _, hφ₁⟩ := norm_compact_bound hcφ (hφK.fderiv (𝕜 := ℝ))
  have hHm (x : Cartesian) : Measurable (H x) :=
    ((hg.comp measurable_snd).mul (measurable_fst.pow_const 3).inv).mul
      (hφ.continuous.measurable.comp (measurable_centreArgument x))
  have hDm (x : Cartesian) : Measurable (integrandDerivative g φ x) :=
    ((hg.comp measurable_snd).mul (measurable_fst.pow_const 4).inv).smul
      (hcφ.measurable.comp (measurable_centreArgument x))
  have hHInt (x : Cartesian) : Integrable (H x) μ := by
    refine (hG.norm.const_mul (C₀ * (a ^ 3)⁻¹)).mono' (hHm x).aestronglyMeasurable ?_
    filter_upwards [hTime] with p hp
    have hPos : 0 < p.1 := ha.trans_le (hLower p.1 hp)
    dsimp only [H]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hPos.le _))]
    calc
      _ ≤ ‖g p.2‖ * (a ^ 3)⁻¹ * C₀ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_pow_le_of_le ha (hLower p.1 hp) 3)
          (norm_nonneg _)) (hφ₀ _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _)))
      _ = _ := by ring
  have hBound : ∀ᵐ p ∂μ, ∀ x : Cartesian,
      ‖integrandDerivative g φ x p‖ ≤ (C₁ * (a ^ 4)⁻¹) * ‖g p.2‖ := by
    filter_upwards [hTime] with p hp
    intro x
    have hPos : 0 < p.1 := ha.trans_le (hLower p.1 hp)
    rw [integrandDerivative, norm_smul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hPos.le _))]
    calc
      _ ≤ ‖g p.2‖ * (a ^ 4)⁻¹ * C₁ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_pow_le_of_le ha (hLower p.1 hp) 4)
          (norm_nonneg _)) (hφ₁ _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _)))
      _ = _ := by ring
  have hMajor := hG.norm.const_mul (C₁ * (a ^ 4)⁻¹)
  have hDInt (x : Cartesian) : Integrable (integrandDerivative g φ x) μ :=
    hMajor.mono' (hDm x).aestronglyMeasurable (hBound.mono fun _ hp ↦ hp x)
  have hMap (x : Cartesian) :
      HasFDerivAt (truncatedComponent S g φ) (∫ p, integrandDerivative g φ x p ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := (univ : Set Cartesian)) univ_mem
      (Eventually.of_forall fun y ↦ (hHm y).aestronglyMeasurable) (hHInt x) (hDm x).aestronglyMeasurable
      (hBound.mono fun _ hp y _ ↦ hp y) hMajor
      (hTime.mono fun p hp y _ ↦ hasFDerivAt_integrand hφ y p (ha.trans_le (hLower p.1 hp)))
  have hContinuous : Continuous (fun x ↦ ∫ p, integrandDerivative g φ x p ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × Cartesian ↦ (C₁ * (a ^ 4)⁻¹) * ‖g p.2‖)
    · exact Eventually.of_forall fun y ↦ (hDm y).aestronglyMeasurable
    · exact Eventually.of_forall fun y ↦ hBound.mono fun _ hp ↦ hp y
    · exact hMajor
    · refine Eventually.of_forall fun p ↦ ?_
      have hp : Continuous (fun y ↦ integrandDerivative g φ y p) := by
        unfold integrandDerivative
        exact (hcφ.comp (continuous_centreArgument p.1 p.2)).const_smul (g p.2 * (p.1 ^ 4)⁻¹)
      exact hp.continuousAt
  have hDeriv := funext fun x ↦ (hMap x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hMap x).differentiableAt, hDeriv.symm ▸ hContinuous⟩, ?_⟩
  intro x e
  rw [(hMap x).fderiv, ContinuousLinearMap.integral_apply (hDInt x), truncatedDerivative]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    simp only [integrandDerivative, derivativeKernel, centreArgument, smul_apply, smul_eq_mul, mul_assoc])

theorem integrable_truncatedDerivative_integrand {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : (volume : Measure ℝ) S < ⊤) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ t ∈ S, a ≤ t) {g ρ : Cartesian → ℝ}
    (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) {C : ℝ} (hC : ∀ z, ‖ρ z‖ ≤ C) (x : Cartesian) :
    Integrable (fun p ↦ g p.2 * derivativeKernel ρ p.1 x p.2) (parameterMeasure S) := by
  have hG := integrable_parameter_source hSfin hg₁
  have hM : Measurable (fun p : ℝ × Cartesian ↦ g p.2 * derivativeKernel ρ p.1 x p.2) :=
    (hg.comp measurable_snd).mul ((measurable_fst.pow_const 4).inv.mul
      (hρ.comp (measurable_centreArgument x)))
  refine (hG.norm.const_mul (C * (a ^ 4)⁻¹)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_parameter_time hS] with p hp
  have ht : 0 < p.1 := ha.trans_le (hLower p.1 hp)
  change ‖g p.2 * ((p.1 ^ 4)⁻¹ * ρ (centreArgument p.1 x p.2))‖ ≤
    (C * (a ^ 4)⁻¹) * ‖g p.2‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
  calc
    _ ≤ ‖g p.2‖ * ((a ^ 4)⁻¹ * C) := mul_le_mul_of_nonneg_left
      (mul_le_mul (inv_pow_le_of_le ha (hLower p.1 hp) 4) (hC _)
        (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _))) (norm_nonneg _)
    _ = _ := by ring

/-- The truncated physical derivative is the sum of the two time pieces. -/
theorem truncatedDerivative_split {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    {g ρ : Cartesian → ℝ} (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) {C : ℝ} (hC : ∀ z, ‖ρ z‖ ≤ C) (x : Cartesian) :
    truncatedDerivative (Ioc a c) g ρ x =
      truncatedDerivative (Ioc a b) g ρ x + truncatedDerivative (Ioc b c) g ρ x := by
  have hDis : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.1
  have hFin (d e : ℝ) : volume (Ioc d e) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hEarly := integrable_truncatedDerivative_integrand measurableSet_Ioc (hFin a b)
    ha (fun _ ht ↦ ht.1.le) hg hg₁ hρ hC x
  have hLate := integrable_truncatedDerivative_integrand measurableSet_Ioc (hFin b c)
    (ha.trans_le hab) (fun _ ht ↦ ht.1.le) hg hg₁ hρ hC x
  have hSplit : parameterMeasure (Ioc a c) =
      parameterMeasure (Ioc a b) + parameterMeasure (Ioc b c) := by
    unfold parameterMeasure
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc, Measure.restrict_union hDis measurableSet_Ioc, Measure.add_prod]
  unfold truncatedDerivative
  rw [hSplit, integral_add_measure hEarly hLate]

theorem truncatedDerivative_eq_lateDerivative (g ρ : Cartesian → ℝ) :
    truncatedDerivative (Ioc (1 / 2 : ℝ) 1) g ρ = Lemma01LateKernel.lateDerivative g ρ := by
  funext x
  unfold truncatedDerivative parameterMeasure Lemma01LateKernel.lateDerivative
  rw [restrict_Ioc_eq_restrict_Icc]

private theorem integral_scaled_bump_abs (φ : Cartesian → ℝ)
    {t : ℝ} (ht : 0 < t) (y : Cartesian) :
    (∫ x : Cartesian, (t ^ 3)⁻¹ * |φ (centreArgument t x y)|) = ∫ z : Cartesian, |φ z| := by
  simpa only [mul_one] using integral_kernel_mul_test (fun z ↦ |φ z|) (fun _ ↦ 1) ht y

set_option maxHeartbeats 600000 in
/-- The physical truncation realizes the corresponding scalar summand of
the distributional segment pairing. -/
theorem integral_truncatedComponent_mul_test {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : (volume : Measure ℝ) S < ⊤) (hSpos : S ⊆ Ioi (0 : ℝ))
    {g φ ψ : Cartesian → ℝ} (hg : Measurable g) (hg₁ : Integrable g)
    (hφ : Measurable φ) (hφ₁ : Integrable φ)
    (hψ : Measurable ψ) {C : ℝ} (hψB : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x : Cartesian, truncatedComponent S g φ x * ψ x) =
      ∫ t in S, ∫ y : Cartesian, g y * ∫ z : Cartesian, φ z * ψ (segmentPoint y z t) := by
  let μ := parameterMeasure S
  let : SFinite μ := by dsimp only [μ, parameterMeasure]; infer_instance
  let H := fun z : (ℝ × Cartesian) × Cartesian ↦
    g z.1.2 * ((z.1.1 ^ 3)⁻¹ * φ (centreArgument z.1.1 z.2 z.1.2)) * ψ z.2
  have hG := integrable_parameter_source hSfin hg₁
  have hTime := ae_parameter_time hS
  have hMeas : Measurable H := by
    have ht : Measurable (fun z : (ℝ × Cartesian) × Cartesian ↦ z.1.1) :=
      measurable_fst.comp measurable_fst
    have hy : Measurable (fun z : (ℝ × Cartesian) × Cartesian ↦ z.1.2) :=
      measurable_snd.comp measurable_fst
    exact (((hg.comp hy).mul ((ht.pow_const 3).inv.mul
      (hφ.comp (ht.inv.smul (measurable_snd.sub ((measurable_const.sub ht).smul hy)))))).mul
      (hψ.comp measurable_snd))
  let major := fun (p : ℝ × Cartesian) (x : Cartesian) ↦
    (C * |g p.2|) * ((p.1 ^ 3)⁻¹ * |φ (centreArgument p.1 x p.2)|)
  have hMajor (p : ℝ × Cartesian) (ht : 0 < p.1) : Integrable (major p) := by
    have h₁ := (hφ₁.abs.comp_smul (inv_ne_zero ht.ne')).comp_add_right (-((1 - p.1) • p.2))
    simpa only [major, centreArgument, sub_eq_add_neg] using
      (h₁.const_mul ((p.1 ^ 3)⁻¹)).const_mul (C * |g p.2|)
  have hBound (p : ℝ × Cartesian) (ht : 0 < p.1) (x : Cartesian) :
      ‖H (p, x)‖ ≤ major p x := by
    dsimp only [H, major]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
    have h := mul_le_mul_of_nonneg_left (hψB x)
      (mul_nonneg (abs_nonneg (g p.2)) (mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 3))
        (norm_nonneg (φ (centreArgument p.1 x p.2)))))
    simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h
  have hHI : Integrable H (μ.prod volume) := by
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hTime] with p hp
      have ht : 0 < p.1 := hSpos hp
      exact (hMajor p ht).mono' (hMeas.comp measurable_prodMk_left).aestronglyMeasurable
        (Filter.Eventually.of_forall (hBound p ht))
    · have hInner := hMeas.stronglyMeasurable.norm.integral_prod_right'
        (ν := (volume : Measure Cartesian))
      refine (hG.norm.const_mul (C * (∫ z : Cartesian, |φ z|))).mono' hInner.aestronglyMeasurable ?_
      filter_upwards [hTime] with p hp
      have ht : 0 < p.1 := hSpos hp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc
        _ ≤ ∫ x : Cartesian, major p x :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hMajor p ht)
            (Filter.Eventually.of_forall (hBound p ht))
        _ = _ := by
          dsimp only [major]
          rw [integral_const_mul, integral_scaled_bump_abs φ ht p.2, Real.norm_eq_abs]
          ring
  have hPair : (fun p ↦ ∫ x : Cartesian, H (p, x)) =ᵐ[μ]
      (fun p ↦ g p.2 * ∫ z : Cartesian, φ z * ψ (segmentPoint p.2 z p.1)) := by
    filter_upwards [hTime] with p hp
    have ht : 0 < p.1 := hSpos hp
    dsimp only [H]
    simp_rw [mul_assoc (g p.2)]
    rw [integral_const_mul, integral_kernel_mul_test φ ψ ht p.2]
  calc
    _ = ∫ x : Cartesian, (∫ p, H (p, x) ∂μ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        dsimp only [truncatedComponent, H, μ]
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p ↦ by ring
    _ = ∫ p, (∫ x : Cartesian, H (p, x)) ∂μ :=
      (integral_prod_symm H hHI).symm.trans (integral_prod H hHI)
    _ = ∫ p, g p.2 * (∫ z : Cartesian, φ z * ψ (segmentPoint p.2 z p.1)) ∂μ :=
      integral_congr_ae hPair
    _ = _ := integral_prod _ (hHI.integral_prod_left.congr hPair)

/-- Truncation leaves the scalar component supported in the same compact
segment set as the original distribution. -/
theorem tsupport_truncatedComponent_subset {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Icc (0 : ℝ) 1) (hSpos : S ⊆ Ioi (0 : ℝ))
    {g φ : Cartesian → ℝ} (hg : HasCompactSupport g) (hφ : HasCompactSupport φ) :
    tsupport (truncatedComponent S g φ) ⊆ segmentSupport g φ := by
  apply closure_minimal _ (isCompact_segmentSupport hg hφ).isClosed
  intro x hx
  by_contra hNot
  apply hx
  change (∫ p, (g p.2 * (p.1 ^ 3)⁻¹) * φ (centreArgument p.1 x p.2) ∂parameterMeasure S) = 0
  have hZero : (∫ _ : ℝ × Cartesian, (0 : ℝ) ∂parameterMeasure S) = 0 :=
    integral_zero (ℝ × Cartesian) ℝ
  rw [← hZero]
  apply integral_congr_ae
  filter_upwards [ae_parameter_time hS] with p hp
  by_cases hgy : g p.2 = 0
  · simp [hgy]
  · by_cases hφz : φ (centreArgument p.1 x p.2) = 0
    · simp [hφz]
    · exfalso
      apply hNot
      refine ⟨(p.1, centreArgument p.1 x p.2, p.2), ⟨hST hp, subset_tsupport φ hφz,
        subset_tsupport g hgy⟩, ?_⟩
      have ht : p.1 ≠ 0 := (show 0 < p.1 from hSpos hp).ne'
      exact segmentPoint_centreArgument ht x p.2

end

end DropFormation.Manuscript.AppA.Lemma01TruncatedKernel
