import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCutoff
import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationData
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compactness by inward dilation

The inward-dilated fields extend weakly to a neighbourhood of the reference
cylinder's closure. An operator norm limit recovers compactness for
the local value projection from the radial difference estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationLimit

open Lemma02FixedDomainCompact (valueProjection valueProjection_apply)
open Lemma02FixedDomainCompactDilationCutoff
open Lemma02FixedDomainCompactDilationData
open Lemma03PhysicalH1 (weakH1Jets)
open AppB.ScreenedPressureSlab

/-- The open cylinder of unit radius and unit axial half-length. -/
abbrev unitCylinder : Set Cartesian := unitSlab (fun _ => 1) 1

theorem isOpen_unitCylinder : IsOpen unitCylinder :=
  isOpen_unitSlab (fun _ _ => continuousAt_const)

theorem isBounded_unitCylinder : Bornology.IsBounded unitCylinder :=
  isBounded_unitSlab (by norm_num) (fun _ _ => by norm_num)

theorem starConvex_unitCylinder : StarConvex ℝ (0 : Cartesian) unitCylinder := by
  refine starConvex_unitSlab_of_mem_closedBall (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) (fun x _ y _ => by
      simpa only [sub_self, abs_zero] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40) (abs_nonneg (x - y)))) ?_
  simp [Metric.mem_closedBall]

theorem norm_le_two_on_unitCylinder {x : Cartesian} (hx : x ∈ unitCylinder) : ‖x‖ ≤ 2 := by
  have hSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, transversePart]
  have hAx := (sq_le_sq₀ (abs_nonneg (x 2)) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx.1.le
  have hTr := (sq_le_sq₀ (norm_nonneg (transversePart x)) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx.2.le
  rw [sq_abs] at hAx
  apply (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)).mp
  linarith only [hSq, hAx, hTr]

private theorem transversePart_smul (r : ℝ) (x : Cartesian) :
    transversePart (r • x) = r • transversePart x := by
  ext i
  fin_cases i <;> rfl

/-- A strictly inward homothety sends the whole closed reference cylinder to
its interior. This includes the axial faces and the circular edge. -/
theorem homothety_closure_unitCylinder_subset {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (fun x : Cartesian => r • x) '' closure unitCylinder ⊆ unitCylinder := by
  let K : Set Cartesian := {x | |x 2| ≤ (1 : ℝ)} ∩ {x | ‖transversePart x‖ ≤ (1 : ℝ)}
  have hAxial : Continuous (fun x : Cartesian => x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hTransverse : Continuous transversePart :=
    continuous_fst.comp (continuous_periodicProjection 1)
  have hK : IsClosed K :=
    (isClosed_le hAxial.abs continuous_const).inter (isClosed_le hTransverse.norm continuous_const)
  have hClosure : closure unitCylinder ⊆ K :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩) hK
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hClosure hx
  change |(r • x) 2| < 1 ∧ ‖transversePart (r • x)‖ < 1
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, transversePart_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · exact (mul_le_mul_of_nonneg_left hx'.1 hr.le).trans_lt (by simpa only [mul_one] using hr1)
  · exact (mul_le_mul_of_nonneg_left hx'.2 hr.le).trans_lt (by simpa only [mul_one] using hr1)

/-- A radial operator norm bound that vanishes at `1` closes a family of compact
operators in the operator norm. -/
theorem isCompactOperator_of_radial_approximation {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (J : V →L[ℝ] W) (R : ℝ)
    (hApprox : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ T : V →L[ℝ] W, IsCompactOperator T ∧
      ‖J - T‖ ≤ (1 - r) * R * r ^ (-(3 / 2 : ℝ))) : IsCompactOperator J := by
  let compactMaps : Set (V →L[ℝ] W) := {T | IsCompactOperator T}
  have hClosed : IsClosed compactMaps := isClosed_setOfPred_isCompactOperator
  have hCont : ContinuousAt (fun r : ℝ => (1 - r) * R * r ^ (-(3 / 2 : ℝ))) 1 :=
    ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
  have hLim : Tendsto (fun r : ℝ => (1 - r) * R * r ^ (-(3 / 2 : ℝ))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using hCont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  change J ∈ compactMaps
  rw [← hClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hNear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (1 - r) * R * r ^ (-(3 / 2 : ℝ)) < ε :=
    hLim.eventually (Iio_mem_nhds hε)
  obtain ⟨r, hr, hClose⟩ := ((show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsLT zero_lt_one).and hNear).exists
  obtain ⟨T, hT, hNorm⟩ := hApprox r hr
  exact ⟨T, hT, by rw [dist_eq_norm]; exact hNorm.trans_lt hClose⟩

section Dilation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def lpHomothetyLinear {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) :
    Lp F 2 (volume.restrict Ω) →ₗ[ℝ]
      Lp F 2 (volume.restrict ((fun x : Cartesian => r • x) ⁻¹' Ω)) where
  toFun f := (memLp_comp_homothety hr hΩ (Lp.memLp f)).toLp _
  map_add' f g := by
    let hf := memLp_comp_homothety hr hΩ (Lp.memLp f)
    let hg := memLp_comp_homothety hr hΩ (Lp.memLp g)
    exact (MemLp.toLp_congr (memLp_comp_homothety hr hΩ (Lp.memLp (f + g))) (hf.add hg)
      ((quasiMeasurePreserving_homothety_restrict hr hΩ).ae_eq_comp (Lp.coeFn_add f g))).trans
      (MemLp.toLp_add hf hg)
  map_smul' c f := by
    let hf := memLp_comp_homothety hr hΩ (Lp.memLp f)
    exact (MemLp.toLp_congr (memLp_comp_homothety hr hΩ (Lp.memLp (c • f))) (hf.const_smul c)
      ((quasiMeasurePreserving_homothety_restrict hr hΩ).ae_eq_comp (Lp.coeFn_smul c f))).trans
      (MemLp.toLp_const_smul c hf)

/-- Pullback on the restricted `L²` spaces by a positive homothety. -/
noncomputable def lpHomothety {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {r : ℝ} (hr : 0 < r) :
    Lp F 2 (volume.restrict Ω) →L[ℝ]
      Lp F 2 (volume.restrict ((fun x : Cartesian => r • x) ⁻¹' Ω)) :=
  (lpHomothetyLinear hΩ hr).mkContinuous (r ^ (-(3 / 2 : ℝ))) fun f => by
    change ‖(memLp_comp_homothety hr hΩ (Lp.memLp f)).toLp _‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_comp_homothety hr hΩ (Lp.memLp f), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← Lp.norm_def]

theorem coeFn_lpHomothety {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume.restrict Ω)) :
    (lpHomothety hΩ hr f : Cartesian → F) =ᵐ[volume.restrict ((fun x : Cartesian => r • x) ⁻¹' Ω)]
      (fun x => f (r • x)) :=
  (memLp_comp_homothety hr hΩ (Lp.memLp f)).coeFn_toLp

private theorem restrict_le_homothety {Ω : Set Cartesian} {r : ℝ}
    (hInc : Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω) :
    volume.restrict Ω ≤ (1 : ℝ≥0∞) • volume.restrict ((fun x : Cartesian => r • x) ⁻¹' Ω) := by
  simpa only [one_smul] using (volume : Measure Cartesian).restrict_mono_set hInc

/-- Dilate the jet value and restrict to the original domain. -/
noncomputable def dilatedValueProjection {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (hInc : Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω) :
    weakH1Jets (F := F) volume Ω →L[ℝ] Lp F 2 (volume.restrict Ω) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (restrict_le_homothety hInc)).comp
    ((lpHomothety hΩ hr).comp (valueProjection volume Ω))

theorem coeFn_dilatedValueProjection {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (hInc : Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω)
    (v : weakH1Jets (F := F) volume Ω) :
    (dilatedValueProjection hΩ hr hInc v : Cartesian → F) =ᵐ[volume.restrict Ω]
      (fun x => (v.val.1 : Cartesian → F) (r • x)) := by
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (restrict_le_homothety hInc)
    (lpHomothety hΩ hr (valueProjection volume Ω v))).trans
    ((coeFn_lpHomothety hΩ hr v.val.1).filter_mono
      (ae_mono ((volume : Measure Cartesian).restrict_mono_set hInc)))

variable [CompleteSpace F] [FiniteDimensional ℝ F]

/-- Each fixed inward dilation of the value map is compact as soon as its
preimage contains the closure of the reference domain. -/
theorem isCompactOperator_dilatedValueProjection {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) {r : ℝ} (hr : 0 < r)
    (hClosure : closure Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω) :
    IsCompactOperator (dilatedValueProjection (F := F) hΩ.measurableSet hr
      (subset_closure.trans hClosure)) := by
  let U := (fun x : Cartesian => r • x) ⁻¹' Ω
  let B := r ^ (-(3 / 2 : ℝ))
  let C := r ^ (-(1 / 2 : ℝ))
  have hU : IsOpen U := hΩ.preimage (continuous_const_smul r)
  have hB : 0 ≤ B := Real.rpow_nonneg hr.le _
  have hC : 0 ≤ C := Real.rpow_nonneg hr.le _
  apply isCompactOperator_of_neighbourhood_extensions volume hΩ.measurableSet
    (dilatedValueProjection (F := F) hΩ.measurableSet hr (subset_closure.trans hClosure))
    hU hBounded.isCompact_closure subset_closure hClosure hB hC
  intro v hv
  have hu := Lp.memLp v.val.1
  have hD := Lp.memLp v.val.2
  refine ⟨(fun x => (v.val.1 : Cartesian → F) (r • x)),
    (fun x => r • (v.val.2 : Cartesian → Cartesian →L[ℝ] F) (r • x)),
    memLp_comp_homothety hr hΩ.measurableSet hu,
    memLp_scaled_gradient_homothety hr hΩ.measurableSet hD,
    weakDerivative_comp_homothety hr hΩ.measurableSet v.prop, ?_, ?_, ?_⟩
  · rw [eLpNorm_comp_homothety hr hΩ.measurableSet hu, ← Lp.enorm_def, ← ofReal_norm]
    change ENNReal.ofReal B * ENNReal.ofReal ‖v.val.1‖ ≤ ENNReal.ofReal B
    have hv₁ : ‖v.val.1‖ ≤ 1 := (show ‖v.val.1‖ ≤ ‖v‖ from le_max_left _ _).trans hv
    calc
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal 1 := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hv₁)
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  · rw [eLpNorm_scaled_gradient_homothety hr hΩ.measurableSet hD, ← Lp.enorm_def, ← ofReal_norm]
    change ENNReal.ofReal C * ENNReal.ofReal ‖v.val.2‖ ≤ ENNReal.ofReal C
    have hv₂ : ‖v.val.2‖ ≤ 1 := (show ‖v.val.2‖ ≤ ‖v‖ from le_max_right _ _).trans hv
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal 1 := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hv₂)
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  · exact (coeFn_dilatedValueProjection hΩ.measurableSet hr
      (subset_closure.trans hClosure) v).symm

/-- The radial difference estimate and the inward property give a compact
value projection on the actual domain. -/
theorem isCompactOperator_valueProjection_of_radial_estimate {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 ≤ R)
    (hInward : ∀ r ∈ Ioo (0 : ℝ) 1, closure Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω)
    (hError : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : weakH1Jets (F := F) volume Ω,
      eLpNorm (fun x => (v.val.1 : Cartesian → F) x - (v.val.1 : Cartesian → F) (r • x)) 2
          (volume.restrict Ω) ≤
        ENNReal.ofReal ((1 - r) * R * r ^ (-(3 / 2 : ℝ))) *
          eLpNorm (v.val.2 : Cartesian → Cartesian →L[ℝ] F) 2 (volume.restrict Ω)) :
    IsCompactOperator (valueProjection volume Ω (F := F)) := by
  apply isCompactOperator_of_radial_approximation (valueProjection volume Ω (F := F)) R
  intro r hr
  have hClosure := hInward r hr
  let T := dilatedValueProjection (F := F) hΩ.measurableSet hr.1
    (subset_closure.trans hClosure)
  let b := (1 - r) * R * r ^ (-(3 / 2 : ℝ))
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) hR) (Real.rpow_nonneg hr.1.le _)
  refine ⟨T, isCompactOperator_dilatedValueProjection hΩ hBound
    hr.1 hClosure, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  have hAe : ⇑(v.val.1 - T v) =ᵐ[volume.restrict Ω]
      (fun x => (v.val.1 : Cartesian → F) x - (v.val.1 : Cartesian → F) (r • x)) := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [coeFn_dilatedValueProjection hΩ.measurableSet hr.1
      (subset_closure.trans hClosure) v] with x hx
    change (T v : Cartesian → F) x = (v.val.1 : Cartesian → F) (r • x) at hx
    change (v.val.1 : Cartesian → F) x - (T v : Cartesian → F) x = _
    rw [hx]
  change ‖v.val.1 - T v‖ ≤ b * ‖v‖
  rw [Lp.norm_def, eLpNorm_congr_ae hAe]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb (norm_nonneg v))
  have hv₂ : ‖v.val.2‖ ≤ ‖v‖ := le_max_right _ _
  calc
    _ ≤ ENNReal.ofReal b * eLpNorm (v.val.2 : Cartesian → Cartesian →L[ℝ] F) 2
        (volume.restrict Ω) := hError r hr v
    _ ≤ ENNReal.ofReal b * ENNReal.ofReal ‖v‖ := by
      rw [← Lp.enorm_def, ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hv₂)
    _ = _ := (ENNReal.ofReal_mul hb).symm

theorem isCompactOperator_unitCylinder_valueProjection_of_radial_estimate
    (hError : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : weakH1Jets (F := F) volume unitCylinder,
      eLpNorm (fun x => (v.val.1 : Cartesian → F) x - (v.val.1 : Cartesian → F) (r • x)) 2
          (volume.restrict unitCylinder) ≤
        ENNReal.ofReal ((1 - r) * 2 * r ^ (-(3 / 2 : ℝ))) *
          eLpNorm (v.val.2 : Cartesian → Cartesian →L[ℝ] F) 2 (volume.restrict unitCylinder)) :
    IsCompactOperator (valueProjection volume unitCylinder (F := F)) :=
  isCompactOperator_valueProjection_of_radial_estimate isOpen_unitCylinder isBounded_unitCylinder zero_le_two
    (fun _ hr => image_subset_iff.mp (homothety_closure_unitCylinder_subset hr.1 hr.2)) hError

end Dilation

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationLimit
