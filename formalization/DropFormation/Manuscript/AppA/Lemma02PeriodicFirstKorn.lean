import DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
import DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
import DropFormation.Manuscript.AppA.Lemma01PhysicalCutInverse
import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient

/-!
The first Korn inequality on a positive periodic tube. The derivative
identity holds on the whole covering tube. The open cut transports the
volume norms and supplies the zero-trace divergence test.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02PeriodicFirstKorn

open Lemma01CutCylinder Lemma01LiftExtension Lemma01PeriodicGraph Lemma01PeriodicH1Graph
open Lemma01PeriodicInverse Lemma01PhysicalCutInverse Lemma01ZeroTraceGraph
open Lemma02DivergenceAdapter Lemma02RigidOrthogonality Lemma02WeakH1Closed Lemma02WeakKorn
open Lemma02ZeroTrace Lemma03EndExtension Lemma03LocalMollify Lemma03PhysicalGradient Lemma03PhysicalH1

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

abbrev PeriodicLp (E : Type*) [NormedAddCommGroup E] (h : AddCircle L → ℝ) :=
  Lp E 2 (volume.restrict (tube h))

/-- Pullback to one open period preserves the quotient `L²` norm. -/
def cutLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hc : Continuous h) :
    PeriodicLp E h →ₗᵢ[ℝ] Lp E 2 (volume.restrict (cutTube h)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (periodicProjection L) (measurePreserving_periodicProjection_cut hc)

theorem cutLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hc : Continuous h)
    (u : PeriodicLp E h) : cutLp hc u =ᵐ[volume.restrict (cutTube h)] liftField L u :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_periodicProjection_cut hc)

/-- The value component of an intrinsically periodic weak jet. -/
def periodicValueProjection (hc : Continuous h) : periodicH1Graph hc →L[ℝ] PeriodicLp Cartesian h :=
  (WithLp.fstL 2 ℝ _ _).comp (periodicH1Graph hc).subtypeL

/-- The Frobenius-gradient component of an intrinsically periodic weak jet. -/
def periodicGradientProjection (hc : Continuous h) :
    periodicH1Graph hc →L[ℝ] PeriodicLp FrobeniusGradient h :=
  (WithLp.sndL 2 ℝ _ _).comp (periodicH1Graph hc).subtypeL

/-- Pull back the Frobenius entries and interpret them as a Cartesian derivative. -/
def cutGradientLp (hc : Continuous h) : PeriodicLp FrobeniusGradient h →L[ℝ] GradientLp (cutTube h) :=
  (gradientOperator.compLpL 2 (volume.restrict (cutTube h))).comp (cutLp hc).toContinuousLinearMap

theorem cutGradientLp_ae (hc : Continuous h) (A : PeriodicLp FrobeniusGradient h) :
    cutGradientLp hc A =ᵐ[volume.restrict (cutTube h)] fun x => gradientOperator (liftField L A x) :=
  (gradientOperator.coeFn_compLpL (p := 2) (cutLp hc A)).trans
    ((cutLp_ae hc A).fun_comp gradientOperator)

/-- Restrict the covering-tube weak identity to the open cut. -/
def periodicCutJets (hc : Continuous h) : periodicH1Graph hc →L[ℝ] VelocityJets (cutTube h) :=
  let V := (cutLp hc).toContinuousLinearMap.comp (periodicValueProjection hc)
  let G := (cutGradientLp hc).comp (periodicGradientProjection hc)
  (V.prod G).codRestrict (weakH1Jets volume (cutTube h)) fun w => by
    change WeakDerivative volume (cutTube h) (cutLp hc (periodicValueProjection hc w))
      (cutGradientLp hc (periodicGradientProjection hc w))
    exact weakDerivative_congr
      (weakDerivative_restrict inter_subset_left (periodicH1Graph_weakDerivative hc w))
      (cutLp_ae hc (periodicValueProjection hc w)).symm
      (cutGradientLp_ae hc (periodicGradientProjection hc w)).symm

@[simp] theorem periodicCutJets_value (hc : Continuous h) (w : periodicH1Graph hc) :
    velocityProjection (cutTube h) (periodicCutJets hc w) = cutLp hc (periodicValueProjection hc w) := rfl

@[simp] theorem periodicCutJets_gradient (hc : Continuous h) (w : periodicH1Graph hc) :
    (periodicCutJets hc w).val.2 = cutGradientLp hc (periodicGradientProjection hc w) := rfl

theorem norm_periodicCutJets_value (hc : Continuous h) (w : periodicH1Graph hc) :
    ‖(periodicCutJets hc w).val.1‖ = ‖periodicValueProjection hc w‖ :=
  (cutLp hc).norm_map _

theorem gradientOperator_eq_frobenius_symm (A : FrobeniusGradient) :
    gradientOperator A = cartesianFrobenius.symm A := by
  let D := cartesianFrobenius.symm A
  have hEq := gradientOperator_gradientEntries (⇑D) (0 : Cartesian)
  rwa [← cartesianFrobenius_fderiv, D.fderiv, show cartesianFrobenius D = A from
    cartesianFrobenius.apply_symm_apply A] at hEq

private theorem norm_operator_le_frobenius (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ≤ ‖cartesianFrobenius A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (opNorm_sq_le_cartesianFrobenius_sq A)

private theorem norm_frobenius_le_sqrt_three (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A‖ ≤ Real.sqrt 3 * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact cartesianFrobenius_sq_le_three_opNorm_sq A

theorem norm_cutGradientLp_bounds (hc : Continuous h) (A : PeriodicLp FrobeniusGradient h) :
    ‖cutGradientLp hc A‖ ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt 3 * ‖cutGradientLp hc A‖ := by
  rw [← (cutLp hc).norm_map A]
  have hD := gradientOperator.coeFn_compLpL (p := 2) (cutLp hc A)
  constructor
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hD] with x hx
    change cutGradientLp hc A x = gradientOperator (cutLp hc A x) at hx
    rw [hx, gradientOperator_eq_frobenius_symm]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      norm_operator_le_frobenius (cartesianFrobenius.symm (cutLp hc A x))
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hD] with x hx
    change cutGradientLp hc A x = gradientOperator (cutLp hc A x) at hx
    rw [hx, gradientOperator_eq_frobenius_symm]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      norm_frobenius_le_sqrt_three (cartesianFrobenius.symm (cutLp hc A x))

private def strainOperator : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  let A := Cartesian →L[ℝ] Cartesian
  let adjoint := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)
  let realAdjoint : A →L[ℝ] A :=
    { toFun := adjoint
      map_add' := map_add adjoint
      map_smul' := fun c D => by
        change adjoint (c • D) = c • adjoint D
        simpa only [starRingEnd_apply, star_trivial] using map_smulₛₗ adjoint c D
      cont := adjoint.continuous }
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A + realAdjoint)

private def strainEntries : FrobeniusGradient →L[ℝ] FrobeniusGradient :=
  cartesianFrobenius.toContinuousLinearMap.comp (strainOperator.comp gradientOperator)

/-- The symmetric gradient on the quotient, with the Frobenius norm. -/
def periodicStrainProjection (hc : Continuous h) : periodicH1Graph hc →L[ℝ] PeriodicLp FrobeniusGradient h :=
  (strainEntries.compLpL 2 (volume.restrict (tube h))).comp (periodicGradientProjection hc)

theorem periodicStrainProjection_ae (hc : Continuous h) (w : periodicH1Graph hc) :
    periodicStrainProjection hc w =ᵐ[volume.restrict (tube h)] fun x =>
      cartesianFrobenius (strain (gradientOperator (periodicGradientProjection hc w x))) :=
  strainEntries.coeFn_compLpL (p := 2) (periodicGradientProjection hc w)

theorem cutLp_periodicStrainProjection (hc : Continuous h) (w : periodicH1Graph hc) :
    cutLp hc (periodicStrainProjection hc w) = cartesianFrobenius.toContinuousLinearMap.compLp
      (strainProjection (cutTube h) (periodicCutJets hc w)) := by
  apply Lp.ext
  let D := periodicGradientProjection hc w
  let s := strainProjection (cutTube h) (periodicCutJets hc w)
  let q := periodicStrainProjection hc w
  have hq := (cutLp_ae hc q).trans ((measurePreserving_periodicProjection_cut hc).quasiMeasurePreserving.ae_eq_comp
    (periodicStrainProjection_ae hc w))
  have hD := cutGradientLp_ae hc D
  have hs : s =ᵐ[volume.restrict (cutTube h)] fun x => strain (cutGradientLp hc D x) :=
    strainLp_ae _ _
  have hS := cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (p := 2) s
  filter_upwards [hq, hD, hs, hS] with x hqx hDx hsx hSx
  change cutLp hc q x = (cartesianFrobenius.toContinuousLinearMap.compLp s) x
  calc
    _ = cartesianFrobenius (strain (gradientOperator (liftField L D x))) := hqx
    _ = cartesianFrobenius (s x) := congrArg cartesianFrobenius (hsx.trans (congrArg strain hDx)).symm
    _ = _ := hSx.symm

theorem norm_cutStrain_bounds (hc : Continuous h) (w : periodicH1Graph hc) :
    let s := strainProjection (cutTube h) (periodicCutJets hc w)
    ‖s‖ ≤ ‖periodicStrainProjection hc w‖ ∧
      ‖periodicStrainProjection hc w‖ ≤ Real.sqrt 3 * ‖s‖ := by
  let s := strainProjection (cutTube h) (periodicCutJets hc w)
  change ‖s‖ ≤ ‖periodicStrainProjection hc w‖ ∧
    ‖periodicStrainProjection hc w‖ ≤ Real.sqrt 3 * ‖s‖
  rw [← (cutLp hc).norm_map (periodicStrainProjection hc w), cutLp_periodicStrainProjection]
  have hS := cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (p := 2) s
  constructor
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hS] with x hx
    change (cartesianFrobenius.toContinuousLinearMap.compLp s) x = cartesianFrobenius (s x) at hx
    rw [hx]
    exact norm_operator_le_frobenius (s x)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hS] with x hx
    change (cartesianFrobenius.toContinuousLinearMap.compLp s) x = cartesianFrobenius (s x) at hx
    rw [hx]
    exact norm_frobenius_le_sqrt_three (s x)

set_option maxHeartbeats 850000 in
/-- The exact zero-trace inverse on the physical cut gives the first Korn
inequality for every weak field on the cut. -/
theorem exists_firstKorn_cutTube (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ C > 0, ∀ w : VelocityJets (cutTube h), ‖w.val.1‖ + ‖w.val.2‖ ≤
      C * (‖strainProjection (cutTube h) w‖ + ‖w.val.1‖) := by
  have hL : 0 < L := Fact.out
  obtain ⟨hBound, B, hDiv⟩ := exists_physicalCutTube_meanZeroDivergenceLift hL hc hp h₂
  let _ : IsFiniteMeasure (volume.restrict (cutTube h)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hBound.isCompact_closure.measure_lt_top).ne
  have hOpen := isOpen_cutTube hc
  have hNe : (cutTube h).Nonempty := by
    rw [← cutTubeChart_image_cutCylinder zero_lt_one hc hp]
    exact (nonempty_cutCylinder hL zero_lt_one).image _
  let G := (gradientComponent (cutTube h)).comp B
  have hLift : HasZeroTraceDivergenceLift (cutTube h) ‖G‖ :=
    hasZeroTraceDivergenceLift_of_restricted_inverse hOpen hBound B hDiv (fun q => G.le_opNorm q)
  obtain ⟨C, hC, hK⟩ := exists_weak_korn_constant hOpen hNe (norm_nonneg G) hLift
  refine ⟨C, hC, fun w => ?_⟩
  have hEstimate := hK w.property (Lp.memLp w.val.1) (Lp.memLp w.val.2)
  change ‖w.val.1‖ + ‖w.val.2‖ ≤ C * (‖strainLp (cutTube h) w.val.2‖ + ‖w.val.1‖)
  simpa only [Lp.toLp_coeFn] using hEstimate

set_option maxHeartbeats 850000 in
/-- The first Korn estimate in the physical periodic value and Frobenius norms. -/
theorem exists_periodic_firstKorn (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ C > 0, ∀ w : periodicH1Graph hc,
      ‖periodicValueProjection hc w‖ + ‖periodicGradientProjection hc w‖ ≤
        C * (‖periodicStrainProjection hc w‖ + ‖periodicValueProjection hc w‖) := by
  obtain ⟨C, hC, hK⟩ := exists_firstKorn_cutTube hc hp h₂
  let R := Real.sqrt 3
  have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 3)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨R * C, mul_pos (zero_lt_one.trans_le hR) hC, fun w => ?_⟩
  let j := periodicCutJets hc w
  have hV : ‖j.val.1‖ = ‖periodicValueProjection hc w‖ := norm_periodicCutJets_value hc w
  have hG : ‖periodicGradientProjection hc w‖ ≤ R * ‖j.val.2‖ :=
    (norm_cutGradientLp_bounds hc (periodicGradientProjection hc w)).2
  have hS : ‖strainProjection (cutTube h) j‖ ≤ ‖periodicStrainProjection hc w‖ :=
    (norm_cutStrain_bounds hc w).1
  calc
    _ ≤ ‖j.val.1‖ + R * ‖j.val.2‖ := add_le_add hV.ge hG
    _ ≤ R * (‖j.val.1‖ + ‖j.val.2‖) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hR) le_rfl
    _ ≤ R * (C * (‖strainProjection (cutTube h) j‖ + ‖j.val.1‖)) :=
      mul_le_mul_of_nonneg_left (hK j) hR0
    _ ≤ R * (C * (‖periodicStrainProjection hc w‖ + ‖periodicValueProjection hc w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hS hV.le) hC.le) hR0
    _ = _ := (mul_assoc _ _ _).symm

theorem norm_le_periodic_value_add_gradient (hc : Continuous h) (w : periodicH1Graph hc) :
    ‖w‖ ≤ ‖periodicValueProjection hc w‖ + ‖periodicGradientProjection hc w‖ := by
  change ‖(w : PeriodicSobolevJet h)‖ ≤ ‖(w : PeriodicSobolevJet h).fst‖ + ‖(w : PeriodicSobolevJet h).snd‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg (w : PeriodicSobolevJet h).fst)
    (norm_nonneg (w : PeriodicSobolevJet h).snd)]

end

end DropFormation.Manuscript.AppA.Lemma02PeriodicFirstKorn
