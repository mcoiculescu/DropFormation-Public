import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
import DropFormation.Manuscript.AppA.Lemma05CapHilbert
import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear
import DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet

/-!
# The full divergence right inverse on a cap

The zero-trace lift solves for the part of a datum with integral zero.
The affine velocity with gradient `(c / 3) I` restores a constant
divergence `c` on the cap.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CapDivergence

open Bornology Filter MeasureTheory Set
open Lemma01DivergenceInverse Lemma01JetIdentity Lemma01MeanZeroDensity Lemma01MeanZeroInverse
open Lemma01Piola Lemma01PiolaCommute Lemma01ZeroTraceGraph
open Lemma02WeakH1Closed Lemma02ZeroTrace Lemma03EndExtension Lemma03LocalMollify
open Lemma03PhysicalGradient Lemma03PhysicalH1 Lemma03WeakClosure
open Lemma05CapHilbert Lemma05NormalShear
open DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet
open scoped ContDiff ENNReal

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private def restrictValue (Ω : Set Cartesian) : SobolevJet →L[ℝ] VelocityLp Ω :=
  (LpToLpRestrictCLM Cartesian Cartesian ℝ volume 2 Ω).comp (WithLp.fstL 2 ℝ _ _)

private def restrictGradient (Ω : Set Cartesian) : SobolevJet →L[ℝ] OperatorGradientLp Ω :=
  (LpToLpRestrictCLM Cartesian (Cartesian →L[ℝ] Cartesian) ℝ volume 2 Ω).comp physicalGradient

private theorem restrictValue_ae (Ω : Set Cartesian) (w : SobolevJet) :
    restrictValue Ω w =ᵐ[volume.restrict Ω] w.fst :=
  LpToLpRestrictCLM_coeFn ℝ Ω w.fst

private theorem restrictGradient_ae (Ω : Set Cartesian) (w : SobolevJet) :
    restrictGradient Ω w =ᵐ[volume.restrict Ω] physicalGradient w :=
  LpToLpRestrictCLM_coeFn ℝ Ω (physicalGradient w)

private def restrictToVelocityJets (Ω : Set Cartesian) :
    zeroTraceGraph Ω →L[ℝ] VelocityJets Ω := by
  let R := ((restrictValue Ω).prod (restrictGradient Ω)).comp (zeroTraceGraph Ω).subtypeL
  refine R.codRestrict (weakH1Jets (F := Cartesian) volume Ω) fun w => ?_
  change WeakDerivative volume Ω (restrictValue Ω w) (restrictGradient Ω w)
  exact weakDerivative_congr
    (weakDerivative_restrict (subset_univ Ω) (weakDerivative_zeroTraceGraph w))
    (restrictValue_ae Ω w).symm (restrictGradient_ae Ω w).symm

/-- Restrict a global zero-trace jet to the cap's full weak velocity space. -/
def zeroTraceToCap (Ω : Set Cartesian) : zeroTraceGraph Ω →L[ℝ] CapVelocity Ω :=
  (toVelocityJets Ω).symm.toContinuousLinearMap.comp (restrictToVelocityJets Ω)

private theorem velocity_zeroTraceToCap {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    Lemma05CapHilbert.velocityProjection Ω (zeroTraceToCap Ω w) = restrictValue Ω w := by
  rw [← toVelocityJets_fst]
  change ((toVelocityJets Ω) ((toVelocityJets Ω).symm (restrictToVelocityJets Ω w))).val.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem operatorGradient_zeroTraceToCap {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    operatorGradientProjection Ω (zeroTraceToCap Ω w) = restrictGradient Ω w := by
  rw [← toVelocityJets_snd]
  change ((toVelocityJets Ω) ((toVelocityJets Ω).symm (restrictToVelocityJets Ω w))).val.2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem velocity_zeroTraceToCap_ae {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    Lemma05CapHilbert.velocityProjection Ω (zeroTraceToCap Ω w) =ᵐ[volume.restrict Ω]
      (w : SobolevJet).fst := by
  rw [velocity_zeroTraceToCap]
  exact restrictValue_ae Ω w

private theorem divergenceOf_cartesianFrobenius_symm (A : FrobeniusGradient) :
    divergenceOf (cartesianFrobenius.symm A) = gradientTrace A := by
  rw [divergenceOf, gradientTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cartesianFrobenius_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem divergence_zeroTraceToCap {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    divergence Ω (zeroTraceToCap Ω w) = restrictedDivergence Ω w := by
  apply Lp.ext
  have h := divergence_ae (zeroTraceToCap Ω w)
  rw [operatorGradient_zeroTraceToCap] at h
  have hGrad := (restrictGradient_ae Ω w).trans
    (ae_restrict_of_ae (physicalGradient_ae (w : SobolevJet)))
  filter_upwards [h, hGrad, restrictedDivergence_coeFn w] with x hx hDx hTr
  exact hx.trans ((congrArg divergenceOf hDx).trans
    ((divergenceOf_cartesianFrobenius_symm _).trans hTr.symm))

private def affineGradient (c : ℝ) : Cartesian →L[ℝ] Cartesian :=
  (c / 3) • ContinuousLinearMap.id ℝ Cartesian

private theorem divergenceOf_affineGradient (c : ℝ) : divergenceOf (affineGradient c) = c := by
  have hEntry (i : Fin 3) : affineGradient c (EuclideanSpace.single i 1) i = c / 3 := by
    simp only [affineGradient, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      PiLp.single_eq_same, smul_eq_mul, mul_one]
  simp only [divergenceOf, Fin.sum_univ_three, hEntry]
  ring

private theorem memLp_affineVelocity {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (c : ℝ) : MemLp (affineGradient c) 2 (volume.restrict Ω) := by
  let : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.image (affineGradient c).continuous.norm).bddAbove
  exact MemLp.of_bound (affineGradient c).continuous.aestronglyMeasurable C <|
    (ae_restrict_mem hΩ.measurableSet).mono fun x hx => hC ⟨x, subset_closure hx, rfl⟩

private def affineVelocityJets {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (c : ℝ) : VelocityJets Ω := by
  letI : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let A := affineGradient c
  let hU := memLp_affineVelocity hΩ hΩb c
  let hD : MemLp (fun _ : Cartesian => A) 2 (volume.restrict Ω) := memLp_const A
  refine ⟨(hU.toLp A, hD.toLp _), ?_⟩
  change WeakDerivative volume Ω (hU.toLp A) (hD.toLp _)
  have h := weakDerivative_fderiv (μ := volume) (Ω := Ω) A.contDiff
  have hDeriv : fderiv ℝ A = fun _ : Cartesian => A := funext fun _ => A.fderiv
  rw [hDeriv] at h
  exact weakDerivative_congr h hU.coeFn_toLp.symm hD.coeFn_toLp.symm

private theorem affineVelocityJets_gradient_ae {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (c : ℝ) :
    (affineVelocityJets hΩ hΩb c).val.2 =ᵐ[volume.restrict Ω] fun _ => affineGradient c := by
  let : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  exact (memLp_const (affineGradient c)).coeFn_toLp

/-- The affine velocity `x ↦ (c / 3) • x` in the cap space. -/
def affineCapVelocity {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (c : ℝ) :
    CapVelocity Ω :=
  (toVelocityJets Ω).symm (affineVelocityJets hΩ hΩb c)

theorem velocity_affineCapVelocity_ae {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (c : ℝ) :
    Lemma05CapHilbert.velocityProjection Ω (affineCapVelocity hΩ hΩb c) =ᵐ[volume.restrict Ω]
      fun x : Cartesian => (c / 3) • x := by
  rw [← toVelocityJets_fst, affineCapVelocity, ContinuousLinearEquiv.apply_symm_apply]
  exact (memLp_affineVelocity hΩ hΩb c).coeFn_toLp

theorem divergence_affineCapVelocity_ae {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (c : ℝ) :
    divergence Ω (affineCapVelocity hΩ hΩb c) =ᵐ[volume.restrict Ω] fun _ => c := by
  have h := divergence_ae (affineCapVelocity hΩ hΩb c)
  have hGrad : operatorGradientProjection Ω (affineCapVelocity hΩ hΩb c) =
      (affineVelocityJets hΩ hΩb c).val.2 := by
    rw [← toVelocityJets_snd, affineCapVelocity, ContinuousLinearEquiv.apply_symm_apply]
  rw [hGrad] at h
  exact h.trans ((affineVelocityJets_gradient_ae hΩ hΩb c).mono fun _ hx =>
    (congrArg divergenceOf hx).trans (divergenceOf_affineGradient c))

/-- A bounded mean-zero zero-trace lift yields a bounded right inverse on all L² data. -/
theorem exists_fullDivergenceLift_of_meanZero {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hΩne : Ω.Nonempty)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω)
    (hB : ∀ q, restrictedDivergence Ω (B q) = (q : ScalarLp Ω)) :
    ∃ E : ScalarLp Ω →L[ℝ] CapVelocity Ω, Function.RightInverse E (divergence Ω) := by
  let ν : Measure Cartesian := volume.restrict Ω
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let μ := l2IntegralCLM ν
  let c := (ν.real univ)⁻¹
  let hQ : MemLp (fun _ : Cartesian => c) 2 ν := memLp_const c
  let q₁ : ScalarLp Ω := hQ.toLp (fun _ => c)
  have hVol : 0 < ν.real univ := by
    rw [show ν = volume.restrict Ω from rfl, measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (hΩ.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
  have hq₁ : μ q₁ = 1 := by
    change l2IntegralCLM ν q₁ = 1
    rw [l2IntegralCLM_apply, integral_congr_ae hQ.coeFn_toLp, integral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hVol.ne'
  let E₀ : μ.ker →L[ℝ] CapVelocity Ω := (zeroTraceToCap Ω).comp B
  have hE₀ : ∀ q : μ.ker, divergence Ω (E₀ q) = (q : ScalarLp Ω) := by
    intro q
    let q₀ : meanZeroL2 Ω hΩb := q
    exact (divergence_zeroTraceToCap (B q₀)).trans (hB q₀)
  let mode := affineCapVelocity hΩ hΩb c
  have hMode : divergence Ω mode = q₁ := Lp.ext
    ((divergence_affineCapVelocity_ae hΩ hΩb c).trans hQ.coeFn_toLp.symm)
  exact ⟨fullDivergenceLift μ q₁ hq₁ E₀ mode,
    fullDivergenceLift_rightInverse (divergence Ω) μ q₁ hq₁ E₀ hE₀ mode hMode⟩

/-- The undeformed interior cap has a full divergence right inverse. -/
theorem exists_convexCap_fullDivergenceLift {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ E : ScalarLp U →L[ℝ] CapVelocity U, Function.RightInverse E (divergence U) := by
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hUne hConv
  exact exists_fullDivergenceLift_of_meanZero hU hUb hUne B hB

/-- A smooth chart of the fixed convex cap has a full divergence right inverse. -/
theorem exists_chartCap_fullDivergenceLift (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ E : ScalarLp (F '' U) →L[ℝ] CapVelocity (F '' U),
      Function.RightInverse E (divergence (F '' U)) := by
  have hV : IsOpen (F '' U) := F.isOpenMap _ hU
  obtain ⟨hVb, B, hB⟩ := Lemma05CapFirstKorn.exists_chartCap_meanZeroDivergenceLift F hF hI hU hUb hUne hConv
  exact exists_fullDivergenceLift_of_meanZero hV hVb (hUne.image F) B hB

/-- The boundary chart is the Cartesian shear by the height function. -/
theorem exists_shearedCap_fullDivergenceLift {a : Transverse → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ E : ScalarLp (shear a '' U) →L[ℝ] CapVelocity (shear a '' U),
      Function.RightInverse E (divergence (shear a '' U)) := by
  refine exists_chartCap_fullDivergenceLift (shearHomeomorph ha) ?_ ?_ hU hUb hUne hConv
  · exact contDiff_shear (ha.of_le (by simp))
  · exact contDiff_unshear (ha.of_le (by simp))

end

end DropFormation.Manuscript.AppA.Lemma05CapDivergence
