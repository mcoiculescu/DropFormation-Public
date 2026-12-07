import DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# The periodic viscous form in Lemma 7.2

The symmetric part of the physical weak gradient is a Frobenius-valued
L² field on the quotient tube. Its inner product gives the viscous stress
pairing, and the axial translation has zero strain.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicStrain

open ContinuousLinearMap InnerProductSpace MeasureTheory
open AppA.Lemma01PeriodicAxialMode AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open AppA.Lemma01ZeroTraceGraph AppA.Lemma03PhysicalGradient AppC.Lemma02Stress
open scoped InnerProductSpace

noncomputable section

private def strainOfEntries : FrobeniusGradient →L[ℝ] FrobeniusGradient :=
  let A := Cartesian →L[ℝ] Cartesian
  let adjoint := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)
  let realAdjoint : A →L[ℝ] A :=
    { toFun := adjoint
      map_add' := map_add adjoint
      map_smul' := fun r D ↦ by
        change adjoint (r • D) = r • adjoint D
        simpa only [starRingEnd_apply, star_trivial] using map_smulₛₗ adjoint r D
      cont := adjoint.continuous }
  cartesianFrobenius.toContinuousLinearMap.comp
    (((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A + realAdjoint)).comp gradientOperator)

private theorem strainOfEntries_apply (D : FrobeniusGradient) :
    strainOfEntries D = cartesianFrobenius (strain (gradientOperator D)) := rfl

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- The physical symmetric gradient in the quotient tube. -/
def periodicStrain (hc : Continuous h) :
    periodicH1Graph hc →L[ℝ] Lp FrobeniusGradient 2 (volume.restrict (tube h)) :=
  (strainOfEntries.compLpL 2 (volume.restrict (tube h))).comp
    ((WithLp.sndL 2 ℝ _ _).comp (periodicH1Graph hc).subtypeL)

theorem periodicStrain_coeFn (hc : Continuous h) (u : periodicH1Graph hc) :
    periodicStrain hc u =ᵐ[volume.restrict (tube h)] fun x ↦
      cartesianFrobenius (strain (gradientOperator ((u : PeriodicSobolevJet h).snd x))) := by
  change (strainOfEntries.compLpL 2 (volume.restrict (tube h)))
    (u : PeriodicSobolevJet h).snd =ᵐ[volume.restrict (tube h)] _
  simpa only [strainOfEntries_apply] using
    strainOfEntries.coeFn_compLpL ((u : PeriodicSobolevJet h).snd)

@[simp] theorem periodicStrain_axialTranslation (hc : Continuous h) :
    periodicStrain hc (periodicAxialTranslation hc) = 0 := by
  change (strainOfEntries.compLpL 2 (volume.restrict (tube h)))
    ((periodicAxialTranslation hc : periodicH1Graph hc) : PeriodicSobolevJet h).snd = 0
  rw [periodicAxialTranslation_snd, map_zero]

private def strainInnerForm {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (S : V →L[ℝ] G) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ V G ℝ).flip S).comp ((innerSL ℝ).comp S)

/-- The continuous bilinear form of the physical viscous stress. -/
def periodicViscousForm (hc : Continuous h) (η : ℝ) :
    periodicH1Graph hc →L[ℝ] periodicH1Graph hc →L[ℝ] ℝ :=
  (2 * η) • strainInnerForm (periodicStrain hc)

theorem periodicViscousForm_apply (hc : Continuous h) (η : ℝ) (u v : periodicH1Graph hc) :
    periodicViscousForm hc η u v = 2 * η * ⟪periodicStrain hc u, periodicStrain hc v⟫_ℝ :=
  rfl

private theorem frobeniusInner_eq_pairing (D E : Cartesian →L[ℝ] Cartesian) :
    ⟪cartesianFrobenius D, cartesianFrobenius E⟫_ℝ = frobeniusPairing D E := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

private theorem strain_pairing_strain (D E : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (strain D) (strain E) = frobeniusPairing (strain D) E := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1
  change (∑ j, ⟪strain D (e j), strain E (e j)⟫_ℝ) = ∑ j, ⟪strain D (e j), E (e j)⟫_ℝ
  have hEntry (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
      strain A (e j) i = (A (e j) i + A (e i) j) / 2 :=
    AppA.Lemma02Korn.strain_entry A i j
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hEntry, Real.inner_apply]
  ring

/-- The viscous term in the weak stress equation, integrated over one period. -/
theorem periodicViscousForm_eq_integral (hc : Continuous h) (η : ℝ)
    (u v : periodicH1Graph hc) :
    periodicViscousForm hc η u v = 2 * η *
      (∫ x in tube h,
        frobeniusPairing (strain (gradientOperator ((u : PeriodicSobolevJet h).snd x)))
          (gradientOperator ((v : PeriodicSobolevJet h).snd x))) := by
  rw [periodicViscousForm_apply, L2.inner_def]
  apply congrArg (fun z : ℝ ↦ 2 * η * z)
  apply integral_congr_ae
  filter_upwards [periodicStrain_coeFn hc u, periodicStrain_coeFn hc v] with x hu hv
  simp only [hu, hv, frobeniusInner_eq_pairing, strain_pairing_strain]

theorem periodicViscousForm_self (hc : Continuous h) (η : ℝ) (u : periodicH1Graph hc) :
    periodicViscousForm hc η u u = 2 * η * ‖periodicStrain hc u‖ ^ 2 := by
  rw [periodicViscousForm_apply, real_inner_self_eq_norm_sq]

theorem periodicViscousForm_self_eq_integral (hc : Continuous h) (η : ℝ) (u : periodicH1Graph hc) :
    periodicViscousForm hc η u u = 2 * η *
      (∫ x in tube h, strainDensity (gradientOperator ((u : PeriodicSobolevJet h).snd x))) := by
  rw [periodicViscousForm_eq_integral]
  apply congrArg (fun z : ℝ ↦ 2 * η * z)
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    let A := gradientOperator ((u : PeriodicSobolevJet h).snd x)
    change frobeniusPairing (strain A) A = strainDensity A
    rw [← strain_pairing_strain A A, frobeniusPairing, strainDensity, gradientDensity]
    simp only [real_inner_self_eq_norm_sq]

@[simp] theorem periodicViscousForm_axialTranslation_right (hc : Continuous h) (η : ℝ)
    (u : periodicH1Graph hc) : periodicViscousForm hc η u (periodicAxialTranslation hc) = 0 := by
  rw [periodicViscousForm_apply, periodicStrain_axialTranslation, inner_zero_right, mul_zero]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicStrain
