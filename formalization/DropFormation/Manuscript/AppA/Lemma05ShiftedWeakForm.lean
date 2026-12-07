import DropFormation.Manuscript.AppA.Lemma05CapHilbert
import DropFormation.Manuscript.AppA.Lemma05MixedInverse
import DropFormation.Manuscript.AppA.Lemma05ShiftCoercivity

/-!
# The shifted weak Stokes form on the physical cap

The form pairs the symmetric velocity gradients and the velocities with
the cutoff weight. Its pressure functional uses the trace of the weak
gradient. Shifted Korn coercivity and a divergence lift give the bounded
mixed inverse on this cap.
-/

namespace DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm

open MeasureTheory ContinuousLinearMap InnerProductSpace
open Lemma05CapHilbert Lemma05ShiftCoercivity Lemma05MixedInverse
open Lemma03PhysicalGradient AppC.Lemma02Stress
open scoped ENNReal InnerProductSpace

noncomputable section

variable {Ω : Set Cartesian} {ρ : Cartesian → ℝ}

private def innerAlong {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : V →L[ℝ] H) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ V H ℝ).flip R).comp ((innerSL ℝ).comp R)

private theorem innerAlong_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : V →L[ℝ] H) (u v : V) :
    innerAlong R u v = ⟪R u, R v⟫_ℝ := rfl

def capStrain (Ω : Set Cartesian) : CapVelocity Ω →L[ℝ] FrobeniusLp Ω :=
  (frobeniusStrainProjection Ω).comp (toVelocityJets Ω).toContinuousLinearMap

def capShift (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω)) :
    CapVelocity Ω →L[ℝ] Lemma02WeakH1Closed.VelocityLp Ω :=
  (shiftProjection hρ).comp (toVelocityJets Ω).toContinuousLinearMap

def shiftedForm (η : ℝ) (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω)) :
    CapVelocity Ω →L[ℝ] CapVelocity Ω →L[ℝ] ℝ :=
  (2 * η) • innerAlong (capStrain Ω) + innerAlong (capShift hρ)

theorem shiftedForm_apply (η : ℝ) (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (u v : CapVelocity Ω) :
    shiftedForm η hρ u v = 2 * η * ⟪capStrain Ω u, capStrain Ω v⟫_ℝ +
      ⟪capShift hρ u, capShift hρ v⟫_ℝ := by
  simp only [shiftedForm, add_apply, smul_apply, innerAlong_apply, smul_eq_mul]

theorem frobeniusInner_eq_pairing (D E : Cartesian →L[ℝ] Cartesian) :
    ⟪cartesianFrobenius D, cartesianFrobenius E⟫_ℝ = frobeniusPairing D E := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

theorem strain_pairing_strain (D E : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (strain D) (strain E) = frobeniusPairing (strain D) E := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1
  change (∑ j, ⟪strain D (e j), strain E (e j)⟫_ℝ) = ∑ j, ⟪strain D (e j), E (e j)⟫_ℝ
  have hEntry (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
      strain A (e j) i = (A (e j) i + A (e i) j) / 2 :=
    Lemma02Korn.strain_entry A i j
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hEntry, Real.inner_apply]
  ring

/-- The physical stress and shift integrals of the cap form. -/
theorem shiftedForm_eq_integrals (η : ℝ)
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x) (u v : CapVelocity Ω) :
    shiftedForm η hρ u v = 2 * η *
      (∫ x in Ω, frobeniusPairing (strain (operatorGradientProjection Ω u x))
        (operatorGradientProjection Ω v x)) +
      ∫ x in Ω, ρ x * ⟪velocityProjection Ω u x, velocityProjection Ω v x⟫_ℝ := by
  have hS : ⟪capStrain Ω u, capStrain Ω v⟫_ℝ =
      ∫ x in Ω, frobeniusPairing (strain (operatorGradientProjection Ω u x))
        (operatorGradientProjection Ω v x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [frobeniusStrainProjection_ae (toVelocityJets Ω u),
      frobeniusStrainProjection_ae (toVelocityJets Ω v)] with x hu hv
    change ⟪frobeniusStrainProjection Ω (toVelocityJets Ω u) x,
      frobeniusStrainProjection Ω (toVelocityJets Ω v) x⟫_ℝ = _
    simp only [hu, hv, frobeniusInner_eq_pairing, strain_pairing_strain, toVelocityJets_snd]
  have hR : ⟪capShift hρ u, capShift hρ v⟫_ℝ =
      ∫ x in Ω, ρ x * ⟪velocityProjection Ω u x, velocityProjection Ω v x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [shiftProjection_ae hρ (toVelocityJets Ω u),
      shiftProjection_ae hρ (toVelocityJets Ω v)] with x hu hv
    change ⟪shiftProjection hρ (toVelocityJets Ω u) x,
      shiftProjection hρ (toVelocityJets Ω v) x⟫_ℝ = _
    simp only [hu, hv, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (hNonneg x), toVelocityJets_fst]
  exact (shiftedForm_apply η hρ u v).trans (congrArg₂ (fun a b : ℝ => 2 * η * a + b) hS hR)

theorem shiftedForm_apply_self (η : ℝ)
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x) (v : CapVelocity Ω) :
    shiftedForm η hρ v v =
      (2 * η) * (∫ x in Ω, strainDensity (operatorGradientProjection Ω v x)) +
      ∫ x in Ω, ρ x * ‖velocityProjection Ω v x‖ ^ 2 := by
  simp only [shiftedForm_apply, real_inner_self_eq_norm_sq]
  change (2 * η) * ‖frobeniusStrainProjection Ω (toVelocityJets Ω v)‖ ^ 2 +
    ‖shiftProjection hρ (toVelocityJets Ω v)‖ ^ 2 = _
  simp only [norm_frobeniusStrainProjection_sq, norm_shiftProjection_sq hρ hNonneg,
    toVelocityJets_fst, toVelocityJets_snd]

theorem pressure_pair_eq_integral (p : Lemma02ZeroTrace.ScalarLp Ω) (v : CapVelocity Ω) :
    ⟪p, divergence Ω v⟫_ℝ =
      ∫ x in Ω, p x * divergenceOf (operatorGradientProjection Ω v x) := by
  rw [L2.inner_def]
  exact integral_congr_ae ((divergence_ae v).mono fun x hx => by
    change ⟪p x, divergence Ω v x⟫_ℝ = p x * divergenceOf (operatorGradientProjection Ω v x)
    exact (Real.inner_apply _ _).trans (congrArg (fun d : ℝ => p x * d) hx))

/-- Shifted Korn coercivity in the actual Hilbert cap norm. -/
theorem shiftedForm_isCoerciveOnKernel {η : ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x)
    (hKorn : ∃ c > 0, ∀ v : Lemma02WeakH1Closed.VelocityJets Ω, c * ‖v‖ ^ 2 ≤
      (2 * η) * (∫ x in Ω, strainDensity (v.val.2 x)) +
        ∫ x in Ω, ρ x * ‖v.val.1 x‖ ^ 2) :
    S07.Lemma02Variational.CoerciveOnKernel (shiftedForm η hρ) (divergence Ω) := by
  obtain ⟨c, hc, h⟩ := hKorn
  refine ⟨c / 4, by positivity, fun v _ => ?_⟩
  rw [shiftedForm_apply_self η hρ hNonneg]
  have hNorm := pow_le_pow_left₀ (norm_nonneg v) (norm_le_two_norm_toVelocityJets v) 2
  calc
    c / 4 * ‖v‖ * ‖v‖ = c / 4 * ‖v‖ ^ 2 := by ring
    _ ≤ c / 4 * (2 * ‖toVelocityJets Ω v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ = c * ‖toVelocityJets Ω v‖ ^ 2 := by ring
    _ ≤ _ := h (toVelocityJets Ω v)

/-- The bounded mixed inverse for the physical cap, with the actual stress sign. -/
def physicalCapMixedInverse {η : ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (E : Lemma02ZeroTrace.ScalarLp Ω →L[ℝ] CapVelocity Ω)
    (hE : Function.RightInverse E (divergence Ω))
    (hCoercive : S07.Lemma02Variational.CoerciveOnKernel (shiftedForm η hρ) (divergence Ω)) :
    ((CapVelocity Ω →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp Ω) ≃L[ℝ]
      (CapVelocity Ω × Lemma02ZeroTrace.ScalarLp Ω) :=
  mixedInverse (shiftedForm η hρ) (divergence Ω) E hE hCoercive

end

end DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
