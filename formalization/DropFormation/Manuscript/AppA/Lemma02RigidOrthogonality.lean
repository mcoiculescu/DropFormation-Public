import DropFormation.Manuscript.AppA.Lemma02Orthogonal
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma02WeakRigid
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness

/-!
# Orthogonal Korn estimate on a fixed domain

The closed constraint is the genuine L² orthogonality to each affine rigid
velocity. Weak rigidity reduces a strain-null field in the constraint space
to its own orthogonality test.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality

open Lemma02Korn Lemma02Orthogonal Lemma02WeakH1Closed Lemma02WeakRigid Lemma02ZeroTrace
  Lemma03PhysicalH1 Lemma03WeakUniqueness

noncomputable section

/-- The strain of the L² weak derivative on the physical domain. -/
def strainProjection (Ω : Set Cartesian) : VelocityJets Ω →L[ℝ] GradientLp Ω :=
  (strainLp Ω).comp ((snd ℝ (VelocityLp Ω) (GradientLp Ω)).domRestrict (weakH1Jets volume Ω))

theorem strainProjection_eq_zero_iff {Ω : Set Cartesian} (j : VelocityJets Ω) :
    strainProjection Ω j = 0 ↔ ∀ᵐ x ∂volume.restrict Ω, strain (j.val.2 x) = 0 := by
  have hS := strainLp_ae Ω j.val.2
  have h0 := Lp.coeFn_zero (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω)
  change strainLp Ω j.val.2 = 0 ↔ _
  constructor
  · intro h
    rw [h] at hS
    exact hS.symm.trans h0
  · intro h
    have h' : (fun x => strain (j.val.2 x)) =ᵐ[volume.restrict Ω]
        (0 : Cartesian → Cartesian →L[ℝ] Cartesian) := h
    exact Lp.ext (hS.trans (h'.trans h0.symm))

/-- A rigid velocity class is represented by an affine map with zero strain. -/
def RigidVelocity (Ω : Set Cartesian) :=
  {r : VelocityLp Ω // ∃ (A : Cartesian →L[ℝ] Cartesian) (b : Cartesian),
    strain A = 0 ∧ r =ᵐ[volume.restrict Ω] fun x => A x + b}

private def rigidPairing (Ω : Set Cartesian) (r : RigidVelocity Ω) :
    VelocityJets Ω →L[ℝ] ℝ :=
  (innerSL ℝ r.val).comp (velocityProjection Ω)

/-- The physical weak H¹ fields orthogonal to all L² rigid velocities. -/
def rigidOrthogonal (Ω : Set Cartesian) : Submodule ℝ (VelocityJets Ω) :=
  ⨅ r : RigidVelocity Ω, (rigidPairing Ω r).ker

theorem mem_rigidOrthogonal_iff {Ω : Set Cartesian} (j : VelocityJets Ω) :
    j ∈ rigidOrthogonal Ω ↔ ∀ r : RigidVelocity Ω, ⟪r.val, j.val.1⟫_ℝ = 0 := by
  rw [rigidOrthogonal, Submodule.mem_iInf]
  change (∀ r : RigidVelocity Ω, innerSL ℝ r.val j.val.1 = 0) ↔ _
  simp only [innerSL_apply_apply]

instance completeSpace_rigidOrthogonal (Ω : Set Cartesian) : CompleteSpace (rigidOrthogonal Ω) := by
  have hClosed : IsClosed (rigidOrthogonal Ω : Set (VelocityJets Ω)) := by
    rw [rigidOrthogonal, Submodule.coe_iInf]
    exact isClosed_iInter fun r => (rigidPairing Ω r).isClosed_ker
  exact hClosed.isComplete.completeSpace_coe

set_option maxHeartbeats 1000000 in
/-- Weak rigidity makes the strain injective on the physical orthogonal subspace. -/
theorem rigidOrthogonal_eq_zero_of_strain_eq_zero {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hConn : IsConnected Ω) (j : rigidOrthogonal Ω) (hStrain : strainProjection Ω j.val = 0) :
    j = 0 := by
  have hD := (strainProjection_eq_zero_iff j.val).mp hStrain
  obtain ⟨A, b, hA, hAffine, _⟩ := exists_rigid_of_weak_strain_zero hΩ hConn
    (Lp.memLp j.val.val.1) (Lp.memLp j.val.val.2) j.val.property hD
  let r : RigidVelocity Ω := ⟨j.val.val.1, A, b, hA, hAffine⟩
  have horth := (mem_rigidOrthogonal_iff j.val).mp j.property r
  have hvel : j.val.val.1 = 0 := by
    change ⟪j.val.val.1, j.val.val.1⟫_ℝ = 0 at horth
    simpa only [inner_self_eq_zero] using horth
  apply Subtype.ext
  apply weakH1Jets_value_injective hΩ
  exact hvel

set_option maxHeartbeats 1000000 in
/-- The first Korn estimate and compact L² embedding imply the orthogonal estimate
on the actual weak H¹ space. -/
theorem exists_orthogonal_korn {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hCompact : IsCompactOperator (velocityProjection Ω)) {C : ℝ} (hC : 0 < C)
    (hFirst : ∀ j : VelocityJets Ω, ‖j.val.1‖ + ‖j.val.2‖ ≤
      C * (‖strainProjection Ω j‖ + ‖j.val.1‖)) :
    ∃ B > 0, ∀ j : VelocityJets Ω, j ∈ rigidOrthogonal Ω →
      ‖j.val.1‖ + ‖j.val.2‖ ≤ B * ‖strainProjection Ω j‖ := by
  let J := (velocityProjection Ω).domRestrict (rigidOrthogonal Ω)
  let D := (strainProjection Ω).domRestrict (rigidOrthogonal Ω)
  have hJ : IsCompactOperator J := hCompact.comp_clm (rigidOrthogonal Ω).subtypeL
  have hK (j : rigidOrthogonal Ω) : ‖j‖ ≤ C * (‖D j‖ + ‖J j‖) := by
    exact (max_le (le_add_of_nonneg_right (norm_nonneg j.val.val.2))
      (le_add_of_nonneg_left (norm_nonneg j.val.val.1))).trans (hFirst j.val)
  obtain ⟨B, hB, hb⟩ := exists_norm_le_strain D J hJ hC hK
    (fun j hj => rigidOrthogonal_eq_zero_of_strain_eq_zero hΩ hConn j hj)
  refine ⟨2 * B, mul_pos (by norm_num) hB, fun j hj => ?_⟩
  have hs := hb ⟨j, hj⟩
  change max ‖j.val.1‖ ‖j.val.2‖ ≤ B * ‖strainProjection Ω j‖ at hs
  linarith only [add_le_add ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs)]

end

end DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality
