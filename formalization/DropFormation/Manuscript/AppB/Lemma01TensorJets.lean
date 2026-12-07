import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Orthogonal pullback of the spatial jets in Lemma B.1

Before averaging, each orthogonal pullback acts on every spatial jet by an
isometry. The same action on the continuous extensions gives the equality
of the closed-patch Hölder norms for the individual pullbacks.
-/

namespace DropFormation.Manuscript.AppB.Lemma01TensorJets

open Set Lemma01TensorAverage

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compose each input with `A` and the output with `B`. -/
def spatialJetPullback (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F) (j : ℕ) :
    SpatialJet E F j ≃ₗᵢ[ℝ] SpatialJet E F j where
  toLinearEquiv := ((ContinuousLinearEquiv.continuousMultilinearMapCongrLeft F
    (fun _ : Fin j => A.toContinuousLinearEquiv)).trans
      (B.toContinuousLinearEquiv.continuousMultilinearMapCongrRight (fun _ : Fin j => E))).toLinearEquiv
  norm_map' := fun T => by
    change ‖B.toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
      (T.compContinuousLinearMap (fun _ => (A : E →L[ℝ] E)))‖ = ‖T‖
    rw [B.toLinearIsometry.norm_compContinuousMultilinearMap,
      ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv T (fun _ => A)]

theorem spatialJetPullback_eq (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F) {j : ℕ} (T : SpatialJet E F j) :
    spatialJetPullback A B j T =
      (B : F →L[ℝ] F).compContinuousMultilinearMap
        (T.compContinuousLinearMap fun _ => (A : E →L[ℝ] E)) := rfl

@[simp] theorem spatialJetPullback_apply (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F)
    {j : ℕ} (T : SpatialJet E F j) (v : Fin j → E) :
    spatialJetPullback A B j T v = B (T fun i => A (v i)) := rfl

theorem mem_closure_iff_of_preserves (A : E ≃ₗᵢ[ℝ] E) {U : Set E}
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (x : E) : A x ∈ closure U ↔ x ∈ closure U := by
  have hPre : A ⁻¹' U = U := Set.ext hA
  change x ∈ A.toHomeomorph ⁻¹' closure U ↔ x ∈ closure U
  rw [A.toHomeomorph.preimage_closure, show A.toHomeomorph ⁻¹' U = U from hPre]

/-- An isometry preserving the open patch also transports its closed jet extensions. -/
def closedPatchJetsPullback {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k)
    (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F) (hA : ∀ x, A x ∈ U ↔ x ∈ U) :
    ClosedPatchJets U (fun x => B (f (A x))) k where
  isOpen := J.isOpen
  contDiffOn := by
    have hPre : A ⁻¹' U = U := Set.ext hA
    have h := J.contDiffOn.comp_continuousLinearMap (A : E →L[ℝ] E)
    change ContDiffOn ℝ k (fun x => f (A x)) (A ⁻¹' U) at h
    rw [hPre] at h
    exact h.continuousLinearMap_comp (B : F →L[ℝ] F)
  jet j x := spatialJetPullback A B j (J.jet j (A x))
  agree := by
    intro j hj x hx
    have hAx := (hA x).2 hx
    have hPre : A ⁻¹' U = U := Set.ext hA
    have hRight := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f J.isOpen.uniqueDiffOn hAx j
    change iteratedFDerivWithin ℝ j (fun y => f (A y)) (A ⁻¹' U) x =
      (iteratedFDerivWithin ℝ j f U (A x)).compContinuousLinearMap (fun _ => (A : E →L[ℝ] E)) at hRight
    rw [hPre] at hRight
    have hLeft := B.toContinuousLinearEquiv.iteratedFDerivWithin_comp_left
      (fun y => f (A y)) J.isOpen.uniqueDiffOn hx j
    change iteratedFDerivWithin ℝ j (fun y => B (f (A y))) U x =
      (B : F →L[ℝ] F).compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ j (fun y => f (A y)) U x) at hLeft
    change spatialJetPullback A B j (J.jet j (A x)) =
      iteratedFDerivWithin ℝ j (fun y => B (f (A y))) U x
    rw [J.agree j hj hAx, spatialJetPullback_eq, hLeft, hRight]
  continuous := fun j hj => (spatialJetPullback A B j).continuous.comp_continuousOn
    ((J.continuous j hj).comp A.continuous.continuousOn
      (fun x hx => (mem_closure_iff_of_preserves A hA x).2 hx))

@[simp] theorem closedPatchJetsPullback_jet {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (j : ℕ) (x : E) :
    (closedPatchJetsPullback J A B hA).jet j x = spatialJetPullback A B j (J.jet j (A x)) := rfl

theorem holderBound_closedPatchJetsPullback {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H)
    (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F) (hA : ∀ x, A x ∈ U ↔ x ∈ U) :
    (closedPatchJetsPullback J A B hA).HolderBound β M H := by
  refine ⟨hJ.M_nonneg, hJ.H_nonneg, ?_, ?_⟩
  · intro j hj x hx
    rw [closedPatchJetsPullback_jet, LinearIsometryEquiv.norm_map]
    exact hJ.jet_le j hj (A x) ((mem_closure_iff_of_preserves A hA x).2 hx)
  · intro x hx y hy hxy
    rw [closedPatchJetsPullback_jet, closedPatchJetsPullback_jet, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map, ← A.isometry.dist_eq x y]
    exact hJ.increment_le (A x) ((mem_closure_iff_of_preserves A hA x).2 hx)
      (A y) ((mem_closure_iff_of_preserves A hA y).2 hy) (fun h => hxy (A.injective h))

theorem jetSup_closedPatchJetsPullback_eq {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (j : ℕ) :
    (closedPatchJetsPullback J A B hA).jetSup j = J.jetSup j := by
  simp only [ClosedPatchJets.jetSup, closedPatchJetsPullback_jet, LinearIsometryEquiv.norm_map]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A x, (mem_closure_iff_of_preserves A hA x).2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : A (A.symm x) ∈ closure U := by simpa only [LinearIsometryEquiv.apply_symm_apply] using hx
    refine ⟨A.symm x, (mem_closure_iff_of_preserves A hA (A.symm x)).1 hx', ?_⟩
    change ‖J.jet j (A (A.symm x))‖ = ‖J.jet j x‖
    rw [LinearIsometryEquiv.apply_symm_apply]

theorem holderSeminorm_closedPatchJetsPullback_eq {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (β : ℝ) :
    (closedPatchJetsPullback J A B hA).holderSeminorm β = J.holderSeminorm β := by
  unfold ClosedPatchJets.holderSeminorm
  congr 1
  ext q
  simp only [ClosedPatchJets.highestQuotients, mem_ofPred_eq, closedPatchJetsPullback_jet,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hq⟩
    refine ⟨A x, (mem_closure_iff_of_preserves A hA x).2 hx, A y,
      (mem_closure_iff_of_preserves A hA y).2 hy, fun h => hxy (A.injective h), ?_⟩
    rw [A.isometry.dist_eq]
    exact hq
  · rintro ⟨x, hx, y, hy, hxy, hq⟩
    have hx' : A (A.symm x) ∈ closure U := by simpa only [LinearIsometryEquiv.apply_symm_apply] using hx
    have hy' : A (A.symm y) ∈ closure U := by simpa only [LinearIsometryEquiv.apply_symm_apply] using hy
    refine ⟨A.symm x, (mem_closure_iff_of_preserves A hA (A.symm x)).1 hx', A.symm y,
      (mem_closure_iff_of_preserves A hA (A.symm y)).1 hy', fun h => hxy (A.symm.injective h), ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, A.symm.isometry.dist_eq]
    exact hq

theorem holderNorm_closedPatchJetsPullback_eq {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (A : E ≃ₗᵢ[ℝ] E) (B : F ≃ₗᵢ[ℝ] F)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (β : ℝ) :
    (closedPatchJetsPullback J A B hA).holderNorm β = J.holderNorm β := by
  simp only [ClosedPatchJets.holderNorm, jetSup_closedPatchJetsPullback_eq,
    holderSeminorm_closedPatchJetsPullback_eq]

def tensorConjugationIsometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) : Tensor ≃ₗᵢ[ℝ] Tensor where
  toLinearEquiv := (tensorConjugation A).toLinearEquiv
  norm_map' := norm_tensorConjugation A

/-- The closed tensor jets of one orthogonal pullback of the flux. -/
def tensorClosedPatchJetsPullback {U : Set Cartesian} {Φ : Cartesian → Tensor} {k : ℕ}
    (J : ClosedPatchJets U Φ k) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) : ClosedPatchJets U (fun x => tensorConjugation A (Φ (A x))) k :=
  closedPatchJetsPullback J A (tensorConjugationIsometry A) hA

theorem holderNorm_tensorClosedPatchJetsPullback_eq {U : Set Cartesian} {Φ : Cartesian → Tensor} {k : ℕ}
    (J : ClosedPatchJets U Φ k) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hA : ∀ x, A x ∈ U ↔ x ∈ U) (β : ℝ) :
    (tensorClosedPatchJetsPullback J A hA).holderNorm β = J.holderNorm β :=
  holderNorm_closedPatchJetsPullback_eq J A (tensorConjugationIsometry A) hA β

end

end DropFormation.Manuscript.AppB.Lemma01TensorJets
