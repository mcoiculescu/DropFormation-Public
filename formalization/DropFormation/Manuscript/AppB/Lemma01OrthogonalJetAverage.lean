import DropFormation.Manuscript.AppB.Lemma01JetAverage
import DropFormation.Manuscript.AppB.Lemma01TensorJets
import DropFormation.Manuscript.AppB.Lemma01VectorAverage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closed Hölder jets of the orthogonal averages in Lemma B.1

The rotation average preserves all the closed jet bounds. Reflection
preserves each bound and the half-sum retains the same budgets. These
operations apply to the vector force and to the tensor flux.
-/

namespace DropFormation.Manuscript.AppB.Lemma01OrthogonalJetAverage

open Set
open Lemma01OrthogonalAction Lemma01JetAverage Lemma01TensorJets
open Lemma01TensorAverage Lemma01VectorAverage
open ScreenedPressureSlab (unitSlab)
open scoped ContDiff

noncomputable section

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In finite-dimensional input spaces, continuity of the evaluations gives operator continuity. -/
theorem continuousOn_spatialJet_of_eval [FiniteDimensional ℝ E] [TopologicalSpace X] {D : Set X}
    {j : ℕ} (g : X → SpatialJet E F j)
    (h : ∀ v : Fin j → E, ContinuousOn (fun p => g p v) D) : ContinuousOn g D := by
  induction j with
  | zero =>
    let C := continuousMultilinearCurryFin0 ℝ E F
    have hc : ContinuousOn (fun p => C (g p)) D := h 0
    have hc' : ContinuousOn (fun p => C.symm (C (g p))) D :=
      C.symm.continuous.comp_continuousOn hc
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hc'
  | succ j ih =>
    let C := curryJet (E := E) (F := F) j
    have hc : ContinuousOn (fun p => C (g p)) D := by
      apply continuousOn_clm_apply.mpr
      intro y
      exact ih (fun p => C (g p) y) (fun v => h (Fin.cons y v))
    have hc' : ContinuousOn (fun p => C.symm (C (g p))) D :=
      C.symm.continuous.comp_continuousOn hc
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hc'

/-- Closed jets of the average of two fields on the same patch. -/
def halfSumJets {U : Set E} {f g : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (K : ClosedPatchJets U g k) :
    ClosedPatchJets U (fun x => (1 / 2 : ℝ) • (f x + g x)) k where
  isOpen := J.isOpen
  contDiffOn := (J.contDiffOn.add K.contDiffOn).const_smul (1 / 2 : ℝ)
  jet j x := (1 / 2 : ℝ) • (J.jet j x + K.jet j x)
  agree := by
    intro j hj x hx
    have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    have hf := J.contDiffOn.of_le hj' x hx
    have hg := K.contDiffOn.of_le hj' x hx
    have hu : UniqueDiffOn ℝ U := J.isOpen.uniqueDiffOn
    have hSum : iteratedFDerivWithin ℝ j (fun y => f y + g y) U x =
        iteratedFDerivWithin ℝ j f U x + iteratedFDerivWithin ℝ j g U x :=
      iteratedFDerivWithin_add_apply hf hg hu hx
    change (1 / 2 : ℝ) • (J.jet j x + K.jet j x) =
      iteratedFDerivWithin ℝ j ((1 / 2 : ℝ) • (fun y => f y + g y)) U x
    rw [iteratedFDerivWithin_const_smul_apply (hf.add hg) hu hx, hSum, J.agree j hj hx, K.agree j hj hx]
  continuous := fun j hj => ((J.continuous j hj).add (K.continuous j hj)).const_smul (1 / 2 : ℝ)

private theorem norm_half_add_le {f g : F} {C : ℝ} (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ C) :
    ‖(1 / 2 : ℝ) • (f + g)‖ ≤ C := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖f‖ + ‖g‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (C + C) := mul_le_mul_of_nonneg_left (add_le_add hf hg) (by norm_num)
    _ = C := by ring

theorem holderBound_halfSumJets {U : Set E} {f g : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {K : ClosedPatchJets U g k} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) (hK : K.HolderBound β M H) :
    (halfSumJets J K).HolderBound β M H := by
  refine ⟨hJ.M_nonneg, hJ.H_nonneg, ?_, ?_⟩
  · intro j hj x hx
    exact norm_half_add_le (hJ.jet_le j hj x hx) (hK.jet_le j hj x hx)
  · intro x hx y hy hxy
    change ‖(1 / 2 : ℝ) • (J.jet k x + K.jet k x) -
      (1 / 2 : ℝ) • (J.jet k y + K.jet k y)‖ ≤ H * dist x y ^ β
    rw [← smul_sub (1 / 2 : ℝ) (J.jet k x + K.jet k x) (J.jet k y + K.jet k y), add_sub_add_comm]
    exact norm_half_add_le (hJ.increment_le x hx y hy hxy) (hK.increment_le x hx y hy hxy)

variable {h : ℝ → ℝ} {a : ℝ} {f : Cartesian → F} {k : ℕ}
  (J : ClosedPatchJets (unitSlab h a) f k) (B : Real.Angle → F ≃ₗᵢ[ℝ] F)
  (hB : Continuous (fun p : Real.Angle × F => B p.1 p.2))

private def rotationJets (θ : Real.Angle) :
    ClosedPatchJets (unitSlab h a) (fun x => B θ (f (rotation θ x))) k :=
  closedPatchJetsPullback J (rotation θ) (B θ) (rotation_mem_unitSlab θ h a)

include hB in
private theorem continuousOn_rotationJets (j : ℕ) (hj : j ≤ k) :
    ContinuousOn (fun p : Cartesian × Real.Angle => (rotationJets J B p.2).jet j p.1)
      (closure (unitSlab h a) ×ˢ (univ : Set Real.Angle)) := by
  let D := closure (unitSlab h a) ×ˢ (univ : Set Real.Angle)
  apply continuousOn_spatialJet_of_eval
  intro v
  have hOrbit : Continuous (fun p : Cartesian × Real.Angle => rotation p.2 p.1) :=
    continuous_rotation_uncurry.comp (continuous_snd.prodMk continuous_fst)
  have hJet : ContinuousOn (fun p : Cartesian × Real.Angle => J.jet j (rotation p.2 p.1)) D :=
    (J.continuous j hj).comp hOrbit.continuousOn (fun p hp =>
      (mem_closure_iff_of_preserves (rotation p.2) (rotation_mem_unitSlab p.2 h a) p.1).2 hp.1)
  have hInputs : Continuous (fun p : Cartesian × Real.Angle => fun i : Fin j => rotation p.2 (v i)) := by
    apply continuous_pi
    intro i
    exact continuous_rotation_uncurry.comp (continuous_snd.prodMk continuous_const)
  have hEval : ContinuousOn (fun p : Cartesian × Real.Angle =>
      J.jet j (rotation p.2 p.1) (fun i => rotation p.2 (v i))) D :=
    hJet.eval hInputs.continuousOn
  change ContinuousOn (fun p : Cartesian × Real.Angle =>
      B p.2 (J.jet j (rotation p.2 p.1) (fun i => rotation p.2 (v i)))) D
  exact hB.comp_continuousOn' (continuous_snd.continuousOn.prodMk hEval)

variable {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H)

include hJ in
private theorem holderBound_rotationJets (θ : Real.Angle) : (rotationJets J B θ).HolderBound β M H :=
  holderBound_closedPatchJetsPullback hJ (rotation θ) (B θ) (rotation_mem_unitSlab θ h a)

/-- The rotation-averaged field and its reflection, combined with weight one half. -/
def orthogonalFieldAverage (B : Real.Angle → F ≃ₗᵢ[ℝ] F) (B_ref : F ≃ₗᵢ[ℝ] F)
    (f : Cartesian → F) (x : Cartesian) : F :=
  let g := fieldAverage angleHaar (fun θ y => B θ (f (rotation θ y)))
  (1 / 2 : ℝ) • (g x + B_ref (g (reflection x)))

private def rotationAverageJets :
    ClosedPatchJets (unitSlab h a) (fieldAverage angleHaar (fun θ y => B θ (f (rotation θ y)))) k :=
  closedPatchJetsAverage (μ := angleHaar) (rotationJets J B) (continuousOn_rotationJets J B hB)
    (fun θ => (holderBound_rotationJets J B hJ θ).jet_le) J.isOpen

private theorem holderBound_rotationAverageJets : (rotationAverageJets J B hB hJ).HolderBound β M H :=
  holderBound_closedPatchJetsAverage (μ := angleHaar) (rotationJets J B) (continuousOn_rotationJets J B hB)
    (fun θ => (holderBound_rotationJets J B hJ θ).jet_le) J.isOpen hJ.M_nonneg hJ.H_nonneg
    (fun θ => (holderBound_rotationJets J B hJ θ).increment_le)

/-- Closed jets of the full orthogonal average with the original Hölder budgets. -/
def orthogonalFieldAverageJets (B_ref : F ≃ₗᵢ[ℝ] F) :
    ClosedPatchJets (unitSlab h a) (orthogonalFieldAverage B B_ref f) k :=
  halfSumJets (rotationAverageJets J B hB hJ)
    (closedPatchJetsPullback (rotationAverageJets J B hB hJ) reflection B_ref (reflection_mem_unitSlab h a))

theorem holderBound_orthogonalFieldAverageJets (B_ref : F ≃ₗᵢ[ℝ] F) :
    (orthogonalFieldAverageJets J B hB hJ B_ref).HolderBound β M H :=
  holderBound_halfSumJets (holderBound_rotationAverageJets J B hB hJ)
    (holderBound_closedPatchJetsPullback (holderBound_rotationAverageJets J B hB hJ)
      reflection B_ref (reflection_mem_unitSlab h a))

private theorem continuous_inverse_rotation_uncurry :
    Continuous (fun p : Real.Angle × Cartesian => (rotation p.1).symm p.2) := by
  simpa only [rotation_symm, Function.comp_def] using
    continuous_rotation_uncurry.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)

/-- Averaging the Cartesian force preserves each closed Hölder jet bound. -/
theorem exists_holderBound_orthogonalAverage {f : Cartesian → Cartesian}
    {J : ClosedPatchJets (unitSlab h a) f k} {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H) :
    ∃ K : ClosedPatchJets (unitSlab h a) (orthogonalAverage f) k, K.HolderBound β M H :=
  ⟨orthogonalFieldAverageJets J (fun θ => (rotation θ).symm) continuous_inverse_rotation_uncurry hJ reflection,
    holderBound_orthogonalFieldAverageJets J (fun θ => (rotation θ).symm)
      continuous_inverse_rotation_uncurry hJ reflection⟩

/-- Averaging the Cartesian tensor flux preserves each closed Hölder jet bound. -/
theorem exists_holderBound_orthogonalTensorAverage {Φ : Cartesian → Tensor}
    {J : ClosedPatchJets (unitSlab h a) Φ k} {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H) :
    ∃ K : ClosedPatchJets (unitSlab h a) (orthogonalTensorAverage Φ) k, K.HolderBound β M H :=
  ⟨orthogonalFieldAverageJets J (fun θ => tensorConjugationIsometry (rotation θ))
      continuous_rotation_tensorConjugation hJ (tensorConjugationIsometry reflection),
    holderBound_orthogonalFieldAverageJets J (fun θ => tensorConjugationIsometry (rotation θ))
      continuous_rotation_tensorConjugation hJ (tensorConjugationIsometry reflection)⟩

end

end DropFormation.Manuscript.AppB.Lemma01OrthogonalJetAverage
