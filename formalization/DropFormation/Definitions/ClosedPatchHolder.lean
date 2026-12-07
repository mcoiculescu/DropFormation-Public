import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder jets on closed spatial patches

Derivatives are taken within the open patch. Their continuous extensions to
the closure carry the suprema and the highest-order Hölder seminorm.
-/

namespace DropFormation

open Set
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev SpatialJet (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F

/-- Closed extensions of the derivatives through order `k` on the interior patch `U`. -/
structure ClosedPatchJets (U : Set E) (f : E → F) (k : ℕ) where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ k f U
  jet : ∀ j : ℕ, E → SpatialJet E F j
  agree : ∀ j ≤ k, EqOn (jet j) (iteratedFDerivWithin ℝ j f U) U
  continuous : ∀ j ≤ k, ContinuousOn (jet j) (closure U)

namespace ClosedPatchJets

variable {U V : Set E} {f : E → F} {k : ℕ}

/-- The zeroth extension fixes the boundary representative. -/
def value (J : ClosedPatchJets U f k) (x : E) : F := J.jet 0 x Fin.elim0

theorem value_eq (J : ClosedPatchJets U f k) {x : E} (hx : x ∈ U) : J.value x = f x := by
  rw [value, J.agree 0 (Nat.zero_le _) hx, iteratedFDerivWithin_zero_apply]

def restrict (J : ClosedPatchJets U f k) (hV : IsOpen V) (hVU : V ⊆ U) : ClosedPatchJets V f k where
  isOpen := hV
  contDiffOn := J.contDiffOn.mono hVU
  jet := J.jet
  agree := fun j hj _ hx => (J.agree j hj (hVU hx)).trans
    (iteratedFDerivWithin_subset hVU hV.uniqueDiffOn J.isOpen.uniqueDiffOn
      (J.contDiffOn.of_le (by exact_mod_cast hj)) hx).symm
  continuous := fun j hj => (J.continuous j hj).mono (closure_mono hVU)

/-- Currying the higher jets gives the closed jets of the spatial derivative. -/
noncomputable def derivative (J : ClosedPatchJets U f (k + 1)) :
    ClosedPatchJets U (fderivWithin ℝ f U) k where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.fderivWithin J.isOpen.uniqueDiffOn (by simp)
  jet j x := continuousMultilinearCurryRightEquiv' ℝ j E F (J.jet (j + 1) x)
  agree := by
    intro j hj x hx
    change continuousMultilinearCurryRightEquiv' ℝ j E F (J.jet (j + 1) x) =
      iteratedFDerivWithin ℝ j (fderivWithin ℝ f U) U x
    rw [J.agree (j + 1) (Nat.add_le_add_right hj 1) hx,
      iteratedFDerivWithin_succ_eq_comp_right J.isOpen.uniqueDiffOn hx]
    exact (continuousMultilinearCurryRightEquiv' ℝ j E F).apply_symm_apply _
  continuous := fun j hj => (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_continuousOn
    (J.continuous (j + 1) (Nat.add_le_add_right hj 1))

def transfer {g : E → F} (J : ClosedPatchJets U f k) (hfg : EqOn f g U) : ClosedPatchJets U g k where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.congr hfg.symm
  jet := J.jet
  agree := fun j hj _ hx => (J.agree j hj hx).trans (iteratedFDerivWithin_congr hfg hx j)
  continuous := J.continuous

/-- Separate budgets for the derivative suprema and the highest Hölder increment. -/
structure HolderBound (J : ClosedPatchJets U f k) (β : ℝ) (M : ℕ → ℝ) (H : ℝ) : Prop where
  M_nonneg : ∀ j ≤ k, 0 ≤ M j
  H_nonneg : 0 ≤ H
  jet_le : ∀ j ≤ k, ∀ x ∈ closure U, ‖J.jet j x‖ ≤ M j
  increment_le : ∀ x ∈ closure U, ∀ y ∈ closure U, x ≠ y →
    ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ β

theorem HolderBound.restrict {J : ClosedPatchJets U f k} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) (hV : IsOpen V) (hVU : V ⊆ U) :
    (J.restrict hV hVU).HolderBound β M H :=
  ⟨hJ.M_nonneg, hJ.H_nonneg, fun j hj x hx => hJ.jet_le j hj x (closure_mono hVU hx),
    fun x hx y hy hxy => hJ.increment_le x (closure_mono hVU hx) y (closure_mono hVU hy) hxy⟩

theorem HolderBound.derivative {J : ClosedPatchJets U f (k + 1)} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) : J.derivative.HolderBound β (fun j => M (j + 1)) H := by
  refine ⟨fun j hj => hJ.M_nonneg _ (Nat.add_le_add_right hj 1), hJ.H_nonneg, ?_, ?_⟩
  · intro j hj x hx
    change ‖continuousMultilinearCurryRightEquiv' ℝ j E F (J.jet (j + 1) x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact hJ.jet_le _ (Nat.add_le_add_right hj 1) x hx
  · intro x hx y hy hxy
    change ‖continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) x) -
      continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) y)‖ ≤ _
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hJ.increment_le x hx y hy hxy

noncomputable section

def jetSup (J : ClosedPatchJets U f k) (j : ℕ) : ℝ :=
  sSup ((fun x => ‖J.jet j x‖) '' closure U)

def highestQuotients (J : ClosedPatchJets U f k) (β : ℝ) : Set ℝ :=
  {q | ∃ x ∈ closure U, ∃ y ∈ closure U, x ≠ y ∧ q = ‖J.jet k x - J.jet k y‖ / dist x y ^ β}

def holderSeminorm (J : ClosedPatchJets U f k) (β : ℝ) : ℝ := sSup (J.highestQuotients β)

/-- The sum of the suprema of the jets and the highest Hölder seminorm. -/
def holderNorm (J : ClosedPatchJets U f k) (β : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), J.jetSup j) + J.holderSeminorm β

private theorem real_sSup_le {S : Set ℝ} {a : ℝ} (ha : 0 ≤ a) (hS : ∀ x ∈ S, x ≤ a) : sSup S ≤ a := by
  by_cases hNE : S.Nonempty
  · exact csSup_le hNE hS
  · rw [not_nonempty_iff_eq_empty.mp hNE, Real.sSup_empty]
    exact ha

theorem HolderBound.jetSup_le {J : ClosedPatchJets U f k} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) {j : ℕ} (hj : j ≤ k) : J.jetSup j ≤ M j := by
  apply real_sSup_le (hJ.M_nonneg j hj)
  rintro _ ⟨x, hx, rfl⟩
  exact hJ.jet_le j hj x hx

theorem HolderBound.holderSeminorm_le {J : ClosedPatchJets U f k} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) : J.holderSeminorm β ≤ H := by
  apply real_sSup_le hJ.H_nonneg
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) β)).mpr (hJ.increment_le x hx y hy hxy)

theorem HolderBound.holderNorm_le {J : ClosedPatchJets U f k} {β H : ℝ} {M : ℕ → ℝ}
    (hJ : J.HolderBound β M H) : J.holderNorm β ≤ (∑ j ∈ Finset.range (k + 1), M j) + H := by
  refine add_le_add (Finset.sum_le_sum ?_) hJ.holderSeminorm_le
  intro j hj
  exact hJ.jetSup_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end

end ClosedPatchJets

end DropFormation
