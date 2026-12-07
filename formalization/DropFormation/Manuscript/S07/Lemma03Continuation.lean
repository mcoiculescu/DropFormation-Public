import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Continuation of the path operators in Lemma 7.3

The constant-coefficient path operator starts the continuation. The a priori
path bound controls the norm of every existing inverse. A Neumann series
then gives a common step size along the operator path.
-/

open Set

namespace DropFormation.Manuscript.S07.Lemma03Continuation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_inverse_le {A : E →L[ℝ] F} {e : E ≃L[ℝ] F}
    (he : e.toContinuousLinearMap = A) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x : E, ‖x‖ ≤ C * ‖A x‖) : ‖e.symm.toContinuousLinearMap‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro y
  simpa only [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hA (e.symm y)

private theorem neumann_step [CompleteSpace E] {A B : E →L[ℝ] F}
    {e : E ≃L[ℝ] F} (he : e.toContinuousLinearMap = A)
    (h : ‖e.symm.toContinuousLinearMap‖ * ‖A - B‖ < 1) :
    ∃ e' : E ≃L[ℝ] F, e'.toContinuousLinearMap = B := by
  let D := e.symm.toContinuousLinearMap.comp (A - B)
  have hD : ‖D‖ < 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt h
  let u := Units.oneSub D hD
  let U : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse'
    (u : E →L[ℝ] E) (↑u⁻¹ : E →L[ℝ] E) u.val_inv u.inv_val
  refine ⟨U.trans e, ?_⟩
  ext x
  change e (((1 : E →L[ℝ] E) - D) x) = B x
  simp only [sub_apply, one_apply_eq_self, map_sub,
    D, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  rw [show e x = A x from congrArg (fun T : E →L[ℝ] F => T x) he]
  abel

/-- A uniform a priori path bound and an inverse at zero yield an inverse at one, with the
same bound. The Lipschitz control is in the operator norm on the parameter interval. -/
theorem exists_inverse_at_one [CompleteSpace E] (A : ℝ → E →L[ℝ] F)
    {C M : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖A s - A t‖ ≤ M * |s - t|)
    (hEst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E, ‖v‖ ≤ C * ‖A s v‖)
    (hZero : ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = A 0) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = A 1 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C * M) 0)
  have hNpos : (0 : ℝ) < N := (le_max_right (C * M) 0).trans_lt hN
  have hStep : C * M / (N : ℝ) < 1 :=
    (div_lt_one hNpos).2 ((le_max_left (C * M) 0).trans_lt hN)
  have hmem (n : ℕ) (hn : n ≤ N) : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).2 (by exact_mod_cast hn)⟩
  have hgrid (n : ℕ) (hn : n ≤ N) :
      ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = A ((n : ℝ) / N) := by
    induction n with
    | zero => simpa using hZero
    | succ n ih =>
      obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn)
      have hs := hmem n (Nat.le_of_succ_le hn)
      have ht := hmem (n + 1) hn
      have hdist : |(n : ℝ) / N - ((n + 1 : ℕ) : ℝ) / N| = 1 / (N : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hNpos, Nat.cast_succ]
        norm_num
      apply neumann_step he
      calc
        _ ≤ C * (M * (1 / (N : ℝ))) := by
          refine mul_le_mul (norm_inverse_le he hC (hEst _ hs)) ?_ (norm_nonneg _) hC
          simpa only [hdist] using hLip _ hs _ ht
        _ = C * M / (N : ℝ) := by ring
        _ < 1 := hStep
  obtain ⟨e, he⟩ := hgrid N le_rfl
  rw [div_self hNpos.ne'] at he
  exact ⟨e, he, norm_inverse_le he hC (hEst 1 (by simp))⟩

/-- Continuation along the straight segment from the constant-coefficient path operator to the
variable-coefficient path operator. -/
theorem exists_inverse_of_segment_estimate [CompleteSpace E] (A₀ A₁ : E →L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C)
    (hEst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E, ‖v‖ ≤ C * ‖(A₀ + s • (A₁ - A₀)) v‖)
    (hZero : ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = A₀) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = A₁ ∧ ‖e.symm.toContinuousLinearMap‖ ≤ C := by
  let A := fun s : ℝ => A₀ + s • (A₁ - A₀)
  have hLip (s t : ℝ) : ‖A s - A t‖ ≤ ‖A₁ - A₀‖ * |s - t| := by
    have he : A s - A t = (s - t) • (A₁ - A₀) := by
      dsimp [A]
      rw [sub_smul]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, mul_comm]
  have hAtZero : A 0 = A₀ := by simp [A]
  have hAtOne : A 1 = A₁ := by simp [A, add_sub_cancel]
  rw [← hAtOne]
  exact exists_inverse_at_one A hC (fun s _ t _ => hLip s t) hEst
    (hAtZero.symm ▸ hZero)

end DropFormation.Manuscript.S07.Lemma03Continuation
