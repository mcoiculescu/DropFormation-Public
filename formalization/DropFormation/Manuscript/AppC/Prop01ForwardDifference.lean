import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Vertex pairing for the forward differences in Proposition C.1(c)

The alternating vertex formula pairs the two values along any selected
direction. A bound on each such difference controls the full forward
difference by the number of pairs.
-/

set_option autoImplicit false

open scoped BigOperators

namespace DropFormation.Manuscript.AppC.Prop01ForwardDifference

noncomputable section

variable {E G : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup G]

/-- Successive forward differences with a common real step. -/
def forwardDifference (t : ℝ) (F : E → G) : {m : ℕ} → (Fin m → E) → E → G
  | 0, _, x => F x
  | m + 1, v, x =>
      forwardDifference t F (m := m) (Fin.tail v) (x + t • v 0) -
        forwardDifference t F (m := m) (Fin.tail v) x

@[simp]
theorem forwardDifference_zero (t : ℝ) (F : E → G) (v : Fin 0 → E) (x : E) :
    forwardDifference t F v x = F x := rfl

@[simp]
theorem forwardDifference_succ (t : ℝ) (F : E → G) {m : ℕ}
    (v : Fin (m + 1) → E) (x : E) :
    forwardDifference t F v x =
      forwardDifference t F (Fin.tail v) (x + t • v 0) -
        forwardDifference t F (Fin.tail v) x := rfl

/-- The vertex reached by adding the step in exactly the selected directions. -/
def forwardDifferenceVertex (t : ℝ) {m : ℕ} (v : Fin m → E) (x : E)
    (ε : Fin m → Bool) : E :=
  x + ∑ j : Fin m, if ε j then t • v j else 0

/-- The sign of an alternating vertex is negative for each omitted step. -/
def vertexSign {m : ℕ} (ε : Fin m → Bool) : ℝ :=
  ∏ j : Fin m, if ε j then 1 else -1

private theorem forwardDifferenceVertex_insertNth (t : ℝ) {m : ℕ}
    (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) (b : Bool) (ε : Fin m → Bool) :
    forwardDifferenceVertex t v x (i.insertNth b ε) =
      forwardDifferenceVertex t (i.removeNth v) (x + (if b then t • v i else 0)) ε := by
  unfold forwardDifferenceVertex
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_apply,
    add_assoc]

private theorem vertexSign_insertNth {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (ε : Fin m → Bool) :
    vertexSign (i.insertNth b ε) = (if b then 1 else -1) * vertexSign ε := by
  unfold vertexSign
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem norm_vertexSign {m : ℕ} (ε : Fin m → Bool) : ‖vertexSign ε‖ = 1 := by
  unfold vertexSign
  rw [norm_prod]
  have hsign (i : Fin m) : ‖(if ε i then 1 else -1 : ℝ)‖ = 1 := by
    split <;> simp
  simp only [hsign, Finset.prod_const_one]

private theorem sum_vertices_split {m : ℕ} (F : (Fin (m + 1) → Bool) → G)
    (i : Fin (m + 1)) :
    (∑ ε : Fin (m + 1) → Bool, F ε) =
      ∑ ε : Fin m → Bool, (F (i.insertNth true ε) + F (i.insertNth false ε)) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i
  rw [← e.sum_comp F, Fintype.sum_prod_type_right]
  change (∑ ε : Fin m → Bool, ∑ b : Bool, F (i.insertNth b ε)) = _
  simp only [Fintype.sum_bool]

variable [NormedSpace ℝ G]

private theorem sum_signed_vertex_pairs (t : ℝ) (F : E → G) {m : ℕ}
    (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :
    (∑ ε : Fin (m + 1) → Bool, vertexSign ε • F (forwardDifferenceVertex t v x ε)) =
      ∑ ε : Fin m → Bool, vertexSign ε •
        (F (forwardDifferenceVertex t v x (i.insertNth true ε)) -
          F (forwardDifferenceVertex t v x (i.insertNth false ε))) := by
  rw [sum_vertices_split _ i]
  apply Finset.sum_congr rfl
  intro ε _
  rw [smul_sub]
  simp [vertexSign_insertNth, sub_eq_add_neg]

/-- Exact alternating expansion with positive sign at the fully shifted vertex. -/
theorem forwardDifference_eq_sum_vertices (t : ℝ) (F : E → G) {m : ℕ}
    (v : Fin m → E) (x : E) :
    forwardDifference t F v x =
      ∑ ε : Fin m → Bool, vertexSign ε • F (forwardDifferenceVertex t v x ε) := by
  induction m generalizing x with
  | zero =>
      rw [forwardDifference_zero, Fintype.sum_unique]
      simp [vertexSign, forwardDifferenceVertex]
  | succ m ih =>
      rw [forwardDifference_succ, ih (Fin.tail v) (x + t • v 0), ih (Fin.tail v) x,
        sum_signed_vertex_pairs t F v x 0, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ε _
      rw [forwardDifferenceVertex_insertNth t v x 0 true ε,
        forwardDifferenceVertex_insertNth t v x 0 false ε]
      simp [smul_sub]

/-- The expansion pairs the two vertices above each choice of the other coordinates. -/
theorem forwardDifference_eq_sum_vertex_pairs (t : ℝ) (F : E → G) {m : ℕ}
    (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :
    forwardDifference t F v x =
      ∑ ε : Fin m → Bool, vertexSign ε •
        (F (forwardDifferenceVertex t v x (i.insertNth true ε)) -
          F (forwardDifferenceVertex t v x (i.insertNth false ε))) :=
  (forwardDifference_eq_sum_vertices t F v x).trans (sum_signed_vertex_pairs t F v x i)

/-- The upper vertex in a pair is the lower vertex plus the selected step. -/
theorem forwardDifferenceVertex_pair (t : ℝ) {m : ℕ}
    (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) (ε : Fin m → Bool) :
    forwardDifferenceVertex t v x (i.insertNth true ε) =
      forwardDifferenceVertex t v x (i.insertNth false ε) + t • v i := by
  simp [forwardDifferenceVertex_insertNth]
  unfold forwardDifferenceVertex
  abel

/-- Adding an omitted step changes that vertex coordinate from false to true. -/
theorem forwardDifferenceVertex_add_direction (t : ℝ) {m : ℕ}
    (v : Fin m → E) (x : E) (ε : Fin m → Bool) (i : Fin m) (hε : ε i = false) :
    forwardDifferenceVertex t v x ε + t • v i =
      forwardDifferenceVertex t v x (Function.update ε i true) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
      have hfalse : i.insertNth false (i.removeNth ε) = ε := by
        simpa only [hε] using Fin.insertNth_self_removeNth i ε
      have h := (forwardDifferenceVertex_pair t v x i (i.removeNth ε)).symm
      rw [hfalse, Fin.insertNth_removeNth] at h
      exact h

/-- A uniform bound on the two-point differences costs one copy per pair. -/
theorem norm_forwardDifference_le_of_vertex_pairs_succ
    (t : ℝ) (F : E → G) {m : ℕ} (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1))
    {B : ℝ} (hpair : ∀ ε : Fin (m + 1) → Bool, ε i = false →
      ‖F (forwardDifferenceVertex t v x ε + t • v i) -
        F (forwardDifferenceVertex t v x ε)‖ ≤ B) :
    ‖forwardDifference t F v x‖ ≤ (2 : ℝ) ^ m * B := by
  rw [forwardDifference_eq_sum_vertex_pairs t F v x i]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ε : Fin m → Bool, B := by
      apply Finset.sum_le_sum
      intro ε _
      rw [norm_smul, norm_vertexSign, one_mul, forwardDifferenceVertex_pair t v x i ε]
      exact hpair (i.insertNth false ε) (by simp)
    _ = (2 : ℝ) ^ m * B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- A uniform bound on edges in a distinguished direction gives the
`2^m` estimate used in Proposition C.1(c). -/
theorem norm_forwardDifference_le_of_vertex_pairs
    (t : ℝ) (F : E → G) {m : ℕ} (v : Fin m → E) (x : E) (i : Fin m) {B : ℝ}
    (hB : 0 ≤ B) (hpair : ∀ ε : Fin m → Bool, ε i = false →
      ‖F (forwardDifferenceVertex t v x ε + t • v i) -
        F (forwardDifferenceVertex t v x ε)‖ ≤ B) :
    ‖forwardDifference t F v x‖ ≤ (2 : ℝ) ^ m * B := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
      apply (norm_forwardDifference_le_of_vertex_pairs_succ t F v x i hpair).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg (by norm_num) m) (by norm_num)) hB

end

end DropFormation.Manuscript.AppC.Prop01ForwardDifference
