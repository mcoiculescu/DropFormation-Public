import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite

/-!
# Ordered partitions in the exterior shift argument

The one-block partition contributes the derivative of highest order in
the chain rule. Every block of every other partition has smaller size.
-/

namespace DropFormation.Manuscript.AppG.ExteriorShiftPartitions

open Set
open scoped BigOperators

/-- The ordered partition whose only block is the whole set `Fin j`. -/
def singleBlock (j : ℕ) (hj : 0 < j) : OrderedFinpartition j where
  length := 1
  partSize _ := j
  partSize_pos _ := hj
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint i _ k _ h := (h (Subsingleton.elim i k)).elim
  cover x := ⟨0, x, rfl⟩

@[simp]
theorem singleBlock_length (j : ℕ) (hj : 0 < j) :
    (singleBlock j hj).length = 1 := rfl

@[simp]
theorem singleBlock_partSize (j : ℕ) (hj : 0 < j)
    (i : Fin (singleBlock j hj).length) : (singleBlock j hj).partSize i = j := rfl

@[simp]
theorem singleBlock_emb (j : ℕ) (hj : 0 < j)
    (i : Fin (singleBlock j hj).length) (x : Fin ((singleBlock j hj).partSize i)) :
    (singleBlock j hj).emb i x = x := rfl

@[simp]
theorem singleBlock_prod {α : Type*} [CommMonoid α] (j : ℕ) (hj : 0 < j) (f : ℕ → α) :
    (∏ i : Fin (singleBlock j hj).length, f ((singleBlock j hj).partSize i)) = f j := by
  change (∏ _ : Fin 1, f j) = f j
  exact Fin.prod_univ_one _

theorem sum_partSize {j : ℕ} (c : OrderedFinpartition j) :
    (∑ i : Fin c.length, c.partSize i) = j := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma

theorem eq_singleBlock_of_length_eq_one {j : ℕ} (c : OrderedFinpartition j)
    (hj : 0 < j) (hc : c.length = 1) : c = singleBlock j hj := by
  have hsum := sum_partSize c
  rcases c with ⟨length, partSize, hp, emb, hmono, hparts, hd, hcover⟩
  change length = 1 at hc
  subst length
  change (∑ i : Fin 1, partSize i) = j at hsum
  rw [Fin.sum_univ_one] at hsum
  have hSize : partSize = fun _ : Fin 1 => j := by
    funext i
    exact (congrArg partSize (Subsingleton.elim i (0 : Fin 1))).trans hsum
  subst partSize
  have hEmb : emb = fun _ : Fin 1 => id := by
    funext i
    exact (hmono i).eq_id
  subst emb
  rfl

theorem length_eq_one_iff_eq_singleBlock {j : ℕ} (c : OrderedFinpartition j) (hj : 0 < j) :
    c.length = 1 ↔ c = singleBlock j hj := by
  exact ⟨eq_singleBlock_of_length_eq_one c hj, fun hc => hc.symm ▸ singleBlock_length j hj⟩

theorem partSize_lt_of_ne_singleBlock {j : ℕ} (c : OrderedFinpartition j)
    (hj : 0 < j) (hc : c ≠ singleBlock j hj) (i : Fin c.length) : c.partSize i < j := by
  classical
  have hLength : 1 < c.length := by
    have hPos := c.length_pos hj
    have hNe : c.length ≠ 1 := fun hl => hc (eq_singleBlock_of_length_eq_one c hj hl)
    omega
  obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin c.length) by simpa only [Fintype.card_fin] using hLength) i
  have hk : k ∈ (Finset.univ : Finset (Fin c.length)).erase i :=
    Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  have hRest := Finset.single_le_sum (f := c.partSize) (fun k _ => Nat.zero_le (c.partSize k)) hk
  have hSum : (∑ k ∈ (Finset.univ : Finset (Fin c.length)).erase i, c.partSize k) + c.partSize i = j :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans (sum_partSize c)
  have hPos := c.partSize_pos k
  omega

end DropFormation.Manuscript.AppG.ExteriorShiftPartitions
