import DropFormation.Manuscript.AppA.Lemma05AnnularTraction

/-!
# Uniform constants for the flat traction annuli in Lemma A.5

Each derivative of one fixed total order uses the same kernel bound.
-/

open MeasureTheory
open scoped BigOperators ContDiff

namespace DropFormation.Manuscript.AppA.Lemma05AnnularUniform

noncomputable section

open Lemma05AnnularKernel Lemma05AnnularFourierConvention Lemma05AnnularTraction

private def componentAt (i : Fin 4) : TractionComponent :=
  if hi : i.val < 2 then .tangential ⟨i.val, hi⟩
  else if i.val = 2 then .normal else .pressure

private theorem componentAt_surjective : Function.Surjective componentAt := by
  intro component
  cases component with
  | tangential i =>
    refine ⟨⟨i.val, i.isLt.trans (by decide : 2 < 4)⟩, ?_⟩
    simp [componentAt, i.isLt]
  | normal => exact ⟨2, rfl⟩
  | pressure => exact ⟨3, rfl⟩

private abbrev Index (order : ℕ) :=
  Fin 4 × Fin 3 × Fin (order + 1) × (Fin 2 → Fin (order + 1))

private def Index.orders {order : ℕ} (index : Index order) (i : Fin 2) : ℕ :=
  (index.2.2.2 i).val

/-- A common constant bounds every matrix entry and mixed derivative of order `order`. -/
theorem integral_norm_annular_traction_uniform_le (order : ℕ)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K) (hθK : tsupport θ ⊆ K)
    (hθ : ContDiff ℝ ∞ θ) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (output : TractionComponent) (input : Fin 3)
      (j : ℕ) (l : Fin 2 → ℕ), j + (∑ i, l i) = order → ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
      (∫ x : Plane,
        ‖angularInverse (tractionMatrixEntry output input θ ((2 : ℝ) ^ n) η j l y) x‖) ≤
      C * (2 : ℝ) ^ (output.degree j l * n) * Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) := by
  classical
  have hIndex (index : Index order) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
        (∫ x : Plane,
          ‖angularInverse
            (tractionMatrixEntry (componentAt index.1) index.2.1 θ ((2 : ℝ) ^ n) η
              index.2.2.1.val index.orders y) x‖) ≤
        C * (2 : ℝ) ^ ((componentAt index.1).degree index.2.2.1.val index.orders * n) *
          Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) :=
    integral_norm_annular_traction_entry_le (componentAt index.1) index.2.1
      hK hθK hθ hη hr hMin index.2.2.1.val index.orders
  choose C hC hBound using hIndex
  let common : ℝ := ∑ index : Index order, C index
  refine ⟨common, Finset.sum_nonneg (fun index _ => hC index), ?_⟩
  intro output input j l hOrder n y hy
  obtain ⟨o, ho⟩ := componentAt_surjective output
  have hj : j < order + 1 := Nat.lt_succ_of_le ((Nat.le_add_right j _).trans_eq hOrder)
  have hl (i : Fin 2) : l i < order + 1 := by
    have hi : l i ≤ ∑ k, l k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (l k)) (Finset.mem_univ i)
    have hsum : (∑ k, l k) ≤ j + ∑ k, l k := Nat.le_add_left _ _
    exact Nat.lt_succ_of_le (hi.trans (hsum.trans_eq hOrder))
  let index : Index order := (o, input, ⟨j, hj⟩, fun i => ⟨l i, hl i⟩)
  have hThis : C index ≤ common :=
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ index)
  have hKernel := hBound index n y hy
  change (∫ x : Plane,
      ‖angularInverse (tractionMatrixEntry (componentAt o) input θ ((2 : ℝ) ^ n) η j l y) x‖) ≤
    C index * (2 : ℝ) ^ ((componentAt o).degree j l * n) *
      Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) at hKernel
  rw [ho] at hKernel
  have hPower : 0 ≤ (2 : ℝ) ^ (output.degree j l * n) := (zpow_pos (by norm_num) _).le
  exact hKernel.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hThis hPower) (Real.exp_pos _).le)

end

end DropFormation.Manuscript.AppA.Lemma05AnnularUniform
