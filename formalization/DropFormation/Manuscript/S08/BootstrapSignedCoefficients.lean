import DropFormation.Manuscript.S06.Prop01Tension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The triangular coefficient matrix of the four weighted inverse-chart jets.
The unperturbed dilation has a nonpositive diagonal, and the absolute row
sums of the remaining terms have the bound used in the hierarchy.
-/

namespace DropFormation.Manuscript.S08.BootstrapSignedCoefficients

open Finset
open S06.Prop01Tension (labelBracket)
open scoped BigOperators

/-- The nonpositive diagonal contribution of the unperturbed dilation. -/
noncomputable def dilation (k γ h : ℝ) : ℝ := -(k - 1) * γ / h ^ 2

/-- The rest of the diagonal after separating the dilation term. The input
g₀ is g/h, w₀ is W/h, and z is the signed coordinate divided by h. -/
noncomputable def remainderDiagonal (k p M₁ z g₀ g₁ w₀ w₁ : ℝ) : ℝ :=
  p * (1 - k * g₁ + (k - 1) * z * g₀) + M₁ + (-k * w₁ + (k - 1) * z * w₀)

/-- The lower triangular perturbation matrix. The off-diagonal entries use
the normalized second, third and fourth velocity derivatives. -/
noncomputable def remainderMatrix (D : Fin 4 → ℝ) (u₂ u₃ u₄ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![D 0, 0, 0, 0], ![-u₂, D 1, 0, 0],
    ![-u₃, -3 * u₂, D 2, 0], ![-u₄, -4 * u₃, -6 * u₂, D 3]]

theorem labelBracket_pos (y : ℝ) : 0 < labelBracket y :=
  Real.sqrt_pos.2 (by positivity)

theorem abs_div_labelBracket_le_one (y : ℝ) : |y / labelBracket y| ≤ 1 := by
  have hB := labelBracket_pos y
  have hSq : (labelBracket y) ^ 2 = 1 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [abs_div, abs_of_pos hB]
  apply (div_le_iff₀ hB).2
  rw [one_mul]
  exact (sq_le_sq₀ (abs_nonneg _) hB.le).mp (by rw [sq_abs, hSq]; linarith)

/-- The diagonal of the material equation splits into damping and the three
remaining terms associated with tension, curvature modulation and forcing. -/
theorem split_diagonal (k γ p M₁ y g g₁ W w₁ : ℝ) :
    let h := labelBracket y
    γ + p + M₁ - k * (γ + p * g₁ + w₁) +
        (k - 1) * y * (γ * y + p * g + W) / h ^ 2 =
      dilation k γ h + remainderDiagonal k p M₁ (y / h) (g / h) g₁ (W / h) w₁ := by
  let h := labelBracket y
  have h₀ : h ≠ 0 := (labelBracket_pos y).ne'
  have hSq : h ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hRatio : y ^ 2 / h ^ 2 - 1 = -1 / h ^ 2 := by
    calc
      _ = (y ^ 2 - h ^ 2) / h ^ 2 := by rw [sub_div, div_self (pow_ne_zero _ h₀)]
      _ = _ := by rw [hSq]; congr 1; ring
  change γ + p + M₁ - k * (γ + p * g₁ + w₁) +
      (k - 1) * y * (γ * y + p * g + W) / h ^ 2 = _
  calc
    _ = (k - 1) * γ * (y ^ 2 / h ^ 2 - 1) +
        remainderDiagonal k p M₁ (y / h) (g / h) g₁ (W / h) w₁ := by
      unfold remainderDiagonal
      field_simp [h₀]
      ring
    _ = _ := by rw [hRatio]; unfold dilation; ring

theorem dilation_nonpos {k γ h : ℝ} (hk : 1 ≤ k) (hγ : 0 ≤ γ) :
    dilation k γ h ≤ 0 := by
  unfold dilation
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hk)) hγ) (sq_nonneg _)

private theorem abs_weighted_product_le {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ B) :
    |x * y| ≤ B := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by simpa only [one_mul] using hy)

/-- The literal diagonal perturbation bound for a derivative of order k. -/
theorem abs_remainderDiagonal_le {k p M₁ z g₀ g₁ w₀ w₁ B D : ℝ}
    (hk : 1 ≤ k) (hz : |z| ≤ 1) (hg₀ : |g₀| ≤ B) (hg₁ : |g₁| ≤ B)
    (hw₀ : |w₀| ≤ D) (hw₁ : |w₁| ≤ D) :
    |remainderDiagonal k p M₁ z g₀ g₁ w₀ w₁| ≤
      (1 + (2 * k - 1) * B) * |p| + |M₁| + (2 * k - 1) * D := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hk₁ : 0 ≤ k - 1 := sub_nonneg.mpr hk
  have hG₀ := abs_weighted_product_le hz hg₀
  have hW₀ := abs_weighted_product_le hz hw₀
  let P := 1 - k * g₁ + (k - 1) * z * g₀
  let W := -k * w₁ + (k - 1) * z * w₀
  have hP : |P| ≤ 1 + (2 * k - 1) * B := by
    dsimp only [P]
    rw [mul_assoc (k - 1) z g₀]
    calc
      _ ≤ |1 - k * g₁| + |(k - 1) * (z * g₀)| := abs_add_le _ _
      _ ≤ (|1| + |k * g₁|) + |(k - 1) * (z * g₀)| := by
        refine add_le_add ?_ le_rfl
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℝ) (-(k * g₁))
      _ = 1 + k * |g₁| + (k - 1) * |z * g₀| := by
        simp only [abs_one, abs_mul, abs_of_nonneg hk₀, abs_of_nonneg hk₁]
      _ ≤ 1 + k * B + (k - 1) * B :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg₁ hk₀))
          (mul_le_mul_of_nonneg_left hG₀ hk₁)
      _ = _ := by ring
  have hW : |W| ≤ (2 * k - 1) * D := by
    dsimp only [W]
    rw [mul_assoc (k - 1) z w₀]
    calc
      _ ≤ |-k * w₁| + |(k - 1) * (z * w₀)| := abs_add_le _ _
      _ = k * |w₁| + (k - 1) * |z * w₀| := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hk₀, abs_of_nonneg hk₁]
      _ ≤ k * D + (k - 1) * D :=
        add_le_add (mul_le_mul_of_nonneg_left hw₁ hk₀) (mul_le_mul_of_nonneg_left hW₀ hk₁)
      _ = _ := by ring
  change |p * P + M₁ + W| ≤ _
  calc
    _ ≤ |p * P| + |M₁| + |W| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 + (2 * k - 1) * B) * |p| + |M₁| + (2 * k - 1) * D := by
      rw [abs_mul, mul_comm |p| |P|]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hP (abs_nonneg _)) le_rfl) hW

theorem abs_offDiagonal_le {p g w B D : ℝ} (hg : |g| ≤ B) (hw : |w| ≤ D) :
    |p * g + w| ≤ B * |p| + D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, mul_comm |p| |g|]
  exact add_le_add (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) hw

/-- The four perturbation row sums have the common bound of the hierarchy.
The third and fourth rows use respectively the binomial coefficients
(1,3) and (1,4,6). -/
theorem remainderMatrix_row_sum_le {p M₁ z g₀ g₁ w₀ w₁ u₂ u₃ u₄ B D : ℝ}
    (hz : |z| ≤ 1) (hg₀ : |g₀| ≤ B) (hg₁ : |g₁| ≤ B)
    (hw₀ : |w₀| ≤ D) (hw₁ : |w₁| ≤ D)
    (hu₂ : |u₂| ≤ B * |p| + D) (hu₃ : |u₃| ≤ B * |p| + D) (hu₄ : |u₄| ≤ B * |p| + D)
    (k : Fin 4) :
    ∑ j, |remainderMatrix
      (fun i => remainderDiagonal ((i.val : ℝ) + 1) p M₁ z g₀ g₁ w₀ w₁) u₂ u₃ u₄ k j| ≤
      (1 + 18 * B) * |p| + |M₁| + 20 * D := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hg₀
  have hD : 0 ≤ D := (abs_nonneg _).trans hw₀
  have hBp : 0 ≤ B * |p| := mul_nonneg hB (abs_nonneg _)
  have hDiag (n : ℝ) (hn : 1 ≤ n) :=
    abs_remainderDiagonal_le (p := p) (M₁ := M₁) hn hz hg₀ hg₁ hw₀ hw₁
  fin_cases k
  · norm_num [remainderMatrix, Fin.sum_univ_succ]
    linarith only [hDiag 1 le_rfl, hBp, hD]
  · norm_num [remainderMatrix, Fin.sum_univ_succ]
    linarith only [hDiag 2 (by norm_num), hu₂, hBp, hD]
  · norm_num [remainderMatrix, Fin.sum_univ_succ, abs_mul]
    linarith only [hDiag 3 (by norm_num), hu₂, hu₃, hBp, hD]
  · norm_num [remainderMatrix, Fin.sum_univ_succ, abs_mul]
    linarith only [hDiag 4 (by norm_num), hu₂, hu₃, hu₄, hBp, hD]

/-- Expanding the finite Leibniz sum gives the triangular matrix of the
four derivative equations. The indices of the unbundled jets start at one. -/
theorem triangular_rhs_eq (damp D : Fin 4 → ℝ) (u v : ℕ → ℝ) (i : Fin 4) :
    (damp i + D i) * v (i.val + 1) -
        (∑ j ∈ Finset.Icc 2 (i.val + 1),
          (((i.val + 1).choose j : ℕ) : ℝ) * u j * v (i.val + 2 - j)) =
      damp i * v (i.val + 1) +
        ∑ j, remainderMatrix D (u 2) (u 3) (u 4) i j * v (j.val + 1) := by
  have h₁ : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
  have h₂ : Finset.Icc (2 : ℕ) 2 = {2} := by decide
  have h₃ : Finset.Icc (2 : ℕ) 3 = {2, 3} := by decide
  have h₄ : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  have hFin₂ : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hFin₃ : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hChoose : Nat.choose 4 2 = 6 := by decide
  rw [Fin.sum_univ_four]
  fin_cases i
  · change _ = damp 0 * v 1 + (D 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4)
    norm_num [h₁]
    ring
  · change _ = damp 1 * v 2 + (-u 2 * v 1 + D 1 * v 2 + 0 * v 3 + 0 * v 4)
    norm_num [h₂]
    ring
  · change _ = damp 2 * v 3 + (-u 3 * v 1 + (-3 * u 2) * v 2 + D 2 * v 3 + 0 * v 4)
    norm_num [h₃, hFin₂, Finset.sum_insert]
    ring
  · change _ = damp 3 * v 4 + (-u 4 * v 1 + (-4 * u 3) * v 2 + (-6 * u 2) * v 3 + D 3 * v 4)
    norm_num [h₄, hFin₃, hChoose, Finset.sum_insert]
    ring

end DropFormation.Manuscript.S08.BootstrapSignedCoefficients
