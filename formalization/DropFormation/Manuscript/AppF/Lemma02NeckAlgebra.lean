import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neck derivative algebra in the proof of Lemma F.2

The label-jet formula factors into a power of the local neck scale and
a polynomial in four bounded normalized shape derivatives.
-/

namespace DropFormation.Manuscript.AppF.Lemma02NeckAlgebra

open Set

/-- Expansion of the weighted label jet of order one through four.
The four entries of the vector are the ordinary derivatives of the shape. -/
def jetPolynomial {A : Type*} [CommRing A] (j : ℕ) (X : A) (v : Fin 4 → A) : A :=
  match j with
  | 1 => X ^ 2 * v 0
  | 2 => X ^ 5 * v 1 + 2 * X ^ 4 * (v 0) ^ 2
  | 3 => X ^ 8 * v 2 + 8 * X ^ 7 * v 0 * v 1 + 6 * X ^ 6 * (v 0) ^ 3
  | 4 => X ^ 11 * v 3 + 14 * X ^ 10 * v 0 * v 2 + 8 * X ^ 10 * (v 1) ^ 2 +
       58 * X ^ 9 * (v 0) ^ 2 * v 1 + 24 * X ^ 8 * (v 0) ^ 4
  | _ => 0

/-- The Leibniz expansion of the label-jet differential expression. -/
theorem jetPolynomial_of_derivation {A : Type*} [CommRing A] (D : Derivation ℤ A A)
    (X : A) (j : ℕ) (hj : 1 ≤ j) (h₄ : j ≤ 4) :
    X ^ (j - 1) * ((fun v : A => X ^ 2 * D v)^[j]) X =
      jetPolynomial j X (fun i => D^[i.val + 1] X) := by
  have hTwo : D (2 : A) = 0 := by
    simpa only [Nat.cast_ofNat] using D.map_natCast 2
  interval_cases j <;>
    simp [jetPolynomial, Function.iterate_succ_apply', Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add, hTwo] <;> ring

private theorem continuous_jetPolynomial (j : ℕ) (hj : j ≤ 4) :
    Continuous (jetPolynomial j (1 : ℝ)) := by
  interval_cases j <;> first | fun_prop | (unfold jetPolynomial; fun_prop)

private theorem uniform_normalized_polynomial_bound (D : ℝ) :
    ∃ N ≥ (1 : ℝ), ∀ j : ℕ, j ≤ 4 → ∀ v : Fin 4 → ℝ, (∀ i, |v i| ≤ D) →
      |jetPolynomial j 1 v| ≤ N := by
  let box := Icc (fun _ : Fin 4 => -D) (fun _ => D)
  let values := ⋃ j : Fin 5, (fun v => |jetPolynomial j.val 1 v|) '' box
  have hbox : IsCompact box := isCompact_Icc
  have hc : IsCompact values := isCompact_iUnion fun j : Fin 5 =>
    hbox.image ((continuous_jetPolynomial j.val (Nat.le_of_lt_succ j.isLt)).abs)
  obtain ⟨N, hN⟩ := hc.bddAbove
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro j hj v hv
  have hvBox : v ∈ box := ⟨fun i => (abs_le.mp (hv i)).1, fun i => (abs_le.mp (hv i)).2⟩
  have hvValues : |jetPolynomial j 1 v| ∈ values :=
    mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, ⟨v, hvBox, rfl⟩⟩
  exact (hN hvValues).trans (le_max_left _ _)

/-- Factor the polynomial by setting each shape derivative equal to the
height times its normalized value divided by the corresponding weight. -/
theorem factor_neck_scale (j : ℕ) (hj : 1 ≤ j) (h₄ : j ≤ 4)
    {X W : ℝ} (hX : 0 < X) (hW : 0 < W) (v : Fin 4 → ℝ) :
    jetPolynomial j X v =
      (X ^ 3 / W) ^ j * jetPolynomial j 1 (fun i => W ^ (i.val + 1) * v i / X) := by
  interval_cases j <;> simp [jetPolynomial] <;> field_simp [hX.ne', hW.ne']

/-- The normalized jet hypothesis in the F.2 implication follows from
the scalar shape-jet bounds and the label-jet identity. -/
theorem normalized_neck_bound_of_labelJets (D : ℝ) :
    ∃ N ≥ (1 : ℝ), ∀ (j : ℕ) (m l X W a : ℝ) (v : Fin 4 → ℝ),
      1 ≤ j → j ≤ 4 → 0 < m → 0 < l → 0 < X → 0 < W →
      (∀ i, |v i| ≤ D * X / W ^ (i.val + 1)) →
      a = (m ^ 3 / l) ^ j * jetPolynomial j X v →
      |a| ≤ N * ((m * X) ^ 3 / (l * W)) ^ j := by
  obtain ⟨N, hN, hUniform⟩ := uniform_normalized_polynomial_bound D
  refine ⟨N, hN, ?_⟩
  intro j m l X W a v hj hj₄ hm hl hX hW hShape hJet
  let u := fun i : Fin 4 => W ^ (i.val + 1) * v i / X
  have hu (i : Fin 4) : |u i| ≤ D := by
    change |W ^ (i.val + 1) * v i / X| ≤ D
    rw [abs_div, abs_mul, abs_of_pos hX, abs_of_nonneg (pow_nonneg hW.le _)]
    apply (div_le_iff₀ hX).2
    exact (mul_le_mul_of_nonneg_left (hShape i) (pow_nonneg hW.le _)).trans_eq (by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hW.ne')])
  have hpoly : |jetPolynomial j 1 u| ≤ N := hUniform j hj₄ u hu
  have hfactor := factor_neck_scale j hj hj₄ hX hW v
  change jetPolynomial j X v = (X ^ 3 / W) ^ j * jetPolynomial j 1 u at hfactor
  have hscales : (m ^ 3 / l) * (X ^ 3 / W) = (m * X) ^ 3 / (l * W) := by
    rw [mul_pow, div_mul_div_comm]
  rw [hJet, hfactor, ← mul_assoc, ← mul_pow, hscales, abs_mul,
    abs_of_nonneg (pow_nonneg (div_nonneg (pow_nonneg (mul_nonneg hm.le hX.le) _)
      (mul_nonneg hl.le hW.le)) _), mul_comm N]
  exact mul_le_mul_of_nonneg_left hpoly
    (pow_nonneg (div_nonneg (pow_nonneg (mul_nonneg hm.le hX.le) _) (mul_nonneg hl.le hW.le)) _)

end DropFormation.Manuscript.AppF.Lemma02NeckAlgebra
