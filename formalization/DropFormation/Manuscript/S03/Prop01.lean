import DropFormation.Manuscript.S03.Prop01WideDomain

/-!
# Proposition 3.1

Uniqueness holds over all tension ratios with finite moments. The proof
first locates the exponent in the introductory range and then uses the
same monotone density tilt on the full finite-moment domain.
-/

namespace DropFormation.Manuscript.S03.Prop01

/-- The unique compatible tension and the two exponent brackets. -/
theorem result :
    ∃ q₀ : ℝ, ∃ hq₀ : 1 < q₀, IsConsistentTension q₀ hq₀ ∧
      (∀ (q : ℝ) (hq : 1 < q), IsConsistentTension q hq → q = q₀) ∧
      1.42557838419 < q₀ ∧ q₀ < 1.42557838420 ∧
      2.1748717006384 < Prop01Tail.delta q₀ ∧ Prop01Tail.delta q₀ < 2.1748717006661 :=
  result_on_all_finite_moments

/-- The selected tension \(q_\infty\), fixed by the full finite-moment result. -/
noncomputable def selectedTension : ℝ := result.choose

theorem one_lt_selectedTension : 1 < selectedTension := result.choose_spec.choose

/-- The exponent \(\delta_0\) associated to the selected tension. -/
noncomputable def deltaZero : ℝ := Prop01Tail.delta selectedTension

theorem deltaZero_bounds : 2.1748717006384 < deltaZero ∧ deltaZero < 2.1748717006661 :=
  result.choose_spec.choose_spec.2.2.2.2

theorem two_lt_deltaZero : 2 < deltaZero :=
  (by norm_num : (2 : ℝ) < 2.1748717006384).trans deltaZero_bounds.1

theorem deltaZero_selected : Similarity.IsSelectedExponent deltaZero two_lt_deltaZero := by
  have hq : IsConsistentTension selectedTension one_lt_selectedTension :=
    result.choose_spec.choose_spec.1
  obtain ⟨h3, heq⟩ := (isConsistentTension_iff selectedTension one_lt_selectedTension).mp hq
  have h3' : deltaZero < (3 : ℕ) := by simpa [deltaZero] using h3
  have h4' : deltaZero < (4 : ℕ) := h3'.trans (by norm_num)
  exact ⟨h3, (Similarity.integrable_inv_profile_pow_iff deltaZero two_lt_deltaZero 3).mpr h3',
    (Similarity.integrable_inv_profile_pow_iff deltaZero two_lt_deltaZero 4).mpr h4', heq⟩

end DropFormation.Manuscript.S03.Prop01
