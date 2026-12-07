import DropFormation.Manuscript.AppA.Lemma04Integral

/-!
# Lemma A.4

Uniform two-term sector asymptotics for the modified Bessel functions of orders
zero and one. The expression \((2\pi z)^{1/2}\) uses the principal complex power.
-/

namespace DropFormation.Manuscript.AppA.Lemma04

open DropFormation.Manuscript.AppA.Lemma04Integral

theorem result (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ (ν : ℕ) (z : ℂ), (ν = 0 ∨ ν = 1) → R ≤ ‖z‖ →
        |z.arg| ≤ Real.pi / 2 - δ →
        ∃ ε : ℂ, ‖ε‖ ≤ C / ‖z‖ ^ 2 ∧
          besselCosine ν z =
            (Complex.exp z / ((2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))) *
              (1 + (1 / 8 - (ν : ℂ) / 2) / z + ε) := by
  obtain ⟨C0, R0, hC0, hR0, h0⟩ :=
    bessel_sector_expansion (ν := 0) (.inl rfl) hδ₀ hδ₁
  obtain ⟨C1, R1, hC1, hR1, h1⟩ :=
    bessel_sector_expansion (ν := 1) (.inr rfl) hδ₀ hδ₁
  refine ⟨max C0 C1, max R0 R1, hC0.trans_le (le_max_left _ _),
    hR0.trans_le (le_max_left _ _), ?_⟩
  intro ν z hν hz hsector
  let Z := (2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ)
  let ε := Z * besselCosine ν z / Complex.exp z - (1 + (1 / 8 - (ν : ℂ) / 2) / z)
  have hzne : z ≠ 0 := norm_pos_iff.mp (hR0.trans_le ((le_max_left _ _).trans hz))
  have hZ : Z ≠ 0 := by
    unfold Z
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hzne)]
    exact Complex.exp_ne_zero _
  refine ⟨ε, ?_, ?_⟩
  · rcases hν with rfl | rfl
    · exact (h0 z ((le_max_left _ _).trans hz) hsector).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact (h1 z ((le_max_right _ _).trans hz) hsector).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · change besselCosine ν z = Complex.exp z / Z * (1 + (1 / 8 - (ν : ℂ) / 2) / z + ε)
    rw [show 1 + (1 / 8 - (ν : ℂ) / 2) / z + ε =
      Z * besselCosine ν z / Complex.exp z by dsimp [ε]; ring]
    field_simp [Complex.exp_ne_zero z, hZ]

end DropFormation.Manuscript.AppA.Lemma04
