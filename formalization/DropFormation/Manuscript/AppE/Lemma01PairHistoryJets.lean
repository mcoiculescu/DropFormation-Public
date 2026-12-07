import DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation
import DropFormation.Manuscript.AppF.Lemma04LabelExpansion

/-!
# The three spatial derivatives of the centered fourth jet

In the terminal label coordinate the natural derivative is multiplied
by `(Hstar/H)^3`. The three derivatives of the centered profile use the
physical jets only through order seven.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryJets

open AppF.Lemma04LabelExpansion S05.Prop01JetIdentities

noncomputable section

def rawFirst (a : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  3 * a 1 y * a 4 y + a 5 y

def rawSecond (a : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  3 * a 2 y * a 4 y + 4 * a 1 y * a 5 y + a 6 y

def rawThird (a : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  3 * a 3 y * a 4 y - 6 * a 1 y * a 2 y * a 4 y + 7 * a 2 y * a 5 y -
    8 * a 1 y ^ (2 : ℕ) * a 5 y + 3 * a 1 y * a 6 y + a 7 y

/-- Differentiating the actual centered fourth jet gives the three
expressions used for the compactness of the rescaled histories. -/
theorem centeredFourth_spatial_derivatives {a : ℕ → ℝ → ℝ} {ρ : ℝ → ℝ} {b κ y : ℝ}
    (hρ : HasDerivAt ρ (-3 * (ρ y) ^ (2 : ℕ) * a 1 y) y)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → HasDerivAt (a j)
      (ρ y * (((j : ℝ) - 1) * a 1 y * a j y + a (j + 1) y)) y) :
    HasDerivAt (fun x => (a 4 x - a 4 0) / b ^ κ) (ρ y * rawFirst a y / b ^ κ) y ∧
    HasDerivAt (fun x => ρ x * rawFirst a x / b ^ κ) ((ρ y) ^ (2 : ℕ) * rawSecond a y / b ^ κ) y ∧
    HasDerivAt (fun x => (ρ x) ^ (2 : ℕ) * rawSecond a x / b ^ κ)
      ((ρ y) ^ (3 : ℕ) * rawThird a y / b ^ κ) y := by
  have h₁ := ha 1 (by decide) (by decide)
  have h₂ := ha 2 (by decide) (by decide)
  have h₄ := ha 4 (by decide) (by decide)
  have h₅ := ha 5 (by decide) (by decide)
  have h₆ := ha 6 (by decide) (by decide)
  refine ⟨((h₄.sub_const (a 4 0)).div_const (b ^ κ)).congr_deriv ?_, ?_, ?_⟩
  · norm_num [rawFirst]
  · have hD := (((h₁.const_mul 3).mul h₄).add h₅)
    exact ((hρ.mul hD).div_const (b ^ κ)).congr_deriv (by norm_num [rawFirst, rawSecond]; ring)
  · have hD := (((h₂.const_mul 3).mul h₄).add ((h₁.const_mul 4).mul h₅)).add h₆
    exact (((hρ.pow 2).mul hD).div_const (b ^ κ)).congr_deriv
      (by norm_num [rawSecond, rawThird]; ring)

/-- The radius derivative has the exact factor that appears in the
ordinary derivative recurrences. -/
theorem hasDerivAt_radiusRatio {H : ℝ → ℝ} {Hstar a₁ x : ℝ} (hH : 0 < H x)
    (hD : HasDerivAt H (Hstar ^ (3 : ℕ) * a₁ / H x ^ (2 : ℕ)) x) :
    HasDerivAt (fun y => (Hstar / H y) ^ (3 : ℕ))
      (-3 * ((Hstar / H x) ^ (3 : ℕ)) ^ (2 : ℕ) * a₁) x := by
  have hRatio := (hasDerivAt_const x Hstar).div hD hH.ne'
  refine (hRatio.pow 3).congr_deriv ?_
  norm_num
  field_simp [hH.ne']

/-- The first differentiated jet uses only terms of weight at least
the saturated exponent `κ`. -/
theorem abs_rawFirst_le {a : ℕ → ℝ → ℝ} {y b κ U₁ U₄ U₅ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hκ : κ ≤ 5) (hU₁ : 0 ≤ U₁) (hU₄ : 0 ≤ U₄)
    (h₁ : |a 1 y| ≤ U₁ * b) (h₄ : |a 4 y| ≤ U₄ * b ^ (4 : ℕ))
    (h₅ : |a 5 y| ≤ U₅ * b ^ κ) :
    |rawFirst a y| ≤ (3 * U₁ * U₄ + U₅) * b ^ κ := by
  have hPower : b ^ (5 : ℕ) ≤ b ^ κ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb₁ hκ
  unfold rawFirst
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ 3 * (U₁ * b) * (U₄ * b ^ (4 : ℕ)) + U₅ * b ^ κ :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₄
        (abs_nonneg _) (by positivity)) h₅
    _ = (3 * U₁ * U₄) * b ^ (5 : ℕ) + U₅ * b ^ κ := by ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hPower (by positivity)) le_rfl

/-- The global first derivative has the height power that controls the
polynomial growth of the centered profile on the label lift. -/
theorem abs_normalizedFirst_le {a : ℕ → ℝ → ℝ} {y H Hstar ε ω κ B : ℝ}
    (hH : 0 < H) (hStar : 0 < Hstar) (hε : 0 < ε)
    (hJet : |rawFirst a y| ≤ B * (ε * H ^ ω) ^ κ) :
    |(Hstar / H) ^ (3 : ℕ) * rawFirst a y / (ε * Hstar ^ ω) ^ κ| ≤
      B * (H / Hstar) ^ (ω * κ - 3) := by
  have hBase := mul_pos hε (Real.rpow_pos_of_pos hStar ω)
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hBase κ), abs_mul,
    abs_of_pos (pow_pos (div_pos hStar hH) _)]
  calc
    _ ≤ (Hstar / H) ^ (3 : ℕ) * (B * (ε * H ^ ω) ^ κ) / (ε * Hstar ^ ω) ^ κ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJet (by positivity))
        (Real.rpow_pos_of_pos hBase κ).le
    _ = _ := by
      rw [Real.mul_rpow hε.le (Real.rpow_nonneg hH.le ω), ← Real.rpow_mul hH.le,
        Real.mul_rpow hε.le (Real.rpow_nonneg hStar.le ω), ← Real.rpow_mul hStar.le,
        Real.rpow_sub (div_pos hH hStar), Real.div_rpow hH.le hStar.le,
        Real.div_rpow hH.le hStar.le, div_pow]
      simp only [Real.rpow_ofNat]
      field_simp [(Real.rpow_pos_of_pos hε κ).ne', (Real.rpow_pos_of_pos hStar (ω * κ)).ne',
        hH.ne', hStar.ne']

/-- The physical jets on the rescaled volume label have the natural
derivative recurrence with the exact factor from the terminal radius. -/
theorem hasDerivAt_pulledJet_terminalScale {h Z : ℝ → ℝ} {s₁ Hstar y : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hh : ∀ s, DifferentiableAt ℝ h (Z s))
    (hJet : ∀ s, DifferentiableAt ℝ (iteratedDeriv j h) (Z s))
    (hH : ∀ s, 0 < h (Z s))
    (hZ : ∀ s, HasDerivAt Z ((h (Z s) ^ (2 : ℕ))⁻¹) s) :
    let L := fun v : ℝ => s₁ + Hstar ^ (3 : ℕ) * v
    let a := fun j v => pulledJet h Z j (L v)
    let ρ := (Hstar / h (Z (L y))) ^ (3 : ℕ)
    HasDerivAt (a j) (ρ * (((j : ℝ) - 1) * a 1 y * a j y + a (j + 1) y)) y := by
  intro L a ρ
  have hLin : HasDerivAt L (Hstar ^ (3 : ℕ)) y := by
    simpa only [L, mul_one] using ((hasDerivAt_id' y).const_mul (Hstar ^ (3 : ℕ))).const_add s₁
  refine ((hasDerivAt_pulledJet hj (hh (L y)) (hJet (L y)) (hH (L y)).ne' (hZ (L y))).comp
    y hLin).congr_deriv ?_
  rw [Nat.cast_sub hj, Nat.cast_one]
  change (((j : ℝ) - 1) * a 1 y * a j y + a (j + 1) y) / h (Z (L y)) ^ (3 : ℕ) *
    Hstar ^ (3 : ℕ) = _
  dsimp only [ρ]
  rw [div_pow]
  ring

/-- The exact first-jet formula supplies the derivative of the reciprocal
radius in the same rescaled volume label. -/
theorem hasDerivAt_pulledRadius_terminalScale {h Z : ℝ → ℝ} {s₁ Hstar y : ℝ}
    (hh : ∀ s, DifferentiableAt ℝ h (Z s)) (hH : ∀ s, 0 < h (Z s))
    (hZ : ∀ s, HasDerivAt Z ((h (Z s) ^ (2 : ℕ))⁻¹) s) :
    let L := fun v : ℝ => s₁ + Hstar ^ (3 : ℕ) * v
    let H := fun v => h (Z (L v))
    let ρ := fun v => (Hstar / H v) ^ (3 : ℕ)
    HasDerivAt ρ (-3 * (ρ y) ^ (2 : ℕ) * pulledJet h Z 1 (L y)) y := by
  intro L H ρ
  have hLin : HasDerivAt L (Hstar ^ (3 : ℕ)) y := by
    simpa only [L, mul_one] using ((hasDerivAt_id' y).const_mul (Hstar ^ (3 : ℕ))).const_add s₁
  have hComp := ((hh (L y)).hasDerivAt.comp (L y) (hZ (L y))).comp y hLin
  have hDeriv : HasDerivAt H (Hstar ^ (3 : ℕ) * pulledJet h Z 1 (L y) / H y ^ (2 : ℕ)) y := by
    refine hComp.congr_deriv ?_
    rw [pulledJet, jet_one]
    change deriv h (Z (L y)) * (h (Z (L y)) ^ (2 : ℕ))⁻¹ * Hstar ^ (3 : ℕ) =
      Hstar ^ (3 : ℕ) * deriv h (Z (L y)) / h (Z (L y)) ^ (2 : ℕ)
    ring
  exact hasDerivAt_radiusRatio (hH (L y)) hDeriv

end

end DropFormation.Manuscript.AppE.Lemma01PairHistoryJets
