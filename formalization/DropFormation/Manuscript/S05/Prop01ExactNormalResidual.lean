import DropFormation.Manuscript.S05.Prop01ComparisonTaylor
import DropFormation.Manuscript.S05.Prop01PolynomialResidual

/-!
# Exact normal-factor terms of the quintic residual

The cancellation is performed with the Taylor polynomials for the graph
normal. The pressure used by the comparison retains the exact normal
factor. The residuals below restore the corresponding terms in both
momentum components and in the normalized radial wall traction.
-/

namespace DropFormation.Manuscript.S05.Prop01ExactNormalResidual

open Prop01ComparisonRecursion Prop01ComparisonTaylor Prop01JetIdentities

noncomputable section

/-- The exact reciprocal of the graph metric at a slope `a₁`. -/
def normalFactor (a₁ : ℝ) : ℝ := (Real.sqrt (1 + a₁ ^ 2))⁻¹

def normalPolynomial (a₁ : ℝ) : ℝ := 1 - a₁ ^ 2 / 2 + 3 * a₁ ^ 4 / 8

def normalCubePolynomial (a₁ : ℝ) : ℝ := 1 - 3 * a₁ ^ 2 / 2 + 15 * a₁ ^ 4 / 8

private theorem iotaJet_expansion : iotaJet =
    [⟨⟨0, 0, [1, 1, 1, 1]⟩, 3 / 8⟩, ⟨⟨0, 0, []⟩, 1⟩, ⟨⟨0, 0, [1, 1]⟩, -1 / 2⟩] := by
  decide +kernel

private theorem iotaCubedJet_expansion : iotaCubedJet =
    [⟨⟨0, 0, [1, 1, 1, 1]⟩, 15 / 8⟩, ⟨⟨0, 0, []⟩, 1⟩, ⟨⟨0, 0, [1, 1]⟩, -3 / 2⟩] := by
  decide +kernel

theorem evaluate_iotaJet (ρ θ : ℝ) (a : ℕ → ℝ) :
    evaluate ρ θ a iotaJet = normalPolynomial (a 1) := by
  rw [iotaJet_expansion]
  norm_num [evaluate, Term.eval, Powers.eval, normalPolynomial]
  ring

theorem evaluate_iotaCubedJet (ρ θ : ℝ) (a : ℕ → ℝ) :
    evaluate ρ θ a iotaCubedJet = normalCubePolynomial (a 1) := by
  rw [iotaCubedJet_expansion]
  norm_num [evaluate, Term.eval, Powers.eval, normalCubePolynomial]
  ring

def normalTail (a₁ : ℝ) : ℝ := normalFactor a₁ - normalPolynomial a₁

def normalCubeTail (a₁ : ℝ) : ℝ := normalFactor a₁ ^ 3 - normalCubePolynomial a₁

/-- Natural derivative of `normalTail` on an actual radius profile. -/
def normalTailD (a₁ a₂ : ℝ) : ℝ :=
  a₁ * a₂ * (1 - 3 * a₁ ^ 2 / 2 - normalFactor a₁ ^ 3)

private theorem hasDerivAt_normalTail {h : ℝ → ℝ} {z : ℝ} (hd : DifferentiableAt ℝ (deriv h) z) :
    HasDerivAt (fun y => normalTail (jet h 1 y))
      (normalTailD (deriv h z) (deriv (deriv h) z)) z := by
  let d := deriv h z
  let d₂ := deriv (deriv h) z
  have hPoly : HasDerivAt (fun y => normalPolynomial (deriv h y))
      (0 - (2 * d ^ (2 - 1) * d₂) / 2 + (3 * (4 * d ^ (4 - 1) * d₂)) / 8) z := by
    exact ((hasDerivAt_const z (1 : ℝ)).sub ((hd.hasDerivAt.fun_pow 2).div_const 2)).add
      (((hd.hasDerivAt.fun_pow 4).const_mul 3).div_const 8)
  have hTail : (fun y => normalTail (jet h 1 y)) =
      fun y => inverseSlope h y - normalPolynomial (deriv h y) := by
    funext y
    simp only [jet_one, normalTail, normalFactor, inverseSlope]
  rw [hTail]
  apply ((hasDerivAt_inverseSlope hd).sub hPoly).congr_deriv
  simp only [d, d₂, normalTailD, normalFactor, inverseSlope, Nat.reduceSub]
  ring

theorem D_normalTail {h : ℝ → ℝ} {z : ℝ} (hd : DifferentiableAt ℝ (deriv h) z) :
    D h (fun y => normalTail (jet h 1 y)) z = normalTailD (jet h 1 z) (jet h 2 z) := by
  rw [D, (hasDerivAt_normalTail hd).deriv, jet_one, jet_two]
  unfold normalTailD
  ring

/-- The pressure weight `−1` contributes the extra `−a₁` term to the
normalized axial residual. -/
theorem axial_normalTail_pressure {h : ℝ → ℝ} {z : ℝ}
    (hh : DifferentiableAt ℝ h z) (hd : DifferentiableAt ℝ (deriv h) z) (hz : h z ≠ 0) :
    h z ^ 2 * deriv (fun y => normalTail (jet h 1 y) / h y) z =
      normalTailD (jet h 1 z) (jet h 2 z) - jet h 1 z * normalTail (jet h 1 z) := by
  rw [((hasDerivAt_normalTail hd).fun_div hh.hasDerivAt hz).deriv,
    mul_div_cancel₀ _ (pow_ne_zero _ hz), jet_one, jet_two]
  unfold normalTailD
  ring

/-- Reconstructed pressure with the Taylor normal factor. -/
def taylorPressure (A : Comparison) (ρ θ : ℝ) (a : ℕ → ℝ) : ℝ :=
  2 * evaluate ρ θ a (sectionMean (axialStrain A)) + 2 * evaluate ρ θ a iotaJet - θ +
    evaluate ρ θ a A.pressureCorrection

/-- Replacing the Taylor capillary term in the reconstructed pressure adds
exactly twice the normal tail, independent of the radial variable. -/
theorem physicalPressure_sub_taylor (A : Comparison) (ρ θ : ℝ) (a : ℕ → ℝ) :
    physicalPressure A ρ θ a - taylorPressure A ρ θ a = 2 * normalTail (a 1) := by
  rw [physicalPressure, taylorPressure, evaluate_iotaJet, normalTail, normalFactor]
  simp only [div_eq_mul_inv]
  ring

theorem radial_deriv_physicalPressure (A : Comparison) (ρ θ : ℝ) (a : ℕ → ℝ) :
    deriv (fun r => physicalPressure A r θ a) ρ = deriv (fun r => taylorPressure A r θ a) ρ := by
  have heq : (fun r => physicalPressure A r θ a) =
      fun r => taylorPressure A r θ a + 2 * normalTail (a 1) := by
    funext r
    exact (sub_eq_iff_eq_add.mp (physicalPressure_sub_taylor A r θ a)).trans (add_comm _ _)
  rw [heq, deriv_add_const]

/-- The radial momentum is unchanged by restoring exact pressure, since the
pressure addition depends only on the axial variable. -/
def radialResidual (A : Comparison) (ρ θ : ℝ) (a : ℕ → ℝ) : ℝ :=
  evaluate ρ θ a (radialMomentum A)

/-- In the axial momentum the pressure addition enters as `−2 Z₋₁` of the
normal tail. The tail is independent of `ρ`. -/
def axialResidual (A : Comparison) (ρ θ : ℝ) (a : ℕ → ℝ) : ℝ :=
  evaluate ρ θ a (axialMomentum A) - 2 * (normalTailD (a 1) (a 2) - a 1 * normalTail (a 1))

/-- In `h g_r / ι` the pressure and the curvature contribute the indicated
normal tails at the wall. -/
def wallResidual (A : Comparison) (θ : ℝ) (a : ℕ → ℝ) : ℝ :=
  evaluate 1 θ a (radialTraction A) - normalTail (a 1) - a 2 * normalCubeTail (a 1)

private theorem normal_tails_le {ν s a₁ a₂ : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (h₁ : |a₁| ≤ s) (h₂ : |a₂| ≤ 1) :
    let W := s ^ min (5 : ℝ) ν
    |normalTail a₁| ≤ (5 / 16) * W ∧
    |normalCubeTail a₁| ≤ (35 / 16) * W ∧
    |normalTailD a₁ a₂| ≤ (15 / 8) * W := by
  let W := s ^ min (5 : ℝ) ν
  have hPow (n : ℕ) (hn : 5 ≤ n) : s ^ n ≤ W := by
    change s ^ n ≤ s ^ min (5 : ℝ) ν
    rw [← Real.rpow_natCast s n]
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_exponent_ge' hs hs₁ (le_min (by norm_num) hν.le)
      ((min_le_left _ _).trans hn')
  have hPower (n : ℕ) : (a₁ ^ 2) ^ n ≤ s ^ (2 * n) := by
    calc
      _ = (|a₁| ^ 2) ^ n := by rw [sq_abs]
      _ ≤ (s ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) h₁ _) _
      _ = _ := (pow_mul s 2 n).symm
  have hSix : (a₁ ^ 2) ^ 3 ≤ W := (hPower 3).trans (hPow 6 (by decide))
  have hNormal : normalPolynomial a₁ = 1 - a₁ ^ 2 / 2 + 3 * (a₁ ^ 2) ^ 2 / 8 := by
    unfold normalPolynomial
    ring
  have hCube : normalCubePolynomial a₁ = 1 - 3 * a₁ ^ 2 / 2 + 15 * (a₁ ^ 2) ^ 2 / 8 := by
    unfold normalCubePolynomial
    ring
  have hLinear : |1 - 3 * a₁ ^ 2 / 2 - normalFactor a₁ ^ 3| ≤ (15 / 8) * (a₁ ^ 2) ^ 2 := by
    rw [abs_sub_comm, normalFactor]
    exact abs_inverseSqrtCubed_sub_linear_le (sq_nonneg a₁)
  refine ⟨?_, ?_, ?_⟩
  · rw [normalTail, normalFactor, hNormal]
    exact (abs_inverseSqrt_sub_quadratic_le (sq_nonneg a₁)).trans
      (mul_le_mul_of_nonneg_left hSix (by norm_num))
  · rw [normalCubeTail, normalFactor, hCube]
    exact (abs_inverseSqrtCubed_sub_quadratic_le (sq_nonneg a₁)).trans
      (mul_le_mul_of_nonneg_left hSix (by norm_num))
  · rw [normalTailD, abs_mul, abs_mul]
    have hProd : |a₁| * |a₂| ≤ s := (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
    have hLinear' : |1 - 3 * a₁ ^ 2 / 2 - normalFactor a₁ ^ 3| ≤ (15 / 8) * s ^ (4 : ℕ) :=
      hLinear.trans (mul_le_mul_of_nonneg_left (hPower 2) (by norm_num))
    calc
      _ ≤ s * ((15 / 8) * s ^ (4 : ℕ)) :=
        mul_le_mul hProd hLinear' (abs_nonneg _) hs
      _ = (15 / 8) * s ^ (5 : ℕ) := by ring
      _ ≤ (15 / 8) * W := mul_le_mul_of_nonneg_left (hPow 5 le_rfl) (by norm_num)

/-- Restoring the exact normal factor preserves the quintic residual bound.
The bound is uniform across the unit disk and at the wall. -/
theorem exact_quintic_residuals_le {ν s ρ θ : ℝ} {a : ℕ → ℝ}
    (hν : (2 : ℝ) ≤ ν) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hρ : |ρ| ≤ 1)
    (hA : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → |a j| ≤ s ^ min (j : ℝ) ν) :
    let C := Prop01PolynomialResidual.quinticResidualConstant + 5
    let W := (1 + |θ|) * s ^ min (5 : ℝ) ν
    |radialResidual (comparison 5) ρ θ a| ≤ C * W ∧
    |axialResidual (comparison 5) ρ θ a| ≤ C * W ∧
    |wallResidual (comparison 5) θ a| ≤ C * W := by
  let C := Prop01PolynomialResidual.quinticResidualConstant
  let P := s ^ min (5 : ℝ) ν
  let W := (1 + |θ|) * P
  change |radialResidual (comparison 5) ρ θ a| ≤ (C + 5) * W ∧
    |axialResidual (comparison 5) ρ θ a| ≤ (C + 5) * W ∧
    |wallResidual (comparison 5) θ a| ≤ (C + 5) * W
  have hν₁ : (1 : ℝ) ≤ ν := (by norm_num : (1 : ℝ) ≤ 2).trans hν
  have hν₀ : 0 < ν := zero_lt_one.trans_le hν₁
  have hA₁ : |a 1| ≤ s := by
    simpa only [Nat.cast_one, min_eq_left hν₁, Real.rpow_one] using hA 1 le_rfl (by decide)
  have hA₂ : |a 2| ≤ 1 :=
    (hA 2 (by decide) (by decide)).trans (Real.rpow_le_one hs hs₁ (le_min (by positivity) hν₀.le))
  have hA₁' := hA₁.trans hs₁
  have hP : 0 ≤ P := Real.rpow_nonneg hs _
  have hPW : P ≤ W := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg θ) : (1 : ℝ) ≤ 1 + |θ|) hP
  have hW := hP.trans hPW
  have hBudget {k : ℝ} (hk₀ : 0 ≤ k) (hk₅ : k ≤ 5) : k * P ≤ 5 * W :=
    (mul_le_mul_of_nonneg_left hPW hk₀).trans (mul_le_mul_of_nonneg_right hk₅ hW)
  obtain ⟨hR, hZ, _⟩ := Prop01PolynomialResidual.quintic_polynomial_residuals_le hν₀ hs hs₁ hρ hA
  have hr : |radialResidual (comparison 5) ρ θ a| ≤ C * W := by
    simpa only [radialResidual, C, W, P, mul_assoc] using hR
  have hz : |evaluate ρ θ a (axialMomentum (comparison 5))| ≤ C * W := by
    simpa only [C, W, P, mul_assoc] using hZ
  have hWall : |evaluate 1 θ a (radialTraction (comparison 5))| ≤ C * W := by
    simpa only [C, W, P, mul_assoc] using
      (Prop01PolynomialResidual.quintic_polynomial_residuals_le (ρ := 1) hν₀ hs hs₁
        (by norm_num) hA).2.2
  obtain ⟨hN, hCube, hD⟩ := normal_tails_le hν₀ hs hs₁ hA₁ hA₂
  have hNTimes : |a 1 * normalTail (a 1)| ≤ (5 / 16) * P := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right hA₁' (abs_nonneg _)).trans_eq (one_mul _)).trans hN
  have hCubeTimes : |a 2 * normalCubeTail (a 1)| ≤ (35 / 16) * P := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right hA₂ (abs_nonneg _)).trans_eq (one_mul _)).trans hCube
  have hDiff : |normalTailD (a 1) (a 2) - a 1 * normalTail (a 1)| ≤ (35 / 16) * P :=
    (abs_sub _ _).trans ((add_le_add hD hNTimes).trans_eq (by ring))
  refine ⟨hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hW), ?_, ?_⟩
  · unfold axialResidual
    calc
      _ ≤ |evaluate ρ θ a (axialMomentum (comparison 5))| +
          2 * |normalTailD (a 1) (a 2) - a 1 * normalTail (a 1)| := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
          abs_sub (evaluate ρ θ a (axialMomentum (comparison 5)))
            (2 * (normalTailD (a 1) (a 2) - a 1 * normalTail (a 1)))
      _ ≤ C * W + 2 * ((35 / 16) * P) :=
        add_le_add hz (mul_le_mul_of_nonneg_left hDiff (by norm_num))
      _ = C * W + (35 / 8) * P := by ring
      _ ≤ C * W + 5 * W := add_le_add le_rfl (hBudget (k := 35 / 8) (by norm_num) (by norm_num))
      _ = (C + 5) * W := by ring
  · unfold wallResidual
    calc
      _ ≤ |evaluate 1 θ a (radialTraction (comparison 5))| + |normalTail (a 1)| +
          |a 2 * normalCubeTail (a 1)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ C * W + (5 / 16) * P + (35 / 16) * P := add_le_add (add_le_add hWall hN) hCubeTimes
      _ = C * W + (5 / 2) * P := by ring
      _ ≤ C * W + 5 * W := add_le_add le_rfl (hBudget (k := 5 / 2) (by norm_num) (by norm_num))
      _ = (C + 5) * W := by ring

end

end DropFormation.Manuscript.S05.Prop01ExactNormalResidual
