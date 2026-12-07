import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The radius-window decay exponent in Lemma C.6

The quarter-window lies at least `M/8` normalized units inside the common
half-window. The square root of the strain energy yields the factor with
exponent `log(1/θ)/48`.
-/

namespace DropFormation.Manuscript.AppC.Lemma06DecayRate

open MeasureTheory Set
open Lemma02EnergyGeometry Lemma02RampCancellation Lemma02Stress Lemma06Cutoff

/-- The rate (c_1 = \log(1/\theta)/48) in Lemma C.6. -/
noncomputable def localizationDecayRate (θ : ℝ) : ℝ := (1 / 48) * Real.log (1 / θ)

theorem localizationDecayRate_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 < localizationDecayRate θ := by
  unfold localizationDecayRate
  exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hθ.1).2 (by simpa using hθ.2)))

theorem sqrt_decay_factor_le {θ M d : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hd : M / 8 ≤ d) :
    Real.sqrt (θ ^ ⌊(d - 1) / 3⌋) ≤
      θ ^ (-(2 / 3) : ℝ) * Real.exp (-(localizationDecayRate θ) * M) := by
  let n : ℤ := ⌊(d - 1) / 3⌋
  have hFloor : (d - 1) / 3 - 1 < (n : ℝ) := Int.sub_one_lt_floor _
  have hExponent : M / 48 - 2 / 3 ≤ (n : ℝ) * (1 / 2) := by
    linarith only [hd, hFloor]
  calc
    Real.sqrt (θ ^ n) = θ ^ ((n : ℝ) * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_mul hθ.1.le, Real.rpow_intCast]
    _ ≤ θ ^ (M / 48 - 2 / 3) := Real.rpow_le_rpow_of_exponent_ge hθ.1 hθ.2.le hExponent
    _ = θ ^ (-(2 / 3) : ℝ) * Real.exp (-(localizationDecayRate θ) * M) := by
      rw [show M / 48 - (2 / 3 : ℝ) = -(2 / 3) + M / 48 by ring,
        Real.rpow_add hθ.1]
      congr 1
      rw [Real.rpow_def_of_pos hθ.1, localizationDecayRate, one_div θ, Real.log_inv]
      congr 1
      ring

theorem sqrt_energy_le_of_decay {θ M d E₀ E₁ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hd : M / 8 ≤ d) (hDecay : E₁ ≤ θ ^ ⌊(d - 1) / 3⌋ * E₀) :
    Real.sqrt E₁ ≤ θ ^ (-(2 / 3) : ℝ) * Real.exp (-(localizationDecayRate θ) * M) * Real.sqrt E₀ := by
  calc
    _ ≤ Real.sqrt (θ ^ ⌊(d - 1) / 3⌋ * E₀) := Real.sqrt_le_sqrt hDecay
    _ = Real.sqrt (θ ^ ⌊(d - 1) / 3⌋) * Real.sqrt E₀ :=
      Real.sqrt_mul (zpow_nonneg hθ.1.le _) E₀
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_decay_factor_le hθ hd) (Real.sqrt_nonneg _)

/-- Specialize the C.2 energy inequality to the actual quarter-window in
central-radius coordinates. -/
theorem sqrt_strain_energy_quarterWindow_le {H : ℝ → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} {θ M R : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hM : 20 < M) (hR : 0 < R) (hUpper : R ≤ 2)
    (hDecay : ∀ d, 1 ≤ d → d ≤ (((M / 2) / R) - (-((M / 2) / R))) / 2 →
      energy H (fun x => strainDensity (A x)) (-((M / 2) / R)) ((M / 2) / R) d ≤
        θ ^ ⌊(d - 1) / 3⌋ * energy H (fun x => strainDensity (A x)) (-((M / 2) / R)) ((M / 2) / R) 0) :
    Real.sqrt (∫ x in rampSlab H (Icc (-((M / 4) / R)) ((M / 4) / R)), strainDensity (A x)) ≤
      θ ^ (-(2 / 3) : ℝ) * Real.exp (-(localizationDecayRate θ) * M) *
        Real.sqrt (∫ x in rampSlab H (Icc (-((M / 2) / R)) ((M / 2) / R)), strainDensity (A x)) := by
  let d := (M / 2 - M / 4) / R
  have hNonnegM : 0 ≤ M := by linarith only [hM]
  have hd : M / 8 ≤ d := discarded_width_in_radius_units hNonnegM hR hUpper
  have hd₁ : 1 ≤ d := by linarith only [hM, hd]
  have hd₂ : d ≤ (((M / 2) / R) - (-((M / 2) / R))) / 2 := by
    dsimp only [d]
    have hdQuarter : 0 ≤ (M / 4) / R := by positivity
    rw [sub_div]
    linarith only [hdQuarter]
  have hLeft : -((M / 2) / R) + d = -((M / 4) / R) := by
    dsimp only [d]
    rw [sub_div]
    ring
  have hRight : (M / 2) / R - d = (M / 4) / R := by
    dsimp only [d]
    rw [sub_div]
    ring
  simpa only [energy, hLeft, hRight, add_zero, sub_zero] using
    sqrt_energy_le_of_decay hθ hd (hDecay d hd₁ hd₂)

end DropFormation.Manuscript.AppC.Lemma06DecayRate
