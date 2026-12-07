import DropFormation.Manuscript.S05.Prop01ComparisonRecursion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp

/-!
# Radial integration in the comparison construction

The radial primitives and section normalization used by the coefficient
recurrence evaluate to the corresponding real integrals, including at the
axis for the regular flux primitive.
-/

namespace DropFormation.Manuscript.S05.Prop01RadialProfiles

open Prop01ComparisonRecursion

private theorem continuous_term (θ : ℝ) (a : ℕ → ℝ) (t : Term) :
    Continuous (fun r => t.eval r θ a) := by
  unfold Term.eval Powers.eval
  fun_prop

theorem continuous_evaluate_radius (θ : ℝ) (a : ℕ → ℝ) (p : Expansion) :
    Continuous (fun r => evaluate r θ a p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih => exact (continuous_term θ a t).add ih

private theorem integral_weighted_term (θ : ℝ) (a : ℕ → ℝ) (t : Term) (ρ : ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..ρ, y ^ k * t.eval y θ a) =
      (t.coeff : ℝ) * θ ^ t.powers.force * (t.powers.jets.map a).prod *
        (ρ ^ (t.powers.radial + k + 1) / ((t.powers.radial : ℝ) + k + 1)) := by
  let c := (t.coeff : ℝ) * θ ^ t.powers.force * (t.powers.jets.map a).prod
  have heq : (fun y => y ^ k * t.eval y θ a) = fun y => c * y ^ (t.powers.radial + k) := by
    funext y
    simp only [Term.eval, Powers.eval, c, pow_add]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, c]

/-- The mean-zero normalization is applied after this actual primitive. -/
theorem evaluate_radialPrimitive_integral (θ : ℝ) (a : ℕ → ℝ) (ρ : ℝ) (p : Expansion) :
    evaluate ρ θ a (radialPrimitive p) = ∫ y in (0 : ℝ)..ρ, evaluate y θ a p := by
  unfold radialPrimitive
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have hTerm := integral_weighted_term θ a t ρ 0
    simp only [pow_zero, one_mul, add_zero, Nat.cast_zero] at hTerm
    have hSplit : (∫ y in (0 : ℝ)..ρ, evaluate y θ a (t :: p)) =
        (∫ y in (0 : ℝ)..ρ, t.eval y θ a) + ∫ y in (0 : ℝ)..ρ, evaluate y θ a p :=
      intervalIntegral.integral_add ((continuous_term θ a t).intervalIntegrable 0 ρ)
        ((continuous_evaluate_radius θ a p).intervalIntegrable 0 ρ)
    rw [hSplit, hTerm, ← ih]
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, Rat.cast_div, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one]
    ring

/-- The polynomial regular extension of `ρ⁻¹ ∫₀^ρ y B(y) dy` satisfies its
defining flux identity on the whole normalized radius line. -/
theorem evaluate_radialFluxPrimitive_mul (θ : ℝ) (a : ℕ → ℝ) (ρ : ℝ) (p : Expansion) :
    ρ * evaluate ρ θ a (radialFluxPrimitive p) = ∫ y in (0 : ℝ)..ρ, y * evaluate y θ a p := by
  unfold radialFluxPrimitive
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have hTerm := integral_weighted_term θ a t ρ 1
    simp only [pow_one, Nat.cast_one, add_assoc, one_add_one_eq_two] at hTerm
    have hSplit : (∫ y in (0 : ℝ)..ρ, y * evaluate y θ a (t :: p)) =
        (∫ y in (0 : ℝ)..ρ, y * t.eval y θ a) + ∫ y in (0 : ℝ)..ρ, y * evaluate y θ a p := by
      simp only [evaluate, mul_add]
      exact intervalIntegral.integral_add
        ((continuous_id.mul (continuous_term θ a t)).intervalIntegrable 0 ρ)
        ((continuous_id.mul (continuous_evaluate_radius θ a p)).intervalIntegrable 0 ρ)
    rw [hSplit, hTerm, ← ih]
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, Rat.cast_div, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_ofNat,
      show ρ ^ (t.powers.radial + 2) = ρ ^ (t.powers.radial + 1) * ρ from
        pow_succ ρ (t.powers.radial + 1)]
    ring

/-- The section mean is the actual disk average of the scalar radial profile. -/
theorem evaluate_sectionMean_integral (θ : ℝ) (a : ℕ → ℝ) (ρ : ℝ) (p : Expansion) :
    evaluate ρ θ a (sectionMean p) = 2 * ∫ y in (0 : ℝ)..1, y * evaluate y θ a p := by
  rw [← evaluate_radialFluxPrimitive_mul θ a 1 p, one_mul]
  unfold sectionMean radialFluxPrimitive
  rw [evaluate_collect, evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, pow_zero, one_pow, Rat.cast_mul,
      Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, mul_add] at ih ⊢
    rw [ih]
    ring

theorem quintic_zero_section_means (θ : ℝ) (a : ℕ → ℝ) :
    (2 * ∫ y in (0 : ℝ)..1, y * evaluate y θ a (comparison 5).v) = 0 ∧
    (2 * ∫ y in (0 : ℝ)..1, y * evaluate y θ a (comparison 5).pressureCorrection) = 0 := by
  constructor
  · simp only [← evaluate_sectionMean_integral θ a 0, zeroSectionMeans.2.2.1, evaluate]
  · simp only [← evaluate_sectionMean_integral θ a 0, zeroSectionMeans.2.2.2, evaluate]

/-- The axial mean obtained by integrating the prescribed strain divided by
the radius. -/
noncomputable def comparisonMean (h b : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, b y / h y

theorem hasDerivAt_comparisonMean {h b : ℝ → ℝ} (hh : Continuous h) (hb : Continuous b)
    (hPos : ∀ z, 0 < h z) (z : ℝ) : HasDerivAt (comparisonMean h b) (b z / h z) z := by
  have hc : Continuous (fun y => b y / h y) := hb.div hh (fun y => (hPos y).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- A periodic comparison strain acquires only a constant axial drift per period. -/
theorem comparisonMean_shift {h b : ℝ → ℝ} {L : ℝ} (hh : Continuous h) (hb : Continuous b)
    (hPos : ∀ z, 0 < h z) (hhL : Function.Periodic h L) (hbL : Function.Periodic b L) (z : ℝ) :
    comparisonMean h b (z + L) = comparisonMean h b z + comparisonMean h b L := by
  have hc : Continuous (fun y => b y / h y) := hb.div hh (fun y => (hPos y).ne')
  have hPer : Function.Periodic (fun y => b y / h y) L := fun y => by
    dsimp only
    rw [hhL y, hbL y]
  unfold comparisonMean
  simpa only [zero_add] using hPer.intervalIntegral_add_eq_add 0 z hc.intervalIntegrable

end DropFormation.Manuscript.S05.Prop01RadialProfiles
