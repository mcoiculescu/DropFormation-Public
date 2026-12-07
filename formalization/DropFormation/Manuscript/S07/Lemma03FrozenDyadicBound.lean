import DropFormation.Manuscript.S07.Lemma03FrozenHighBlock
import DropFormation.Manuscript.S07.Lemma03FrozenLowBlock

/-!
# The frozen dyadic bound in Lemma 7.3

At fixed positive period the lowest block has finitely many modes. The
high-block bounds hold uniformly over all remaining indices. Together they
bound the dyadic norm of the finite Fourier solution for bounded lifetimes.
-/

open Set

namespace DropFormation.Manuscript.S07.Lemma03FrozenDyadicBound

open Lemma03Bernstein Lemma03FrozenBlocks Lemma03FrozenFourier Lemma03FrozenHighBlock
open Lemma03FrozenLowBlock Lemma03PeriodicReconstruction

private theorem dyadicWeight_succ (n : ℕ) (σ : ℝ) :
    ((2 : ℝ) ^ (n + 1)) ^ σ = (2 : ℝ) ^ σ * (2 : ℝ) ^ ((n : ℝ) * σ) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_comm _ _

/-- All actual dyadic blocks satisfy one estimate, uniformly over the finite Fourier cutoffs. -/
theorem exists_weighted_dyadicBlock_finiteSolution_le (L : ℝ) [Fact (0 < L)]
    (a₀ s Tmax : ℝ) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
      {T t X Y : ℝ}, a₀ ≤ a → T ≤ Tmax → t ∈ Icc 0 T →
      (∀ k ∈ S, ContinuousOn (f k) (Icc 0 T)) → 0 ≤ X → 0 ≤ Y →
      (∀ n : ℕ, ((2 : ℝ) ^ n) ^ (s + 1) *
        ‖periodicDyadicBlockContinuous n (trigPolynomial L S x)‖ ≤ X) →
      (∀ (n : ℕ) (r : ℝ), r ∈ Icc 0 T → ((2 : ℝ) ^ n) ^ s *
        ‖periodicDyadicBlockContinuous n (trigPolynomial L S (fun k => f k r))‖ ≤ Y) →
      ∀ n : ℕ, ((2 : ℝ) ^ n) ^ (s + 1) *
        ‖periodicDyadicBlockContinuous n (finiteSolution (L := L) a b S x f t)‖ ≤ C * (X + Y) := by
  obtain ⟨C, hC, hHigh⟩ := exists_weighted_highBlock_finiteSolution_le a₀ ha₀
  let A := (2 : ℝ) ^ (s + 1)
  let B := (2 : ℝ) ^ s
  let c := Real.pi / 2 * a₀
  let Clow := ((periodicBlockModes L 0).card : ℝ) * max 1 Tmax
  let Cforce := C * A / (B * c)
  let D := max Clow (max C Cforce)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := mul_pos (div_pos Real.pi_pos (by norm_num)) ha₀
  have hClow : Clow ≤ D := le_max_left _ _
  have hChigh : C ≤ D := (le_max_left C Cforce).trans (le_max_right _ _)
  have hCforce : Cforce ≤ D := (le_max_right C Cforce).trans (le_max_right _ _)
  refine ⟨D, hC.trans_le hChigh, ?_⟩
  intro a b S x f T t X Y ha hT ht hf hX hY hInitial hForce n
  cases n with
  | zero =>
    have hInitial0 : ‖periodicDyadicBlockContinuous 0 (trigPolynomial L S x)‖ ≤ X := by
      simpa only [pow_zero, Real.one_rpow, one_mul] using hInitial 0
    have hForce0 (r : ℝ) (hr : r ∈ Icc 0 T) :
        ‖periodicDyadicBlockContinuous 0 (trigPolynomial L S (fun k => f k r))‖ ≤ Y := by
      simpa only [pow_zero, Real.one_rpow, one_mul] using hForce 0 r hr
    have hTime : t ≤ max 1 Tmax := ht.2.trans (hT.trans (le_max_right _ _))
    have hXmax : X ≤ max 1 Tmax * X := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 Tmax) hX
    simp only [pow_zero, Real.one_rpow, one_mul]
    calc
      _ ≤ ((periodicBlockModes L 0).card : ℝ) *
          (‖periodicDyadicBlockContinuous 0 (trigPolynomial L S x)‖ + t * Y) :=
        norm_lowBlock_finiteSolution_le a b S x f (ha₀.le.trans ha) ht hForce0
      _ ≤ ((periodicBlockModes L 0).card : ℝ) * (max 1 Tmax * X + max 1 Tmax * Y) :=
        mul_le_mul_of_nonneg_left (add_le_add (hInitial0.trans hXmax)
          (mul_le_mul_of_nonneg_right hTime hY)) (Nat.cast_nonneg _)
      _ = Clow * (X + Y) := by simp only [Clow, mul_add, mul_assoc]
      _ ≤ D * (X + Y) := mul_le_mul_of_nonneg_right hClow (add_nonneg hX hY)
  | succ j =>
    have hInitialHigh : (2 : ℝ) ^ ((j : ℝ) * (s + 1)) *
        ‖periodicDyadicBlockContinuous (j + 1) (trigPolynomial L S x)‖ ≤ X / A := by
      apply (le_div_iff₀ hA).mpr
      have h := hInitial (j + 1)
      rw [dyadicWeight_succ, mul_assoc] at h
      rw [mul_comm _ A]
      exact h
    have hForceHigh (r : ℝ) (hr : r ∈ Icc 0 T) : (2 : ℝ) ^ ((j : ℝ) * s) *
        ‖periodicDyadicBlockContinuous (j + 1) (trigPolynomial L S (fun k => f k r))‖ ≤ Y / B := by
      apply (le_div_iff₀ hB).mpr
      have h := hForce (j + 1) r hr
      rw [dyadicWeight_succ, mul_assoc] at h
      rw [mul_comm _ B]
      exact h
    have hh := hHigh L j s a b S x f ha ht hf (div_nonneg hY hB.le) hInitialHigh hForceHigh
    rw [dyadicWeight_succ, mul_assoc]
    calc
      _ ≤ A * (C * (X / A) + C * (Y / B) / c) := mul_le_mul_of_nonneg_left hh hA.le
      _ = C * X + Cforce * Y := by
        dsimp only [Cforce]
        field_simp [hA.ne', hB.ne', hc.ne']
      _ ≤ D * (X + Y) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hChigh hX)
          (mul_le_mul_of_nonneg_right hCforce hY)

end DropFormation.Manuscript.S07.Lemma03FrozenDyadicBound
