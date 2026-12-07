import DropFormation.Manuscript.S07.Lemma03FrozenFourier
import DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction

/-!
# Dyadic projection of the frozen Fourier solution

Each block has a fixed finite frequency support independent of the profile.
Projecting a finite solution projects its initial value and its forcing, so
the high- and low-frequency estimates can be applied to these same solutions.
-/

open Set
open scoped BigOperators

namespace DropFormation.Manuscript.S07.Lemma03FrozenBlocks

open Lemma03Bernstein Lemma03Convolution Lemma03DyadicBlocks Lemma03DyadicCutoff
open Lemma03FrozenFourier Lemma03FrozenMode Lemma03PeriodicReconstruction

variable {L : ℝ} [Fact (0 < L)]

/-- The exact nonzero modes of a periodic dyadic symbol. -/
noncomputable def periodicBlockModes (L : ℝ) (n : ℕ) : Finset ℤ := by
  classical
  let R := Nat.ceil (2 * (2 : ℝ) ^ n * L)
  exact (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter fun k => block n ((k : ℝ) / L) ≠ 0

@[simp]
theorem mem_periodicBlockModes {n : ℕ} {k : ℤ} :
    k ∈ periodicBlockModes L n ↔ block n ((k : ℝ) / L) ≠ 0 := by
  classical
  let R := Nat.ceil (2 * (2 : ℝ) ^ n * L)
  change k ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun m : ℤ => block n ((m : ℝ) / L) ≠ 0) ↔ _
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hk => ⟨?_, hk⟩⟩
  have hL : 0 < L := Fact.out
  have hs : |(k : ℝ) / L| < 2 * (2 : ℝ) ^ n :=
    lt_of_not_ge fun hz => hk (block_eq_zero_of_le_abs hz)
  rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL] at hs
  have hR : 2 * (2 : ℝ) ^ n * L ≤ (R : ℝ) := Nat.le_ceil _
  have hb := abs_le.mp (hs.le.trans hR)
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem periodicBlockModes_succ_annulus {j : ℕ} {k : ℤ}
    (hk : k ∈ periodicBlockModes L (j + 1)) : |(k : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4 := by
  rw [mem_periodicBlockModes, block_succ_eq_high] at hk
  exact ⟨le_of_not_ge fun h => hk (high_eq_zero_of_le h),
    le_of_not_ge fun h => hk (high_eq_zero_of_ge h)⟩

/-- A periodic dyadic projection is a finite trigonometric polynomial on its prescribed support. -/
theorem periodicDyadicBlockContinuous_eq_trigPolynomial (n : ℕ) (g : C(AddCircle L, ℂ)) :
    periodicDyadicBlockContinuous n g = trigPolynomial L (periodicBlockModes L n)
      (fun k => (block n ((k : ℝ) / L) : ℂ) * fourierCoeff g k) := by
  apply DFunLike.coe_injective
  apply eq_of_fourierCoeff_eq (periodicDyadicBlockContinuous n g).continuous
    (trigPolynomial L (periodicBlockModes L n) _).continuous
  intro k
  change fourierCoeff (periodicDyadicBlock n g) k = _
  rw [fourierCoeff_periodicDyadicBlock n g.continuous, fourierCoeff_trigPolynomial]
  by_cases hk : k ∈ periodicBlockModes L n
  · rw [ite_eq_left hk]
  · have hz : block n ((k : ℝ) / L) = 0 := by simpa only [mem_periodicBlockModes, not_not] using hk
    simp [hk, hz]

omit [Fact (0 < L)] in
theorem modeSolution_const_mul (d z x : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    modeSolution z (d * x) (fun r => d * f r) t = d * modeSolution z x f t := by
  have hI : (∫ r in (0 : ℝ)..t, multiplier (-z) r * (d * f r)) =
      d * ∫ r in (0 : ℝ)..t, multiplier (-z) r * f r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by ring
  unfold modeSolution
  rw [hI]
  ring

/-- A dyadic block of a finite solution evolves from precisely the corresponding data block. -/
theorem periodicDyadicBlockContinuous_finiteSolution (n : ℕ) (a b : ℝ) (S : Finset ℤ)
    (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) (t : ℝ) :
    periodicDyadicBlockContinuous n (finiteSolution (L := L) a b S x f t) =
      finiteSolution (L := L) a b (periodicBlockModes L n)
        (fun k => (block n ((k : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S x) k)
        (fun k r => (block n ((k : ℝ) / L) : ℂ) *
          fourierCoeff (trigPolynomial L S (fun m => f m r)) k) t := by
  rw [periodicDyadicBlockContinuous_eq_trigPolynomial]
  unfold finiteSolution
  congr 1
  funext k
  simp_rw [fourierCoeff_trigPolynomial, modeSolution_const_mul]
  by_cases hk : k ∈ S
  · simp only [ite_eq_left hk]
  · simp [hk, modeSolution]

end DropFormation.Manuscript.S07.Lemma03FrozenBlocks
