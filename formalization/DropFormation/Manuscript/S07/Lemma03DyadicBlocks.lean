import DropFormation.Manuscript.S07.Lemma03LittleDyadicHolder
import DropFormation.Manuscript.S07.Lemma03Convolution
import DropFormation.Manuscript.S07.Lemma03PeriodizedKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The periodic and real-line forms of the high dyadic block

The probability Haar convolution agrees with the normalized line convolution
used for Taylor cancellation. Both have the same physical Fourier multiplier.
-/

open MeasureTheory Filter
open scoped FourierTransform Topology

namespace DropFormation.Manuscript.S07.Lemma03DyadicBlocks

open Lemma03DyadicHolder Lemma03DyadicCutoff Lemma03PeriodizedKernel Lemma03Convolution

private theorem dyadicScale_pos (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity

/-- The Schwartz symbol of the high block at its physical frequency scale. -/
noncomputable def scaledHighSymbol (n : ℕ) : SchwartzMap ℝ ℂ :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 ((2 : ℝ) ^ n)⁻¹ (inv_ne_zero (dyadicScale_pos n).ne')))) highSymbol

theorem scaledHighSymbol_apply (n : ℕ) (ξ : ℝ) :
    scaledHighSymbol n ξ = (block (n + 1) ξ : ℂ) := by
  rw [block_succ_eq_high]
  simp [scaledHighSymbol, div_eq_mul_inv]

/-- The high block's physical convolution kernel for probability Haar measure. -/
noncomputable def periodicHighBlockKernel (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    C(AddCircle L, ℂ) :=
  periodizedKernel L (𝓕⁻ (scaledHighSymbol n))

/-- The line and circle convolution formulas give the same high dyadic block. -/
theorem highDyadicBlock_eq_haarConvolution {L α : ℝ} [Fact (0 < L)] {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) :
    highDyadicBlock n f.val =
      haarConvolution (periodicHighBlockKernel L n) (fun x : AddCircle L => (f x : ℂ)) := by
  let K := periodicHighBlockKernel L n
  let g : AddCircle L → ℂ := fun x => f x
  have hK : Integrable K AddCircle.haarAddCircle :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (isQuotientMap_quotient_mk'.continuous_iff.mpr f.property.1.continuous :
      Continuous (fun x : AddCircle L => f x))
  apply eq_of_fourierCoeff_eq (continuous_highDyadicBlock f n) (continuous_haarConvolution hK hg)
  intro m
  rw [fourierCoeff_highDyadicBlock, fourierCoeff_haarConvolution K.continuous hg]
  change _ = fourierCoeff (periodizedKernel L (𝓕⁻ (scaledHighSymbol n))) m * fourierCoeff g m
  rw [fourierCoeff_periodizedInverse, scaledHighSymbol_apply]

/-- The periodic kernel of the low block. -/
noncomputable def periodicLowBlockKernel (L : ℝ) [Fact (0 < L)] : C(AddCircle L, ℂ) :=
  periodizedKernel L (𝓕⁻ lowSymbol)

/-- The exact dyadic kernels with the low block at index zero. -/
noncomputable def periodicBlockKernel (L : ℝ) [Fact (0 < L)] (n : ℕ) : C(AddCircle L, ℂ) :=
  match n with
  | 0 => periodicLowBlockKernel L
  | j + 1 => periodicHighBlockKernel L j

/-- The Fourier coefficients of the kernels are the dyadic symbols sampled
at the physical frequencies of the circle. -/
theorem fourierCoeff_periodicBlockKernel {L : ℝ} [Fact (0 < L)] (n : ℕ) (m : ℤ) :
    fourierCoeff (periodicBlockKernel L n) m = (block n ((m : ℝ) / L) : ℂ) := by
  cases n with
  | zero =>
    simp only [periodicBlockKernel, periodicLowBlockKernel, fourierCoeff_periodizedInverse,
      lowSymbol_apply, block]
  | succ n =>
    rw [periodicBlockKernel, periodicHighBlockKernel, fourierCoeff_periodizedInverse,
      scaledHighSymbol_apply]

/-- The dyadic projection acting by probability Haar convolution. -/
noncomputable def periodicDyadicBlock {L : ℝ} [Fact (0 < L)] (n : ℕ)
    (g : AddCircle L → ℂ) : AddCircle L → ℂ :=
  haarConvolution (periodicBlockKernel L n) g

/-- Each periodic dyadic projection has its exact Fourier multiplier. -/
theorem fourierCoeff_periodicDyadicBlock {L : ℝ} [Fact (0 < L)] (n : ℕ)
    {g : AddCircle L → ℂ} (hg : Continuous g) (m : ℤ) :
    fourierCoeff (periodicDyadicBlock n g) m =
      (block n ((m : ℝ) / L) : ℂ) * fourierCoeff g m := by
  rw [periodicDyadicBlock, fourierCoeff_haarConvolution (periodicBlockKernel L n).continuous hg,
    fourierCoeff_periodicBlockKernel]

/-- The high periodic projection agrees with the line normalization. -/
theorem periodicDyadicBlock_succ_eq_high {L α : ℝ} [Fact (0 < L)] {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) :
    periodicDyadicBlock (n + 1) (fun x : AddCircle L => (f x : ℂ)) = highDyadicBlock n f.val :=
  (highDyadicBlock_eq_haarConvolution f n).symm

/-- The periodized low block obeys the uniform norm bound. -/
theorem norm_periodicLowBlock_le_holder {L α : ℝ} [Fact (0 < L)] {k : ℕ}
    (f : HolderProfile L k α) (x : AddCircle L) :
    ‖periodicDyadicBlock 0 (fun y : AddCircle L => (f y : ℂ)) x‖ ≤
      ‖f‖ * ∫ y : ℝ, ‖(𝓕⁻ lowSymbol) y‖ := by
  let K := periodicLowBlockKernel L
  have hK : Integrable K AddCircle.haarAddCircle :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (z : AddCircle L) : ‖(f z : ℂ)‖ ≤ ‖f‖ := by
    have hz := (lipschitzWith_holderProfile_eval (L := L) (k := k) (α := α) z).dist_le_mul f 0
    rw [NNReal.coe_one, one_mul, dist_zero_right] at hz
    change dist (f z) 0 ≤ ‖f‖ at hz
    rwa [dist_zero_right, ← Complex.norm_real] at hz
  change ‖haarConvolution K (fun y : AddCircle L => (f y : ℂ)) x‖ ≤ _
  exact (norm_haarConvolution_le hK hf x).trans <|
    mul_le_mul_of_nonneg_left (periodizedKernel_L1_le L (𝓕⁻ lowSymbol)) (norm_nonneg _)

/-- Little Hölder profiles have a uniformly vanishing high tail in the
periodic convolution representation. -/
theorem eventually_scaled_norm_periodicDyadicBlock_lt_of_littleHolder {L α : ℝ}
    [Fact (0 < L)] {k : ℕ} (hα : 0 ≤ α) (hα₁ : α < 1) (f : LittleHolder L k α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : AddCircle L, ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
      ‖periodicDyadicBlock (n + 1) (fun y : AddCircle L => (f y : ℂ)) x‖ < ε := by
  have hL : 0 < L := Fact.out
  change ∀ᶠ n : ℕ in atTop, ∀ x : AddCircle L, ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
    ‖periodicDyadicBlock (n + 1) (fun y : AddCircle L => (f.val y : ℂ)) x‖ < ε
  simp_rw [periodicDyadicBlock_succ_eq_high f.val]
  exact Lemma03LittleDyadicHolder.eventually_scaled_norm_highDyadicBlock_lt_of_littleHolder hL hα hα₁ f hε

/-- Vanishing of the scaled periodic blocks with their index starting at zero. -/
theorem eventually_scaled_norm_periodicDyadicBlock_index_lt_of_littleHolder {L α : ℝ}
    [Fact (0 < L)] {k : ℕ} (hα : 0 ≤ α) (hα₁ : α < 1) (f : LittleHolder L k α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ x : AddCircle L, ((2 : ℝ) ^ j) ^ ((k : ℝ) + α) *
      ‖periodicDyadicBlock j (fun y : AddCircle L => (f y : ℂ)) x‖ < ε := by
  let s : ℝ := (k : ℝ) + α
  have hpow : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_scaled_norm_periodicDyadicBlock_lt_of_littleHolder hα hα₁ f (div_pos hε hpow))
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun j hj x => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hsmall := hN n (by omega : N ≤ n) x
  change ((2 : ℝ) ^ (n + 1)) ^ s *
    ‖periodicDyadicBlock (n + 1) (fun y : AddCircle L => (f y : ℂ)) x‖ < ε
  rw [pow_succ, Real.mul_rpow (pow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (2 : ℝ) ^ s * (((2 : ℝ) ^ n) ^ s *
        ‖periodicDyadicBlock (n + 1) (fun y : AddCircle L => (f y : ℂ)) x‖) := by ac_rfl
    _ < (2 : ℝ) ^ s * (ε / (2 : ℝ) ^ s) := mul_lt_mul_of_pos_left hsmall hpow
    _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpow.ne']

end DropFormation.Manuscript.S07.Lemma03DyadicBlocks
