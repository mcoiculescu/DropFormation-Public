import DropFormation.Manuscript.S07.Lemma03DyadicCutoffApproximation
import DropFormation.Manuscript.S07.Lemma03FrozenAbsDBlocks
import DropFormation.Manuscript.S07.Lemma03FrozenHolderModes
import DropFormation.Manuscript.S07.Prop01AxialDerivative

/-!
# The frozen operator on real Fourier polynomials

The order-one block estimates bound the absolute derivative uniformly
from one little Hölder level to the next. The transport term is the
actual axial derivative of the periodic profile.
-/

open scoped ComplexConjugate ENNReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenFiniteOperator

open Lemma03Bernstein Lemma03DyadicCutoffApproximation Lemma03FrozenAbsDBlocks
open Lemma03FrozenFourier Lemma03FrozenHolderModes Lemma03FrozenMode Lemma03FrozenReal
open Lemma03PeriodicHolderReconstruction Lemma03PeriodicReconstruction Prop01AxialDerivative

variable {L α : ℝ} {k : ℕ}

/-- The finite frozen operator splits into its absolute and signed axial derivatives. -/
theorem finiteLittleHolder_frozenSymbol (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) :
    finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => frozenSymbol L a b j * c j) =
      (-a) • finiteLittleHolder (k := k) hL hα₀ hα₁ S
        (fun j => ((|waveNumber L j| : ℝ) : ℂ) * c j) +
      b • axialDerivative (finiteLittleHolder (k := k + 1) hL hα₀ hα₁ S c) := by
  apply Subtype.ext
  apply Subtype.ext
  funext y
  refine Quotient.inductionOn y fun z => ?_
  let u := finiteLittleHolder (k := k + 1) hL hα₀ hα₁ S c
  have hLift : liftCircle L u = liftCircle L (periodicRealPart L (trigPolynomial L S c)) := by
    funext x
    exact finiteLittleHolder_apply hL hα₀ hα₁ S c (x : AddCircle L)
  have hDerivative : axialDerivative u (z : AddCircle L) =
      deriv (liftCircle L (periodicRealPart L (trigPolynomial L S c))) z := by
    change liftCircle L (axialDerivative u) z = _
    rw [liftCircle_axialDerivative, hLift]
  change finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => frozenSymbol L a b j * c j)
      (z : AddCircle L) =
    -a * finiteLittleHolder (k := k) hL hα₀ hα₁ S
      (fun j => ((|waveNumber L j| : ℝ) : ℂ) * c j) (z : AddCircle L) +
        b * axialDerivative u (z : AddCircle L)
  rw [finiteLittleHolder_apply, finiteLittleHolder_apply, hDerivative]
  exact periodicRealPart_finiteOperator a b S c z

/-- The absolute derivative is bounded from one little Hölder level to the next. -/
theorem exists_norm_finiteLittleHolder_absD_le (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      (∀ j ∈ S, -j ∈ S) → (∀ j ∈ S, c (-j) = conj (c j)) →
      ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => ((|waveNumber L j| : ℝ) : ℂ) * c j)‖ ≤
      C * ‖finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S c‖ := by
  obtain ⟨D, hD, hblock⟩ := norm_periodicDyadicBlockContinuous_finiteAbsD_le L
  obtain ⟨F, hF, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder (k + 1) hα.le hα₁.le
  obtain ⟨R, hR, hreverse⟩ := exists_holder_of_scaled_periodic_blocks k hα hα₁
  refine ⟨R * D * F, by positivity, ?_⟩
  intro S c hS hc
  let d (j : ℤ) := ((|waveNumber L j| : ℝ) : ℂ) * c j
  let x := finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S c
  let y := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S d
  have hd (j : ℤ) (hj : j ∈ S) : d (-j) = conj (d j) := by
    have hω : |waveNumber L (-j)| = |waveNumber L j| := by simp [waveNumber, mul_neg, neg_div]
    simp only [d, hω, hc j hj, map_mul, Complex.conj_ofReal]
  have hx : complexProfile (continuousLittleProfile x) = trigPolynomial L S c := by
    apply ContinuousMap.ext
    intro z
    exact ofReal_finiteLittleHolder_apply _ _ _ S c hS hc z
  have hy : complexProfile (continuousLittleProfile y) = finiteAbsD (L := L) S c := by
    apply ContinuousMap.ext
    intro z
    exact ofReal_finiteLittleHolder_apply _ _ _ S d hS hd z
  let B := D * (F * ‖x‖)
  have hB : 0 ≤ B := mul_nonneg hD.le (mul_nonneg hF.le (norm_nonneg _))
  have hb (n : ℕ) : scaledPeriodicBlockNorm k α (continuousLittleProfile y) n ≤ B := by
    let N : ℝ := (2 : ℝ) ^ n
    let s : ℝ := (k : ℝ) + α
    have hN : 0 < N := by dsimp [N]; positivity
    have hs : N ^ s * N = N ^ (((k + 1 : ℕ) : ℝ) + α) := by
      calc
        _ = N ^ s * N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (s + 1) := (Real.rpow_add hN _ _).symm
        _ = _ := by congr 1; dsimp [s]; push_cast; ring
    rw [scaledPeriodicBlockNorm, hy]
    change N ^ s * ‖periodicDyadicBlockContinuous n (finiteAbsD (L := L) S c)‖ ≤ B
    calc
      _ ≤ N ^ s * (D * N * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖) :=
        mul_le_mul_of_nonneg_left (hblock n S c) (Real.rpow_nonneg hN.le _)
      _ = D * ((N ^ s * N) * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖) := by ring
      _ = D * scaledPeriodicBlockNorm (k + 1) α (continuousLittleProfile x) n := by
        rw [hs, scaledPeriodicBlockNorm, hx]
      _ ≤ B := mul_le_mul_of_nonneg_left (hforward L x n) hD.le
  have hyNorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hreverse L (continuousLittleProfile y) hB hb).2
  have hNorm : ‖y‖ ≤ R * B := by
    rw [littleHolder_norm]
    exact hyNorm.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hR.le hB))
  calc
    ‖y‖ ≤ R * B := hNorm
    _ = R * D * F * ‖x‖ := by dsimp only [B]; ring

/-- Freeze the coefficients while keeping the order-one bound uniform over all finite supports. -/
theorem exists_norm_finiteLittleHolder_frozenSymbol_le (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ D > 0, ∀ (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ),
      (∀ j ∈ S, -j ∈ S) → (∀ j ∈ S, c (-j) = conj (c j)) →
      ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => frozenSymbol L a b j * c j)‖ ≤
      (1 + |a| * D + |b|) * ‖finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S c‖ := by
  obtain ⟨D, hD, hAbsD⟩ := exists_norm_finiteLittleHolder_absD_le L k hα hα₁
  refine ⟨D, hD, ?_⟩
  intro a b S c hS hc
  let x := finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S c
  let y := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
    (fun j => ((|waveNumber L j| : ℝ) : ℂ) * c j)
  rw [finiteLittleHolder_frozenSymbol]
  change ‖(-a) • y + b • axialDerivative x‖ ≤ _
  calc
    _ ≤ ‖(-a) • y‖ + ‖b • axialDerivative x‖ := norm_add_le _ _
    _ = |a| * ‖y‖ + |b| * ‖axialDerivative x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    _ ≤ |a| * (D * ‖x‖) + |b| * ‖x‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hAbsD S c hS hc) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (norm_axialDerivative_apply_le x) (abs_nonneg b))
    _ = (|a| * D + |b|) * ‖x‖ := by ring
    _ ≤ (1 + |a| * D + |b|) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end DropFormation.Manuscript.S07.Lemma03FrozenFiniteOperator
