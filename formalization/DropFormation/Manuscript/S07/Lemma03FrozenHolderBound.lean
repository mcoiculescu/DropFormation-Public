import DropFormation.Manuscript.S07.Lemma03DyadicCutoffApproximation
import DropFormation.Manuscript.S07.Lemma03FrozenDyadicBound
import DropFormation.Manuscript.S07.Lemma03FrozenHolderModes

/-!
# The frozen solution estimate in little Hölder norms

The forward block estimates control the finite data. The high and low
evolution estimates then control the solution's blocks, and the reverse
block estimate gives the solution bound in the actual little Hölder norm.
-/

open Set
open scoped ComplexConjugate ENNReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenHolderBound

open Lemma03Bernstein Lemma03DyadicCutoffApproximation Lemma03FrozenDyadicBound
open Lemma03FrozenFourier Lemma03FrozenHolderModes Lemma03PeriodicHolderReconstruction

/-- The finite real Fourier solutions have uniform bounds in the stronger spatial norm. -/
theorem exists_norm_finiteHolderSolution_le (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (a₀ Tmax : ℝ) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
      {T t M : ℝ}, a₀ ≤ a → T ≤ Tmax → t ∈ Icc 0 T →
      (∀ j ∈ S, -j ∈ S) → (∀ j ∈ S, x (-j) = conj (x j)) →
      (∀ j ∈ S, ∀ r ∈ Icc 0 T, f (-j) r = conj (f j r)) →
      (∀ j ∈ S, ContinuousOn (f j) (Icc 0 T)) → 0 ≤ M →
      (∀ r ∈ Icc 0 T, ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => f j r)‖ ≤ M) →
      ‖finiteHolderSolution (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le a b S x f t‖ ≤
        C * (‖finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S x‖ + M) := by
  let s : ℝ := (k : ℝ) + α
  have hs : s + 1 = ((k + 1 : ℕ) : ℝ) + α := by
    dsimp [s]
    push_cast
    ring
  obtain ⟨D, hD, hbound⟩ := exists_weighted_dyadicBlock_finiteSolution_le L a₀ s Tmax ha₀
  obtain ⟨R, hR, hreverse⟩ := exists_holder_of_scaled_periodic_blocks (k + 1) hα hα₁
  obtain ⟨CX, hCX, hforwardX⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder k hα.le hα₁.le
  obtain ⟨CY, hCY, hforwardY⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder (k + 1) hα.le hα₁.le
  refine ⟨R * D * (CX + CY), by positivity, ?_⟩
  intro a b S x f T t M ha hT ht hS hx hconj hf hM hforce
  let xh := finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S x
  let fh (r : ℝ) := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (fun j => f j r)
  let u := finiteHolderSolution (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le a b S x f t
  have hxC : complexProfile (continuousLittleProfile xh) = trigPolynomial L S x := by
    apply ContinuousMap.ext
    intro y
    exact ofReal_finiteLittleHolder_apply _ _ _ S x hS hx y
  have hfC (r : ℝ) (hr : r ∈ Icc 0 T) :
      complexProfile (continuousLittleProfile (fh r)) = trigPolynomial L S (fun j => f j r) := by
    apply ContinuousMap.ext
    intro y
    exact ofReal_finiteLittleHolder_apply _ _ _ S _ hS (fun j hj => hconj j hj r hr) y
  have huC : complexProfile (continuousLittleProfile u) = finiteSolution (L := L) a b S x f t := by
    apply ContinuousMap.ext
    intro y
    exact ofReal_finiteHolderSolution_apply _ _ _ a b S x f hS hx hconj ht y
  have hInitial (n : ℕ) : ((2 : ℝ) ^ n) ^ (s + 1) *
      ‖Lemma03PeriodicReconstruction.periodicDyadicBlockContinuous n (trigPolynomial L S x)‖ ≤
        CY * ‖xh‖ := by
    simpa only [scaledPeriodicBlockNorm, hxC, ← hs] using hforwardY L xh n
  have hForcing (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) : ((2 : ℝ) ^ n) ^ s *
      ‖Lemma03PeriodicReconstruction.periodicDyadicBlockContinuous n
        (trigPolynomial L S (fun j => f j r))‖ ≤ CX * M := by
    have h₁ := (hforwardX L (fh r) n).trans
      (mul_le_mul_of_nonneg_left (hforce r hr) hCX.le)
    simpa only [scaledPeriodicBlockNorm, hfC r hr, s] using h₁
  have hBx : 0 ≤ CY * ‖xh‖ := mul_nonneg hCY.le (norm_nonneg _)
  have hBf : 0 ≤ CX * M := mul_nonneg hCX.le hM
  have hB : 0 ≤ D * (CY * ‖xh‖ + CX * M) := mul_nonneg hD.le (add_nonneg hBx hBf)
  have hBlocks (n : ℕ) : scaledPeriodicBlockNorm (k + 1) α (continuousLittleProfile u) n ≤
      D * (CY * ‖xh‖ + CX * M) := by
    simpa only [scaledPeriodicBlockNorm, huC, hs] using
      hbound a b S x f ha hT ht hf hBx hBf hInitial hForcing n
  have hE := (hreverse L (continuousLittleProfile u) hB hBlocks).2
  have hU : ‖u‖ ≤ R * (D * (CY * ‖xh‖ + CX * M)) := by
    have hNorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rw [littleHolder_norm]
    exact hNorm.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hR.le hB))
  have hSum : CY * ‖xh‖ + CX * M ≤ (CX + CY) * (‖xh‖ + M) := by
    nlinarith [mul_nonneg hCX.le (norm_nonneg xh), mul_nonneg hCY.le hM]
  calc
    ‖u‖ ≤ R * (D * (CY * ‖xh‖ + CX * M)) := hU
    _ ≤ R * (D * ((CX + CY) * (‖xh‖ + M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hD.le) hR.le
    _ = _ := by ring

end DropFormation.Manuscript.S07.Lemma03FrozenHolderBound
