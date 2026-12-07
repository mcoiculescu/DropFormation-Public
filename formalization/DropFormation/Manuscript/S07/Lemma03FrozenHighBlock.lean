import DropFormation.Manuscript.S07.Lemma03AnnularTime
import DropFormation.Manuscript.S07.Lemma03FrozenBlocks

/-!
# Frozen high dyadic blocks in Lemma 7.3

The enlarged annular kernel agrees with the frozen propagator on every Fourier
mode of a high block. Its uniform `L¹` decay and the scalar time estimate give
the weighted one-derivative gain for finite Fourier data.
-/

open Set MeasureTheory
open scoped BigOperators

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenHighBlock

open Lemma03AnnularTime Lemma03Bernstein Lemma03Convolution Lemma03DyadicCutoff
open Lemma03FrozenBlocks Lemma03FrozenFourier Lemma03FrozenKernel Lemma03FrozenMode
open Lemma03PeriodicReconstruction

variable {L : ℝ} [Fact (0 < L)]

/-- The homogeneous frozen propagator on a finite Fourier polynomial. -/
noncomputable def frozenTrigonometricPropagator (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ)
    (t : ℝ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun k => multiplier (frozenSymbol L a b k) t * c k)

/-- The bundled finite Fourier solution satisfies Duhamel's formula in the uniform norm. -/
theorem finiteSolution_duhamel (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hf : ∀ k ∈ S, ContinuousOn (f k) (Icc 0 t)) :
    finiteSolution (L := L) a b S x f t = frozenTrigonometricPropagator a b S x t +
      ∫ r in (0 : ℝ)..t, frozenTrigonometricPropagator a b S (fun k => f k r) (t - r) := by
  let term (k : ℤ) (r : ℝ) : C(AddCircle L, ℂ) :=
    (multiplier (frozenSymbol L a b k) (t - r) * f k r) • fourier k
  have hInt : ∀ k ∈ S, IntervalIntegrable (term k) volume 0 t := by
    intro k hk
    have hm : Continuous (multiplier (frozenSymbol L a b k)) :=
      continuous_iff_continuousAt.mpr fun r =>
        (hasDerivAt_multiplier (frozenSymbol L a b k) r).continuousAt
    have hc : ContinuousOn (fun r => multiplier (frozenSymbol L a b k) (t - r) * f k r)
        (Icc 0 t) :=
      (hm.comp (continuous_const.sub continuous_id)).continuousOn.mul (hf k hk)
    let B := (ContinuousLinearMap.id ℂ ℂ).smulRight (fourier k : C(AddCircle L, ℂ))
    exact ContinuousOn.intervalIntegrable_of_Icc ht (B.continuous.comp_continuousOn hc)
  simp only [finiteSolution, frozenTrigonometricPropagator, trigPolynomial, modeSolution_duhamel,
    add_smul, Finset.sum_add_distrib]
  congr 1
  change (∑ k ∈ S, (∫ r in (0 : ℝ)..t, multiplier (frozenSymbol L a b k) (t - r) * f k r) •
      (fourier k : C(AddCircle L, ℂ))) = ∫ r in (0 : ℝ)..t, ∑ k ∈ S, term k r
  rw [intervalIntegral.integral_finsetSum hInt]
  simp only [term, intervalIntegral.integral_smul_const]

private theorem integrable_frozenKernel (j : ℕ) (a b t : ℝ) :
    Integrable (frozenKernel L j a b t) AddCircle.haarAddCircle :=
  (frozenKernel L j a b t).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Convolution on the circle with the frozen annular kernel. -/
noncomputable def frozenAnnularConvolution (j : ℕ) (a b t : ℝ)
    (g : C(AddCircle L, ℂ)) : C(AddCircle L, ℂ) :=
  ⟨haarConvolution (frozenKernel L j a b t) g,
    continuous_haarConvolution (integrable_frozenKernel j a b t) g.continuous⟩

/-- The enlarged cutoff is identically one on the modes of the high block. -/
theorem frozenTrigonometricPropagator_eq_annularConvolution (j : ℕ) (a b t : ℝ)
    (S : Finset ℤ) (c : ℤ → ℂ)
    (hBand : ∀ k ∈ S, |(k : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4) :
    frozenTrigonometricPropagator (L := L) a b S c t =
      frozenAnnularConvolution j a b t (trigPolynomial L S c) := by
  apply DFunLike.coe_injective
  apply eq_of_fourierCoeff_eq (frozenTrigonometricPropagator (L := L) a b S c t).continuous
    (frozenAnnularConvolution j a b t (trigPolynomial L S c)).continuous
  intro k
  change fourierCoeff (trigPolynomial L S _) k =
    fourierCoeff (haarConvolution (frozenKernel L j a b t) (trigPolynomial L S c)) k
  simp only [fourierCoeff_haarConvolution (frozenKernel L j a b t).continuous
      (trigPolynomial L S c).continuous, fourierCoeff_frozenKernel, fourierCoeff_trigPolynomial]
  by_cases hk : k ∈ S
  · simp [hk, enlarged_eq_one (hBand k hk)]
  · simp [hk]

/-- Duhamel's formula with the actual periodized high kernel. -/
theorem finiteSolution_annular_duhamel (j : ℕ) (a b : ℝ) (S : Finset ℤ)
    (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ k ∈ S, ContinuousOn (f k) (Icc 0 t))
    (hBand : ∀ k ∈ S, |(k : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4) :
    finiteSolution (L := L) a b S x f t =
      frozenAnnularConvolution j a b t (trigPolynomial L S x) +
        ∫ r in (0 : ℝ)..t, frozenAnnularConvolution j a b (t - r)
          (trigPolynomial L S (fun k => f k r)) := by
  rw [finiteSolution_duhamel (L := L) a b S x f ht hf,
    frozenTrigonometricPropagator_eq_annularConvolution j a b t S x hBand]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  exact frozenTrigonometricPropagator_eq_annularConvolution j a b (t - r) S _ hBand

/-- The propagator bound on the actual period circle, uniformly in period, block, and drift. -/
theorem exists_norm_frozenAnnularConvolution_le :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (a b t : ℝ), 0 ≤ a → 0 ≤ t →
      ∀ g : C(AddCircle L, ℂ), ‖frozenAnnularConvolution j a b t g‖ ≤
        C * Real.exp (-(Real.pi / 2 * a * 2 ^ j * t)) * ‖g‖ := by
  obtain ⟨C, hC, hKernel⟩ := frozenKernel_L1_le
  refine ⟨C, hC, ?_⟩
  intro L hL j a b t ha ht g
  calc
    _ ≤ ‖g‖ * ∫ y : AddCircle L, ‖frozenKernel L j a b t y‖ ∂AddCircle.haarAddCircle :=
      norm_haarConvolution_continuousMap_le (integrable_frozenKernel j a b t) g
    _ ≤ ‖g‖ * (C * Real.exp (-(Real.pi / 2 * a * 2 ^ j * t))) :=
      mul_le_mul_of_nonneg_left (hKernel L j a b t ha ht) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- A uniform weighted estimate for the finite high block, with one derivative gained from forcing. -/
theorem exists_weighted_finiteSolution_le (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (s a b : ℝ) (S : Finset ℤ)
      (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) {T t X Y : ℝ}, a₀ ≤ a → t ∈ Icc 0 T →
      (∀ k ∈ S, |(k : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4) →
      (∀ k ∈ S, ContinuousOn (f k) (Icc 0 T)) → 0 ≤ Y →
      (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖trigPolynomial L S x‖ ≤ X →
      (∀ r ∈ Icc 0 T, (2 : ℝ) ^ ((j : ℝ) * s) * ‖trigPolynomial L S (fun k => f k r)‖ ≤ Y) →
      (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖finiteSolution (L := L) a b S x f t‖ ≤
        C * X + C * Y / (Real.pi / 2 * a₀) := by
  obtain ⟨C, hC, hPropagator⟩ := exists_norm_frozenAnnularConvolution_le
  refine ⟨C, hC, ?_⟩
  intro L hL j s a b S x f T t X Y ha ht hBand hf hY hX hForce
  let c := Real.pi / 2 * a₀
  have hPi : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
  have hc : 0 < c := mul_pos hPi ha₀
  have hBound (u : ℝ) (hu : 0 ≤ u) (g : C(AddCircle L, ℂ)) :
      ‖frozenAnnularConvolution j a b u g‖ ≤ C * Real.exp (-((c * 2 ^ j) * u)) * ‖g‖ := by
    have hRate : (c * 2 ^ j) * u ≤ Real.pi / 2 * a * 2 ^ j * u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hPi.le) (by positivity)) hu
    exact (hPropagator L j a b u (ha₀.le.trans ha) hu g).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRate)) hC.le) (norm_nonneg _))
  have hInitial : (2 : ℝ) ^ ((j : ℝ) * (s + 1)) *
      ‖frozenAnnularConvolution j a b t (trigPolynomial L S x)‖ ≤ C * X := by
    have hExp : Real.exp (-((c * 2 ^ j) * t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc.le (by positivity)) ht.1))
    calc
      _ ≤ (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * (C * ‖trigPolynomial L S x‖) :=
        mul_le_mul_of_nonneg_left ((hBound t ht.1 _).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hExp hC.le) (norm_nonneg (trigPolynomial L S x))))
          (Real.rpow_nonneg (by norm_num) _)
      _ = C * ((2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖trigPolynomial L S x‖) := by ring
      _ ≤ C * X := mul_le_mul_of_nonneg_left hX hC.le
  have hForcing (r : ℝ) (hr : r ∈ Ioc 0 t) : (2 : ℝ) ^ ((j : ℝ) * s) *
      ‖frozenAnnularConvolution j a b (t - r) (trigPolynomial L S (fun k => f k r))‖ ≤
        C * Y * Real.exp (-((c * 2 ^ j) * (t - r))) := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    calc
      _ ≤ (2 : ℝ) ^ ((j : ℝ) * s) *
          (C * Real.exp (-((c * 2 ^ j) * (t - r))) * ‖trigPolynomial L S (fun k => f k r)‖) :=
        mul_le_mul_of_nonneg_left (hBound (t - r) (sub_nonneg.mpr hr.2) _)
          (Real.rpow_nonneg (by norm_num) _)
      _ = (C * ((2 : ℝ) ^ ((j : ℝ) * s) * ‖trigPolynomial L S (fun k => f k r)‖)) *
          Real.exp (-((c * 2 ^ j) * (t - r))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hForce r hrT) hC.le)
        (Real.exp_pos _).le
  rw [finiteSolution_annular_duhamel j a b S x f ht.1
    (fun k hk => (hf k hk).mono (Icc_subset_Icc_right ht.2)) hBand]
  exact weighted_annular_duhamel_le j s hc hC.le hY ht.1 _ _ hInitial hForcing

/-- The estimate for the actual high dyadic projection of the frozen solution. -/
theorem exists_weighted_highBlock_finiteSolution_le (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (s a b : ℝ) (S : Finset ℤ)
      (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) {T t X Y : ℝ}, a₀ ≤ a → t ∈ Icc 0 T →
      (∀ k ∈ S, ContinuousOn (f k) (Icc 0 T)) → 0 ≤ Y →
      (2 : ℝ) ^ ((j : ℝ) * (s + 1)) *
        ‖periodicDyadicBlockContinuous (j + 1) (trigPolynomial L S x)‖ ≤ X →
      (∀ r ∈ Icc 0 T, (2 : ℝ) ^ ((j : ℝ) * s) *
        ‖periodicDyadicBlockContinuous (j + 1) (trigPolynomial L S (fun k => f k r))‖ ≤ Y) →
      (2 : ℝ) ^ ((j : ℝ) * (s + 1)) *
        ‖periodicDyadicBlockContinuous (j + 1) (finiteSolution (L := L) a b S x f t)‖ ≤
          C * X + C * Y / (Real.pi / 2 * a₀) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_finiteSolution_le a₀ ha₀
  refine ⟨C, hC, ?_⟩
  intro L hL j s a b S x f T t X Y ha ht hf hY hX hForce
  rw [periodicDyadicBlockContinuous_finiteSolution]
  refine h L j s a b (periodicBlockModes L (j + 1)) _ _ ha ht
    (fun k hk => periodicBlockModes_succ_annulus hk) ?_ hY ?_ ?_
  · intro k _
    simp only [fourierCoeff_trigPolynomial]
    by_cases hk : k ∈ S
    · simp only [ite_eq_left hk]
      exact continuousOn_const.mul (hf k hk)
    · simp only [ite_eq_right hk, mul_zero]
      exact continuousOn_const
  · simpa only [periodicDyadicBlockContinuous_eq_trigPolynomial] using hX
  · intro r hr
    simpa only [periodicDyadicBlockContinuous_eq_trigPolynomial] using hForce r hr

end DropFormation.Manuscript.S07.Lemma03FrozenHighBlock
