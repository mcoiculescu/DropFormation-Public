import DropFormation.Manuscript.S07.Lemma03FrozenFiniteOperator
import DropFormation.Manuscript.S07.Lemma03FrozenOperator
import DropFormation.Manuscript.S07.Lemma03HolderProduct

/-!
# Periodic Hilbert transform, `|D|⁻¹`, `|D|`, and `[|D|, χ]` commutator

Provides:
1. `hilbertCLM : LittleHolder L k α →L[ℝ] LittleHolder L k α` with symbol `-i sign(j)`;
2. `invAbsDCLM : LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α` with symbol `|ω_j|⁻¹` (`0` at `j = 0`);
3. `negAbsDCLM : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α` with symbol `-|ω_j|`, plus
   `negAbsDCLM (invAbsDCLM u)` and `invAbsDCLM (axialDerivative (axialDerivative v)) = negAbsDCLM v`;
4. Rapid Fourier decay of smooth periodic functions and the bounded commutator estimate
   `‖negAbsDCLM (χ * v) - χ₀ * negAbsDCLM v‖ ≤ C ‖lowerAxialOrder v‖`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform Topology

namespace DropFormation.Manuscript.S07.Lemma03HilbertCommutator

open Lemma03Bernstein Lemma03Convolution Lemma03DyadicBlocks Lemma03DyadicCutoff
open Lemma03DyadicCutoffApproximation Lemma03DyadicHolder Lemma03FrozenAbsD
open Lemma03FrozenAbsDBlocks Lemma03FrozenBlocks Lemma03FrozenCutoffModes
open Lemma03FrozenFiniteOperator Lemma03FrozenFourier Lemma03FrozenHolderModes Lemma03FrozenMode
open Lemma03FrozenOperator Lemma03FrozenOperatorCompletion Lemma03FrozenReal
open Lemma03HolderProduct Lemma03Kernel Lemma03PeriodicHolderReconstruction
open Lemma03PeriodicReconstruction Lemma03PeriodizedKernel Prop01AxialDerivative

noncomputable section

attribute [local instance 1500] NormedSpace.complexToReal

/-! ### Hilbert transform `hilbertCLM` on `LittleHolder L k α` -/

def hilbertSymbol (j : ℤ) : ℂ :=
  if 0 < j then -Complex.I else if j < 0 then Complex.I else 0

theorem hilbertSymbol_neg (j : ℤ) : hilbertSymbol (-j) = conj (hilbertSymbol j) := by
  unfold hilbertSymbol
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h1 : ¬(0 < j) := not_lt.mpr hj.le
    simp [hj, h1]
  · simp
  · have h3 : ¬(j < 0) := not_lt.mpr hj.le
    simp [hj, h3]

@[simp] theorem norm_hilbertSymbol_le (j : ℤ) : ‖hilbertSymbol j‖ ≤ 1 := by
  unfold hilbertSymbol
  split_ifs <;> simp

private noncomputable def normalizedHilbertFactor (ξ : ℝ) : ℂ :=
  -Complex.I * ((positiveCutoff ξ - positiveCutoff (-ξ) : ℝ) : ℂ)

private theorem contDiff_normalizedHilbertFactor :
    ContDiff ℝ ∞ normalizedHilbertFactor :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_positiveCutoff.sub (contDiff_positiveCutoff.comp contDiff_id.neg)))

private theorem hasCompactSupport_normalizedHilbertFactor :
    HasCompactSupport normalizedHilbertFactor := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-5) 5) isCompact_Icc
  intro ξ hξ
  by_contra h
  change normalizedHilbertFactor ξ ≠ 0 at hξ
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  apply hξ
  rcases h with hLeft | hRight
  · have hPos : ξ ≤ 1 / 2 := by linarith
    have hNeg : 5 ≤ -ξ := by linarith
    simp [normalizedHilbertFactor, positiveCutoff_eq_zero_of_le hPos,
      positiveCutoff_eq_zero_of_ge hNeg]
  · have hNeg : -ξ ≤ 1 / 2 := by linarith
    simp [normalizedHilbertFactor, positiveCutoff_eq_zero_of_ge hRight.le,
      positiveCutoff_eq_zero_of_le hNeg]

private noncomputable def normalizedHilbertSymbol : SchwartzMap ℝ ℂ :=
  hasCompactSupport_normalizedHilbertFactor.toSchwartzMap contDiff_normalizedHilbertFactor

private theorem normalizedHilbertSymbol_apply (ξ : ℝ) :
    normalizedHilbertSymbol ξ =
      (if 0 < ξ then -Complex.I else if ξ < 0 then Complex.I else 0) * ((enlarged ξ : ℝ) : ℂ) := by
  change normalizedHilbertFactor ξ = _
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · have hPos : ξ ≤ 1 / 2 := by linarith
    simp [normalizedHilbertFactor, enlarged, hξ, not_lt.mpr hξ.le,
      positiveCutoff_eq_zero_of_le hPos]
  · simp [normalizedHilbertFactor, enlarged, positiveCutoff_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · have hNeg : -ξ ≤ 1 / 2 := by linarith
    simp [normalizedHilbertFactor, enlarged, hξ, positiveCutoff_eq_zero_of_le hNeg]

private noncomputable def dilatedHilbertSymbol (N : ℝ) (hN : 0 < N) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne')))
    normalizedHilbertSymbol

private theorem dilatedHilbertSymbol_apply (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    dilatedHilbertSymbol N hN ξ = normalizedHilbertSymbol (N⁻¹ * ξ) := by
  simp [dilatedHilbertSymbol, mul_comm]

private noncomputable def hilbertAnnularKernel (L : ℝ) [Fact (0 < L)] (N : ℝ) (hN : 0 < N) :
    C(AddCircle L, ℂ) :=
  periodizedKernel L (𝓕⁻ (dilatedHilbertSymbol N hN))

private theorem fourierCoeff_hilbertAnnularKernel {L : ℝ} [Fact (0 < L)] (N : ℝ) (hN : 0 < N) (m : ℤ) :
    fourierCoeff (hilbertAnnularKernel L N hN) m =
      hilbertSymbol m * ((enlarged ((m : ℝ) / L / N) : ℝ) : ℂ) := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [hilbertAnnularKernel, fourierCoeff_periodizedInverse, dilatedHilbertSymbol_apply,
    mul_comm N⁻¹, ← div_eq_mul_inv, normalizedHilbertSymbol_apply]
  congr 1
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm1 : (m : ℝ) / L / N < 0 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hm) hL) hN
    simp [hilbertSymbol, hm, not_lt.mpr hm.le, hm1, not_lt.mpr hm1.le]
  · simp [hilbertSymbol]
  · have hm1 : 0 < (m : ℝ) / L / N := div_pos (div_pos (Int.cast_pos.mpr hm) hL) hN
    simp [hilbertSymbol, hm, hm1]

private noncomputable def hilbertUnitKernelBound : ℝ :=
  Real.sqrt Real.pi * Real.sqrt
    (‖normalizedHilbertSymbol.toLp 2‖ ^ 2 +
      (‖(SchwartzMap.derivCLM ℂ ℂ normalizedHilbertSymbol).toLp 2‖ / (2 * Real.pi)) ^ 2)

private theorem hilbertUnitKernelBound_nonneg : 0 ≤ hilbertUnitKernelBound := by
  unfold hilbertUnitKernelBound; positivity

private theorem hilbertAnnularKernel_L1_le {L : ℝ} [Fact (0 < L)] (N : ℝ) (hN : 0 < N) :
    (∫ x : AddCircle L, ‖hilbertAnnularKernel L N hN x‖ ∂AddCircle.haarAddCircle) ≤
      hilbertUnitKernelBound := by
  refine (periodizedKernel_L1_le L _).trans ?_
  have hEq : (∫ x : ℝ, ‖(𝓕⁻ (dilatedHilbertSymbol N hN)) x‖) =
      ‖(𝓕⁻ normalizedHilbertSymbol).toLp 1‖ := by
    rw [SchwartzMap.norm_toLp_one]
    simp only [SchwartzMap.fourierInv_coe]
    rw [show ((dilatedHilbertSymbol N hN) : ℝ → ℂ) =
        fun ξ : ℝ ↦ normalizedHilbertSymbol (N⁻¹ * ξ) from
      funext (dilatedHilbertSymbol_apply N hN),
      AppD.Lemma01FourierScaling.integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]
  rw [hEq]
  exact inverse_fourier_L1_le_H1 normalizedHilbertSymbol

private noncomputable def finiteHilbert {L : ℝ} (S : Finset ℤ) (c : ℤ → ℂ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun m ↦ hilbertSymbol m * c m)

private theorem finiteHilbert_eq_annularConvolution {L : ℝ} [Fact (0 < L)] (N : ℝ) (hN : 0 < N)
    (S : Finset ℤ) (c : ℤ → ℂ) (hBand : ∀ m ∈ S, c m ≠ 0 → |(m : ℝ) / L / N| ∈ Icc 1 4) :
    finiteHilbert (L := L) S c =
      ⟨haarConvolution (hilbertAnnularKernel L N hN) (trigPolynomial L S c),
        continuous_haarConvolution ((hilbertAnnularKernel L N hN).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (trigPolynomial L S c).continuous⟩ := by
  apply DFunLike.coe_injective
  refine eq_of_fourierCoeff_eq (finiteHilbert (L := L) S c).continuous ?_ fun m ↦ ?_
  · exact continuous_haarConvolution ((hilbertAnnularKernel L N hN).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (trigPolynomial L S c).continuous
  · change fourierCoeff (trigPolynomial L S (fun k ↦ hilbertSymbol k * c k)) m =
      fourierCoeff (haarConvolution (hilbertAnnularKernel L N hN) (trigPolynomial L S c)) m
    simp only [fourierCoeff_haarConvolution (hilbertAnnularKernel L N hN).continuous
        (trigPolynomial L S c).continuous, fourierCoeff_hilbertAnnularKernel,
      fourierCoeff_trigPolynomial]
    by_cases hm : m ∈ S
    · by_cases hcm : c m = 0
      · simp [hm, hcm]
      · simp [ite_eq_left hm, enlarged_eq_one (hBand m hm hcm)]
    · simp [hm]

private theorem norm_periodicDyadicBlockContinuous_finiteHilbert_le (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ (n : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
      ‖periodicDyadicBlockContinuous n (finiteHilbert (L := L) S c)‖ ≤
        C * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖ := by
  let B : ℝ := ((periodicBlockModes L 0).card : ℝ)
  refine ⟨1 + hilbertUnitKernelBound + B, by linarith [hilbertUnitKernelBound_nonneg, (show 0 ≤ B by positivity)], ?_⟩
  intro n S c
  have hblockEq : periodicDyadicBlockContinuous n (finiteHilbert (L := L) S c) =
      finiteHilbert (L := L) (periodicBlockModes L n)
        (fun m ↦ (block n ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m) := by
    rw [periodicDyadicBlockContinuous_eq_trigPolynomial]
    unfold finiteHilbert
    congr 1
    funext m
    simp only [fourierCoeff_trigPolynomial]
    by_cases hm : m ∈ S
    · simp only [ite_eq_left hm]; ring
    · simp [hm]
  rw [hblockEq, periodicDyadicBlockContinuous_eq_trigPolynomial]
  cases n with
  | zero =>
    let P := trigPolynomial L (periodicBlockModes L 0)
      (fun m ↦ (block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m)
    refine ((ContinuousMap.norm_le_of_nonempty (M := B * ‖P‖) _).mpr fun z ↦ ?_).trans ?_
    · change ‖finiteHilbert (L := L) (periodicBlockModes L 0) _ z‖ ≤ B * ‖P‖
      rw [finiteHilbert, trigPolynomial_apply]
      calc
        _ ≤ ∑ m ∈ periodicBlockModes L 0,
              ‖hilbertSymbol m * ((block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m) *
                fourier m z‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ periodicBlockModes L 0, ‖P‖ := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
              have hC : ‖(block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m‖ ≤ ‖P‖ := by
                simpa only [P, fourierCoeff_trigPolynomial, ite_eq_left hm] using
                  bounded_fourierCoeff P m
              exact (mul_le_of_le_one_left (norm_nonneg _) (norm_hilbertSymbol_le m)).trans hC
        _ = B * ‖P‖ := by simp [B, nsmul_eq_mul]
    · exact mul_le_mul_of_nonneg_right (by linarith [hilbertUnitKernelBound_nonneg]) (norm_nonneg _)
  | succ j =>
    have hBand : ∀ m ∈ periodicBlockModes L (j + 1),
        (block (j + 1) ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m ≠ 0 →
        |(m : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4 := by
      intro m _ hne
      have hbne : block (j + 1) ((m : ℝ) / L) ≠ 0 := by
        intro hz; apply hne; simp [hz]
      rw [block_succ_eq_high] at hbne
      have hpos : 0 < (2 : ℝ) ^ j := by positivity
      have h1 : 1 ≤ |(m : ℝ) / L / (2 : ℝ) ^ j| := by
        by_contra hlt; push Not at hlt
        exact hbne (high_eq_zero_of_le (by simpa [abs_div, abs_of_pos hpos] using hlt.le))
      have h2 : |(m : ℝ) / L / (2 : ℝ) ^ j| ≤ 4 := by
        by_contra hgt; push Not at hgt
        exact hbne (high_eq_zero_of_ge (by simpa [abs_div, abs_of_pos hpos] using hgt.le))
      exact ⟨h1, h2⟩
    let P := trigPolynomial L (periodicBlockModes L (j + 1))
      (fun m ↦ (block (j + 1) ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m)
    have hConv := finiteHilbert_eq_annularConvolution ((2 : ℝ) ^ j) (by positivity)
      (periodicBlockModes L (j + 1)) _ hBand
    rw [hConv]
    have hInt : Integrable (hilbertAnnularKernel L ((2 : ℝ) ^ j) (by positivity)) AddCircle.haarAddCircle :=
      (hilbertAnnularKernel L ((2 : ℝ) ^ j) (by positivity)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ‖P‖ * ∫ x : AddCircle L, ‖hilbertAnnularKernel L ((2 : ℝ) ^ j) (by positivity) x‖
            ∂AddCircle.haarAddCircle := norm_haarConvolution_continuousMap_le hInt P
      _ ≤ ‖P‖ * hilbertUnitKernelBound :=
          mul_le_mul_of_nonneg_left (hilbertAnnularKernel_L1_le ((2 : ℝ) ^ j) (by positivity)) (norm_nonneg _)
      _ = hilbertUnitKernelBound * ‖P‖ := mul_comm _ _
      _ ≤ (1 + hilbertUnitKernelBound + B) * ‖P‖ :=
          mul_le_mul_of_nonneg_right (by linarith [(show 0 ≤ B by positivity)]) (norm_nonneg _)

private theorem exists_hilbertOperator (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ H : LittleHolder L k α →L[ℝ] LittleHolder L k α,
      ∀ (u : LittleHolder L k α) (j : ℤ),
        littleHolderFourierCoeffCLM j (H u) = hilbertSymbol j * littleHolderFourierCoeffCLM j u := by
    obtain ⟨D, hD, hblock⟩ := norm_periodicDyadicBlockContinuous_finiteHilbert_le L
    obtain ⟨F, hF, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder k hα.le hα₁.le
    obtain ⟨R, hR, hreverse⟩ := exists_holder_of_scaled_periodic_blocks k hα hα₁
    let C := R * D * F
    have hC : 0 ≤ C := by positivity
    have hNorm : ∀ (S : Finset ℤ) (c : ℤ → ℂ), (∀ j ∈ S, -j ∈ S) → (∀ j ∈ S, c (-j) = conj (c j)) →
        ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (fun j ↦ hilbertSymbol j * c j)‖ ≤
          C * ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c‖ := by
      intro S c hS hc
      let d (j : ℤ) := hilbertSymbol j * c j
      let x := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c
      let y := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S d
      have hd (j : ℤ) (hj : j ∈ S) : d (-j) = conj (d j) := by
        simp only [d, hilbertSymbol_neg, hc j hj, map_mul]
      have hx : complexProfile (continuousLittleProfile x) = trigPolynomial L S c :=
        ContinuousMap.ext (ofReal_finiteLittleHolder_apply _ _ _ S c hS hc)
      have hy : complexProfile (continuousLittleProfile y) = finiteHilbert (L := L) S c :=
        ContinuousMap.ext (ofReal_finiteLittleHolder_apply _ _ _ S d hS hd)
      let B := D * (F * ‖x‖)
      have hB : 0 ≤ B := mul_nonneg hD.le (mul_nonneg hF.le (norm_nonneg _))
      have hb (n : ℕ) : scaledPeriodicBlockNorm k α (continuousLittleProfile y) n ≤ B := by
        rw [scaledPeriodicBlockNorm, hy]
        calc
          ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
              ‖periodicDyadicBlockContinuous n (finiteHilbert (L := L) S c)‖
              ≤ ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
                  (D * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖) :=
                mul_le_mul_of_nonneg_left (hblock n S c) (Real.rpow_nonneg (by positivity) _)
          _ = D * scaledPeriodicBlockNorm k α (continuousLittleProfile x) n := by
                rw [scaledPeriodicBlockNorm, hx]; ring
          _ ≤ B := mul_le_mul_of_nonneg_left (hforward L x n) hD.le
      have hyNorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hreverse L (continuousLittleProfile y) hB hb).2
      rw [littleHolder_norm]
      exact (hyNorm.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hR.le hB))).trans_eq (by dsimp [B, C]; ring)
    let P : ℕ → LittleHolder L k α →L[ℝ] LittleHolder L k α :=
      fun N ↦ littleHolderCutoff (L := L) (k := k) hα hα₁ N
    let Q : ℕ → LittleHolder L k α →L[ℝ] LittleHolder L k α :=
      fun N ↦ finiteLittleHolderCLM (k := k) (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
        (fun j ↦ (((ContinuousLinearMap.mul ℂ ℂ) (hilbertSymbol j)).restrictScalars ℝ).comp
          ((littleHolderFourierCoeffCLM j).comp (littleHolderCutoff hα hα₁ N)))
    have hFinEq : ∀ {k' : ℕ} {S T : Finset ℤ} {c : ℤ → ℂ}, S ⊆ T →
        (∀ j ∈ T, j ∉ S → c j = 0) →
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c =
          finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le T c := by
      intro k' S T c hST hZero
      apply Subtype.ext; apply Subtype.ext; funext y
      simp only [finiteLittleHolder_apply, trigPolynomial_apply]
      congr 1
      exact Finset.sum_subset hST fun j hjT hjS ↦ by simp [hZero j hjT hjS]
    have hFinSub : ∀ {k' : ℕ} {S : Finset ℤ} {c d : ℤ → ℂ},
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c -
          finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S d =
          finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S (fun j ↦ c j - d j) := by
      intro k' S c d
      apply Subtype.ext; apply Subtype.ext; funext y
      change finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c y -
          finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S d y = _
      simp only [finiteLittleHolder_apply, trigPolynomial_apply, ← Complex.sub_re,
        ← Finset.sum_sub_distrib, sub_mul]
    have hQ_apply (N : ℕ) (u : LittleHolder L k α) :
        Q N u = finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
          (fun j ↦ hilbertSymbol j * cutoffCoeff N u j) := by
      rw [finiteLittleHolderCLM_apply]
      congr 1
      funext j
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mul_apply', littleHolderFourierCoeffCLM_cutoff]
    have hSize (u : LittleHolder L k α) (N : ℕ) : ‖Q N u‖ ≤ C * ‖P N u‖ := by
      rw [hQ_apply, show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder hα hα₁ N u]
      exact hNorm (cutoffModes L N) _ (fun _ hj ↦ neg_mem_cutoffModes hj) (fun j _ ↦ cutoffCoeff_neg N u j)
    have hDiff (u : LittleHolder L k α) (N M : ℕ) : ‖Q N u - Q M u‖ ≤ C * ‖P N u - P M u‖ := by
      let S := cutoffModes L (max N M)
      have hN : cutoffModes L N ⊆ S := cutoffModes_mono (le_max_left _ _)
      have hM : cutoffModes L M ⊆ S := cutoffModes_mono (le_max_right _ _)
      have hQN : Q N u = finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
          (fun j ↦ hilbertSymbol j * cutoffCoeff N u j) := by
        rw [hQ_apply]
        exact hFinEq hN fun j _ hj ↦ by rw [cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]
      have hQM : Q M u = finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
          (fun j ↦ hilbertSymbol j * cutoffCoeff M u j) := by
        rw [hQ_apply]
        exact hFinEq hM fun j _ hj ↦ by rw [cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]
      rw [hQN, hQM,
        show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N u hN,
        show P M u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ M u hM,
        hFinSub, hFinSub]
      simp only [← mul_sub]
      exact hNorm S _ (fun _ hj ↦ neg_mem_cutoffModes hj) fun j _ ↦ by
        simp only [cutoffCoeff_neg, map_sub]
    obtain ⟨H, _, hH⟩ := exists_operator_of_cutoff_estimates P Q hC
      (fun u ↦ tendsto_littleHolderCutoff hα hα₁ u) hSize hDiff
    refine ⟨H, fun u j ↦ ?_⟩
    have hP : Tendsto (fun N ↦ P N u) atTop (𝓝 u) := tendsto_littleHolderCutoff hα hα₁ u
    have hcoeffP : Tendsto (fun N ↦ cutoffCoeff N u j) atTop
        (𝓝 (littleHolderFourierCoeffCLM j u)) := by
      simpa only [Function.comp_def, P, littleHolderFourierCoeffCLM_cutoff]
        using (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) j).continuous.continuousAt.tendsto.comp hP
    have hcoeffQ : ∀ N, littleHolderFourierCoeffCLM j (Q N u) = hilbertSymbol j * cutoffCoeff N u j := by
      intro N
      rw [hQ_apply, littleHolderFourierCoeffCLM_apply]
      let S := cutoffModes L N
      let d (m : ℤ) := hilbertSymbol m * cutoffCoeff N u m
      have hd (m : ℤ) (_ : m ∈ S) : d (-m) = conj (d m) := by
        simp only [d, hilbertSymbol_neg, cutoffCoeff_neg, map_mul]
      have hF : (fun y ↦ (finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S d y : ℂ)) =
          (trigPolynomial L S d : AddCircle L → ℂ) :=
        funext (ofReal_finiteLittleHolder_apply _ _ _ S d (fun _ hm ↦ neg_mem_cutoffModes hm) hd)
      change fourierCoeff (fun y ↦ (finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S d y : ℂ)) j = d j
      rw [hF, fourierCoeff_trigPolynomial]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]; simp [d, cutoffCoeff_eq_zero_of_not_mem u hj]
    have hcoeffH : Tendsto (fun N ↦ hilbertSymbol j * cutoffCoeff N u j) atTop
        (𝓝 (littleHolderFourierCoeffCLM j (H u))) := by
      simpa only [Function.comp_def, hcoeffQ]
        using (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) j).continuous.continuousAt.tendsto.comp (hH u)
    exact tendsto_nhds_unique hcoeffH (tendsto_const_nhds.mul hcoeffP)

/-- Bounded Hilbert transform `LittleHolder L k α →L[ℝ] LittleHolder L k α`. -/
def hilbertCLM (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    LittleHolder L k α →L[ℝ] LittleHolder L k α :=
  (exists_hilbertOperator L k hα hα₁).choose

theorem littleHolderFourierCoeffCLM_hilbertCLM {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (u : LittleHolder L k α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (hilbertCLM L k hα hα₁ u) =
      hilbertSymbol j * littleHolderFourierCoeffCLM j u :=
  (exists_hilbertOperator L k hα hα₁).choose_spec u j

/-! ### Inverse frequency modulus `invAbsDCLM` (`LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α`) -/

def invAbsDSymbol (L : ℝ) (j : ℤ) : ℂ :=
  if j = 0 then 0 else ((|waveNumber L j|⁻¹ : ℝ) : ℂ)

theorem invAbsDSymbol_neg (L : ℝ) (j : ℤ) :
    invAbsDSymbol L (-j) = conj (invAbsDSymbol L j) := by
  unfold invAbsDSymbol
  by_cases hj : j = 0
  · subst hj; simp
  · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj
    have hω : |waveNumber L (-j)| = |waveNumber L j| := by simp [waveNumber, mul_neg, neg_div]
    simp [hj, hnj, hω]

private noncomputable def normalizedInvAbsDFactor (ξ : ℝ) : ℂ :=
  (((2 * Real.pi * ξ)⁻¹ * (positiveCutoff ξ - positiveCutoff (-ξ)) : ℝ) : ℂ)

private theorem contDiff_normalizedInvAbsDFactor :
    ContDiff ℝ ∞ normalizedInvAbsDFactor := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases lt_or_ge |ξ| (1 / 2) with hlt | hge
  · have hEv : normalizedInvAbsDFactor =ᶠ[𝓝 ξ] (0 : ℝ → ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with y hy
      have hPos : y ≤ 1 / 2 := hy.2.le
      have hNeg : -y ≤ 1 / 2 := by linarith [hy.1]
      simp [normalizedInvAbsDFactor, positiveCutoff_eq_zero_of_le hPos,
        positiveCutoff_eq_zero_of_le hNeg]
    exact contDiffAt_const.congr_of_eventuallyEq hEv
  · have hξ : ξ ≠ 0 := by
      intro hz; subst hz; norm_num at hge
    have hMul : 2 * Real.pi * ξ ≠ 0 := by positivity
    have hInv : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (2 * Real.pi * y)⁻¹) ξ :=
      (contDiffAt_const.mul contDiffAt_id).inv hMul
    have hCut : ContDiffAt ℝ ∞ (fun y : ℝ ↦ positiveCutoff y - positiveCutoff (-y)) ξ :=
      (contDiff_positiveCutoff.sub (contDiff_positiveCutoff.comp contDiff_id.neg)).contDiffAt
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (hInv.mul hCut)

private theorem hasCompactSupport_normalizedInvAbsDFactor :
    HasCompactSupport normalizedInvAbsDFactor := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-5) 5) isCompact_Icc
  intro ξ hξ
  by_contra h
  change normalizedInvAbsDFactor ξ ≠ 0 at hξ
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  apply hξ
  rcases h with hLeft | hRight
  · have hPos : ξ ≤ 1 / 2 := by linarith
    have hNeg : 5 ≤ -ξ := by linarith
    simp [normalizedInvAbsDFactor, positiveCutoff_eq_zero_of_le hPos,
      positiveCutoff_eq_zero_of_ge hNeg]
  · have hNeg : -ξ ≤ 1 / 2 := by linarith
    simp [normalizedInvAbsDFactor, positiveCutoff_eq_zero_of_ge hRight.le,
      positiveCutoff_eq_zero_of_le hNeg]

private noncomputable def normalizedInvAbsDSymbol : SchwartzMap ℝ ℂ :=
  hasCompactSupport_normalizedInvAbsDFactor.toSchwartzMap contDiff_normalizedInvAbsDFactor

private theorem normalizedInvAbsDSymbol_apply (ξ : ℝ) :
    normalizedInvAbsDSymbol ξ =
      (if ξ = 0 then (0 : ℝ) else (2 * Real.pi * |ξ|)⁻¹) * ((enlarged ξ : ℝ) : ℂ) := by
  change normalizedInvAbsDFactor ξ = _
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · have hPos : ξ ≤ 1 / 2 := by linarith
    rw [ite_eq_right hξ.ne, abs_of_neg hξ]
    simp only [normalizedInvAbsDFactor, enlarged, positiveCutoff_eq_zero_of_le hPos, zero_sub, zero_add]
    push_cast; ring
  · simp only [normalizedInvAbsDFactor, enlarged, neg_zero,
      positiveCutoff_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      sub_self, mul_zero, add_zero, Complex.ofReal_zero, ite_true]
  · have hNeg : -ξ ≤ 1 / 2 := by linarith
    rw [ite_eq_right hξ.ne', abs_of_pos hξ]
    simp only [normalizedInvAbsDFactor, enlarged, positiveCutoff_eq_zero_of_le hNeg, sub_zero, add_zero]
    push_cast; ring

private noncomputable def dilatedInvAbsDSymbol (N : ℝ) (hN : 0 < N) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne')))
    normalizedInvAbsDSymbol

private theorem dilatedInvAbsDSymbol_apply (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    dilatedInvAbsDSymbol N hN ξ = normalizedInvAbsDSymbol (N⁻¹ * ξ) := by
  simp [dilatedInvAbsDSymbol, mul_comm]

private noncomputable def invAbsDAnnularKernel (L : ℝ) [Fact (0 < L)] (N : ℝ) (hN : 0 < N) :
    C(AddCircle L, ℂ) :=
  (N⁻¹ : ℂ) • periodizedKernel L (𝓕⁻ (dilatedInvAbsDSymbol N hN))

private theorem fourierCoeff_invAbsDAnnularKernel {L : ℝ} [Fact (0 < L)]
    (N : ℝ) (hN : 0 < N) (m : ℤ) :
    fourierCoeff (invAbsDAnnularKernel L N hN) m =
      invAbsDSymbol L m * ((enlarged ((m : ℝ) / L / N) : ℝ) : ℂ) := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [invAbsDAnnularKernel]
  change fourierCoeff ((N⁻¹ : ℂ) • ⇑(periodizedKernel L (𝓕⁻ (dilatedInvAbsDSymbol N hN)))) m = _
  rw [fourierCoeff.const_smul, smul_eq_mul, fourierCoeff_periodizedInverse,
    dilatedInvAbsDSymbol_apply, mul_comm N⁻¹, ← div_eq_mul_inv, normalizedInvAbsDSymbol_apply]
  by_cases hm : m = 0
  · subst hm; simp [invAbsDSymbol]
  · have hm' : (m : ℝ) / L / N ≠ 0 := by
      have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      positivity
    rw [ite_eq_right hm']
    simp only [invAbsDSymbol, ite_eq_right hm, waveNumber, mul_div_assoc]
    have hWave : |2 * Real.pi * ((m : ℝ) / L)| = 2 * Real.pi * |(m : ℝ) / L| := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hScale : |(m : ℝ) / L / N| = |(m : ℝ) / L| / N := by rw [abs_div, abs_of_pos hN]
    rw [hWave, hScale]
    push_cast
    field_simp [hN.ne']

private noncomputable def invAbsDUnitKernelBound : ℝ :=
  Real.sqrt Real.pi * Real.sqrt
    (‖normalizedInvAbsDSymbol.toLp 2‖ ^ 2 +
      (‖(SchwartzMap.derivCLM ℂ ℂ normalizedInvAbsDSymbol).toLp 2‖ / (2 * Real.pi)) ^ 2)

private theorem invAbsDUnitKernelBound_nonneg : 0 ≤ invAbsDUnitKernelBound := by
  unfold invAbsDUnitKernelBound; positivity

private theorem invAbsDAnnularKernel_L1_le {L : ℝ} [Fact (0 < L)] (N : ℝ) (hN : 0 < N) :
    (∫ x : AddCircle L, ‖invAbsDAnnularKernel L N hN x‖ ∂AddCircle.haarAddCircle) ≤
      N⁻¹ * invAbsDUnitKernelBound := by
  have hP : (∫ x : AddCircle L, ‖periodizedKernel L (𝓕⁻ (dilatedInvAbsDSymbol N hN)) x‖
        ∂AddCircle.haarAddCircle) ≤ ‖(𝓕⁻ normalizedInvAbsDSymbol).toLp 1‖ := by
    refine (periodizedKernel_L1_le L _).trans ?_
    apply le_of_eq
    rw [SchwartzMap.norm_toLp_one]
    simp only [SchwartzMap.fourierInv_coe]
    rw [show ((dilatedInvAbsDSymbol N hN) : ℝ → ℂ) =
        fun ξ : ℝ ↦ normalizedInvAbsDSymbol (N⁻¹ * ξ) from
      funext (dilatedInvAbsDSymbol_apply N hN),
      AppD.Lemma01FourierScaling.integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]
  change (∫ x : AddCircle L,
      ‖(N⁻¹ : ℂ) * periodizedKernel L (𝓕⁻ (dilatedInvAbsDSymbol N hN)) x‖
        ∂AddCircle.haarAddCircle) ≤ _
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (hP.trans (inverse_fourier_L1_le_H1 normalizedInvAbsDSymbol)) (inv_nonneg.mpr hN.le)

private noncomputable def finiteInvAbsD {L : ℝ} (S : Finset ℤ) (c : ℤ → ℂ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun m ↦ invAbsDSymbol L m * c m)

private theorem finiteInvAbsD_eq_annularConvolution {L : ℝ} [Fact (0 < L)] (N : ℝ) (hN : 0 < N)
    (S : Finset ℤ) (c : ℤ → ℂ) (hBand : ∀ m ∈ S, c m ≠ 0 → |(m : ℝ) / L / N| ∈ Icc 1 4) :
    finiteInvAbsD (L := L) S c =
      ⟨haarConvolution (invAbsDAnnularKernel L N hN) (trigPolynomial L S c),
        continuous_haarConvolution ((invAbsDAnnularKernel L N hN).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (trigPolynomial L S c).continuous⟩ := by
  apply DFunLike.coe_injective
  refine eq_of_fourierCoeff_eq (finiteInvAbsD (L := L) S c).continuous ?_ fun m ↦ ?_
  · exact continuous_haarConvolution ((invAbsDAnnularKernel L N hN).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (trigPolynomial L S c).continuous
  · change fourierCoeff (trigPolynomial L S (fun k ↦ invAbsDSymbol L k * c k)) m =
      fourierCoeff (haarConvolution (invAbsDAnnularKernel L N hN) (trigPolynomial L S c)) m
    simp only [fourierCoeff_haarConvolution (invAbsDAnnularKernel L N hN).continuous
        (trigPolynomial L S c).continuous, fourierCoeff_invAbsDAnnularKernel,
      fourierCoeff_trigPolynomial]
    by_cases hm : m ∈ S
    · by_cases hcm : c m = 0
      · simp [hm, hcm]
      · simp [ite_eq_left hm, enlarged_eq_one (hBand m hm hcm)]
    · simp [hm]

private theorem norm_periodicDyadicBlockContinuous_finiteInvAbsD_le (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ (n : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
      ‖periodicDyadicBlockContinuous n (finiteInvAbsD (L := L) S c)‖ ≤
        C * ((2 : ℝ) ^ n)⁻¹ * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖ := by
  have hL : (0 : ℝ) < L := Fact.out
  let B : ℝ := ((periodicBlockModes L 0).card : ℝ) * (L / (2 * Real.pi))
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL.le (by positivity))
  refine ⟨1 + 2 * invAbsDUnitKernelBound + B,
    by linarith [invAbsDUnitKernelBound_nonneg], ?_⟩
  intro n S c
  have hblockEq : periodicDyadicBlockContinuous n (finiteInvAbsD (L := L) S c) =
      finiteInvAbsD (L := L) (periodicBlockModes L n)
        (fun m ↦ (block n ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m) := by
    rw [periodicDyadicBlockContinuous_eq_trigPolynomial]
    unfold finiteInvAbsD
    congr 1
    funext m
    simp only [fourierCoeff_trigPolynomial]
    by_cases hm : m ∈ S
    · simp only [ite_eq_left hm]; ring
    · simp [hm]
  rw [hblockEq, periodicDyadicBlockContinuous_eq_trigPolynomial]
  cases n with
  | zero =>
    rw [pow_zero, inv_one, mul_one]
    let P := trigPolynomial L (periodicBlockModes L 0)
      (fun m ↦ (block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m)
    refine ((ContinuousMap.norm_le_of_nonempty (M := B * ‖P‖) _).mpr fun z ↦ ?_).trans ?_
    · change ‖finiteInvAbsD (L := L) (periodicBlockModes L 0) _ z‖ ≤ B * ‖P‖
      rw [finiteInvAbsD, trigPolynomial_apply]
      calc
        _ ≤ ∑ m ∈ periodicBlockModes L 0,
              ‖invAbsDSymbol L m * ((block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m) *
                fourier m z‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ periodicBlockModes L 0, (L / (2 * Real.pi)) * ‖P‖ := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
              have hC : ‖(block 0 ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m‖ ≤ ‖P‖ := by
                simpa only [P, fourierCoeff_trigPolynomial, ite_eq_left hm] using
                  bounded_fourierCoeff P m
              have hSym : ‖invAbsDSymbol L m‖ ≤ L / (2 * Real.pi) := by
                unfold invAbsDSymbol
                split_ifs with hm0
                · simp; exact div_nonneg hL.le (by positivity)
                · have hω_ne : waveNumber L m ≠ 0 :=
                    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                      (Int.cast_ne_zero.mpr hm0)) hL.ne'
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
                    inv_le_comm₀ (abs_pos.mpr hω_ne) (div_pos hL (by positivity))]
                  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
                    exact_mod_cast Int.one_le_abs hm0
                  have hω : |waveNumber L m| = (2 * Real.pi / L) * |(m : ℝ)| := by
                    rw [waveNumber, mul_div_assoc, abs_mul, abs_div,
                      abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hL]
                    ring
                  rw [hω]
                  calc
                    (L / (2 * Real.pi))⁻¹ = 2 * Real.pi / L * 1 := by
                      field_simp [hL.ne', Real.pi_ne_zero]
                    _ ≤ (2 * Real.pi / L) * |(m : ℝ)| := by
                      have : 0 ≤ 2 * Real.pi / L := div_nonneg (by positivity) hL.le
                      nlinarith
              exact mul_le_mul hSym hC (norm_nonneg _) (div_nonneg hL.le (by positivity))
        _ = B * ‖P‖ := by simp [B, nsmul_eq_mul, mul_assoc]
    · exact mul_le_mul_of_nonneg_right (by linarith [invAbsDUnitKernelBound_nonneg]) (norm_nonneg _)
  | succ j =>
    have hBand : ∀ m ∈ periodicBlockModes L (j + 1),
        (block (j + 1) ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m ≠ 0 →
        |(m : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4 := by
      intro m _ hne
      have hbne : block (j + 1) ((m : ℝ) / L) ≠ 0 := by
        intro hz; apply hne; simp [hz]
      rw [block_succ_eq_high] at hbne
      have hpos : 0 < (2 : ℝ) ^ j := by positivity
      have h1 : 1 ≤ |(m : ℝ) / L / (2 : ℝ) ^ j| := by
        by_contra hlt; push Not at hlt
        exact hbne (high_eq_zero_of_le (by simpa [abs_div, abs_of_pos hpos] using hlt.le))
      have h2 : |(m : ℝ) / L / (2 : ℝ) ^ j| ≤ 4 := by
        by_contra hgt; push Not at hgt
        exact hbne (high_eq_zero_of_ge (by simpa [abs_div, abs_of_pos hpos] using hgt.le))
      exact ⟨h1, h2⟩
    let P := trigPolynomial L (periodicBlockModes L (j + 1))
      (fun m ↦ (block (j + 1) ((m : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) m)
    have hConv := finiteInvAbsD_eq_annularConvolution ((2 : ℝ) ^ j) (by positivity)
      (periodicBlockModes L (j + 1)) _ hBand
    rw [hConv]
    have hInt : Integrable (invAbsDAnnularKernel L ((2 : ℝ) ^ j) (by positivity)) AddCircle.haarAddCircle :=
      (invAbsDAnnularKernel L ((2 : ℝ) ^ j) (by positivity)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hPow : ((2 : ℝ) ^ j)⁻¹ = 2 * ((2 : ℝ) ^ (j + 1))⁻¹ := by
      rw [pow_succ]; field_simp
    calc
      _ ≤ ‖P‖ * ∫ x : AddCircle L, ‖invAbsDAnnularKernel L ((2 : ℝ) ^ j) (by positivity) x‖
            ∂AddCircle.haarAddCircle := norm_haarConvolution_continuousMap_le hInt P
      _ ≤ ‖P‖ * (((2 : ℝ) ^ j)⁻¹ * invAbsDUnitKernelBound) :=
          mul_le_mul_of_nonneg_left (invAbsDAnnularKernel_L1_le ((2 : ℝ) ^ j) (by positivity)) (norm_nonneg _)
      _ = (2 * invAbsDUnitKernelBound) * ((2 : ℝ) ^ (j + 1))⁻¹ * ‖P‖ := by rw [hPow]; ring
      _ ≤ (1 + 2 * invAbsDUnitKernelBound + B) * ((2 : ℝ) ^ (j + 1))⁻¹ * ‖P‖ := by
          gcongr; linarith

private theorem exists_invAbsDOperator (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ T : LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α,
      ∀ (u : LittleHolder L k α) (j : ℤ),
        littleHolderFourierCoeffCLM j (T u) = invAbsDSymbol L j * littleHolderFourierCoeffCLM j u := by
  obtain ⟨D, hD, hblock⟩ := norm_periodicDyadicBlockContinuous_finiteInvAbsD_le L
  obtain ⟨F, hF, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder k hα.le hα₁.le
  obtain ⟨R, hR, hreverse⟩ := exists_holder_of_scaled_periodic_blocks (k + 1) hα hα₁
  let C := R * D * F
  have hC : 0 ≤ C := by positivity
  have hNorm : ∀ (S : Finset ℤ) (c : ℤ → ℂ), (∀ j ∈ S, -j ∈ S) → (∀ j ∈ S, c (-j) = conj (c j)) →
      ‖finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S (fun j ↦ invAbsDSymbol L j * c j)‖ ≤
        C * ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c‖ := by
    intro S c hS hc
    let d (j : ℤ) := invAbsDSymbol L j * c j
    let x := finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c
    let y := finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S d
    have hd (j : ℤ) (hj : j ∈ S) : d (-j) = conj (d j) := by
      simp only [d, invAbsDSymbol_neg, hc j hj, map_mul]
    have hx : complexProfile (continuousLittleProfile x) = trigPolynomial L S c :=
      ContinuousMap.ext (ofReal_finiteLittleHolder_apply _ _ _ S c hS hc)
    have hy : complexProfile (continuousLittleProfile y) = finiteInvAbsD (L := L) S c :=
      ContinuousMap.ext (ofReal_finiteLittleHolder_apply _ _ _ S d hS hd)
    let B := D * (F * ‖x‖)
    have hB : 0 ≤ B := mul_nonneg hD.le (mul_nonneg hF.le (norm_nonneg _))
    have hb (n : ℕ) : scaledPeriodicBlockNorm (k + 1) α (continuousLittleProfile y) n ≤ B := by
      let N : ℝ := (2 : ℝ) ^ n
      have hN : 0 < N := by dsimp [N]; positivity
      have hs : N ^ (((k + 1 : ℕ) : ℝ) + α) * N⁻¹ = N ^ ((k : ℝ) + α) := by
        rw [← Real.rpow_neg_one N, ← Real.rpow_add hN]
        congr 1; push_cast; ring
      rw [scaledPeriodicBlockNorm, hy]
      calc
        N ^ (((k + 1 : ℕ) : ℝ) + α) *
            ‖periodicDyadicBlockContinuous n (finiteInvAbsD (L := L) S c)‖
            ≤ N ^ (((k + 1 : ℕ) : ℝ) + α) *
                (D * N⁻¹ * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖) :=
              mul_le_mul_of_nonneg_left (hblock n S c) (Real.rpow_nonneg hN.le _)
        _ = D * ((N ^ (((k + 1 : ℕ) : ℝ) + α) * N⁻¹) *
              ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖) := by ring
        _ = D * scaledPeriodicBlockNorm k α (continuousLittleProfile x) n := by
              rw [hs, scaledPeriodicBlockNorm, hx]
        _ ≤ B := mul_le_mul_of_nonneg_left (hforward L x n) hD.le
    have hyNorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hreverse L (continuousLittleProfile y) hB hb).2
    rw [littleHolder_norm]
    exact (hyNorm.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hR.le hB))).trans_eq (by dsimp [B, C]; ring)
  let P : ℕ → LittleHolder L k α →L[ℝ] LittleHolder L k α :=
    fun N ↦ littleHolderCutoff (L := L) (k := k) hα hα₁ N
  let Q : ℕ → LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α :=
    fun N ↦ finiteLittleHolderCLM (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
      (fun j ↦ (((ContinuousLinearMap.mul ℂ ℂ) (invAbsDSymbol L j)).restrictScalars ℝ).comp
        ((littleHolderFourierCoeffCLM j).comp (littleHolderCutoff hα hα₁ N)))
  have hFinEq : ∀ {k' : ℕ} {S T : Finset ℤ} {c : ℤ → ℂ}, S ⊆ T →
      (∀ j ∈ T, j ∉ S → c j = 0) →
      finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c =
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le T c := by
    intro k' S T c hST hZero
    apply Subtype.ext; apply Subtype.ext; funext y
    simp only [finiteLittleHolder_apply, trigPolynomial_apply]
    congr 1
    exact Finset.sum_subset hST fun j hjT hjS ↦ by simp [hZero j hjT hjS]
  have hFinSub : ∀ {k' : ℕ} {S : Finset ℤ} {c d : ℤ → ℂ},
      finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c -
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S d =
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S (fun j ↦ c j - d j) := by
    intro k' S c d
    apply Subtype.ext; apply Subtype.ext; funext y
    change finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S c y -
        finiteLittleHolder (k := k') (Fact.out : 0 < L) hα.le hα₁.le S d y = _
    simp only [finiteLittleHolder_apply, trigPolynomial_apply, ← Complex.sub_re,
      ← Finset.sum_sub_distrib, sub_mul]
  have hQ_apply (N : ℕ) (u : LittleHolder L k α) :
      Q N u = finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
        (fun j ↦ invAbsDSymbol L j * cutoffCoeff N u j) := by
    rw [finiteLittleHolderCLM_apply]
    congr 1
    funext j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.mul_apply', littleHolderFourierCoeffCLM_cutoff]
  have hSize (u : LittleHolder L k α) (N : ℕ) : ‖Q N u‖ ≤ C * ‖P N u‖ := by
    rw [hQ_apply, show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder hα hα₁ N u]
    exact hNorm (cutoffModes L N) _ (fun _ hj ↦ neg_mem_cutoffModes hj) (fun j _ ↦ cutoffCoeff_neg N u j)
  have hDiff (u : LittleHolder L k α) (N M : ℕ) : ‖Q N u - Q M u‖ ≤ C * ‖P N u - P M u‖ := by
    let S := cutoffModes L (max N M)
    have hN : cutoffModes L N ⊆ S := cutoffModes_mono (le_max_left _ _)
    have hM : cutoffModes L M ⊆ S := cutoffModes_mono (le_max_right _ _)
    have hQN : Q N u = finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j ↦ invAbsDSymbol L j * cutoffCoeff N u j) := by
      rw [hQ_apply]
      exact hFinEq hN fun j _ hj ↦ by rw [cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]
    have hQM : Q M u = finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j ↦ invAbsDSymbol L j * cutoffCoeff M u j) := by
      rw [hQ_apply]
      exact hFinEq hM fun j _ hj ↦ by rw [cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]
    rw [hQN, hQM,
      show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N u hN,
      show P M u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ M u hM,
      hFinSub, hFinSub]
    simp only [← mul_sub]
    exact hNorm S _ (fun _ hj ↦ neg_mem_cutoffModes hj) fun j _ ↦ by
      simp only [cutoffCoeff_neg, map_sub]
  obtain ⟨T, _, hT⟩ := exists_operator_of_cutoff_estimates P Q hC
    (fun u ↦ tendsto_littleHolderCutoff hα hα₁ u) hSize hDiff
  refine ⟨T, fun u j ↦ ?_⟩
  have hP : Tendsto (fun N ↦ P N u) atTop (𝓝 u) := tendsto_littleHolderCutoff hα hα₁ u
  have hcoeffP : Tendsto (fun N ↦ cutoffCoeff N u j) atTop
      (𝓝 (littleHolderFourierCoeffCLM j u)) := by
    simpa only [Function.comp_def, P, littleHolderFourierCoeffCLM_cutoff]
      using (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) j).continuous.continuousAt.tendsto.comp hP
  have hcoeffQ : ∀ N, littleHolderFourierCoeffCLM j (Q N u) = invAbsDSymbol L j * cutoffCoeff N u j := by
    intro N
    rw [hQ_apply, littleHolderFourierCoeffCLM_apply]
    let S := cutoffModes L N
    let d (m : ℤ) := invAbsDSymbol L m * cutoffCoeff N u m
    have hd (m : ℤ) (_ : m ∈ S) : d (-m) = conj (d m) := by
      simp only [d, invAbsDSymbol_neg, cutoffCoeff_neg, map_mul]
    have hF : (fun y ↦ (finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S d y : ℂ)) =
        (trigPolynomial L S d : AddCircle L → ℂ) :=
      funext (ofReal_finiteLittleHolder_apply _ _ _ S d (fun _ hm ↦ neg_mem_cutoffModes hm) hd)
    change fourierCoeff (fun y ↦ (finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S d y : ℂ)) j = d j
    rw [hF, fourierCoeff_trigPolynomial]
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]; simp [d, cutoffCoeff_eq_zero_of_not_mem u hj]
  have hcoeffT : Tendsto (fun N ↦ invAbsDSymbol L j * cutoffCoeff N u j) atTop
      (𝓝 (littleHolderFourierCoeffCLM j (T u))) := by
    simpa only [Function.comp_def, hcoeffQ]
      using (littleHolderFourierCoeffCLM (L := L) (k := k + 1) (α := α) j).continuous.continuousAt.tendsto.comp (hT u)
  exact tendsto_nhds_unique hcoeffT (tendsto_const_nhds.mul hcoeffP)

/-- Inverse frequency modulus `|D|⁻¹ : LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α` (`0` at mode `0`). -/
def invAbsDCLM (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    LittleHolder L k α →L[ℝ] LittleHolder L (k + 1) α :=
  (exists_invAbsDOperator L k hα hα₁).choose

theorem littleHolderFourierCoeffCLM_invAbsDCLM {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (u : LittleHolder L k α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (invAbsDCLM L k hα hα₁ u) =
      invAbsDSymbol L j * littleHolderFourierCoeffCLM j u :=
  (exists_invAbsDOperator L k hα hα₁).choose_spec u j

/-! ### Frequency modulus `-|D|` and `axialDerivative` Fourier multiplier -/

/-- The `-|D|` operator `LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α`. -/
def negAbsDCLM (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α :=
  ((exists_frozenOperator L k hα hα₁).choose_spec.2 1 0).choose

theorem littleHolderFourierCoeffCLM_negAbsDCLM {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (u : LittleHolder L (k + 1) α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (negAbsDCLM L k hα hα₁ u) =
      ((- |waveNumber L j| : ℝ) : ℂ) * littleHolderFourierCoeffCLM j u := by
  have h := ((exists_frozenOperator L k hα hα₁).choose_spec.2 1 0).choose_spec.2 u j
  change littleHolderFourierCoeffCLM j
    (((exists_frozenOperator L k hα hα₁).choose_spec.2 1 0).choose u) = _
  simpa only [frozenSymbol, neg_mul, one_mul, zero_mul, Complex.ofReal_zero, mul_zero, add_zero] using h

theorem littleHolderFourierCoeffCLM_axialDerivative {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (u : LittleHolder L (k + 1) α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (axialDerivative u) =
      Complex.I * ((waveNumber L j : ℝ) : ℂ) * littleHolderFourierCoeffCLM j u := by
  obtain ⟨A, _, hA⟩ := (exists_frozenOperator L k hα hα₁).choose_spec.2 0 1
  have hEqFin : ∀ N : ℕ, A (littleHolderCutoff (L := L) (k := k + 1) hα hα₁ N u) =
      axialDerivative (littleHolderCutoff (L := L) (k := k + 1) hα hα₁ N u) := by
    intro N
    rw [littleHolderCutoff_eq_finiteLittleHolder hα hα₁ N u]
    refine eq_of_littleHolderFourierCoeffCLM_eq fun m ↦ ?_
    rw [hA]
    have hAx : axialDerivative (finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le
          (cutoffModes L N) (cutoffCoeff N u)) =
        finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le
          (cutoffModes L N) (fun r ↦ frozenSymbol L 0 1 r * cutoffCoeff N u r) := by
      have hF := finiteLittleHolder_frozenSymbol (k := k) (Fact.out : 0 < L) hα.le hα₁.le 0 1
        (cutoffModes L N) (cutoffCoeff N u)
      simpa only [neg_zero, zero_smul, zero_add, one_smul] using hF.symm
    rw [hAx]
    have hc : ∀ r ∈ cutoffModes L N, cutoffCoeff N u (-r) = conj (cutoffCoeff N u r) :=
      fun r _ ↦ cutoffCoeff_neg N u r
    have hd : ∀ r ∈ cutoffModes L N, frozenSymbol L 0 1 (-r) * cutoffCoeff N u (-r) =
        conj (frozenSymbol L 0 1 r * cutoffCoeff N u r) := by
      intro r hr
      rw [frozenSymbol_neg, cutoffCoeff_neg, map_mul]
    rw [littleHolderFourierCoeffCLM_apply, littleHolderFourierCoeffCLM_apply,
      fourierCoeff_finiteLittleHolder hα.le hα₁.le (cutoffModes L N) (cutoffCoeff N u)
        (fun _ hr ↦ neg_mem_cutoffModes hr) hc m,
      fourierCoeff_finiteLittleHolder hα.le hα₁.le (cutoffModes L N)
        (fun r ↦ frozenSymbol L 0 1 r * cutoffCoeff N u r)
        (fun _ hr ↦ neg_mem_cutoffModes hr) hd m]
    split_ifs <;> simp
  have hLim1 : Tendsto (fun N ↦ A (littleHolderCutoff (L := L) (k := k + 1) hα hα₁ N u))
      atTop (𝓝 (A u)) :=
    A.continuous.continuousAt.tendsto.comp (tendsto_littleHolderCutoff hα hα₁ u)
  have hLim2 : Tendsto (fun N ↦ axialDerivative (littleHolderCutoff (L := L) (k := k + 1) hα hα₁ N u))
      atTop (𝓝 (axialDerivative u)) :=
    axialDerivative.continuous.continuousAt.tendsto.comp (tendsto_littleHolderCutoff hα hα₁ u)
  have hAeq : A u = axialDerivative u :=
    tendsto_nhds_unique hLim1 (hLim2.congr' (Eventually.of_forall fun N ↦ (hEqFin N).symm))
  rw [← hAeq, hA u j]
  simp [frozenSymbol, mul_assoc]

theorem invAbsDCLM_axialDerivative_twice {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (v : LittleHolder L (k + 2) α) :
    invAbsDCLM L k hα hα₁ (axialDerivative (axialDerivative v)) =
      negAbsDCLM L (k + 1) hα hα₁ v := by
  refine eq_of_littleHolderFourierCoeffCLM_eq fun j ↦ ?_
  rw [littleHolderFourierCoeffCLM_invAbsDCLM, littleHolderFourierCoeffCLM_axialDerivative hα hα₁,
    littleHolderFourierCoeffCLM_axialDerivative hα hα₁, littleHolderFourierCoeffCLM_negAbsDCLM]
  by_cases hj : j = 0
  · subst hj; simp [waveNumber, invAbsDSymbol]
  · have hL : (0 : ℝ) < L := Fact.out
    have hω_ne : waveNumber L j ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hj))
        hL.ne'
    rw [invAbsDSymbol, ite_eq_right hj]
    have hsq : ((waveNumber L j : ℂ) * (waveNumber L j : ℂ)) =
        ((|waveNumber L j| * |waveNumber L j| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, ← sq, sq_abs]
    calc
      ((|waveNumber L j|⁻¹ : ℝ) : ℂ) *
          (Complex.I * (waveNumber L j : ℂ) *
            (Complex.I * (waveNumber L j : ℂ) * littleHolderFourierCoeffCLM j v))
          = ((|waveNumber L j|⁻¹ : ℝ) : ℂ) *
              (-( (waveNumber L j : ℂ) * (waveNumber L j : ℂ))) * littleHolderFourierCoeffCLM j v := by
            have : Complex.I * Complex.I = -1 := Complex.I_mul_I
            calc
              _ = ((|waveNumber L j|⁻¹ : ℝ) : ℂ) *
                    ((Complex.I * Complex.I) * ((waveNumber L j : ℂ) * (waveNumber L j : ℂ))) *
                    littleHolderFourierCoeffCLM j v := by ring
              _ = _ := by rw [this]; ring
      _ = -(((|waveNumber L j|⁻¹ : ℝ) : ℂ) * ((|waveNumber L j| * |waveNumber L j| : ℝ) : ℂ)) *
            littleHolderFourierCoeffCLM j v := by
            rw [hsq]; ring
      _ = ((-|waveNumber L j| : ℝ) : ℂ) * littleHolderFourierCoeffCLM j v := by
            congr 1; push_cast; field_simp [abs_ne_zero.mpr hω_ne]

theorem negAbsDCLM_invAbsDCLM_eq_sub_mean {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (u : LittleHolder L k α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (negAbsDCLM L k hα hα₁ (invAbsDCLM L k hα hα₁ u)) =
      if j = 0 then 0 else -littleHolderFourierCoeffCLM j u := by
  rw [littleHolderFourierCoeffCLM_negAbsDCLM, littleHolderFourierCoeffCLM_invAbsDCLM]
  by_cases hj : j = 0
  · subst hj; simp [invAbsDSymbol, waveNumber]
  · have hL : (0 : ℝ) < L := Fact.out
    have hω_ne : waveNumber L j ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hj))
        hL.ne'
    have hNegMul : ((-|waveNumber L j| : ℝ) : ℂ) * ((|waveNumber L j|⁻¹ : ℝ) : ℂ) = -1 := by
      push_cast
      field_simp [abs_ne_zero.mpr hω_ne]
    rw [ite_eq_right hj, invAbsDSymbol, ite_eq_right hj, ← mul_assoc, hNegMul, neg_one_mul]

/-! ### Rapid Fourier decay and `[negAbsDCLM, χ]` commutator -/

private theorem smooth_fourierCoeff_decay {L : ℝ} [Fact (0 < L)] (r : ℕ)
    {χ : AddCircle L → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L χ)) :
    ∃ C ≥ 0, ∀ m : ℤ, (1 + |(m : ℝ)|) ^ r *
      ‖fourierCoeff (fun y : AddCircle L ↦ (χ y : ℂ)) m‖ ≤ C := by
  have hL : (0 : ℝ) < L := Fact.out
  let α₀ : ℝ := 1 / 2
  have hα₀ : 0 ≤ α₀ := by norm_num
  have hα₁ : α₀ ≤ 1 := by norm_num
  let H : HolderProfile L r α₀ := HolderProfile.ofContDiffSucc hL hα₀ hα₁ (hχ.of_le (by simp))
  let χ_lh : LittleHolder L r α₀ := ⟨H, subset_closure (hχ : H ∈ smoothHolderProfiles L r α₀)⟩
  obtain ⟨F, hF, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder r hα₀ hα₁
  let q : ℝ := (2 : ℝ) ^ (-α₀)
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let S_geom : ℝ := ∑' n : ℕ, q ^ n
  have hS_geom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq₀ hq₁
  let B₀ : ℝ := (1 + 2 * L) ^ r * F * ‖χ_lh‖ * S_geom
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hF.le) (norm_nonneg _))
    (tsum_nonneg fun _ ↦ pow_nonneg hq₀ _)
  refine ⟨B₀, hB₀, fun m ↦ ?_⟩
  let χℂ : C(AddCircle L, ℂ) := complexProfile (continuousLittleProfile χ_lh)
  have hχ_eq : (fun y : AddCircle L ↦ (χ y : ℂ)) = ⇑χℂ := rfl
  rw [hχ_eq]
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt |(m : ℝ) / L| (by norm_num : (1 : ℝ) < 2)
  have hSum : fourierCoeff χℂ m =
      ∑ n ∈ Finset.range (J + 1), (block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m := by
    have h1 := tsum_block_mul ((m : ℝ) / L) (fourierCoeff χℂ m)
    have hzero : ∀ n ∉ Finset.range (J + 1),
        (block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m = 0 := by
      intro n hn
      have hJn : J < n :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self J) (not_lt.mp fun h ↦ hn (Finset.mem_range.mpr h))
      rw [block_eq_zero_of_lt_index hJ.le hJn, Complex.ofReal_zero, zero_mul]
    exact (tsum_eq_sum hzero).symm.trans h1 |>.symm
  have hterm : ∀ n : ℕ, (1 + |(m : ℝ)|) ^ r * ‖(block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m‖ ≤
      (1 + 2 * L) ^ r * F * ‖χ_lh‖ * q ^ n := by
    intro n
    by_cases hbn : block n ((m : ℝ) / L) = 0
    · simp only [hbn, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hF.le) (norm_nonneg _)) (pow_nonneg hq₀ _)
    · have hm_lt : |(m : ℝ) / L| < 2 * (2 : ℝ) ^ n := by
        by_contra hge; push Not at hge
        exact hbn (block_eq_zero_of_le_abs hge)
      have hm_le : |(m : ℝ)| ≤ 2 * L * (2 : ℝ) ^ n := by
        rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL] at hm_lt
        nlinarith [hm_lt]
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h1m : 1 + |(m : ℝ)| ≤ (1 + 2 * L) * (2 : ℝ) ^ n := by nlinarith
      have hrpow : (1 + |(m : ℝ)|) ^ r ≤ (1 + 2 * L) ^ r * ((2 : ℝ) ^ n) ^ r := by
        calc
          (1 + |(m : ℝ)|) ^ r ≤ ((1 + 2 * L) * (2 : ℝ) ^ n) ^ r :=
            pow_le_pow_left₀ (by positivity) h1m r
          _ = (1 + 2 * L) ^ r * ((2 : ℝ) ^ n) ^ r := mul_pow _ _ _
      have hfc : ‖(block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m‖ ≤
          ‖periodicDyadicBlockContinuous n χℂ‖ := by
        rw [← fourierCoeff_periodicDyadicBlock n χℂ.continuous m]
        exact bounded_fourierCoeff (periodicDyadicBlockContinuous n χℂ) m
      have hsc : ((2 : ℝ) ^ n) ^ ((r : ℝ) + α₀) * ‖periodicDyadicBlockContinuous n χℂ‖ ≤
          F * ‖χ_lh‖ := by
        simpa only [scaledPeriodicBlockNorm] using hforward L χ_lh n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hpow_mul : ((2 : ℝ) ^ n) ^ (r : ℝ) * ((2 : ℝ) ^ n) ^ (-((r : ℝ) + α₀)) = q ^ n := by
        rw [← Real.rpow_add h2pos]
        simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc
        (1 + |(m : ℝ)|) ^ r * ‖(block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m‖
            ≤ ((1 + 2 * L) ^ r * ((2 : ℝ) ^ n) ^ (r : ℝ)) *
                ‖periodicDyadicBlockContinuous n χℂ‖ := by
              rw [Real.rpow_natCast]
              exact mul_le_mul hrpow hfc (norm_nonneg _) (by positivity)
        _ ≤ ((1 + 2 * L) ^ r * ((2 : ℝ) ^ n) ^ (r : ℝ)) *
              (F * ‖χ_lh‖ * ((2 : ℝ) ^ n) ^ (-((r : ℝ) + α₀))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv : ((2 : ℝ) ^ n) ^ (-((r : ℝ) + α₀)) =
                (((2 : ℝ) ^ n) ^ ((r : ℝ) + α₀))⁻¹ := Real.rpow_neg h2pos.le _
            rw [hinv, ← div_eq_mul_inv]
            exact (le_div_iff₀ (Real.rpow_pos_of_pos h2pos _)).mpr
              (by simpa only [mul_comm] using hsc)
        _ = (1 + 2 * L) ^ r * F * ‖χ_lh‖ *
              (((2 : ℝ) ^ n) ^ (r : ℝ) * ((2 : ℝ) ^ n) ^ (-((r : ℝ) + α₀))) := by ring
        _ = (1 + 2 * L) ^ r * F * ‖χ_lh‖ * q ^ n := by rw [hpow_mul]
  calc
    (1 + |(m : ℝ)|) ^ r * ‖fourierCoeff χℂ m‖
        ≤ (1 + |(m : ℝ)|) ^ r * ∑ n ∈ Finset.range (J + 1),
            ‖(block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m‖ := by
          nth_rw 1 [hSum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ n ∈ Finset.range (J + 1),
          (1 + |(m : ℝ)|) ^ r * ‖(block n ((m : ℝ) / L) : ℂ) * fourierCoeff χℂ m‖ :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ Finset.range (J + 1), (1 + 2 * L) ^ r * F * ‖χ_lh‖ * q ^ n :=
          Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 + 2 * L) ^ r * F * ‖χ_lh‖ * ∑ n ∈ Finset.range (J + 1), q ^ n :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + 2 * L) ^ r * F * ‖χ_lh‖ * S_geom := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Summable.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hq₀ _) hS_geom

private theorem fourierCoeff_mul_of_summable {L : ℝ} [Fact (0 < L)]
    (f g : C(AddCircle L, ℂ)) (hf : Summable (fourierCoeff f)) (j : ℤ) :
    fourierCoeff (f * g) j = ∑' m : ℤ, fourierCoeff f m * fourierCoeff g (j - m) := by
  let M : C(AddCircle L, ℂ) →L[ℂ] C(AddCircle L, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ h * g
        map_add' := fun h₁ h₂ ↦ by ext x; exact add_mul (h₁ x) (h₂ x) (g x)
        map_smul' := fun c h ↦ by ext x; exact smul_mul_assoc c (h x) (g x) }
      ‖g‖
      (fun h ↦ by
        refine (ContinuousMap.norm_le_of_nonempty (M := ‖g‖ * ‖h‖) _).mpr fun x ↦ ?_
        calc
          ‖(h * g) x‖ = ‖h x‖ * ‖g x‖ := norm_mul _ _
          _ ≤ ‖h‖ * ‖g‖ := mul_le_mul (h.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
          _ = ‖g‖ * ‖h‖ := mul_comm _ _)
  have hFour : HasSum (fun m : ℤ ↦ fourierCoeff f m • fourier m) f :=
    hasSum_fourier_series_of_summable hf
  have hMul : HasSum (fun m : ℤ ↦ (fourierCoeff f m • fourier m) * g) (f * g) :=
    M.hasSum hFour
  change (fourierCoeffCLM L j) (f * g) = _
  rw [← ((fourierCoeffCLM L j).hasSum hMul).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  let hm : C(AddCircle L, ℂ) := (fourierCoeff f m • fourier m) * g
  have hFun : (⇑hm) = fun x : AddCircle L ↦ fourierCoeff f m * (fourier m x * g x) :=
    funext fun x ↦ by simp [hm, smul_eq_mul]
  change fourierCoeff hm j = fourierCoeff f m * fourierCoeff g (j - m)
  rw [hFun, fourierCoeff.const_mul]
  congr 1
  simp only [fourierCoeff, smul_eq_mul, ← mul_assoc]
  congr 1
  ext x
  congr 1
  rw [← fourier_add, show (-j + m : ℤ) = -(j - m) by ring]

private theorem commutator_bracket_vanish {j m : ℤ} (hm : |m| < |j - m|) :
    -(|(j : ℝ)|) + |(j - m : ℝ)| + (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0) = 0 := by
  have hcases : (0 < j - m ∧ 0 < j) ∨ (j - m < 0 ∧ j < 0) := by
    rcases lt_trichotomy (j - m) 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy m 0 with h2 | h2 | h2 <;>
      simp_all [abs_of_pos, abs_of_neg, abs_of_nonneg] <;>
      omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast h2.le
    have hjm0 : (0 : ℝ) ≤ j - m := by exact_mod_cast h1.le
    rw [ite_eq_left h1, abs_of_nonneg hj0, abs_of_nonneg hjm0]
    ring
  · have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast h2.le
    have hjm0 : (j - m : ℝ) ≤ 0 := by exact_mod_cast h1.le
    have hnot : ¬(0 < j - m) := not_lt.mpr h1.le
    rw [ite_eq_right hnot, ite_eq_left h1, abs_of_nonpos hj0, abs_of_nonpos hjm0]
    ring

private theorem summable_inv_one_add_abs_sq :
    Summable (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ (2 : ℕ))⁻¹) := by
  have hNat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ (2 : ℕ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective Nat.succ_injective)
    simp only [Function.comp_apply, Nat.cast_succ, add_comm (1 : ℝ) (n : ℝ), Real.rpow_two]
    exact le_rfl
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hNat.congr fun n : ℕ ↦ ?_, hNat.congr fun n : ℕ ↦ ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- Commutator estimate `[negAbsDCLM, χ]` for smooth periodic cutoffs `χ`. -/
theorem commutator_negAbsD_mul_le (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (χ : LittleHolder L (k + 1) α)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L χ.val.val)) :
    ∃ C ≥ 0, ∀ v : LittleHolder L (k + 1) α,
      ‖negAbsDCLM L k hα hα₁ (littleHolderMul hα.le hα₁.le χ v) -
        littleHolderMul hα.le hα₁.le (lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le χ)
          (negAbsDCLM L k hα hα₁ v)‖ ≤
        C * ‖lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le v‖ := by
  have hL : (0 : ℝ) < L := Fact.out
  let χ₀ := lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le χ
  let χ' := axialDerivative χ
  obtain ⟨Dχ, hDχ, hDec⟩ := smooth_fourierCoeff_decay (k + 6) hχ
  have hDec_norm : ∀ m : ℤ,
      ‖littleHolderFourierCoeffCLM m χ₀‖ ≤ Dχ * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ := fun m ↦ by
    have h1 := hDec m
    change (1 + |(m : ℝ)|) ^ (k + 6) * ‖littleHolderFourierCoeffCLM m χ₀‖ ≤ Dχ at h1
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀' (by positivity)).mpr h1
  have hInv_le : ∀ (r : ℕ) (m : ℤ),
      ((1 + |(m : ℝ)|) ^ r)⁻¹ ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ → True := fun _ _ _ ↦ trivial
  have hSum_χ : Summable (fun m : ℤ ↦ ‖littleHolderFourierCoeffCLM m χ₀‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_inv_one_add_abs_sq.mul_left Dχ)
    refine (hDec_norm m).trans (mul_le_mul_of_nonneg_left ?_ hDχ)
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) (by omega)
  have hSum_χ' : Summable (fun m : ℤ ↦ ‖littleHolderFourierCoeffCLM m χ'‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_inv_one_add_abs_sq.mul_left (Dχ * (2 * Real.pi / L)))
    have hAx : littleHolderFourierCoeffCLM m χ' =
        Complex.I * ((waveNumber L m : ℝ) : ℂ) * littleHolderFourierCoeffCLM m χ :=
      littleHolderFourierCoeffCLM_axialDerivative hα hα₁ χ m
    have hχ_eq : littleHolderFourierCoeffCLM m χ = littleHolderFourierCoeffCLM m χ₀ := rfl
    rw [hAx, hχ_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hω : |waveNumber L m| ≤ (2 * Real.pi / L) * (1 + |(m : ℝ)|) := by
      rw [waveNumber, mul_div_assoc, abs_mul, abs_div,
        abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hL]
      calc
        2 * Real.pi * (|(m : ℝ)| / L) = (2 * Real.pi / L) * |(m : ℝ)| := by ring
        _ ≤ (2 * Real.pi / L) * (1 + |(m : ℝ)|) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by positivity) hL.le)
    have hdec' := hDec_norm m
    have hpow : (1 + |(m : ℝ)|) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
      have hpos : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc
        1 + |(m : ℝ)| ≤ (1 + |(m : ℝ)|) ^ (k + 4) :=
          le_self_pow₀ (by linarith [abs_nonneg (m : ℝ)]) (by omega)
        _ = ((1 + |(m : ℝ)|) ^ 2)⁻¹ * (1 + |(m : ℝ)|) ^ (k + 6) := by
          have : (1 + |(m : ℝ)|) ^ (k + 6) = (1 + |(m : ℝ)|) ^ 2 * (1 + |(m : ℝ)|) ^ (k + 4) := by ring
          rw [this]; field_simp [hpos.ne']
    calc
      |waveNumber L m| * ‖littleHolderFourierCoeffCLM m χ₀‖
          ≤ ((2 * Real.pi / L) * (1 + |(m : ℝ)|)) * (Dχ * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹) :=
            mul_le_mul hω hdec' (norm_nonneg _) (by positivity)
      _ = Dχ * (2 * Real.pi / L) * ((1 + |(m : ℝ)|) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹) := by ring
      _ ≤ Dχ * (2 * Real.pi / L) * ((1 + |(m : ℝ)|) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  let S₂ : ℝ := ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ (2 : ℕ))⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  let C_coef : ℝ := (6 * Real.pi / L) * (2 : ℝ) ^ (k + 3) * Dχ
  have hC_coef : 0 ≤ C_coef := by positivity
  obtain ⟨R_rev, hR_rev, hreverse⟩ := exists_holder_of_scaled_periodic_blocks k hα hα₁
  let M_block : ℝ := max ((periodicBlockModes L 0).card : ℝ) ((2 / L) ^ ((k : ℝ) + α))
  have hM_block : 0 ≤ M_block := by positivity
  let H_op := hilbertCLM L k hα hα₁
  let C_hilb : ℝ := ‖littleHolderMul (L := L) (k := k) hα.le hα₁.le‖ * ‖χ'‖ * ‖H_op‖
  let C_tot : ℝ := C_hilb + R_rev * (M_block * (C_coef * S₂ * S₂))
  refine ⟨C_tot, by positivity, fun v ↦ ?_⟩
  let v₀ := lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le v
  let A_comm := negAbsDCLM L k hα hα₁ (littleHolderMul hα.le hα₁.le χ v) -
    littleHolderMul hα.le hα₁.le χ₀ (negAbsDCLM L k hα hα₁ v)
  let R := A_comm + littleHolderMul hα.le hα₁.le χ' (H_op v₀)
  have hTri : ‖A_comm‖ ≤ ‖littleHolderMul hα.le hα₁.le χ' (H_op v₀)‖ + ‖R‖ := by
    have heq : A_comm = R - littleHolderMul hα.le hα₁.le χ' (H_op v₀) := by
      dsimp [R]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hHilb_bd : ‖littleHolderMul hα.le hα₁.le χ' (H_op v₀)‖ ≤ C_hilb * ‖v₀‖ := by
    calc
      ‖littleHolderMul hα.le hα₁.le χ' (H_op v₀)‖
          ≤ ‖littleHolderMul (L := L) (k := k) hα.le hα₁.le χ'‖ * ‖H_op v₀‖ :=
            (littleHolderMul (L := L) (k := k) hα.le hα₁.le χ').le_opNorm (H_op v₀)
      _ ≤ (‖littleHolderMul (L := L) (k := k) hα.le hα₁.le‖ * ‖χ'‖) * (‖H_op‖ * ‖v₀‖) := by
            have h1 := (littleHolderMul (L := L) (k := k) (α := α) hα.le hα₁.le).le_opNorm χ'
            have h2 := H_op.le_opNorm v₀
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C_hilb * ‖v₀‖ := by dsimp [C_hilb]; ring
  have hR_coeff_bd : ∀ j : ℤ,
      (1 + |(j : ℝ)|) ^ (k + 3) * ‖littleHolderFourierCoeffCLM j R‖ ≤ C_coef * S₂ * ‖v₀‖ := by
    intro j
    let χℂ := complexProfile (continuousLittleProfile χ₀)
    let χ'ℂ := complexProfile (continuousLittleProfile χ')
    let vℂ := complexProfile (continuousLittleProfile v₀)
    let nvℂ := complexProfile (continuousLittleProfile (negAbsDCLM L k hα hα₁ v))
    let hvℂ := complexProfile (continuousLittleProfile (H_op v₀))
    have hC1 : littleHolderFourierCoeffCLM j (negAbsDCLM L k hα hα₁ (littleHolderMul hα.le hα₁.le χ v)) =
        ((- |waveNumber L j| : ℝ) : ℂ) * ∑' m : ℤ, fourierCoeff χℂ m * fourierCoeff vℂ (j - m) := by
      rw [littleHolderFourierCoeffCLM_negAbsDCLM]
      congr 1
      have hProd : (fun y : AddCircle L ↦ ((littleHolderMul hα.le hα₁.le χ v y : ℝ) : ℂ)) =
          ⇑(χℂ * vℂ) :=
        funext fun y ↦ by
          change ((χ y * v y : ℝ) : ℂ) = (χ₀ y : ℂ) * (v₀ y : ℂ)
          exact Complex.ofReal_mul _ _
      rw [littleHolderFourierCoeffCLM_apply]
      change fourierCoeff (fun y : AddCircle L ↦ ((littleHolderMul hα.le hα₁.le χ v y : ℝ) : ℂ)) j = _
      rw [hProd]
      exact fourierCoeff_mul_of_summable χℂ vℂ (Summable.of_norm hSum_χ) j
    have hC2 : littleHolderFourierCoeffCLM j (littleHolderMul hα.le hα₁.le χ₀ (negAbsDCLM L k hα hα₁ v)) =
        ∑' m : ℤ, fourierCoeff χℂ m * ((- |waveNumber L (j - m)| : ℝ) : ℂ) * fourierCoeff vℂ (j - m) := by
      have hProd : (fun y : AddCircle L ↦
            ((littleHolderMul hα.le hα₁.le χ₀ (negAbsDCLM L k hα hα₁ v) y : ℝ) : ℂ)) =
          ⇑(χℂ * nvℂ) :=
        funext fun y ↦ by
          change ((χ₀ y * negAbsDCLM L k hα hα₁ v y : ℝ) : ℂ) =
            (χ₀ y : ℂ) * (negAbsDCLM L k hα hα₁ v y : ℂ)
          exact Complex.ofReal_mul _ _
      rw [littleHolderFourierCoeffCLM_apply]
      change fourierCoeff (fun y : AddCircle L ↦
        ((littleHolderMul hα.le hα₁.le χ₀ (negAbsDCLM L k hα hα₁ v) y : ℝ) : ℂ)) j = _
      rw [hProd, fourierCoeff_mul_of_summable χℂ nvℂ (Summable.of_norm hSum_χ) j]
      refine tsum_congr fun m ↦ ?_
      change fourierCoeff χℂ m * littleHolderFourierCoeffCLM (j - m) (negAbsDCLM L k hα hα₁ v) = _
      rw [littleHolderFourierCoeffCLM_negAbsDCLM]
      have hveq : littleHolderFourierCoeffCLM (j - m) v = fourierCoeff vℂ (j - m) := rfl
      rw [hveq]; ring
    have hC3 : littleHolderFourierCoeffCLM j (littleHolderMul hα.le hα₁.le χ' (H_op v₀)) =
        ∑' m : ℤ, (Complex.I * ((waveNumber L m : ℝ) : ℂ) * fourierCoeff χℂ m) *
          (hilbertSymbol (j - m) * fourierCoeff vℂ (j - m)) := by
      have hProd : (fun y : AddCircle L ↦ ((littleHolderMul hα.le hα₁.le χ' (H_op v₀) y : ℝ) : ℂ)) =
          ⇑(χ'ℂ * hvℂ) :=
        funext fun y ↦ by
          change ((χ' y * H_op v₀ y : ℝ) : ℂ) = (χ' y : ℂ) * (H_op v₀ y : ℂ)
          exact Complex.ofReal_mul _ _
      rw [littleHolderFourierCoeffCLM_apply]
      change fourierCoeff (fun y : AddCircle L ↦
        ((littleHolderMul hα.le hα₁.le χ' (H_op v₀) y : ℝ) : ℂ)) j = _
      rw [hProd, fourierCoeff_mul_of_summable χ'ℂ hvℂ (Summable.of_norm hSum_χ') j]
      refine tsum_congr fun m ↦ ?_
      have h1 : fourierCoeff χ'ℂ m = Complex.I * ((waveNumber L m : ℝ) : ℂ) * fourierCoeff χℂ m :=
        littleHolderFourierCoeffCLM_axialDerivative hα hα₁ χ m
      have h2 : fourierCoeff hvℂ (j - m) = hilbertSymbol (j - m) * fourierCoeff vℂ (j - m) :=
        littleHolderFourierCoeffCLM_hilbertCLM hα hα₁ v₀ (j - m)
      rw [h1, h2]
    have hSum1 : Summable (fun m : ℤ ↦ ((- |waveNumber L j| : ℝ) : ℂ) *
        (fourierCoeff χℂ m * fourierCoeff vℂ (j - m))) := by
      refine Summable.mul_left _ (Summable.of_norm ?_)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hSum_χ.mul_right ‖vℂ‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bounded_fourierCoeff vℂ (j - m)) (norm_nonneg _)
    have hSum2 : Summable (fun m : ℤ ↦
        fourierCoeff χℂ m * ((- |waveNumber L (j - m)| : ℝ) : ℂ) * fourierCoeff vℂ (j - m)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (summable_inv_one_add_abs_sq.mul_left ((2 * Real.pi / L) * (Dχ * ‖vℂ‖) + (2 * Real.pi / L) * |(j : ℝ)| * Dχ * ‖vℂ‖)))
      -- Better: since |j - m| ≤ |j| + |m|, bound by (2π/L) * (|j| + 1 + |m|) * ‖χ̂ m‖ * ‖vℂ‖!
      have hbd := bounded_fourierCoeff vℂ (j - m)
      have hω : |waveNumber L (j - m)| ≤ (2 * Real.pi / L) * (|(j : ℝ)| + (1 + |(m : ℝ)|)) := by
        rw [waveNumber, mul_div_assoc, abs_mul, abs_div,
          abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hL,
          show 2 * Real.pi * (|((j - m : ℤ) : ℝ)| / L) = (2 * Real.pi / L) * |((j - m : ℤ) : ℝ)| by ring]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hL.le)
        have : |(j - m : ℝ)| ≤ |(j : ℝ)| + |(m : ℝ)| := abs_sub _ _
        push_cast; linarith
      have h1 : (|(j : ℝ)| + (1 + |(m : ℝ)|)) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ ≤
          (|(j : ℝ)| + 1) * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
        have hp1 : ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) (by omega)
        have hp2 : (1 + |(m : ℝ)|) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
          have hpos : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc
            1 + |(m : ℝ)| ≤ (1 + |(m : ℝ)|) ^ (k + 4) :=
              le_self_pow₀ (by linarith [abs_nonneg (m : ℝ)]) (by omega)
            _ = ((1 + |(m : ℝ)|) ^ 2)⁻¹ * (1 + |(m : ℝ)|) ^ (k + 6) := by
              have : (1 + |(m : ℝ)|) ^ (k + 6) = (1 + |(m : ℝ)|) ^ 2 * (1 + |(m : ℝ)|) ^ (k + 4) := by ring
              rw [this]; field_simp [hpos.ne']
        nlinarith [abs_nonneg (j : ℝ), hp1, hp2]
      calc
        ‖fourierCoeff χℂ m * ((- |waveNumber L (j - m)| : ℝ) : ℂ) * fourierCoeff vℂ (j - m)‖
            = ‖fourierCoeff χℂ m‖ * |waveNumber L (j - m)| * ‖fourierCoeff vℂ (j - m)‖ := by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_abs]
        _ ≤ (Dχ * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹) *
              ((2 * Real.pi / L) * (|(j : ℝ)| + (1 + |(m : ℝ)|))) * ‖vℂ‖ := by
              exact mul_le_mul (mul_le_mul (hDec_norm m) hω (abs_nonneg _) (mul_nonneg hDχ (by positivity)))
                hbd (norm_nonneg _) (by positivity)
        _ ≤ (2 * Real.pi / L) * (|(j : ℝ)| + 1) * Dχ * ‖vℂ‖ * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
              have : 0 ≤ (2 * Real.pi / L) * Dχ * ‖vℂ‖ := by positivity
              nlinarith [h1]
        _ ≤ ((2 * Real.pi / L) * (Dχ * ‖vℂ‖) + (2 * Real.pi / L) * |(j : ℝ)| * Dχ * ‖vℂ‖) *
              ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
              apply le_of_eq; ring
    have hSum3 : Summable (fun m : ℤ ↦
        (Complex.I * ((waveNumber L m : ℝ) : ℂ) * fourierCoeff χℂ m) *
          (hilbertSymbol (j - m) * fourierCoeff vℂ (j - m))) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hSum_χ'.mul_right ‖vℂ‖))
      rw [norm_mul]
      have h1 : ‖Complex.I * ((waveNumber L m : ℝ) : ℂ) * fourierCoeff χℂ m‖ =
          ‖littleHolderFourierCoeffCLM m χ'‖ := by
        have hAx : littleHolderFourierCoeffCLM m χ' =
            Complex.I * ((waveNumber L m : ℝ) : ℂ) * fourierCoeff χℂ m :=
          littleHolderFourierCoeffCLM_axialDerivative hα hα₁ χ m
        rw [hAx]
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_hilbertSymbol_le _)).trans (bounded_fourierCoeff vℂ (j - m)))
        (norm_nonneg _)
    have hCoeffR : littleHolderFourierCoeffCLM j R = ∑' m : ℤ,
        ((2 * Real.pi / L * (-(|(j : ℝ)|) + |(j - m : ℝ)| +
          (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)) : ℝ) : ℂ) *
          (fourierCoeff χℂ m * fourierCoeff vℂ (j - m)) := by
      have hR_eq : littleHolderFourierCoeffCLM j R =
          littleHolderFourierCoeffCLM j (negAbsDCLM L k hα hα₁ (littleHolderMul hα.le hα₁.le χ v)) -
          littleHolderFourierCoeffCLM j (littleHolderMul hα.le hα₁.le χ₀ (negAbsDCLM L k hα hα₁ v)) +
          littleHolderFourierCoeffCLM j (littleHolderMul hα.le hα₁.le χ' (H_op v₀)) := by
        simp only [R, A_comm, map_add, map_sub]
      rw [hR_eq, hC1, hC2, hC3, ← tsum_mul_left, ← hSum1.tsum_sub hSum2,
        ← (hSum1.sub hSum2).tsum_add hSum3]
      refine tsum_congr fun m ↦ ?_
      have hω_j : |waveNumber L j| = 2 * Real.pi / L * |(j : ℝ)| := by
        rw [waveNumber, mul_div_assoc, abs_mul, abs_div,
          abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hL]; ring
      have hω_jm : |waveNumber L (j - m)| = 2 * Real.pi / L * |(j - m : ℝ)| := by
        rw [waveNumber, mul_div_assoc, abs_mul, abs_div,
          abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hL, Int.cast_sub]; ring
      have hω_m : waveNumber L m = 2 * Real.pi / L * (m : ℝ) := by
        rw [waveNumber]; ring
      have hHilb : hilbertSymbol (j - m) =
          -Complex.I * ((if 0 < j - m then (1 : ℝ) else if j - m < 0 then -1 else 0 : ℝ) : ℂ) := by
        unfold hilbertSymbol
        split_ifs <;> simp
      have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
      rw [hω_j, hω_jm, hω_m, hHilb]
      split_ifs <;> push_cast
      · linear_combination (fourierCoeff χℂ m * fourierCoeff vℂ (j - m)) *
          (2 * Real.pi / L * (m : ℂ)) * hI
      · linear_combination -(fourierCoeff χℂ m * fourierCoeff vℂ (j - m)) *
          (2 * Real.pi / L * (m : ℂ)) * hI
      · ring
    have hvℂ_norm : ‖vℂ‖ ≤ ‖v₀‖ := by
      refine (ContinuousMap.norm_le_of_nonempty (M := ‖v₀‖) _).mpr fun y ↦ ?_
      refine Quotient.inductionOn y fun z ↦ ?_
      change ‖(v₀ (z : AddCircle L) : ℂ)‖ ≤ ‖v₀‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_circleJet_le_norm v₀.val (Nat.zero_le k) z
    have hTerm : ∀ m : ℤ,
        (1 + |(j : ℝ)|) ^ (k + 3) *
          ‖((2 * Real.pi / L * (-(|(j : ℝ)|) + |(j - m : ℝ)| +
            (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)) : ℝ) : ℂ) *
            (fourierCoeff χℂ m * fourierCoeff vℂ (j - m))‖ ≤
        C_coef * ‖v₀‖ * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
      intro m
      by_cases hm : |m| < |j - m|
      · rw [commutator_bracket_vanish hm, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
        positivity
      · push Not at hm
        have hj_le : |(j : ℝ)| ≤ 2 * |(m : ℝ)| := by
          have htriZ : |j| ≤ |j - m| + |m| := by simpa using abs_add_le (j - m) m
          have : |j| ≤ 2 * |m| := by linarith
          exact_mod_cast this
        have h1j : 1 + |(j : ℝ)| ≤ 2 * (1 + |(m : ℝ)|) := by linarith
        have hrpow : (1 + |(j : ℝ)|) ^ (k + 3) ≤ (2 : ℝ) ^ (k + 3) * (1 + |(m : ℝ)|) ^ (k + 3) := by
          calc
            (1 + |(j : ℝ)|) ^ (k + 3) ≤ (2 * (1 + |(m : ℝ)|)) ^ (k + 3) :=
              pow_le_pow_left₀ (by positivity) h1j _
            _ = _ := mul_pow _ _ _
        have hbr : |2 * Real.pi / L * (-(|(j : ℝ)|) + |(j - m : ℝ)| +
            (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0))| ≤
            (6 * Real.pi / L) * (1 + |(m : ℝ)|) := by
          rw [abs_mul, abs_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) hL)]
          have hsgn : |if 0 < j - m then (1 : ℝ) else if j - m < 0 then -1 else 0| ≤ 1 := by
            split_ifs <;> norm_num
          have hjm_le : |(j - m : ℝ)| ≤ |(m : ℝ)| := by exact_mod_cast hm
          have htri : abs (-(|(j : ℝ)|) + |(j - m : ℝ)|) ≤ |(m : ℝ)| := by
            have := abs_abs_sub_abs_le_abs_sub (j : ℝ) (j - m : ℝ)
            simpa only [sub_sub_cancel, abs_sub_comm |(j : ℝ)|, neg_add_eq_sub] using this
          have htight : |-(|(j : ℝ)|) + |(j - m : ℝ)| +
              (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)| ≤ 3 * (1 + |(m : ℝ)|) := by
            have hm_mul : |(m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)| ≤ |(m : ℝ)| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hsgn
            calc
              _ ≤ abs (-(|(j : ℝ)|) + |(j - m : ℝ)|) +
                    |(m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)| := abs_add_le _ _
              _ ≤ |(m : ℝ)| + |(m : ℝ)| := add_le_add htri hm_mul
              _ ≤ 3 * (1 + |(m : ℝ)|) := by linarith [abs_nonneg (m : ℝ)]
          exact (mul_le_mul_of_nonneg_left htight (div_nonneg (by positivity) hL.le)).trans_eq (by ring)
        have hv_fc : ‖fourierCoeff vℂ (j - m)‖ ≤ ‖v₀‖ := (bounded_fourierCoeff vℂ _).trans hvℂ_norm
        have h1m_pow : (1 + |(m : ℝ)|) ^ (k + 3) * (1 + |(m : ℝ)|) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹ =
            ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
          have hpos : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
          have heq : (1 + |(m : ℝ)|) ^ (k + 6) =
              (1 + |(m : ℝ)|) ^ (k + 3) * (1 + |(m : ℝ)|) * (1 + |(m : ℝ)|) ^ 2 := by ring
          rw [heq]; field_simp [hpos.ne']
        rw [norm_mul, norm_mul, Complex.norm_real]
        calc
          (1 + |(j : ℝ)|) ^ (k + 3) *
              (|2 * Real.pi / L * (-(|(j : ℝ)|) + |(j - m : ℝ)| +
                (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0))| *
                (‖fourierCoeff χℂ m‖ * ‖fourierCoeff vℂ (j - m)‖))
              ≤ ((2 : ℝ) ^ (k + 3) * (1 + |(m : ℝ)|) ^ (k + 3)) *
                  (((6 * Real.pi / L) * (1 + |(m : ℝ)|)) *
                    ((Dχ * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹) * ‖v₀‖)) := by
                  gcongr
                  exact hDec_norm m
          _ = C_coef * ‖v₀‖ *
                ((1 + |(m : ℝ)|) ^ (k + 3) * (1 + |(m : ℝ)|) * ((1 + |(m : ℝ)|) ^ (k + 6))⁻¹) := by
                  dsimp [C_coef]; ring
          _ = C_coef * ‖v₀‖ * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by rw [h1m_pow]
    let term_m : ℤ → ℂ := fun m ↦
      ((2 * Real.pi / L * (-(|(j : ℝ)|) + |(j - m : ℝ)| +
        (m : ℝ) * (if 0 < j - m then 1 else if j - m < 0 then -1 else 0)) : ℝ) : ℂ) *
        (fourierCoeff χℂ m * fourierCoeff vℂ (j - m))
    have hSumR : Summable (fun m : ℤ ↦ ‖term_m m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_inv_one_add_abs_sq.mul_left (C_coef * ‖v₀‖))
      have h1 := hTerm m
      have hge1 : 1 ≤ (1 + |(j : ℝ)|) ^ (k + 3) := one_le_pow₀ (by linarith [abs_nonneg (j : ℝ)])
      exact (le_mul_of_one_le_left (norm_nonneg _) hge1).trans h1
    rw [hCoeffR]
    change (1 + |(j : ℝ)|) ^ (k + 3) * ‖∑' m : ℤ, term_m m‖ ≤ _
    calc
      (1 + |(j : ℝ)|) ^ (k + 3) * ‖∑' m : ℤ, term_m m‖
          ≤ (1 + |(j : ℝ)|) ^ (k + 3) * ∑' m : ℤ, ‖term_m m‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hSumR) (by positivity)
      _ = ∑' m : ℤ, (1 + |(j : ℝ)|) ^ (k + 3) * ‖term_m m‖ := by rw [← tsum_mul_left]
      _ ≤ ∑' m : ℤ, C_coef * ‖v₀‖ * ((1 + |(m : ℝ)|) ^ 2)⁻¹ :=
            (hSumR.mul_left _).tsum_le_tsum hTerm (summable_inv_one_add_abs_sq.mul_left _)
      _ = C_coef * S₂ * ‖v₀‖ := by rw [tsum_mul_left]; dsimp [S₂]; ring
  let Rℂ := complexProfile (continuousLittleProfile R)
  have hBlocks (n : ℕ) : scaledPeriodicBlockNorm k α (continuousLittleProfile R) n ≤
      M_block * (C_coef * S₂ * S₂) * ‖v₀‖ := by
    rw [scaledPeriodicBlockNorm, periodicDyadicBlockContinuous_eq_trigPolynomial]
    have hModeBd : ∀ j : ℤ, ‖fourierCoeff Rℂ j‖ ≤
        C_coef * S₂ * ‖v₀‖ * ((1 + |(j : ℝ)|) ^ (k + 3))⁻¹ := fun j ↦ by
      have h1 : (1 + |(j : ℝ)|) ^ (k + 3) * ‖fourierCoeff Rℂ j‖ ≤ C_coef * S₂ * ‖v₀‖ := hR_coeff_bd j
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀' (by positivity)).mpr h1
    have hlow_bd : ∀ t : ℝ, 0 ≤ low t ∧ low t ≤ 1 := fun t ↦
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩
    have hblock_bd : ∀ k₀ : ℕ, ∀ t : ℝ, |block k₀ t| ≤ 1 := fun k₀ t ↦ by
      cases k₀ with
      | zero =>
        rw [block, abs_of_nonneg (hlow_bd t).1]
        exact (hlow_bd t).2
      | succ k₀ =>
        rw [block]
        dsimp only
        exact abs_le.mpr
          ⟨by linarith [(hlow_bd (t / (2 : ℝ) ^ (k₀ + 1))).1, (hlow_bd (t / (2 : ℝ) ^ k₀)).2],
           by linarith [(hlow_bd (t / (2 : ℝ) ^ (k₀ + 1))).2, (hlow_bd (t / (2 : ℝ) ^ k₀)).1]⟩
    cases n with
    | zero =>
      rw [pow_zero, Real.one_rpow, one_mul]
      refine (ContinuousMap.norm_le_of_nonempty (M := M_block * (C_coef * S₂ * S₂) * ‖v₀‖) _).mpr fun y ↦ ?_
      rw [trigPolynomial_apply]
      calc
        ‖∑ j ∈ periodicBlockModes L 0, _‖
            ≤ ∑ j ∈ periodicBlockModes L 0,
                ‖((block 0 ((j : ℝ) / L) : ℝ) : ℂ) * fourierCoeff Rℂ j * fourier j y‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ periodicBlockModes L 0, C_coef * S₂ * ‖v₀‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real]
              have hbl : |block 0 ((j : ℝ) / L)| ≤ 1 := hblock_bd 0 _
              have hinv : ((1 + |(j : ℝ)|) ^ (k + 3))⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (j : ℝ)]))
              calc
                |block 0 ((j : ℝ) / L)| * ‖fourierCoeff Rℂ j‖
                    ≤ 1 * (C_coef * S₂ * ‖v₀‖ * 1) :=
                      mul_le_mul hbl ((hModeBd j).trans (mul_le_mul_of_nonneg_left hinv (by positivity)))
                        (norm_nonneg _) zero_le_one
                _ = C_coef * S₂ * ‖v₀‖ := by ring
        _ = ((periodicBlockModes L 0).card : ℝ) * (C_coef * S₂ * ‖v₀‖) := by
              simp [nsmul_eq_mul]
        _ ≤ M_block * (C_coef * S₂ * ‖v₀‖) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ M_block * (C_coef * S₂ * S₂) * ‖v₀‖ := by
              have h1S : 1 ≤ S₂ := by
                have h0 : ((1 + |((0 : ℤ) : ℝ)|) ^ 2)⁻¹ ≤ S₂ :=
                  Summable.le_tsum summable_inv_one_add_abs_sq 0 (fun _ _ ↦ by positivity)
                simpa using h0
              calc
                M_block * (C_coef * S₂ * ‖v₀‖) = M_block * C_coef * S₂ * 1 * ‖v₀‖ := by ring
                _ ≤ M_block * C_coef * S₂ * S₂ * ‖v₀‖ := by
                  gcongr
                _ = M_block * (C_coef * S₂ * S₂) * ‖v₀‖ := by ring
    | succ i =>
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      have hPow_pos : 0 ≤ ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) := Real.rpow_nonneg h2pos.le _
      have hNorm_le : ‖trigPolynomial L (periodicBlockModes L (i + 1))
            (fun j ↦ (block (i + 1) ((j : ℝ) / L) : ℂ) * fourierCoeff Rℂ j)‖ ≤
          ∑ j ∈ periodicBlockModes L (i + 1), ‖fourierCoeff Rℂ j‖ := by
        refine (ContinuousMap.norm_le_of_nonempty (M := ∑ j ∈ periodicBlockModes L (i + 1),
          ‖fourierCoeff Rℂ j‖) _).mpr fun y ↦ ?_
        rw [trigPolynomial_apply]
        calc
          ‖∑ j ∈ periodicBlockModes L (i + 1), _‖
              ≤ ∑ j ∈ periodicBlockModes L (i + 1),
                  ‖((block (i + 1) ((j : ℝ) / L) : ℝ) : ℂ) * fourierCoeff Rℂ j * fourier j y‖ :=
                norm_sum_le _ _
          _ ≤ ∑ j ∈ periodicBlockModes L (i + 1), ‖fourierCoeff Rℂ j‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real]
                exact mul_le_of_le_one_left (norm_nonneg _) (hblock_bd (i + 1) _)
      calc
        ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) *
            ‖trigPolynomial L (periodicBlockModes L (i + 1))
              (fun j ↦ (block (i + 1) ((j : ℝ) / L) : ℂ) * fourierCoeff Rℂ j)‖
            ≤ ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) *
                ∑ j ∈ periodicBlockModes L (i + 1), ‖fourierCoeff Rℂ j‖ :=
              mul_le_mul_of_nonneg_left hNorm_le hPow_pos
        _ = ∑ j ∈ periodicBlockModes L (i + 1),
              ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) * ‖fourierCoeff Rℂ j‖ :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ periodicBlockModes L (i + 1),
              M_block * (C_coef * S₂ * ‖v₀‖) * ((1 + |(j : ℝ)|) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hBand : (2 : ℝ) ^ i ≤ |(j : ℝ) / L| := by
                have hj' := mem_periodicBlockModes.mp hj
                change block (i + 1) ((j : ℝ) / L) ≠ 0 at hj'
                rw [block_succ_eq_high] at hj'
                by_contra hlt; push Not at hlt
                have hi_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
                exact hj' (high_eq_zero_of_le (by
                  rw [abs_div, abs_of_pos hi_pos]
                  exact (div_le_one hi_pos).mpr hlt.le))
              have h2j : (2 : ℝ) ^ (i + 1) ≤ (2 / L) * (1 + |(j : ℝ)|) := by
                rw [abs_div, abs_of_pos hL] at hBand
                rw [pow_succ']
                have : 0 ≤ 2 / L := div_nonneg (by positivity) hL.le
                calc
                  2 * (2 : ℝ) ^ i ≤ 2 * (|(j : ℝ)| / L) := by linarith
                  _ = (2 / L) * |(j : ℝ)| := by ring
                  _ ≤ (2 / L) * (1 + |(j : ℝ)|) := by nlinarith
              have hrp : ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) ≤
                  (2 / L) ^ ((k : ℝ) + α) * (1 + |(j : ℝ)|) ^ (k + 1) := by
                calc
                  ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α)
                      ≤ ((2 / L) * (1 + |(j : ℝ)|)) ^ ((k : ℝ) + α) :=
                        Real.rpow_le_rpow h2pos.le h2j (by positivity)
                  _ = (2 / L) ^ ((k : ℝ) + α) * (1 + |(j : ℝ)|) ^ ((k : ℝ) + α) :=
                        Real.mul_rpow (by positivity) (by positivity)
                  _ ≤ (2 / L) ^ ((k : ℝ) + α) * (1 + |(j : ℝ)|) ^ ((k + 1 : ℕ) : ℝ) := by
                        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                        refine Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (j : ℝ)]) ?_
                        push_cast; linarith
                  _ = (2 / L) ^ ((k : ℝ) + α) * (1 + |(j : ℝ)|) ^ (k + 1) := by
                        rw [Real.rpow_natCast]
              have h1j : (1 + |(j : ℝ)|) ^ (k + 1) * ((1 + |(j : ℝ)|) ^ (k + 3))⁻¹ =
                  ((1 + |(j : ℝ)|) ^ 2)⁻¹ := by
                have hp : (0 : ℝ) < 1 + |(j : ℝ)| := by positivity
                have heq : (1 + |(j : ℝ)|) ^ (k + 3) =
                    (1 + |(j : ℝ)|) ^ (k + 1) * (1 + |(j : ℝ)|) ^ 2 := by ring
                rw [heq]; field_simp [hp.ne']
              calc
                ((2 : ℝ) ^ (i + 1)) ^ ((k : ℝ) + α) * ‖fourierCoeff Rℂ j‖
                    ≤ ((2 / L) ^ ((k : ℝ) + α) * (1 + |(j : ℝ)|) ^ (k + 1)) *
                        (C_coef * S₂ * ‖v₀‖ * ((1 + |(j : ℝ)|) ^ (k + 3))⁻¹) :=
                      mul_le_mul hrp (hModeBd j) (norm_nonneg _) (by positivity)
                _ = (2 / L) ^ ((k : ℝ) + α) * (C_coef * S₂ * ‖v₀‖) *
                      ((1 + |(j : ℝ)|) ^ (k + 1) * ((1 + |(j : ℝ)|) ^ (k + 3))⁻¹) := by ring
                _ = (2 / L) ^ ((k : ℝ) + α) * (C_coef * S₂ * ‖v₀‖) * ((1 + |(j : ℝ)|) ^ 2)⁻¹ := by
                      rw [h1j]
                _ ≤ M_block * (C_coef * S₂ * ‖v₀‖) * ((1 + |(j : ℝ)|) ^ 2)⁻¹ := by
                      refine mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
        _ ≤ ∑' j : ℤ, M_block * (C_coef * S₂ * ‖v₀‖) * ((1 + |(j : ℝ)|) ^ 2)⁻¹ :=
              (summable_inv_one_add_abs_sq.mul_left _).sum_le_tsum _ fun _ _ ↦ by positivity
        _ = M_block * (C_coef * S₂ * S₂) * ‖v₀‖ := by
              rw [tsum_mul_left]; dsimp [S₂]; ring
  have hB : 0 ≤ M_block * (C_coef * S₂ * S₂) * ‖v₀‖ := by positivity
  have hR_norm : ‖R‖ ≤ R_rev * (M_block * (C_coef * S₂ * S₂)) * ‖v₀‖ := by
    have hE := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hreverse L (continuousLittleProfile R) hB hBlocks).2
    rw [littleHolder_norm]
    exact (hE.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hR_rev.le hB))).trans_eq (by ring)
  calc
    ‖A_comm‖ ≤ ‖littleHolderMul hα.le hα₁.le χ' (H_op v₀)‖ + ‖R‖ := hTri
    _ ≤ C_hilb * ‖v₀‖ + R_rev * (M_block * (C_coef * S₂ * S₂)) * ‖v₀‖ :=
        add_le_add hHilb_bd hR_norm
    _ = C_tot * ‖v₀‖ := by dsimp [C_tot]; ring

end

end DropFormation.Manuscript.S07.Lemma03HilbertCommutator

