import DropFormation.Manuscript.S07.Lemma03PeriodicHolderReconstruction
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Smooth Fourier approximation in the little Hölder data norms

The finite prefix of the periodic dyadic partition gives a uniformly bounded
family of linear maps. A vanishing high tail gives convergence in the little
Hölder norm. On a compact family of profiles this convergence is uniform.
-/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform Topology

namespace DropFormation.Manuscript.S07.Lemma03DyadicCutoffApproximation

open Lemma03DyadicBlocks Lemma03DyadicCutoff Lemma03DyadicHolder
open Lemma03PeriodicReconstruction Lemma03PeriodicHolderReconstruction

noncomputable section

variable {L α : ℝ} {k : ℕ}

/-- The continuous profile underlying a little Hölder element. -/
def continuousLittleProfile (f : LittleHolder L k α) : C(AddCircle L, ℝ) :=
  ⟨fun x => f x,
    isQuotientMap_quotient_mk'.continuous_iff.mpr f.val.property.1.continuous⟩

@[simp] theorem continuousLittleProfile_apply (f : LittleHolder L k α) (x : AddCircle L) :
    continuousLittleProfile f x = f x := rfl

private theorem continuousLittleProfile_add (f g : LittleHolder L k α) :
    continuousLittleProfile (f + g) = continuousLittleProfile f + continuousLittleProfile g := by
  apply ContinuousMap.ext
  exact littleHolder_add_apply f g

private theorem continuousLittleProfile_smul (r : ℝ) (f : LittleHolder L k α) :
    continuousLittleProfile (r • f) = r • continuousLittleProfile f := by
  apply ContinuousMap.ext
  exact littleHolder_smul_apply r f

variable [Fact (0 < L)]

/-- The sum of the first `N` periodic Fourier blocks. -/
def periodicFourierPrefix (N : ℕ) (f : C(AddCircle L, ℝ)) (x : AddCircle L) : ℝ :=
  ∑ n ∈ Finset.range N, realBlock f n x

/-- The complex Fourier sum before taking its real part. -/
def complexFourierPrefix (N : ℕ) (f : C(AddCircle L, ℝ)) : C(AddCircle L, ℂ) :=
  ∑ n ∈ Finset.range N, periodicDyadicBlockContinuous n (complexProfile f)

theorem periodicFourierPrefix_eq_re (N : ℕ) (f : C(AddCircle L, ℝ)) (x : AddCircle L) :
    periodicFourierPrefix N f x = (complexFourierPrefix N f x).re := by
  change (∑ n ∈ Finset.range N, realBlock f n x) =
    (ContinuousMap.evalCLM ℂ x (∑ n ∈ Finset.range N,
      periodicDyadicBlockContinuous n (complexProfile f))).re
  rw [map_sum]
  exact (Complex.re_sum (s := Finset.range N) _).symm

theorem fourierCoeff_complexFourierPrefix (N : ℕ) (f : C(AddCircle L, ℝ)) (m : ℤ) :
    fourierCoeff (complexFourierPrefix N f) m =
      ∑ n ∈ Finset.range N, (block n ((m : ℝ) / L) : ℂ) * fourierCoeff (complexProfile f) m := by
  change fourierCoeffCLM L m (∑ n ∈ Finset.range N,
    periodicDyadicBlockContinuous n (complexProfile f)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun n _ =>
    fourierCoeff_periodicDyadicBlock n (complexProfile f).continuous m)

/-- The cutoff has a common finite set of frequencies for all input profiles. -/
theorem exists_common_frequencies_periodicFourierPrefix (N : ℕ) :
    ∃ S : Finset ℤ, ∀ (f : C(AddCircle L, ℝ)) (x : AddCircle L),
      periodicFourierPrefix N f x =
        (∑ m ∈ S, fourierCoeff (complexFourierPrefix N f) m • fourier m x).re := by
  have hL : 0 < L := Fact.out
  obtain ⟨R, hR⟩ := exists_nat_ge ((2 * (2 : ℝ) ^ N) * L)
  let S := Finset.Icc (-(R : ℤ)) (R : ℤ)
  refine ⟨S, fun f x => ?_⟩
  let g := complexFourierPrefix N f
  have hzero (m : ℤ) (hm : m ∉ S) : fourierCoeff g m = 0 := by
    have hm' : ¬ (-(R : ℤ) ≤ m ∧ m ≤ (R : ℤ)) := by
      simpa only [S, Finset.mem_Icc] using hm
    have hlarge : (R : ℝ) ≤ |(m : ℝ)| := by
      have hout : m < -(R : ℤ) ∨ (R : ℤ) < m := by omega
      rcases hout with hleft | hright
      · have hleft' : (m : ℝ) < -(R : ℝ) := by exact_mod_cast hleft
        exact (show (R : ℝ) ≤ -(m : ℝ) by linarith).trans (neg_le_abs _)
      · have hright' : (R : ℝ) < (m : ℝ) := by exact_mod_cast hright
        exact hright'.le.trans (le_abs_self _)
    change fourierCoeff (complexFourierPrefix N f) m = 0
    rw [fourierCoeff_complexFourierPrefix]
    apply Finset.sum_eq_zero
    intro n hn
    have hs : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_range.mp hn).le
    have hz : block n ((m : ℝ) / L) = 0 := by
      apply block_eq_zero_of_le_abs
      rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hL.le).trans
        (hR.trans hlarge)
    rw [hz, Complex.ofReal_zero, zero_mul]
  have hs : Summable (fourierCoeff g) := summable_of_ne_finset_zero (s := S) hzero
  have heq := (has_pointwise_sum_fourier_series_of_summable hs x).tsum_eq
  rw [tsum_eq_sum (s := S) (fun m hm => by rw [hzero m hm, zero_smul])] at heq
  rw [periodicFourierPrefix_eq_re]
  exact congrArg Complex.re heq.symm

theorem contDiff_lift_periodicFourierPrefix (N : ℕ) (f : C(AddCircle L, ℝ)) :
    ContDiff ℝ ∞ (liftCircle L (periodicFourierPrefix N f)) := by
  change ContDiff ℝ ∞ (fun x => ∑ n ∈ Finset.range N, liftCircle L (realBlock f n) x)
  exact ContDiff.sum (fun n _ => contDiff_lift_realBlock f n)

private theorem tsum_low_mask_eq_prefix (N : ℕ) (f : C(AddCircle L, ℝ)) :
    (fun x => ∑' n, if n < N then realBlock f n x else 0) = periodicFourierPrefix N f := by
  funext x
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
    rw [ite_eq_right (fun hn' => hn (Finset.mem_range.mpr hn'))])]
  apply Finset.sum_congr rfl
  intro n hn
  exact ite_eq_left (Finset.mem_range.mp hn)

private theorem integrable_periodicBlock_product (n : ℕ) (f : C(AddCircle L, ℝ)) (x : AddCircle L) :
    Integrable (fun y => periodicBlockKernel L n y * complexProfile f (x - y))
      AddCircle.haarAddCircle := by
  have hc : Continuous (fun y => periodicBlockKernel L n y * complexProfile f (x - y)) :=
    (periodicBlockKernel L n).continuous.mul
      ((complexProfile f).continuous.comp (continuous_const.sub continuous_id))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem realBlock_add (n : ℕ) (f g : C(AddCircle L, ℝ)) (x : AddCircle L) :
    realBlock (f + g) n x = realBlock f n x + realBlock g n x := by
  change (∫ y, periodicBlockKernel L n y * ((f + g) (x - y) : ℂ) ∂AddCircle.haarAddCircle).re =
    (∫ y, periodicBlockKernel L n y * (f (x - y) : ℂ) ∂AddCircle.haarAddCircle).re +
      (∫ y, periodicBlockKernel L n y * (g (x - y) : ℂ) ∂AddCircle.haarAddCircle).re
  simp only [ContinuousMap.add_apply, Complex.ofReal_add, mul_add]
  have hf : Integrable (fun y : AddCircle L => periodicBlockKernel L n y * (f (x - y) : ℂ))
      AddCircle.haarAddCircle := integrable_periodicBlock_product n f x
  have hg : Integrable (fun y : AddCircle L => periodicBlockKernel L n y * (g (x - y) : ℂ))
      AddCircle.haarAddCircle := integrable_periodicBlock_product n g x
  rw [integral_add hf hg, Complex.add_re]

private theorem realBlock_smul (n : ℕ) (r : ℝ) (f : C(AddCircle L, ℝ)) (x : AddCircle L) :
    realBlock (r • f) n x = r * realBlock f n x := by
  change (∫ y, periodicBlockKernel L n y * ((r • f) (x - y) : ℂ) ∂AddCircle.haarAddCircle).re =
    r * (∫ y, periodicBlockKernel L n y * (f (x - y) : ℂ) ∂AddCircle.haarAddCircle).re
  simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_left_comm _ (r : ℂ)]
  rw [integral_const_mul]
  simp

private theorem scaledPeriodicBlockNorm_le_of_pointwise (f : C(AddCircle L, ℝ)) (n : ℕ)
    {B : ℝ} (h : ∀ x, ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
      ‖periodicDyadicBlock n (complexProfile f) x‖ ≤ B) :
    scaledPeriodicBlockNorm k α f n ≤ B := by
  let w : ℝ := ((2 : ℝ) ^ n) ^ ((k : ℝ) + α)
  let g := periodicDyadicBlockContinuous n (complexProfile f)
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hg : ‖g‖ ≤ B / w := by
    apply (ContinuousMap.norm_le_of_nonempty g).mpr
    intro x
    apply (le_div_iff₀ hw).mpr
    simpa only [g, w, periodicDyadicBlockContinuous_apply, mul_comm] using h x
  change w * ‖g‖ ≤ B
  rw [mul_comm]
  exact (le_div_iff₀ hw).mp hg

/-- The forward block estimate for little Hölder profiles, uniformly in the period. -/
theorem exists_scaledPeriodicBlockNorm_le_littleHolder (k : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ D > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : LittleHolder L k α) (n : ℕ),
      scaledPeriodicBlockNorm k α (continuousLittleProfile f) n ≤ D * ‖f‖ := by
  obtain ⟨D₁, hD₁, hbound⟩ := exists_scaled_norm_dyadicBlock_le_holder k hα hα₁
  let D₀ : ℝ := ∫ y : ℝ, ‖(𝓕⁻ lowSymbol) y‖
  have hD₀ : 0 ≤ D₀ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨D₀ + D₁, add_pos_of_nonneg_of_pos hD₀ hD₁, fun L _ f n => ?_⟩
  apply scaledPeriodicBlockNorm_le_of_pointwise
  intro x
  change ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) *
    ‖periodicDyadicBlock n (fun y : AddCircle L => (f.val y : ℂ)) x‖ ≤ _
  cases n with
  | zero =>
    rw [pow_zero, Real.one_rpow, one_mul]
    calc
      _ ≤ ‖f.val‖ * D₀ := norm_periodicLowBlock_le_holder f.val x
      _ = D₀ * ‖f‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₁.le) (norm_nonneg _)
  | succ n =>
    rw [periodicDyadicBlock_succ_eq_high f.val]
    exact (hbound L f.val (n + 1) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₀) (norm_nonneg _))

private theorem exists_periodicFourierPrefix_bound (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : LittleHolder L k α) (N : ℕ),
      holderEDist L k α (periodicFourierPrefix N (continuousLittleProfile f)) 0 ≤
        ENNReal.ofReal (C * ‖f‖) := by
  obtain ⟨C, hC, hmask⟩ := exists_holder_of_masked_periodic_blocks k hα hα₁
  obtain ⟨D, hD, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder k hα.le hα₁.le
  refine ⟨C * D, mul_pos hC hD, fun L _ f N => ?_⟩
  let g := continuousLittleProfile f
  have h := hmask L g (fun n => n < N) (mul_nonneg hD.le (norm_nonneg _))
    (fun n _ => periodicBlock_le_of_scaled_norm_le (hforward L f n))
  change ContDiff ℝ k (liftCircle L (fun x => ∑' n, if n < N then realBlock g n x else 0)) ∧
    holderEDist L k α (fun x => ∑' n, if n < N then realBlock g n x else 0) 0 ≤
      ENNReal.ofReal (C * (D * ‖f‖)) at h
  rw [tsum_low_mask_eq_prefix, ← mul_assoc C D ‖f‖] at h
  exact h.2

private def fourierCutoffBound (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) : ℝ :=
  Classical.choose (exists_periodicFourierPrefix_bound k hα hα₁)

private theorem fourierCutoffBound_pos (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    0 < fourierCutoffBound k hα hα₁ :=
  (Classical.choose_spec (exists_periodicFourierPrefix_bound k hα hα₁)).1

private theorem periodicFourierPrefix_bound (hα : 0 < α) (hα₁ : α < 1)
    (f : LittleHolder L k α) (N : ℕ) :
    holderEDist L k α (periodicFourierPrefix N (continuousLittleProfile f)) 0 ≤
      ENNReal.ofReal (fourierCutoffBound k hα hα₁ * ‖f‖) :=
  (Classical.choose_spec (exists_periodicFourierPrefix_bound k hα hα₁)).2 L f N

private def cutoffLittleHolder (hα : 0 < α) (hα₁ : α < 1) (N : ℕ)
    (f : LittleHolder L k α) : LittleHolder L k α := by
  let u := periodicFourierPrefix N (continuousLittleProfile f)
  have hs : ContDiff ℝ ∞ (liftCircle L u) := contDiff_lift_periodicFourierPrefix N _
  let g : HolderProfile L k α :=
    ⟨u, hs.of_le (by simp),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (periodicFourierPrefix_bound hα hα₁ f N)⟩
  exact ⟨g, subset_closure hs⟩

private def cutoffLinear (hα : 0 < α) (hα₁ : α < 1) (N : ℕ) :
    LittleHolder L k α →ₗ[ℝ] LittleHolder L k α where
  toFun := cutoffLittleHolder hα hα₁ N
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change periodicFourierPrefix N (continuousLittleProfile (f + g)) x =
      periodicFourierPrefix N (continuousLittleProfile f) x +
        periodicFourierPrefix N (continuousLittleProfile g) x
    rw [continuousLittleProfile_add]
    simp only [periodicFourierPrefix, realBlock_add, Finset.sum_add_distrib]
  map_smul' r f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change periodicFourierPrefix N (continuousLittleProfile (r • f)) x =
      r * periodicFourierPrefix N (continuousLittleProfile f) x
    rw [continuousLittleProfile_smul]
    simp only [periodicFourierPrefix, realBlock_smul, Finset.mul_sum]

private theorem norm_cutoffLinear_apply_le (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) :
    ‖cutoffLinear hα hα₁ N f‖ ≤ fourierCutoffBound k hα hα₁ * ‖f‖ := by
  rw [littleHolder_norm]
  change (holderEDist L k α (periodicFourierPrefix N (continuousLittleProfile f)) 0).toReal ≤ _
  rw [← ENNReal.toReal_ofReal
    (mul_nonneg (fourierCutoffBound_pos k hα hα₁).le (norm_nonneg f))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (periodicFourierPrefix_bound hα hα₁ f N)

/-- Smooth finite Fourier cutoff on the little Hölder space. -/
def littleHolderCutoff (hα : 0 < α) (hα₁ : α < 1) (N : ℕ) :
    LittleHolder L k α →L[ℝ] LittleHolder L k α :=
  (cutoffLinear hα hα₁ N).mkContinuous (fourierCutoffBound k hα hα₁)
    (norm_cutoffLinear_apply_le hα hα₁ N)

@[simp] theorem littleHolderCutoff_apply (hα : 0 < α) (hα₁ : α < 1) (N : ℕ)
    (f : LittleHolder L k α) (x : AddCircle L) :
    littleHolderCutoff hα hα₁ N f x = periodicFourierPrefix N (continuousLittleProfile f) x :=
  rfl

theorem exists_norm_littleHolderCutoff_le (k : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (N : ℕ),
      ‖(littleHolderCutoff hα hα₁ N : LittleHolder L k α →L[ℝ] LittleHolder L k α)‖ ≤ C :=
  ⟨fourierCutoffBound k hα hα₁, fourierCutoffBound_pos k hα hα₁, fun _ _ N =>
    LinearMap.mkContinuous_norm_le _ (fourierCutoffBound_pos k hα hα₁).le
      (norm_cutoffLinear_apply_le hα hα₁ N)⟩

/-- The error of discarding the blocks from `N` onward is controlled by
their weighted supremum at the original dyadic scales. -/
theorem exists_periodicFourierPrefix_error_le (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℝ)) (N : ℕ) {B b : ℝ},
      0 ≤ B → 0 ≤ b → (∀ n, scaledPeriodicBlockNorm k α f n ≤ B) →
      (∀ n ≥ N, scaledPeriodicBlockNorm k α f n ≤ b) →
      holderEDist L k α f (periodicFourierPrefix N f) ≤ ENNReal.ofReal (C * b) := by
  obtain ⟨C, hC, hmask⟩ := exists_holder_of_masked_periodic_blocks k hα hα₁
  refine ⟨C, hC, fun L _ f N {B b} hB hb hbound htail => ?_⟩
  let tail : AddCircle L → ℝ := fun x => ∑' n, if N ≤ n then realBlock f n x else 0
  have ht := hmask L f (fun n => N ≤ n) hb
    (fun n hn => periodicBlock_le_of_scaled_norm_le (htail n hn))
  change ContDiff ℝ k (liftCircle L tail) ∧
    holderEDist L k α tail 0 ≤ ENNReal.ofReal (C * b) at ht
  obtain ⟨habs, heq⟩ := summable_realBlock_and_eq_tsum hα f hB
    (fun n => periodicBlock_le_of_scaled_norm_le (hbound n))
  have hsplit : (f : AddCircle L → ℝ) = tail + periodicFourierPrefix N f := by
    funext x
    have hhigh : Summable (fun n => if N ≤ n then realBlock f n x else 0) := by
      refine Summable.of_norm_bounded (habs x) (fun n => ?_)
      split_ifs <;> simp
    have hlow : Summable (fun n => if n < N then realBlock f n x else 0) := by
      refine Summable.of_norm_bounded (habs x) (fun n => ?_)
      split_ifs <;> simp
    calc
      f x = ∑' n, realBlock f n x := congrFun heq x
      _ = ∑' n, ((if N ≤ n then realBlock f n x else 0) +
          (if n < N then realBlock f n x else 0)) := by
        apply tsum_congr
        intro n
        by_cases hn : N ≤ n
        · simp only [ite_eq_left hn, ite_eq_right (not_lt.mpr hn), add_zero]
        · simp only [ite_eq_right hn, ite_eq_left (Nat.lt_of_not_ge hn), zero_add]
      _ = tail x + periodicFourierPrefix N f x := (hhigh.tsum_add hlow).trans
        (congrArg (fun y : ℝ => tail x + y) (congrFun (tsum_low_mask_eq_prefix N f) x))
  have hzero : ContDiff ℝ k (liftCircle L (0 : AddCircle L → ℝ)) := contDiff_const
  have hprefix : ContDiff ℝ k (liftCircle L (periodicFourierPrefix N f)) :=
    (contDiff_lift_periodicFourierPrefix N f).of_le (by simp)
  have hd := holderEDist_add_right (α := α) ht.1 hzero hprefix
  rw [← hsplit, zero_add] at hd
  rw [hd]
  exact ht.2

/-- The Fourier cutoffs converge to the identity in the little Hölder norm. -/
theorem tendsto_littleHolderCutoff (hα : 0 < α) (hα₁ : α < 1) (f : LittleHolder L k α) :
    Tendsto (fun N => littleHolderCutoff hα hα₁ N f) atTop (𝓝 f) := by
  obtain ⟨C, hC, herr⟩ := exists_periodicFourierPrefix_error_le k hα hα₁
  obtain ⟨D, hD, hforward⟩ := exists_scaledPeriodicBlockNorm_le_littleHolder k hα.le hα₁.le
  let g := continuousLittleProfile f
  have htail := (littleHolder_iff_periodic_blocks_tendsto_zero k hα hα₁ g).mp ⟨f, rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := (ε / 2) / C
  have hb : 0 < b := div_pos (half_pos hε) hC
  have hsmall : ∀ᶠ n : ℕ in atTop, scaledPeriodicBlockNorm k α g n ≤ b := by
    filter_upwards [Metric.tendsto_nhds.mp htail b hb] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (scaledPeriodicBlockNorm_nonneg k α g n)]
      using hn.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp hsmall
  refine eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
  have h := herr L g N (mul_nonneg hD.le (norm_nonneg _)) hb.le (hforward L f)
    (fun n hn => hM n (hN.trans hn))
  rw [dist_comm, dist_edist, littleHolder_edist]
  change (holderEDist L k α g (periodicFourierPrefix N g)).toReal < ε
  calc
    _ ≤ (ENNReal.ofReal (C * b)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = ε / 2 := by
      rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hb.le)]
      dsimp only [b]
      rw [mul_comm, div_mul_cancel₀ _ hC.ne']
    _ < ε := by linarith

/-- The same Fourier cutoffs converge uniformly on compact families of data. -/
theorem tendstoUniformlyOn_littleHolderCutoff (hα : 0 < α) (hα₁ : α < 1)
    {K : Set (LittleHolder L k α)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N f => littleHolderCutoff hα hα₁ N f) id atTop K := by
  obtain ⟨C, hC, hc⟩ := exists_norm_littleHolderCutoff_le k hα hα₁
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := (ε / 2) / (1 + C)
  have hC' : 0 < 1 + C := add_pos one_pos hC
  have hδ : 0 < δ := div_pos (half_pos hε) hC'
  have hδε : (1 + C) * δ = ε / 2 := by
    dsimp only [δ]
    rw [mul_comm, div_mul_cancel₀ _ hC'.ne']
  obtain ⟨S, hfinite, hcover⟩ := (Metric.totallyBounded_iff.mp hK.totallyBounded) δ hδ
  have hcentres : ∀ᶠ N : ℕ in atTop, ∀ y ∈ S,
      dist y (littleHolderCutoff hα hα₁ N y) < ε / 2 := by
    apply (eventually_all_finite hfinite).mpr
    intro y _
    simpa only [dist_comm] using
      (Metric.tendsto_nhds.mp (tendsto_littleHolderCutoff hα hα₁ y)) (ε / 2) (half_pos hε)
  filter_upwards [hcentres] with N hN x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hdist : dist x y < δ := hxy
  let P : LittleHolder L k α →L[ℝ] LittleHolder L k α := littleHolderCutoff hα hα₁ N
  have hP : dist (P y) (P x) ≤ C * dist x y := by
    calc
      _ ≤ ‖P‖ * dist y x := P.dist_le_opNorm y x
      _ ≤ C * dist y x := mul_le_mul_of_nonneg_right (hc L N) dist_nonneg
      _ = C * dist x y := by rw [dist_comm y x]
  change dist x (P x) < ε
  calc
    _ ≤ dist x y + (dist y (P y) + dist (P y) (P x)) :=
      (dist_triangle x y (P x)).trans
        (add_le_add le_rfl (dist_triangle y (P y) (P x)))
    _ ≤ dist x y + (dist y (P y) + C * dist x y) :=
      add_le_add le_rfl (add_le_add le_rfl hP)
    _ = (1 + C) * dist x y + dist y (P y) := by ring
    _ < (1 + C) * δ + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hdist hC') (hN y hy)
    _ = ε := by rw [hδε]; ring

/-- In particular, the Fourier cutoffs approximate a continuous forcing path
uniformly on every compact time set. -/
theorem tendstoUniformlyOn_littleHolderCutoff_comp {T : Type*} [TopologicalSpace T]
    (hα : 0 < α) (hα₁ : α < 1) {s : Set T} (hs : IsCompact s)
    {f : T → LittleHolder L k α} (hf : ContinuousOn f s) :
    TendstoUniformlyOn (fun N t => littleHolderCutoff hα hα₁ N (f t)) f atTop s := by
  have himage : IsCompact (f '' s) := hs.image_of_continuousOn hf
  exact ((tendstoUniformlyOn_littleHolderCutoff hα hα₁ himage).comp f).mono
    (fun t ht => mem_image_of_mem f ht)

end

end DropFormation.Manuscript.S07.Lemma03DyadicCutoffApproximation
