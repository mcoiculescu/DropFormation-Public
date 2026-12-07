import DropFormation.Manuscript.S07.Lemma03Bernstein
import DropFormation.Manuscript.S07.Lemma03DyadicSynthesis
import DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Hölder reconstruction from periodic dyadic blocks

Each periodic block has the derivative bounds of its frequency band. Summing
these bounds on the quotient circle gives the reverse Hölder estimate in §7.
For the little space the high tail tends to zero in the same norm, while the
finite-frequency part is smooth.
-/

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal Topology

namespace DropFormation.Manuscript.S07.Lemma03PeriodicHolderReconstruction

open Lemma03Bernstein Lemma03DyadicBlocks Lemma03DyadicCutoff Lemma03DyadicSynthesis
open Lemma03PeriodicReconstruction

private theorem exists_continuousBlock_eq_trigPolynomial {L : ℝ} [Fact (0 < L)]
    (f : C(AddCircle L, ℂ)) (n : ℕ) :
    ∃ S : Finset ℤ, (∀ m ∈ S, block n ((m : ℝ) / L) ≠ 0) ∧
      periodicDyadicBlockContinuous n f =
        trigPolynomial L S (fun m => (block n ((m : ℝ) / L) : ℂ) * fourierCoeff f m) := by
  obtain ⟨S, hsupport, heq⟩ := exists_periodicDyadicBlock_eq_trig_sum f n
  refine ⟨S, hsupport, ?_⟩
  apply ContinuousMap.ext
  intro x
  simpa only [periodicDyadicBlockContinuous_apply, trigPolynomial_apply, smul_eq_mul] using heq x

/-- Each periodic block is smooth as a function of a real representative. -/
theorem contDiff_lift_periodicDyadicBlock {L : ℝ} [Fact (0 < L)]
    (f : C(AddCircle L, ℂ)) (n : ℕ) :
    ContDiff ℝ ∞ (liftCircle L (periodicDyadicBlockContinuous n f)) := by
  obtain ⟨S, _, heq⟩ := exists_continuousBlock_eq_trigPolynomial f n
  rw [heq]
  exact contDiff_lift_trigPolynomial _ _

/-- Bernstein's inequality on all periodic blocks, including the lowest block. -/
theorem exists_norm_iteratedDeriv_periodicDyadicBlock_le (r : ℕ) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℂ)) (n : ℕ) (x : ℝ),
      ‖iteratedDeriv r (liftCircle L (periodicDyadicBlockContinuous n f)) x‖ ≤
        C * ((2 : ℝ) ^ n) ^ r * ‖periodicDyadicBlockContinuous n f‖ := by
  obtain ⟨C₀, hC₀, hLow⟩ := norm_iteratedDeriv_lowBand_le r
  obtain ⟨C₁, hC₁, hHigh⟩ := norm_iteratedDeriv_highAnnulus_le r
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, fun L hL f n x => ?_⟩
  have hC₀' : C₀ ≤ C₀ + C₁ := le_add_of_nonneg_right hC₁.le
  have hC₁' : C₁ ≤ C₀ + C₁ := le_add_of_nonneg_left hC₀.le
  obtain ⟨S, hS, hEq⟩ := exists_continuousBlock_eq_trigPolynomial f n
  rw [hEq]
  let a (m : ℤ) := (block n ((m : ℝ) / L) : ℂ) * fourierCoeff f m
  change ‖iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x‖ ≤ _
  cases n with
  | zero =>
      have hband (m : ℤ) (hm : m ∈ S) (_ : a m ≠ 0) : |(m : ℝ) / L| ≤ 2 := by
        apply le_of_not_gt
        intro h
        exact hS m hm (low_eq_zero h.le)
      rw [pow_zero, one_pow, mul_one]
      exact (hLow L S a hband x).trans (mul_le_mul_of_nonneg_right hC₀' (norm_nonneg _))
  | succ n =>
      let N : ℝ := (2 : ℝ) ^ n
      have hN : 0 < N := by dsimp [N]; positivity
      have hscale : N ≤ (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right hN.le (by norm_num)
      have hband (m : ℤ) (hm : m ∈ S) (_ : a m ≠ 0) :
          |(m : ℝ) / L / N| ∈ Set.Icc (1 : ℝ) 4 := by
        refine ⟨le_of_not_gt (fun h => ?_), le_of_not_gt (fun h => ?_)⟩
        · apply hS m hm
          rw [block_succ_eq_high]
          exact high_eq_zero_of_le h.le
        · apply hS m hm
          rw [block_succ_eq_high]
          exact high_eq_zero_of_ge h.le
      exact (hHigh L S a N hN hband x).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hC₁' (pow_le_pow_left₀ hN.le hscale _) (pow_nonneg hN.le _)
            (add_nonneg hC₀.le hC₁.le)) (norm_nonneg _))

/-- Regard a real periodic profile as a complex profile for Fourier projection. -/
def complexProfile {L : ℝ} (f : C(AddCircle L, ℝ)) : C(AddCircle L, ℂ) :=
  ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩

/-- The real parts of the periodic dyadic projections of a real profile. -/
noncomputable def realBlock {L : ℝ} [Fact (0 < L)] (f : C(AddCircle L, ℝ))
    (n : ℕ) (x : AddCircle L) : ℝ :=
  (periodicDyadicBlockContinuous n (complexProfile f) x).re

theorem contDiff_lift_realBlock {L : ℝ} [Fact (0 < L)]
    (f : C(AddCircle L, ℝ)) (n : ℕ) :
    ContDiff ℝ ∞ (liftCircle L (realBlock f n)) :=
  Complex.reCLM.contDiff.comp (contDiff_lift_periodicDyadicBlock (complexProfile f) n)

private theorem norm_iteratedDeriv_re_le (j : ℕ) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    ‖iteratedDeriv j (fun y => (v y).re) x‖ ≤ ‖iteratedDeriv j v x‖ := by
  have hre : ‖Complex.reCLM‖ ≤ 1 := by
    apply Complex.reCLM.opNorm_le_bound zero_le_one
    intro z
    rw [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
    exact Complex.abs_re_le_norm z
  change ‖iteratedDeriv j (Complex.reCLM ∘ v) x‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := Complex.reCLM.norm_iteratedFDeriv_comp_left
    (n := j) (x := x) hv.contDiffAt (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hre
      (norm_nonneg (iteratedFDeriv ℝ j v x)))

private theorem scale_rpow_neg_geometric (α : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- An arbitrary selection of the blocks satisfies the same reverse Hölder estimate. -/
theorem exists_holder_of_masked_periodic_blocks (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℝ))
      (P : ℕ → Prop) [DecidablePred P] {B : ℝ}, 0 ≤ B →
      (∀ n : ℕ, P n → ‖periodicDyadicBlockContinuous n (complexProfile f)‖ ≤
        B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α))) →
      let u : AddCircle L → ℝ := fun x => ∑' n, if P n then realBlock f n x else 0
      ContDiff ℝ k (liftCircle L u) ∧ holderEDist L k α u 0 ≤ ENNReal.ofReal (C * B) := by
  choose D hD hderiv using exists_norm_iteratedDeriv_periodicDyadicBlock_le
  let D₀ := 1 + ∑ j ∈ Finset.range (k + 2), D j
  let q : ℝ := (2 : ℝ) ^ (-α)
  let G : ℝ := (1 - q)⁻¹
  let H : ℝ := ((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1)
  let M : ℝ := ((k : ℝ) + 1) * G + H + G
  let C : ℝ := 1 + 2 * D₀ * M
  have hD₀ : 0 < D₀ := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => (hD j).le)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hG : 0 ≤ G := inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)
  have hr : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα₁)
  have hH : 0 ≤ H := div_nonneg (zero_le_one.trans hr.le) (sub_nonneg.mpr hr.le)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun L _ f P _ {B} hB hbound => ?_⟩
  let u (n : ℕ) : AddCircle L → ℝ := if P n then realBlock f n else 0
  let A : ℝ := D₀ * B
  have hA : 0 ≤ A := mul_nonneg hD₀.le hB
  have hN (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity
  have hN₁ (n : ℕ) : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hD_le (j : ℕ) (hj : j ≤ k + 1) : D j ≤ D₀ := by
    have h := Finset.single_le_sum (f := D) (fun i _ => (hD i).le)
      (Finset.mem_range.mpr (by omega : j < k + 2))
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (liftCircle L (u n)) := by
    by_cases hn : P n
    · simpa only [u, ite_eq_left hn] using contDiff_lift_realBlock f n
    · simp only [u, ite_eq_right hn]
      exact contDiff_const
  have hraw (j : ℕ) (hj : j ≤ k + 1) (n : ℕ) (x : ℝ) :
      ‖circleJet L j (u n) x‖ ≤ A * ((2 : ℝ) ^ n) ^ ((j : ℝ) - ((k : ℝ) + α)) := by
    by_cases hn : P n
    · let N : ℝ := (2 : ℝ) ^ n
      let v := liftCircle L (periodicDyadicBlockContinuous n (complexProfile f))
      change ‖circleJet L j (if P n then realBlock f n else 0) x‖ ≤ _
      rw [ite_eq_left hn]
      calc
        _ ≤ ‖iteratedDeriv j v x‖ :=
          norm_iteratedDeriv_re_le j (contDiff_lift_periodicDyadicBlock (complexProfile f) n) x
        _ ≤ D j * N ^ j * ‖periodicDyadicBlockContinuous n (complexProfile f)‖ :=
          hderiv j L (complexProfile f) n x
        _ ≤ D₀ * N ^ j * (B * N ^ (-((k : ℝ) + α))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (hD_le j hj) (pow_nonneg (hN n).le _))
            (hbound n hn) (norm_nonneg _) (mul_nonneg hD₀.le (pow_nonneg (hN n).le _))
        _ = A * (N ^ j * N ^ (-((k : ℝ) + α))) := by dsimp only [A]; ac_rfl
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add (hN n), sub_eq_add_neg]
    · rw [show u n = 0 by simp only [u, ite_eq_right hn], circleJet_zero, norm_zero]
      exact mul_nonneg hA (Real.rpow_nonneg (hN n).le _)
  have hjet (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖circleJet L j (u n) x‖ ≤ A * q ^ n := by
    rw [show q ^ n = ((2 : ℝ) ^ n) ^ (-α) from (scale_rpow_neg_geometric α n).symm]
    have he : (j : ℝ) - ((k : ℝ) + α) ≤ -α := by
      have hz : (j : ℝ) ≤ k := by exact_mod_cast hj
      linarith
    exact (hraw j (Nat.le_succ_of_le hj) n x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hN₁ n) he) hA)
  have hslope (n : ℕ) (x : ℝ) :
      ‖deriv (circleJet L k (u n)) x‖ ≤ (A * q ^ n) * (2 : ℝ) ^ n := by
    change ‖deriv (iteratedDeriv k (liftCircle L (u n))) x‖ ≤ _
    rw [← iteratedDeriv_succ]
    change ‖circleJet L (k + 1) (u n) x‖ ≤ _
    apply (hraw (k + 1) le_rfl n x).trans
    have he : ((k + 1 : ℕ) : ℝ) - ((k : ℝ) + α) = -α + 1 := by push_cast; ring
    rw [he, Real.rpow_add (hN n), scale_rpow_neg_geometric, Real.rpow_one]
    exact le_of_eq (by dsimp only [A, q]; ac_rfl)
  have hInc (n : ℕ) (x y : ℝ) :
      ‖circleJet L k (u n) x - circleJet L k (u n) y‖ ≤ (2 * A) *
        (q ^ n * min 1 ((2 : ℝ) ^ n * dist (x : AddCircle L) (y : AddCircle L))) := by
    have hdiff : Differentiable ℝ (circleJet L k (u n)) :=
      ((hsmooth n).of_le (by simp)).differentiable_iteratedDeriv' k
    apply (norm_sub_le_min_of_periodic_deriv (circleJet_periodic L k (u n)) hdiff
      (hjet k le_rfl n) (hslope n) x y).trans
    have ha : 0 ≤ 2 * A * q ^ n := by positivity
    rw [← mul_assoc (2 * A) (q ^ n), mul_min_of_nonneg _ _ ha, mul_one]
    apply min_le_min
    · simp only [mul_assoc, le_refl]
    · have hd : 0 ≤ (2 : ℝ) ^ n * dist (x : AddCircle L) (y : AddCircle L) :=
        mul_nonneg (hN n).le dist_nonneg
      calc
        _ = (A * q ^ n) * ((2 : ℝ) ^ n * dist (x : AddCircle L) (y : AddCircle L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA (pow_nonneg hq₀ n)]) hd
  have hjet₂ (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖circleJet L j (u n) x‖ ≤ 2 * A * q ^ n :=
    (hjet j hj n x).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq₀ n))
  obtain ⟨hcont, hdist⟩ := holderEDist_tsum_le_of_dyadic_jets hα hα₁
    (by positivity : 0 ≤ 2 * A) u (fun n => (hsmooth n).of_le (by simp)) hjet₂ hInc
  have hFun : (fun x : AddCircle L => ∑' n, u n x) =
      (fun x : AddCircle L => ∑' n, if P n then realBlock f n x else 0) := by
    funext x
    apply tsum_congr
    intro n
    by_cases hn : P n
    · simp only [u, ite_eq_left hn]
    · simp only [u, ite_eq_right hn, Pi.zero_apply]
  rw [hFun] at hcont hdist
  refine ⟨hcont, hdist.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change 2 * A * M ≤ C * B
  calc
    _ = (2 * D₀ * M) * B := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

/-- The weighted block norm at order `k + α`. -/
noncomputable def scaledPeriodicBlockNorm {L : ℝ} [Fact (0 < L)]
    (k : ℕ) (α : ℝ) (f : C(AddCircle L, ℝ)) (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖periodicDyadicBlockContinuous n (complexProfile f)‖

theorem scaledPeriodicBlockNorm_nonneg {L : ℝ} [Fact (0 < L)]
    (k : ℕ) (α : ℝ) (f : C(AddCircle L, ℝ)) (n : ℕ) :
    0 ≤ scaledPeriodicBlockNorm k α f n :=
  mul_nonneg (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _) (norm_nonneg _)

theorem periodicBlock_le_of_scaled_norm_le {L α B : ℝ} [Fact (0 < L)] {k : ℕ}
    {f : C(AddCircle L, ℝ)} {n : ℕ} (h : scaledPeriodicBlockNorm k α f n ≤ B) :
    ‖periodicDyadicBlockContinuous n (complexProfile f)‖ ≤
      B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α)) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.rpow_neg hN.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).2
    (by simpa only [scaledPeriodicBlockNorm, mul_comm] using h)

theorem summable_realBlock_and_eq_tsum {L α B : ℝ} [Fact (0 < L)] {k : ℕ}
    (hα : 0 < α) (f : C(AddCircle L, ℝ)) (hB : 0 ≤ B)
    (hbound : ∀ n, ‖periodicDyadicBlockContinuous n (complexProfile f)‖ ≤
      B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α))) :
    (∀ x, Summable (fun n => ‖realBlock f n x‖)) ∧
      (f : AddCircle L → ℝ) = fun x => ∑' n, realBlock f n x := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  let g := complexProfile f
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hs : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left B
  have hpoint (n : ℕ) (x : AddCircle L) : ‖periodicDyadicBlock n g x‖ ≤ B * q ^ n := by
    change _ ≤ B * (((2 : ℝ) ^ (-α)) ^ n)
    rw [← scale_rpow_neg_geometric α n]
    have hN : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have he : -((k : ℝ) + α) ≤ -α := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ((periodicDyadicBlockContinuous n g).norm_coe_le_norm x).trans
      ((hbound n).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he) hB))
  refine ⟨fun x => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs, ?_⟩
  · change |(periodicDyadicBlock n g x).re| ≤ B * q ^ n
    exact (Complex.abs_re_le_norm (periodicDyadicBlock n g x)).trans (hpoint n x)
  · funext x
    have hx : Summable (fun n => periodicDyadicBlock n g x) :=
      Summable.of_norm_bounded hs (fun n => hpoint n x)
    have hsum := eq_tsum_periodicDyadicBlock g hs hpoint
    calc
      f x = Complex.reCLM (g x) := by simp [g, complexProfile]
      _ = Complex.reCLM (∑' n, periodicDyadicBlock n g x) :=
        congrArg Complex.reCLM (congrFun hsum x)
      _ = ∑' n, realBlock f n x := Complex.reCLM.map_tsum hx

/-- Bounded weighted periodic blocks control the classical Hölder norm. -/
theorem exists_holder_of_scaled_periodic_blocks (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℝ)) {B : ℝ}, 0 ≤ B →
      (∀ n, scaledPeriodicBlockNorm k α f n ≤ B) →
      ContDiff ℝ k (liftCircle L f) ∧ holderEDist L k α f 0 ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨C, hC, hmask⟩ := exists_holder_of_masked_periodic_blocks k hα hα₁
  refine ⟨C, hC, fun L _ f {B} hB hbound => ?_⟩
  have hbound' n := periodicBlock_le_of_scaled_norm_le (hbound n)
  have ⟨_, heq⟩ := summable_realBlock_and_eq_tsum hα f hB hbound'
  have h := hmask L f (fun _ => True) hB (fun n _ => hbound' n)
  change ContDiff ℝ k (liftCircle L (fun x => ∑' n, if True then realBlock f n x else 0)) ∧
    holderEDist L k α (fun x => ∑' n, if True then realBlock f n x else 0) 0 ≤
      ENNReal.ofReal (C * B) at h
  simp only [ite_eq_left True.intro] at h
  rwa [← heq] at h

/-- Vanishing weighted periodic blocks yield a little Hölder profile, with the
same bound as in the reverse estimate. -/
theorem exists_littleHolder_of_scaled_periodic_blocks (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℝ)) {B : ℝ}, 0 ≤ B →
      (∀ n, scaledPeriodicBlockNorm k α f n ≤ B) →
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, scaledPeriodicBlockNorm k α f n ≤ ε) →
      ∃ F : LittleHolder L k α, (fun x => F x) = ⇑f ∧ ‖F‖ ≤ C * B := by
  obtain ⟨C, hC, hmask⟩ := exists_holder_of_masked_periodic_blocks k hα hα₁
  refine ⟨C, hC, fun L _ f {B} hB hbound htail => ?_⟩
  have hbound' n := periodicBlock_le_of_scaled_norm_le (hbound n)
  obtain ⟨habs, heq⟩ := summable_realBlock_and_eq_tsum hα f hB hbound'
  have hall := hmask L f (fun _ => True) hB (fun n _ => hbound' n)
  change ContDiff ℝ k (liftCircle L (fun x => ∑' n, if True then realBlock f n x else 0)) ∧
    holderEDist L k α (fun x => ∑' n, if True then realBlock f n x else 0) 0 ≤
      ENNReal.ofReal (C * B) at hall
  have hf : ContDiff ℝ k (liftCircle L f) ∧
      holderEDist L k α f 0 ≤ ENNReal.ofReal (C * B) := by
    simp only [ite_eq_left True.intro] at hall
    rwa [← heq] at hall
  let H : HolderProfile L k α := ⟨f, hf.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf.2⟩
  have hclosure : H ∈ closure (smoothHolderProfiles L k α) := by
    rw [mem_closure_smoothHolderProfiles_iff]
    intro ε hε
    let b := ε / (2 * C)
    have hb : 0 < b := div_pos hε (mul_pos (by norm_num) hC)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htail b hb)
    let low : AddCircle L → ℝ := fun x => ∑ n ∈ Finset.range N, realBlock f n x
    let tail : AddCircle L → ℝ := fun x => ∑' n, if N ≤ n then realBlock f n x else 0
    have hlow_eq : (fun x => ∑' n, if n < N then realBlock f n x else 0) = low := by
      funext x
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
        rw [ite_eq_right (fun hn' => hn (Finset.mem_range.mpr hn'))])]
      apply Finset.sum_congr rfl
      intro n hn
      exact ite_eq_left (Finset.mem_range.mp hn)
    have hls := hmask L f (fun n => n < N) hB (fun n _ => hbound' n)
    change ContDiff ℝ k (liftCircle L (fun x => ∑' n, if n < N then realBlock f n x else 0)) ∧
      holderEDist L k α (fun x => ∑' n, if n < N then realBlock f n x else 0) 0 ≤
        ENNReal.ofReal (C * B) at hls
    rw [hlow_eq] at hls
    have hsmooth : ContDiff ℝ ∞ (liftCircle L low) := by
      change ContDiff ℝ ∞ (fun x => ∑ n ∈ Finset.range N, liftCircle L (realBlock f n) x)
      exact ContDiff.sum (fun n _ => contDiff_lift_realBlock f n)
    let G : HolderProfile L k α := ⟨low, hls.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hls.2⟩
    refine ⟨G, hsmooth, ?_⟩
    have hts := hmask L f (fun n => N ≤ n) hb.le
      (fun n hn => periodicBlock_le_of_scaled_norm_le (hN n hn))
    change ContDiff ℝ k (liftCircle L tail) ∧
      holderEDist L k α tail 0 ≤ ENNReal.ofReal (C * b) at hts
    have hsplit : (f : AddCircle L → ℝ) = tail + low := by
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
        _ = tail x + low x := (hhigh.tsum_add hlow).trans
          (congrArg (fun y : ℝ => tail x + y) (congrFun hlow_eq x))
    have hzero : ContDiff ℝ k (liftCircle L (0 : AddCircle L → ℝ)) := contDiff_const
    have hd := holderEDist_add_right (α := α) hts.1 hzero hls.1
    rw [← hsplit, zero_add] at hd
    change (holderEDist L k α f low).toReal < ε
    rw [hd]
    calc
      _ ≤ (ENNReal.ofReal (C * b)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hts.2
      _ = ε / 2 := by
        rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hb.le)]
        dsimp only [b]
        field_simp [hC.ne']
      _ < ε := by linarith
  let F : LittleHolder L k α := ⟨H, hclosure⟩
  refine ⟨F, rfl, ?_⟩
  rw [littleHolder_norm]
  change (holderEDist L k α f 0).toReal ≤ C * B
  rw [← ENNReal.toReal_ofReal (mul_nonneg hC.le hB)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.2

/-- A vanishing weighted tail already supplies a global bound on the blocks. -/
theorem exists_littleHolder_of_periodic_blocks_tendsto_zero {L α : ℝ} [Fact (0 < L)] (k : ℕ)
    (hα : 0 < α) (hα₁ : α < 1) (f : C(AddCircle L, ℝ))
    (htail : Tendsto (scaledPeriodicBlockNorm k α f) atTop (𝓝 0)) :
    ∃ F : LittleHolder L k α, (fun x => F x) = ⇑f := by
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, scaledPeriodicBlockNorm k α f n ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp htail ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (scaledPeriodicBlockNorm_nonneg k α f n)]
      using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall 1 one_pos)
  let B := 1 + ∑ n ∈ Finset.range N, scaledPeriodicBlockNorm k α f n
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, scaledPeriodicBlockNorm k α f n :=
    Finset.sum_nonneg (fun n _ => scaledPeriodicBlockNorm_nonneg k α f n)
  have hB : 0 ≤ B := add_nonneg zero_le_one hsum
  have hbound (n : ℕ) : scaledPeriodicBlockNorm k α f n ≤ B := by
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := scaledPeriodicBlockNorm k α f)
        (fun j _ => scaledPeriodicBlockNorm_nonneg k α f j) (Finset.mem_range.mpr hn)).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (hN n (Nat.le_of_not_gt hn)).trans (le_add_of_nonneg_right hsum)
  obtain ⟨_, _, h⟩ := exists_littleHolder_of_scaled_periodic_blocks k hα hα₁
  obtain ⟨F, hF, _⟩ := h L f hB hbound hsmall
  exact ⟨F, hF⟩

/-- The little Hölder space is exactly the class with a vanishing weighted tail. -/
theorem littleHolder_iff_periodic_blocks_tendsto_zero {L α : ℝ} [Fact (0 < L)] (k : ℕ)
    (hα : 0 < α) (hα₁ : α < 1) (f : C(AddCircle L, ℝ)) :
    (∃ F : LittleHolder L k α, (fun x => F x) = ⇑f) ↔
      Tendsto (scaledPeriodicBlockNorm k α f) atTop (𝓝 0) := by
  refine ⟨?_, exists_littleHolder_of_periodic_blocks_tendsto_zero k hα hα₁ f⟩
  rintro ⟨F, hF⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_scaled_norm_periodicDyadicBlock_index_lt_of_littleHolder
    hα.le hα₁ F (half_pos hε)] with n hn
  let w : ℝ := ((2 : ℝ) ^ n) ^ ((k : ℝ) + α)
  let v := periodicDyadicBlockContinuous n (complexProfile f)
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hcomplex : (fun y : AddCircle L => (F y : ℂ)) = fun y => (f y : ℂ) := by
    funext y
    exact congrArg Complex.ofReal (congrFun hF y)
  have hv : ‖v‖ ≤ (ε / 2) / w := by
    apply (ContinuousMap.norm_le_of_nonempty v).mpr
    intro x
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    change w * ‖periodicDyadicBlock n (fun y : AddCircle L => (f y : ℂ)) x‖ ≤ ε / 2
    have hx := (hn x).le
    rw [hcomplex] at hx
    exact hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (scaledPeriodicBlockNorm_nonneg k α f n)]
  change w * ‖v‖ < ε
  calc
    _ ≤ w * ((ε / 2) / w) := mul_le_mul_of_nonneg_left hv hw.le
    _ = ε / 2 := by rw [mul_comm, div_mul_cancel₀ _ hw.ne']
    _ < ε := by linarith

end DropFormation.Manuscript.S07.Lemma03PeriodicHolderReconstruction
