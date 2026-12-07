import DropFormation.Definitions.PeriodicSobolevEmbedding

/-!
# Uniform continuity of Sobolev jets

Proposition F.1 uses the embedding into C¹¹ to preserve strict initial
conditions on an open Sobolev set. The inverse weight of order s - k
is square summable when k + 1/2 < s. Its ℓ² norm is a common
Cauchy–Schwarz constant for all derivatives of orders at most k.
-/

noncomputable section

namespace DropFormation.PeriodicSobolev

open scoped ENNReal

variable {L s : ℝ} [Fact (0 < L)]

/-- The inverse spectrum weight as an ℓ² vector at an order above one half. -/
def inverseSpectrumWeight (L r : ℝ) [Fact (0 < L)] (hr : 1 / 2 < r) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => ((circleSobolevWeight L r n)⁻¹ : ℝ), memℓp_gen (by
    refine (summable_invWeight_sq (L := L) hr).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (circleSobolevWeight_pos L r n).le),
      ENNReal.toReal_ofNat, Real.rpow_ofNat])⟩

/-- A bound common to the uniform jet seminorms of order at most `k`. -/
def uniformJetConstant (L s : ℝ) [Fact (0 < L)] (k : ℕ) (hs : (k : ℝ) + 1 / 2 < s) : ℝ :=
  ‖inverseSpectrumWeight L (s - (k : ℝ)) (by linarith)‖

omit [Fact (0 < L)] in
private theorem abs_frequency_pow_le_higher_weight (j k : ℕ) (hj : j ≤ k) (n : ℤ) :
    |circleFrequency L n| ^ j ≤ circleSobolevWeight L (k : ℝ) n := by
  refine (abs_frequency_pow_le_weight j n).trans ?_
  unfold circleSobolevWeight
  have hbase : (1 : ℝ) ≤ 1 + circleFrequency L n ^ 2 := by
    linarith [sq_nonneg (circleFrequency L n)]
  have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

private theorem coeff_sub_bound (f g : PeriodicSobolev L s)
    (j k : ℕ) (hj : j ≤ k) (hs : (k : ℝ) + 1 / 2 < s) (n : ℤ) :
    ‖circleFourierCoeff L f.toL2 n - circleFourierCoeff L g.toL2 n‖ *
        |circleFrequency L n| ^ j ≤
      ‖(f.weightedFourier - g.weightedFourier) n‖ *
        ‖inverseSpectrumWeight L (s - (k : ℝ)) (by linarith) n‖ := by
  let w := circleSobolevWeight L (s - (k : ℝ)) n
  let a := circleFourierCoeff L f.toL2 n
  let b := circleFourierCoeff L g.toL2 n
  have hw : 0 < w := circleSobolevWeight_pos _ _ _
  calc
    _ ≤ ‖a - b‖ * circleSobolevWeight L (k : ℝ) n :=
      mul_le_mul_of_nonneg_left (abs_frequency_pow_le_higher_weight j k hj n) (norm_nonneg _)
    _ = _ := by
      rw [lp.coeFn_sub]
      change ‖a - b‖ * circleSobolevWeight L (k : ℝ) n =
        ‖circleSobolevWeight L s n • a - circleSobolevWeight L s n • b‖ *
          ‖((w⁻¹ : ℝ) : ℂ)‖
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (circleSobolevWeight_pos L s n).le,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), ← weight_shift (s := s) k n]
      change ‖a - b‖ * circleSobolevWeight L (k : ℝ) n =
        w * circleSobolevWeight L (k : ℝ) n * ‖a - b‖ * w⁻¹
      field_simp [hw.ne']

omit [Fact (0 < L)] in
private theorem iteratedFDeriv_realFourierMode_sub_apply (q r : ℂ) (n : ℤ) (j : ℕ) (x : ℝ) :
    iteratedFDeriv ℝ j (realFourierMode L (q - r) n) x =
      iteratedFDeriv ℝ j (realFourierMode L q n) x -
        iteratedFDeriv ℝ j (realFourierMode L r n) x := by
  have hsub : realFourierMode L (q - r) n =
      realFourierMode L q n - realFourierMode L r n := by
    funext y
    simp only [realFourierMode, sub_mul, Complex.sub_re, Pi.sub_apply]
  rw [hsub]
  exact iteratedFDeriv_sub_apply ((contDiff_realFourierMode q n).of_le (by simp)).contDiffAt
    ((contDiff_realFourierMode r n).of_le (by simp)).contDiffAt

/-- A Lipschitz estimate for each axial Fréchet jet, uniformly in the spatial point. -/
theorem norm_iteratedFDeriv_profile_sub_le (f g : PeriodicSobolev L s) (j k : ℕ) (hj : j ≤ k)
    (hs : (k : ℝ) + 1 / 2 < s) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (liftCircle L f.continuousProfile) x -
        iteratedFDeriv ℝ j (liftCircle L g.continuousProfile) x‖ ≤
      uniformJetConstant L s k hs * dist f g := by
  have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  have hsj : (j : ℝ) + 1 / 2 < s := by linarith
  let a := circleFourierCoeff L f.toL2
  let b := circleFourierCoeff L g.toL2
  let d := f.weightedFourier - g.weightedFourier
  let i := inverseSpectrumWeight L (s - (k : ℝ)) (by linarith)
  let term (n : ℤ) := iteratedFDeriv ℝ j (realFourierMode L (a n - b n) n) x
  have hab (n : ℤ) : ‖term n‖ ≤ ‖d n‖ * ‖i n‖ :=
    (norm_iteratedFDeriv_realFourierMode_le (a n - b n) n j x).trans
      (coeff_sub_bound f g j k hj hs n)
  have hc : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  obtain ⟨hsum, hCS⟩ := lp.tsum_mul_le_mul_norm hc d i
  have hsum' : Summable (fun n => ‖term n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hab
  have hsingle (p : PeriodicSobolev L s) :
      Summable (fun n : ℤ => iteratedFDeriv ℝ j
        (realFourierMode L (circleFourierCoeff L p.toL2 n) n) x) :=
    (p.summable_norm_coeff_mul_frequency_pow j hsj).of_norm_bounded
      (fun n => norm_iteratedFDeriv_realFourierMode_le (circleFourierCoeff L p.toL2 n) n j x)
  rw [f.iteratedFDeriv_continuousProfile_lift_eq_tsum j hsj x,
    g.iteratedFDeriv_continuousProfile_lift_eq_tsum j hsj x, ← (hsingle f).tsum_sub (hsingle g),
    dist_eq_weightedFourier]
  simp_rw [← iteratedFDeriv_realFourierMode_sub_apply]
  calc
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsum'
    _ ≤ ∑' n, ‖d n‖ * ‖i n‖ := hsum'.tsum_le_tsum hab hsum
    _ ≤ _ := by
      change (∑' n, ‖d n‖ * ‖i n‖) ≤ ‖i‖ * ‖d‖
      exact hCS.trans_eq (mul_comm _ _)

/-- The ordinary axial derivatives satisfy the same uniform Lipschitz estimate. -/
theorem abs_jet_profile_sub_le (f g : PeriodicSobolev L s) (j k : ℕ) (hj : j ≤ k)
    (hs : (k : ℝ) + 1 / 2 < s) (x : ℝ) :
    |circleJet L j f.continuousProfile x - circleJet L j g.continuousProfile x| ≤
      uniformJetConstant L s k hs * dist f g := by
  have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  have hsj : (j : ℝ) + 1 / 2 < s := by linarith
  have hf : ContDiffAt ℝ j (liftCircle L f.continuousProfile) x :=
    (f.contDiff_continuousProfile_lift j hsj).contDiffAt
  have hg : ContDiffAt ℝ j (liftCircle L g.continuousProfile) x :=
    (g.contDiff_continuousProfile_lift j hsj).contDiffAt
  unfold circleJet
  rw [← iteratedDeriv_sub hf hg, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedFDeriv_sub_apply hf hg]
  exact norm_iteratedFDeriv_profile_sub_le f g j k hj hs x

/-- The sum of the sup distances of the jets through order `k` has
a uniform Lipschitz bound in the Sobolev metric. -/
theorem holderJetEDist_profile_le (f g : PeriodicSobolev L s) (k : ℕ)
    (hs : (k : ℝ) + 1 / 2 < s) :
    holderJetEDist L k f.continuousProfile g.continuousProfile ≤
      ENNReal.ofReal (((k : ℝ) + 1) * uniformJetConstant L s k hs * dist f g) := by
  have hM : 0 ≤ uniformJetConstant L s k hs * dist f g :=
    mul_nonneg (norm_nonneg _) dist_nonneg
  unfold holderJetEDist
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal (uniformJetConstant L s k hs * dist f g) := by
      apply Finset.sum_le_sum
      intro j hj
      apply iSup_le
      intro x
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        (abs_jet_profile_sub_le f g j k (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hs x)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM)]
      simp [nsmul_eq_mul, mul_assoc]

end DropFormation.PeriodicSobolev
