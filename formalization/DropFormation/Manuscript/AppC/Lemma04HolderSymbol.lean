import DropFormation.Manuscript.AppC.Lemma04KernelRealization

/-!
# Symbol bounds for the annular Hölder estimates in Lemma C.4

The order-one symbol and its order-zero frequency derivative are the
actual fixed-force cylinder multipliers.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04HolderSymbol

open Complex Set
open DropFormation.Manuscript.AppC.Lemma04Strip
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open scoped ContDiff

noncomputable section

private theorem compact_symbol_bound {K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 < ε)
    (hΩ : AnalyticOnNhd ℂ extendedOmega {z : ℂ | |z.im| < ε})
    (hBe : AnalyticOnNhd ℂ extendedBe {z : ℂ | |z.im| < ε}) :
    ∃ B > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ z : ℂ, ‖z‖ ≤ L → |z.im| ≤ ε / 4 → ‖cylinderMultiplier R e z‖ ≤ B := by
  let A := Metric.closedBall (0 : ℂ) (2 * L) ∩ {z : ℂ | |z.im| ≤ ε / 2}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hA0 : (0 : ℂ) ∈ A := ⟨Metric.mem_closedBall_self (by positivity), by
    change |(0 : ℂ).im| ≤ ε / 2
    simp only [Complex.zero_im, abs_zero]
    positivity⟩
  have hsub : A ⊆ {z : ℂ | |z.im| < ε} := fun _ hz => hz.2.trans_lt (half_lt_self hε)
  obtain ⟨a, _, ha⟩ := hA.exists_isMaxOn ⟨0, hA0⟩
    ((hΩ.continuousOn.mono hsub).norm.add (hBe.continuousOn.mono hsub).norm)
  let D := ‖extendedOmega a‖ + ‖extendedBe a‖ + 1
  let B := 2 * D + K * (D + 1 / 2)
  refine ⟨B, by dsimp [B, D]; positivity, fun R hR e he z hz hi => ?_⟩
  have hR0 : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1
  have hz' : (R : ℂ) * z ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR0]
      exact mul_le_mul hR.2 hz (norm_nonneg _) (by norm_num)
    · change |((R : ℂ) * z).im| ≤ ε / 2
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hR0]
      exact (mul_le_mul hR.2 hi (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hm := ha hz'
  change ‖extendedOmega ((R : ℂ) * z)‖ + ‖extendedBe ((R : ℂ) * z)‖ ≤
    ‖extendedOmega a‖ + ‖extendedBe a‖ at hm
  have hω : ‖extendedOmega ((R : ℂ) * z)‖ ≤ D := by
    dsimp only [D]
    linarith [norm_nonneg (extendedBe ((R : ℂ) * z))]
  have hb : ‖extendedBe ((R : ℂ) * z) - 1 / 2‖ ≤ D + 1 / 2 := by
    have hB : ‖extendedBe ((R : ℂ) * z)‖ ≤ D := by
      dsimp only [D]
      linarith [norm_nonneg (extendedOmega ((R : ℂ) * z))]
    have hh := (norm_sub_le (extendedBe ((R : ℂ) * z)) (1 / 2 : ℂ)).trans
      (add_le_add hB (le_refl ‖(1 / 2 : ℂ)‖))
    simpa [norm_div] using hh
  have hInv : ‖(R : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, ← one_div]
    exact (div_le_iff₀ hR0).mpr (by linarith [hR.1])
  unfold cylinderMultiplier
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hInv hω (norm_nonneg _) (by norm_num))
    (mul_le_mul he hb (norm_nonneg _) hK)

private theorem compact_symbol_derivative_bounds {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ d > 0, ∃ B > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ x : ℝ, |x| ≤ L → ∀ n : ℕ,
        ‖iteratedDeriv n (cylinderMultiplier R e) (x : ℂ)‖ ≤
          (n.factorial : ℝ) * B / d ^ n := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  obtain ⟨δ, hδ, hstrip⟩ := cylinderMultiplier_analytic_on_strip
  obtain ⟨B, hB, hBnd⟩ := compact_symbol_bound hK (by linarith : 0 ≤ L + 1) hε hΩ hBe
  let d : ℝ := min 1 (min (ε / 4) (δ / 2))
  have hd : 0 < d := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdε : d ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdδ : d < δ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hδ))
  refine ⟨d, hd, B, hB, fun R hR e he x hx n => ?_⟩
  have hb (w : ℂ) (hw : w ∈ Metric.closedBall (x : ℂ) d) :
      |w.im| ≤ d ∧ ‖w‖ ≤ L + 1 := by
    have hw' : ‖w - (x : ℂ)‖ ≤ d := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    refine ⟨by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (w - (x : ℂ))).trans hw', ?_⟩
    have hn' := norm_add_le (w - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hn'
    exact hn'.trans (by linarith)
  have hsub : Metric.closedBall (x : ℂ) d ⊆ {z : ℂ | |z.im| < δ} :=
    fun w hw => (hb w hw).1.trans_lt hdδ
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hd
    ((hstrip R hR e).differentiableOn.mono
      (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl ?_
  intro w hw
  obtain ⟨hi, hn⟩ := hb w (Metric.sphere_subset_closedBall hw)
  exact hBnd R hR e he w hn (hi.trans hdε)

private theorem cylinder_derivative_norm_neg (R e : ℝ) (n : ℕ) (z : ℂ) :
    ‖iteratedDeriv n (cylinderMultiplier R e) (-z)‖ =
      ‖iteratedDeriv n (cylinderMultiplier R e) z‖ := by
  have h := congrArg norm (iteratedDeriv_comp_neg n (cylinderMultiplier R e) z)
  have hf : (fun w : ℂ => cylinderMultiplier R e (-w)) = cylinderMultiplier R e :=
    funext (cylinderMultiplier_neg R e)
  simpa [hf, norm_smul] using h.symm

/-- Real-frequency bounds of orders one, zero, and minus two for the
actual cylinder multiplier and its first two derivatives. -/
theorem cylinderRealSymbol_bounds {K : ℝ} (hK : 0 ≤ K) :
    ∃ M > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ x : ℝ,
      let m := cylinderWeighted R e 0
      ‖m x‖ ≤ M * (1 + |x|) ∧
      ‖deriv m x‖ ≤ M ∧
      ‖iteratedDeriv 2 m x‖ * (1 + |x|) ^ 2 ≤ M := by
  obtain ⟨ρ, hρ, A, hA, hAsector⟩ := cylinderMultiplier_sector_bounds hK
  obtain ⟨S, hS, C, hC, hCtail⟩ := cylinderMultiplier_weighted_tail hK
  obtain ⟨ε, hε, hεstrip⟩ := cylinderMultiplier_analytic_on_strip
  let L := max S (max 2 (2 * ρ))
  have hL : 2 ≤ L := hS.trans (le_max_left _ _)
  obtain ⟨d, hd, B, hB, hBnd⟩ := compact_symbol_derivative_bounds hK
    (by linarith : 0 ≤ L)
  let M : ℝ := 2 + 3 * A + B + B / d + (2 * B / d ^ 2) * (1 + L) ^ 2 + 128 * C
  refine ⟨M, by dsimp [M]; positivity, fun R hR e he x => ?_⟩
  have hp : 0 ≤ (2 * B / d ^ 2) * (1 + L) ^ 2 := by positivity
  have hd' : 0 ≤ B / d := by positivity
  have htail₁ : A + 1 / 2 ≤ M := by dsimp only [M]; linarith
  have htail₂ : 2 * A + 1 / 2 ≤ M := by dsimp only [M]; linarith
  have htail₃ : 128 * C ≤ M := by dsimp only [M]; linarith
  have hcomp₁ : B ≤ M := by dsimp only [M]; linarith
  have hcomp₂ : B / d ≤ M := by dsimp only [M]; linarith
  have hcomp₃ : (2 * B / d ^ 2) * (1 + L) ^ 2 ≤ M := by dsimp only [M]; linarith
  have hreduce (n : ℕ) :
      iteratedDeriv n (cylinderWeighted R e 0) x =
        iteratedDeriv n (cylinderMultiplier R e) (x : ℂ) := by
    simpa only [pow_zero, one_mul] using
      congrFun (iteratedDeriv_cylinderWeighted hK hR he 0 n) x
  have habs (n : ℕ) :
      ‖iteratedDeriv n (cylinderMultiplier R e) (x : ℂ)‖ =
      ‖iteratedDeriv n (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx), Complex.ofReal_neg, cylinder_derivative_norm_neg]
  have hnormReduce (n : ℕ) :
      ‖iteratedDeriv n (cylinderWeighted R e 0) x‖ =
        ‖iteratedDeriv n (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ := by
    rw [hreduce, habs]
  have hnormZero := hnormReduce 0
  have hnormOne := hnormReduce 1
  simp only [iteratedDeriv_zero] at hnormZero
  simp only [iteratedDeriv_one] at hnormOne
  dsimp only
  rw [hnormZero, hnormOne, hnormReduce 2]
  by_cases hx : |x| ≤ L
  · have hb := hBnd R hR e he |x| (by simpa only [abs_abs] using hx)
    have b0 : ‖cylinderMultiplier R e ((|x| : ℝ) : ℂ)‖ ≤ B := by simpa using hb 0
    have b1 : ‖deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ ≤ B / d := by simpa using hb 1
    have b2 : ‖iteratedDeriv 2 (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ ≤ 2 * B / d ^ 2 := by
      simpa [Nat.factorial] using hb 2
    refine ⟨b0.trans (hcomp₁.trans ?_), b1.trans hcomp₂, ?_⟩
    · exact le_mul_of_one_le_right (by dsimp [M]; positivity) (le_add_of_nonneg_right (abs_nonneg _))
    · exact (mul_le_mul b2 (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) 2)
        (by positivity) (by positivity)).trans hcomp₃
  have hxL : L ≤ |x| := (lt_of_not_ge hx).le
  have hx2 : 2 ≤ |x| := hL.trans hxL
  have hxρ : ρ ≤ |x| := by
    have := (le_max_right 2 (2 * ρ)).trans ((le_max_right S _).trans hxL)
    linarith
  have hm0 := (hAsector R hR e he).2 ((|x| : ℝ) : ℂ)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hxρ)
    (abs_arg_le_quarter_pi (by simpa only [Complex.ofReal_re] using (zero_lt_two.trans_le hx2)) (by simp))
  have hnorm0 : ‖cylinderMultiplier R e ((|x| : ℝ) : ℂ)‖ ≤ A + |x| / 2 := by
    have h := norm_sub_le (cylinderMultiplier R e ((|x| : ℝ) : ℂ) + (1 / 2 : ℂ) * ((|x| : ℝ) : ℂ))
      ((1 / 2 : ℂ) * ((|x| : ℝ) : ℂ))
    rw [add_sub_cancel_right] at h
    exact h.trans (by
      simp [Complex.norm_real, Real.norm_eq_abs]
      linarith)
  have hD1 := norm_iteratedDeriv_right_half_strip (hAsector R hR e he).1
    (hAsector R hR e he).2 (z := ((|x| : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using (le_max_right S _).trans hxL)
    (by simp) 1
  have hDerivAdd :
      deriv (fun z : ℂ => cylinderMultiplier R e z + (1 / 2 : ℂ) * z) ((|x| : ℝ) : ℂ) =
        deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ) + 1 / 2 := by
    have ha := hεstrip R hR e ((|x| : ℝ) : ℂ) (by simpa using hε)
    simpa only [mul_one, Pi.add_def, id_eq] using
      (ha.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id ((|x| : ℝ) : ℂ)).const_mul (1 / 2 : ℂ))).deriv
  rw [iteratedDeriv_one, hDerivAdd] at hD1
  have hsum1 : ‖deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ) + 1 / 2‖ ≤ 2 * A := by
    refine (show ‖deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ) + 1 / 2‖ ≤
      A / (|x| / 4) from by simpa using hD1).trans ?_
    exact (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hx2)])
  have hnorm1 : ‖deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ ≤ 2 * A + 1 / 2 := by
    have h := norm_sub_le (deriv (cylinderMultiplier R e) ((|x| : ℝ) : ℂ) + 1 / 2) (1 / 2 : ℂ)
    rw [add_sub_cancel_right] at h
    simpa [norm_div] using h.trans (add_le_add hsum1 le_rfl)
  have hnorm2 : ‖iteratedDeriv 2 (cylinderMultiplier R e) ((|x| : ℝ) : ℂ)‖ ≤
      32 * C / |x| ^ 2 := by
    have h := hCtail R hR e he 0 ((|x| : ℝ) : ℂ)
      (by simpa only [Complex.ofReal_re, abs_abs] using (le_max_left S _).trans hxL) (by simp)
    norm_num [Nat.factorial, Complex.ofReal_re] at h
    exact h.trans_eq (by rw [sq_abs]; ring)
  refine ⟨hnorm0.trans ?_, hnorm1.trans htail₂, ?_⟩
  · exact (show A + |x| / 2 ≤ (A + 1 / 2) * (1 + |x|) by
      nlinarith [mul_nonneg hA.le (abs_nonneg x)]).trans
      (mul_le_mul_of_nonneg_right htail₁ (by positivity))
  · have hpow : (1 + |x|) ^ 2 ≤ 4 * |x| ^ 2 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + |x| by positivity)
        (show 1 + |x| ≤ 2 * |x| by linarith) 2
      nlinarith only [hh]
    calc
      _ ≤ (32 * C / |x| ^ 2) * (4 * |x| ^ 2) :=
        mul_le_mul hnorm2 hpow (by positivity) (by positivity)
      _ = (32 * C / |x| ^ 2) * |x| ^ 2 * 4 := by ring
      _ = 128 * C := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ (show |x| ≠ 0 by linarith))]
        ring
      _ ≤ M := htail₃

/-- Rescaling to a fixed annulus bounds the order-one symbol divided by the
scale, and bounds its order-zero frequency derivative without that division.
The derivatives here are with respect to the rescaled variable. -/
theorem cylinderRealSymbol_rescaled_annuli {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ, a ≤ |x| → |x| ≤ b →
        let m := cylinderWeighted R e 0
        let q₁ := fun y : ℝ => m (N * y) / (N : ℂ)
        let q₀ := fun y : ℝ => deriv m (N * y)
        ‖q₁ x‖ ≤ C ∧ ‖deriv q₁ x‖ ≤ C ∧ ‖q₀ x‖ ≤ C ∧ ‖deriv q₀ x‖ ≤ C := by
  obtain ⟨M, hM, hbound⟩ := cylinderRealSymbol_bounds hK
  let C := M * (2 + |b| + a⁻¹)
  have hMb : M * (1 + |b|) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ hM.le
    have := inv_nonneg.mpr ha.le
    linarith
  have hM1 : M ≤ C :=
    (le_mul_of_one_le_right hM.le (by have := abs_nonneg b; linarith)).trans hMb
  have hMa : M / a ≤ C := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hM.le
    have := abs_nonneg b
    linarith
  refine ⟨C, lt_of_lt_of_le hM hM1, fun R hR e he N hN x hax hxb => ?_⟩
  let m := cylinderWeighted R e 0
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  have hSmooth := (cylinderWeighted_temperate hK hR he 0).1
  have hDiff : Differentiable ℝ m := hSmooth.differentiable (by simp)
  have hDiff' : Differentiable ℝ (deriv m) := by
    rw [← iteratedDeriv_one]
    exact hSmooth.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
  have hscale : HasDerivAt (fun y : ℝ => N * y) N x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul N
  have hq₁ :
      deriv (fun y : ℝ => m (N * y) / (N : ℂ)) x = deriv m (N * x) := by
    have hh := (((hDiff (N * x)).hasDerivAt.scomp x hscale).div_const (N : ℂ)).deriv
    simpa only [Function.comp_def, Complex.real_smul, mul_div_cancel_left₀ _ hNc] using hh
  have hq₀ : deriv (fun y : ℝ => deriv m (N * y)) x =
      (N : ℂ) * iteratedDeriv 2 m (N * x) := by
    have hh := ((hDiff' (N * x)).hasDerivAt.scomp x hscale).deriv
    simpa only [Function.comp_def, Complex.real_smul, show (2 : ℕ) = 1 + 1 by rfl,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hh
  have ⟨h0, h1, h2⟩ := hbound R hR e he (N * x)
  change ‖m (N * x) / (N : ℂ)‖ ≤ C ∧ ‖deriv (fun y : ℝ => m (N * y) / (N : ℂ)) x‖ ≤ C ∧
    ‖deriv m (N * x)‖ ≤ C ∧ ‖deriv (fun y : ℝ => deriv m (N * y)) x‖ ≤ C
  rw [hq₁, hq₀]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
  refine ⟨?_, h1.trans hM1, h1.trans hM1, ?_⟩
  · apply le_trans (div_le_div_of_nonneg_right h0 hN0.le)
    apply le_trans _ hMb
    rw [abs_mul, abs_of_pos hN0]
    apply (div_le_iff₀ hN0).mpr
    have hx : |x| ≤ |b| := hxb.trans (le_abs_self b)
    have hmul := mul_le_mul_of_nonneg_left hx hN0.le
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hN),
      mul_nonneg hM.le (sub_nonneg.mpr hmul)]
  · apply le_trans _ hMa
    apply (le_div_iff₀ ha).mpr
    have hNxa : N * a ≤ |N * x| := by
      rw [abs_mul, abs_of_pos hN0]
      exact mul_le_mul_of_nonneg_left hax hN0.le
    have hsq : N * a ≤ (1 + |N * x|) ^ 2 := by
      nlinarith [abs_nonneg (N * x), sq_nonneg (|N * x|)]
    calc
      N * ‖iteratedDeriv 2 m (N * x)‖ * a =
          ‖iteratedDeriv 2 m (N * x)‖ * (N * a) := by ring
      _ ≤ ‖iteratedDeriv 2 m (N * x)‖ * (1 + |N * x|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ ≤ M := h2

end

end DropFormation.Manuscript.AppC.Lemma04HolderSymbol
