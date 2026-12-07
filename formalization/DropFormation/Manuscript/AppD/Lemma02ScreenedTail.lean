import DropFormation.Manuscript.AppC.Lemma04AngularOffOrigin
import DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The screened tail of the frozen fourth jet

The exterior part of the fourth jet vanishes on the inner half of the
cutoff interval. The kernel and its differentiated kernel have an
integrable exponential majorant even with quartic growth of the jet.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma02ScreenedTail

open AppC.Lemma04AngularOffOrigin AppC.Lemma04SeparatedConvolution
open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def envelope (c y : ℝ) : ℝ :=
  (1 + |y|) ^ (4 : ℕ) * Real.exp (-(c / 4) * |y|)

private theorem envelope_nonneg (c y : ℝ) : 0 ≤ envelope c y := by
  unfold envelope
  positivity

private theorem integrable_abs_pow_exp {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Integrable (fun y : ℝ => |y| ^ j * Real.exp (-b * |y|)) := by
  have hRight : IntegrableOn (fun y : ℝ => |y| ^ j * Real.exp (-b * |y|)) (Ioi 0) := by
    have hj : (-1 : ℝ) < (j : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg j)
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hj zero_lt_one hb).congr_fun
      (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one, abs_of_pos (mem_Ioi.mp hy)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hRight⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, abs_neg] using hRight

private theorem envelope_integrable {c : ℝ} (hc : 0 < c) : Integrable (envelope c) := by
  have hc' : 0 < c / 4 := by positivity
  have hZero : Integrable (fun y : ℝ => Real.exp (-(c / 4) * |y|)) := by
    simpa only [pow_zero, one_mul] using integrable_abs_pow_exp hc' 0
  have hFourth := integrable_abs_pow_exp hc' 4
  have hUpper : Integrable (fun y : ℝ =>
      16 * (Real.exp (-(c / 4) * |y|) + |y| ^ (4 : ℕ) * Real.exp (-(c / 4) * |y|))) :=
    (hZero.add hFourth).const_mul 16
  refine hUpper.mono' (show Continuous (envelope c) by unfold envelope; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hPow : (1 + |y|) ^ (4 : ℕ) ≤ 16 * (1 + |y| ^ (4 : ℕ)) := by
    rcases le_total |y| 1 with hy | hy
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |y|)
        (show 1 + |y| ≤ 2 by linarith) 4
      norm_num at h
      linarith only [h, pow_nonneg (abs_nonneg y) 4]
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |y|)
        (show 1 + |y| ≤ 2 * |y| by linarith) 4
      rw [mul_pow] at h
      norm_num at h
      linarith only [h]
  rw [Real.norm_of_nonneg (envelope_nonneg c y)]
  exact (mul_le_mul_of_nonneg_right hPow (Real.exp_nonneg _)).trans_eq (by ring)

private theorem screened_integrand_bound {k : ℝ → ℂ} {f : ℝ → ℝ} {c C B N x y : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hN : 1 ≤ N) (hx : |x| ≤ N / 4)
    (hzero : ∀ y, |y| ≤ N / 2 → f y = 0)
    (hpoly : ∀ y, |f y| ≤ B * (1 + |y|) ^ (4 : ℕ)) (q : ℕ)
    (hk : ∀ z ≠ 0, ‖k z‖ ≤ C * Real.exp (-c * |z|) / |z| ^ q) :
    ‖k (x - y) * (f y : ℂ)‖ ≤
      (4 ^ q * C * B * Real.exp (-(c / 8) * N)) * envelope c y := by
  by_cases hy : f y = 0
  · simp only [hy, Complex.ofReal_zero, mul_zero, norm_zero]
    unfold envelope
    positivity
  have hyFar : N / 2 < |y| := lt_of_not_ge fun h => hy (hzero y h)
  have hTriangle : |y| ≤ |x| + |x - y| := by
    simpa only [sub_sub_cancel] using abs_sub x (x - y)
  have hDist : N / 4 ≤ |x - y| := by linarith only [hTriangle, hx, hyFar]
  have hFar : |y| / 2 ≤ |x - y| := by linarith only [hTriangle, hx, hyFar]
  have hBase : (1 / 4 : ℝ) ≤ |x - y| := by linarith only [hDist, hN]
  have hxn : x - y ≠ 0 := abs_ne_zero.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hBase))
  have hExp : Real.exp (-c * |x - y|) ≤
      Real.exp (-(c / 8) * N) * Real.exp (-(c / 4) * |y|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hDist (show 0 ≤ c / 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hFar (show 0 ≤ c / 2 by positivity)
    linarith only [h₁, h₂]
  have hK : ‖k (x - y)‖ ≤
      4 ^ q * C * Real.exp (-(c / 8) * N) * Real.exp (-(c / 4) * |y|) := by
    refine (hk _ hxn).trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hExp hC) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hBase q)).trans_eq ?_)
    rw [one_div, inv_pow, div_inv_eq_mul]
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hK (hpoly y) (abs_nonneg _) (by positivity)).trans_eq (by unfold envelope; ring)

private theorem screened_integral_bound {k : ℝ → ℂ} {f : ℝ → ℝ} {c C B N x : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hN : 1 ≤ N) (hx : |x| ≤ N / 4)
    (hf : Continuous f) (hm : Measurable k)
    (hzero : ∀ y, |y| ≤ N / 2 → f y = 0)
    (hpoly : ∀ y, |f y| ≤ B * (1 + |y|) ^ (4 : ℕ)) (q : ℕ)
    (hk : ∀ z ≠ 0, ‖k z‖ ≤ C * Real.exp (-c * |z|) / |z| ^ q) :
    Integrable (fun y : ℝ => k (x - y) * (f y : ℂ)) ∧
      ‖separatedKernelIntegral k f x‖ ≤
        (4 ^ q * C * ∫ y : ℝ, envelope c y) * B * Real.exp (-(c / 8) * N) := by
  let E := fun y : ℝ => (4 ^ q * C * B * Real.exp (-(c / 8) * N)) * envelope c y
  have hE : Integrable E := (envelope_integrable hc).const_mul _
  have hpoint : ∀ᵐ y ∂volume, ‖k (x - y) * (f y : ℂ)‖ ≤ E y :=
    Eventually.of_forall fun y => screened_integrand_bound (y := y) hc hC hB hN hx hzero hpoly q hk
  have hmeas : AEStronglyMeasurable (fun y : ℝ => k (x - y) * (f y : ℂ)) volume :=
    (hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  refine ⟨hE.mono' hmeas hpoint, (norm_integral_le_of_norm_le hE hpoint).trans_eq ?_⟩
  simp only [E, integral_const_mul]
  ring

private theorem hasDerivAt_screenedKernelIntegral {k k' : ℝ → ℂ} {f : ℝ → ℝ}
    {c C C' B N x : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hB : 0 ≤ B) (hN : 1 ≤ N) (hx : |x| ≤ N / 8)
    (hf : Continuous f) (hm : Measurable k) (hm' : Measurable k')
    (hzero : ∀ y, |y| ≤ N / 2 → f y = 0)
    (hpoly : ∀ y, |f y| ≤ B * (1 + |y|) ^ (4 : ℕ)) (q q' : ℕ)
    (hk : ∀ z ≠ 0, ‖k z‖ ≤ C * Real.exp (-c * |z|) / |z| ^ q)
    (hk' : ∀ z ≠ 0, ‖k' z‖ ≤ C' * Real.exp (-c * |z|) / |z| ^ q')
    (hDeriv : ∀ z ≠ 0, HasDerivAt k (k' z) z) :
    HasDerivAt (separatedKernelIntegral k f) (separatedKernelIntegral k' f x) x := by
  let F := fun s y : ℝ => k (s - y) * (f y : ℂ)
  let G := fun s y : ℝ => k' (s - y) * (f y : ℂ)
  let E := fun y : ℝ => (4 ^ q' * C' * B * Real.exp (-(c / 8) * N)) * envelope c y
  have hE : Integrable E := (envelope_integrable hc).const_mul _
  have hFmeas (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable (G x) volume :=
    (hm'.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hFi : Integrable (F x) :=
    (screened_integral_bound hc hC hB hN (show |x| ≤ N / 4 by linarith only [hx, hN])
      hf hm hzero hpoly q hk).1
  have hNear {s : ℝ} (hs : s ∈ Metric.ball x (N / 8)) : |s| ≤ N / 4 := by
    have hs' : |s - x| < N / 8 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have ht : |s| ≤ |x| + |s - x| := by
      simpa only [show x + (s - x) = s by ring] using abs_add_le x (s - x)
    linarith only [ht, hx, hs']
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := E) (s := Metric.ball x (N / 8))
    (Metric.ball_mem_nhds x (by linarith only [hN])) (.of_forall hFmeas) hFi hGmeas
    ?_ hE ?_).2
  · exact Eventually.of_forall fun y s hs =>
      screened_integrand_bound (y := y) hc hC' hB hN (hNear hs) hzero hpoly q' hk'
  · refine Eventually.of_forall fun y s hs => ?_
    by_cases hy : f y = 0
    · simpa only [F, G, hy, Complex.ofReal_zero, mul_zero] using hasDerivAt_const s (0 : ℂ)
    · have hyFar : N / 2 < |y| := lt_of_not_ge fun h => hy (hzero y h)
      have hz : s - y ≠ 0 := by
        intro heq
        have hsy := sub_eq_zero.mp heq
        have habs := hNear hs
        rw [hsy] at habs
        linarith only [habs, hyFar, hN]
      have hi : HasDerivAt (fun t : ℝ => t - y) 1 s := (hasDerivAt_id s).sub_const y
      simpa only [F, G, Function.comp_def, one_smul] using
        (((hDeriv _ hz).scomp s hi).mul_const (f y : ℂ))

/-- The pointwise screened representative of the frozen cylinder generator
on the separated inner interval. The factor six is from the scalar units. -/
def frozenTail (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  6 * (separatedKernelIntegral (cylinderAngularOffZero 1 ((θ - 1) / 3)) f x).re

/-- The kernel and its first derivative give uniform exponential screening
on the whole inner interval under only a quartic envelope on the source. -/
theorem exists_frozenTail_C1 : ∃ d > 0, ∃ C > 0,
    ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ {B N : ℝ}, 0 ≤ B → 1 ≤ N →
    ∀ {f : ℝ → ℝ}, Continuous f → (∀ y, |y| ≤ N / 2 → f y = 0) →
    (∀ y, |f y| ≤ B * (1 + |y|) ^ (4 : ℕ)) →
    ContinuousOn (deriv (frozenTail θ f)) {x : ℝ | |x| ≤ N / 8} ∧
      ∀ x : ℝ, |x| ≤ N / 8 → DifferentiableAt ℝ (frozenTail θ f) x ∧
        |frozenTail θ f x| ≤ C * B * Real.exp (-d * N) ∧
        |deriv (frozenTail θ f) x| ≤ C * B * Real.exp (-d * N) := by
  obtain ⟨c, hc, hDecay⟩ := iteratedDeriv_cylinderAngularOffZero_decay (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨C₀, hC₀, hD₀⟩ := hDecay 0
  obtain ⟨C₁, hC₁, hD₁⟩ := hDecay 1
  obtain ⟨C₂, hC₂, hD₂⟩ := hDecay 2
  let Q := ∫ y : ℝ, envelope c y
  have hQ : 0 ≤ Q := integral_nonneg (envelope_nonneg c)
  let C : ℝ := 6 * ((4 ^ (2 : ℕ) * C₀ + 4 ^ (3 : ℕ) * C₁) * Q) + 1
  refine ⟨c / 8, by positivity, C, by dsimp [C]; positivity, ?_⟩
  intro θ hθ B N hB hN f hf hzero hpoly
  let e := (θ - 1) / 3
  have he : |e| ≤ (1 : ℝ) := abs_le.mpr ⟨by dsimp [e]; linarith [hθ.1],
    by dsimp [e]; linarith [hθ.2]⟩
  have hR : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  let k (j : ℕ) := iteratedDeriv j (cylinderAngularOffZero 1 e)
  let F (j : ℕ) := separatedKernelIntegral (k j) f
  let G (j : ℕ) (x : ℝ) := 6 * (F j x).re
  have hm (j : ℕ) := measurable_iteratedDeriv_cylinderAngularOffZero
    (by norm_num : (0 : ℝ) ≤ 1) hR he j
  have hDer (j : ℕ) (z : ℝ) (hz : z ≠ 0) : HasDerivAt (k j) (k (j + 1) z) z :=
    hasDerivAt_iteratedDeriv_cylinderAngularOffZero (by norm_num : (0 : ℝ) ≤ 1) hR he j hz
  have hG₀ : G 0 = frozenTail θ f := by
    funext x
    simp only [G, F, k, frozenTail, e, iteratedDeriv_zero]
  have hG₀' {x : ℝ} (hx : |x| ≤ N / 8) : HasDerivAt (G 0) (G 1 x) x := by
    have h := hasDerivAt_screenedKernelIntegral hc hC₀.le hC₁.le hB hN hx hf (hm 0) (hm 1)
      hzero hpoly 2 3 (hD₀ 1 hR e he) (hD₁ 1 hR e he) (hDer 0)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul 6
  have hG₁' {x : ℝ} (hx : |x| ≤ N / 8) : HasDerivAt (G 1) (G 2 x) x := by
    have h := hasDerivAt_screenedKernelIntegral hc hC₁.le hC₂.le hB hN hx hf (hm 1) (hm 2)
      hzero hpoly 3 4 (hD₁ 1 hR e he) (hD₂ 1 hR e he) (hDer 1)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul 6
  have hBound (j q : ℕ) {D x : ℝ} (hD : 0 ≤ D) (hx : |x| ≤ N / 8)
      (hk : ∀ z ≠ 0, ‖k j z‖ ≤ D * Real.exp (-c * |z|) / |z| ^ q)
      (hConst : 6 * (4 ^ q * D * Q) ≤ C) :
      |G j x| ≤ C * B * Real.exp (-(c / 8) * N) := by
    have hx' : |x| ≤ N / 4 := by linarith only [hx, hN]
    have h : ‖F j x‖ ≤ (4 ^ q * D * Q) * B * Real.exp (-(c / 8) * N) :=
      (screened_integral_bound hc hD hB hN hx' hf (hm j) hzero hpoly q hk).2
    calc
      _ = 6 * |(F j x).re| := by simp only [G, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      _ ≤ 6 * ((4 ^ q * D * Q) * B * Real.exp (-(c / 8) * N)) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (by norm_num)
      _ = (6 * (4 ^ q * D * Q)) * B * Real.exp (-(c / 8) * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConst hB) (Real.exp_nonneg _)
  have hConst₀ : 6 * (4 ^ (2 : ℕ) * C₀ * Q) ≤ C := by
    dsimp only [C]
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hQ) (by norm_num)
  have hConst₁ : 6 * (4 ^ (3 : ℕ) * C₁ * Q) ≤ C := by
    dsimp only [C]
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hQ) (by norm_num)
  have hD {x : ℝ} (hx : |x| ≤ N / 8) : HasDerivAt (frozenTail θ f) (G 1 x) x := by
    simpa only [hG₀] using hG₀' hx
  refine ⟨ContinuousOn.congr (fun x hx => (hG₁' hx).continuousAt.continuousWithinAt)
    (fun x hx => (hD hx).deriv), fun x hx => ?_⟩
  refine ⟨(hD hx).differentiableAt, ?_, ?_⟩
  · simpa only [hG₀] using hBound 0 2 hC₀.le hx (hD₀ 1 hR e he) hConst₀
  · rw [(hD hx).deriv]
    exact hBound 1 3 hC₁.le hx (hD₁ 1 hR e he) hConst₁

/-- The ten powers from the logarithmic radius yield the required eighth
power bound for a tail with a fourth-order source envelope. -/
theorem exists_frozenTail_eighthPower : ∃ d > 0, ∃ C > 0,
    ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ {B N u : ℝ}, 0 ≤ B → 1 ≤ N → u ∈ Icc (0 : ℝ) 1 →
    Real.exp (-d * N) ≤ u ^ (10 : ℕ) →
    ∀ {f : ℝ → ℝ}, Continuous f → (∀ y, |y| ≤ N / 2 → f y = 0) →
    (∀ y, |f y| ≤ (B * u ^ (4 : ℕ)) * (1 + |y|) ^ (4 : ℕ)) →
    ContinuousOn (deriv (frozenTail θ f)) {x : ℝ | |x| ≤ N / 8} ∧
      ∀ x : ℝ, |x| ≤ N / 8 →
        HasDerivAt (frozenTail θ f) (deriv (frozenTail θ f) x) x ∧
        |frozenTail θ f x| ≤ C * B * u ^ (8 : ℕ) ∧
        |deriv (frozenTail θ f) x| ≤ C * B * u ^ (8 : ℕ) := by
  obtain ⟨d, hd, C, hC, h⟩ := exists_frozenTail_C1
  refine ⟨d, hd, C, hC, ?_⟩
  intro θ hθ B N u hB hN hu hSmall f hf hZero hPoly
  have hAmp : 0 ≤ B * u ^ (4 : ℕ) := mul_nonneg hB (pow_nonneg hu.1 _)
  obtain ⟨hCont, hBd⟩ := h θ hθ hAmp hN hf hZero hPoly
  refine ⟨hCont, fun x hx => ?_⟩
  obtain ⟨hDeriv, hValue, hSlope⟩ := hBd x hx
  have hPower : u ^ (14 : ℕ) ≤ u ^ (8 : ℕ) := pow_le_pow_of_le_one hu.1 hu.2 (by norm_num)
  have hGain : C * (B * u ^ (4 : ℕ)) * Real.exp (-d * N) ≤ C * B * u ^ (8 : ℕ) := by
    calc
      _ ≤ C * (B * u ^ (4 : ℕ)) * u ^ (10 : ℕ) :=
        mul_le_mul_of_nonneg_left hSmall (mul_nonneg hC.le hAmp)
      _ = C * B * u ^ (14 : ℕ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower (mul_nonneg hC.le hB)
  exact ⟨hDeriv.hasDerivAt, hValue.trans hGain, hSlope.trans hGain⟩

/-- A unit central height and the global small-slope bound give the linear
height envelope on the physical frame lift. -/
theorem frameHeight_upper_of_slope {h : ℝ → ℝ} (h0 : h 0 = 1)
    (hDiff : Differentiable ℝ h) (hSlope : ∀ y, |deriv h y| ≤ 1) (y : ℝ) :
    h y ≤ 1 + |y| := by
  have hBound := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hDiff z).hasDerivAt.hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hSlope z)
    (mem_univ (0 : ℝ)) (mem_univ y)
  have hAbs : |h y - 1| ≤ |y| := by
    simpa only [Real.norm_eq_abs, h0, sub_zero, one_mul] using hBound
  linarith only [(le_abs_self (h y - 1)).trans hAbs]

/-- The fourth homogeneous jet obeys the quartic envelope used for screening. -/
theorem exteriorFourthJet_quartic {χ h a₄ : ℝ → ℝ} {ω u B : ℝ}
    (hω : ω ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hheight : ∀ y, h y ≤ 1 + |y|)
    (hjet : ∀ y, |a₄ y| ≤ B * (u * (max 1 (h y)) ^ ω) ^ (4 : ℕ)) (y : ℝ) :
    |(1 - χ y) * a₄ y| ≤ (B * u ^ (4 : ℕ)) * (1 + |y|) ^ (4 : ℕ) := by
  have hMax : max 1 (h y) ≤ 1 + |y| := max_le (le_add_of_nonneg_right (abs_nonneg _)) (hheight y)
  have hOne : 1 ≤ max 1 (h y) := le_max_left _ _
  have hRpow : (max 1 (h y)) ^ ω ≤ 1 + |y| :=
    (Real.rpow_le_rpow_of_exponent_le hOne hω.2).trans (by simpa only [Real.rpow_one] using hMax)
  have hJet := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity :
    0 ≤ u * (max 1 (h y)) ^ ω) (mul_le_mul_of_nonneg_left hRpow hu) 4) hB
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ y).2)]
  calc
    _ ≤ 1 * |a₄ y| := mul_le_mul_of_nonneg_right (by linarith only [(hχ y).1]) (abs_nonneg _)
    _ ≤ B * (u * (1 + |y|)) ^ (4 : ℕ) := by rw [one_mul]; exact (hjet y).trans hJet
    _ = _ := by rw [mul_pow, mul_assoc]

end

end DropFormation.Manuscript.AppD.Lemma02ScreenedTail
