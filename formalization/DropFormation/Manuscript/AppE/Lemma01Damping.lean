import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The weighted reaction estimate in the proof of Lemma E.1, from the definition
of the weight through the comparison with the mean height of the two labels.
It uses exact rational inequalities for the stated bootstrap bounds.
-/

namespace DropFormation.Manuscript.AppE.Lemma01Damping

/-- The factor applied to the fourth-jet difference at the first label,
    as a function of its minimum-to-height ratio. -/
noncomputable def weight (u : ℝ) : ℝ :=
  Real.exp (-32 * (1 - u))

theorem weight_bounds (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    weight u ∈ Set.Icc (Real.exp (-32)) 1 := by
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
  · linarith [hu.1]
  · linarith [hu.2]

/-- The contribution of the logarithm of the weight in the clock
    whose rate in scalar time is the reciprocal height. -/
noncomputable def logWeightRate (Q s e u : ℝ) : ℝ :=
  -32 * (s + (1 + e) * u - Q * u ^ 2)

theorem logWeight_hasDerivAt (m H : ℝ → ℝ) (t Q s e : ℝ)
    (hH : 0 < H t) (hm : HasDerivAt m (-s) t)
    (hh : HasDerivAt H (1 - Q * (m t / H t) + e) t) :
    HasDerivAt (fun v => Real.log (weight (m v / H v)))
      (logWeightRate Q s e (m t / H t) / H t) t := by
  have hu := hm.fun_div hh (ne_of_gt hH)
  have h := HasDerivAt.const_mul (-32) (HasDerivAt.const_sub 1 hu)
  have hRate :
      -32 * (-((-s * H t - m t * (1 - Q * (m t / H t) + e)) / H t ^ 2)) =
        logWeightRate Q s e (m t / H t) / H t := by
    unfold logWeightRate
    field_simp [ne_of_gt hH]
    ring
  simpa only [hRate, weight, Real.log_exp] using h

/-- The lower bound for χ+p used at both endpoints of the weight estimate. -/
theorem chi_add_p_lower (qInf p : ℝ)
    (hqInf : (142557838419 : ℝ) / 100000000000 < qInf)
    (hp : |p| ≤ (3 : ℝ) / 200) :
    (4105 : ℝ) / 10000 ≤ qInf - 1 + p := by
  have hpLower := (abs_le.mp hp).1
  linarith

/-- The provisional scalar bootstrap supplies the endpoint bound. -/
theorem chi_add_p_lower_of_bootstrap (qInf p ηp μ σ : ℝ)
    (hqInf : (142557838419 : ℝ) / 100000000000 < qInf)
    (hηp : 0 ≤ ηp) (hηpBound : ηp ≤ 3 * μ / 20)
    (hμ : 0 ≤ μ) (hμBound : μ ≤ 1 / 100) (hσ : 0 ≤ σ)
    (hp : |p| ≤ ηp * Real.exp (-(μ * σ))) :
    (4105 : ℝ) / 10000 ≤ qInf - 1 + p := by
  have hDecay : Real.exp (-(μ * σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ hσ))
  have hpBound : |p| ≤ 3 / 200 := by
    calc
      |p| ≤ ηp * Real.exp (-(μ * σ)) := hp
      _ ≤ ηp := mul_le_of_le_one_right hηp hDecay
      _ ≤ 3 / 200 := by linarith only [hηpBound, hμBound]
  exact chi_add_p_lower qInf p hqInf hpBound

/-- The exponent on the mean height belongs to (1,3) at the fixed
    Hölder exponent 1/2. -/
theorem meanHeightExponent_mem_Ioo (δ : ℝ)
    (hδLower : (21748717006384 : ℝ) / 10000000000000 < δ)
    (hδUpper : δ < (21748717006661 : ℝ) / 10000000000000) :
    4 * (3 - δ) - δ * (1 / 2) ∈ Set.Ioo (1 : ℝ) 3 := by
  change 1 < 4 * (3 - δ) - δ * (1 / 2) ∧ 4 * (3 - δ) - δ * (1 / 2) < 3
  constructor <;> linarith

/-- The coefficient of the weighted difference before changing the
    denominator from the first height to the mean height. -/
noncomputable def baseReaction (q Q s e u : ℝ) : ℝ :=
  (11 - q) * (1 + e) - (10 - q) * Q * u + logWeightRate Q s e u

theorem reaction_from_weights (q Q s e u : ℝ) :
    (11 - 10 * (Q * u) + 11 * e) - q * (1 - Q * u + e) +
        logWeightRate Q s e u = baseReaction q Q s e u := by
  unfold baseReaction
  ring

/-- The quadratic reaction is bounded by the affine interpolation
    of its endpoint values. The difference is 32 Q u (1 - u). -/
theorem baseReaction_le_chord (q Q s e u : ℝ) (hQ : 0 ≤ Q)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    baseReaction q Q s e u ≤
      (1 - u) * baseReaction q Q s e 0 + u * baseReaction q Q s e 1 := by
  have hDifference := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hQ)
    (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  unfold baseReaction logWeightRate
  linarith only [hDifference]

/-- Exact damping margin from the two endpoints under the closure bound
    |e| ≤ .0025 and the bootstrap lower bound on χ+p. -/
theorem baseReaction_damping (q Q s e ec u : ℝ)
    (hq : q ∈ Set.Icc (1 : ℝ) 3) (hQ : 0 ≤ Q)
    (hRatio : Q = 1 + s + ec) (hs : (4105 : ℝ) / 10000 ≤ s)
    (he : |e| ≤ (1 : ℝ) / 400) (hc : |ec| ≤ (1 : ℝ) / 400)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    baseReaction q Q s e u ≤ -(7 : ℝ) / 4 := by
  have ⟨heLower, heUpper⟩ := abs_le.mp he
  have hcUpper := (abs_le.mp hc).2
  have hZero : baseReaction q Q s e 0 ≤ -(7 : ℝ) / 4 := by
    have hProduct : (11 - q) * (1 + e) ≤ 10 * ((401 : ℝ) / 400) :=
      mul_le_mul (by linarith [hq.1]) (by linarith)
        (by linarith) (by norm_num)
    unfold baseReaction logWeightRate
    linarith only [hProduct, hs]
  have hOne : baseReaction q Q s e 1 ≤ -(7 : ℝ) / 4 := by
    have hLead : 7 * ((4105 : ℝ) / 10000) ≤ (10 - q) * s :=
      mul_le_mul (by linarith [hq.2]) hs (by norm_num)
        (by linarith [hq.2])
    have hErr : (21 + q) * (-e) ≤ 24 * ((1 : ℝ) / 400) := by
      calc
        _ ≤ (21 + q) * (1 / 400) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hq.1])
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hq.2]) (by norm_num)
    have hCenter : (22 + q) * ec ≤ 25 * ((1 : ℝ) / 400) := by
      calc
        _ ≤ (22 + q) * (1 / 400) :=
          mul_le_mul_of_nonneg_left hcUpper (by linarith [hq.1])
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hq.2]) (by norm_num)
    unfold baseReaction logWeightRate
    rw [hRatio]
    linarith only [hLead, hErr, hCenter]
  have hChord := baseReaction_le_chord q Q s e u hQ hu
  have hFirst := mul_le_mul_of_nonneg_left hZero (sub_nonneg.mpr hu.2)
  have hSecond := mul_le_mul_of_nonneg_left hOne hu.1
  linarith only [hChord, hFirst, hSecond]

/-- The clock-rate correction from replacing the first height with
    the pair's mean height in the denominator. -/
noncomputable def pairAdjustment (q r G₁ G₂ : ℝ) : ℝ :=
  q * (G₁ - (G₁ + G₂) / (1 + r))

/-- The logarithm of the ratio of the old and new height factors gives
    the pair adjustment in the first-label clock. -/
theorem pairAdjustment_hasDerivAt (H₁ H₂ : ℝ → ℝ) (t q G₁ G₂ : ℝ)
    (h₁ : 0 < H₁ t) (h₂ : 0 < H₂ t)
    (hg₁ : HasDerivAt H₁ G₁ t) (hg₂ : HasDerivAt H₂ G₂ t) :
    HasDerivAt
      (fun v => q * (Real.log (H₁ v) - Real.log ((H₁ v + H₂ v) / 2)))
      (pairAdjustment q (H₂ t / H₁ t) G₁ G₂ / H₁ t) t := by
  have hSum : 0 < H₁ t + H₂ t := add_pos h₁ h₂
  have hMeanPos : 0 < (H₁ t + H₂ t) / 2 := half_pos hSum
  have hMean := (HasDerivAt.fun_add hg₁ hg₂).div_const 2
  have hLogMean := HasDerivAt.log hMean (ne_of_gt hMeanPos)
  have hLogFirst := HasDerivAt.log hg₁ (ne_of_gt h₁)
  have h := HasDerivAt.const_mul q (HasDerivAt.fun_sub hLogFirst hLogMean)
  have hRate : q * (G₁ / H₁ t - ((G₁ + G₂) / 2) / ((H₁ t + H₂ t) / 2)) =
      pairAdjustment q (H₂ t / H₁ t) G₁ G₂ / H₁ t := by
    have hRatio : 0 < 1 + H₂ t / H₁ t := add_pos one_pos (div_pos h₂ h₁)
    unfold pairAdjustment
    field_simp [ne_of_gt h₁, ne_of_gt hSum, ne_of_gt hRatio]
  simpa only [hRate] using h

/-- The tension is the same at both labels and at the minimum. -/
theorem commonTension (T m H₁ H₂ : ℝ) (hm : m ≠ 0) (h₁ : H₁ ≠ 0) (h₂ : H₂ ≠ 0) :
    (T / m) * (m / H₁) = (T / H₂) * (H₂ / H₁) := by
  field_simp

/-- On the short arcs of Appendix E, the change in the coefficient has
    absolute value less than .1. Here r is the ratio H₂/H₁. -/
theorem pairAdjustment_small (q r θ₁ θ₂ e₁ e₂ : ℝ)
    (hq : q ∈ Set.Icc (1 : ℝ) 3)
    (hr : |r - 1| ≤ (1 : ℝ) / 100)
    (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) (3 / 2))
    (hTension : θ₁ = θ₂ * r)
    (he₁ : |e₁| ≤ (1 : ℝ) / 400)
    (he₂ : |e₂| ≤ (1 : ℝ) / 400) :
    |pairAdjustment q r (1 - θ₁ + e₁) (1 - θ₂ + e₂)| < (1 : ℝ) / 10 := by
  have ⟨hrLower, hrUpper⟩ := abs_le.mp hr
  have hrPos : 0 < r := by linarith
  have hDen : 0 < 1 + r := by linarith
  have hθLow : 0 ≤ θ₂ * (1 + r) := mul_nonneg hθ₂.1 (le_of_lt hDen)
  have hθHigh : θ₂ * (1 + r) ≤ (3 / 2 : ℝ) * (201 / 100) :=
    mul_le_mul hθ₂.2 (by linarith) (le_of_lt hDen) (by norm_num)
  have hSlope : |1 - θ₂ * (1 + r)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hGeom : |r - 1| * |1 - θ₂ * (1 + r)| ≤ 3 / 100 := by
    calc
      _ ≤ ((1 : ℝ) / 100) * 3 :=
        mul_le_mul hr hSlope (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hrAbs : |r| ≤ (101 : ℝ) / 100 := by
    rw [abs_of_pos hrPos]
    linarith
  have hClosure : |r| * |e₁| ≤ ((101 : ℝ) / 100) * (1 / 400) :=
    mul_le_mul hrAbs he₁ (abs_nonneg _) (by norm_num)
  have hNumerator :
      r * (1 - θ₁ + e₁) - (1 - θ₂ + e₂) =
        (r - 1) * (1 - θ₂ * (1 + r)) + r * e₁ - e₂ := by
    rw [hTension]
    ring
  have hNumAbs : |r * (1 - θ₁ + e₁) - (1 - θ₂ + e₂)| ≤ (1 : ℝ) / 25 := by
    rw [hNumerator, sub_eq_add_neg]
    calc
      _ ≤ |(r - 1) * (1 - θ₂ * (1 + r)) + r * e₁| + |-e₂| := abs_add_le _ _
      _ ≤ |(r - 1) * (1 - θ₂ * (1 + r))| + |r * e₁| + |e₂| := by
        rw [abs_neg]
        linarith only [abs_add_le ((r - 1) * (1 - θ₂ * (1 + r))) (r * e₁)]
      _ ≤ (1 : ℝ) / 25 := by
        simp only [abs_mul]
        linarith only [hGeom, hClosure, he₂]
  have hAdjust (G₁ G₂ : ℝ) : pairAdjustment q r G₁ G₂ = q * (r * G₁ - G₂) / (1 + r) := by
    unfold pairAdjustment
    field_simp [ne_of_gt hDen]
    ring
  rw [hAdjust, abs_div, abs_mul, abs_of_pos hDen, abs_of_nonneg (by linarith [hq.1] : 0 ≤ q)]
  apply (div_lt_iff₀ hDen).2
  have hNum : q * |r * (1 - θ₁ + e₁) - (1 - θ₂ + e₂)| ≤ 3 * ((1 : ℝ) / 25) :=
    mul_le_mul hq.2 hNumAbs (abs_nonneg _) (by norm_num)
  linarith only [hNum, hrLower]

/-- The resulting reaction coefficient in the mean-height normalization
    is strictly less than minus one. -/
theorem pairReaction_damping (q Q s e₁ e₂ ec u r θ₂ : ℝ)
    (hq : q ∈ Set.Icc (1 : ℝ) 3) (hQ : 0 ≤ Q)
    (hRatio : Q = 1 + s + ec) (hs : (4105 : ℝ) / 10000 ≤ s)
    (he₁ : |e₁| ≤ (1 : ℝ) / 400) (he₂ : |e₂| ≤ (1 : ℝ) / 400)
    (hc : |ec| ≤ (1 : ℝ) / 400) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hr : |r - 1| ≤ (1 : ℝ) / 100) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) (3 / 2))
    (hTension : Q * u = θ₂ * r) :
    baseReaction q Q s e₁ u + pairAdjustment q r (1 - Q * u + e₁) (1 - θ₂ + e₂) < -1 := by
  have hBase := baseReaction_damping q Q s e₁ ec u hq hQ hRatio hs he₁ hc hu
  have hPair := pairAdjustment_small q r (Q * u) θ₂ e₁ e₂ hq hr hθ₂ hTension he₁ he₂
  linarith only [hBase, (abs_lt.mp hPair).2]

end DropFormation.Manuscript.AppE.Lemma01Damping
