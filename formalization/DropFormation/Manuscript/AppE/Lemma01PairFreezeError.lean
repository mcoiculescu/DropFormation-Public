import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vanishing freezing error in Lemma E.1

The logarithmic frame width in Lemma D.2 contributes a power of the
logarithm. The strict inequality `κ < 5` gives a positive power of the
rescaled radius after dividing the error by `b^κ`.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFreezeError

open Filter Set
open scoped Topology

private theorem abs_log_rpow_mul_rpow_tendsto_zero (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => |Real.log x| ^ p * x ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hLittle := isLittleO_abs_log_rpow_rpow_nhdsGT_zero p (neg_lt_zero.mpr hs)
  refine hLittle.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hxPos : 0 < x := hx
  rw [Real.rpow_neg hxPos.le, div_inv_eq_mul]

/-- A positive power of the frame scale absorbs the logarithmic window factor. -/
theorem window_polynomial_mul_rpow_tendsto_zero {ι : Type*} {l : Filter ι}
    {u M : ι → ℝ} {M₂ p s : ℝ} (hM₂ : 0 ≤ M₂) (hp : 0 ≤ p) (hs : 0 < s)
    (hu : Tendsto u l (𝓝 0)) (huPos : ∀ᶠ i in l, 0 < u i)
    (hWindow : ∀ᶠ i in l, 0 ≤ M i ∧ M i ≤ 2 * M₂ * Real.log (1 / u i)) :
    Tendsto (fun i => (1 + M i) ^ p * u i ^ s) l (𝓝 0) := by
  have huRight : Tendsto u l (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hu, huPos⟩
  have hMajorant : Tendsto
      (fun i => (1 + 2 * M₂) ^ p * (|Real.log (u i)| ^ p * u i ^ s)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((abs_log_rpow_mul_rpow_tendsto_zero p hs).comp huRight).const_mul ((1 + 2 * M₂) ^ p)
  have huSmall : ∀ᶠ i in l, u i < Real.exp (-1) := hu.eventually (gt_mem_nhds (Real.exp_pos _))
  refine squeeze_zero' ?_ ?_ hMajorant
  · filter_upwards [huPos, hWindow] with i hi hM
    exact mul_nonneg (Real.rpow_nonneg (by linarith only [hM.1]) p)
      (Real.rpow_nonneg hi.le s)
  · filter_upwards [huPos, huSmall, hWindow] with i hi hSmall hM
    have hLog : Real.log (u i) ≤ -1 := by
      have h := Real.log_le_log hi hSmall.le
      rwa [Real.log_exp] at h
    have hLogOne : 1 ≤ |Real.log (u i)| := by
      rw [abs_of_nonpos (hLog.trans (by linarith))]
      linarith only [hLog]
    have hLogReciprocal : Real.log (1 / u i) = |Real.log (u i)| := by
      rw [one_div, Real.log_inv, abs_of_nonpos (hLog.trans (by linarith))]
    have hBase : 1 + M i ≤ (1 + 2 * M₂) * |Real.log (u i)| := by
      rw [hLogReciprocal] at hM
      calc
        _ ≤ |Real.log (u i)| + 2 * M₂ * |Real.log (u i)| := add_le_add hLogOne hM.2
        _ = _ := by ring
    have hPower := Real.rpow_le_rpow (by linarith only [hM.1] : 0 ≤ 1 + M i) hBase hp
    have hCoefficient : 0 ≤ 1 + 2 * M₂ := by positivity
    rw [Real.mul_rpow hCoefficient (abs_nonneg (Real.log (u i)))] at hPower
    calc
      _ ≤ ((1 + 2 * M₂) ^ p * |Real.log (u i)| ^ p) * u i ^ s :=
        mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hi.le s)
      _ = _ := mul_assoc _ _ _

private theorem normalized_rpow_le {u b C κ : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hκ : 0 ≤ κ) (huBound : u ≤ C * b) (s : ℝ) :
    u ^ s / b ^ κ ≤ u ^ (s - κ) * C ^ κ := by
  have hRatio : u / b ≤ C := (div_le_iff₀ hb).mpr huBound
  calc
    u ^ s / b ^ κ = u ^ (s - κ) * (u / b) ^ κ := by
      rw [Real.div_rpow hu.le hb.le, ← mul_div_assoc, ← Real.rpow_add hu, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hu.le hb.le) hRatio hκ) (Real.rpow_nonneg hu.le _)

/-- The lower-order material differences have the factor `b^(5−κ)`. -/
theorem lower_order_tendsto_zero {ι : Type*} {l : Filter ι} {b : ι → ℝ} {κ : ℝ}
    (hκ : κ < 5) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => b i ^ (5 - κ)) l (𝓝 0) :=
  hb.rpow_const_nhds_zero (sub_pos.mpr hκ)

/-- The Lemma D.2 error divided by the fourth-jet scale tends to zero on
bounded frame separations under the logarithmic window bound. -/
theorem normalized_freeze_error_tendsto_zero {ι : Type*} {l : Filter ι}
    {b u M τ error : ι → ℝ} {C M₂ p α κ D K : ℝ}
    (hC : 0 ≤ C) (hM₂ : 0 ≤ M₂) (hp : 0 ≤ p) (hα : 0 ≤ α)
    (hκ₀ : 0 ≤ κ) (hκ : κ < 5) (hK : 0 ≤ K)
    (hb : Tendsto b l (𝓝 0)) (hbPos : ∀ᶠ i in l, 0 < b i)
    (huPos : ∀ᶠ i in l, 0 < u i) (huBound : ∀ᶠ i in l, u i ≤ C * b i)
    (hWindow : ∀ᶠ i in l, 0 ≤ M i ∧ M i ≤ 2 * M₂ * Real.log (1 / u i))
    (hτ : ∀ᶠ i in l, |τ i| ≤ D)
    (hError : ∀ᶠ i in l,
      |error i| ≤ K * ((1 + M i) ^ p * u i ^ (5 : ℝ) * |τ i| + u i ^ (7 : ℝ) * |τ i| ^ α)) :
    Tendsto (fun i => error i / b i ^ κ) l (𝓝 0) := by
  have hu : Tendsto u l (𝓝 0) := squeeze_zero' (huPos.mono fun _ hi => hi.le) huBound
    (by simpa only [mul_zero] using hb.const_mul C)
  have hFirst := window_polynomial_mul_rpow_tendsto_zero hM₂ hp (sub_pos.mpr hκ) hu huPos hWindow
  have hSecond := hu.rpow_const_nhds_zero (by linarith only [hκ] : 0 < 7 - κ)
  have hMajorant : Tendsto (fun i => K * ((C ^ κ * D) * ((1 + M i) ^ p * u i ^ (5 - κ)) +
      (C ^ κ * D ^ α) * u i ^ (7 - κ))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hFirst.const_mul (C ^ κ * D)).add (hSecond.const_mul (C ^ κ * D ^ α))).const_mul K
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg (error i / b i ^ κ)) ?_ hMajorant
  filter_upwards [hbPos, huPos, huBound, hWindow, hτ, hError] with i hbi hui hubi hMi hτi hei
  have hP : 0 ≤ (1 + M i) ^ p := Real.rpow_nonneg (by linarith only [hMi.1]) p
  have hFive := normalized_rpow_le hui hbi hκ₀ hubi 5
  have hSeven := normalized_rpow_le hui hbi hκ₀ hubi 7
  have hFiveTerm : (1 + M i) ^ p * (u i ^ (5 : ℝ) / b i ^ κ) * |τ i| ≤
      (C ^ κ * D) * ((1 + M i) ^ p * u i ^ (5 - κ)) := by
    calc
      _ ≤ ((1 + M i) ^ p * (u i ^ (5 - κ) * C ^ κ)) * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFive hP) hτi (abs_nonneg _)
          (mul_nonneg hP (mul_nonneg (Real.rpow_nonneg hui.le _) (Real.rpow_nonneg hC _)))
      _ = _ := by ring
  have hSevenTerm : u i ^ (7 : ℝ) / b i ^ κ * |τ i| ^ α ≤
      (C ^ κ * D ^ α) * u i ^ (7 - κ) := by
    have hSeparation := Real.rpow_le_rpow (abs_nonneg (τ i)) hτi hα
    calc
      _ ≤ (u i ^ (7 - κ) * C ^ κ) * D ^ α :=
        mul_le_mul hSeven hSeparation (Real.rpow_nonneg (abs_nonneg (τ i)) _)
          (mul_nonneg (Real.rpow_nonneg hui.le _) (Real.rpow_nonneg hC _))
      _ = _ := by ring
  change |error i / b i ^ κ| ≤ _
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hbi κ)]
  calc
    _ ≤ (K * ((1 + M i) ^ p * u i ^ (5 : ℝ) * |τ i| + u i ^ (7 : ℝ) * |τ i| ^ α)) / b i ^ κ :=
      div_le_div_of_nonneg_right hei (Real.rpow_nonneg hbi.le κ)
    _ = K * ((1 + M i) ^ p * (u i ^ (5 : ℝ) / b i ^ κ) * |τ i| +
        (u i ^ (7 : ℝ) / b i ^ κ) * |τ i| ^ α) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hFiveTerm hSevenTerm) hK

end DropFormation.Manuscript.AppE.Lemma01PairFreezeError
