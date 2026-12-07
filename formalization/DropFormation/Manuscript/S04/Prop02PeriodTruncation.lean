import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S04.Lemma01Signed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Period truncation in Proposition 4.2

Integration by parts in the signed label splits the chart integral into the
unperturbed integral, an endpoint term, the linear response, and the residual.
This is the period truncation in `reference/manuscript/similarity.tex` at
lines 254–262 and the radius estimate used at lines 269–271.
-/

open MeasureTheory Set Filter
open scoped Interval

namespace DropFormation.Manuscript.S04.Prop02PeriodTruncation

/-- The chart integral after writing its position as the signed label times `1 + F`. -/
theorem chart_integral_eq {a b : ℝ} {g g' S S' F : ℝ → ℝ}
    (hg : ∀ y ∈ [[a, b]], HasDerivWithinAt g (g' y) [[a, b]] y)
    (hS : ∀ y ∈ [[a, b]], HasDerivWithinAt S (S' y) [[a, b]] y)
    (hg' : IntervalIntegrable g' volume a b) (hS' : IntervalIntegrable S' volume a b)
    (hF : ∀ y ∈ [[a, b]], S y = y * (1 + F y)) :
    (∫ y in a..b, g y * S' y) = (∫ y in a..b, g y) +
      (g b * (b * F b) - g a * (a * F a)) - ∫ y in a..b, (y * g' y) * F y := by
  let E : ℝ → ℝ := fun y => S y - y
  let E' : ℝ → ℝ := fun y => S' y - 1
  have hE (y : ℝ) (hy : y ∈ [[a, b]]) : HasDerivWithinAt E (E' y) [[a, b]] y :=
    (hS y hy).sub (hasDerivWithinAt_id y _)
  have hE' : IntervalIntegrable E' volume a b := hS'.sub intervalIntegrable_const
  have hEg : ContinuousOn g [[a, b]] := fun y hy => (hg y hy).continuousWithinAt
  have hEeq (y : ℝ) (hy : y ∈ [[a, b]]) : E y = y * F y := by
    simp only [E, hF y hy]
    ring
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hg hE hg' hE'
  have hProd : IntervalIntegrable (fun y => g y * E' y) volume a b :=
    hE'.continuousOn_mul hEg
  calc
    _ = ∫ y in a..b, (g y + g y * E' y) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [E']
      ring
    _ = (∫ y in a..b, g y) + ∫ y in a..b, g y * E' y :=
      intervalIntegral.integral_add hEg.intervalIntegrable hProd
    _ = _ := by
      rw [hParts, hEeq a left_mem_uIcc, hEeq b right_mem_uIcc]
      have h := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) (f := fun y => g' y * E y)
        (g := fun y => (y * g' y) * F y) (fun y hy => by
          change g' y * E y = (y * g' y) * F y
          rw [hEeq y hy]
          ring)
      rw [h]
      ring

section Tails

private theorem integrableOn_abs_rpow_two_tails {Y ν : ℝ} (hY : 0 < Y) (hν : 0 < ν) :
    IntegrableOn (fun y : ℝ => |y| ^ (-1 - ν)) (Iic (-Y) ∪ Ioi Y) := by
  have hRightPow : IntegrableOn (fun y : ℝ => y ^ (-1 - ν)) (Ioi Y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hY
  have hRight : IntegrableOn (fun y : ℝ => |y| ^ (-1 - ν)) (Ioi Y) :=
    hRightPow.congr_fun (fun y hy => by rw [abs_of_pos (hY.trans hy)]) measurableSet_Ioi
  have hLeft : IntegrableOn (fun y : ℝ => |y| ^ (-1 - ν)) (Iic (-Y)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let neg : MeasurableEmbedding fun y : ℝ => -y := (Homeomorph.neg ℝ).measurableEmbedding
    rw [neg.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_neg]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hRight
  exact hLeft.union hRight

private theorem integral_abs_rpow_two_tails {Y ν : ℝ} (hY : 0 < Y) (hν : 0 < ν) :
    (∫ y in Iic (-Y) ∪ Ioi Y, |y| ^ (-1 - ν)) = (2 / ν) * Y ^ (-ν) := by
  have hInt := integrableOn_union.mp (integrableOn_abs_rpow_two_tails hY hν)
  have hRight : (∫ y in Ioi Y, |y| ^ (-1 - ν)) = Y ^ (-ν) / ν := by
    calc
      _ = ∫ y in Ioi Y, y ^ (-1 - ν) :=
        setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos (hY.trans hy)])
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hY, show -1 - ν + 1 = -ν by ring]
        rw [neg_div_neg_eq]
  have hLeft : (∫ y in Iic (-Y), |y| ^ (-1 - ν)) = Y ^ (-ν) / ν := by
    calc
      _ = ∫ y in Iic (-Y), (-y) ^ (-1 - ν) :=
        setIntegral_congr_fun measurableSet_Iic (fun y hy => by
          rw [abs_of_nonpos ((mem_Iic.mp hy).trans (neg_nonpos.mpr hY.le))])
      _ = ∫ y in Ioi Y, y ^ (-1 - ν) := by
        simpa only [neg_neg] using integral_comp_neg_Iic (-Y) (fun y : ℝ => y ^ (-1 - ν))
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hY, show -1 - ν + 1 = -ν by ring]
        rw [neg_div_neg_eq]
  rw [setIntegral_union (Iic_disjoint_Ioi (by linarith)) measurableSet_Ioi hInt.1 hInt.2,
    hLeft, hRight]
  ring

/-- Any measurable subset outside the inner interval inherits the two-sided tail bound. -/
theorem abs_setIntegral_le_power_tail {s : Set ℝ} {g : ℝ → ℝ} {Y ν C : ℝ}
    (hs : MeasurableSet s) (hY : 0 < Y) (hν : 0 < ν) (hC : 0 ≤ C)
    (hdom : s ⊆ Iic (-Y) ∪ Ioi Y) (hg : Measurable g)
    (hbound : ∀ y ∈ s, |g y| ≤ C * |y| ^ (-1 - ν)) :
    |∫ y in s, g y| ≤ C * ((2 / ν) * Y ^ (-ν)) := by
  have hBig : IntegrableOn (fun y : ℝ => C * |y| ^ (-1 - ν)) (Iic (-Y) ∪ Ioi Y) :=
    (integrableOn_abs_rpow_two_tails hY hν).const_mul C
  have hIntegrable : IntegrableOn g s := by
    refine (hBig.mono_set hdom).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with y hy
    simpa [Real.norm_eq_abs] using hbound y hy
  calc
    _ ≤ ∫ y in s, |g y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in s, C * |y| ^ (-1 - ν) :=
      setIntegral_mono_on hIntegrable.abs (hBig.mono_set hdom) hs hbound
    _ ≤ ∫ y in Iic (-Y) ∪ Ioi Y, C * |y| ^ (-1 - ν) := by
      apply setIntegral_mono_set hBig
      · exact Eventually.of_forall fun y => mul_nonneg hC (Real.rpow_nonneg (abs_nonneg y) _)
      · exact Eventually.of_forall hdom
    _ = _ := by rw [integral_const_mul, integral_abs_rpow_two_tails hY hν]

private theorem radius_le_abs_of_mem_two_tails {Y y : ℝ} (hy : y ∈ Iic (-Y) ∪ Ioi Y) :
    Y ≤ |y| :=
  hy.elim (fun h => (le_neg.mpr h).trans (neg_le_abs _))
    (fun h => (mem_Ioi.mp h).le.trans (le_abs_self _))

/-- Replacing the truncated integral by the full-line integral costs only its tails. -/
theorem abs_sub_intervalIntegral_le_power_tail {g : ℝ → ℝ} {a b Y ν C : ℝ}
    (ha : a ≤ -Y) (hb : Y ≤ b) (hY : 0 < Y) (hν : 0 < ν) (hC : 0 ≤ C)
    (hg : Integrable g) (hgm : Measurable g)
    (hbound : ∀ y : ℝ, 0 < |y| → |g y| ≤ C * |y| ^ (-1 - ν)) :
    |(∫ y in a..b, g y) - ∫ y : ℝ, g y| ≤ C * ((2 / ν) * Y ^ (-ν)) := by
  have hab : a ≤ b := by linarith
  have hdom : (Ioc a b)ᶜ ⊆ Iic (-Y) ∪ Ioi Y := by
    intro y hy
    by_cases hya : y ≤ a
    · exact Or.inl (hya.trans ha)
    · exact Or.inr (hb.trans_lt (lt_of_not_ge (fun hyb => hy ⟨lt_of_not_ge hya, hyb⟩)))
  have hTail := abs_setIntegral_le_power_tail measurableSet_Ioc.compl hY hν hC hdom hgm
    (fun y hy => hbound y (hY.trans_le (radius_le_abs_of_mem_two_tails (hdom hy))))
  rw [intervalIntegral.integral_of_le hab, ← integral_add_compl (s := Ioc a b) measurableSet_Ioc hg]
  have hSub : (∫ y in Ioc a b, g y) - ((∫ y in Ioc a b, g y) + ∫ y in (Ioc a b)ᶜ, g y) =
      -(∫ y in (Ioc a b)ᶜ, g y) := by ring
  rw [hSub, abs_neg]
  exact hTail

/-- The full-line integral of the capped power is finite and has an explicit value. -/
theorem integrable_integral_capped_power {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun y : ℝ => (max 1 |y|) ^ (-1 - ν)) ∧
      (∫ y : ℝ, (max 1 |y|) ^ (-1 - ν)) = 2 + 2 / ν := by
  let w : ℝ → ℝ := fun y => (max 1 |y|) ^ (-1 - ν)
  let I : Set ℝ := Ioc (-1) 1
  have hI : MeasurableSet I := measurableSet_Ioc
  have hEqI (y : ℝ) (hy : y ∈ I) : w y = 1 := by
    have hAbs : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2⟩
    simp [w, max_eq_left hAbs]
  have hLoc : IntegrableOn w I := by
    have hConst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        intervalIntegrable_const
    exact hConst.congr_fun (fun y hy => (hEqI y hy).symm) hI
  have hEqOut (y : ℝ) (hy : y ∈ Iᶜ) : w y = |y| ^ (-1 - ν) := by
    change y ∈ (Ioc (-1) 1)ᶜ at hy
    rw [compl_Ioc] at hy
    simp only [w, max_eq_right (radius_le_abs_of_mem_two_tails hy)]
  have hTail : IntegrableOn w Iᶜ := by
    have hTail' : IntegrableOn (fun y : ℝ => |y| ^ (-1 - ν)) Iᶜ := by
      simpa only [I, compl_Ioc] using integrableOn_abs_rpow_two_tails zero_lt_one hν
    exact hTail'.congr_fun (fun y hy => (hEqOut y hy).symm) hI.compl
  have hInt : Integrable w := by
    rw [← integrableOn_univ, ← union_compl_self I]
    exact hLoc.union hTail
  refine ⟨hInt, ?_⟩
  change (∫ y : ℝ, w y) = _
  have hInner : (∫ y in I, w y) = 2 := by
    rw [setIntegral_congr_fun hI hEqI]
    change (∫ _ : ℝ in Ioc (-1) 1, (1 : ℝ)) = 2
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hOuter : (∫ y in Iᶜ, w y) = 2 / ν := by
    calc
      _ = ∫ y in Iᶜ, |y| ^ (-1 - ν) := setIntegral_congr_fun hI.compl hEqOut
      _ = _ := by
        simpa only [I, compl_Ioc, Real.one_rpow, mul_one] using
          integral_abs_rpow_two_tails zero_lt_one hν
  rw [← integral_add_compl hI hInt, hInner, hOuter]

/-- A full-line perturbation dominated by the capped power has a finite integral. -/
theorem integrable_abs_integral_le_capped_power {g : ℝ → ℝ} {ν C : ℝ}
    (hν : 0 < ν) (hgm : Measurable g)
    (hG : ∀ y : ℝ, |g y| ≤ C * (max 1 |y|) ^ (-1 - ν)) :
    Integrable g ∧ |∫ y : ℝ, g y| ≤ C * (2 + 2 / ν) := by
  obtain ⟨hwi, hw⟩ := integrable_integral_capped_power hν
  have hCi := hwi.const_mul C
  have hi : Integrable g := hCi.mono' hgm.aestronglyMeasurable <|
    Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hG y
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  calc
    _ ≤ ∫ y : ℝ, C * (max 1 |y|) ^ (-1 - ν) :=
      integral_mono hi.abs hCi hG
    _ = _ := by rw [integral_const_mul, hw]

/-- On the whole line the Japanese bracket is at most `sqrt 2` times the capped label. -/
theorem rpow_japaneseBracket_le_capped_power {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    Real.sqrt (1 + y ^ 2) ^ θ ≤ (Real.sqrt 2) ^ θ * (max 1 |y|) ^ θ := by
  let m := max 1 |y|
  have hm : 0 ≤ m := zero_le_one.trans (le_max_left _ _)
  have hy : y ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have hOne : (1 : ℝ) ≤ m ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ m from le_max_left _ _) 2
  have hs : Real.sqrt (1 + y ^ 2) ≤ Real.sqrt 2 * m := by
    calc
      _ ≤ Real.sqrt (2 * m ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hm]
  rw [← Real.mul_rpow (Real.sqrt_nonneg _) hm]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hs hθ

/-- The two real-power expressions for the Japanese bracket agree. -/
theorem rpow_japaneseBracket_eq (θ y : ℝ) :
    Real.sqrt (1 + y ^ 2) ^ θ = (1 + y ^ 2) ^ (θ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + y ^ 2)]
  congr 1
  ring

/-- A finite integral with the truncated power envelope is bounded by its full-line norm. -/
theorem abs_intervalIntegral_le_two_capped_powers {a b ν τ θ P Q : ℝ} {R : ℝ → ℝ}
    (hab : a ≤ b) (hτ : τ < ν) (hθ : θ < ν) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hRm : Measurable R)
    (hR : ∀ y ∈ Icc a b, |R y| ≤ P * (max 1 |y|) ^ (-1 - (ν - τ)) +
      Q * (max 1 |y|) ^ (-1 - (ν - θ))) :
    IntervalIntegrable R volume a b ∧
      |∫ y in a..b, R y| ≤ P * (2 + 2 / (ν - τ)) + Q * (2 + 2 / (ν - θ)) := by
  let wτ : ℝ → ℝ := fun y => (max 1 |y|) ^ (-1 - (ν - τ))
  let wθ : ℝ → ℝ := fun y => (max 1 |y|) ^ (-1 - (ν - θ))
  let w : ℝ → ℝ := fun y => P * wτ y + Q * wθ y
  obtain ⟨hτi, hτeq⟩ := integrable_integral_capped_power (sub_pos.mpr hτ)
  obtain ⟨hθi, hθeq⟩ := integrable_integral_capped_power (sub_pos.mpr hθ)
  have hPi : Integrable (fun y => P * wτ y) := hτi.const_mul P
  have hQi : Integrable (fun y => Q * wθ y) := hθi.const_mul Q
  have hWi : Integrable w := hPi.add hQi
  have hWpos (y : ℝ) : 0 ≤ w y := by
    dsimp only [w, wτ, wθ]
    positivity
  have hRi : IntegrableOn R (Ioc a b) := by
    exact hWi.integrableOn.mono' hRm.aestronglyMeasurable <| (ae_restrict_mem measurableSet_Ioc).mono
      (fun y hy => by simpa only [Real.norm_eq_abs] using hR y (Ioc_subset_Icc_self hy))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hRi, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ y in Ioc a b, |R y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioc a b, w y :=
      setIntegral_mono_on hRi.abs hWi.integrableOn measurableSet_Ioc
        (fun y hy => hR y (Ioc_subset_Icc_self hy))
    _ ≤ ∫ y : ℝ, w y := setIntegral_le_integral hWi (Eventually.of_forall hWpos)
    _ = _ := by
      dsimp only [w]
      rw [integral_add hPi hQi, integral_const_mul, integral_const_mul]
      change P * (∫ y, (max 1 |y|) ^ (-1 - (ν - τ))) +
        Q * (∫ y, (max 1 |y|) ^ (-1 - (ν - θ))) = _
      rw [hτeq, hθeq]

end Tails

private theorem abs_chart_endpoint_le {g F : ℝ → ℝ} {y Y ν C A : ℝ}
    (hY : 0 < Y) (hy : Y ≤ |y|) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hg : |g y| ≤ C * (max 1 |y|) ^ (-1 - ν)) (hF : |F y| ≤ A) :
    |g y * (y * F y)| ≤ C * A * Y ^ (-ν) := by
  have hy0 : 0 < |y| := hY.trans_le hy
  have hPow : |y| ^ (-1 - ν) * |y| = |y| ^ (-ν) := by
    rw [← Real.rpow_add_one hy0.ne', show -1 - ν + 1 = -ν by ring]
  have hgRaw : |g y| ≤ C * |y| ^ (-1 - ν) := hg.trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy0 (le_max_right _ _) (by linarith)) hC
  calc
    _ = (|g y| * |y|) * |F y| := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ (C * |y| ^ (-1 - ν) * |y|) * A :=
      mul_le_mul (mul_le_mul_of_nonneg_right hgRaw (abs_nonneg _)) hF (abs_nonneg _)
        (by positivity)
    _ = C * A * |y| ^ (-ν) := by rw [mul_assoc C, hPow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hY hy (neg_nonpos.mpr hν))
      (mul_nonneg hC hA)

/-- The normalized chart ratio inherits the bound from the upper slope. -/
theorem abs_chart_ratio_le {S F : ℝ → ℝ} {y A : ℝ} (hA : 0 ≤ A)
    (hS : |S y| ≤ A * |y|) (hF : S y = y * (1 + F y)) (hZero : y = 0 → F y = 0) :
    |F y| ≤ 1 + A := by
  by_cases hy : y = 0
  · rw [hZero hy, abs_zero]
    linarith
  · rw [hF, abs_mul, mul_comm A] at hS
    have h := (mul_le_mul_iff_of_pos_left (abs_pos.mpr hy)).mp hS
    calc
      _ = |1 + F y - 1| := by congr 1; ring
      _ ≤ |1 + F y| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ _ := by rw [abs_one, add_comm 1 A]; linarith

private theorem capped_power_mul {y ν τ : ℝ} :
    (max 1 |y|) ^ (-1 - ν) * (max 1 |y|) ^ τ = (max 1 |y|) ^ (-1 - (ν - τ)) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le (le_max_left _ _))]
  congr 1
  ring

/-- The absolute linear response is bounded by the product of its two power envelopes. -/
theorem abs_linear_response_le_capped_power {g' B : ℝ → ℝ} {ν τ C D : ℝ}
    (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG' : ∀ y : ℝ, |y * g' y| ≤ C * (max 1 |y|) ^ (-1 - ν))
    (hB : ∀ y : ℝ, |B y| ≤ D * |y| ^ τ) (y : ℝ) :
    |(y * g' y) * B y| ≤ (C * D) * (max 1 |y|) ^ (-1 - (ν - τ)) := by
  have hAbsPower : |y| ^ τ ≤ (max 1 |y|) ^ τ :=
    Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hτ
  calc
    _ = |y * g' y| * |B y| := abs_mul _ _
    _ ≤ (C * (max 1 |y|) ^ (-1 - ν)) * (D * (max 1 |y|) ^ τ) :=
      mul_le_mul (hG' y) ((hB y).trans (mul_le_mul_of_nonneg_left hAbsPower hD))
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [← capped_power_mul (y := y) (ν := ν) (τ := τ)]
      ring

/-- Truncation of the signed-label chart, measured against the full-line profile
integral and the full-line linear response. The four terms control the endpoint,
the omitted profile tail, the omitted response tail, and the two residual weights. -/
theorem abs_chart_integral_sub_full_le {a b Y ν τ θ C A D P Q : ℝ} {g g' S S' F B : ℝ → ℝ}
    (ha : a ≤ -Y) (hb : Y ≤ b) (hY : 0 < Y) (hν : 0 < ν)
    (hτ0 : 0 ≤ τ) (hτ : τ < ν) (hθ0 : 0 ≤ θ) (hθ : θ < ν)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hg : ∀ y ∈ [[a, b]], HasDerivWithinAt g (g' y) [[a, b]] y)
    (hS : ∀ y ∈ [[a, b]], HasDerivWithinAt S (S' y) [[a, b]] y)
    (hg' : IntervalIntegrable g' volume a b) (hS' : IntervalIntegrable S' volume a b)
    (hgm : Measurable g) (hg'm : Measurable g') (hFm : Measurable F) (hBm : Measurable B)
    (hF : ∀ y ∈ [[a, b]], S y = y * (1 + F y)) (hFA : ∀ y ∈ [[a, b]], |F y| ≤ A)
    (hG : ∀ y : ℝ, |g y| + |y * g' y| ≤ C * (max 1 |y|) ^ (-1 - ν))
    (hB : ∀ y : ℝ, |B y| ≤ D * |y| ^ τ)
    (hR : ∀ y ∈ [[a, b]], |F y + B y| ≤ P * |y| ^ τ + Q * Real.sqrt (1 + y ^ 2) ^ θ) :
    |(∫ y in a..b, g y * S' y) - (∫ y : ℝ, g y) - (∫ y : ℝ, (y * g' y) * B y)| ≤
      2 * (C * A * Y ^ (-ν)) + C * ((2 / ν) * Y ^ (-ν)) +
      (C * D) * ((2 / (ν - τ)) * Y ^ (-(ν - τ))) +
      ((C * P) * (2 + 2 / (ν - τ)) + (C * Q * (Real.sqrt 2) ^ θ) * (2 + 2 / (ν - θ))) := by
  let W : ℝ → ℝ := fun y => (y * g' y) * B y
  let R : ℝ → ℝ := fun y => (y * g' y) * (F y + B y)
  let E := g b * (b * F b) - g a * (a * F a)
  let J := (∫ y in a..b, g y) - (∫ y : ℝ, g y)
  let K := (∫ y in a..b, W y) - (∫ y : ℝ, W y)
  have hab : a ≤ b := by linarith
  have hG₁ (y : ℝ) : |g y| ≤ C * (max 1 |y|) ^ (-1 - ν) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hG y)
  have hG₂ (y : ℝ) : |y * g' y| ≤ C * (max 1 |y|) ^ (-1 - ν) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hG y)
  have hAbsPower (y : ℝ) : |y| ^ τ ≤ (max 1 |y|) ^ τ :=
    Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hτ0
  have hWm : Measurable W := (measurable_id.mul hg'm).mul hBm
  have hRm : Measurable R := (measurable_id.mul hg'm).mul (hFm.add hBm)
  have hW (y : ℝ) : |W y| ≤ (C * D) * (max 1 |y|) ^ (-1 - (ν - τ)) :=
    abs_linear_response_le_capped_power hτ0 hC hD hG₂ hB y
  have hRI (y : ℝ) (hy : y ∈ Icc a b) :
      |R y| ≤ (C * P) * (max 1 |y|) ^ (-1 - (ν - τ)) +
        (C * Q * (Real.sqrt 2) ^ θ) * (max 1 |y|) ^ (-1 - (ν - θ)) := by
    have hRbound := hR y (by rwa [uIcc_of_le hab])
    calc
      _ = |y * g' y| * |F y + B y| := abs_mul _ _
      _ ≤ (C * (max 1 |y|) ^ (-1 - ν)) *
          (P * (max 1 |y|) ^ τ + Q * ((Real.sqrt 2) ^ θ * (max 1 |y|) ^ θ)) := by
        apply mul_le_mul (hG₂ y) _ (abs_nonneg _) (by positivity)
        exact hRbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hAbsPower y) hP)
          (mul_le_mul_of_nonneg_left (rpow_japaneseBracket_le_capped_power hθ0 y) hQ))
      _ = _ := by
        rw [← capped_power_mul (y := y) (ν := ν) (τ := τ),
          ← capped_power_mul (y := y) (ν := ν) (τ := θ)]
        ring
  have hIntG : Integrable g := ((integrable_integral_capped_power hν).1.const_mul C).mono'
    hgm.aestronglyMeasurable <| Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hG₁ y
  have hIntW : Integrable W := ((integrable_integral_capped_power (sub_pos.mpr hτ)).1.const_mul
    (C * D)).mono' hWm.aestronglyMeasurable <| Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hW y
  obtain ⟨hIntRI, hRIbound⟩ := abs_intervalIntegral_le_two_capped_powers
    hab hτ hθ (mul_nonneg hC hP) (mul_nonneg (mul_nonneg hC hQ) (by positivity)) hRm hRI
  have hEa := abs_chart_endpoint_le hY
    ((le_neg.mpr ha).trans (neg_le_abs a)) hν.le hC hA (hG₁ a) (hFA a left_mem_uIcc)
  have hEb := abs_chart_endpoint_le hY
    (hb.trans (le_abs_self b)) hν.le hC hA (hG₁ b) (hFA b right_mem_uIcc)
  have hEbound : |E| ≤ 2 * (C * A * Y ^ (-ν)) := by
    unfold E
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hEb hEa)
  have hJbound : |J| ≤ C * ((2 / ν) * Y ^ (-ν)) :=
    abs_sub_intervalIntegral_le_power_tail ha hb hY hν hC hIntG hgm (fun y hy =>
      (hG₁ y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hy (le_max_right _ _) (by linarith)) hC))
  have hKbound : |K| ≤ (C * D) * ((2 / (ν - τ)) * Y ^ (-(ν - τ))) :=
    abs_sub_intervalIntegral_le_power_tail ha hb hY (sub_pos.mpr hτ) (mul_nonneg hC hD)
      hIntW hWm (fun y hy => (hW y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hy (le_max_right _ _) (by linarith)) (mul_nonneg hC hD)))
  have hID : -(∫ y in a..b, (y * g' y) * F y) = (∫ y in a..b, W y) - (∫ y in a..b, R y) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub hIntW.intervalIntegrable hIntRI]
    apply intervalIntegral.integral_congr
    intro y _
    unfold W R
    ring
  have hChart := chart_integral_eq hg hS hg' hS' hF
  calc
    _ = |E + J + K - (∫ y in a..b, R y)| := by
      congr 1
      rw [hChart, sub_eq_add_neg _ (∫ y in a..b, (y * g' y) * F y), hID]
      unfold E J K W
      ring
    _ ≤ |E + J + K| + |∫ y in a..b, R y| := abs_sub _ _
    _ ≤ (|E + J| + |K|) + |∫ y in a..b, R y| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|E| + |J|) + |K|) + |∫ y in a..b, R y| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add hEbound hJbound) hKbound) hRIbound

/-- The part of the physical neck omitted beyond the inner chart costs its signed-profile tail. -/
theorem abs_remaining_neck_le {s : Set ℝ} {g S' : ℝ → ℝ} {Y ν C A : ℝ}
    (hs : MeasurableSet s) (hdom : s ⊆ Iic (-Y) ∪ Ioi Y) (hY : 0 < Y) (hν : 0 < ν)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hgm : Measurable g) (hSm : Measurable S')
    (hG : ∀ y : ℝ, |g y| ≤ C * (max 1 |y|) ^ (-1 - ν))
    (hS : ∀ y ∈ s, |S' y| ≤ A) :
    |∫ y in s, g y * S' y| ≤ (C * A) * ((2 / ν) * Y ^ (-ν)) := by
  apply abs_setIntegral_le_power_tail hs hY hν (mul_nonneg hC hA)
    hdom (hgm.mul hSm)
  intro y hy
  have hy0 := hY.trans_le (radius_le_abs_of_mem_two_tails (hdom hy))
  have hG' : |g y| ≤ C * |y| ^ (-1 - ν) := (hG y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hy0 (le_max_right _ _) (by linarith)) hC)
  calc
    _ = |g y| * |S' y| := abs_mul _ _
    _ ≤ (C * |y| ^ (-1 - ν)) * A := mul_le_mul hG' (hS y hy) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The physical neck integral divided by the chart scale is the signed-label integral. -/
theorem scaled_physical_integral_eq {a b l : ℝ} {s S' G g : ℝ → ℝ} (hl : l ≠ 0)
    (hs : ∀ y ∈ [[a, b]], HasDerivWithinAt s (l * S' y) [[a, b]] y)
    (hS' : ContinuousOn S' [[a, b]]) (hG : ContinuousOn G (s '' [[a, b]]))
    (hProfile : ∀ y ∈ [[a, b]], G (s y) = g y) :
    (∫ z in s a..s b, G z) / l = ∫ y in a..b, g y * S' y := by
  have hEq := intervalIntegral.integral_comp_mul_deriv''
    (f := s) (f' := fun y => l * S' y) (g := G)
    (fun y hy => (hs y hy).continuousWithinAt)
    (fun y hy => ((hs y (mem_Icc_of_Ioo hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).hasDerivWithinAt)
    (continuousOn_const.mul hS') hG
  have hIntEq : (∫ y in a..b, (G ∘ s) y * (l * S' y)) =
      ∫ y in a..b, l * (g y * S' y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [Function.comp_apply, hProfile y hy]
    ring
  rw [hIntEq, intervalIntegral.integral_const_mul] at hEq
  rw [← hEq, mul_div_cancel_left₀ _ hl]

/-- Splitting one physical period into the chart image and its exterior gives
exactly the signed-label integral multiplied by the chart scale. -/
theorem physical_period_eq_chart_add_exterior {a b u v l : ℝ} {s S' G g : ℝ → ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hl : l ≠ 0)
    (hs : ∀ y ∈ [[a, b]], HasDerivWithinAt s (l * S' y) [[a, b]] y)
    (hS' : ContinuousOn S' [[a, b]]) (hmono : StrictMonoOn s (Icc a b))
    (hG : ContinuousOn G (s '' [[a, b]])) (hProfile : ∀ y ∈ [[a, b]], G (s y) = g y)
    (hneck : s '' Icc a b ⊆ Icc u v) (hInt : IntegrableOn G (Icc u v)) :
    (∫ z in u..v, G z) = l * (∫ y in Icc a b, g y * S' y) +
      ∫ z in Icc u v \ (s '' Icc a b), G z := by
  have hSc : ContinuousOn s (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact fun y hy => (hs y hy).continuousWithinAt
  have hImage := hSc.image_Icc_of_monotoneOn hab hmono.monotoneOn
  have hSab : s a ≤ s b := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hMeas : MeasurableSet (s '' Icc a b) := by
    rw [hImage]
    exact measurableSet_Icc
  have hRest : (∫ z in Icc u v \ (s '' Icc a b), G z) =
      (∫ z in u..v, G z) - ∫ z in s a..s b, G z := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hSab]
    calc
      _ = (∫ z in Icc u v, G z) - ∫ z in s '' Icc a b, G z :=
        setIntegral_sdiff hMeas hInt hneck
      _ = _ := by simp only [hImage, integral_Icc_eq_integral_Ioc]
  have hInner := (div_eq_iff hl).mp (scaled_physical_integral_eq hl hs hS' hG hProfile)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, mul_comm _ l] at hInner
  rw [hRest, hInner]
  ring

/-- A nonnegative physical denominator is bounded below by its integral on any
inner signed interval whose chart image stays in the period. -/
theorem inner_chart_integral_le_physical_period {a b u v l : ℝ} {s S' G g : ℝ → ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hl : l ≠ 0)
    (hs : ∀ y ∈ [[a, b]], HasDerivWithinAt s (l * S' y) [[a, b]] y)
    (hS' : ContinuousOn S' [[a, b]]) (hmono : StrictMonoOn s (Icc a b))
    (hG : ContinuousOn G (s '' [[a, b]])) (hProfile : ∀ y ∈ [[a, b]], G (s y) = g y)
    (hneck : s '' Icc a b ⊆ Icc u v) (hInt : IntegrableOn G (Icc u v))
    (hGpos : ∀ z ∈ Icc u v, 0 ≤ G z) :
    l * (∫ y in Icc a b, g y * S' y) ≤ ∫ z in u..v, G z := by
  have hSc : ContinuousOn s (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact fun y hy => (hs y hy).continuousWithinAt
  have hMeas : MeasurableSet (s '' Icc a b) := by
    rw [hSc.image_Icc_of_monotoneOn hab hmono.monotoneOn]
    exact measurableSet_Icc
  rw [physical_period_eq_chart_add_exterior hab huv hl hs hS' hmono hG hProfile hneck hInt]
  apply le_add_of_nonneg_right
  exact setIntegral_nonneg (measurableSet_Icc.diff hMeas) (fun z hz => hGpos z hz.1)

/-- The inner characteristic radius gives the time-decaying profile tail and the
uniform relative bound for the omitted part of the linear response. -/
theorem expanding_radius_tail_bounds {ν τ γ μ σ c L : ℝ}
    (hτ : 0 ≤ τ) (hτν : τ < ν) (hγ : 0 ≤ γ) (hμ : μ ≤ γ * ν)
    (hσ : 0 ≤ σ) (hL : 1 ≤ L) :
    let Y := Real.exp (γ * σ - c) * L
    Y ^ (-ν) ≤ Real.exp (c * ν) * Real.exp (-μ * σ) * L ^ (τ - ν) ∧
    Y ^ (τ - ν) ≤ Real.exp (c * (ν - τ)) * L ^ (τ - ν) := by
  have hν : 0 ≤ ν := hτ.trans hτν.le
  have hExpNeg : Real.exp ((γ * σ - c) * (-ν)) =
      Real.exp (c * ν) * Real.exp (-(γ * ν) * σ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [Real.mul_rpow (Real.exp_nonneg _) (zero_le_one.trans hL), ← Real.exp_mul, hExpNeg]
    have hExp : Real.exp (-(γ * ν) * σ) ≤ Real.exp (-μ * σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hμ) hσ)
    have hL' : L ^ (-ν) ≤ L ^ (τ - ν) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)) hL'
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (by positivity)
  · rw [Real.mul_rpow (Real.exp_nonneg _) (zero_le_one.trans hL), ← Real.exp_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hL) _)
    apply Real.exp_le_exp.mpr
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hσ) (sub_nonpos.mpr hτν.le)
    nlinarith only [h]

/-- Replacing the inner chart integral by the integral on the complete signed neck
costs only the complementary part of the neck. -/
theorem abs_neckIntegral_sub_inner_le {s : Set ℝ} {g S' : ℝ → ℝ} {a b Y ν C A : ℝ}
    (hs : MeasurableSet s) (hinner : Ioc a b ⊆ s) (ha : a ≤ -Y) (hb : Y ≤ b)
    (hY : 0 < Y) (hν : 0 < ν) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgm : Measurable g) (hSm : Measurable S') (hint : IntegrableOn (fun y => g y * S' y) s)
    (hG : ∀ y : ℝ, |g y| ≤ C * (max 1 |y|) ^ (-1 - ν))
    (hS : ∀ y ∈ s, |S' y| ≤ A) :
    |(∫ y in s, g y * S' y) - ∫ y in a..b, g y * S' y| ≤
      (C * A) * ((2 / ν) * Y ^ (-ν)) := by
  have hab : a ≤ b := by linarith
  have hdom : s \ Ioc a b ⊆ Iic (-Y) ∪ Ioi Y := by
    intro y hy
    have hcomp : y ∈ (Ioc a b)ᶜ := hy.2
    rw [compl_Ioc] at hcomp
    exact hcomp.elim (fun h => Or.inl ((mem_Iic.mp h).trans ha))
      (fun h => Or.inr (hb.trans_lt (mem_Ioi.mp h)))
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_sdiff measurableSet_Ioc hint hinner]
  exact abs_remaining_neck_le (hs.diff measurableSet_Ioc) hdom hY hν hC hA hgm hSm hG
    (fun y hy => hS y hy.1)

open Similarity

noncomputable section

private theorem profile_coordinate_upper (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    max 1 |y| ≤ (2 * δ * profile δ hδ y) ^ δ := by
  let x := profile δ hδ y
  have hx₁ : 1 ≤ x := one_le_profile δ hδ y
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hs : x - 1 ≤ 2 * δ * x := by nlinarith [mul_nonneg (show 0 ≤ 2 * δ - 1 by linarith) hx₀]
  have hc : x + (2 * δ - 1) ≤ 2 * δ * x := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * δ - 1 by linarith) (sub_nonneg.mpr hx₁)]
  have hxδ : 1 ≤ 2 * δ * x := by nlinarith [mul_nonneg (show 0 ≤ 2 * δ - 1 by linarith) hx₀]
  apply max_le (Real.one_le_rpow hxδ (by linarith))
  rw [← heightCoordinate_profile δ hδ y, heightCoordinate, Real.sqrt_eq_rpow]
  change (x - 1) ^ (1 / 2 : ℝ) * (x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) ≤ (2 * δ * x) ^ δ
  calc
    _ ≤ (2 * δ * x) ^ (1 / 2 : ℝ) * (2 * δ * x) ^ ((2 * δ - 1) / 2) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (sub_nonneg.mpr hx₁) hs (by norm_num)
      · exact Real.rpow_le_rpow (by linarith) hc (by linarith)
      · exact Real.rpow_nonneg (by linarith) _
      · exact Real.rpow_nonneg (zero_le_one.trans hxδ) _
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hxδ)]
      congr 1
      ring

private theorem momentIntegrand_le_period_weight (δ : ℝ) (hδ : 2 < δ) {k : ℕ} (hk : 3 ≤ k)
    (y : ℝ) : momentIntegrand δ hδ k y ≤ (2 * δ) ^ 3 * (max 1 |y|) ^ (-3 / δ) := by
  let x := profile δ hδ y
  let w := max 1 |y|
  have hδ₀ : 0 < δ := by linarith
  have hx₁ : 1 ≤ x := one_le_profile δ hδ y
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hw₁ : 1 ≤ w := le_max_left _ _
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hbase : 0 ≤ 2 * δ * x := by positivity
  have hpow := Real.rpow_le_rpow hw₀.le (profile_coordinate_upper δ hδ y)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hδ₀.le)
  change w ^ (3 / δ) ≤ ((2 * δ * x) ^ δ) ^ (3 / δ) at hpow
  rw [← Real.rpow_mul hbase, show δ * (3 / δ) = 3 by field_simp [hδ₀.ne'], Real.rpow_ofNat] at hpow
  have hpow' : w ^ (3 / δ) ≤ (2 * δ) ^ 3 * x ^ 3 := by simpa only [mul_pow] using hpow
  change (x ^ k)⁻¹ ≤ (2 * δ) ^ 3 * w ^ (-3 / δ)
  calc
    (x ^ k)⁻¹ ≤ (x ^ 3)⁻¹ := (inv_le_inv₀ (pow_pos hx₀ _) (pow_pos hx₀ _)).2
      (pow_le_pow_right₀ hx₁ hk)
    _ ≤ (2 * δ) ^ 3 * w ^ (-3 / δ) := by
      rw [show -3 / δ = -(3 / δ) by ring, Real.rpow_neg hw₀.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hw₀ _)).2
      apply (inv_mul_le_iff₀ (pow_pos hx₀ _)).2
      simpa only [mul_comm ((2 * δ) ^ 3)] using hpow'

theorem analyticAt_period_moment (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (y : ℝ) :
    AnalyticAt ℝ (momentIntegrand δ hδ k) y := by
  exact ((analyticAt_profile δ hδ y).pow k).inv
    (pow_pos (zero_lt_one.trans_le (one_le_profile δ hδ y)) k).ne'

theorem analyticAt_period_potential (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    AnalyticAt ℝ (responsePotential δ hδ) y :=
  (analyticAt_period_moment δ hδ 3 y).sub (analyticAt_const.mul (analyticAt_period_moment δ hδ 4 y))

private theorem period_moment_flux (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (y : ℝ) :
    y * deriv (momentIntegrand δ hδ k) y =
      -(k : ℝ) * momentIntegrand δ hδ k y * (y * deriv (profile δ hδ) y / profile δ hδ y) := by
  let f := profile δ hδ
  have hf₀ : ∀ z, 0 < f z := fun z => zero_lt_one.trans_le (one_le_profile δ hδ z)
  have hEq : momentIntegrand δ hδ k = fun z => f z ^ (-(k : ℝ)) := by
    funext z
    change (f z ^ k)⁻¹ = f z ^ (-(k : ℝ))
    rw [Real.rpow_neg (hf₀ z).le, Real.rpow_natCast]
  have hD := ((analyticAt_profile δ hδ y).differentiableAt.hasDerivAt.rpow_const
    (p := -(k : ℝ)) (Or.inl (hf₀ y).ne')).deriv
  rw [hEq]
  change y * deriv (fun z => f z ^ (-(k : ℝ))) y = _
  rw [hD, Real.rpow_sub_one (hf₀ y).ne']
  ring

private theorem period_profile_flux_div_bounds (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    0 ≤ y * deriv (profile δ hδ) y / profile δ hδ y ∧
      y * deriv (profile δ hδ) y / profile δ hδ y ≤ 2 := by
  let x := profile δ hδ y
  have hδ₀ : 0 < δ := by linarith
  have hx₁ : 1 ≤ x := one_le_profile δ hδ y
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hc₀ : 0 ≤ x + (2 * δ - 1) := by linarith
  have hc : x + (2 * δ - 1) ≤ 2 * δ * x := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * δ - 1 by linarith) (sub_nonneg.mpr hx₁)]
  have hP := profile_deriv_mul_label δ hδ y
  change y * deriv (profile δ hδ) y = (x - 1) * (x + (2 * δ - 1)) / (δ * x) at hP
  rw [hP]
  change 0 ≤ ((x - 1) * (x + (2 * δ - 1)) / (δ * x)) / x ∧
    ((x - 1) * (x + (2 * δ - 1)) / (δ * x)) / x ≤ 2
  refine ⟨div_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hx₁) hc₀)
    (mul_pos hδ₀ hx₀).le) hx₀.le, ?_⟩
  apply (div_le_iff₀ hx₀).2
  apply (div_le_iff₀ (mul_pos hδ₀ hx₀)).2
  calc
    _ ≤ x * (2 * δ * x) := mul_le_mul (by linarith) hc hc₀ hx₀.le
    _ = _ := by ring

private theorem period_moment_decay (δ : ℝ) (hδ : 2 < δ) {k : ℕ} (h₃ : 3 ≤ k) (h₄ : k ≤ 4)
    (y : ℝ) : |momentIntegrand δ hδ k y| + |y * deriv (momentIntegrand δ hδ k) y| ≤
      (9 * (2 * δ) ^ 3) * (max 1 |y|) ^ (-3 / δ) := by
  let m := momentIntegrand δ hδ k y
  let W := (max 1 |y|) ^ (-3 / δ)
  let R := y * deriv (profile δ hδ) y / profile δ hδ y
  have hm : 0 ≤ m := (momentIntegrand_pos δ hδ k y).le
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk₄ : (k : ℝ) ≤ 4 := by exact_mod_cast h₄
  obtain ⟨hR₀, hR₂⟩ : 0 ≤ R ∧ R ≤ 2 := period_profile_flux_div_bounds δ hδ y
  rw [period_moment_flux]
  change |m| + |-(k : ℝ) * m * R| ≤ (9 * (2 * δ) ^ 3) * W
  rw [abs_of_nonneg hm, abs_mul, abs_mul, abs_neg, abs_of_nonneg hk₀, abs_of_nonneg hm,
    abs_of_nonneg hR₀]
  calc
    _ ≤ m + (4 * m) * 2 := add_le_add le_rfl
      (mul_le_mul (mul_le_mul_of_nonneg_right hk₄ hm) hR₂ hR₀ (by positivity))
    _ = 9 * m := by ring
    _ ≤ 9 * ((2 * δ) ^ 3 * W) := mul_le_mul_of_nonneg_left (momentIntegrand_le_period_weight δ hδ h₃ y) (by norm_num)
    _ = _ := by ring

/-- Both profile factors in the period constraint have the same signed-label decay. -/
theorem period_profile_decay (δ : ℝ) (hδ : 2 < δ) :
    ∃ C > 0, ∀ y : ℝ,
      (|momentIntegrand δ hδ 4 y| + |y * deriv (momentIntegrand δ hδ 4) y| ≤
        C * (max 1 |y|) ^ (-3 / δ)) ∧
      (|responsePotential δ hδ y| + |y * deriv (responsePotential δ hδ) y| ≤
        C * (max 1 |y|) ^ (-3 / δ)) := by
  let q := qOfDelta δ
  let C := 9 * (2 * δ) ^ 3
  have hδ₀ : 0 < δ := by linarith
  refine ⟨(1 + |q|) * C, by positivity, fun y => ?_⟩
  let M := C * (max 1 |y|) ^ (-3 / δ)
  let m₃ := momentIntegrand δ hδ 3
  let m₄ := momentIntegrand δ hδ 4
  have hM : 0 ≤ M := by exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have h₃ : |m₃ y| + |y * deriv m₃ y| ≤ M := period_moment_decay δ hδ le_rfl (by decide) y
  have h₄ : |m₄ y| + |y * deriv m₄ y| ≤ M := period_moment_decay δ hδ (by decide) le_rfl y
  have h₃D := (analyticAt_period_moment δ hδ 3 y).differentiableAt.hasDerivAt
  have h₄D := (analyticAt_period_moment δ hδ 4 y).differentiableAt.hasDerivAt
  have hψD : deriv (responsePotential δ hδ) y = deriv m₃ y - q * deriv m₄ y :=
    (h₃D.sub (h₄D.const_mul q)).deriv
  constructor
  · exact h₄.trans (show M ≤ (1 + |q|) * C * (max 1 |y|) ^ (-3 / δ) by
      rw [mul_assoc (1 + |q|)]
      exact le_mul_of_one_le_left hM (by linarith [abs_nonneg q]))
  · rw [hψD]
    change |m₃ y - q * m₄ y| + |y * (deriv m₃ y - q * deriv m₄ y)| ≤ _
    rw [mul_sub, show y * (q * deriv m₄ y) = q * (y * deriv m₄ y) by ring]
    have hAbs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
    calc
      _ ≤ (|m₃ y| + |q| * |m₄ y|) + (|y * deriv m₃ y| + |q| * |y * deriv m₄ y|) := by
        simpa only [abs_mul q] using add_le_add (hAbs (m₃ y) (q * m₄ y))
          (hAbs (y * deriv m₃ y) (q * (y * deriv m₄ y)))
      _ = (|m₃ y| + |y * deriv m₃ y|) + |q| * (|m₄ y| + |y * deriv m₄ y|) := by ring
      _ ≤ M + |q| * M := add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))
      _ = _ := by unfold M; ring

end

/-- The third and fourth consistency moments give the exact zero unperturbed
numerator and strictly positive limiting denominator. -/
theorem period_profile_unperturbed_moments {δ : ℝ} (hδ : 2 < δ)
    (hSel : IsSelectedExponent δ hδ) :
    (∫ y : ℝ, responsePotential δ hδ y) = 0 ∧
      0 < ∫ y : ℝ, momentIntegrand δ hδ 4 y := by
  have h4 : δ < (4 : ℕ) := hSel.1.trans (by norm_num)
  have hj : 0 < ∫ y : ℝ, momentIntegrand δ hδ 4 y :=
    integral_inv_profile_pow_pos δ hδ 4 h4
  have hRatio := hSel.2.2.2
  change (∫ y : ℝ, momentIntegrand δ hδ 3 y) / (∫ y : ℝ, momentIntegrand δ hδ 4 y) =
    qOfDelta δ at hRatio
  have hEq := (div_eq_iff hj.ne').mp hRatio
  refine ⟨?_, hj⟩
  unfold responsePotential
  rw [integral_sub hSel.2.1 (hSel.2.2.1.const_mul _), integral_const_mul, hEq, sub_self]

/-- The profile envelope in terms of the tail exponent of Proposition 4.2. -/
theorem period_profile_envelope (δ : ℝ) (hδ : 2 < δ) :
    ∃ C > 0, ∀ y : ℝ,
      (|momentIntegrand δ hδ 4 y| + |y * deriv (momentIntegrand δ hδ 4) y| ≤
        C * (max 1 |y|) ^ (-1 - (3 / δ - 1))) ∧
      (|responsePotential δ hδ y| + |y * deriv (responsePotential δ hδ) y| ≤
        C * (max 1 |y|) ^ (-1 - (3 / δ - 1))) := by
  simpa only [show -1 - (3 / δ - 1) = -3 / δ by ring] using period_profile_decay δ hδ

end DropFormation.Manuscript.S04.Prop02PeriodTruncation
