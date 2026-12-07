import DropFormation.Manuscript.AppF.Lemma03
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Envelope estimates in Appendix F

The finite-time scale comparison follows from the logarithmic modulation laws.
On a spatial lift, natural distance is the integral of inverse radius and
volume-label distance along the same arc is the integral of squared radius.
-/

namespace DropFormation.Manuscript.AppF.Lemma02

open Set MeasureTheory Lemma03
open scoped Interval

noncomputable section

/-- Integrate the cancellation of the constant rates in the two modulation laws. -/
theorem massPower_div_length {m l p M₁ : ℝ → ℝ} {δ χ σ : ℝ}
    (hσ : 0 ≤ σ) (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hl : ∀ t ∈ Icc 0 σ, 0 < l t)
    (hmc : ContinuousOn m (Icc 0 σ)) (hlc : ContinuousOn l (Icc 0 σ))
    (hmlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t)
    (hllog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t)
    (hp : IntervalIntegrable p volume 0 σ) (hM₁ : IntervalIntegrable M₁ volume 0 σ) :
    m σ ^ δ / l σ = (m 0 ^ δ / l 0) * Real.exp
      (-(δ - 1) * (∫ t in (0 : ℝ)..σ, p t) + ∫ t in (0 : ℝ)..σ, M₁ t) := by
  let f := fun u => δ * Real.log (m u) - Real.log (l u)
  have hfc : ContinuousOn f (Icc 0 σ) :=
    (continuousOn_const.mul (hmc.log fun t ht => (hm t ht).ne')).sub
      (hlc.log fun t ht => (hl t ht).ne')
  have hfd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) σ) :
      HasDerivAt f (-(δ - 1) * p t + M₁ t) t := by
    exact (((hmlog t ht).const_mul δ).sub (hllog t ht)).congr_deriv (by ring)
  have hI := (hp.const_mul (-(δ-1))).add hM₁
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ hfc hfd hI
  rw [intervalIntegral.integral_add (hp.const_mul _) hM₁, intervalIntegral.integral_const_mul] at hFtc
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) σ) : Real.exp (f t) = m t ^ δ / l t := by
    simp only [f, Real.exp_sub, Real.exp_log (hl t ht)]
    rw [Real.rpow_def_of_pos (hm t ht), mul_comm δ]
  rw [← hf σ ⟨hσ, le_rfl⟩, ← hf 0 ⟨le_rfl, hσ⟩, ← Real.exp_add]
  apply congrArg Real.exp
  linarith only [hFtc]

/-- The scale comparison uses only the two absolute time budgets of §8. -/
theorem scale_ratio_bounds {m l p M₁ : ℝ → ℝ} {δ χ σ ε cLow cHigh : ℝ}
    (hσ : 0 ≤ σ) (hδ : 1 ≤ δ) (hε : 0 < ε) (hcLow : 0 ≤ cLow)
    (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hl : ∀ t ∈ Icc 0 σ, 0 < l t)
    (hmc : ContinuousOn m (Icc 0 σ)) (hlc : ContinuousOn l (Icc 0 σ))
    (hmlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t)
    (hllog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t)
    (hp : IntervalIntegrable p volume 0 σ) (hM₁ : IntervalIntegrable M₁ volume 0 σ)
    (hpBudget : (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3/20)
    (hMBudget : (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1/2)
    (hinit : cLow * ε ≤ m 0 ^ δ / l 0 ∧ m 0 ^ δ / l 0 ≤ cHigh * ε) :
    let G := (δ - 1) * (3/20) + 1/2
    (cLow * Real.exp (-G)) * ε ≤ m σ ^ δ / l σ ∧
      m σ ^ δ / l σ ≤ (cHigh * Real.exp G) * ε := by
  dsimp only
  let G := (δ - 1) * (3/20) + 1/2
  let R := -(δ-1) * (∫ t in (0 : ℝ)..σ, p t) + ∫ t in (0 : ℝ)..σ, M₁ t
  have hR : |R| ≤ G := by
    have hp' := (intervalIntegral.abs_integral_le_integral_abs (f := p) hσ).trans hpBudget
    have hM' := (intervalIntegral.abs_integral_le_integral_abs (f := M₁) hσ).trans hMBudget
    calc
      |R| ≤ |-(δ-1) * (∫ t in (0 : ℝ)..σ, p t)| +
          |∫ t in (0 : ℝ)..σ, M₁ t| := abs_add_le _ _
      _ ≤ G := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hδ)]
        exact add_le_add (mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hδ)) hM'
  have hLaw := massPower_div_length hσ hm hl hmc hlc hmlog hllog hp hM₁
  change m σ ^ δ / l σ = (m 0 ^ δ / l 0) * Real.exp R at hLaw
  change (cLow * Real.exp (-G)) * ε ≤ _ ∧ _ ≤ (cHigh * Real.exp G) * ε
  rw [hLaw]
  have hExpLow : Real.exp (-G) ≤ Real.exp R := Real.exp_le_exp.mpr (abs_le.mp hR).1
  have hExpHigh : Real.exp R ≤ Real.exp G := Real.exp_le_exp.mpr (abs_le.mp hR).2
  have hm0 : 0 ≤ m 0 ^ δ / l 0 :=
    div_nonneg (Real.rpow_nonneg (hm 0 ⟨le_rfl, hσ⟩).le _) (hl 0 ⟨le_rfl, hσ⟩).le
  constructor
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hExpLow (mul_nonneg hcLow hε.le)).trans
      (mul_le_mul_of_nonneg_right hinit.1 (Real.exp_nonneg _))
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hExpHigh hm0).trans
      (mul_le_mul_of_nonneg_right hinit.2 (Real.exp_nonneg _))

/-- The volume-label length along the chosen lift of an arc. -/
def labelLength (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  |∫ z in x..y, h z ^ 2|

private theorem envelope_le_parameter {A ω H : ℝ}
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hH : 0 ≤ H) :
    envelope A ω H ≤ A :=
  mul_le_of_le_one_right hA <|
    Real.rpow_le_one (le_min zero_le_one hH) (min_le_left _ _) hω

private theorem inv_envelope_eq_max {A ω H : ℝ} (hA : 0 < A) (hω : 0 ≤ ω)
    (hH : 0 < H) :
    (envelope A ω H)⁻¹ = max (H ^ (-ω) / A) A⁻¹ := by
  have hR (h : H ≤ 1) : 1 ≤ H ^ (-ω) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH h (neg_nonpos.mpr hω)
  have hL (h : 1 ≤ H) : H ^ (-ω) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hω)
  rcases le_total H 1 with h | h
  · unfold envelope
    rw [min_eq_right h, Real.rpow_neg hH.le, max_eq_left]
    · rw [div_eq_mul_inv, mul_inv_rev]
    · rw [← one_div A, ← Real.rpow_neg hH.le]
      exact div_le_div_of_nonneg_right (hR h) hA.le
  · unfold envelope
    rw [min_eq_left h, Real.one_rpow, mul_one, max_eq_right]
    rw [← one_div A]
    exact div_le_div_of_nonneg_right (hL h) hA.le

/-- The reciprocal-envelope difference is controlled by natural distance on
every oriented lift. The maximum representation handles the cutoff at radius one. -/
theorem inverse_envelope_modulus {h : ℝ → ℝ} {A ω : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (hA : 0 < A) (hω : 0 ≤ ω)
    (hslope : ∀ x, |deriv h x| ≤ envelope A ω (h x)) (x y : ℝ) :
    |(envelope A ω (h x))⁻¹ - (envelope A ω (h y))⁻¹| ≤
      ω * naturalDistance h x y := by
  let F := fun z => (h z) ^ (-ω) / A
  let D := fun z => deriv h z * (-ω) * (h z) ^ (-ω - 1) / A
  have hD (z : ℝ) : HasDerivAt F (D z) z :=
    (((hh.differentiable_one z).hasDerivAt).rpow_const (Or.inl (hpos z).ne')).div_const A
  have hDc : Continuous D :=
    ((hh.continuous_deriv_one.mul continuous_const).mul
      (hh.continuous.rpow_const fun z => Or.inl (hpos z).ne')).div_const A
  have hfac (z : ℝ) : (min 1 (h z)) ^ ω * (h z) ^ (-ω) ≤ 1 := by
    rcases le_total (h z) 1 with hz | hz
    · rw [min_eq_right hz, ← Real.rpow_add (hpos z), add_neg_cancel, Real.rpow_zero]
    · rw [min_eq_left hz, Real.one_rpow, one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos hz (neg_nonpos.mpr hω)
  have hbound (z : ℝ) : ‖D z‖ ≤ ω * (h z)⁻¹ := by
    have hhz := hpos z
    have hR : (h z) ^ (-ω - 1) = (h z) ^ (-ω) * (h z)⁻¹ := by
      rw [Real.rpow_sub hhz, Real.rpow_one, div_eq_mul_inv]
    change |deriv h z * (-ω) * (h z) ^ (-ω - 1) / A| ≤ _
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg hω, abs_of_pos hA,
      abs_of_nonneg (Real.rpow_nonneg hhz.le _), hR]
    calc
      _ ≤ (envelope A ω (h z) * ω * ((h z) ^ (-ω) * (h z)⁻¹)) / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hslope z) hω) (by positivity)) hA.le
      _ = ((min 1 (h z)) ^ ω * (h z) ^ (-ω)) * (ω * (h z)⁻¹) := by
        unfold envelope
        field_simp [hA.ne']
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (hfac z)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hD z)
    (hDc.intervalIntegrable x y)
  have hR := intervalIntegral.norm_integral_le_abs_of_norm_le
    (μ := volume) (a := x) (b := y)
    (ae_of_all _ hbound)
    ((continuous_const.mul (hh.continuous.inv₀ fun z => (hpos z).ne')).intervalIntegrable x y)
  rw [hInt, Real.norm_eq_abs, abs_sub_comm, intervalIntegral.integral_const_mul,
    abs_mul, abs_of_nonneg hω] at hR
  rw [inv_envelope_eq_max hA hω (hpos x), inv_envelope_eq_max hA hω (hpos y)]
  exact (abs_max_sub_max_le_abs _ _ _).trans hR

private theorem naturalDistance_subarc {h : ℝ → ℝ} (hh : Continuous h)
    (hpos : ∀ x, 0 < h x) {x y z : ℝ} (hz : z ∈ [[x,y]]) :
    naturalDistance h x z ≤ naturalDistance h x y := by
  apply intervalIntegral.abs_integral_mono_interval
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hz))
  · exact ae_of_all _ fun t => inv_nonneg.mpr (hpos t).le
  · exact (hh.inv₀ fun t => (hpos t).ne').intervalIntegrable x y

/-- On a short arc the first jet bound controls the radius throughout the arc. -/
theorem height_le_exp_initial {h : ℝ → ℝ} {A : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x)
    (_hA : 0 ≤ A) (hA₁ : A ≤ 1)
    (hslope : ∀ x, |deriv h x| ≤ A) {x y z : ℝ}
    (hd : naturalDistance h x y ≤ 2) (hz : z ∈ [[x,y]]) :
    h z ≤ Real.exp 2 * h x := by
  have hdz := (naturalDistance_subarc hh.continuous hpos hz).trans hd
  have hA' : A * naturalDistance h x z ≤ 2 := by
    have h0 : 0 ≤ naturalDistance h x z := abs_nonneg _
    exact (mul_le_mul_of_nonneg_right hA₁ h0).trans (by simpa using hdz)
  have hlogAbs : |Real.log (h z) - Real.log (h x)| ≤ A * naturalDistance h x z := by
    rw [abs_sub_comm]
    exact FrameWeight.log_difference_le hh hpos hslope x z
  have hlog : Real.log (h z) - Real.log (h x) ≤ 2 :=
    (le_abs_self _).trans (hlogAbs.trans hA')
  calc
    h z = Real.exp (Real.log (h z)) := (Real.exp_log (hpos z)).symm
    _ ≤ Real.exp (2 + Real.log (h x)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (hpos x)]

/-- Natural and volume labels measure the same lifted arc with densities
whose ratio is the cube of the height. -/
theorem labelLength_le_cube_mul {h : ℝ → ℝ} {x y B : ℝ} (hh : Continuous h)
    (hpos : ∀ z, 0 < h z) (hB : 0 ≤ B) (hcap : ∀ z ∈ [[x,y]], h z ≤ B) :
    labelLength h x y ≤ B ^ 3 * naturalDistance h x y := by
  have hbound : ∀ z ∈ Ι x y, ‖h z ^ 2‖ ≤ B ^ 3 * (h z)⁻¹ := by
    intro z hz
    have hz' := hcap z (uIoc_subset_uIcc hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
    apply (le_div_iff₀ (hpos z)).mpr
    simpa only [pow_succ] using pow_le_pow_left₀ (hpos z).le hz' 3
  have hInt := intervalIntegral.norm_integral_le_abs_of_norm_le
    (μ := volume) (a := x) (b := y) ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ hbound))
    ((continuous_const.mul (hh.inv₀ fun z => (hpos z).ne')).intervalIntegrable x y)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hB _)] at hInt
  exact hInt

/-- Convert the provisional whole-period fourth-jet modulus to its natural-distance form.
The lift length can dominate a smaller actual separation around the label circle. -/
theorem natural_pair_modulus {h : ℝ → ℝ} {A Cσ ε ω α q U K : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x)
    (hA : 0 < A) (hA₁ : A ≤ 1) (hAeq : A = Cσ * ε) (hCσ : 1 ≤ Cσ)
    (hε : 0 < ε) (hω : 0 ≤ ω) (hα : 0 ≤ α) (hq : 0 ≤ q)
    (hbalance : q + 3 * α = ω * (4 + α)) (hU : 1 ≤ U) (hUcap : ∀ z, h z ≤ U)
    (hK : 0 ≤ K) (hslope : ∀ x, |deriv h x| ≤ envelope A ω (h x))
    {x y : ℝ} (hd : naturalDistance h x y ≤ 2)
    (hpair : |jet h 4 x - jet h 4 y| ≤
      K * ε ^ (4+α) * ((h x + h y)/2) ^ q * (labelLength h x y) ^ α) :
    |jet h 4 x - jet h 4 y| ≤
      (K * (Real.exp 2 * U) ^ (ω * (4+α))) *
        (envelope A ω (h x)) ^ (4+α) * naturalDistance h x y ^ α := by
  let κ := 4 + α
  let d := naturalDistance h x y
  let B := Real.exp 2 * h x
  let w := envelope A ω (h x)
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  have hd0 : 0 ≤ d := abs_nonneg _
  have hB : 0 < B := mul_pos (Real.exp_pos _) (hpos x)
  have hcap (z : ℝ) (hz : z ∈ [[x,y]]) : h z ≤ B :=
    height_le_exp_initial hh hpos hA.le hA₁
      (fun t => (hslope t).trans (envelope_le_parameter hA.le hω (hpos t).le)) hd hz
  have havg : (h x + h y) / 2 ≤ B :=
    by linarith [hcap x left_mem_uIcc, hcap y right_mem_uIcc]
  have havg0 : 0 ≤ (h x + h y) / 2 :=
    div_nonneg (add_nonneg (hpos x).le (hpos y).le) (by norm_num)
  have hsep := labelLength_le_cube_mul hh.continuous hpos hB.le hcap
  have hgap : labelLength h x y ^ α ≤ B ^ (3 * α) * d ^ α := by
    have hP := Real.rpow_le_rpow (abs_nonneg _) hsep hα
    change labelLength h x y ^ α ≤ (B ^ 3 * d) ^ α at hP
    rw [Real.mul_rpow (pow_nonneg hB.le _) hd0, ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le] at hP
    simpa only [Nat.cast_ofNat] using hP
  have hheight : h x ≤ U * min 1 (h x) := by
    rcases le_total (h x) 1 with hx | hx
    · rw [min_eq_right hx]
      exact le_mul_of_one_le_left (hpos x).le hU
    · rw [min_eq_left hx, mul_one]
      exact hUcap x
  have hEU : 0 ≤ Real.exp 2 * U := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans hU)
  have hE : ε * B ^ ω ≤ (Real.exp 2 * U) ^ ω * w := by
    have hB' : B ≤ (Real.exp 2 * U) * min 1 (h x) := by
      simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left hheight (Real.exp_nonneg 2)
    have hBR := Real.rpow_le_rpow hB.le hB' hω
    rw [Real.mul_rpow hEU (le_min zero_le_one (hpos x).le)] at hBR
    have hεA : ε ≤ A := by rw [hAeq]; exact le_mul_of_one_le_left hε.le hCσ
    calc
      _ ≤ ε * ((Real.exp 2 * U) ^ ω * (min 1 (h x)) ^ ω) :=
        mul_le_mul_of_nonneg_left hBR hε.le
      _ ≤ A * ((Real.exp 2 * U) ^ ω * (min 1 (h x)) ^ ω) :=
        mul_le_mul_of_nonneg_right hεA
          (mul_nonneg (Real.rpow_nonneg hEU _) (Real.rpow_nonneg (le_min zero_le_one (hpos x).le) _))
      _ = _ := by unfold w envelope; ring
  calc
    _ ≤ K * ε ^ κ * ((h x + h y)/2) ^ q * (labelLength h x y) ^ α := hpair
    _ ≤ K * ε ^ κ * B ^ q * (B ^ (3*α) * d ^ α) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg0 havg hq)
        (mul_nonneg hK (Real.rpow_nonneg hε.le _))) hgap (Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity)
    _ = K * ε ^ κ * (B ^ q * B ^ (3*α)) * d ^ α := by ring
    _ = K * (ε * B ^ ω) ^ κ * d ^ α := by
      rw [Real.mul_rpow hε.le (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le,
        ← Real.rpow_add hB, show q + 3 * α = ω * κ from hbalance]
      ring
    _ ≤ K * (((Real.exp 2 * U) ^ ω * w) ^ κ) * d ^ α :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hE hκ) hK)
        (Real.rpow_nonneg hd0 _)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hEU _) (by
        exact mul_nonneg hA.le (Real.rpow_nonneg (le_min zero_le_one (hpos x).le) _)),
        ← Real.rpow_mul hEU]
      ring

/-- The exact change of scale used to express the neck estimate in terms of height. -/
theorem neck_scale_identity {m l X W δ : ℝ} (hm : 0 < m) (hX : 0 < X)
    (hl : 0 < l) (hW : 0 < W) :
    let ω := 3 - δ
    let H := m * X
    let r := m ^ δ / l
    (m ^ 3 / l) * X ^ ω = r * H ^ ω ∧
      H ^ 3 / (l * W) = (r * H ^ ω) * (X ^ δ / W) := by
  let ω := 3 - δ
  let H := m * X
  have hrpow (x : ℝ) (hx : 0 < x) : x ^ δ * x ^ ω = x ^ (3 : ℕ) := by
    rw [← Real.rpow_add hx, show δ + ω = 3 by dsimp [ω]; ring]
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 3
  have hFirst : (m ^ 3 / l) * X ^ ω = (m ^ δ / l) * H ^ ω := by
    unfold H
    rw [Real.mul_rpow hm.le hX.le, ← hrpow m hm]
    ring
  refine ⟨hFirst, ?_⟩
  rw [← hFirst, mul_pow, ← hrpow X hX]
  field_simp [hl.ne', hW.ne']

private theorem height_rpow_le_cutoff {H U ω : ℝ} (hH : 0 ≤ H) (hU : 1 ≤ U)
    (hHU : H ≤ U) (hω : 0 ≤ ω) :
    H ^ ω ≤ U ^ ω * (min 1 H) ^ ω := by
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hcap : H ≤ U * min 1 H := by
    rcases le_total H 1 with h | h
    · rw [min_eq_right h]
      exact le_mul_of_one_le_left hH hU
    · rw [min_eq_left h, mul_one]
      exact hHU
  have h := Real.rpow_le_rpow hH hcap hω
  rwa [Real.mul_rpow hU₀ (le_min zero_le_one hH)] at h

/-- The envelope constant depends only on the fixed neck and exterior constants.
The normalized neck jet bound is the input supplied by the chain rule and
the bootstrap shape bounds immediately preceding Lemma F.2. -/
theorem pointwise_of_normalizedNeckJets {δ cLow cHigh P N B b U : ℝ}
    (hδ : δ ≤ 3) (hcLow : 0 < cLow) (hcHigh : 0 < cHigh) (hP : 0 < P)
    (hN : 1 ≤ N) (hB : 1 ≤ 2 * B) (hb : 0 < b) (hU : 1 ≤ U) :
    ∃ Cσ ≥ (1 : ℝ), ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l ε : ℝ),
      let ω := 3 - δ
      let w := fun z => envelope (Cσ * ε) ω (h z)
      (∀ z, 0 < h z ∧ h z ≤ U) → 0 < m → 0 < l → 0 < ε →
      cLow * ε ≤ m ^ δ / l → m ^ δ / l ≤ cHigh * ε →
      (∀ z ∈ neck, 0 < X z ∧ h z = m * X z ∧ X z ^ δ ≤ P * Real.sqrt (1 + (ζ z)^2)) →
      (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet h j z| ≤ N * (h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2))) ^ j) →
      (∀ z ∉ neck, b ≤ h z) →
      (∀ z ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ 2 * B * ε ^ j) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z) ^ j) ∧
      (∀ z ∈ neck, cLow * ε * (h z) ^ ω ≤ (m ^ 3 / l) * (X z) ^ ω ∧
        (m ^ 3 / l) * (X z) ^ ω ≤ cHigh * ε * (h z) ^ ω ∧
        w z ≤ (Cσ / cLow) * ((m ^ 3 / l) * (X z) ^ ω)) := by
  let ω := 3 - δ
  let R := cHigh * P * U ^ ω
  let Q := (min 1 b) ^ ω
  let Cσ := max 1 (max (N * R) (2 * B / Q))
  have hω : 0 ≤ ω := by dsimp [ω]; linarith
  have hR : 0 < R := mul_pos (mul_pos hcHigh hP) (Real.rpow_pos_of_pos (by linarith) _)
  have hQ : 0 < Q := Real.rpow_pos_of_pos (lt_min zero_lt_one hb) _
  have hCσ : 1 ≤ Cσ := le_max_left _ _
  have hCσN : N * R ≤ Cσ := (le_max_left _ _).trans (le_max_right _ _)
  have hCσB : 2 * B / Q ≤ Cσ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cσ, hCσ, ?_⟩
  intro h X ζ neck m l ε
  dsimp only
  intro hpos hm hl hε hscaleLow hscaleHigh hshape hjet hExt hjetExt
  let w := fun z => envelope (Cσ * ε) ω (h z)
  let V := fun z => ε * (min 1 (h z)) ^ ω
  have hV (z : ℝ) : 0 < V z := mul_pos hε
    (Real.rpow_pos_of_pos (lt_min zero_lt_one (hpos z).1) _)
  have hw (z : ℝ) : w z = Cσ * V z := by unfold w V envelope; ring
  have hN0 : 0 ≤ N := by linarith
  have hB0 : 0 ≤ 2 * B := by linarith
  have hHeightPow (z : ℝ) : (h z) ^ ω ≤ U ^ ω * (min 1 (h z)) ^ ω :=
    height_rpow_le_cutoff (hpos z).1.le hU (hpos z).2 hω
  have hNeck (z : ℝ) (hz : z ∈ neck) :
      (m ^ 3 / l) * (X z) ^ ω = (m ^ δ / l) * (h z) ^ ω ∧
      h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2)) =
        ((m ^ δ / l) * (h z) ^ ω) * ((X z) ^ δ / Real.sqrt (1 + (ζ z)^2)) := by
    have hW : 0 < Real.sqrt (1 + (ζ z)^2) := Real.sqrt_pos.mpr (by positivity)
    rw [(hshape z hz).2.1]
    exact neck_scale_identity hm (hshape z hz).1 hl hW
  constructor
  · intro z j hj hj₄
    change |jet h j z| ≤ w z ^ j
    by_cases hz : z ∈ neck
    · have hW : 0 < Real.sqrt (1 + (ζ z)^2) := Real.sqrt_pos.mpr (by positivity)
      have hShapeDiv : (X z) ^ δ / Real.sqrt (1 + (ζ z)^2) ≤ P :=
        (div_le_iff₀ hW).2 (hshape z hz).2.2
      have hXDiv0 : 0 ≤ (X z) ^ δ / Real.sqrt (1 + (ζ z)^2) :=
        div_nonneg (Real.rpow_nonneg (hshape z hz).1.le _) hW.le
      have hRaw0 : 0 ≤ h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2)) :=
        div_nonneg (pow_nonneg (hpos z).1.le _) (mul_nonneg hl.le hW.le)
      have hRaw : h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2)) ≤ R * V z := by
        rw [(hNeck z hz).2]
        calc
          _ ≤ (cHigh * ε * (U ^ ω * (min 1 (h z)) ^ ω)) * P :=
            mul_le_mul (mul_le_mul hscaleHigh (hHeightPow z) (Real.rpow_nonneg (hpos z).1.le _)
              (mul_nonneg hcHigh.le hε.le)) hShapeDiv hXDiv0
              (mul_nonneg (mul_nonneg hcHigh.le hε.le)
                (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hU) _)
                  (Real.rpow_nonneg (le_min zero_le_one (hpos z).1.le) _)))
          _ = _ := by unfold R V; ring
      have hNpow : N ≤ N ^ j := by
        exact (pow_one N).symm.le.trans (pow_le_pow_right₀ hN hj)
      calc
        _ ≤ N * (h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2))) ^ j := hjet z hz j hj hj₄
        _ ≤ N * (R * V z) ^ j := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hRaw0 hRaw j) hN0
        _ ≤ (N * (R * V z)) ^ j := by
          rw [mul_pow N (R * V z)]
          exact mul_le_mul_of_nonneg_right hNpow (pow_nonneg (mul_nonneg hR.le (hV z).le) _)
        _ ≤ w z ^ j := by
          rw [hw z, ← mul_assoc]
          exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hN0 hR.le) (hV z).le)
            (mul_le_mul_of_nonneg_right hCσN (hV z).le) j
    · have hQ' : Q ≤ (min 1 (h z)) ^ ω :=
        Real.rpow_le_rpow (le_min zero_le_one hb.le) (min_le_min_left 1 (hExt z hz)) hω
      have h2B : 2 * B ≤ Cσ * Q := (div_le_iff₀ hQ).1 hCσB
      have hProd : (2 * B) * ε ≤ w z := by
        rw [hw z]
        calc
          _ ≤ Cσ * Q * ε := mul_le_mul_of_nonneg_right h2B hε.le
          _ = Cσ * ε * Q := by ring
          _ ≤ Cσ * ε * (min 1 (h z)) ^ ω :=
            mul_le_mul_of_nonneg_left hQ' (mul_nonneg (by linarith) hε.le)
          _ = _ := by unfold V; ring
      have hBpow : 2 * B ≤ (2 * B) ^ j := by
        exact (pow_one (2 * B)).symm.le.trans (pow_le_pow_right₀ hB hj)
      calc
        _ ≤ 2 * B * ε ^ j := hjetExt z hz j hj hj₄
        _ ≤ ((2 * B) * ε) ^ j := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hBpow (pow_nonneg hε.le _)
        _ ≤ w z ^ j := pow_le_pow_left₀ (mul_nonneg hB0 hε.le) hProd j
  · intro z hz
    have hPow := Real.rpow_nonneg (hpos z).1.le ω
    have hRLow := mul_le_mul_of_nonneg_right hscaleLow hPow
    have hRHigh := mul_le_mul_of_nonneg_right hscaleHigh hPow
    rw [← (hNeck z hz).1] at hRLow hRHigh
    refine ⟨hRLow, hRHigh, ?_⟩
    change w z ≤ _
    have hMin : (min 1 (h z)) ^ ω ≤ (h z) ^ ω :=
      Real.rpow_le_rpow (le_min zero_le_one (hpos z).1.le) (min_le_right _ _) hω
    calc
      w z ≤ Cσ * ε * (h z) ^ ω := by
        rw [hw z, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hMin (mul_nonneg (by linarith) hε.le)
      _ = (Cσ / cLow) * (cLow * ε * (h z) ^ ω) := by field_simp [hcLow.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hRLow (div_nonneg (by linarith) hcLow.le)


set_option maxHeartbeats 800000 in
/-- Lemma F.2 on a lift, conditional on the normalized neck-jet bound and
profile comparison. Those two inputs are supplied by the bootstrap shape
estimates and the label-jet identity in the manuscript. -/
theorem result_of_normalizedNeckJets {δ χ cLow cHigh P N B b U K : ℝ}
    (hδ : 2 < δ) (hδHigh : δ < 9/4)
    (hcLow : 0 < cLow) (hcHigh : 0 < cHigh) (hP : 0 < P)
    (hN : 1 ≤ N) (hB : 1 ≤ 2 * B) (hb : 0 < b) (hU : 1 ≤ U) (hK : 0 ≤ K) :
    let ω := 3 - δ
    let α := (1/2 : ℝ)
    let κ := 4 + α
    let q := 4 * ω - δ * α
    ∃ Cσ ≥ (1 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ C₄ ≥ (0 : ℝ),
      ∀ (h X ζ m l p M₁ : ℝ → ℝ) (neck : Set ℝ) (sep : ℝ → ℝ → ℝ) (σ ε : ℝ),
      let w := fun z => envelope (Cσ * ε) ω (h z)
      ContDiff ℝ 1 h → (∀ z, 0 < h z ∧ h z ≤ U) →
      0 < ε → ε ≤ ε₀ → 0 ≤ σ →
      (∀ t ∈ Icc 0 σ, 0 < m t) → (∀ t ∈ Icc 0 σ, 0 < l t) →
      ContinuousOn m (Icc 0 σ) → ContinuousOn l (Icc 0 σ) →
      (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t) →
      (∀ t ∈ Ioo 0 σ,
        HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t) →
      IntervalIntegrable p volume 0 σ → IntervalIntegrable M₁ volume 0 σ →
      (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3/20 →
      (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1/2 →
      (cLow * ε ≤ m 0 ^ δ / l 0 ∧ m 0 ^ δ / l 0 ≤ cHigh * ε) →
      (∀ z ∈ neck, 0 < X z ∧ h z = m σ * X z ∧ X z ^ δ ≤ P * Real.sqrt (1 + (ζ z)^2)) →
      (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet h j z| ≤ N * (h z ^ 3 / (l σ * Real.sqrt (1 + (ζ z)^2))) ^ j) →
      (∀ z ∉ neck, b ≤ h z) →
      (∀ z ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ 2 * B * ε ^ j) →
      (∀ x y, 0 ≤ sep x y ∧ sep x y ≤ labelLength h x y) →
      (∀ x y, |jet h 4 x - jet h 4 y| ≤
        2*K * ε^κ * ((h x + h y)/2)^q * (sep x y)^α) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z)^j) ∧
      (∀ x y, |(w x)⁻¹ - (w y)⁻¹| ≤ ω * naturalDistance h x y) ∧
      (∀ x y, naturalDistance h x y ≤ 2 → |jet h 4 x - jet h 4 y| ≤
        C₄ * (w x)^κ * (naturalDistance h x y)^α) ∧
      (∀ z ∈ neck, (cLow * Real.exp (-((δ-1)*(3/20)+1/2))) * ε * (h z)^ω ≤
          (m σ ^ 3 / l σ) * (X z)^ω ∧
        (m σ ^ 3 / l σ) * (X z)^ω ≤
          (cHigh * Real.exp ((δ-1)*(3/20)+1/2)) * ε * (h z)^ω ∧
        w z ≤ (Cσ / (cLow * Real.exp (-((δ-1)*(3/20)+1/2)))) * ((m σ ^ 3 / l σ) * (X z)^ω)) := by
  let ω := 3 - δ
  let α : ℝ := 1/2
  let κ := 4 + α
  let q := 4 * ω - δ*α
  let G := (δ - 1) * (3/20) + 1/2
  let L := cLow * Real.exp (-G)
  let R := cHigh * Real.exp G
  have hL : 0 < L := mul_pos hcLow (Real.exp_pos _)
  have hR : 0 < R := mul_pos hcHigh (Real.exp_pos _)
  have hδcap : δ ≤ 3 := by linarith
  have hω : 0 ≤ ω := by dsimp [ω]; linarith
  have hα : 0 ≤ α := by norm_num [α]
  have hq : 0 ≤ q := by dsimp [q, ω, α]; linarith
  have hbalance : q + 3*α = ω * (4+α) := by unfold q ω; ring
  obtain ⟨Cσ, hCσ, hpoint⟩ := pointwise_of_normalizedNeckJets hδcap hL hR hP hN hB hb hU
  let ε₀ := Cσ⁻¹
  let C₄ := (2*K) * (Real.exp 2 * U) ^ (ω * κ)
  have hCσPos : 0 < Cσ := by linarith
  have hC₄ : 0 ≤ C₄ := mul_nonneg (by positivity)
    (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans hU)) _)
  refine ⟨Cσ, hCσ, ε₀, inv_pos.mpr hCσPos, C₄, hC₄, ?_⟩
  intro h X ζ m l p M₁ neck sep σ ε
  dsimp only
  intro hh hpos hε hεHi hσ hm hl hmc hlc hmlog hllog hp hM₁ hPB hMB hi
    hShape hJet hEx hJetEx hsep hPair
  have hσmem : σ ∈ Icc (0 : ℝ) σ := ⟨hσ, le_rfl⟩
  have hScale := scale_ratio_bounds hσ (by linarith : 1 ≤ δ) hε hcLow.le hm hl
    hmc hlc hmlog hllog hp hM₁ hPB hMB hi
  obtain ⟨hw, hneck⟩ := hpoint h X ζ neck (m σ) (l σ) ε hpos (hm σ hσmem) (hl σ hσmem)
    hε hScale.1 hScale.2 hShape hJet hEx hJetEx
  have hSlope (z : ℝ) : |deriv h z| ≤ envelope (Cσ * ε) ω (h z) := by
    simpa [jet, iteratedDeriv_one] using hw z 1 (by norm_num) (by norm_num)
  have hA : 0 < Cσ * ε := mul_pos hCσPos hε
  have hA₁ : Cσ * ε ≤ 1 := by
    rw [mul_comm]
    apply (le_div_iff₀ hCσPos).1
    simpa only [one_div] using hεHi
  refine ⟨hw, fun x y => inverse_envelope_modulus hh (fun z => (hpos z).1) hA hω hSlope x y, ?_, hneck⟩
  intro x y hd
  have hPair' : |jet h 4 x - jet h 4 y| ≤
      2*K * ε^κ * ((h x + h y)/2)^q * (labelLength h x y)^α := by
    refine (hPair x y).trans ?_
    have hmean : 0 ≤ (h x + h y)/2 :=
      div_nonneg (add_nonneg (hpos x).1.le (hpos y).1.le) (by norm_num)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsep x y).1 (hsep x y).2 hα)
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _))
        (Real.rpow_nonneg hmean _))
  exact natural_pair_modulus hh (fun z => (hpos z).1) hA hA₁ rfl hCσ hε hω hα hq
    hbalance hU (fun z => (hpos z).2) (by positivity) hSlope hd hPair'


end

end DropFormation.Manuscript.AppF.Lemma02
