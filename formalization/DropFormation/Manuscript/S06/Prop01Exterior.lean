import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S06.Prop01Tension

/-!
# The profile powers outside the core in Proposition 6.1

Away from the zero label, the implicit coordinate bounds the height
and the exact profile derivative bounds the denominator of the forcing quotient.
-/

namespace DropFormation.Manuscript.S06.Prop01Exterior

open Set Similarity
open Prop01Tension (labelBracket)

private theorem profile_le_of_abs_le {δ u v : ℝ} (hδ : 2 < δ) (h : |u| ≤ |v|) :
    profile δ hδ u ≤ profile δ hδ v := by
  by_contra! hgt
  have hC := strictMonoOn_heightCoordinate hδ (one_le_profile δ hδ v)
    (one_le_profile δ hδ u) hgt
  rw [heightCoordinate_profile, heightCoordinate_profile] at hC
  exact hC.not_ge h

private theorem one_lt_profile_of_ne_zero {δ y : ℝ} (hδ : 2 < δ) (hy : y ≠ 0) :
    1 < profile δ hδ y := by
  refine lt_of_le_of_ne (one_le_profile δ hδ y) ?_
  intro h
  have heq := heightCoordinate_profile δ hδ y
  rw [← h, heightCoordinate_one] at heq
  exact hy (abs_eq_zero.mp heq.symm)

private theorem abs_le_labelBracket (y : ℝ) : |y| ≤ labelBracket y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith

private theorem one_le_labelBracket (y : ℝ) : 1 ≤ labelBracket y := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg y]

/-- A uniform upper profile bound derived from the implicit similarity coordinate. -/
theorem profile_height_power_le {δ : ℝ} (hδ : 2 < δ) (y : ℝ) :
    profile δ hδ y ^ δ ≤ (2 : ℝ) ^ δ * labelBracket y := by
  let x := profile δ hδ y
  have hx : 1 ≤ x := one_le_profile δ hδ y
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hδ₀ : 0 < δ := by linarith
  have hCpos : 0 ≤ (2 : ℝ) ^ δ := Real.rpow_nonneg (by norm_num) _
  by_cases h : x ≤ 2
  · exact (Real.rpow_le_rpow hx₀.le h hδ₀.le).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_labelBracket y) hCpos)
  have hx₂ : 2 ≤ x := le_of_not_ge h
  let a := (2 * δ - 1) / 2
  have hSqrt : Real.sqrt (x / 2) ≤ Real.sqrt (x - 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hPow : x ^ a ≤ (x + (2 * δ - 1)) ^ a :=
    Real.rpow_le_rpow hx₀.le (by linarith) (by dsimp [a]; linarith)
  have hCoord : Real.sqrt (x / 2) * x ^ a ≤ |y| := by
    rw [← heightCoordinate_profile δ hδ y]
    exact mul_le_mul hSqrt hPow (Real.rpow_nonneg hx₀.le _) (Real.sqrt_nonneg _)
  have hExp : 1 / 2 + a = δ := by dsimp [a]; ring
  rw [Real.sqrt_eq_rpow, Real.div_rpow hx₀.le (by norm_num), ← mul_div_right_comm,
    ← Real.rpow_add hx₀, hExp] at hCoord
  have hTwo : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hHalf := (div_le_iff₀ hTwo).mp hCoord
  exact hHalf.trans (by
    rw [mul_comm |y|]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 2 ≤ δ))
      (abs_le_labelBracket y) (abs_nonneg _) hCpos)

/-- The normalized profile power multiplying the forcing away from the core. -/
theorem profile_exterior_forcing_power_le {δ : ℝ} (hδ : 2 < δ) (hδ' : δ ≤ 5 / 2) (y : ℝ) :
    profile δ hδ y ^ (5 - 2 * δ) ≤
      (2 : ℝ) ^ (5 - 2 * δ) * labelBracket y ^ ((5 - 2 * δ) / δ) := by
  let f := profile δ hδ y
  let q := (5 - 2 * δ) / δ
  have hδ₀ : 0 < δ := by linarith
  have hf : 0 ≤ f := zero_le_one.trans (one_le_profile δ hδ y)
  have hq : 0 ≤ q := div_nonneg (by linarith) hδ₀.le
  have hExp : δ * q = 5 - 2 * δ := by dsimp [q]; field_simp [hδ₀.ne']
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hf _) (profile_height_power_le hδ y) hq
  change (f ^ δ) ^ q ≤ ((2 : ℝ) ^ δ * labelBracket y) ^ q at h
  have hb : 0 ≤ labelBracket y := Real.sqrt_nonneg _
  have hTwo : 0 ≤ (2 : ℝ) ^ δ := Real.rpow_nonneg (by norm_num) _
  rw [← Real.rpow_mul hf, hExp,
    Real.mul_rpow hTwo hb,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hExp] at h
  exact h

/-- The positive constant controlling the denominator outside the core. -/
noncomputable def derivativeSeparation (δ : ℝ) (hδ : 2 < δ) (d : ℝ) : ℝ :=
  (profile δ hδ d - 1) / profile δ hδ d / δ

theorem derivativeSeparation_pos {δ d : ℝ} (hδ : 2 < δ) (hd : 0 < d) :
    0 < derivativeSeparation δ hδ d := by
  have hf := one_lt_profile_of_ne_zero hδ hd.ne'
  exact div_pos (div_pos (sub_pos.mpr hf) (zero_lt_one.trans hf)) (by linarith)

/-- The exact product derivative in the signed coordinate gives a lower bound
on the absolute denominator at positive distance from zero. -/
theorem profile_exterior_denominator_ge {δ d y : ℝ} (hδ : 2 < δ)
    (hd : 0 < d) (hy : d ≤ |y|) :
    derivativeSeparation δ hδ d * profile δ hδ y ^ 2 / |y| ≤
      |profile δ hδ y * deriv (profile δ hδ) y| := by
  let f := profile δ hδ
  let a := (f d - 1) / f d
  have hδ₀ : 0 < δ := by linarith
  have hy₀ := hd.trans_le hy
  have hfd := one_lt_profile_of_ne_zero hδ hd.ne'
  have hfy : 1 ≤ f y := one_le_profile δ hδ y
  have hfy₀ := zero_lt_one.trans_le hfy
  have hMono : f d ≤ f y := profile_le_of_abs_le hδ (by rwa [abs_of_pos hd])
  have hRatio : a * f y ≤ f y - 1 := by
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans hfd)]
    nlinarith
  have hRatio₀ : 0 ≤ a * f y := mul_nonneg (div_nonneg (sub_nonneg.mpr hfd.le)
    (zero_le_one.trans hfd.le)) hfy₀.le
  have hAux : y * (f y * deriv f y) = (f y - 1) * (f y + (2 * δ - 1)) / δ := by
    have he : y * deriv f y = (f y - 1) * (f y + (2 * δ - 1)) / (δ * f y) :=
      profile_deriv_mul_label δ hδ y
    calc
      _ = f y * (y * deriv f y) := by ring
      _ = _ := by rw [he]; field_simp [hδ₀.ne', hfy₀.ne']
  have hAbs := congrArg abs hAux
  rw [abs_mul, abs_of_nonneg (div_nonneg
    (mul_nonneg (sub_nonneg.mpr hfy) (by linarith)) hδ₀.le)] at hAbs
  apply (div_le_iff₀ hy₀).2
  change (a / δ) * f y ^ 2 ≤ |f y * deriv f y| * |y|
  rw [mul_comm |f y * deriv f y|, hAbs, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hδ₀.le
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul hRatio (by linarith) hfy₀.le (sub_nonneg.mpr hfy)

/-- The exterior bound on the signed forcing quotient, before subtracting
the two modulation terms. The forcing `U` is normalized by the minimum height. -/
theorem exterior_forcing_quotient_le {δ d y B ε : ℝ} (hδ : 2 < δ) (hδ' : δ ≤ 5 / 2)
    (hd : 0 < d) (hy : d ≤ |y|) (hB : 0 ≤ B) {U : ℝ → ℝ}
    (hU : |U y - U 0| ≤ 2 * B * ε ^ 2 * profile δ hδ y ^ (1 + 2 * (3 - δ))) :
    |(U y - U 0) / (profile δ hδ y * deriv (profile δ hδ) y)| ≤
      (2 * B / derivativeSeparation δ hδ d * (2 : ℝ) ^ (5 - 2 * δ)) *
        ε ^ 2 * |y| * labelBracket y ^ ((5 - 2 * δ) / δ) := by
  let f := profile δ hδ y
  let c := derivativeSeparation δ hδ d
  let p := 1 + 2 * (3 - δ)
  let q := (5 - 2 * δ) / δ
  have hf : 0 < f := zero_lt_one.trans_le (one_le_profile δ hδ y)
  have hc : 0 < c := derivativeSeparation_pos hδ hd
  have hy₀ : 0 < |y| := hd.trans_le hy
  have hDen₀ : 0 < c * f ^ 2 / |y| := div_pos (mul_pos hc (pow_pos hf _)) hy₀
  have hDen := profile_exterior_denominator_ge hδ hd hy
  rw [abs_div]
  calc
    _ ≤ (2 * B * ε ^ 2 * f ^ p) / (c * f ^ 2 / |y|) := by
      apply (div_le_div_of_nonneg_right hU (hDen₀.le.trans hDen)).trans
      exact div_le_div_of_nonneg_left (by positivity) hDen₀ hDen
    _ = ((2 * B / c) * ε ^ 2 * |y|) * f ^ (5 - 2 * δ) := by
      have hF : f ^ p / f ^ 2 = f ^ (5 - 2 * δ) := by
        rw [← Real.rpow_sub_natCast hf.ne', show ((2 : ℕ) : ℝ) = 2 by norm_num]
        congr 1
        dsimp [p]
        ring
      rw [← hF]
      field_simp [hc.ne', hf.ne', hy₀.ne']
    _ ≤ ((2 * B / c) * ε ^ 2 * |y|) * ((2 : ℝ) ^ (5 - 2 * δ) * labelBracket y ^ q) :=
      mul_le_mul_of_nonneg_left (profile_exterior_forcing_power_le hδ hδ' y) (by positivity)
    _ = _ := by dsimp only [c, q]; ring

/-- The exterior contribution to the modulated forcing bound. The two
local jet bounds enter through the sum of the absolute modulation coefficients. -/
theorem exterior_modulated_forcing_le {δ d y B A J ε α M₀ M₁ : ℝ}
    (hδ : 2 < δ) (hδ' : δ ≤ 5 / 2) (hd : 0 < d) (hy : d ≤ |y|)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hα : 0 ≤ α) {U S S' : ℝ → ℝ}
    (hU : |U y - U 0| ≤ 2 * B * ε ^ 2 * profile δ hδ y ^ (1 + 2 * (3 - δ)))
    (hS₀ : S 0 = 0)
    (hS : ∀ z ∈ uIcc 0 y, HasDerivWithinAt S (S' z) (uIcc 0 y) z)
    (hSlope : ∀ z ∈ uIcc 0 y, 0 ≤ S' z ∧ S' z ≤ A)
    (hMod : |M₀| + |M₁| ≤ J * ε ^ 2) :
    let Q := 2 * B / derivativeSeparation δ hδ d * (2 : ℝ) ^ (5 - 2 * δ)
    let K := (A * Q + (d⁻¹ + A) * J) / min d 1 ^ α
    |((U y - U 0) / (profile δ hδ y * deriv (profile δ hδ) y)) * S' y - M₀ - M₁ * S y| ≤
      K * ε ^ 2 * |y| * min |y| 1 ^ α * labelBracket y ^ ((5 - 2 * δ) / δ) := by
  let V := (U y - U 0) / (profile δ hδ y * deriv (profile δ hδ) y)
  let Q := 2 * B / derivativeSeparation δ hδ d * (2 : ℝ) ^ (5 - 2 * δ)
  let C := A * Q + (d⁻¹ + A) * J
  let a := min d 1 ^ α
  let b := labelBracket y ^ ((5 - 2 * δ) / δ)
  let K := C / a
  have hDen := derivativeSeparation_pos hδ hd
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < a := Real.rpow_pos_of_pos (lt_min hd zero_lt_one) _
  have hb : 1 ≤ b := Real.one_le_rpow (one_le_labelBracket y)
    (div_nonneg (by linarith) (by linarith))
  have hK : 0 ≤ K := div_nonneg hC ha.le
  have hCut : a ≤ min |y| 1 ^ α :=
    Real.rpow_le_rpow (le_min hd.le zero_le_one) (min_le_min hy le_rfl) hα
  have hyI : y ∈ uIcc (0 : ℝ) y := right_mem_uIcc
  have hSbound : |S y| ≤ A * |y| := by
    simpa only [Real.norm_eq_abs, hS₀, sub_zero] using
      (convex_uIcc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le hS
        (fun z hz => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hSlope z hz).1]
          using (hSlope z hz).2) left_mem_uIcc hyI
  have hVbound : |V * S' y| ≤ A * (Q * ε ^ 2 * |y| * b) := by
    rw [abs_mul, abs_of_nonneg (hSlope y hyI).1, mul_comm |V|]
    exact mul_le_mul (hSlope y hyI).2 (exterior_forcing_quotient_le hδ hδ' hd hy hB hU)
      (abs_nonneg _) hA
  have hM₀ : |M₀| ≤ J * ε ^ 2 := (le_add_of_nonneg_right (abs_nonneg _)).trans hMod
  have hM₁ : |M₁| ≤ J * ε ^ 2 := (le_add_of_nonneg_left (abs_nonneg _)).trans hMod
  have hM₀scaled : |M₀| ≤ (J * ε ^ 2) * (d⁻¹ * |y|) := by
    calc
      _ ≤ J * ε ^ 2 := hM₀
      _ = (J * ε ^ 2) * (d⁻¹ * d) := by rw [inv_mul_cancel₀ hd.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hd.le))
        (by positivity)
  have hM₁scaled : |M₁ * S y| ≤ (J * ε ^ 2) * (A * |y|) := by
    rw [abs_mul]
    exact mul_le_mul hM₁ hSbound (abs_nonneg _) (by positivity)
  have hAffine : |M₀| + |M₁ * S y| ≤ ((d⁻¹ + A) * J * ε ^ 2 * |y|) * b := by
    calc
      _ ≤ (J * ε ^ 2) * (d⁻¹ * |y|) + (J * ε ^ 2) * (A * |y|) :=
        add_le_add hM₀scaled hM₁scaled
      _ = (d⁻¹ + A) * J * ε ^ 2 * |y| := by ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (by positivity :
          0 ≤ (d⁻¹ + A) * J * ε ^ 2 * |y|)
  show |V * S' y - M₀ - M₁ * S y| ≤ K * ε ^ 2 * |y| * min |y| 1 ^ α * b
  have hShift : |V * S' y - M₀ - M₁ * S y| ≤ |V * S' y| + (|M₀| + |M₁ * S y|) := by
    calc
      _ ≤ |V * S' y - M₀| + |M₁ * S y| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (V * S' y - M₀) (-(M₁ * S y))
      _ ≤ (|V * S' y| + |M₀|) + |M₁ * S y| := by
        exact add_le_add (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (V * S' y) (-M₀))
          le_rfl
      _ = _ := add_assoc _ _ _
  calc
    _ ≤ |V * S' y| + (|M₀| + |M₁ * S y|) := hShift
    _ ≤ A * (Q * ε ^ 2 * |y| * b) + ((d⁻¹ + A) * J * ε ^ 2 * |y|) * b :=
      add_le_add hVbound hAffine
    _ = C * ε ^ 2 * |y| * b := by dsimp only [C]; ring
    _ = K * ε ^ 2 * |y| * a * b := by
      have hKa : K * a = C := div_mul_cancel₀ _ ha.ne'
      rw [← hKa]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (by positivity))
      (zero_le_one.trans hb)

end DropFormation.Manuscript.S06.Prop01Exterior
