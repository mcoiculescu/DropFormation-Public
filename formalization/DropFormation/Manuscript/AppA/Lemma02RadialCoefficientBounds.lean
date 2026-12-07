import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# Dependence of the radial chart coefficients on the height

Uniform convergence of the height and its first derivative controls the
inverse differential and the volume weight on the fixed unit cylinder.
-/

open ContinuousLinearMap Set

namespace DropFormation.Manuscript.AppA.Lemma02RadialCoefficientBounds

open AppB.ScreenedPressureSlab AppC.Prop01GraphChange

private def transverseCartesian (v : Cartesian) : Cartesian := WithLp.toLp 2 ![v 0, v 1, 0]

private theorem norm_transverseCartesian (v : Cartesian) :
    ‖transverseCartesian v‖ = ‖transversePart v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  change v 0 ^ 2 + v 1 ^ 2 + (0 : ℝ) ^ 2 = v 0 ^ 2 + v 1 ^ 2
  simp

private theorem norm_transverseCartesian_le (v : Cartesian) : ‖transverseCartesian v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change v 0 ^ 2 + v 1 ^ 2 + (0 : ℝ) ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  nlinarith only [sq_nonneg (v 2)]

theorem radialDifferential_one_zero (x : Cartesian) :
    radialDifferential 1 0 x = ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;> simp

theorem norm_radialDifferential_sub_le (a b c d : ℝ) (x : Cartesian) :
    ‖radialDifferential a b x - radialDifferential c d x‖ ≤
      |a - c| + |b - d| * ‖transversePart x‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  have hSplit : (radialDifferential a b x - radialDifferential c d x) v =
      (a - c) • transverseCartesian v + ((b - d) * v 2) • transverseCartesian x := by
    ext i
    fin_cases i <;> simp [transverseCartesian, _root_.sub_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hAxial : |v 2| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v (2 : Fin 3)
  rw [hSplit]
  calc
    _ ≤ ‖(a - c) • transverseCartesian v‖ + ‖((b - d) * v 2) • transverseCartesian x‖ :=
      norm_add_le _ _
    _ = |a - c| * ‖transverseCartesian v‖ + (|b - d| * |v 2|) * ‖transverseCartesian x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ |a - c| * ‖v‖ + (|b - d| * ‖v‖) * ‖transversePart x‖ := by
      rw [norm_transverseCartesian x]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_transverseCartesian_le v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAxial (abs_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

theorem norm_radialDifferential_sub_id_le (a b : ℝ) (x : Cartesian) :
    ‖radialDifferential a b x - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      |a - 1| + |b| * ‖transversePart x‖ := by
  simpa only [radialDifferential_one_zero, sub_zero] using norm_radialDifferential_sub_le a b 1 0 x

private theorem abs_reciprocal_sub_le {p q : ℝ}
    (hp : (9 / 10 : ℝ) ≤ p) (hq : (9 / 10 : ℝ) ≤ q) :
    |1 / p - 1 / q| ≤ 2 * |p - q| := by
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hp
  have hq₀ : 0 < q := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hq
  have hProduct : (1 / 2 : ℝ) ≤ p * q := by
    have h := mul_le_mul hp hq (by norm_num : (0 : ℝ) ≤ 9 / 10) hp₀.le
    exact (by norm_num : (1 / 2 : ℝ) ≤ (9 / 10) * (9 / 10)).trans h
  rw [show 1 / p - 1 / q = (q - p) / (p * q) by field_simp [hp₀.ne', hq₀.ne'],
    abs_div, abs_of_pos (mul_pos hp₀ hq₀), abs_sub_comm q p]
  calc
    _ ≤ |p - q| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hProduct
    _ = _ := by ring

private theorem abs_inverseSlope_sub_le {p q dp dq : ℝ}
    (hp : (9 / 10 : ℝ) ≤ p) (hq : (9 / 10 : ℝ) ≤ q) (hdq : |dq| ≤ 1 / 40) :
    |-(dp / p) - -(dq / q)| ≤ 2 * |dp - dq| + 2 * |p - q| := by
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hp
  have hq₀ : 0 < q := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hq
  have hFirst : |dp - dq| / p ≤ 2 * |dp - dq| := by
    calc
      _ ≤ |dp - dq| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        ((by norm_num : (1 / 2 : ℝ) ≤ 9 / 10).trans hp)
      _ = _ := by ring
  have hSecond : |dq| * |1 / q - 1 / p| ≤ 2 * |p - q| := by
    calc
      _ ≤ 1 * |1 / q - 1 / p| := mul_le_mul_of_nonneg_right (hdq.trans (by norm_num)) (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul, abs_sub_comm p q]
        exact abs_reciprocal_sub_le hq hp
  rw [show -(dp / p) - -(dq / q) = -(dp - dq) / p + dq * (1 / q - 1 / p) by
    field_simp [hp₀.ne', hq₀.ne']
    ring]
  calc
    _ ≤ |-(dp - dq) / p| + |dq * (1 / q - 1 / p)| := abs_add_le _ _
    _ = |dp - dq| / p + |dq| * |1 / q - 1 / p| := by
      rw [abs_div, abs_neg, abs_of_pos hp₀, abs_mul]
    _ ≤ _ := add_le_add hFirst hSecond

private theorem abs_sq_sub_le {p q : ℝ} (hp : (9 / 10 : ℝ) ≤ p) (hq : (9 / 10 : ℝ) ≤ q)
    (hp' : p ≤ 11 / 10) (hq' : q ≤ 11 / 10) : |p ^ 2 - q ^ 2| ≤ 3 * |p - q| := by
  have hSum₀ : 0 ≤ p + q := by linarith only [hp, hq]
  have hSum : p + q ≤ 3 := by linarith only [hp', hq']
  rw [show p ^ 2 - q ^ 2 = (p - q) * (p + q) by ring, abs_mul, abs_of_nonneg hSum₀, mul_comm]
  exact mul_le_mul_of_nonneg_right hSum (abs_nonneg _)

/-- Uniform differences of heights and slopes give uniform differences of
the inverse differential and squared-height Jacobian on the unit cylinder. -/
theorem radialKornCoefficients_difference_bound {h k : ℝ → ℝ} {δ₀ δ₁ : ℝ}
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hk : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ k z ∧ k z ≤ 11 / 10)
    (hk' : ∀ z ∈ Icc (-1) 1, |deriv k z| ≤ 1 / 40)
    (hDiff : ∀ z ∈ Icc (-1) 1, |h z - k z| ≤ δ₀)
    (hSlope : ∀ z ∈ Icc (-1) 1, |deriv h z - deriv k z| ≤ δ₁)
    {x : Cartesian} (hx : x ∈ unitSlab (fun _ => 1) 1) :
    ‖inverseDifferential 1 h x - inverseDifferential 1 k x‖ ≤ 4 * δ₀ + 2 * δ₁ ∧
      |h (x 2) ^ 2 - k (x 2) ^ 2| ≤ 3 * δ₀ := by
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hx.1
  have hz : x 2 ∈ Icc (-1 : ℝ) 1 := ⟨hLo.le, hHi.le⟩
  have hRadius : ‖transversePart x‖ ≤ 1 := hx.2.le
  have hRecip := abs_reciprocal_sub_le (hh _ hz).1 (hk _ hz).1
  have hSlopeRecip := abs_inverseSlope_sub_le (dp := deriv h (x 2)) (hh _ hz).1 (hk _ hz).1 (hk' _ hz)
  constructor
  · unfold inverseDifferential
    refine (norm_radialDifferential_sub_le _ _ _ _ x).trans ?_
    calc
      _ ≤ |1 / h (x 2) - 1 / k (x 2)| +
          |-(deriv h (x 2) / h (x 2)) - -(deriv k (x 2) / k (x 2))| := by
        refine add_le_add le_rfl ?_
        exact (mul_le_mul_of_nonneg_left hRadius (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ _ := by
        have hHeight := hDiff _ hz
        have hDerivative := hSlope _ hz
        linarith only [hRecip, hSlopeRecip, hHeight, hDerivative]
  · exact (abs_sq_sub_le (hh _ hz).1 (hk _ hz).1 (hh _ hz).2 (hk _ hz).2).trans
      (mul_le_mul_of_nonneg_left (hDiff _ hz) (by norm_num))

/-- The first-order chart coefficients on the unit cylinder share bounded norms. -/
theorem radialKornCoefficients_bound {h : ℝ → ℝ}
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hh' : ∀ z ∈ Icc (-1) 1, |deriv h z| ≤ 1 / 40)
    {x : Cartesian} (hx : x ∈ unitSlab (fun _ => 1) 1) :
    ‖inverseDifferential 1 h x‖ ≤ 2 ∧ |h (x 2) ^ 2| ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ Cartesian
  have hI : inverseDifferential 1 (fun _ => 1) x = I := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [I, inverseDifferential]
  have hDiff (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : |h z - 1| ≤ 1 / 10 := by
    obtain ⟨hLo, hHi⟩ := hh z hz
    exact abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hSub := (radialKornCoefficients_difference_bound (k := fun _ => 1) (δ₀ := 1 / 10) (δ₁ := 1 / 40)
    hh (fun _ _ => by norm_num) (fun _ _ => by simp) hDiff
    (fun z hz => by simpa using hh' z hz) hx).1
  rw [hI] at hSub
  have hId : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hz : x 2 ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hx.1).1.le, (abs_lt.mp hx.1).2.le⟩
  have hPos : 0 ≤ h (x 2) := (by norm_num : (0 : ℝ) ≤ 9 / 10).trans (hh _ hz).1
  constructor
  · calc
      ‖inverseDifferential 1 h x‖ = ‖inverseDifferential 1 h x - I + I‖ := by rw [sub_add_cancel]
      _ ≤ ‖inverseDifferential 1 h x - I‖ + ‖I‖ := norm_add_le _ _
      _ ≤ 2 := by linarith only [hSub, hId]
  · rw [abs_of_nonneg (sq_nonneg _)]
    have hSq := (sq_le_sq₀ hPos (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr (hh _ hz).2
    exact hSq.trans (by norm_num)

end DropFormation.Manuscript.AppA.Lemma02RadialCoefficientBounds
