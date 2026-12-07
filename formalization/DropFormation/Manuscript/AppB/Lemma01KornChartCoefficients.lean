import DropFormation.Manuscript.AppA.Lemma02RadialCoefficientBounds
import DropFormation.Manuscript.AppC.Lemma02GraphChartBounds
import DropFormation.Manuscript.AppC.Prop01GraphL2

/-!
# Radial chart coefficients for the local slab lemma

The radial chart estimates used in Appendix A apply to the normalized slabs
in Lemma B.1 with an arbitrary common slope bound. All numerical hypotheses
are imposed only on the closed axial interval of the slab.
-/

open ContinuousLinearMap Set

namespace DropFormation.Manuscript.AppB.Lemma01KornChartCoefficients

open ScreenedPressureSlab AppC.Lemma02RadiusSlab AppC.Prop01GraphChange AppC.Prop01GraphL2 AppA.Lemma01Piola
open AppA.Lemma02RadialCoefficientBounds
  (norm_radialDifferential_sub_le norm_radialDifferential_sub_id_le)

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

private theorem abs_inverseSlope_sub_le {p q dp dq K : ℝ}
    (hp : (9 / 10 : ℝ) ≤ p) (hq : (9 / 10 : ℝ) ≤ q) (hdq : |dq| ≤ K) :
    |-(dp / p) - -(dq / q)| ≤ 2 * |dp - dq| + 2 * K * |p - q| := by
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hp
  have hq₀ : 0 < q := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hq
  have hK : 0 ≤ K := (abs_nonneg _).trans hdq
  have hFirst : |dp - dq| / p ≤ 2 * |dp - dq| := by
    calc
      _ ≤ |dp - dq| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        ((by norm_num : (1 / 2 : ℝ) ≤ 9 / 10).trans hp)
      _ = _ := by ring
  have hSecond : |dq| * |1 / q - 1 / p| ≤ 2 * K * |p - q| := by
    calc
      _ ≤ K * |1 / q - 1 / p| := mul_le_mul_of_nonneg_right hdq (abs_nonneg _)
      _ ≤ K * (2 * |p - q|) := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [abs_sub_comm (1 / q) (1 / p)]
        exact abs_reciprocal_sub_le hp hq
      _ = _ := by ring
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

private theorem axial_mem_Icc {h : ℝ → ℝ} {x : Cartesian} (hx : x ∈ unitSlab h 1) :
    x 2 ∈ Icc (-1 : ℝ) 1 :=
  ⟨(abs_lt.mp hx.1).1.le, (abs_lt.mp hx.1).2.le⟩

private theorem abs_height_sub_one_le {p : ℝ} (hp : (9 / 10 : ℝ) ≤ p ∧ p ≤ 11 / 10) :
    |p - 1| ≤ 1 / 10 :=
  abs_le.mpr ⟨by linarith only [hp.1], by linarith only [hp.2]⟩

/-- The forward radial differential depends Lipschitz continuously on the
height and slope on the fixed cylinder. -/
theorem radialDifferential_difference_bound {h k : ℝ → ℝ} {δ₀ δ₁ : ℝ}
    (hDiff : ∀ z ∈ Icc (-1) 1, |h z - k z| ≤ δ₀)
    (hSlope : ∀ z ∈ Icc (-1) 1, |deriv h z - deriv k z| ≤ δ₁)
    {x : Cartesian} (hx : x ∈ unitSlab (fun _ => 1) 1) :
    ‖differential 1 h x - differential 1 k x‖ ≤ δ₀ + δ₁ := by
  have hz := axial_mem_Icc hx
  have hRadius : ‖transversePart x‖ ≤ 1 := hx.2.le
  simp only [differential, div_one]
  refine (norm_radialDifferential_sub_le _ _ _ _ x).trans ?_
  exact add_le_add (hDiff _ hz)
    (((mul_le_mul_of_nonneg_left hRadius (abs_nonneg _)).trans_eq (mul_one _)).trans (hSlope _ hz))

/-- The inverse differential and squared-height Jacobian depend uniformly
on height and slope on the fixed cylinder. -/
theorem radialKornCoefficients_difference_bound {h k : ℝ → ℝ} {K δ₀ δ₁ : ℝ}
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hk : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ k z ∧ k z ≤ 11 / 10)
    (hk' : ∀ z ∈ Icc (-1) 1, |deriv k z| ≤ K)
    (hDiff : ∀ z ∈ Icc (-1) 1, |h z - k z| ≤ δ₀)
    (hSlope : ∀ z ∈ Icc (-1) 1, |deriv h z - deriv k z| ≤ δ₁)
    {x : Cartesian} (hx : x ∈ unitSlab (fun _ => 1) 1) :
    ‖inverseDifferential 1 h x - inverseDifferential 1 k x‖ ≤ (2 + 2 * K) * δ₀ + 2 * δ₁ ∧
      |h (x 2) ^ 2 - k (x 2) ^ 2| ≤ 3 * δ₀ := by
  have hz := axial_mem_Icc hx
  have hRadius : ‖transversePart x‖ ≤ 1 := hx.2.le
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk' _ hz)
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
        have hHeight := mul_le_mul_of_nonneg_left (hDiff _ hz) (show 0 ≤ 2 + 2 * K by positivity)
        have hDerivative := mul_le_mul_of_nonneg_left (hSlope _ hz) (show 0 ≤ (2 : ℝ) by norm_num)
        nlinarith only [hRecip, hSlopeRecip, hHeight, hDerivative]
  · exact (abs_sq_sub_le (hh _ hz).1 (hk _ hz).1 (hh _ hz).2 (hk _ hz).2).trans
      (mul_le_mul_of_nonneg_left (hDiff _ hz) (by norm_num))

/-- The inverse differential and volume weight have bounds depending only
on the common slope bound. -/
theorem radialKornCoefficients_bound {h : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hh' : ∀ z ∈ Icc (-1) 1, |deriv h z| ≤ K)
    {x : Cartesian} (hx : x ∈ unitSlab (fun _ => 1) 1) :
    ‖inverseDifferential 1 h x‖ ≤ 2 + 3 * K ∧ |h (x 2) ^ 2| ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ Cartesian
  have hI : inverseDifferential 1 (fun _ => 1) x = I := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [I, inverseDifferential]
  have hSub := (radialKornCoefficients_difference_bound (k := fun _ => 1)
    (K := K) (δ₀ := 1 / 10) (δ₁ := K) hh (fun _ _ => by norm_num)
    (fun _ _ => by simpa using hK) (fun z hz => abs_height_sub_one_le (hh z hz))
    (fun z hz => by simpa using hh' z hz) hx).1
  rw [hI] at hSub
  have hId : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hz := axial_mem_Icc hx
  have hPos : 0 ≤ h (x 2) := (by norm_num : (0 : ℝ) ≤ 9 / 10).trans (hh _ hz).1
  constructor
  · calc
      ‖inverseDifferential 1 h x‖ = ‖inverseDifferential 1 h x - I + I‖ := by rw [sub_add_cancel]
      _ ≤ ‖inverseDifferential 1 h x - I‖ + ‖I‖ := norm_add_le _ _
      _ ≤ 2 + 3 * K := by linarith only [hSub, hId, hK]
  · rw [abs_of_nonneg (sq_nonneg _)]
    have hSq := (sq_le_sq₀ hPos (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr (hh _ hz).2
    exact hSq.trans (by norm_num)

/-- Both first derivatives of the normalized radial chart have operator
norm at most `2 + 3 * K`. Both Jacobian magnitudes are at most two. -/
theorem normalizedSlab_firstDerivative_bounds {h : ℝ → ℝ} {K : ℝ}
    (hc : ContDiff ℝ 1 h) (hp : ∀ z, 0 < h z) (hK : 0 ≤ K)
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hh' : ∀ z ∈ Icc (-1) 1, |deriv h z| ≤ K) :
    let F := graphChart (show 0 < (1 : ℝ) by norm_num) hc.continuous hp
    (∀ x ∈ unitSlab (fun _ => 1) 1, ‖fderiv ℝ F x‖ ≤ 2 + 3 * K ∧ jacobian F x ≤ 2) ∧
      ∀ y ∈ unitSlab h 1, ‖fderiv ℝ F.symm y‖ ≤ 2 + 3 * K ∧ jacobian F.symm y ≤ 2 := by
  let rPos : 0 < (1 : ℝ) := by norm_num
  let F := graphChart rPos hc.continuous hp
  let U := unitSlab (fun _ => 1) 1
  let V := unitSlab h 1
  let I := ContinuousLinearMap.id ℝ Cartesian
  have hId : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hPre : F ⁻¹' V = U := graphChart_preimage_unitSlab rPos hc.continuous hp
  constructor
  · intro x hx
    change ‖fderiv ℝ F x‖ ≤ 2 + 3 * K ∧ jacobian F x ≤ 2
    have hx₀ : x ∈ U := hx
    have hz := axial_mem_Icc hx₀
    have hDiff : fderiv ℝ F x = radialDifferential (h (x 2)) (deriv h (x 2)) x := by
      simpa only [differential, div_one] using
        (hasFDerivAt_graphChart rPos hc.continuous hp (hc.differentiable one_ne_zero (x 2))).fderiv
    have hBound : ‖fderiv ℝ F x - I‖ ≤ 1 / 10 + K := by
      rw [hDiff]
      refine (norm_radialDifferential_sub_id_le _ _ x).trans ?_
      refine add_le_add (abs_height_sub_one_le (hh _ hz)) ?_
      have hRadius : ‖transversePart x‖ ≤ 1 := hx₀.2.le
      exact ((mul_le_mul_of_nonneg_left hRadius (abs_nonneg _)).trans_eq (mul_one _)).trans (hh' _ hz)
    constructor
    · calc
        ‖fderiv ℝ F x‖ = ‖fderiv ℝ F x - I + I‖ := by rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ F x - I‖ + ‖I‖ := norm_add_le _ _
        _ ≤ 2 + 3 * K := by linarith only [hBound, hId, hK]
    · rw [graphChart_jacobian rPos hc hp, div_one]
      have hWeight := (radialKornCoefficients_bound hK hh hh' hx₀).2
      rwa [abs_of_nonneg (sq_nonneg _)] at hWeight
  · intro y hy
    change ‖fderiv ℝ F.symm y‖ ≤ 2 + 3 * K ∧ jacobian F.symm y ≤ 2
    have hy₀ : y ∈ V := hy
    have hz := axial_mem_Icc hy₀
    constructor
    · obtain ⟨x, rfl⟩ := F.surjective y
      have hx : x ∈ U := by
        rw [← hPre]
        exact hy₀
      rw [fderiv_graphChart_symm_image rPos hc hp x]
      exact (radialKornCoefficients_bound hK hh hh' hx).1
    · rw [inverseJacobian rPos hc hp y]
      have hR : 1 / h (y 2) ≤ 10 / 9 := by
        calc
          _ ≤ 1 / (9 / 10 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (hh _ hz).1
          _ = _ := by norm_num
      have hSq := (sq_le_sq₀ (div_nonneg zero_le_one (hp (y 2)).le)
        (by norm_num : (0 : ℝ) ≤ 10 / 9)).mpr hR
      exact hSq.trans (by norm_num)

end DropFormation.Manuscript.AppB.Lemma01KornChartCoefficients
