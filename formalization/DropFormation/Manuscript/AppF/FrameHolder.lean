import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace DropFormation.Manuscript.AppF.FrameHolder

open Set

lemma inverse_cube_bound {v : ℝ} (hv : (1 / 2 : ℝ) ≤ v) : |v⁻¹ ^ 3| ≤ 8 := by
  have hpos : 0 < v := by linarith
  have hi0 : 0 ≤ v⁻¹ := inv_nonneg.mpr hpos.le
  have hi2 : v⁻¹ ≤ 2 := by
    rw [← one_div]; apply (div_le_iff₀ hpos).2; linarith
  rw [abs_of_nonneg (pow_nonneg hi0 3)]
  exact (pow_le_pow_left₀ hi0 hi2 3).trans_eq (by norm_num)

lemma inverse_cube_difference {v w : ℝ} (hv : (1 / 2 : ℝ) ≤ v)
    (hw : (1 / 2 : ℝ) ≤ w) : |v⁻¹ ^ 3 - w⁻¹ ^ 3| ≤ 48 * |v - w| := by
  have hvpos : 0 < v := by linarith
  have hwpos : 0 < w := by linarith
  have hiv : v⁻¹ ∈ Icc 0 2 := by
    refine ⟨inv_nonneg.mpr hvpos.le, ?_⟩
    rw [← one_div]; apply (div_le_iff₀ hvpos).2; linarith
  have hiw : w⁻¹ ∈ Icc 0 2 := by
    refine ⟨inv_nonneg.mpr hwpos.le, ?_⟩
    rw [← one_div]; apply (div_le_iff₀ hwpos).2; linarith
  have hi : |v⁻¹ - w⁻¹| ≤ 4 * |v - w| := by
    have hrew : v⁻¹ - w⁻¹ = (w-v) / (v*w) := by
      field_simp [ne_of_gt hvpos, ne_of_gt hwpos]
    rw [hrew, abs_div, abs_sub_comm w v, abs_of_pos (mul_pos hvpos hwpos)]
    apply (div_le_iff₀ (mul_pos hvpos hwpos)).2
    have hp : (1/4 : ℝ) ≤ v*w := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)]
    nlinarith [mul_nonneg (abs_nonneg (v-w)) (show 0 ≤ 4*(v*w)-1 by linarith)]
  have hs : v⁻¹ ^ 2 + v⁻¹ * w⁻¹ + w⁻¹ ^ 2 ≤ 12 := by
    have h1 : v⁻¹ ^ 2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hiv.1 hiv.2 2
    have h2 : w⁻¹ ^ 2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hiw.1 hiw.2 2
    have h3 := mul_le_mul hiv.2 hiw.2 hiw.1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hs0 : 0 ≤ v⁻¹ ^ 2 + v⁻¹ * w⁻¹ + w⁻¹ ^ 2 := by positivity
  calc
    |v⁻¹ ^ 3 - w⁻¹ ^ 3| = |v⁻¹ - w⁻¹| * (v⁻¹ ^ 2 + v⁻¹ * w⁻¹ + w⁻¹ ^ 2) := by
      rw [show v⁻¹ ^ 3 - w⁻¹ ^ 3 = (v⁻¹ - w⁻¹) * (v⁻¹ ^ 2 + v⁻¹ * w⁻¹ + w⁻¹ ^ 2) by ring,
        abs_mul, abs_of_nonneg hs0]
    _ ≤ (4 * |v-w|) * 12 := mul_le_mul hi hs hs0 (by positivity)
    _ = 48 * |v-w| := by ring

/-- Natural length in a window in which the radius is bounded below by one half. -/
lemma natural_distance_le {b : ℝ → ℝ} {A B x y : ℝ}
    (hb : ∀ z ∈ Icc A B, (1/2 : ℝ) ≤ b z)
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
    |∫ z in x..y, (b z)⁻¹| ≤ 2 * |x-y| := by
  rw [← Real.norm_eq_abs, abs_sub_comm x y]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro z hz
  have hz' : z ∈ Icc A B := ⟨le_trans (le_min hx.1 hy.1) hz.1.le,
    le_trans hz.2 (max_le hx.2 hy.2)⟩
  have hpos : 0 < b z := by linarith [hb z hz']
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← one_div]
  exact (div_le_iff₀ hpos).2 (by linarith [hb z hz'])

/-- The natural modulus extends to unit Euclidean separations by splitting the segment once. -/
lemma a4_difference {a4 : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {A B C u α x y : ℝ}
    (hC : 0 ≤ C) (hu : 0 < u) (hα : 0 < α)
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : |x-y| ≤ 1)
    (hd0 : ∀ x y, 0 ≤ d x y)
    (hd : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, d x y ≤ 2*|x-y|)
    (ha : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, d x y ≤ 1 →
      |a4 x - a4 y| ≤ C * u ^ (4+α) * (d x y)^α) :
    |a4 x - a4 y| ≤ 2*C*u^(4+α)*|x-y|^α := by
  let mid := (x+y)/2
  have hm : mid ∈ Icc A B := ⟨by dsimp [mid]; linarith [hx.1, hy.1],
    by dsimp [mid]; linarith [hx.2, hy.2]⟩
  have dx : d x mid ≤ |x-y| := by
    refine (hd x hx mid hm).trans_eq ?_
    rw [show x-mid = (x-y)/2 by dsimp [mid]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have dy : d mid y ≤ |x-y| := by
    refine (hd mid hm y hy).trans_eq ?_
    rw [show mid-y = (x-y)/2 by dsimp [mid]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have hn : 0 ≤ C * u ^ (4+α) := by positivity
  have h1 := (ha x hx mid hm (dx.trans hxy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd0 x mid) dx hα.le) hn)
  have h2 := (ha mid hm y hy (dy.trans hxy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd0 mid y) dy hα.le) hn)
  calc
    |a4 x - a4 y| ≤ |a4 x - a4 mid| + |a4 mid - a4 y| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (a4 x-a4 mid) (a4 mid-a4 y)
    _ ≤ 2*C*u^(4+α)*|x-y|^α := by linarith

/-- Hölder estimate for the rescaled fourth derivative `b⁻³ a₄` of Lemma F.3. -/
theorem fourth_derivative_holder {b a4 : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {A B C u α x y : ℝ}
    (hC : 0 ≤ C) (hu : 0 < u) (hu1 : u ≤ 1) (hα : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : |x-y| ≤ 1)
    (hb : ∀ z ∈ Icc A B, (1/2 : ℝ) ≤ b z)
    (hlip : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, |b x-b y| ≤ 2*u*|x-y|)
    (ha0 : ∀ z ∈ Icc A B, |a4 z| ≤ C*u^4)
    (hd0 : ∀ x y, 0 ≤ d x y)
    (hd : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, d x y ≤ 2*|x-y|)
    (ha : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, d x y ≤ 1 →
      |a4 x - a4 y| ≤ C * u ^ (4+α) * (d x y)^α) :
    |(b x)⁻¹ ^ 3 * a4 x - (b y)⁻¹ ^ 3 * a4 y| ≤ 112*C*u^(4+α)*|x-y|^α := by
  have h1 := a4_difference hC hu hα hx hy hxy hd0 hd ha
  have hb1 := inverse_cube_bound (hb x hx)
  have hb2 := (inverse_cube_difference (hb x hx) (hb y hy)).trans
    (mul_le_mul_of_nonneg_left (hlip x hx y hy) (by norm_num))
  have hlow : |x-y| ≤ |x-y|^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x-y)) hxy hα.le hα1.le
  have hup : u ^ 5 ≤ u ^ (4+α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num; linarith)
  calc
    |(b x)⁻¹ ^ 3 * a4 x - (b y)⁻¹ ^ 3 * a4 y|
        ≤ |(b x)⁻¹ ^ 3| * |a4 x-a4 y| + |(b x)⁻¹ ^ 3 - (b y)⁻¹ ^ 3| * |a4 y| := by
      rw [show (b x)⁻¹ ^ 3 * a4 x - (b y)⁻¹ ^ 3 * a4 y =
        (b x)⁻¹ ^ 3 * (a4 x-a4 y) + ((b x)⁻¹ ^ 3 - (b y)⁻¹ ^ 3) * a4 y by ring,
        ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ 8*(2*C*u^(4+α)*|x-y|^α) + (48*(2*u*|x-y|))*(C*u^4) :=
      add_le_add (mul_le_mul hb1 h1 (abs_nonneg _) (by norm_num))
        (mul_le_mul hb2 (ha0 y hy) (abs_nonneg _) (by positivity))
    _ = 16*C*(u^(4+α)*|x-y|^α) + 96*C*(u^5*|x-y|) := by ring
    _ ≤ 16*C*(u^(4+α)*|x-y|^α) + 96*C*(u^(4+α)*|x-y|^α) := by
      have hprod := mul_le_mul hup hlow (abs_nonneg _) (by positivity : 0 ≤ u^(4+α))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (show 0 ≤ 96*C by positivity))
    _ = 112*C*u^(4+α)*|x-y|^α := by ring

end DropFormation.Manuscript.AppF.FrameHolder
