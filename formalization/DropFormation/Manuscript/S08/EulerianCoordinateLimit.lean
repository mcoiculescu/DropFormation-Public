import DropFormation.Definitions.EulerianProfile
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the rescaled Eulerian coordinate

The primitive of the inverse-square profile converges uniformly on every
fixed label interval. The multiplicative scale then gives the coordinate
in the definition of the Eulerian similarity profile.
-/

namespace DropFormation.Manuscript.S08.EulerianCoordinateLimit

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem invSquared_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ 2 * |a - b| := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hInvEq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha₀.ne', hb₀.ne']
  have hInv : |a⁻¹ - b⁻¹| ≤ |a - b| := by
    rw [hInvEq, abs_div, abs_sub_comm b a, abs_of_pos (mul_pos ha₀ hb₀)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)
  have hSum₀ : 0 ≤ a⁻¹ + b⁻¹ := add_nonneg (inv_nonneg.mpr ha₀.le) (inv_nonneg.mpr hb₀.le)
  have hSum : a⁻¹ + b⁻¹ ≤ 2 := by
    have ha' : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    linarith only [ha', hb']
  rw [← inv_pow, ← inv_pow, sq_sub_sq, abs_mul, abs_of_nonneg hSum₀]
  exact mul_le_mul hSum hInv (abs_nonneg _) (by norm_num)

/-- The integrated inverse-square profile preserves local uniform convergence on a fixed box. -/
theorem tendstoUniformlyOn_inverseSquarePrimitive {ι : Type*} {l : Filter ι} {K : ℝ}
    {X : ι → ℝ → ℝ} {f : ℝ → ℝ} (hK : 0 < K)
    (hX : ∀ᶠ t in l, ContinuousOn (X t) (Icc (-K) K) ∧ ∀ x ∈ Icc (-K) K, 1 ≤ X t x)
    (hf : ContinuousOn f (Icc (-K) K)) (hf₁ : ∀ x ∈ Icc (-K) K, 1 ≤ f x)
    (hLim : TendstoUniformlyOn X f l (Icc (-K) K)) :
    TendstoUniformlyOn (fun t y => ∫ x in 0..y, (X t x ^ 2)⁻¹)
      (fun y => ∫ x in 0..y, (f x ^ 2)⁻¹) l (Icc (-K) K) := by
  rw [Metric.tendstoUniformlyOn_iff] at hLim ⊢
  intro ε hε
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hB : 2 * r * K < ε := by
    have hEq : 2 * r * (K + 1) = ε := by
      calc
        _ = r * (2 * (K + 1)) := by ring
        _ = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hEq, hr]
  filter_upwards [hX, hLim r hr] with t ht hClose y hy
  have hI : uIcc (0 : ℝ) y ⊆ Icc (-K) K := uIcc_subset_Icc
    ⟨neg_nonpos.mpr hK.le, hK.le⟩ hy
  have hfI : IntervalIntegrable (fun x => (f x ^ 2)⁻¹) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    exact ((hf.pow 2).inv₀ fun x hx => pow_ne_zero 2 (zero_lt_one.trans_le (hf₁ x hx)).ne').mono hI
  have hXI : IntervalIntegrable (fun x => (X t x ^ 2)⁻¹) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    exact ((ht.1.pow 2).inv₀ fun x hx =>
      pow_ne_zero 2 (zero_lt_one.trans_le (ht.2 x hx)).ne').mono hI
  have hyAbs : |y| ≤ K := abs_le.mpr hy
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hfI hXI]
  calc
    _ ≤ 2 * r * |y| := by
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := y) (C := 2 * r) (f := fun x => (f x ^ 2)⁻¹ - (X t x ^ 2)⁻¹)
        (fun x hx => by
          have hx' := hI (uIoc_subset_uIcc hx)
          rw [Real.norm_eq_abs]
          have hεx := hClose x hx'
          rw [Real.dist_eq] at hεx
          exact (invSquared_sub_le (hf₁ x hx') (ht.2 x hx')).trans
            (mul_le_mul_of_nonneg_left hεx.le (by norm_num)))
    _ ≤ 2 * r * K := mul_le_mul_of_nonneg_left hyAbs (by positivity)
    _ < ε := hB

/-- The mass and length asymptotics give the prefactor in the Eulerian primitive. -/
theorem coordinatePrefactor_tendsto {ι : Type*} {l : Filter ι} {δ c lengthScale : ℝ}
    {m ell τ : ι → ℝ} (hc : 0 < c) (hLengthScale : 0 < lengthScale)
    (hτ : ∀ᶠ t in l, 0 < τ t) (hm : ∀ᶠ t in l, 0 < m t)
    (hMass : Tendsto (fun t => m t / τ t) l (𝓝 c))
    (hLength : Tendsto (fun t => ell t / τ t ^ δ) l (𝓝 lengthScale)) :
    Tendsto (fun t => ell t / (m t ^ 2 * lengthScale * τ t ^ (δ - 2))) l (𝓝 (c ^ 2)⁻¹) := by
  have hRatio := hLength.div ((hMass.pow 2).mul_const lengthScale)
    (mul_ne_zero (pow_ne_zero 2 hc.ne') hLengthScale.ne')
  have hLim : lengthScale / (c ^ 2 * lengthScale) = (c ^ 2)⁻¹ := by
    rw [mul_comm (c ^ 2), ← div_div, div_self hLengthScale.ne', one_div]
  rw [hLim] at hRatio
  refine hRatio.congr' ?_
  filter_upwards [hτ, hm] with t ht htM
  change (ell t / τ t ^ δ) / ((m t / τ t) ^ 2 * lengthScale) = ell t / (m t ^ 2 * lengthScale * τ t ^ (δ - 2))
  have hPower : τ t ^ δ = τ t ^ 2 * τ t ^ (δ - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add ht]
    congr 1
    ring
  rw [hPower]
  field_simp [ht.ne', htM.ne', hLengthScale.ne', (Real.rpow_pos_of_pos ht (δ - 2)).ne']

/-- The centered and rescaled primitive converges to the Eulerian profile coordinate. -/
theorem tendstoUniformlyOn_eulerianCoordinate {ι : Type*} {l : Filter ι} {K δ : ℝ}
    {X : ι → ℝ → ℝ} {offset scale : ι → ℝ} (hK : 0 < K) (hδ : 2 < δ)
    (hX : ∀ᶠ t in l, ContinuousOn (X t) (Icc (-K) K) ∧ ∀ x ∈ Icc (-K) K, 1 ≤ X t x)
    (hProfile : TendstoUniformlyOn X (Similarity.profile δ hδ) l (Icc (-K) K))
    (hOffset : Tendsto offset l (𝓝 0))
    (hScale : Tendsto scale l (𝓝 ((Similarity.chiMin δ) ^ 2)⁻¹)) :
    TendstoUniformlyOn (fun t y => offset t + scale t * (∫ x in 0..y, (X t x ^ 2)⁻¹))
      (Similarity.eulerianCoordinate δ hδ) l (Icc (-K) K) := by
  let D := Icc (-K) K
  let f := Similarity.profile δ hδ
  let P (y : ℝ) := ∫ x in 0..y, (f x ^ 2)⁻¹
  have hf : Continuous f := Similarity.continuous_profile δ hδ
  have hF (x : ℝ) : 1 ≤ f x := Similarity.one_le_profile δ hδ x
  have hInvC : Continuous (fun x => (f x ^ 2)⁻¹) :=
    (hf.pow 2).inv₀ fun x => pow_ne_zero 2 (zero_lt_one.trans_le (hF x)).ne'
  have hP : Continuous P := intervalIntegral.continuous_primitive hInvC.intervalIntegrable 0
  have hPrim := tendstoUniformlyOn_inverseSquarePrimitive hK hX hf.continuousOn
    (fun x _ => hF x) hProfile
  have hS := (hScale.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn
  have hScaled := hS.mul₀ hPrim.tendstoLocallyUniformlyOn continuousOn_const hP.continuousOn
  have hShifted := (hOffset.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn.add hScaled
  have hOut := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp hShifted
  change TendstoUniformlyOn (fun t y => offset t + scale t * (∫ x in 0..y, (X t x ^ 2)⁻¹))
    (fun y => 0 + ((Similarity.chiMin δ) ^ 2)⁻¹ * P y) l D at hOut
  have hEq : (fun y => 0 + ((Similarity.chiMin δ) ^ 2)⁻¹ * P y) =
      Similarity.eulerianCoordinate δ hδ := funext fun y => zero_add _
  rw [hEq] at hOut
  exact hOut

end

end DropFormation.Manuscript.S08.EulerianCoordinateLimit
