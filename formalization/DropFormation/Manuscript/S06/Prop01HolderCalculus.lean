import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Bounds for Hölder functions on the forcing chart

The constants for products, composition, and reciprocals keep track of
the two pointwise estimates used in the local forcing calculation.
-/

namespace DropFormation.Manuscript.S06.Prop01HolderCalculus

open Set Filter
open scoped Topology

/-- A uniform bound and a Hölder increment bound on the indicated set. -/
structure HolderBound (D : Set ℝ) (α M H : ℝ) (f : ℝ → ℝ) : Prop where
  bound_nonneg : 0 ≤ M
  increment_nonneg : 0 ≤ H
  abs_le : ∀ x ∈ D, |f x| ≤ M
  abs_sub_le : ∀ x ∈ D, ∀ y ∈ D, |f y - f x| ≤ H * |y - x| ^ α

namespace HolderBound

variable {D I : Set ℝ} {α M H N J L : ℝ} {f g s : ℝ → ℝ}

theorem mono (hf : HolderBound D α M H f) (hI : I ⊆ D) : HolderBound I α M H f :=
  ⟨hf.bound_nonneg, hf.increment_nonneg, fun x hx => hf.abs_le x (hI hx),
    fun x hx y hy => hf.abs_sub_le x (hI hx) y (hI hy)⟩

theorem weaken (hf : HolderBound D α M H f) (hM : M ≤ N) (hH : H ≤ J) :
    HolderBound D α N J f :=
  ⟨hf.bound_nonneg.trans hM, hf.increment_nonneg.trans hH,
    fun x hx => (hf.abs_le x hx).trans hM,
    fun x hx y hy => (hf.abs_sub_le x hx y hy).trans
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem congr (hf : HolderBound D α M H f) (heq : EqOn f g D) : HolderBound D α M H g := by
  refine ⟨hf.bound_nonneg, hf.increment_nonneg, ?_, ?_⟩
  · intro x hx
    rw [← heq hx]
    exact hf.abs_le x hx
  · intro x hx y hy
    rw [← heq hx, ← heq hy]
    exact hf.abs_sub_le x hx y hy

theorem add (hf : HolderBound D α M H f) (hg : HolderBound D α N J g) :
    HolderBound D α (M + N) (H + J) (fun x => f x + g x) := by
  refine ⟨add_nonneg hf.bound_nonneg hg.bound_nonneg,
    add_nonneg hf.increment_nonneg hg.increment_nonneg, ?_, ?_⟩
  · intro x hx
    exact (_root_.abs_add_le _ _).trans (add_le_add (hf.abs_le x hx) (hg.abs_le x hx))
  · intro x hx y hy
    rw [show f y + g y - (f x + g x) = (f y - f x) + (g y - g x) by ring, add_mul]
    exact (_root_.abs_add_le _ _).trans
      (add_le_add (hf.abs_sub_le x hx y hy) (hg.abs_sub_le x hx y hy))

theorem add_same (hf : HolderBound D α M M f) (hg : HolderBound D α N N g) :
    HolderBound D α (M + N) (M + N) (fun x => f x + g x) := hf.add hg

theorem neg (hf : HolderBound D α M H f) : HolderBound D α M H (fun x => -f x) := by
  refine ⟨hf.bound_nonneg, hf.increment_nonneg, fun x hx => ?_, fun x hx y hy => ?_⟩
  · simpa only [abs_neg] using hf.abs_le x hx
  · rw [show -f y - (-f x) = -(f y - f x) by ring, abs_neg]
    exact hf.abs_sub_le x hx y hy

theorem mul (hf : HolderBound D α M H f) (hg : HolderBound D α N J g) :
    HolderBound D α (M * N) (M * J + N * H) (fun x => f x * g x) := by
  refine ⟨mul_nonneg hf.bound_nonneg hg.bound_nonneg,
    add_nonneg (mul_nonneg hf.bound_nonneg hg.increment_nonneg)
      (mul_nonneg hg.bound_nonneg hf.increment_nonneg), ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (hf.abs_le x hx) (hg.abs_le x hx) (abs_nonneg _) hf.bound_nonneg
  · intro x hx y hy
    rw [show f y * g y - f x * g x = f y * (g y - g x) + g x * (f y - f x) by ring]
    refine (_root_.abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add
      (mul_le_mul (hf.abs_le y hy) (hg.abs_sub_le x hx y hy) (abs_nonneg _) hf.bound_nonneg)
      (mul_le_mul (hg.abs_le x hx) (hf.abs_sub_le x hx y hy) (abs_nonneg _) hg.bound_nonneg)

theorem mul_same (hf : HolderBound D α M M f) (hg : HolderBound D α N N g) :
    HolderBound D α (2 * M * N) (2 * M * N) (fun x => f x * g x) := by
  apply (hf.mul hg).weaken
  · nlinarith [mul_nonneg hf.bound_nonneg hg.bound_nonneg]
  · nlinarith

theorem constant (a : ℝ) : HolderBound D α |a| 0 (fun _ => a) :=
  ⟨abs_nonneg _, le_rfl, fun _ _ => le_rfl, fun _ _ _ _ => by simp⟩

theorem scale (hf : HolderBound D α M H f) (a : ℝ) :
    HolderBound D α (|a| * M) (|a| * H) (fun x => a * f x) := by
  simpa only [mul_zero, add_zero] using (constant (D := D) (α := α) a).mul hf

theorem of_lipschitz (hα : α ≤ 1) (hα₀ : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hSup : ∀ x ∈ D, |f x| ≤ M)
    (hLip : ∀ x ∈ D, ∀ y ∈ D, |f y - f x| ≤ L * |y - x|)
    (hDiam : ∀ x ∈ D, ∀ y ∈ D, |y - x| ≤ R) :
    HolderBound D α M (L * R ^ (1 - α)) f := by
  refine ⟨hM, mul_nonneg hL (Real.rpow_nonneg hR _), hSup, ?_⟩
  intro x hx y hy
  have hPow : |y - x| = |y - x| ^ (1 - α) * |y - x| ^ α := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hα) hα₀,
      sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ L * |y - x| := hLip x hx y hy
    _ = L * |y - x| ^ (1 - α) * |y - x| ^ α := by rw [mul_assoc, ← hPow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hDiam x hx y hy)
        (sub_nonneg.mpr hα)) hL) (Real.rpow_nonneg (abs_nonneg _) _)

theorem comp (hf : HolderBound D α M H f) (hα : 0 ≤ α) (hL : 0 ≤ L) (hs : MapsTo s I D)
    (hLip : ∀ x ∈ I, ∀ y ∈ I, |s y - s x| ≤ L * |y - x|) :
    HolderBound I α M (H * L ^ α) (f ∘ s) := by
  refine ⟨hf.bound_nonneg, mul_nonneg hf.increment_nonneg (Real.rpow_nonneg hL _),
    fun x hx => hf.abs_le (s x) (hs hx), ?_⟩
  intro x hx y hy
  calc
    |f (s y) - f (s x)| ≤ H * |s y - s x| ^ α := hf.abs_sub_le (s x) (hs hx) (s y) (hs hy)
    _ ≤ H * (L * |y - x|) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hLip x hx y hy) hα) hf.increment_nonneg
    _ = _ := by rw [Real.mul_rpow hL (abs_nonneg _), mul_assoc]

theorem inv_pos (hf : HolderBound D α M H f) {r : ℝ} (hr : 0 < r)
    (hLower : ∀ x ∈ D, r ≤ f x) : HolderBound D α r⁻¹ (H / r ^ 2) (fun x => (f x)⁻¹) := by
  refine ⟨inv_nonneg.mpr hr.le, div_nonneg hf.increment_nonneg (sq_nonneg _), ?_, ?_⟩
  · intro x hx
    rw [abs_of_nonneg (inv_nonneg.mpr (hr.le.trans (hLower x hx)))]
    exact inv_le_inv₀ (hr.trans_le (hLower x hx)) hr |>.mpr (hLower x hx)
  · intro x hx y hy
    have hx₀ := hr.trans_le (hLower x hx)
    have hy₀ := hr.trans_le (hLower y hy)
    have hEq : (f y)⁻¹ - (f x)⁻¹ = -(f y - f x) / (f y * f x) := by
      field_simp [hx₀.ne', hy₀.ne']
      ring
    rw [hEq, abs_div, abs_neg, abs_of_pos (mul_pos hy₀ hx₀)]
    calc
      _ ≤ (H * |y - x| ^ α) / (f y * f x) :=
        div_le_div_of_nonneg_right (hf.abs_sub_le x hx y hy) (mul_nonneg hy₀.le hx₀.le)
      _ ≤ (H * |y - x| ^ α) / r ^ 2 := by
        apply div_le_div_of_nonneg_left (mul_nonneg hf.increment_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
          (sq_pos_of_pos hr)
        simpa only [pow_two] using mul_le_mul (hLower y hy) (hLower x hx) hr.le hy₀.le
      _ = _ := mul_div_right_comm _ _ _

theorem sqrt_pos (hf : HolderBound D α M H f) {r : ℝ} (hr : 0 < r)
    (hLower : ∀ x ∈ D, r ≤ f x) :
    HolderBound D α (Real.sqrt M) (H / (2 * Real.sqrt r)) (fun x => Real.sqrt (f x)) := by
  have hrS : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  refine ⟨Real.sqrt_nonneg _, div_nonneg hf.increment_nonneg (by positivity), ?_, ?_⟩
  · intro x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hf.abs_le x hx))
  · intro x hx y hy
    have hx₀ := hr.trans_le (hLower x hx)
    have hy₀ := hr.trans_le (hLower y hy)
    have hsx := Real.sqrt_le_sqrt (hLower x hx)
    have hsy := Real.sqrt_le_sqrt (hLower y hy)
    have hSum : 0 < Real.sqrt (f y) + Real.sqrt (f x) :=
      (mul_pos (by norm_num : (0 : ℝ) < 2) hrS).trans_le (by linarith)
    have hDiff : (Real.sqrt (f y) - Real.sqrt (f x)) * (Real.sqrt (f y) + Real.sqrt (f x)) =
        f y - f x := by nlinarith [Real.sq_sqrt hx₀.le, Real.sq_sqrt hy₀.le]
    have hEq := (eq_div_iff hSum.ne').2 hDiff
    rw [hEq, abs_div, abs_of_pos hSum]
    calc
      _ ≤ (H * |y - x| ^ α) / (Real.sqrt (f y) + Real.sqrt (f x)) :=
        div_le_div_of_nonneg_right (hf.abs_sub_le x hx y hy) hSum.le
      _ ≤ (H * |y - x| ^ α) / (2 * Real.sqrt r) :=
        div_le_div_of_nonneg_left (mul_nonneg hf.increment_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
          (by positivity) (by linarith)
      _ = _ := mul_div_right_comm _ _ _

theorem continuousOn (hf : HolderBound D α M H f) (hα : 0 < α) : ContinuousOn f D := by
  intro x hx
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have hCont : Continuous (fun y : ℝ => H * |y - x| ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.sub continuous_const).abs)
  have hT : Tendsto (fun y : ℝ => H * |y - x| ^ α) (𝓝[D] x) (𝓝 0) := by
    simpa only [ContinuousWithinAt, sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] using
      (hCont.continuousAt (x := x)).continuousWithinAt (s := D)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hT
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Real.dist_eq] using hf.abs_sub_le x hx y hy

end HolderBound

theorem abs_sub_le_of_derivative_bound {D : Set ℝ} {f f' : ℝ → ℝ} {A : ℝ}
    (hD : Convex ℝ D) (hd : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x)
    (hA : ∀ x ∈ D, |f' x| ≤ A) : ∀ x ∈ D, ∀ y ∈ D, |f y - f x| ≤ A * |y - x| := by
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    hD.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using hA z hz) hx hy

end DropFormation.Manuscript.S06.Prop01HolderCalculus
