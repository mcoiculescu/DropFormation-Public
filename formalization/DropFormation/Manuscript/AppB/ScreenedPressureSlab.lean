import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Star

/-!
# The unit pressure slab is star-shaped about a fixed ball

The pressure estimate in Appendix B uses a divergence lift on the slab with
zero traces at its ends. The small axial slope makes each point of the ball
of radius `1/4` a star centre in the Cartesian slab.
-/

namespace DropFormation.Manuscript.AppB.ScreenedPressureSlab

open Set
open scoped Topology

/-- The Cartesian transverse coordinates used by `periodicProjection`. -/
def transversePart (x : Cartesian) : Transverse := WithLp.toLp 2 ![x 0, x 1]

/-- The open slab with axial half-length `a`. -/
def unitSlab (h : ℝ → ℝ) (a : ℝ) : Set Cartesian :=
  {x | |x 2| < a ∧ ‖transversePart x‖ < h (x 2)}

private theorem norm_sq_eq_transversePart (x : Cartesian) :
    ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart]

private theorem norm_transversePart_le (x : Cartesian) : ‖transversePart x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [norm_sq_eq_transversePart x, sq_nonneg (x 2)]

private theorem abs_axial_le (x : Cartesian) : |x 2| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)

private theorem transversePart_weighted_sum (z y : Cartesian) (p q : ℝ) :
    transversePart (p • z + q • y) = p • transversePart z + q • transversePart y := by
  ext i
  fin_cases i <;> rfl

theorem isOpen_unitSlab {h : ℝ → ℝ} {a : ℝ}
    (hh : ∀ z ∈ Ioo (-a) a, ContinuousAt h z) : IsOpen (unitSlab h a) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hAxial : Continuous (fun y : Cartesian => y 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hTransverse : Continuous transversePart :=
    continuous_fst.comp (continuous_periodicProjection 1)
  have hAxialNear := hAxial.abs.continuousAt.eventually_lt continuousAt_const hx.1
  have hHeight : ContinuousAt (fun y : Cartesian => h (y 2)) x :=
    ContinuousAt.comp' (f := fun y : Cartesian => y 2) (x := x) (hh _ (abs_lt.mp hx.1))
      hAxial.continuousAt
  exact hAxialNear.and (hTransverse.norm.continuousAt.eventually_lt hHeight hx.2)

theorem isBounded_unitSlab {h : ℝ → ℝ} {a : ℝ} (ha : a ≤ 3 / 2)
    (hUpper : ∀ z ∈ Ioo (-a) a, h z ≤ (11 / 10 : ℝ)) : Bornology.IsBounded (unitSlab h a) := by
  apply (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := 2)).subset
  intro x hx
  have hr : ‖transversePart x‖ ≤ (11 / 10 : ℝ) := hx.2.le.trans (hUpper _ (abs_lt.mp hx.1))
  have hz : |x 2| ≤ (3 / 2 : ℝ) := hx.1.le.trans ha
  have hrSq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr hr
  have hzSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hz
  rw [sq_abs] at hzSq
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2),
    norm_sq_eq_transversePart]
  linarith only [hrSq, hzSq]

theorem closedBall_subset_unitSlab {h : ℝ → ℝ} {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hLower : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z) :
    Metric.closedBall (0 : Cartesian) (1 / 4) ⊆ unitSlab h a := by
  intro x hx
  have hxNorm : ‖x‖ ≤ (1 / 4 : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxAxial : |x 2| < a := by linarith only [(abs_axial_le x).trans hxNorm, ha]
  have hxRadius := hLower (x 2) (abs_lt.mp hxAxial)
  exact ⟨hxAxial, by linarith only [(norm_transversePart_le x).trans hxNorm, hxRadius]⟩

/-- The unit slab is star-convex at every point of the closed quarter-radius ball. -/
theorem starConvex_unitSlab_of_mem_closedBall {h : ℝ → ℝ} {a : ℝ} {z : Cartesian}
    (haLower : (1 / 2 : ℝ) ≤ a) (haUpper : a ≤ 3 / 2)
    (hLower : ∀ x ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h x)
    (hSlope : ∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (-a) a, |h x - h y| ≤ (1 / 40 : ℝ) * |x - y|)
    (hz : z ∈ Metric.closedBall (0 : Cartesian) (1 / 4)) : StarConvex ℝ z (unitSlab h a) := by
  intro y hy p q hp hq hpq
  by_cases hp0 : p = 0
  · have hq1 : q = 1 := by linarith only [hpq, hp0]
    simpa only [hp0, hq1, zero_smul, one_smul, zero_add] using hy
  have hpPos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hzNorm : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hzAxial := (abs_axial_le z).trans hzNorm
  have hzInterval : z 2 ∈ Ioo (-a) a := abs_lt.mp (by linarith only [hzAxial, haLower])
  change |y 2| < a ∧ ‖transversePart y‖ < h (y 2) at hy
  have hyInterval : y 2 ∈ Ioo (-a) a := abs_lt.mp hy.1
  have hzNew : (p • z + q • y) 2 ∈ Ioo (-a) a :=
    convex_Ioo (-a) a hzInterval hyInterval hp hq hpq
  have hHeight := hLower (y 2) hyInterval
  have hDist : |z 2 - y 2| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hzAxial, hy.1, haUpper])
  have hAxialShift : (p • z + q • y) 2 - y 2 = p * (z 2 - y 2) := by
    change p * z 2 + q * y 2 - y 2 = p * (z 2 - y 2)
    rw [show q = 1 - p by linarith only [hpq]]
    ring
  have hHeightShift : h (y 2) - p / 20 ≤ h ((p • z + q • y) 2) := by
    have hLip := hSlope (y 2) hyInterval ((p • z + q • y) 2) hzNew
    rw [abs_sub_comm (y 2), hAxialShift, abs_mul, abs_of_nonneg hp] at hLip
    have hRadius : h (y 2) - h ((p • z + q • y) 2) ≤ p / 20 := by
      refine (le_abs_self _).trans (hLip.trans ?_)
      have hScaled := mul_le_mul_of_nonneg_left hDist hp
      nlinarith only [hScaled]
    linarith only [hRadius]
  refine ⟨abs_lt.mpr hzNew, ?_⟩
  rw [transversePart_weighted_sum]
  calc
    ‖p • transversePart z + q • transversePart y‖ ≤ p * ‖transversePart z‖ + q * ‖transversePart y‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq] using
        norm_add_le (p • transversePart z) (q • transversePart y)
    _ ≤ p * (1 / 4) + q * h (y 2) :=
      add_le_add (mul_le_mul_of_nonneg_left ((norm_transversePart_le z).trans hzNorm) hp)
        (mul_le_mul_of_nonneg_left hy.2.le hq)
    _ < h (y 2) - p / 20 := by
      rw [show q = 1 - p by linarith only [hpq]]
      have hGap : 0 < h (y 2) - (1 / 4 + 1 / 20) := by linarith only [hHeight]
      nlinarith only [mul_pos hpPos hGap]
    _ ≤ h ((p • z + q • y) 2) := hHeightShift

/-- The manuscript's pointwise derivative bound supplies the slab Lipschitz bound. -/
theorem starConvex_unitSlab_of_deriv {h : ℝ → ℝ} {a : ℝ} {z : Cartesian}
    (haLower : (1 / 2 : ℝ) ≤ a) (haUpper : a ≤ 3 / 2)
    (hLower : ∀ x ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h x)
    (hh : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ h x)
    (hSlope : ∀ x ∈ Ioo (-a) a, |deriv h x| ≤ (1 / 40 : ℝ))
    (hz : z ∈ Metric.closedBall (0 : Cartesian) (1 / 4)) : StarConvex ℝ z (unitSlab h a) := by
  apply starConvex_unitSlab_of_mem_closedBall haLower haUpper hLower _ hz
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hh
    (fun t ht => by simpa only [Real.norm_eq_abs] using hSlope t ht) (convex_Ioo (-a) a) hy hx

end DropFormation.Manuscript.AppB.ScreenedPressureSlab
