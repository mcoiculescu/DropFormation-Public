import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The local side chart and the half-slab cover

The lateral wall is the positive square-root graph in the meridian patch.
Rotation brings every point close to the lateral wall to that patch. A
point farther from the lateral wall has an interior ball of the same size.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SideChart

open Set Lemma01OrthogonalAction ScreenedPressureSlab
open scoped ContDiff

noncomputable section

/-- The actual lateral wall as a graph over the second and axial coordinates. -/
def sideGraph (h : ℝ → ℝ) (y z : ℝ) : ℝ := Real.sqrt (h z ^ 2 - y ^ 2)

def positiveSidePatch : Set Cartesian := {x | 0 < x 0 ∧ |x 1| ≤ 1 / 4 ∧ |x 2| < 1}

private theorem transverse_norm_sq (x : Cartesian) :
    ‖transversePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [transversePart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem sideGraph_radicand_lower {h : ℝ → ℝ} {y z : ℝ}
    (hh : (9 / 10 : ℝ) ≤ h z) (hy : |y| ≤ 1 / 4) : (7 / 10 : ℝ) ≤ h z ^ 2 - y ^ 2 := by
  have hhSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) (by linarith only [hh])).mpr hh
  have hySq := (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hy
  rw [sq_abs] at hySq
  linarith only [hhSq, hySq]

theorem sideGraph_pos {h : ℝ → ℝ} {y z : ℝ} (hh : (9 / 10 : ℝ) ≤ h z)
    (hy : |y| ≤ 1 / 4) : 0 < sideGraph h y z :=
  Real.sqrt_pos.mpr ((by norm_num : (0 : ℝ) < 7 / 10).trans_le (sideGraph_radicand_lower hh hy))

/-- In the side patch the fluid is exactly the region below the positive graph. -/
theorem mem_unitSlab_iff_lt_sideGraph {h : ℝ → ℝ} {x : Cartesian}
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) (hx : x ∈ positiveSidePatch) :
    x ∈ unitSlab h 1 ↔ x 0 < sideGraph h (x 1) (x 2) := by
  have hH := hh _ (abs_lt.mp hx.2.2)
  have hRad := sideGraph_radicand_lower hH hx.2.1
  change (|x 2| < 1 ∧ ‖transversePart x‖ < h (x 2)) ↔ x 0 < sideGraph h (x 1) (x 2)
  simp only [hx.2.2, true_and]
  rw [← sq_lt_sq₀ (norm_nonneg (transversePart x)) (by linarith only [hH]), transverse_norm_sq,
    ← sq_lt_sq₀ hx.1.le (sideGraph_pos hH hx.2.1).le, sideGraph,
    Real.sq_sqrt (by linarith only [hRad])]
  constructor <;> intro h <;> linarith only [h]

/-- In these same coordinates the radius equality is precisely the graph equation. -/
theorem transverse_norm_eq_radius_iff_eq_sideGraph {h : ℝ → ℝ} {x : Cartesian}
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) (hx : x ∈ positiveSidePatch) :
    ‖transversePart x‖ = h (x 2) ↔ x 0 = sideGraph h (x 1) (x 2) := by
  have hH := hh _ (abs_lt.mp hx.2.2)
  have hRad := sideGraph_radicand_lower hH hx.2.1
  rw [← sq_eq_sq₀ (norm_nonneg (transversePart x)) (by linarith only [hH]), transverse_norm_sq,
    ← sq_eq_sq₀ hx.1.le (sideGraph_pos hH hx.2.1).le, sideGraph,
    Real.sq_sqrt (by linarith only [hRad])]
  constructor <;> intro h <;> linarith only [h]

theorem contDiffAt_sideGraph {n : ℕ∞} {h : ℝ → ℝ} {y z : ℝ}
    (hh : ContDiffAt ℝ n h z) (hLower : (9 / 10 : ℝ) ≤ h z) (hy : |y| ≤ 1 / 4) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => sideGraph h p.1 p.2) (y, z) := by
  have hCompose : ContDiffAt ℝ n (fun p : ℝ × ℝ => h p.2) (y, z) :=
    hh.snd'
  have hFirst : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.1) (y, z) := contDiffAt_fst
  have hRad : 0 < h z ^ 2 - y ^ 2 :=
    (by norm_num : (0 : ℝ) < 7 / 10).trans_le (sideGraph_radicand_lower hLower hy)
  exact ((hCompose.pow 2).sub (hFirst.pow 2)).sqrt hRad.ne'

private theorem coordinate_sub_le_dist (x y : Cartesian) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (x - y) i

private theorem transverse_norm_le (x : Cartesian) : ‖transversePart x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [transverse_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  linarith only [sq_nonneg (x 2)]

private theorem transverseNorm_sub_le_dist (x y : Cartesian) :
    ‖transversePart x‖ - ‖transversePart y‖ ≤ dist x y := by
  have hSub : transversePart (x - y) = transversePart x - transversePart y := by
    ext i
    fin_cases i <;> rfl
  calc
    _ ≤ ‖transversePart x - transversePart y‖ := norm_sub_norm_le _ _
    _ = ‖transversePart (x - y)‖ := by rw [hSub]
    _ ≤ dist x y := by rw [dist_eq_norm]; exact transverse_norm_le (x - y)

private theorem abs_coordinate_le_dist_add (x y : Cartesian) (i : Fin 3) :
    |x i| ≤ dist x y + |y i| := by
  calc
    |x i| = |(x i - y i) + y i| := by rw [sub_add_cancel]
    _ ≤ |x i - y i| + |y i| := abs_add_le _ _
    _ ≤ _ := add_le_add_left (coordinate_sub_le_dist x y i) _

/-- The fixed boundary ball lies in the side chart away from the end faces. -/
theorem meridian_boundaryBall_subset_sidePatch {h : ℝ → ℝ} {z R : ℝ}
    (hH : (9 / 10 : ℝ) ≤ h z) (hz : |z| < 1 / 2) (hR : R ≤ 1 / 8) :
    Metric.ball (meridianPoint (h z) z) R ⊆ positiveSidePatch := by
  intro y hy
  have hd : dist y (meridianPoint (h z) z) < R := hy
  have hx₀ : |y 0 - h z| ≤ dist y (meridianPoint (h z) z) := by
    simpa [meridianPoint] using coordinate_sub_le_dist y (meridianPoint (h z) z) 0
  have hxy : |y 1| ≤ dist y (meridianPoint (h z) z) := by
    simpa [meridianPoint] using coordinate_sub_le_dist y (meridianPoint (h z) z) 1
  have htz : |y 2| ≤ dist y (meridianPoint (h z) z) + |z| := by
    simpa [meridianPoint] using abs_coordinate_le_dist_add y (meridianPoint (h z) z) 2
  exact ⟨by linarith only [(abs_le.mp hx₀).1, hH, hd, hR],
    by linarith only [hxy, hd, hR], by linarith only [htz, hd, hR, hz]⟩

private theorem dist_meridian_horizontal (r s z : ℝ) :
    dist (meridianPoint r z) (meridianPoint s z) = |r - s| := by
  have hSub : meridianPoint r z - meridianPoint s z = (r - s) • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [meridianPoint, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [dist_eq_norm, hSub, norm_smul, Real.norm_eq_abs]
  simp [PiLp.norm_single]

private theorem exists_rotation_to_meridian (x : Cartesian) :
    ∃ θ : Real.Angle, rotation θ x = meridianPoint ‖transversePart x‖ (x 2) := by
  let m := meridianPoint ‖transversePart x‖ (x 2)
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian (transversePart x) (x 2)
  have hVec : (WithLp.toLp 2 ![transversePart x 0, transversePart x 1, x 2] : Cartesian) = x := by
    ext i
    fin_cases i <;> rfl
  have hRot : rotation (θ : Real.Angle) m = x := (rotation_real θ m).trans (hθ.trans hVec)
  refine ⟨-(θ : Real.Angle), ?_⟩
  change rotation (-(θ : Real.Angle)) x = m
  rw [← hRot, ← rotation_add, neg_add_cancel, rotation_zero]

/-- A point with enough radial clearance has an interior ball in the unit slab. -/
theorem interiorBall_subset_unitSlab {h : ℝ → ℝ} {K ρ : ℝ} {x : Cartesian}
    (hK : 0 ≤ K) (hρ : ρ ≤ 1 / 4) (hx : x ∈ unitSlab h (1 / 2))
    (hLip : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, |h z - h t| ≤ K * |z - t|)
    (hGap : (1 + K) * ρ ≤ h (x 2) - ‖transversePart x‖) :
    Metric.ball x ρ ⊆ unitSlab h 1 := by
  intro y hy
  have hd : dist y x < ρ := hy
  have hxZ : |x 2| < (1 / 2 : ℝ) := hx.1
  have hyZ : |y 2| < 1 := by
    linarith only [abs_coordinate_le_dist_add y x 2, hd, hρ, hxZ]
  have hHeight : h (x 2) - h (y 2) ≤ K * dist y x := by
    have hxI : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hxZ.trans (by norm_num))
    have hH := (le_abs_self _).trans (hLip _ hxI _ (abs_lt.mp hyZ))
    rw [abs_sub_comm (x 2)] at hH
    exact hH.trans (mul_le_mul_of_nonneg_left (coordinate_sub_le_dist y x 2) hK)
  refine ⟨hyZ, ?_⟩
  have hStep := mul_lt_mul_of_pos_left hd (by linarith only [hK] : 0 < 1 + K)
  nlinarith only [transverseNorm_sub_le_dist y x, hHeight, hStep, hGap]

/-- At a common radius every half-slab point has an interior ball or a rotated side chart. -/
theorem halfSlab_local_cover {h : ℝ → ℝ} {K R : ℝ} (hK : 0 ≤ K) (hR₀ : 0 < R) (hR₁ : R ≤ 1 / 8)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hLip : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, |h z - h t| ≤ K * |z - t|)
    {x : Cartesian} (hx : x ∈ unitSlab h (1 / 2)) :
    let ρ := R / (4 * (1 + K))
    Metric.ball x ρ ⊆ unitSlab h 1 ∨ ∃ θ : Real.Angle,
      rotation θ x ∈ unitSlab h (1 / 2) ∧
      Metric.ball (rotation θ x) ρ ⊆ Metric.ball (meridianPoint (h (x 2)) (x 2)) R ∧
      Metric.ball (meridianPoint (h (x 2)) (x 2)) R ⊆ positiveSidePatch := by
  dsimp only
  let ρ := R / (4 * (1 + K))
  have hK₁ : 0 < 1 + K := by linarith only [hK]
  have hρ₀ : 0 < ρ := div_pos hR₀ (mul_pos (by norm_num) hK₁)
  have hScale : (1 + K) * ρ = R / 4 := by
    dsimp only [ρ]
    field_simp [hK₁.ne']
  have hρ : ρ ≤ R / 4 := by
    nlinarith only [hScale, mul_nonneg hK hρ₀.le]
  by_cases hGap : R / 2 ≤ h (x 2) - ‖transversePart x‖
  · exact Or.inl (interiorBall_subset_unitSlab hK (by linarith only [hρ, hR₁]) hx hLip
      (by linarith only [hScale, hGap, hR₀]))
  · obtain ⟨θ, hθ⟩ := exists_rotation_to_meridian x
    have hxZ : |x 2| < (1 / 2 : ℝ) := hx.1
    have hxH := hLower (x 2) (abs_lt.mp (hxZ.trans (by norm_num)))
    have hRad : dist (rotation θ x) (meridianPoint (h (x 2)) (x 2)) < R / 2 := by
      rw [hθ, dist_meridian_horizontal, abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
      linarith only [lt_of_not_ge hGap]
    refine Or.inr ⟨θ, (rotation_mem_unitSlab θ h (1 / 2) x).mpr hx, ?_,
      meridian_boundaryBall_subset_sidePatch hxH hxZ hR₁⟩
    intro y hy
    have hClose : dist y (rotation θ x) < ρ := hy
    apply (dist_triangle y (rotation θ x) (meridianPoint (h (x 2)) (x 2))).trans_lt
    linarith only [hClose, hRad, hρ, hR₀]

/-- Local pair estimates and the supremum bound give the global Hölder estimate. -/
theorem holder_bound_of_near_pairs {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {s : Set E} {f : E → F} {ρ β A B : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hSup : ∀ x ∈ s, ‖f x‖ ≤ A)
    (hNear : ∀ x ∈ s, ∀ y ∈ s, dist x y < ρ → ‖f x - f y‖ ≤ B * dist x y ^ β)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ max B (2 * A / ρ ^ β) * dist x y ^ β := by
  by_cases hClose : dist x y < ρ
  · exact (hNear x hx y hy hClose).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · have hR := Real.rpow_pos_of_pos hρ β
    have hD := Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) β
    have hDiff : ‖f x - f y‖ ≤ 2 * A := (norm_sub_le _ _).trans
      (by linarith only [hSup x hx, hSup y hy])
    calc
      _ ≤ 2 * A := hDiff
      _ = (2 * A / ρ ^ β) * (ρ ^ β) := (div_mul_cancel₀ _ hR.ne').symm
      _ ≤ (2 * A / ρ ^ β) * dist x y ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le (le_of_not_gt hClose) hβ)
          (div_nonneg (mul_nonneg (by norm_num) hA) hR.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD

theorem holderQuotient_le_of_near_pairs {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {s : Set E} {f : E → F} {ρ β A B : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hSup : ∀ x ∈ s, ‖f x‖ ≤ A)
    (hNear : ∀ x ∈ s, ∀ y ∈ s, dist x y < ρ → ‖f x - f y‖ ≤ B * dist x y ^ β)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ‖f x - f y‖ / dist x y ^ β ≤ max B (2 * A / ρ ^ β) :=
  (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) β)).mpr
    (holder_bound_of_near_pairs hρ hβ hA hSup hNear hx hy)

end

end DropFormation.Manuscript.AppB.Lemma01SideChart
