import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
import DropFormation.Manuscript.AppA.Lemma05GeometricIteration
import DropFormation.Manuscript.AppA.Lemma05HalfSpaceEnergy
import DropFormation.Manuscript.AppA.Lemma05HalfSpaceSchauder
import DropFormation.Manuscript.AppA.Lemma05InteriorSchauder
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal
import DropFormation.Manuscript.AppA.Lemma05Statement

/-!
# Curved Boundary A Priori Estimates (`LocalChart.boundary`, Appendix A.5)

Establishes uniform local Schauder a priori estimates and little Hölder preservation
for solutions of the Stokes system on `C^{j,β}` curved boundary charts
(`BoundaryChart U c R (max 2 (k + 1)) β K`):

1. `UniformTangentBounds`: uniform rotated tangent-graph flattening radii and
   Hölder/wall-map bounds depending only on `(r_mid, R, j, β, K)`.
2. `HalfBoxJetsAndInterpolation`: `ClosedPatchJets` seminorms on `flatQ s`,
   compact-support extension across `flatQ` domains, smooth radial cutoffs, and
   upward-shifted interior mollification interpolation on `flatQ t`.
3. `FlatHalfSpaceCutoffAndPerturbation`: cutoff identity in flattened coordinates,
   perturbation absorption via `halfSpace_schauder_compact` +
   `halfSpace_energy_uniqueness_continuous`, dyadic iteration (`Lemma05GeometricIteration`),
   and Picard contraction for `LittleData` (`1 ≤ k`).
4. `CurvedAprioriExports`: interior-zone and boundary-zone estimates, global
   covering/patching on `U ∩ ball c r`, and the final theorems
   `curved_apriori_boundary_holder` and `curved_apriori_boundary_little`.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CurvedApriori

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open DropFormation.Manuscript.AppA
open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05CurvedFlattening
open Lemma05GeometricIteration Lemma05HalfSpaceEnergy Lemma05HalfSpaceSchauder Lemma05Hestenes
open Lemma05HalfSpaceTraction Lemma03LocalMollify AppC.Lemma02Stress

noncomputable section

/-! ## Section 1: Uniform Tangent Graph Bounds -/

section UniformTangentBounds

private lemma norm_w₀_le_graphPoint_sub {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    ‖w₀‖ ≤ ‖χ.graphPoint w₀ - c‖ := by
  have hEq : χ.e (χ.graphPoint w₀ - c) = toFlatPlane w₀ (χ.a w₀) := by
    dsimp only [BoundaryChart.graphPoint]
    rw [add_sub_cancel_left, χ.e.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  have hSq : ‖w₀‖ ^ 2 ≤ ‖toFlatPlane w₀ (χ.a w₀)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [toFlatPlane, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    nlinarith [sq_nonneg (χ.a w₀)]
  exact ((sq_le_sq₀ (norm_nonneg w₀) (norm_nonneg _)).mp hSq).trans_eq
    (by rw [← hEq, χ.e.norm_map])

private lemma norm_horizontal_le_local (v : Cartesian) : ‖horizontal v‖ ≤ ‖v‖ := by
  simpa [horizontalCLM_apply] using
    (horizontalCLM.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) norm_horizontalCLM_le)

private def uTanM₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] ℝ :=
  fderiv ℝ χ.a w₀

private def uTanN₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian :=
  let m := uTanM₀ χ w₀
  toFlatPlane (-WithLp.toLp 2 ![m (basis2 0), m (basis2 1)]) 1

private def uTanNu₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian :=
  (Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2))⁻¹ • uTanN₀ χ w₀

private lemma uTanN₀_norm_sq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    ‖uTanN₀ χ w₀‖ ^ 2 = 1 + ‖uTanM₀ χ w₀‖ ^ 2 := by
  have hm := (riesz_transverse (uTanM₀ χ w₀)).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [uTanN₀, toFlatPlane, hm]
  ring

private lemma uTanNu₀_unit {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ‖uTanNu₀ χ w₀‖ = 1 := by
  have hDenPos : 0 < Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) := by positivity
  have hN : ‖uTanN₀ χ w₀‖ = Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), uTanN₀_norm_sq]
  dsimp only [uTanNu₀]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDenPos.le), hN, inv_mul_cancel₀ hDenPos.ne']

private lemma uTanNu₀_inner_pos {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    0 < 1 + ⟪uTanNu₀ χ w₀, basis3 2⟫_ℝ := by
  have hDenPos : 0 < Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) := by positivity
  have hInn : ⟪uTanNu₀ χ w₀, basis3 2⟫_ℝ = (Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2))⁻¹ := by
    dsimp only [uTanNu₀, uTanN₀]
    rw [real_inner_smul_left]
    have hB : ⟪toFlatPlane (-WithLp.toLp 2 ![uTanM₀ χ w₀ (basis2 0), uTanM₀ χ w₀ (basis2 1)]) 1,
        basis3 2⟫_ℝ = 1 := by
      simp [toFlatPlane, basis3, PiLp.inner_apply]
    rw [hB, mul_one]
  rw [hInn]
  positivity

private lemma uTanNu₀_orthog {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) (dh : Transverse) :
    ⟪uTanNu₀ χ w₀, toFlatPlane dh (uTanM₀ χ w₀ dh)⟫_ℝ = 0 := by
  dsimp only [uTanNu₀, uTanN₀]
  rw [real_inner_smul_left]
  have hm := (riesz_transverse (uTanM₀ χ w₀)).1 dh
  have hZero : ⟪toFlatPlane (-WithLp.toLp 2 ![uTanM₀ χ w₀ (basis2 0), uTanM₀ χ w₀ (basis2 1)]) 1,
      toFlatPlane dh (uTanM₀ χ w₀ dh)⟫_ℝ = 0 := by
    simp only [toFlatPlane, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue]
    have hExp : ⟪WithLp.toLp 2 ![uTanM₀ χ w₀ (basis2 0), uTanM₀ χ w₀ (basis2 1)], dh⟫_ℝ =
        dh 0 * uTanM₀ χ w₀ (basis2 0) + dh 1 * uTanM₀ χ w₀ (basis2 1) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [hm, hExp]
    simp [RCLike.inner_apply]
    ring
  rw [hZero, mul_zero]

private lemma uTanNu₀_slope {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    (uTanNu₀ χ w₀) 2 - uTanM₀ χ w₀ (horizontal (uTanNu₀ χ w₀)) =
      Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) := by
  let d := Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2)
  have hdPos : 0 < d := by positivity
  have hm := (riesz_transverse (uTanM₀ χ w₀)).2
  have hm1 := (riesz_transverse (uTanM₀ χ w₀)).1 (horizontal (uTanNu₀ χ w₀))
  have h2 : (uTanNu₀ χ w₀) 2 = d⁻¹ := by
    simp [uTanNu₀, uTanN₀, toFlatPlane, d]
  have hHor : uTanM₀ χ w₀ (horizontal (uTanNu₀ χ w₀)) = -d⁻¹ * ‖uTanM₀ χ w₀‖ ^ 2 := by
    rw [hm1, hm]
    simp [uTanNu₀, uTanN₀, horizontal, toFlatPlane, PiLp.inner_apply, Fin.sum_univ_two, d]
    ring
  rw [h2, hHor]
  have hdSq : d * d = 1 + ‖uTanM₀ χ w₀‖ ^ 2 := Real.mul_self_sqrt (by positivity)
  field_simp [hdPos.ne']
  linarith [hdSq]

private lemma uTanNu₀_refl_norm {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    ‖(‖uTanNu₀ χ w₀ + basis3 2‖⁻¹) • (uTanNu₀ χ w₀ + basis3 2)‖ = 1 :=
  (householderRefl_unit_map (uTanNu₀_unit χ w₀) (uTanNu₀_inner_pos χ w₀)).1

private def uTanR₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  householderRefl ((‖uTanNu₀ χ w₀ + basis3 2‖⁻¹) • (uTanNu₀ χ w₀ + basis3 2))
    (uTanNu₀_refl_norm χ w₀)

private lemma uTanR₀_symm_eq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    (uTanR₀ χ w₀).symm = uTanR₀ χ w₀ := rfl

private lemma uTanR₀_nu₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    uTanR₀ χ w₀ (uTanNu₀ χ w₀) = basis3 2 :=
  (householderRefl_unit_map (uTanNu₀_unit χ w₀) (uTanNu₀_inner_pos χ w₀)).2.1

private lemma uTanR₀_basis2 {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    uTanR₀ χ w₀ (basis3 2) = uTanNu₀ χ w₀ :=
  (householderRefl_unit_map (uTanNu₀_unit χ w₀) (uTanNu₀_inner_pos χ w₀)).2.2

private def uRhoUnif (r_mid R K : ℝ) : ℝ :=
  min ((R - r_mid) / 2) (1 / (4 * (K + 1)))

private lemma uRhoUnif_pos {r_mid R K : ℝ} (hrR : r_mid < R) (hK : 0 ≤ K) :
    0 < uRhoUnif r_mid R K := by
  dsimp only [uRhoUnif]
  exact lt_min (by positivity) (by positivity)

private lemma uRhoUnif_lt_gap {r_mid R K : ℝ} (hrR : r_mid < R) :
    uRhoUnif r_mid R K < R - r_mid :=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hrR))

private lemma K_mul_uRhoUnif_le {r_mid R K : ℝ} (hK : 0 ≤ K) :
    K * uRhoUnif r_mid R K ≤ 1 / 4 := by
  have hLe : uRhoUnif r_mid R K ≤ 1 / (4 * (K + 1)) := min_le_right _ _
  calc
    K * uRhoUnif r_mid R K ≤ K * (1 / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hLe hK
    _ = (K / (K + 1)) * (1 / 4) := by field_simp
    _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
    _ = 1 / 4 := one_mul _

private lemma uTan_add_mem_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (_χ : BoundaryChart U c R j β K) {w₀ h : Transverse} {r_mid : ℝ}
    (hw₀ : ‖w₀‖ ≤ r_mid) (hh : ‖h‖ < R - r_mid) :
    w₀ + h ∈ ball (0 : Transverse) R := by
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖w₀ + h‖ ≤ ‖w₀‖ + ‖h‖ := norm_add_le w₀ h
    _ < R := by linarith

private def uTanPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse :=
  horizontal (uTanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀)))

private def uTanPsi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : ℝ :=
  (uTanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀))) 2

private lemma uTanPhi₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : uTanPhi₀ χ w₀ 0 = 0 := by
  have hz : toFlatPlane (0 : Transverse) 0 = 0 := by ext i; fin_cases i <;> rfl
  rw [uTanPhi₀, add_zero, sub_self, hz, map_zero]
  ext i; fin_cases i <;> rfl

private lemma uTanPsi₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : uTanPsi₀ χ w₀ 0 = 0 := by
  have hz : toFlatPlane (0 : Transverse) 0 = 0 := by ext i; fin_cases i <;> rfl
  simp [uTanPsi₀, hz]

private def uTanL₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] Transverse :=
  horizontalCLM.comp ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (uTanM₀ χ w₀))))

private lemma uTanL₀_apply {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    uTanL₀ χ w₀ dh = horizontal (uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh))) := by
  simp [uTanL₀]

private lemma uTanR₀_tangent_coord2 {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    (uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh))) 2 = 0 := by
  have h2 : (uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh))) 2 =
      ⟪uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh)), basis3 2⟫_ℝ := by
    simp [basis3, PiLp.inner_apply]
  rw [h2, ← uTanR₀_nu₀ χ w₀, (uTanR₀ χ w₀).inner_map_map, real_inner_comm]
  exact uTanNu₀_orthog χ w₀ dh

private lemma uTanL₀_lift {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    toFlatPlane (uTanL₀ χ w₀ dh) 0 = uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh)) := by
  rw [uTanL₀_apply]
  conv_rhs =>
    rw [eq_toFlatPlane_horizontal (uTanR₀ χ w₀ (toFlatPlane dh (uTanM₀ χ w₀ dh))),
      uTanR₀_tangent_coord2]

private lemma uTanL₀_coercive {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    ‖dh‖ ≤ ‖uTanL₀ χ w₀ dh‖ := by
  have h1 : ‖uTanL₀ χ w₀ dh‖ = ‖toFlatPlane dh (uTanM₀ χ w₀ dh)‖ := by
    rw [← norm_toFlatPlane_zero (uTanL₀ χ w₀ dh), uTanL₀_lift, (uTanR₀ χ w₀).norm_map]
  rw [h1]
  have hSq : ‖dh‖ ^ 2 ≤ ‖toFlatPlane dh (uTanM₀ χ w₀ dh)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [toFlatPlane, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    nlinarith [sq_nonneg (uTanM₀ χ w₀ dh)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

private def uTanM₀Inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] Transverse :=
  (det2 (uTanL₀ χ w₀))⁻¹ • adj2 (uTanL₀ χ w₀)

private lemma uTanL₀_det_ge_one {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : 1 ≤ |det2 (uTanL₀ χ w₀)| := by
  have := abs_det2_ge_sq_of_coercive zero_lt_one (fun v => by simpa using uTanL₀_coercive χ w₀ v)
  simpa using this

private lemma uTanL₀_det_ne_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : det2 (uTanL₀ χ w₀) ≠ 0 := by
  intro h0
  have h1 := uTanL₀_det_ge_one χ w₀
  rw [h0, abs_zero] at h1
  linarith

private lemma uTanL₀_comp_inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ z : Transverse) :
    uTanL₀ χ w₀ (uTanM₀Inv χ w₀ z) = z := by
  dsimp only [uTanM₀Inv]
  rw [smul_apply, map_smul]
  have h := congrArg (fun L : Transverse →L[ℝ] Transverse => L z) (det2_comp_adj2 (uTanL₀ χ w₀))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [h, smul_smul, inv_mul_cancel₀ (uTanL₀_det_ne_zero χ w₀), one_smul]

private lemma uTanInv_comp_L₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) :
    uTanM₀Inv χ w₀ (uTanL₀ χ w₀ h) = h := by
  dsimp only [uTanM₀Inv]
  have h1 := congrArg (fun L : Transverse →L[ℝ] Transverse => L h) (adj2_comp_det2 (uTanL₀ χ w₀))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
  rw [smul_apply, h1, smul_smul, inv_mul_cancel₀ (uTanL₀_det_ne_zero χ w₀), one_smul]

private lemma norm_uTanM₀Inv_le_one {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ‖uTanM₀Inv χ w₀‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  calc
    ‖uTanM₀Inv χ w₀ v‖ ≤ ‖uTanL₀ χ w₀ (uTanM₀Inv χ w₀ v)‖ := uTanL₀_coercive χ w₀ _
    _ = ‖v‖ := by rw [uTanL₀_comp_inv]
    _ = 1 * ‖v‖ := (one_mul _).symm

private def uTanDPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse →L[ℝ] Transverse :=
  horizontalCLM.comp ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))))

private lemma uTanPhi₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 1 ≤ j) {w₀ h : Transverse}
    (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    HasFDerivAt (uTanPhi₀ χ w₀) (uTanDPhi₀ χ w₀ h) h := by
  have hDiffA : DifferentiableAt ℝ χ.a (w₀ + h) :=
    ((χ.jets.contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero (w₀ + h)
      hh).differentiableAt (isOpen_ball.mem_nhds hh)
  have hShift : HasFDerivAt (fun x => χ.a (w₀ + x) - χ.a w₀) (fderiv ℝ χ.a (w₀ + h)) h := by
    have h1 := hDiffA.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add w₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.sub_const (χ.a w₀)
  have hPair : HasFDerivAt (fun x => (x, χ.a (w₀ + x) - χ.a w₀))
      ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))) h :=
    (hasFDerivAt_id h).prodMk hShift
  have hFlat : HasFDerivAt (fun x => toFlatPlane x (χ.a (w₀ + x) - χ.a w₀))
      (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))) h :=
    (toFlatPlaneCLM.hasFDerivAt.comp h hPair).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, toFlatPlaneCLM_apply])
  have hRot : HasFDerivAt (fun x => uTanR₀ χ w₀ (toFlatPlane x (χ.a (w₀ + x) - χ.a w₀)))
      ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))))) h :=
    ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp h hFlat).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  exact (horizontalCLM.hasFDerivAt.comp h hRot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, uTanPhi₀, horizontalCLM_apply])

private lemma uTanPsi₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 1 ≤ j) {w₀ h : Transverse}
    (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    HasFDerivAt (uTanPsi₀ χ w₀)
      ((innerSL ℝ (basis3 2)).comp
        ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))))) h := by
  have hDiffA : DifferentiableAt ℝ χ.a (w₀ + h) :=
    ((χ.jets.contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero (w₀ + h)
      hh).differentiableAt (isOpen_ball.mem_nhds hh)
  have hShift : HasFDerivAt (fun x => χ.a (w₀ + x) - χ.a w₀) (fderiv ℝ χ.a (w₀ + h)) h := by
    have h1 := hDiffA.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add w₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.sub_const (χ.a w₀)
  have hPair : HasFDerivAt (fun x => (x, χ.a (w₀ + x) - χ.a w₀))
      ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))) h :=
    (hasFDerivAt_id h).prodMk hShift
  have hFlat : HasFDerivAt (fun x => toFlatPlane x (χ.a (w₀ + x) - χ.a w₀))
      (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))) h :=
    (toFlatPlaneCLM.hasFDerivAt.comp h hPair).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, toFlatPlaneCLM_apply])
  have hRot : HasFDerivAt (fun x => uTanR₀ χ w₀ (toFlatPlane x (χ.a (w₀ + x) - χ.a w₀)))
      ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))))) h :=
    ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp h hFlat).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  exact ((innerSL ℝ (basis3 2)).hasFDerivAt.comp h hRot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply, uTanPsi₀]
      change _ = ⟪basis3 2, _⟫_ℝ
      simp [basis3, PiLp.inner_apply])

private lemma uTanDPhi₀_sub_uTanL₀_norm {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ h : Transverse}
    (hw₀ : w₀ ∈ ball (0 : Transverse) R) (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    ‖uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀‖ ≤ K * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (holderBudget_nonneg χ.budget) (norm_nonneg h)) fun dh => ?_
  let dv : ℝ := fderiv ℝ χ.a (w₀ + h) dh - uTanM₀ χ w₀ dh
  have hVec : toFlatPlane dh (fderiv ℝ χ.a (w₀ + h) dh) - toFlatPlane dh (uTanM₀ χ w₀ dh) =
      dv • basis3 2 := by
    ext i
    fin_cases i <;> simp [toFlatPlane, basis3, dv, PiLp.smul_apply, smul_eq_mul]
  have hDiffEq : (uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀) dh = horizontal (uTanR₀ χ w₀ (dv • basis3 2)) := by
    have h1 : (uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀) dh =
        horizontalCLM ((uTanR₀ χ w₀) (toFlatPlane dh (fderiv ℝ χ.a (w₀ + h) dh))) -
          horizontalCLM ((uTanR₀ χ w₀) (toFlatPlane dh (uTanM₀ χ w₀ dh))) := by
      simp only [sub_apply, uTanDPhi₀, uTanL₀, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        toFlatPlaneCLM_apply]
    rw [h1, ← map_sub horizontalCLM, ← map_sub (uTanR₀ χ w₀), hVec, horizontalCLM_apply]
  rw [hDiffEq]
  have hHor : ‖horizontal (uTanR₀ χ w₀ (dv • basis3 2))‖ ≤ ‖uTanR₀ χ w₀ (dv • basis3 2)‖ :=
    norm_horizontal_le_local _
  have hRot : ‖uTanR₀ χ w₀ (dv • basis3 2)‖ = |dv| := by
    rw [(uTanR₀ χ w₀).norm_map, norm_smul, norm_basis3 2, mul_one, Real.norm_eq_abs]
  have hFder : |dv| ≤ K * ‖h‖ * ‖dh‖ := by
    have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) R) hj
      χ.jets χ.budget hh hw₀
    have hDist : dist (w₀ + h) w₀ = ‖h‖ := by simp [dist_eq_norm]
    rw [hDist] at hLip
    have hApp : |(fderiv ℝ χ.a (w₀ + h) - uTanM₀ χ w₀) dh| ≤
        ‖fderiv ℝ χ.a (w₀ + h) - uTanM₀ χ w₀‖ * ‖dh‖ :=
      (fderiv ℝ χ.a (w₀ + h) - uTanM₀ χ w₀).le_opNorm dh
    exact hApp.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg dh))
  exact (hHor.trans_eq hRot).trans hFder

private def uTanContrMap {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ z' h : Transverse) : Transverse :=
  h - uTanM₀Inv χ w₀ (uTanPhi₀ χ w₀ h - z')

private lemma uTanContrMap_lip {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    (z' : Transverse) :
    ∀ h₁ ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K),
      ∀ h₂ ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K),
        ‖uTanContrMap χ w₀ z' h₁ - uTanContrMap χ w₀ z' h₂‖ ≤ (1 / 4 : ℝ) * ‖h₁ - h₂‖ := by
  let ρ := uRhoUnif r_mid R K
  have hRhoDelta := uRhoUnif_lt_gap hrR (K := K)
  have hDer : ∀ h ∈ closedBall (0 : Transverse) ρ,
      HasFDerivWithinAt (uTanContrMap χ w₀ z')
        (ContinuousLinearMap.id ℝ Transverse - (uTanM₀Inv χ w₀).comp (uTanDPhi₀ χ w₀ h))
        (closedBall (0 : Transverse) ρ) h := by
    intro h hh
    have hhBall : w₀ + h ∈ ball (0 : Transverse) R := by
      have hNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
      exact uTan_add_mem_ball χ hw₀_le (hNorm.trans_lt hRhoDelta)
    have hPhi := uTanPhi₀_hasFDerivAt χ (by omega) hhBall
    have hSub : HasFDerivAt (fun x => uTanPhi₀ χ w₀ x - z') (uTanDPhi₀ χ w₀ h) h :=
      hPhi.sub_const z'
    have hComp := (uTanM₀Inv χ w₀).hasFDerivAt.comp h hSub
    exact ((hasFDerivAt_id h).sub hComp).hasFDerivWithinAt
  have hBd : ∀ h ∈ closedBall (0 : Transverse) ρ,
      ‖ContinuousLinearMap.id ℝ Transverse - (uTanM₀Inv χ w₀).comp (uTanDPhi₀ χ w₀ h)‖ ≤ 1 / 4 := by
    intro h hh
    have hhNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
    have hhBall : w₀ + h ∈ ball (0 : Transverse) R :=
      uTan_add_mem_ball χ hw₀_le (hhNorm.trans_lt hRhoDelta)
    have hEqOp : ContinuousLinearMap.id ℝ Transverse - (uTanM₀Inv χ w₀).comp (uTanDPhi₀ χ w₀ h) =
        (uTanM₀Inv χ w₀).comp (uTanL₀ χ w₀ - uTanDPhi₀ χ w₀ h) := by
      ext v
      simp [uTanInv_comp_L₀]
    rw [hEqOp]
    calc
      ‖(uTanM₀Inv χ w₀).comp (uTanL₀ χ w₀ - uTanDPhi₀ χ w₀ h)‖
        ≤ ‖uTanM₀Inv χ w₀‖ * ‖uTanL₀ χ w₀ - uTanDPhi₀ χ w₀ h‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_uTanM₀Inv_le_one χ w₀) (norm_nonneg _)
      _ ≤ K * ‖h‖ := by
          rw [one_mul]
          exact uTanDPhi₀_sub_uTanL₀_norm χ hj hw₀_in hhBall
      _ ≤ K * ρ := mul_le_mul_of_nonneg_left hhNorm (holderBudget_nonneg χ.budget)
      _ ≤ 1 / 4 := K_mul_uRhoUnif_le (holderBudget_nonneg χ.budget)
  intro h₁ hh₁ h₂ hh₂
  simpa [dist_eq_norm] using (convex_closedBall (0 : Transverse) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hDer hBd hh₂ hh₁

private lemma uTanContrMap_maps {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz' : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2))
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) :
    uTanContrMap χ w₀ z' h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) := by
  let ρ := uRhoUnif r_mid R K
  have hρ := uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)
  have h0 : (0 : Transverse) ∈ closedBall (0 : Transverse) ρ := mem_closedBall_self hρ.le
  have hLip := uTanContrMap_lip χ hj hrR hw₀_in hw₀_le z' h hh 0 h0
  rw [sub_zero] at hLip
  have hT0 : ‖uTanContrMap χ w₀ z' 0‖ ≤ ρ / 2 := by
    have hEq : uTanContrMap χ w₀ z' 0 = uTanM₀Inv χ w₀ z' := by
      simp [uTanContrMap, uTanPhi₀_zero]
    rw [hEq]
    calc
      ‖uTanM₀Inv χ w₀ z'‖ ≤ ‖uTanM₀Inv χ w₀‖ * ‖z'‖ := (uTanM₀Inv χ w₀).le_opNorm z'
      _ ≤ 1 * (ρ / 2) := mul_le_mul (norm_uTanM₀Inv_le_one χ w₀)
          (by simpa [mem_closedBall, dist_zero_right] using hz') (norm_nonneg z') zero_le_one
      _ = ρ / 2 := one_mul _
  have hhNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖uTanContrMap χ w₀ z' h‖
      = ‖(uTanContrMap χ w₀ z' h - uTanContrMap χ w₀ z' 0) + uTanContrMap χ w₀ z' 0‖ := by
          congr 1; abel
    _ ≤ ‖uTanContrMap χ w₀ z' h - uTanContrMap χ w₀ z' 0‖ + ‖uTanContrMap χ w₀ z' 0‖ :=
        norm_add_le _ _
    _ ≤ (1 / 4 : ℝ) * ‖h‖ + ρ / 2 := add_le_add hLip hT0
    _ ≤ (1 / 4 : ℝ) * ρ + ρ / 2 := by linarith
    _ ≤ ρ := by linarith [hρ]

private lemma uTanContrMap_contracting {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz' : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    ContractingWith (1 / 4 : NNReal)
      (fun h : closedBall (0 : Transverse) (uRhoUnif r_mid R K) =>
        (⟨uTanContrMap χ w₀ z' h.1, uTanContrMap_maps χ hj hrR hw₀_in hw₀_le hz' h.2⟩ :
          closedBall (0 : Transverse) (uRhoUnif r_mid R K))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [h14]
  simpa [Subtype.dist_eq, dist_eq_norm] using uTanContrMap_lip χ hj hrR hw₀_in hw₀_le z' x.1 x.2 y.1 y.2

open Classical in
private noncomputable def uTanG₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    (z' : Transverse) : Transverse :=
  if hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2) then
    let ρ := uRhoUnif r_mid R K
    let S := closedBall (0 : Transverse) ρ
    let hNe : Nonempty S := ⟨⟨0, mem_closedBall_self (uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)).le⟩⟩
    (@ContractingWith.fixedPoint _ _ _ _ (uTanContrMap_contracting χ hj hrR hw₀_in hw₀_le hz) hNe
      (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall)).1
  else 0

private lemma uTanG₀_mem_closedBall {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    uTanG₀ χ hj hrR hw₀_in hw₀_le z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) := by
  simp only [uTanG₀, hz, ↓reduceDIte]
  exact Subtype.coe_prop _

private lemma uTanG₀_fixed {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    uTanContrMap χ w₀ z' (uTanG₀ χ hj hrR hw₀_in hw₀_le z') =
      uTanG₀ χ hj hrR hw₀_in hw₀_le z' := by
  simp only [uTanG₀, hz, ↓reduceDIte]
  have hPt := @ContractingWith.fixedPoint_isFixedPt _ _ _ _
    (uTanContrMap_contracting χ hj hrR hw₀_in hw₀_le hz)
    ⟨⟨0, mem_closedBall_self (uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)).le⟩⟩
    (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall)
  exact congrArg Subtype.val hPt

private lemma uTanG₀_phi_eq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    uTanPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z') = z' := by
  have hFix := uTanG₀_fixed χ hj hrR hw₀_in hw₀_le hz
  have hM : uTanM₀Inv χ w₀ (uTanPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z') - z') = 0 := by
    have : uTanG₀ χ hj hrR hw₀_in hw₀_le z' -
        uTanM₀Inv χ w₀ (uTanPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z') - z') =
        uTanG₀ χ hj hrR hw₀_in hw₀_le z' := hFix
    exact sub_eq_self.mp this
  have hL := congrArg (uTanL₀ χ w₀) hM
  rw [uTanL₀_comp_inv, map_zero] at hL
  exact sub_eq_zero.mp hL

private lemma uTanG₀_fixed_unique {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' h : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2))
    (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K))
    (hPhi : uTanPhi₀ χ w₀ h = z') :
    h = uTanG₀ χ hj hrR hw₀_in hw₀_le z' := by
  simp only [uTanG₀, hz, ↓reduceDIte]
  have hFix : Function.IsFixedPt
      (fun x : closedBall (0 : Transverse) (uRhoUnif r_mid R K) =>
        (⟨uTanContrMap χ w₀ z' x.1, uTanContrMap_maps χ hj hrR hw₀_in hw₀_le hz x.2⟩ :
          closedBall (0 : Transverse) (uRhoUnif r_mid R K)))
      ⟨h, hh⟩ := by
    apply Subtype.ext
    change uTanContrMap χ w₀ z' h = h
    simp [uTanContrMap, hPhi]
  exact congrArg Subtype.val (@ContractingWith.fixedPoint_unique _ _ _ _
    (uTanContrMap_contracting χ hj hrR hw₀_in hw₀_le hz)
    ⟨⟨0, mem_closedBall_self (uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)).le⟩⟩
    (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall) ⟨h, hh⟩ hFix)

private lemma uTanG₀_norm_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ ≤ (4 / 3 : ℝ) * ‖z'‖ := by
  have h0 : (0 : Transverse) ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) :=
    mem_closedBall_self (uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)).le
  have hMem := uTanG₀_mem_closedBall χ hj hrR hw₀_in hw₀_le hz
  have hLip := uTanContrMap_lip χ hj hrR hw₀_in hw₀_le z'
    (uTanG₀ χ hj hrR hw₀_in hw₀_le z') hMem 0 h0
  rw [uTanG₀_fixed χ hj hrR hw₀_in hw₀_le hz, sub_zero] at hLip
  have hT0 : ‖uTanContrMap χ w₀ z' 0‖ ≤ ‖z'‖ := by
    have : uTanContrMap χ w₀ z' 0 = uTanM₀Inv χ w₀ z' := by simp [uTanContrMap, uTanPhi₀_zero]
    rw [this]
    exact ((uTanM₀Inv χ w₀).le_opNorm z').trans (mul_le_of_le_one_left (norm_nonneg z')
      (norm_uTanM₀Inv_le_one χ w₀))
  have hTri : ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ ≤
      ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z' - uTanContrMap χ w₀ z' 0‖ + ‖uTanContrMap χ w₀ z' 0‖ :=
    calc
      ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ =
          ‖(uTanG₀ χ hj hrR hw₀_in hw₀_le z' - uTanContrMap χ w₀ z' 0) +
            uTanContrMap χ w₀ z' 0‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hLe : ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ ≤
      (1 / 4 : ℝ) * ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ + ‖z'‖ :=
    hTri.trans (add_le_add hLip hT0)
  linarith

private lemma uTanG₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    uTanG₀ χ hj hrR hw₀_in hw₀_le 0 = 0 := by
  have hz : (0 : Transverse) ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2) :=
    mem_closedBall_self (by have := uRhoUnif_pos hrR (holderBudget_nonneg χ.budget); positivity)
  have hNorm := uTanG₀_norm_le χ hj hrR hw₀_in hw₀_le hz
  rw [norm_zero, mul_zero] at hNorm
  exact norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))

private lemma uTanG₀_lip {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z₁ z₂ : Transverse} (hz₁ : z₁ ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2))
    (hz₂ : z₂ ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z₁ - uTanG₀ χ hj hrR hw₀_in hw₀_le z₂‖ ≤
      (4 / 3 : ℝ) * ‖z₁ - z₂‖ := by
  let g₁ := uTanG₀ χ hj hrR hw₀_in hw₀_le z₁
  let g₂ := uTanG₀ χ hj hrR hw₀_in hw₀_le z₂
  have hFix₁ := uTanG₀_fixed χ hj hrR hw₀_in hw₀_le hz₁
  have hFix₂ := uTanG₀_fixed χ hj hrR hw₀_in hw₀_le hz₂
  have hLip := uTanContrMap_lip χ hj hrR hw₀_in hw₀_le z₁ g₁
    (uTanG₀_mem_closedBall χ hj hrR hw₀_in hw₀_le hz₁)
    g₂ (uTanG₀_mem_closedBall χ hj hrR hw₀_in hw₀_le hz₂)
  have hShift : ‖uTanContrMap χ w₀ z₁ g₂ - uTanContrMap χ w₀ z₂ g₂‖ ≤ ‖z₁ - z₂‖ := by
    have hEq : uTanContrMap χ w₀ z₁ g₂ - uTanContrMap χ w₀ z₂ g₂ = uTanM₀Inv χ w₀ (z₁ - z₂) := by
      simp [uTanContrMap, map_sub]
    rw [hEq]
    exact ((uTanM₀Inv χ w₀).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_uTanM₀Inv_le_one χ w₀))
  have hTri : ‖g₁ - g₂‖ ≤ ‖uTanContrMap χ w₀ z₁ g₁ - uTanContrMap χ w₀ z₁ g₂‖ +
      ‖uTanContrMap χ w₀ z₁ g₂ - uTanContrMap χ w₀ z₂ g₂‖ := by
    calc
      ‖g₁ - g₂‖ = ‖uTanContrMap χ w₀ z₁ g₁ - uTanContrMap χ w₀ z₂ g₂‖ := by
          rw [hFix₁, hFix₂]
      _ ≤ ‖uTanContrMap χ w₀ z₁ g₁ - uTanContrMap χ w₀ z₁ g₂‖ +
          ‖uTanContrMap χ w₀ z₁ g₂ - uTanContrMap χ w₀ z₂ g₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hCombined : ‖g₁ - g₂‖ ≤ (1 / 4 : ℝ) * ‖g₁ - g₂‖ + ‖z₁ - z₂‖ :=
    hTri.trans (add_le_add hLip hShift)
  linarith

private def uTanInvDPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse →L[ℝ] Transverse :=
  (det2 (uTanDPhi₀ χ w₀ h))⁻¹ • adj2 (uTanDPhi₀ χ w₀ h)

private lemma uTanDPhi₀_coercive {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) (v : Transverse) :
    (3 / 4 : ℝ) * ‖v‖ ≤ ‖uTanDPhi₀ χ w₀ h v‖ := by
  have hhNorm : ‖h‖ ≤ uRhoUnif r_mid R K := by simpa [mem_closedBall, dist_zero_right] using hh
  have hhBall : w₀ + h ∈ ball (0 : Transverse) R :=
    uTan_add_mem_ball χ hw₀_le (hhNorm.trans_lt (uRhoUnif_lt_gap hrR))
  have hDiff : ‖uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v) - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
    have hEq : uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v) - v =
        uTanM₀Inv χ w₀ ((uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀) v) := by
      simp [map_sub, uTanInv_comp_L₀]
    rw [hEq]
    calc
      ‖uTanM₀Inv χ w₀ ((uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀) v)‖
        ≤ ‖uTanM₀Inv χ w₀‖ * ‖(uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀) v‖ := (uTanM₀Inv χ w₀).le_opNorm _
      _ ≤ 1 * (‖uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀‖ * ‖v‖) :=
          mul_le_mul (norm_uTanM₀Inv_le_one χ w₀) ((uTanDPhi₀ χ w₀ h - uTanL₀ χ w₀).le_opNorm v)
            (norm_nonneg _) zero_le_one
      _ ≤ (K * ‖h‖) * ‖v‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (uTanDPhi₀_sub_uTanL₀_norm χ hj hw₀_in hhBall) (norm_nonneg v)
      _ ≤ (K * uRhoUnif r_mid R K) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhNorm (holderBudget_nonneg χ.budget)) (norm_nonneg v)
      _ ≤ (1 / 4 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (K_mul_uRhoUnif_le (holderBudget_nonneg χ.budget)) (norm_nonneg v)
  have hTri : ‖v‖ ≤ ‖uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v)‖ + ‖uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v) - v‖ :=
    calc
      ‖v‖ = ‖uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v) - (uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v) - v)‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hM : ‖uTanM₀Inv χ w₀ (uTanDPhi₀ χ w₀ h v)‖ ≤ ‖uTanDPhi₀ χ w₀ h v‖ :=
    ((uTanM₀Inv χ w₀).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_uTanM₀Inv_le_one χ w₀))
  linarith

private lemma uTanDPhi₀_abs_det_ge {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) :
    (9 / 16 : ℝ) ≤ |det2 (uTanDPhi₀ χ w₀ h)| := by
  have := abs_det2_ge_sq_of_coercive (by norm_num : (0 : ℝ) < 3 / 4)
    (uTanDPhi₀_coercive χ hj hrR hw₀_in hw₀_le hh)
  norm_num at this ⊢
  exact this

private lemma uTanDPhi₀_det_sign_lower {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) :
    let s₀ : ℝ := if 0 < det2 (uTanL₀ χ w₀) then 1 else -1
    (9 / 16 : ℝ) ≤ s₀ * det2 (uTanDPhi₀ χ w₀ h) := by
  intro s₀
  let φ : ℝ → ℝ := fun t => s₀ * det2 (uTanDPhi₀ χ w₀ (t • h))
  have hDetCont : ContinuousOn φ (Set.Icc 0 1) := by
    have hDCont : ContinuousOn (fun t : ℝ => uTanDPhi₀ χ w₀ (t • h)) (Set.Icc 0 1) := by
      have hACont : ContinuousOn (fun t : ℝ => fderiv ℝ χ.a (w₀ + t • h)) (Set.Icc 0 1) := by
        have hContF : ContinuousOn (fderiv ℝ χ.a) (ball (0 : Transverse) R) := by
          have h1 : ContDiffOn ℝ (1 : ℕ) χ.a (ball (0 : Transverse) R) :=
            χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))
          have h2 : ContDiffOn ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) χ.a (ball (0 : Transverse) R) :=
            χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 + 1 ≤ j))
          have hFdCont : ContinuousOn (fderivWithin ℝ χ.a (ball (0 : Transverse) R)) (ball (0 : Transverse) R) :=
            ((contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn).mp h2).2.2.continuousOn
          exact hFdCont.congr (fun x hx => (fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn x hx)
            ((h1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx))).symm)
        refine hContF.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
          (fun t ht => ?_)
        have htMem : t • h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          have hhNorm : ‖h‖ ≤ uRhoUnif r_mid R K := by simpa [mem_closedBall, dist_zero_right] using hh
          exact (mul_le_mul ht.2 hhNorm (norm_nonneg h) zero_le_one).trans_eq (one_mul _)
        have hhN : ‖t • h‖ ≤ uRhoUnif r_mid R K := by simpa [mem_closedBall, dist_zero_right] using htMem
        exact uTan_add_mem_ball χ hw₀_le (hhN.trans_lt (uRhoUnif_lt_gap hrR))
      let Lpost : (Transverse →L[ℝ] (Transverse × ℝ)) →L[ℝ] (Transverse →L[ℝ] Transverse) :=
        (ContinuousLinearMap.compL ℝ Transverse Cartesian Transverse
          (horizontalCLM.comp (uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap)).comp
          (ContinuousLinearMap.compL ℝ Transverse (Transverse × ℝ) Cartesian toFlatPlaneCLM)
      let Lconst : Transverse →L[ℝ] (Transverse × ℝ) :=
        (ContinuousLinearMap.inl ℝ Transverse ℝ).comp (ContinuousLinearMap.id ℝ Transverse)
      let Linr : (Transverse →L[ℝ] ℝ) →L[ℝ] (Transverse →L[ℝ] (Transverse × ℝ)) :=
        ContinuousLinearMap.compL ℝ Transverse ℝ (Transverse × ℝ)
          (ContinuousLinearMap.inr ℝ Transverse ℝ)
      have hProdCont : ContinuousOn
          (fun t : ℝ => Lconst + Linr (fderiv ℝ χ.a (w₀ + t • h))) (Set.Icc 0 1) :=
        continuousOn_const.add (Linr.continuous.comp_continuousOn hACont)
      have hEqFun : EqOn (fun t : ℝ => uTanDPhi₀ χ w₀ (t • h))
          (fun t : ℝ => Lpost (Lconst + Linr (fderiv ℝ χ.a (w₀ + t • h)))) (Set.Icc 0 1) := by
        intro t _
        ext v i
        simp only [uTanDPhi₀, Lpost, Lconst, Linr, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, add_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply, toFlatPlaneCLM_apply,
          horizontalCLM_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe]
        rw [Prod.mk_add_mk, add_zero, zero_add, toFlatPlaneCLM_apply]
      exact (Lpost.continuous.comp_continuousOn hProdCont).congr hEqFun
    have hDetC : ContinuousOn (fun M : Transverse →L[ℝ] Transverse => det2 M) univ := by
      have : (fun M : Transverse →L[ℝ] Transverse => det2 M) = fun M => det2Bilin M M := rfl
      rw [this]
      exact (det2Bilin.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
    exact continuousOn_const.mul (hDetC.comp hDCont (fun _ _ => mem_univ _))
  have hPhi0 : 0 < φ 0 := by
    have h0 : uTanDPhi₀ χ w₀ ((0 : ℝ) • h) = uTanL₀ χ w₀ := by
      rw [zero_smul]
      ext v i
      simp [uTanDPhi₀, uTanL₀, uTanM₀]
    change 0 < s₀ * det2 (uTanDPhi₀ χ w₀ ((0 : ℝ) • h))
    rw [h0]
    dsimp only [s₀]
    split_ifs with hPos
    · simp only [one_mul]; exact hPos
    · have hNeg : det2 (uTanL₀ χ w₀) < 0 := lt_of_le_of_ne (not_lt.mp hPos) (uTanL₀_det_ne_zero χ w₀)
      linarith
  have hPhiNonzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
    intro t ht hZero
    have htMem : t • h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      have hhNorm : ‖h‖ ≤ uRhoUnif r_mid R K := by simpa [mem_closedBall, dist_zero_right] using hh
      exact (mul_le_mul ht.2 hhNorm (norm_nonneg h) zero_le_one).trans_eq (one_mul _)
    have hAbs := uTanDPhi₀_abs_det_ge χ hj hrR hw₀_in hw₀_le htMem
    have hS0 : s₀ ≠ 0 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hDet0 : det2 (uTanDPhi₀ χ w₀ (t • h)) = 0 := (mul_eq_zero.mp hZero).resolve_left hS0
    rw [hDet0, abs_zero] at hAbs
    linarith
  have hPhi1Pos : 0 < φ 1 := by
    by_contra hLe
    have hNonpos : φ 1 ≤ 0 := not_lt.mp hLe
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hDetCont ⟨hNonpos, hPhi0.le⟩
    exact hPhiNonzero t ht ht0
  have hPhi1 : φ 1 = s₀ * det2 (uTanDPhi₀ χ w₀ h) := by simp [φ]
  have hS_abs : |s₀| = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  have hEqAbs : |φ 1| = |det2 (uTanDPhi₀ χ w₀ h)| := by
    dsimp only [φ]
    rw [one_smul, abs_mul, hS_abs, one_mul]
  rw [← hPhi1, ← abs_of_pos hPhi1Pos, hEqAbs]
  exact uTanDPhi₀_abs_det_ge χ hj hrR hw₀_in hw₀_le hh

private lemma uTanDPhi₀_comp_inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) (v : Transverse) :
    uTanDPhi₀ χ w₀ h (uTanInvDPhi₀ χ w₀ h v) = v := by
  have hDetNe : det2 (uTanDPhi₀ χ w₀ h) ≠ 0 := by
    intro h0
    have hAbs := uTanDPhi₀_abs_det_ge χ hj hrR hw₀_in hw₀_le hh
    rw [h0, abs_zero] at hAbs
    linarith
  dsimp only [uTanInvDPhi₀]
  rw [smul_apply, map_smul]
  have hEq := congrArg (fun L : Transverse →L[ℝ] Transverse => L v) (det2_comp_adj2 (uTanDPhi₀ χ w₀ h))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hEq
  rw [hEq, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]

private lemma uTanInv_comp_DPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) (v : Transverse) :
    uTanInvDPhi₀ χ w₀ h (uTanDPhi₀ χ w₀ h v) = v := by
  have hDetNe : det2 (uTanDPhi₀ χ w₀ h) ≠ 0 := by
    intro h0
    have hAbs := uTanDPhi₀_abs_det_ge χ hj hrR hw₀_in hw₀_le hh
    rw [h0, abs_zero] at hAbs
    linarith
  dsimp only [uTanInvDPhi₀]
  rw [smul_apply]
  have hEq := congrArg (fun L : Transverse →L[ℝ] Transverse => L v) (adj2_comp_det2 (uTanDPhi₀ χ w₀ h))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hEq
  rw [hEq, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]

private lemma norm_uTanInvDPhi₀_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K)) :
    ‖uTanInvDPhi₀ χ w₀ h‖ ≤ 4 / 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hCoerc := uTanDPhi₀_coercive χ hj hrR hw₀_in hw₀_le hh (uTanInvDPhi₀ χ w₀ h v)
  rw [uTanDPhi₀_comp_inv χ hj hrR hw₀_in hw₀_le hh v] at hCoerc
  linarith

private lemma uInverse_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {f' g' : E →L[ℝ] E} {x y : E} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hLip : ∀ z ∈ ball x r, ‖g z - g x‖ ≤ M * ‖z - x‖)
    (hF : HasFDerivAt f f' y)
    (hInv : ∀ v : E, g' (f' v) = v)
    (hEq : ∀ z ∈ ball x r, f (g z) = z)
    (hy : g x = y) :
    HasFDerivAt g g' x := by
  subst hy
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hf_lo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hF
  have hg'_nonneg : 0 ≤ ‖g'‖ := norm_nonneg g'
  rw [Asymptotics.isLittleO_iff] at hf_lo ⊢
  intro c hc
  let c' : ℝ := c / (2 * (M + 1) * (‖g'‖ + 1))
  have hc' : 0 < c' := by positivity
  obtain ⟨δf, hδf, hFf⟩ := Metric.eventually_nhds_iff_ball.mp (hf_lo hc')
  let δ : ℝ := min r (δf / (M + 1))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun h hh => ?_⟩
  have hhR : x + h ∈ ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < δ).trans_le (min_le_left _ _)
  have hgh : ‖g (x + h) - g x‖ ≤ M * ‖h‖ := by
    simpa [add_sub_cancel_left] using hLip (x + h) hhR
  have hgh_δf : g (x + h) - g x ∈ ball 0 δf := by
    rw [Metric.mem_ball, dist_zero_right]
    have hh_δ : ‖h‖ < δf / (M + 1) :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < δ).trans_le (min_le_right _ _)
    calc
      ‖g (x + h) - g x‖ ≤ M * ‖h‖ := hgh
      _ ≤ (M + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ < (M + 1) * (δf / (M + 1)) := mul_lt_mul_of_pos_left hh_δ (by positivity)
      _ = δf := mul_div_cancel₀ δf (by positivity)
  have hRemF := hFf (g (x + h) - g x) hgh_δf
  have hf_eq : f (g x + (g (x + h) - g x)) - f (g x) = h := by
    rw [add_sub_cancel, hEq (x + h) hhR, hEq x (Metric.mem_ball_self hr), add_sub_cancel_left]
  rw [hf_eq] at hRemF
  have hIdent : g (x + h) - g x - g' h = -g' (h - f' (g (x + h) - g x)) := by
    rw [map_sub, hInv, neg_sub]
  rw [hIdent, norm_neg]
  calc
    ‖g' (h - f' (g (x + h) - g x))‖
      ≤ ‖g'‖ * ‖h - f' (g (x + h) - g x)‖ := g'.le_opNorm _
    _ ≤ ‖g'‖ * (c' * ‖g (x + h) - g x‖) := mul_le_mul_of_nonneg_left hRemF hg'_nonneg
    _ ≤ ‖g'‖ * (c' * (M * ‖h‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgh hc'.le) hg'_nonneg
    _ ≤ (‖g'‖ + 1) * (c' * ((M + 1) * ‖h‖)) := by
        refine mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)) hc'.le)
          (by positivity) (by positivity)
    _ = (c / 2) * ‖h‖ := by
        dsimp only [c']
        have hM1 : M + 1 ≠ 0 := by linarith
        have hg1 : ‖g'‖ + 1 ≠ 0 := by linarith
        field_simp [hM1, hg1]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (half_le_self hc.le) (norm_nonneg h)

private lemma uTanG₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {z' : Transverse} (hz' : z' ∈ ball (0 : Transverse) (uRhoUnif r_mid R K / 2)) :
    HasFDerivAt (uTanG₀ χ hj hrR hw₀_in hw₀_le)
      (uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')) z' := by
  let ρ := uRhoUnif r_mid R K
  have hρ := uRhoUnif_pos hrR (holderBudget_nonneg χ.budget)
  have hzN : ‖z'‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz'
  let δ := ρ / 2 - ‖z'‖
  have hδ : 0 < δ := sub_pos.mpr hzN
  have hSubHalf : ∀ z ∈ ball z' δ, z ∈ closedBall (0 : Transverse) (ρ / 2) := by
    intro z hz
    have hzDist : ‖z - z'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    dsimp only [δ] at hzDist
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖(z - z') + z'‖ := by congr 1; abel
      _ ≤ ‖z - z'‖ + ‖z'‖ := norm_add_le _ _
      _ ≤ ρ / 2 := by linarith
  have hzClosed : z' ∈ closedBall (0 : Transverse) (ρ / 2) := ball_subset_closedBall hz'
  have hhClosed := uTanG₀_mem_closedBall χ hj hrR hw₀_in hw₀_le hzClosed
  have hhNorm : ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ ≤ ρ := by
    simpa [mem_closedBall, dist_zero_right] using hhClosed
  have hhBall : w₀ + uTanG₀ χ hj hrR hw₀_in hw₀_le z' ∈ ball (0 : Transverse) R :=
    uTan_add_mem_ball χ hw₀_le (hhNorm.trans_lt (uRhoUnif_lt_gap hrR))
  exact uInverse_hasFDerivAt hδ (by norm_num)
    (fun z hz => uTanG₀_lip χ hj hrR hw₀_in hw₀_le (hSubHalf z hz) hzClosed)
    (uTanPhi₀_hasFDerivAt χ (by omega) hhBall)
    (uTanInv_comp_DPhi₀ χ hj hrR hw₀_in hw₀_le hhClosed)
    (fun z hz => uTanG₀_phi_eq χ hj hrR hw₀_in hw₀_le (hSubHalf z hz)) rfl

private lemma uHolderData_clm_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {r β : ℝ} (hr : 0 < r)
    (_hβ₀ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    HolderData (ball (0 : E) r) L k β (‖L‖ * r + ‖L‖) ∧ LittleData (ball (0 : E) r) L k β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hCont : ContinuousOn L (closure (ball (0 : E) r)) := L.continuous.continuousOn
  have hEq : EqOn L L (ball (0 : E) r) := fun _ _ => rfl
  have hDeriv : ∀ x ∈ ball (0 : E) r, HasFDerivWithinAt L L (ball (0 : E) r) x :=
    fun x _ => L.hasFDerivAt.hasFDerivWithinAt
  let J' := closedPatchJetsConst (U := ball (0 : E) r) isOpen_ball L m
  have hJ' : HolderBudget J' β ‖L‖ :=
    holderBudget_closedPatchJetsConst isOpen_ball L m
  have hL' : LittleTop J' β := littleTop_closedPatchJetsConst isOpen_ball L m
  have hBd : ∀ x ∈ closure (ball (0 : E) r), ‖L x‖ ≤ ‖L‖ * r := by
    intro x hx
    have hxNorm : ‖x‖ ≤ r := by
      simpa [mem_closedBall, dist_zero_right] using
        (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxNorm (norm_nonneg L))
  refine ⟨⟨closedPatchJetsOfFDeriv hCont hEq hDeriv J',
      holderBudget_closedPatchJetsOfFDeriv hCont hEq hDeriv hJ' (by positivity) hBd⟩,
    ⟨closedPatchJetsOfFDeriv hCont hEq hDeriv J',
      littleTop_closedPatchJetsOfFDeriv hCont hEq hDeriv hL'⟩⟩

private def uPhiPsiBound (r_mid R K : ℝ) : ℝ :=
  (2 / 3 : ℝ) * uRhoUnif r_mid R K + 1 + 2 * K

private lemma uPhiPsiBound_nonneg {r_mid R K : ℝ} (hrR : r_mid < R) (hK : 0 ≤ K) :
    0 ≤ uPhiPsiBound r_mid R K := by
  have := uRhoUnif_pos hrR hK
  dsimp only [uPhiPsiBound]
  positivity

private lemma uTanPhiPsi_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (_hβ₁ : β < 1)
    {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    let r_g := (2 / 3 : ℝ) * uRhoUnif r_mid R K
    HolderData (ball (0 : Transverse) r_g) (uTanPhi₀ χ w₀) j β (uPhiPsiBound r_mid R K) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (uTanPhi₀ χ w₀) j β) ∧
    HolderData (ball (0 : Transverse) r_g) (uTanPsi₀ χ w₀) j β (uPhiPsiBound r_mid R K) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (uTanPsi₀ χ w₀) j β) := by
  intro r_g
  have hK : 0 ≤ K := holderBudget_nonneg χ.budget
  have hρ := uRhoUnif_pos hrR hK
  have hrg : 0 < r_g := by dsimp only [r_g]; positivity
  have hw_g : ∀ h ∈ closure (ball (0 : Transverse) r_g), w₀ + h ∈ ball (0 : Transverse) R := by
    intro h hh
    have hhC : h ∈ closedBall (0 : Transverse) r_g :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hh
    have hhN : ‖h‖ ≤ r_g := by simpa [mem_closedBall, dist_zero_right] using hhC
    have hhLt : ‖h‖ < uRhoUnif r_mid R K := hhN.trans_lt (by dsimp only [r_g]; linarith)
    exact uTan_add_mem_ball χ hw₀_le (hhLt.trans (uRhoUnif_lt_gap hrR))
  let J_sh := closedPatchJetsShift χ.jets hw_g
  have hH_sh : HolderBudget J_sh β K := holderBudget_shift χ.jets hw_g χ.budget
  have hA_w0 : ‖-χ.a w₀‖ ≤ K := by
    rw [norm_neg]
    exact norm_le_of_holderData ⟨χ.jets, χ.budget⟩ hw₀_in
  have hH_c : HolderData (ball (0 : Transverse) r_g) (fun _ : Transverse => -χ.a w₀) j β K :=
    holderData_mono
      ⟨closedPatchJetsConst isOpen_ball (-χ.a w₀) j,
        holderBudget_closedPatchJetsConst isOpen_ball (-χ.a w₀) j⟩
      hA_w0
  have hL_c : LittleData (ball (0 : Transverse) r_g) (fun _ : Transverse => -χ.a w₀) j β :=
    ⟨closedPatchJetsConst isOpen_ball (-χ.a w₀) j,
      littleTop_closedPatchJetsConst isOpen_ball (-χ.a w₀) j⟩
  have hH_sub : HolderData (ball (0 : Transverse) r_g) (fun h => χ.a (w₀ + h) - χ.a w₀) j β
      (K + K) :=
    holderData_congr (fun _ _ => (sub_eq_add_neg _ _).symm)
      (Lemma05CurvedFlattening.holderData_add ⟨J_sh, hH_sh⟩ hH_c)
  have hL_sub : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => χ.a (w₀ + h) - χ.a w₀) j β := fun hLχ =>
    littleData_congr (fun _ _ => (sub_eq_add_neg _ _).symm)
      (littleData_add ⟨J_sh, littleTop_shift χ.jets hw_g hLχ⟩ hL_c)
  let L_basePhi : Transverse →L[ℝ] Transverse :=
    horizontalCLM.comp ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toFlatPlaneCLM.comp (ContinuousLinearMap.inl ℝ Transverse ℝ)))
  let L_vertPhi : ℝ →L[ℝ] Transverse :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (horizontal (uTanR₀ χ w₀ (basis3 2)))
  have hLbasePhi : ‖L_basePhi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    dsimp only [L_basePhi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    rw [toFlatPlaneCLM_apply, horizontalCLM_apply]
    calc
      ‖horizontal (uTanR₀ χ w₀ (toFlatPlane v 0))‖
          ≤ ‖uTanR₀ χ w₀ (toFlatPlane v 0)‖ := norm_horizontal_le_local _
      _ = ‖toFlatPlane v 0‖ := (uTanR₀ χ w₀).norm_map _
      _ = ‖v‖ := norm_toFlatPlane_zero v
  have hLvertPhi : ‖L_vertPhi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
    rw [one_mul]
    dsimp only [L_vertPhi, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [norm_smul, Real.norm_eq_abs]
    have hV1 : ‖horizontal (uTanR₀ χ w₀ (basis3 2))‖ ≤ 1 := by
      calc
        ‖horizontal (uTanR₀ χ w₀ (basis3 2))‖
            ≤ ‖uTanR₀ χ w₀ (basis3 2)‖ := norm_horizontal_le_local _
        _ = ‖basis3 2‖ := (uTanR₀ χ w₀).norm_map _
        _ = 1 := norm_basis3 2
    exact mul_le_of_le_one_right (abs_nonneg s) hV1
  have hBasePhi := uHolderData_clm_ball L_basePhi hrg hβ₀ (by omega : 1 ≤ j)
  have hBasePhi_unif : HolderData (ball (0 : Transverse) r_g) L_basePhi j β (r_g + 1) :=
    holderData_mono hBasePhi.1 (by nlinarith [hLbasePhi, hrg])
  have hPhiEq : ∀ h : Transverse, uTanPhi₀ χ w₀ h = L_basePhi h + L_vertPhi (χ.a (w₀ + h) - χ.a w₀) := by
    intro h
    have hVec : toFlatPlane h (χ.a (w₀ + h) - χ.a w₀) =
        toFlatPlane h 0 + (χ.a (w₀ + h) - χ.a w₀) • basis3 2 := toFlatPlane_eq_add_smul h _
    dsimp only [uTanPhi₀, L_basePhi, L_vertPhi]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, toFlatPlaneCLM_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, horizontalCLM_apply]
    rw [hVec, map_add (uTanR₀ χ w₀), map_smul (uTanR₀ χ w₀), ← horizontalCLM_apply,
      ← horizontalCLM_apply, map_add horizontalCLM, map_smul horizontalCLM,
      horizontalCLM_apply, horizontalCLM_apply]
  let L_basePsi : Transverse →L[ℝ] ℝ :=
    (innerSL ℝ (basis3 2)).comp ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toFlatPlaneCLM.comp (ContinuousLinearMap.inl ℝ Transverse ℝ)))
  let L_vertPsi : ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((uTanR₀ χ w₀ (basis3 2)) 2)
  have hLbasePsi : ‖L_basePsi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    dsimp only [L_basePsi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      toFlatPlaneCLM_apply]
    change ‖⟪basis3 2, uTanR₀ χ w₀ (toFlatPlane v 0)⟫_ℝ‖ ≤ ‖v‖
    calc
      ‖⟪basis3 2, uTanR₀ χ w₀ (toFlatPlane v 0)⟫_ℝ‖
          ≤ ‖basis3 2‖ * ‖uTanR₀ χ w₀ (toFlatPlane v 0)‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by rw [norm_basis3 2, one_mul, (uTanR₀ χ w₀).norm_map, norm_toFlatPlane_zero]
  have hLvertPsi : ‖L_vertPsi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
    rw [one_mul]
    dsimp only [L_vertPsi, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hV2 : |(uTanR₀ χ w₀ (basis3 2)) 2| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖(uTanR₀ χ w₀ (basis3 2)) 2‖ ≤ ‖uTanR₀ χ w₀ (basis3 2)‖ := PiLp.norm_apply_le _ 2
        _ = ‖basis3 2‖ := (uTanR₀ χ w₀).norm_map _
        _ = 1 := norm_basis3 2
    exact mul_le_of_le_one_right (abs_nonneg s) hV2
  have hBasePsi := uHolderData_clm_ball L_basePsi hrg hβ₀ (by omega : 1 ≤ j)
  have hBasePsi_unif : HolderData (ball (0 : Transverse) r_g) L_basePsi j β (r_g + 1) :=
    holderData_mono hBasePsi.1 (by nlinarith [hLbasePsi, hrg])
  have hPsiEq : ∀ h : Transverse, uTanPsi₀ χ w₀ h = L_basePsi h + L_vertPsi (χ.a (w₀ + h) - χ.a w₀) := by
    intro h
    have hVec : toFlatPlane h (χ.a (w₀ + h) - χ.a w₀) =
        toFlatPlane h 0 + (χ.a (w₀ + h) - χ.a w₀) • basis3 2 := toFlatPlane_eq_add_smul h _
    dsimp only [uTanPsi₀, L_basePsi, L_vertPsi]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, toFlatPlaneCLM_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    change (uTanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀))) 2 =
      ⟪basis3 2, uTanR₀ χ w₀ (toFlatPlane h 0)⟫_ℝ + (χ.a (w₀ + h) - χ.a w₀) * (uTanR₀ χ w₀ (basis3 2)) 2
    have hB : ∀ v : Cartesian, ⟪basis3 2, v⟫_ℝ = v 2 := fun v => by simp [basis3, PiLp.inner_apply]
    rw [hB, hVec, map_add (uTanR₀ χ w₀), map_smul (uTanR₀ χ w₀), PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  have hVertPhi_bd : HolderData (ball (0 : Transverse) r_g) (fun h => L_vertPhi (χ.a (w₀ + h) - χ.a w₀)) j β (2 * K) :=
    holderData_mono (Lemma05CurvedFlattening.holderData_compCLM L_vertPhi hH_sub) (by nlinarith [hLvertPhi, hK])
  have hVertPsi_bd : HolderData (ball (0 : Transverse) r_g) (fun h => L_vertPsi (χ.a (w₀ + h) - χ.a w₀)) j β (2 * K) :=
    holderData_mono (Lemma05CurvedFlattening.holderData_compCLM L_vertPsi hH_sub) (by nlinarith [hLvertPsi, hK])
  refine ⟨holderData_mono (holderData_congr (fun h _ => (hPhiEq h).symm)
        (Lemma05CurvedFlattening.holderData_add hBasePhi_unif hVertPhi_bd))
      (by dsimp only [uPhiPsiBound, r_g]; linarith),
    fun hLχ => littleData_congr (fun h _ => (hPhiEq h).symm)
      (littleData_add hBasePhi.2 (littleData_compCLM L_vertPhi (hL_sub hLχ))),
    holderData_mono (holderData_congr (fun h _ => (hPsiEq h).symm)
        (Lemma05CurvedFlattening.holderData_add hBasePsi_unif hVertPsi_bd))
      (by dsimp only [uPhiPsiBound, r_g]; linarith),
    fun hLχ => littleData_congr (fun h _ => (hPsiEq h).symm)
      (littleData_add hBasePsi.2 (littleData_compCLM L_vertPsi (hL_sub hLχ)))⟩

private def uInvDPhiBound (j : ℕ) (β r_mid R K : ℝ) : ℝ :=
  if hCond : 0 ≤ β ∧ β ≤ 1 ∧ r_mid < R ∧ 0 ≤ K then
    let B_phi := uPhiPsiBound r_mid R K
    let C_bil := (holderData_bilinear (E := Transverse) (j - 1)).choose
    let B_detS := C_bil * 2 * B_phi * B_phi
    let B_invS := (holderData_inv (E := Transverse) (j - 1) β (9 / 16) B_detS
      hCond.1 hCond.2.1 (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg
        (holderData_bilinear (E := Transverse) (j - 1)).choose_spec.1 (by norm_num))
        (uPhiPsiBound_nonneg hCond.2.2.1 hCond.2.2.2))
        (uPhiPsiBound_nonneg hCond.2.2.1 hCond.2.2.2))).choose
    C_bil * 1 * B_invS * (2 * B_phi)
  else 0

private lemma uInvDPhiBound_nonneg {j : ℕ} {β r_mid R K : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrR : r_mid < R) (hK : 0 ≤ K) :
    0 ≤ uInvDPhiBound j β r_mid R K := by
  have hCond : 0 ≤ β ∧ β ≤ 1 ∧ r_mid < R ∧ 0 ≤ K := ⟨hβ₀, hβ₁, hrR, hK⟩
  dsimp only [uInvDPhiBound]
  rw [dite_eq_left hCond]
  have hCbil := (holderData_bilinear (E := Transverse) (j - 1)).choose_spec.1
  have hBp := uPhiPsiBound_nonneg hrR hK
  have hBinvS := (holderData_inv (E := Transverse) (j - 1) β (9 / 16)
    ((holderData_bilinear (E := Transverse) (j - 1)).choose * 2 *
      uPhiPsiBound r_mid R K * uPhiPsiBound r_mid R K)
    hCond.1 hCond.2.1 (by norm_num) (by positivity)).choose_spec.1
  positivity

private lemma uTanInvDPhi₀_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    let r_g := (2 / 3 : ℝ) * uRhoUnif r_mid R K
    HolderData (ball (0 : Transverse) r_g) (uTanInvDPhi₀ χ w₀) (j - 1) β
      (uInvDPhiBound j β r_mid R K) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (uTanInvDPhi₀ χ w₀) (j - 1) β) := by
  intro r_g
  have hK : 0 ≤ K := holderBudget_nonneg χ.budget
  have hρ := uRhoUnif_pos hrR hK
  have hrg : 0 < r_g := by dsimp only [r_g]; positivity
  obtain ⟨hPhiH, hPhiL, _, _⟩ := uTanPhiPsi_data χ hj hβ₀ hβ₁ hrR hw₀_in hw₀_le
  have hSubR : ∀ h ∈ ball (0 : Transverse) r_g, w₀ + h ∈ ball (0 : Transverse) R := by
    intro h hh
    have hhN : ‖h‖ < uRhoUnif r_mid R K :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < r_g).trans (by dsimp only [r_g]; linarith)
    exact uTan_add_mem_ball χ hw₀_le (hhN.trans (uRhoUnif_lt_gap hrR))
  have hDPhiEq : EqOn (fderivWithin ℝ (uTanPhi₀ χ w₀) (ball (0 : Transverse) r_g))
      (uTanDPhi₀ χ w₀) (ball (0 : Transverse) r_g) := fun h hh =>
    (uTanPhi₀_hasFDerivAt χ (by omega) (hSubR h hh)).hasFDerivWithinAt.fderivWithin
      (isOpen_ball.uniqueDiffOn h hh)
  have hJ_DPhi : HolderData (ball (0 : Transverse) r_g) (uTanDPhi₀ χ w₀) (j - 1) β
      (uPhiPsiBound r_mid R K) := by
    have hj1 : j = (j - 1) + 1 := by omega
    have hPhiH' : HolderData (ball (0 : Transverse) r_g) (uTanPhi₀ χ w₀) ((j - 1) + 1) β
        (uPhiPsiBound r_mid R K) := by
      simpa only [← hj1] using hPhiH
    exact holderData_congr hDPhiEq (holderData_fderivWithin hPhiH')
  have hL_DPhi : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (uTanDPhi₀ χ w₀) (j - 1) β := by
    intro hLχ
    have hj1 : j = (j - 1) + 1 := by omega
    obtain ⟨J_phi', hL_phi''⟩ :
        LittleData (ball (0 : Transverse) r_g) (uTanPhi₀ χ w₀) ((j - 1) + 1) β := by
      rw [← hj1]
      exact hPhiL hLχ
    exact littleData_congr hDPhiEq
      ⟨J_phi'.derivative, (littleTop_iff_derivative J_phi').mp hL_phi''⟩
  let s₀ : ℝ := if 0 < det2 (uTanL₀ χ w₀) then 1 else -1
  have hS0Sq : s₀ * s₀ = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  let det_s : Transverse → ℝ := fun h => s₀ * det2Bilin (uTanDPhi₀ χ w₀ h) (uTanDPhi₀ χ w₀ h)
  have hDetNorm : ∀ M N : Transverse →L[ℝ] Transverse, ‖det2Bilin M N‖ ≤ 2 * ‖M‖ * ‖N‖ := by
    intro M N
    have hM0 : |M (basis2 0) 0| ≤ ‖M‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (M (basis2 0)) 0).trans (by simpa using M.le_opNorm (basis2 0))
    have hM1 : |M (basis2 0) 1| ≤ ‖M‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (M (basis2 0)) 1).trans (by simpa using M.le_opNorm (basis2 0))
    have hN0 : |N (basis2 1) 0| ≤ ‖N‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (N (basis2 1)) 0).trans (by simpa using N.le_opNorm (basis2 1))
    have hN1 : |N (basis2 1) 1| ≤ ‖N‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (N (basis2 1)) 1).trans (by simpa using N.le_opNorm (basis2 1))
    change |M (basis2 0) 0 * N (basis2 1) 1 - M (basis2 0) 1 * N (basis2 1) 0| ≤ 2 * ‖M‖ * ‖N‖
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      |M (basis2 0) 0| * |N (basis2 1) 1| + |M (basis2 0) 1| * |N (basis2 1) 0|
        ≤ ‖M‖ * ‖N‖ + ‖M‖ * ‖N‖ := add_le_add
            (mul_le_mul hM0 hN1 (abs_nonneg _) (norm_nonneg M))
            (mul_le_mul hM1 hN0 (abs_nonneg _) (norm_nonneg M))
      _ = 2 * ‖M‖ * ‖N‖ := by ring
  let C_bil := (holderData_bilinear (E := Transverse) (j - 1)).choose
  have hCbil0 : 0 ≤ C_bil := (holderData_bilinear (E := Transverse) (j - 1)).choose_spec.1
  let B_phi := uPhiPsiBound r_mid R K
  have hBphi0 : 0 ≤ B_phi := uPhiPsiBound_nonneg hrR hK
  have hDet2_H : HolderData (ball (0 : Transverse) r_g)
      (fun h => det2Bilin (uTanDPhi₀ χ w₀ h) (uTanDPhi₀ χ w₀ h)) (j - 1) β
      (C_bil * 2 * B_phi * B_phi) :=
    (holderData_bilinear (E := Transverse) (j - 1)).choose_spec.2 det2Bilin 2 zero_le_two hDetNorm
      (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁.le hJ_DPhi hJ_DPhi
  have hDet2_L : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g)
      (fun h => det2Bilin (uTanDPhi₀ χ w₀ h) (uTanDPhi₀ χ w₀ h)) (j - 1) β := fun hLχ =>
    littleData_bilinear (j - 1) det2Bilin 2 zero_le_two hDetNorm
      (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁ hJ_DPhi hJ_DPhi (hL_DPhi hLχ) (hL_DPhi hLχ)
  let sScale : ℝ →L[ℝ] ℝ := s₀ • ContinuousLinearMap.id ℝ ℝ
  have hSscaleNorm : ‖sScale‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    have hs1 : |s₀| = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
    rw [one_mul, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, hs1, one_mul]
  let B_detS := C_bil * 2 * B_phi * B_phi
  have hBdetS0 : 0 ≤ B_detS := by positivity
  have hDetS_H : HolderData (ball (0 : Transverse) r_g) det_s (j - 1) β B_detS :=
    holderData_mono (Lemma05CurvedFlattening.holderData_compCLM sScale hDet2_H)
      (mul_le_of_le_one_left hBdetS0 hSscaleNorm)
  have hDetS_L : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) det_s (j - 1) β :=
    fun hLχ => littleData_compCLM sScale (hDet2_L hLχ)
  have hDetS_lower : ∀ h ∈ ball (0 : Transverse) r_g, (9 / 16 : ℝ) ≤ det_s h := by
    intro h hh
    have hhC : h ∈ closedBall (0 : Transverse) (uRhoUnif r_mid R K) := by
      rw [mem_closedBall, dist_zero_right]
      have hhN : ‖h‖ < r_g := by simpa [Metric.mem_ball, dist_zero_right] using hh
      dsimp only [r_g] at hhN
      linarith
    exact uTanDPhi₀_det_sign_lower χ hj hrR hw₀_in hw₀_le hhC
  let B_invS := (holderData_inv (E := Transverse) (j - 1) β (9 / 16) B_detS
    hβ₀ hβ₁.le (by norm_num) hBdetS0).choose
  have hBinvS0 : 0 ≤ B_invS := (holderData_inv (E := Transverse) (j - 1) β (9 / 16) B_detS
    hβ₀ hβ₁.le (by norm_num) hBdetS0).choose_spec.1
  have hRecip_H : HolderData (ball (0 : Transverse) r_g) (fun h => (det_s h)⁻¹) (j - 1) β B_invS :=
    (holderData_inv (E := Transverse) (j - 1) β (9 / 16) B_detS
      hβ₀ hβ₁.le (by norm_num) hBdetS0).choose_spec.2 (convex_ball (0 : Transverse) r_g) hDetS_lower hDetS_H
  have hRecip_L : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => (det_s h)⁻¹) (j - 1) β := fun hLχ =>
    littleData_inv (j - 1) (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁ (by norm_num)
      hDetS_lower hDetS_H (hDetS_L hLχ)
  let adjS : (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) := s₀ • adj2CLM
  have hAdjNorm : ‖adjS‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun M => by
    have hs1 : |s₀| = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
    rw [smul_apply, norm_smul, Real.norm_eq_abs, hs1, one_mul]
    exact (adj2CLM.le_opNorm M).trans (mul_le_mul_of_nonneg_right norm_adj2CLM_le (norm_nonneg M))
  have hAdj_H : HolderData (ball (0 : Transverse) r_g) (fun h => adjS (uTanDPhi₀ χ w₀ h)) (j - 1) β (2 * B_phi) :=
    holderData_mono (Lemma05CurvedFlattening.holderData_compCLM adjS hJ_DPhi)
      (mul_le_mul_of_nonneg_right hAdjNorm hBphi0)
  have hAdj_L : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => adjS (uTanDPhi₀ χ w₀ h)) (j - 1) β :=
    fun hLχ => littleData_compCLM adjS (hL_DPhi hLχ)
  let Bsmul : ℝ →L[ℝ] (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hBsmul_norm : ∀ a : ℝ, ∀ M : Transverse →L[ℝ] Transverse, ‖Bsmul a M‖ ≤ 1 * ‖a‖ * ‖M‖ :=
    fun a M => by change ‖a • M‖ ≤ _; rw [one_mul, norm_smul]
  have hInvEq : ∀ h : Transverse, uTanInvDPhi₀ χ w₀ h = Bsmul ((det_s h)⁻¹) (adjS (uTanDPhi₀ χ w₀ h)) := by
    intro h
    dsimp only [uTanInvDPhi₀, Bsmul, adjS, det_s, det2Bilin_self]
    change (det2 (uTanDPhi₀ χ w₀ h))⁻¹ • adj2 (uTanDPhi₀ χ w₀ h) =
      (s₀ * det2 (uTanDPhi₀ χ w₀ h))⁻¹ • (s₀ • adj2 (uTanDPhi₀ χ w₀ h))
    rw [mul_inv_rev, smul_smul]
    congr 1
    calc
      (det2 (uTanDPhi₀ χ w₀ h))⁻¹ = (s₀ * s₀) * (det2 (uTanDPhi₀ χ w₀ h))⁻¹ := by rw [hS0Sq, one_mul]
      _ = (det2 (uTanDPhi₀ χ w₀ h))⁻¹ * s₀⁻¹ * s₀ := by
          have hsInv : s₀⁻¹ = s₀ := by dsimp only [s₀]; split_ifs <;> norm_num
          rw [hsInv]
          ring
  have hBdEq : C_bil * 1 * B_invS * (2 * B_phi) = uInvDPhiBound j β r_mid R K := by
    have hCond : 0 ≤ β ∧ β ≤ 1 ∧ r_mid < R ∧ 0 ≤ K := ⟨hβ₀, hβ₁.le, hrR, hK⟩
    dsimp only [uInvDPhiBound]
    rw [dite_eq_left hCond]
  refine ⟨?_, fun hLχ => littleData_congr (fun h _ => (hInvEq h).symm)
      (littleData_bilinear (j - 1) Bsmul 1 zero_le_one hBsmul_norm (convex_ball (0 : Transverse) r_g)
        hβ₀ hβ₁ hRecip_H hAdj_H (hRecip_L hLχ) (hAdj_L hLχ))⟩
  rw [← hBdEq]
  exact holderData_congr (fun h _ => (hInvEq h).symm)
    ((holderData_bilinear (E := Transverse) (j - 1)).choose_spec.2 Bsmul 1 zero_le_one hBsmul_norm
      (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁.le hRecip_H hAdj_H)

private def uTanGBound (j : ℕ) (β r_mid R K : ℝ) : ℕ → ℝ
  | 0 =>
      let r_tan := uRhoUnif r_mid R K / 3
      (4 / 3 : ℝ) * r_tan + (4 / 3 : ℝ) * (2 * r_tan) ^ (1 - β)
  | 1 =>
      let r_tan := uRhoUnif r_mid R K / 3
      let B_inv := uInvDPhiBound j β r_mid R K
      let B0 := (4 / 3 : ℝ) + (B_inv * (4 / 3 : ℝ)) * (2 * r_tan) ^ (1 - β)
      (4 / 3 : ℝ) * r_tan + B0
  | n + 2 =>
      let r_tan := uRhoUnif r_mid R K / 3
      let B_inv := uInvDPhiBound j β r_mid R K
      let m := n + 1
      let Bm := uTanGBound j β r_mid R K m
      let C_cmp := if hCond : 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ Bm then
        (holderData_comp (E := Transverse) (V := Transverse) m β Bm hCond.1 hCond.2.1 hCond.2.2).choose
        else 0
      (4 / 3 : ℝ) * r_tan + C_cmp * (4 * B_inv)

private lemma uTanGBound_nonneg (j : ℕ) {β r_mid R K : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrR : r_mid < R) (hK : 0 ≤ K) :
    ∀ m : ℕ, 0 ≤ uTanGBound j β r_mid R K m
  | 0 => by
      have hr := uRhoUnif_pos hrR hK
      dsimp only [uTanGBound]
      positivity
  | 1 => by
      have hr := uRhoUnif_pos hrR hK
      have hB := uInvDPhiBound_nonneg (j := j) hβ₀ hβ₁ hrR hK
      dsimp only [uTanGBound]
      positivity
  | n + 2 => by
      have hr := uRhoUnif_pos hrR hK
      have hB := uInvDPhiBound_nonneg (j := j) hβ₀ hβ₁ hrR hK
      have hBm := uTanGBound_nonneg j hβ₀ hβ₁ hrR hK (n + 1)
      have hCond : 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ uTanGBound j β r_mid R K (n + 1) := ⟨hβ₀, hβ₁, hBm⟩
      dsimp only [uTanGBound]
      rw [dite_eq_left hCond]
      have hC := (holderData_comp (E := Transverse) (V := Transverse) (n + 1) β
        (uTanGBound j β r_mid R K (n + 1)) hCond.1 hCond.2.1 hCond.2.2).choose_spec.1
      positivity

private lemma uTanG₀_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    ∀ m ≤ j,
      HolderData (ball (0 : Transverse) (uRhoUnif r_mid R K / 3))
        (uTanG₀ χ hj hrR hw₀_in hw₀_le) m β (uTanGBound j β r_mid R K m) ∧
      (LittleTop χ.jets β →
        LittleData (ball (0 : Transverse) (uRhoUnif r_mid R K / 3))
          (uTanG₀ χ hj hrR hw₀_in hw₀_le) m β) := by
  have hK : 0 ≤ K := holderBudget_nonneg χ.budget
  let ρ := uRhoUnif r_mid R K
  have hρ := uRhoUnif_pos hrR hK
  let r_tan := ρ / 3
  let r_g := (2 / 3 : ℝ) * ρ
  let U_tan := ball (0 : Transverse) r_tan
  let U_g := ball (0 : Transverse) r_g
  have hr_tan : 0 < r_tan := by dsimp only [r_tan]; positivity
  have hSubHalf : ∀ z' ∈ closure U_tan, z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    rw [mem_closedBall, dist_zero_right] at hzC ⊢
    dsimp only [r_tan] at hzC
    linarith
  have hMapsG : ∀ z' ∈ closure U_tan, uTanG₀ χ hj hrR hw₀_in hw₀_le z' ∈ U_g := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    have hzNorm : ‖z'‖ ≤ r_tan := by simpa [mem_closedBall, dist_zero_right] using hzC
    have hNorm := (uTanG₀_norm_le χ hj hrR hw₀_in hw₀_le (hSubHalf z' hz')).trans
      (mul_le_mul_of_nonneg_left hzNorm (by norm_num))
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r_tan, r_g] at hNorm ⊢
    linarith
  have hContG : ContinuousOn (uTanG₀ χ hj hrR hw₀_in hw₀_le) (closure U_tan) := by
    rw [Metric.continuousOn_iff]
    intro z' hz' ε hε
    refine ⟨ε / 2, by positivity, fun y hy hDist => ?_⟩
    rw [dist_eq_norm] at hDist ⊢
    exact (uTanG₀_lip χ hj hrR hw₀_in hw₀_le (hSubHalf y hy) (hSubHalf z' hz')).trans_lt (by linarith)
  have hDerivG : ∀ z' ∈ U_tan,
      HasFDerivWithinAt (uTanG₀ χ hj hrR hw₀_in hw₀_le)
        (uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')) U_tan z' := by
    intro z' hz'
    have hzHalf : z' ∈ ball (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [U_tan, Metric.mem_ball, dist_zero_right] using hz'
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    exact (uTanG₀_hasFDerivAt χ hj hrR hw₀_in hw₀_le hzHalf).hasFDerivWithinAt
  have hBdG : ∀ z' ∈ closure U_tan, ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ ≤ (4 / 3 : ℝ) * r_tan := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    have hzNorm : ‖z'‖ ≤ r_tan := by simpa [mem_closedBall, dist_zero_right] using hzC
    exact (uTanG₀_norm_le χ hj hrR hw₀_in hw₀_le (hSubHalf z' hz')).trans
      (mul_le_mul_of_nonneg_left hzNorm (by norm_num))
  let B_inv := uInvDPhiBound j β r_mid R K
  have hBinv0 : 0 ≤ B_inv := uInvDPhiBound_nonneg hβ₀ hβ₁.le hrR hK
  obtain ⟨hInvH, hInvL⟩ := uTanInvDPhi₀_data χ hj hβ₀ hβ₁ hrR hw₀_in hw₀_le
  have hF'_0 :
      HolderData U_tan (fun z' => uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')) 0 β
        ((4 / 3 : ℝ) + (B_inv * (4 / 3 : ℝ)) * (2 * r_tan) ^ (1 - β)) ∧
      (LittleTop χ.jets β →
        LittleData U_tan (fun z' => uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')) 0 β) := by
    obtain ⟨J_inv, hJ_inv⟩ := hInvH
    have hInvLip : ∀ h₁ ∈ U_g, ∀ h₂ ∈ U_g,
        ‖uTanInvDPhi₀ χ w₀ h₁ - uTanInvDPhi₀ χ w₀ h₂‖ ≤ B_inv * dist h₁ h₂ := by
      intro h₁ hh₁ h₂ hh₂
      rw [← J_inv.value_eq hh₁, ← J_inv.value_eq hh₂]
      exact norm_value_sub_le_lipschitz_of_convex (convex_ball (0 : Transverse) r_g) J_inv hJ_inv
        (by omega : 1 ≤ j - 1) (subset_closure hh₁) (subset_closure hh₂)
    have hF'Lip : ∀ z₁ ∈ closure U_tan, ∀ z₂ ∈ closure U_tan,
        ‖uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z₁) -
            uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z₂)‖ ≤
          (B_inv * (4 / 3)) * dist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      calc
        ‖uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z₁) -
            uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z₂)‖
          ≤ B_inv * dist (uTanG₀ χ hj hrR hw₀_in hw₀_le z₁) (uTanG₀ χ hj hrR hw₀_in hw₀_le z₂) :=
            hInvLip _ (hMapsG z₁ hz₁) _ (hMapsG z₂ hz₂)
        _ ≤ B_inv * ((4 / 3 : ℝ) * dist z₁ z₂) := by
            rw [dist_eq_norm, dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (uTanG₀_lip χ hj hrR hw₀_in hw₀_le (hSubHalf z₁ hz₁) (hSubHalf z₂ hz₂)) hBinv0
        _ = (B_inv * (4 / 3)) * dist z₁ z₂ := by ring
    have hF'Cont : ContinuousOn (fun z' => uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z'))
        (closure U_tan) := by
      rw [Metric.continuousOn_iff]
      intro z' hz' ε hε
      refine ⟨ε / (B_inv * (4 / 3) + 1), by positivity, fun y hy hDist => ?_⟩
      rw [dist_eq_norm]
      by_cases hBz : B_inv * (4 / 3) = 0
      · have h0 := hF'Lip y hy z' hz'
        rw [hBz, zero_mul] at h0
        exact h0.trans_lt hε
      · have hPos : 0 < B_inv * (4 / 3) := lt_of_le_of_ne (by positivity) (Ne.symm hBz)
        calc
          ‖uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le y) -
              uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')‖
            ≤ (B_inv * (4 / 3)) * dist y z' := hF'Lip y hy z' hz'
          _ < (B_inv * (4 / 3)) * (ε / (B_inv * (4 / 3) + 1)) := mul_lt_mul_of_pos_left hDist hPos
          _ ≤ ε := by
              have h1 : B_inv * (4 / 3) / (B_inv * (4 / 3) + 1) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by linarith)
              calc
                (B_inv * (4 / 3)) * (ε / (B_inv * (4 / 3) + 1))
                  = (B_inv * (4 / 3) / (B_inv * (4 / 3) + 1)) * ε := by ring
                _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
                _ = ε := one_mul ε
    have hF'Bd : ∀ z' ∈ closure U_tan,
        ‖uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')‖ ≤ 4 / 3 := by
      intro z' hz'
      have hgU := hMapsG z' hz'
      have hgN : ‖uTanG₀ χ hj hrR hw₀_in hw₀_le z'‖ < r_g := by
        simpa [U_g, Metric.mem_ball, dist_zero_right] using hgU
      have hgC : uTanG₀ χ hj hrR hw₀_in hw₀_le z' ∈ closedBall (0 : Transverse) ρ := by
        rw [mem_closedBall, dist_zero_right]
        dsimp only [r_g] at hgN
        linarith
      exact norm_uTanInvDPhi₀_le χ hj hrR hw₀_in hw₀_le hgC
    have hDiam : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan, dist x y ≤ 2 * r_tan := by
      intro x hx y hy
      have hxC : ‖x‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
      have hyC : ‖y‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
      calc
        dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * r_tan := by linarith
    refine ⟨⟨closedPatchJetsZero isOpen_ball hF'Cont (fun _ _ => rfl),
        holderBudget_zero_of_lipschitz isOpen_ball hF'Cont (fun _ _ => rfl)
          hβ₀ hβ₁.le (by norm_num) (by positivity) (by positivity) hF'Bd hDiam hF'Lip⟩,
      fun _ => ⟨closedPatchJetsZero isOpen_ball hF'Cont (fun _ _ => rfl),
        littleTop_zero_of_lipschitz isOpen_ball hF'Cont (fun _ _ => rfl) hβ₁ (by positivity) hF'Lip⟩⟩
  intro m
  induction m with
  | zero =>
    intro _
    have hLipG : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan,
        ‖uTanG₀ χ hj hrR hw₀_in hw₀_le x - uTanG₀ χ hj hrR hw₀_in hw₀_le y‖ ≤ (4 / 3 : ℝ) * dist x y := by
      intro x hx y hy
      rw [dist_eq_norm]
      exact uTanG₀_lip χ hj hrR hw₀_in hw₀_le (hSubHalf x hx) (hSubHalf y hy)
    have hDiam : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan, dist x y ≤ 2 * r_tan := by
      intro x hx y hy
      have hxC : ‖x‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
      have hyC : ‖y‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
      calc
        dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * r_tan := by linarith
    refine ⟨⟨closedPatchJetsZero isOpen_ball hContG (fun _ _ => rfl),
        holderBudget_zero_of_lipschitz isOpen_ball hContG (fun _ _ => rfl)
          hβ₀ hβ₁.le (by positivity) (by norm_num) (by positivity) hBdG hDiam hLipG⟩,
      fun _ => ⟨closedPatchJetsZero isOpen_ball hContG (fun _ _ => rfl),
        littleTop_zero_of_lipschitz isOpen_ball hContG (fun _ _ => rfl) hβ₁ (by norm_num) hLipG⟩⟩
  | succ m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨hH0, hL0⟩ := hF'_0
      have hRes := holderData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (by positivity) hBdG hH0
      refine ⟨hRes, fun hLχ => littleData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (hL0 hLχ)⟩
    · have hmPos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmLe : m ≤ j := by omega
      obtain ⟨hGmH, hGmL⟩ := ih hmLe
      let Bm := uTanGBound j β r_mid R K m
      have hBm0 : 0 ≤ Bm := uTanGBound_nonneg j hβ₀ hβ₁.le hrR hK m
      have hMax : max 1 m = m := max_eq_right hmPos
      have hGmH_max : HolderData U_tan (uTanG₀ χ hj hrR hw₀_in hw₀_le) (max 1 m) β Bm := by
        rwa [hMax]
      have hGmL_max : LittleTop χ.jets β → LittleData U_tan (uTanG₀ χ hj hrR hw₀_in hw₀_le) (max 1 m) β := by
        simpa [hMax] using hGmL
      have hInv_mH : HolderData U_g (uTanInvDPhi₀ χ w₀) m β (4 * B_inv) :=
        Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball (0 : Transverse) r_g)
          (by omega : m ≤ j - 1) hβ₀ hβ₁.le hInvH
      have hInv_mL : LittleTop χ.jets β → LittleData U_g (uTanInvDPhi₀ χ w₀) m β := fun hLχ => by
        obtain ⟨J_ib, hJ_ib⟩ := hInvH
        obtain ⟨J_il, hJ_il⟩ := hInvL hLχ
        have hLil := littleTop_congr J_il J_ib (fun _ _ => rfl) hJ_il
        exact ⟨closedPatchJetsOfLe J_ib (by omega : m ≤ j - 1),
          littleTop_of_le_convex (convex_ball (0 : Transverse) r_g) J_ib hβ₀ hβ₁ hJ_ib hLil
            (by omega : m ≤ j - 1)⟩
      let C_cmp := (holderData_comp (E := Transverse) (V := Transverse) m β Bm hβ₀ hβ₁.le hBm0).choose
      have hMapU : MapsTo (uTanG₀ χ hj hrR hw₀_in hw₀_le) U_tan U_g := fun z' hz' =>
        hMapsG z' (subset_closure hz')
      have hF'H : HolderData U_tan (fun z' => uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z'))
          m β (C_cmp * (4 * B_inv)) :=
        (holderData_comp (E := Transverse) (V := Transverse) m β Bm hβ₀ hβ₁.le hBm0).choose_spec.2
          (convex_ball (0 : Transverse) r_tan) hMapU hGmH_max hInv_mH
      have hF'L : LittleTop χ.jets β →
          LittleData U_tan (fun z' => uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')) m β :=
        fun hLχ => littleData_comp m (convex_ball (0 : Transverse) r_tan) hMapU hβ₀ hβ₁
          hGmH_max hInv_mH (hGmL_max hLχ) (hInv_mL hLχ)
      have hRes := holderData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (by positivity) hBdG hF'H
      have hGoalEq : (4 / 3 : ℝ) * r_tan + C_cmp * (4 * B_inv) =
          uTanGBound j β r_mid R K (m + 1) := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hCond : 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ uTanGBound j β r_mid R K (n + 1) :=
          ⟨hβ₀, hβ₁.le, uTanGBound_nonneg j hβ₀ hβ₁.le hrR hK (n + 1)⟩
        change (4 / 3 : ℝ) * r_tan + C_cmp * (4 * B_inv) = uTanGBound j β r_mid R K (n + 2)
        unfold uTanGBound
        dsimp only
        rw [dite_eq_left hCond]
      rw [hGoalEq] at hRes
      exact ⟨hRes, fun hLχ => littleData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (hF'L hLχ)⟩

private def uTanA₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    (z' : Transverse) : ℝ :=
  uTanPsi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le z')

private lemma uTanA₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    uTanA₀ χ hj hrR hw₀_in hw₀_le 0 = 0 := by
  dsimp only [uTanA₀]
  rw [uTanG₀_zero χ hj hrR hw₀_in hw₀_le, uTanPsi₀_zero]

private lemma uTanA₀_fderiv_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ} (hrR : r_mid < R)
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid) :
    fderiv ℝ (uTanA₀ χ hj hrR hw₀_in hw₀_le) 0 = 0 := by
  have hPsi0 : HasFDerivAt (uTanPsi₀ χ w₀) (0 : Transverse →L[ℝ] ℝ) 0 := by
    have hW0 : w₀ + (0 : Transverse) ∈ ball (0 : Transverse) R := by simpa using hw₀_in
    have hDeriv := uTanPsi₀_hasFDerivAt χ (by omega) hW0
    rw [add_zero] at hDeriv
    refine hDeriv.congr_fderiv ?_
    ext dh
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, toFlatPlaneCLM_apply, zero_apply]
    change ⟪basis3 2, uTanR₀ χ w₀ (toFlatPlane dh (fderiv ℝ χ.a w₀ dh))⟫_ℝ = 0
    have hB : ∀ v : Cartesian, ⟪basis3 2, v⟫_ℝ = v 2 := fun v => by simp [basis3, PiLp.inner_apply]
    rw [hB]
    exact uTanR₀_tangent_coord2 χ w₀ dh
  have hPsiG : HasFDerivAt (uTanPsi₀ χ w₀) (0 : Transverse →L[ℝ] ℝ)
      (uTanG₀ χ hj hrR hw₀_in hw₀_le 0) := by
    rw [uTanG₀_zero χ hj hrR hw₀_in hw₀_le]
    exact hPsi0
  have hG := uTanG₀_hasFDerivAt χ hj hrR hw₀_in hw₀_le
    (Metric.mem_ball_self (by have := uRhoUnif_pos hrR (holderBudget_nonneg χ.budget); positivity))
  have hComp : HasFDerivAt (uTanA₀ χ hj hrR hw₀_in hw₀_le)
      ((0 : Transverse →L[ℝ] ℝ).comp (uTanInvDPhi₀ χ w₀ (uTanG₀ χ hj hrR hw₀_in hw₀_le 0))) 0 :=
    hPsiG.comp 0 hG
  rw [hComp.fderiv]
  exact ContinuousLinearMap.zero_comp _

private def uTanFDef {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) (y : Cartesian) : ℝ :=
  let z₀ := toFlatPlane w₀ (χ.a w₀)
  (z₀ + uTanR₀ χ w₀ y) 2 - χ.a (horizontal (z₀ + uTanR₀ χ w₀ y))

private lemma uTanFDef_slope_lower {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {r_mid : ℝ}
    {w₀ : Transverse} (hw₀_in : w₀ ∈ ball (0 : Transverse) R) (hw₀_le : ‖w₀‖ ≤ r_mid)
    {r_dom : ℝ} (hr₁ : 2 * r_dom ≤ R - r_mid) (hr₂ : 2 * K * r_dom ≤ 1 / 2)
    {z' : Transverse} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hy₁ : ‖toFlatPlane z' t₁‖ < 2 * r_dom) (hy₂ : ‖toFlatPlane z' t₂‖ < 2 * r_dom) :
    (1 / 2 : ℝ) * (t₂ - t₁) ≤ uTanFDef χ w₀ (toFlatPlane z' t₂) - uTanFDef χ w₀ (toFlatPlane z' t₁) := by
  let z₀ := toFlatPlane w₀ (χ.a w₀)
  let c_nu := horizontal (uTanNu₀ χ w₀)
  let rem : ℝ → ℝ := fun t =>
    χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) - t * uTanM₀ χ w₀ c_nu
  have hBall : ∀ t ∈ Set.Icc t₁ t₂, ‖toFlatPlane z' t‖ < 2 * r_dom := by
    intro t ht
    have hAbsT : |t| ≤ max |t₁| |t₂| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]
        exact ht.2.trans ((le_abs_self t₂).trans (le_max_right _ _))
      · rw [abs_of_nonpos ht0]
        exact (neg_le_neg ht.1).trans ((neg_le_abs t₁).trans (le_max_left _ _))
    have hSqLe : ‖toFlatPlane z' t‖ ^ 2 ≤ max (‖toFlatPlane z' t₁‖ ^ 2) (‖toFlatPlane z' t₂‖ ^ 2) := by
      have hNormSq (s : ℝ) : ‖toFlatPlane z' s‖ ^ 2 = z' 0 ^ 2 + z' 1 ^ 2 + s ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [toFlatPlane]
      rw [hNormSq t, hNormSq t₁, hNormSq t₂]
      have htSq : t ^ 2 ≤ max (t₁ ^ 2) (t₂ ^ 2) := by
        rw [← sq_abs t, ← sq_abs t₁, ← sq_abs t₂]
        rcases le_max_iff.mp hAbsT with h | h
        · exact le_max_of_le_left ((sq_le_sq₀ (abs_nonneg t) (abs_nonneg t₁)).mpr h)
        · exact le_max_of_le_right ((sq_le_sq₀ (abs_nonneg t) (abs_nonneg t₂)).mpr h)
      rcases le_max_iff.mp htSq with h | h <;>
        [exact le_max_of_le_left (by linarith); exact le_max_of_le_right (by linarith)]
    have h2rPos : 0 ≤ 2 * r_dom := (norm_nonneg _).trans hy₁.le
    have hSqLt : ‖toFlatPlane z' t‖ ^ 2 < (2 * r_dom) ^ 2 := by
      rcases le_max_iff.mp hSqLe with h | h
      · exact h.trans_lt ((sq_lt_sq₀ (norm_nonneg _) h2rPos).mpr hy₁)
      · exact h.trans_lt ((sq_lt_sq₀ (norm_nonneg _) h2rPos).mpr hy₂)
    exact (sq_lt_sq₀ (norm_nonneg _) h2rPos).mp hSqLt
  have hDiffRem : ∀ t ∈ Set.Icc t₁ t₂,
      HasFDerivWithinAt rem
        ((fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) c_nu - uTanM₀ χ w₀ c_nu) •
          ContinuousLinearMap.id ℝ ℝ)
        (Set.Icc t₁ t₂) t := by
    intro t ht
    have hyBall := hBall t ht
    have hwMem : horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)) ∈ ball (0 : Transverse) R := by
      have hEq : horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)) =
          w₀ + horizontal (uTanR₀ χ w₀ (toFlatPlane z' t)) := by
        ext i; fin_cases i <;> simp [z₀, toFlatPlane, horizontal]
      rw [hEq]
      exact uTan_add_mem_ball χ hw₀_le
        (((norm_horizontal_le_local _).trans_eq ((uTanR₀ χ w₀).norm_map _)).trans_lt
          (hyBall.trans_le hr₁))
    have hDiffA : DifferentiableAt ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) :=
      ((χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
        one_ne_zero _ hwMem).differentiableAt (isOpen_ball.mem_nhds hwMem)
    let L_dir : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight c_nu
    have hLine : HasFDerivAt (fun s : ℝ => horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' s))) L_dir t := by
      have hAff : ∀ s : ℝ, horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' s)) =
          horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' 0)) + s • c_nu := by
        intro s
        have hV : toFlatPlane z' s = toFlatPlane z' 0 + s • basis3 2 := toFlatPlane_eq_add_smul z' s
        rw [hV, map_add (uTanR₀ χ w₀), map_smul (uTanR₀ χ w₀), uTanR₀_basis2]
        ext i; fin_cases i <;> simp [horizontal, c_nu, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hAffFn : (fun s : ℝ => horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' s))) =
          fun s : ℝ => horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' 0)) + L_dir s := by
        ext s i; rw [hAff s]; simp [L_dir]
      rw [hAffFn]
      exact ((hasFDerivAt_const (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' 0))) t).add
        L_dir.hasFDerivAt).congr_fderiv (zero_add L_dir)
    have hComp : HasFDerivAt (fun s : ℝ => χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' s))))
        ((fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)))).comp L_dir) t :=
      hDiffA.hasFDerivAt.comp t hLine
    have hLin : HasFDerivAt (fun s : ℝ => s * uTanM₀ χ w₀ c_nu)
        ((uTanM₀ χ w₀ c_nu) • ContinuousLinearMap.id ℝ ℝ) t :=
      ((hasFDerivAt_id t).const_smul (uTanM₀ χ w₀ c_nu)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    have hSub := (hComp.sub hLin).hasFDerivWithinAt (s := Set.Icc t₁ t₂)
    refine hSub.congr_fderiv ?_
    ext
    simp [L_dir]
  have hBdRem : ∀ t ∈ Set.Icc t₁ t₂,
      ‖((fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) c_nu - uTanM₀ χ w₀ c_nu) •
        ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 / 2 := by
    intro t ht
    have hyBall := hBall t ht
    have hEqW : horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)) =
        w₀ + horizontal (uTanR₀ χ w₀ (toFlatPlane z' t)) := by
      ext i; fin_cases i <;> simp [z₀, toFlatPlane, horizontal]
    have hwMem : horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)) ∈ ball (0 : Transverse) R := by
      rw [hEqW]
      exact uTan_add_mem_ball χ hw₀_le
        (((norm_horizontal_le_local _).trans_eq ((uTanR₀ χ w₀).norm_map _)).trans_lt
          (hyBall.trans_le hr₁))
    have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) R) hj
      χ.jets χ.budget hwMem hw₀_in
    have hDist : dist (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) w₀ ≤ ‖toFlatPlane z' t‖ := by
      rw [hEqW]
      simpa [dist_eq_norm] using (norm_horizontal_le_local _).trans_eq ((uTanR₀ χ w₀).norm_map _)
    have hcNu : ‖c_nu‖ ≤ 1 := (norm_horizontal_le_local _).trans_eq (uTanNu₀_unit χ w₀)
    have hScal : |fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) c_nu - uTanM₀ χ w₀ c_nu| ≤
        1 / 2 := by
      have h1 : |(fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) - uTanM₀ χ w₀) c_nu| ≤
          ‖fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) - uTanM₀ χ w₀‖ * ‖c_nu‖ :=
        (fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) - uTanM₀ χ w₀).le_opNorm c_nu
      have hK := holderBudget_nonneg χ.budget
      have h2r0 : 0 ≤ 2 * r_dom := (norm_nonneg _).trans hy₁.le
      calc
        |fderiv ℝ χ.a (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) c_nu - uTanM₀ χ w₀ c_nu|
          ≤ K * dist (horizontal (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t))) w₀ * ‖c_nu‖ :=
            h1.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg c_nu))
        _ ≤ K * (2 * r_dom) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hDist.trans hyBall.le) hK) hcNu
              (norm_nonneg c_nu) (by positivity)
        _ = 2 * K * r_dom := by ring
        _ ≤ 1 / 2 := hr₂
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    exact hScal
  have hRemMVT : |rem t₂ - rem t₁| ≤ (1 / 2 : ℝ) * (t₂ - t₁) := by
    have hM := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hDiffRem hBdRem
      (Set.left_mem_Icc.mpr ht₁₂) (Set.right_mem_Icc.mpr ht₁₂)
    simpa [Real.norm_eq_abs, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] using hM
  have hDecomp (t : ℝ) : uTanFDef χ w₀ (toFlatPlane z' t) =
      (z₀ + uTanR₀ χ w₀ (toFlatPlane z' 0)) 2 + t * Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) - rem t := by
    have hV : toFlatPlane z' t = toFlatPlane z' 0 + t • basis3 2 := toFlatPlane_eq_add_smul z' t
    dsimp only [uTanFDef, rem]
    have hSlope := uTanNu₀_slope χ w₀
    have hCoord : (z₀ + uTanR₀ χ w₀ (toFlatPlane z' t)) 2 =
        (z₀ + uTanR₀ χ w₀ (toFlatPlane z' 0)) 2 + t * (uTanNu₀ χ w₀) 2 := by
      rw [hV, map_add (uTanR₀ χ w₀), map_smul (uTanR₀ χ w₀), uTanR₀_basis2]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hCoord, ← hSlope]
    ring
  rw [hDecomp t₂, hDecomp t₁]
  have hSqrtGe : 1 ≤ Real.sqrt (1 + ‖uTanM₀ χ w₀‖ ^ 2) := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    conv_lhs => rw [this]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖uTanM₀ χ w₀‖])
  have hRemLe : rem t₂ - rem t₁ ≤ (1 / 2 : ℝ) * (t₂ - t₁) := (le_abs_self _).trans hRemMVT
  nlinarith

/-- Uniform rotated tangent-graph constructor with radii and Hölder bounds depending
only on `(j, β, r_mid, R, K)` whenever `χ.graphPoint w₀ ∈ closedBall c r_mid`. -/
lemma exists_uniform_tangentGraph {j : ℕ} (hj : 2 ≤ j) {β K r_mid R : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hR_pos : 0 < R) (hrR : r_mid < R) (hK : 0 ≤ K) :
    ∃ (r_tan_unif r_dom_unif K_tan_unif B_wall_unif : ℝ),
      0 < r_tan_unif ∧ 0 < r_dom_unif ∧ r_dom_unif ≤ r_tan_unif ∧
      0 ≤ K_tan_unif ∧ 0 ≤ B_wall_unif ∧
      ∀ {U : Set Cartesian} {c : Cartesian} (χ : BoundaryChart U c R j β K)
        {w₀ : Transverse}, w₀ ∈ χ.wallPatch →
        χ.graphPoint w₀ ∈ closedBall c r_mid →
        ∃ T : TangentGraph χ w₀,
          T.r_tan = r_tan_unif ∧
          T.r_dom = r_dom_unif ∧
          T.K_tan = K_tan_unif ∧
          HolderData (ball (0 : Transverse) T.r_tan) T.wallMap j β B_wall_unif := by
  let ρ := uRhoUnif r_mid R K
  have hρ : 0 < ρ := uRhoUnif_pos hrR hK
  let r_tan := ρ / 3
  have hr_tan : 0 < r_tan := by dsimp only [r_tan]; positivity
  let B_g := uTanGBound j β r_mid R K j
  have hBg0 : 0 ≤ B_g := uTanGBound_nonneg j hβ₀ hβ₁.le hrR hK j
  let B_psi := uPhiPsiBound r_mid R K
  have hBpsi0 : 0 ≤ B_psi := uPhiPsiBound_nonneg hrR hK
  let hCmpAll := holderData_comp (E := Transverse) (V := Transverse) j β B_g hβ₀ hβ₁.le hBg0
  let C_cmp := hCmpAll.choose
  have hCcmp0 : 0 ≤ C_cmp := hCmpAll.choose_spec.1
  let K_tan := C_cmp * B_psi
  have hKtan0 : 0 ≤ K_tan := mul_nonneg hCcmp0 hBpsi0
  let r_dom := min (r_tan / 2) (min ((R - r_mid) / 4)
    (min (1 / (4 * (K + 1))) (1 / (2 * (K_tan + 1)))))
  have hr_dom : 0 < r_dom := by
    have hGap : 0 < R - r_mid := sub_pos.mpr hrR
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr_dom_tan : r_dom ≤ r_tan := (min_le_left _ _).trans (by linarith)
  have hr_dom_gap : 2 * r_dom ≤ R - r_mid := by
    have : r_dom ≤ (R - r_mid) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr_dom_K : 2 * K * r_dom ≤ 1 / 2 := by
    have h1 : r_dom ≤ 1 / (4 * (K + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      2 * K * r_dom ≤ 2 * K * (1 / (4 * (K + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K / (K + 1)) * (1 / 2) := by field_simp; ring
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hr_dom_Ktan : K_tan * r_dom ≤ 1 / 2 := by
    have h1 : r_dom ≤ 1 / (2 * (K_tan + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      K_tan * r_dom ≤ K_tan * (1 / (2 * (K_tan + 1))) := mul_le_mul_of_nonneg_left h1 hKtan0
      _ = (K_tan / (K_tan + 1)) * (1 / 2) := by field_simp
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  let B_wall := R + B_g
  have hBwall0 : 0 ≤ B_wall := by positivity
  refine ⟨r_tan, r_dom, K_tan, B_wall, hr_tan, hr_dom, hr_dom_tan, hKtan0, hBwall0, ?_⟩
  intro U c χ w₀ hw₀ hw₀_mid
  have hP0C_le : ‖χ.graphPoint w₀ - c‖ ≤ r_mid := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw₀_mid
  have hw₀_le : ‖w₀‖ ≤ r_mid := (norm_w₀_le_graphPoint_sub χ w₀).trans hP0C_le
  have hGData := uTanG₀_data χ hj hβ₀ hβ₁ hrR hw₀.1 hw₀_le j le_rfl
  have hGH : HolderData (ball (0 : Transverse) r_tan) (uTanG₀ χ hj hrR hw₀.1 hw₀_le) j β B_g :=
    hGData.1
  have hGL := hGData.2
  have hPP := uTanPhiPsi_data χ hj hβ₀ hβ₁ hrR hw₀.1 hw₀_le
  have hPsiH : HolderData (ball (0 : Transverse) ((2 / 3 : ℝ) * ρ)) (uTanPsi₀ χ w₀) j β B_psi :=
    hPP.2.2.1
  have hPsiL := hPP.2.2.2
  have hMax : max 1 j = j := max_eq_right (by omega)
  have hGH_max : HolderData (ball (0 : Transverse) r_tan)
      (uTanG₀ χ hj hrR hw₀.1 hw₀_le) (max 1 j) β B_g := by
    rwa [hMax]
  have hGL_max : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_tan) (uTanG₀ χ hj hrR hw₀.1 hw₀_le) (max 1 j) β := by
    simpa [hMax] using hGL
  have hMapsU : MapsTo (uTanG₀ χ hj hrR hw₀.1 hw₀_le)
      (ball (0 : Transverse) r_tan) (ball (0 : Transverse) ((2 / 3 : ℝ) * ρ)) := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz'
      rw [mem_closedBall, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    have hNorm := (uTanG₀_norm_le χ hj hrR hw₀.1 hw₀_le hzC).trans_lt
      (mul_lt_mul_of_pos_left (by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz' : ‖z'‖ < r_tan)
        (by norm_num))
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r_tan] at hNorm ⊢
    linarith
  have hAH : HolderData (ball (0 : Transverse) r_tan) (uTanA₀ χ hj hrR hw₀.1 hw₀_le) j β K_tan :=
    hCmpAll.choose_spec.2 (convex_ball (0 : Transverse) r_tan) hMapsU hGH_max hPsiH
  have hAL : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_tan) (uTanA₀ χ hj hrR hw₀.1 hw₀_le) j β := fun hLχ =>
    littleData_comp j (convex_ball (0 : Transverse) r_tan) hMapsU hβ₀ hβ₁ hGH_max hPsiH
      (hGL_max hLχ) (hPsiL hLχ)
  let J_a := Classical.choose hAH
  have hBudget_a : HolderBudget J_a β K_tan := Classical.choose_spec hAH
  have hLittle_a : LittleTop χ.jets β → LittleTop J_a β := fun hLχ => by
    let hL := hAL hLχ
    exact littleTop_congr (Classical.choose hL) J_a (fun _ _ => rfl) (Classical.choose_spec hL)
  let e_rot : Cartesian ≃ₗᵢ[ℝ] Cartesian := χ.e.trans (uTanR₀ χ w₀)
  let p₀ : Cartesian := χ.graphPoint w₀
  let a_tan : Transverse → ℝ := uTanA₀ χ hj hrR hw₀.1 hw₀_le
  let g_fun : Transverse → Transverse := uTanG₀ χ hj hrR hw₀.1 hw₀_le
  let wallMap : Transverse → Transverse := fun z' => w₀ + g_fun z'
  have ha_lip_bound : ∀ z' ∈ ball (0 : Transverse) r_dom,
      |a_tan z'| ≤ (1 / 2 : ℝ) * ‖z'‖ := by
    intro z' hz'
    have hDiffOn : ∀ u ∈ ball (0 : Transverse) r_dom,
        HasFDerivWithinAt a_tan (fderiv ℝ a_tan u) (ball (0 : Transverse) r_dom) u := by
      intro u hu
      have huTan : u ∈ ball (0 : Transverse) r_tan := ball_subset_ball hr_dom_tan hu
      have hC1 : ContDiffOn ℝ (1 : ℕ) a_tan (ball (0 : Transverse) r_tan) :=
        J_a.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))
      exact ((hC1.differentiableOn one_ne_zero u huTan).differentiableAt
        (isOpen_ball.mem_nhds huTan)).hasFDerivAt.hasFDerivWithinAt
    have hNormOn : ∀ u ∈ ball (0 : Transverse) r_dom, ‖fderiv ℝ a_tan u‖ ≤ 1 / 2 := by
      intro u hu
      have huTan : u ∈ ball (0 : Transverse) r_tan := ball_subset_ball hr_dom_tan hu
      have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) r_tan) hj
        J_a hBudget_a huTan (Metric.mem_ball_self hr_tan)
      rw [uTanA₀_fderiv_zero χ hj hrR hw₀.1 hw₀_le, sub_zero, dist_zero_right] at hLip
      have huNorm : ‖u‖ ≤ r_dom :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < r_dom).le
      exact hLip.trans ((mul_le_mul_of_nonneg_left huNorm hKtan0).trans hr_dom_Ktan)
    have hMVT := (convex_ball (0 : Transverse) r_dom).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDiffOn hNormOn (Metric.mem_ball_self hr_dom) hz'
    simpa [a_tan, uTanA₀_zero χ hj hrR hw₀.1 hw₀_le, Real.norm_eq_abs, dist_zero_right] using hMVT
  have hDom_ball_sub : ball p₀ r_dom ⊆ ball c R := by
    intro x hx
    have hxN : ‖x - p₀‖ < r_dom := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖x - c‖ = ‖(x - p₀) + (p₀ - c)‖ := by congr 1; abel
      _ ≤ ‖x - p₀‖ + ‖p₀ - c‖ := norm_add_le _ _
      _ < r_dom + r_mid := add_lt_add_of_lt_of_le hxN hP0C_le
      _ ≤ R := by linarith
  have hToFlatPlane_tan : ∀ z' ∈ ball (0 : Transverse) r_tan,
      toFlatPlane z' (a_tan z') =
        uTanR₀ χ w₀ (toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀)) := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz'
      rw [mem_closedBall, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    have hPhi := uTanG₀_phi_eq χ hj hrR hw₀.1 hw₀_le hzC
    ext i
    fin_cases i
    · exact (congrArg (fun u : Transverse => u 0) hPhi).symm
    · exact (congrArg (fun u : Transverse => u 1) hPhi).symm
    · rfl
  have hWallGraphEq : ∀ z' ∈ ball (0 : Transverse) r_tan,
      χ.graphPoint (wallMap z') = p₀ + e_rot.symm (toFlatPlane z' (a_tan z')) := by
    intro z' hz'
    have hInvol : ∀ v : Cartesian, uTanR₀ χ w₀ (uTanR₀ χ w₀ v) = v := fun v => by
      simpa [uTanR₀_symm_eq] using (uTanR₀ χ w₀).symm_apply_apply v
    have hRot : e_rot.symm (toFlatPlane z' (a_tan z')) =
        χ.e.symm (toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀)) := by
      change χ.e.symm ((uTanR₀ χ w₀).symm (toFlatPlane z' (a_tan z'))) = _
      rw [hToFlatPlane_tan z' hz', uTanR₀_symm_eq, hInvol]
    rw [hRot]
    have hAdd : toFlatPlane w₀ (χ.a w₀) +
        toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀) =
        toFlatPlane (w₀ + g_fun z') (χ.a (w₀ + g_fun z')) := by
      ext i; fin_cases i <;> simp [toFlatPlane]
    have hGp : ∀ w : Transverse, χ.graphPoint w = c + χ.e.symm (toFlatPlane w (χ.a w)) :=
      fun _ => rfl
    dsimp only [p₀, wallMap]
    rw [hGp (w₀ + g_fun z'), hGp w₀, add_assoc, ← map_add χ.e.symm, hAdd]
  have hDomain_eq : ∀ x ∈ ball p₀ r_dom,
      x ∈ U ↔ a_tan (horizontal (e_rot (x - p₀))) < (e_rot (x - p₀)) 2 := by
    intro x hx
    have hxBall : x ∈ ball c R := hDom_ball_sub hx
    have hxU_dom : x ∈ U ↔ χ.a (horizontal (χ.e (x - c))) < (χ.e (x - c)) 2 := by
      have h1 : x ∈ U ↔ x ∈ U ∩ ball c R := ⟨fun h => ⟨h, hxBall⟩, And.left⟩
      rw [h1, χ.domain]
      exact ⟨And.right, fun h => ⟨hxBall, h⟩⟩
    rw [hxU_dom]
    let y : Cartesian := e_rot (x - p₀)
    let z' : Transverse := horizontal y
    let t : ℝ := y 2
    have hyEq : y = toFlatPlane z' t := eq_toFlatPlane_horizontal y
    have hyN : ‖y‖ < r_dom := by
      have hxN : ‖x - p₀‖ < r_dom := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      dsimp only [y]
      rw [e_rot.norm_map]
      exact hxN
    have hz'Dom : z' ∈ ball (0 : Transverse) r_dom := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_horizontal_le_local y).trans_lt hyN
    have hz'Tan : z' ∈ ball (0 : Transverse) r_tan := ball_subset_ball hr_dom_tan hz'Dom
    have hALip := ha_lip_bound z' hz'Dom
    have hy2 : ‖toFlatPlane z' t‖ < 2 * r_dom := by
      rw [← hyEq]
      linarith
    have ha2 : ‖toFlatPlane z' (a_tan z')‖ < 2 * r_dom := by
      have hSq : ‖toFlatPlane z' (a_tan z')‖ ^ 2 < (2 * r_dom) ^ 2 := by
        have hNormSq : ‖toFlatPlane z' (a_tan z')‖ ^ 2 = ‖z'‖ ^ 2 + (a_tan z') ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_two]
          simp [toFlatPlane]
        have hzN : ‖z'‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hz'Dom
        have hASq : (a_tan z') ^ 2 ≤ ((1 / 2 : ℝ) * ‖z'‖) ^ 2 := by
          rw [← sq_abs (a_tan z')]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hALip
        rw [hNormSq]
        nlinarith [norm_nonneg z']
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hSq
    have hF_zero : uTanFDef χ w₀ (toFlatPlane z' (a_tan z')) = 0 := by
      rw [hToFlatPlane_tan z' hz'Tan]
      have hInv : uTanR₀ χ w₀ (uTanR₀ χ w₀ (toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀))) =
          toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀) := by
        simpa [uTanR₀_symm_eq] using
          (uTanR₀ χ w₀).apply_symm_apply (toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀))
      have hZ0 : toFlatPlane w₀ (χ.a w₀) + toFlatPlane (g_fun z') (χ.a (w₀ + g_fun z') - χ.a w₀) =
          toFlatPlane (w₀ + g_fun z') (χ.a (w₀ + g_fun z')) := by
        ext i; fin_cases i <;> simp [toFlatPlane]
      dsimp only [uTanFDef]
      rw [hInv, hZ0]
      have hHor : horizontal (toFlatPlane (w₀ + g_fun z') (χ.a (w₀ + g_fun z'))) = w₀ + g_fun z' := by
        ext i; fin_cases i <;> rfl
      rw [hHor]
      change χ.a (w₀ + g_fun z') - χ.a (w₀ + g_fun z') = 0
      ring
    have hF_t : uTanFDef χ w₀ (toFlatPlane z' t) =
        (χ.e (x - c)) 2 - χ.a (horizontal (χ.e (x - c))) := by
      have hRotY : uTanR₀ χ w₀ (toFlatPlane z' t) = χ.e (x - p₀) := by
        rw [← hyEq]
        dsimp only [y, e_rot]
        simpa [uTanR₀_symm_eq] using (uTanR₀ χ w₀).symm_apply_apply (χ.e (x - p₀))
      have hP0e : toFlatPlane w₀ (χ.a w₀) = χ.e (p₀ - c) := by
        dsimp only [p₀, BoundaryChart.graphPoint]
        rw [add_sub_cancel_left, χ.e.apply_symm_apply]
        ext i; fin_cases i <;> rfl
      have hXc : toFlatPlane w₀ (χ.a w₀) + uTanR₀ χ w₀ (toFlatPlane z' t) = χ.e (x - c) := by
        rw [hRotY, hP0e, ← map_add χ.e]
        congr 1; abel
      dsimp only [uTanFDef]
      rw [hXc]
    change χ.a (horizontal (χ.e (x - c))) < (χ.e (x - c)) 2 ↔ a_tan z' < t
    constructor
    · intro hLt
      have hFpos : 0 < uTanFDef χ w₀ (toFlatPlane z' t) := by linarith
      by_contra hLe
      have hFsl := uTanFDef_slope_lower χ hj hw₀.1 hw₀_le hr_dom_gap hr_dom_K
        (not_lt.mp hLe) hy2 ha2
      linarith
    · intro hLt
      have hFsl := uTanFDef_slope_lower χ hj hw₀.1 hw₀_le hr_dom_gap hr_dom_K
        hLt.le ha2 hy2
      linarith
  have hWConstH : HolderData (ball (0 : Transverse) r_tan) (fun _ : Transverse => w₀) j β R :=
    holderData_mono
      ⟨closedPatchJetsConst isOpen_ball w₀ j, holderBudget_closedPatchJetsConst isOpen_ball w₀ j⟩
      (by
        have hW0N : ‖w₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw₀.1
        linarith)
  have hWConstL : LittleData (ball (0 : Transverse) r_tan) (fun _ : Transverse => w₀) j β :=
    ⟨closedPatchJetsConst isOpen_ball w₀ j, littleTop_closedPatchJetsConst isOpen_ball w₀ j⟩
  have hWallHolder : HolderData (ball (0 : Transverse) r_tan) wallMap j β B_wall :=
    Lemma05CurvedFlattening.holderData_add hWConstH hGH
  have hWallLittle : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_tan) wallMap j β :=
    fun hLχ => littleData_add hWConstL (hGL hLχ)
  have hWallContDiffOn : ContDiffOn ℝ (↑j) wallMap (ball (0 : Transverse) r_tan) :=
    hWallHolder.choose.contDiffOn
  have hWallMapsPatch : ∀ z' ∈ ball (0 : Transverse) r_tan,
      χ.graphPoint (wallMap z') ∈ ball p₀ r_dom → wallMap z' ∈ χ.wallPatch := by
    intro z' hz' hpMem
    refine ⟨?_, hDom_ball_sub hpMem⟩
    have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz'
      rw [mem_closedBall, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    have hgN : ‖g_fun z'‖ < R - r_mid := by
      have hzN : ‖z'‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz'
      have h1 := uTanG₀_norm_le χ hj hrR hw₀.1 hw₀_le hzC
      have hRhoLt := uRhoUnif_lt_gap hrR (K := K)
      dsimp only [r_tan] at hzN
      linarith
    exact uTan_add_mem_ball χ hw₀_le hgN
  have hWallInjOn : InjOn wallMap (ball (0 : Transverse) r_tan) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz₁C : z₁ ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hN : ‖z₁‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz₁
      rw [mem_closedBall, dist_zero_right]; dsimp only [r_tan] at hN; linarith
    have hz₂C : z₂ ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hN : ‖z₂‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz₂
      rw [mem_closedBall, dist_zero_right]; dsimp only [r_tan] at hN; linarith
    have hgEq : g_fun z₁ = g_fun z₂ := by simpa [wallMap] using hEq
    dsimp only [g_fun] at hgEq
    rw [← uTanG₀_phi_eq χ hj hrR hw₀.1 hw₀_le hz₁C,
      ← uTanG₀_phi_eq χ hj hrR hw₀.1 hw₀_le hz₂C, hgEq]
  have hWallPreimageBall : ∀ w ∈ χ.wallPatch,
      χ.graphPoint w ∈ ball p₀ r_dom → ∃ z' ∈ ball (0 : Transverse) r_dom, wallMap z' = w := by
    intro w _ hwMem
    let h := w - w₀
    have hwEq : w = w₀ + h := by dsimp only [h]; abel
    have hDiffE : χ.e (χ.graphPoint w - p₀) = toFlatPlane h (χ.a w - χ.a w₀) := by
      dsimp only [p₀, BoundaryChart.graphPoint]
      have hSub : c + χ.e.symm !₂[w 0, w 1, χ.a w] - (c + χ.e.symm !₂[w₀ 0, w₀ 1, χ.a w₀]) =
          χ.e.symm (!₂[w 0, w 1, χ.a w] - !₂[w₀ 0, w₀ 1, χ.a w₀]) := by
        rw [add_sub_add_left_eq_sub, ← map_sub χ.e.symm]
      rw [hSub, χ.e.apply_symm_apply]
      ext i; fin_cases i <;> simp [toFlatPlane, h]
    have hDistDom : ‖toFlatPlane h (χ.a w - χ.a w₀)‖ < r_dom := by
      have hwN : ‖χ.graphPoint w - p₀‖ < r_dom := by
        simpa [Metric.mem_ball, dist_eq_norm] using hwMem
      rwa [← χ.e.norm_map, hDiffE] at hwN
    have hhNorm : ‖h‖ < r_dom := by
      have hSq : ‖h‖ ^ 2 ≤ ‖toFlatPlane h (χ.a w - χ.a w₀)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        simp [toFlatPlane]
        nlinarith [sq_nonneg (χ.a w - χ.a w₀)]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq).trans_lt hDistDom
    let z' : Transverse := uTanPhi₀ χ w₀ h
    have hz'Dom : z' ∈ ball (0 : Transverse) r_dom := by
      rw [Metric.mem_ball, dist_zero_right]
      have hPhiEq : z' = horizontal (uTanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀))) := rfl
      rw [hPhiEq, ← hwEq]
      exact (norm_horizontal_le_local _).trans_lt
        (by rwa [(uTanR₀ χ w₀).norm_map])
    have hz'Half : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hz'Dom
      rw [mem_closedBall, dist_zero_right]; dsimp only [r_tan] at hr_dom_tan; linarith
    have hhRho : h ∈ closedBall (0 : Transverse) ρ := by
      rw [mem_closedBall, dist_zero_right]; dsimp only [r_tan] at hr_dom_tan; linarith
    have hgFix : h = g_fun z' :=
      uTanG₀_fixed_unique χ hj hrR hw₀.1 hw₀_le hz'Half hhRho rfl
    refine ⟨z', hz'Dom, ?_⟩
    dsimp only [wallMap]
    rw [← hgFix]
    dsimp only [h]
    abel
  have hWallArea : ∀ z' ∈ ball (0 : Transverse) r_tan,
      χ.areaDensity (wallMap z') * |det2 (fderiv ℝ wallMap z')| =
        √(1 + ‖fderiv ℝ a_tan z'‖ ^ 2) := by
    intro z' hz'
    have hzHalf : z' ∈ ball (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [Metric.mem_ball, dist_zero_right] using hz'
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r_tan] at hzN; linarith
    have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := ball_subset_closedBall hzHalf
    have hgRho : g_fun z' ∈ closedBall (0 : Transverse) ρ :=
      uTanG₀_mem_closedBall χ hj hrR hw₀.1 hw₀_le hzC
    have hgNorm : ‖g_fun z'‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hgRho
    have hwBall : w₀ + g_fun z' ∈ ball (0 : Transverse) R :=
      uTan_add_mem_ball χ hw₀_le (hgNorm.trans_lt (uRhoUnif_lt_gap hrR))
    have hDiffG : HasFDerivAt g_fun (uTanInvDPhi₀ χ w₀ (g_fun z')) z' :=
      uTanG₀_hasFDerivAt χ hj hrR hw₀.1 hw₀_le hzHalf
    have hDiffW : HasFDerivAt wallMap (uTanInvDPhi₀ χ w₀ (g_fun z')) z' := by
      simpa [wallMap] using hDiffG.const_add w₀
    let G' : Transverse →L[ℝ] Transverse := fderiv ℝ wallMap z'
    have hG'Eq : G' = uTanInvDPhi₀ χ w₀ (g_fun z') := hDiffW.fderiv
    have hDiffPsi : HasFDerivAt (uTanPsi₀ χ w₀)
        ((innerSL ℝ (basis3 2)).comp
          ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod
              (fderiv ℝ χ.a (w₀ + g_fun z')))))) (g_fun z') :=
      uTanPsi₀_hasFDerivAt χ (by omega) hwBall
    have hDiffA : HasFDerivAt a_tan
        (((innerSL ℝ (basis3 2)).comp
          ((uTanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod
              (fderiv ℝ χ.a (w₀ + g_fun z')))))).comp G') z' := by
      rw [hG'Eq]
      exact (hDiffPsi.comp z' hDiffG).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    let S_chi : Transverse →L[ℝ] Cartesian :=
      toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (wallMap z')))
    let S_a : Transverse →L[ℝ] Cartesian :=
      toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ a_tan z'))
    have hRotS : ∀ v : Transverse, uTanR₀ χ w₀ (S_chi (G' v)) = S_a v := by
      intro v
      have hDPhiInv : uTanDPhi₀ χ w₀ (g_fun z') (G' v) = v := by
        rw [hG'Eq]
        exact uTanDPhi₀_comp_inv χ hj hrR hw₀.1 hw₀_le hgRho v
      have hAVal : fderiv ℝ a_tan z' v =
          (uTanR₀ χ w₀ (toFlatPlane (G' v) (fderiv ℝ χ.a (wallMap z') (G' v)))) 2 := by
        rw [hDiffA.fderiv]
        change ⟪basis3 2, uTanR₀ χ w₀ (toFlatPlane (G' v) (fderiv ℝ χ.a (wallMap z') (G' v)))⟫_ℝ = _
        simp [basis3, PiLp.inner_apply]
      have hHorVal : horizontal (uTanR₀ χ w₀ (toFlatPlane (G' v) (fderiv ℝ χ.a (wallMap z') (G' v)))) = v := by
        simpa [uTanDPhi₀, wallMap] using hDPhiInv
      dsimp only [S_chi, S_a]
      simp only [ContinuousLinearMap.comp_apply, toFlatPlaneCLM_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      ext i
      rw [hAVal]
      fin_cases i
      · exact congrArg (fun u : Transverse => u 0) hHorVal
      · exact congrArg (fun u : Transverse => u 1) hHorVal
      · rfl
    have hGramEq : ∀ v₁ v₂ : Transverse, ⟪S_chi (G' v₁), S_chi (G' v₂)⟫_ℝ = ⟪S_a v₁, S_a v₂⟫_ℝ := by
      intro v₁ v₂
      rw [← (uTanR₀ χ w₀).inner_map_map, hRotS v₁, hRotS v₂]
    let mχ := fderiv ℝ χ.a (wallMap z')
    let ma := fderiv ℝ a_tan z'
    let A_chi : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 + mχ (basis2 0) ^ 2, mχ (basis2 0) * mχ (basis2 1);
         mχ (basis2 1) * mχ (basis2 0), 1 + mχ (basis2 1) ^ 2]
    let A_a : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 + ma (basis2 0) ^ 2, ma (basis2 0) * ma (basis2 1);
         ma (basis2 1) * ma (basis2 0), 1 + ma (basis2 1) ^ 2]
    let A_G : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(G' (basis2 0)) 0, (G' (basis2 1)) 0;
         (G' (basis2 0)) 1, (G' (basis2 1)) 1]
    have hMatEq : A_a = A_G.transpose * A_chi * A_G := by
      have hBasis2Exp : ∀ u : Transverse, u = u 0 • basis2 0 + u 1 • basis2 1 := by
        intro u; ext i; fin_cases i <;> simp [basis2]
      have hSchiInn : ∀ i j : Fin 2, ⟪S_chi (basis2 i), S_chi (basis2 j)⟫_ℝ = A_chi i j := by
        intro i j
        have hSval : ∀ k : Fin 2, S_chi (basis2 k) = toFlatPlane (basis2 k) (mχ (basis2 k)) :=
          fun k => by simp [S_chi, mχ]
        rw [hSval i, hSval j]
        fin_cases i <;> fin_cases j <;>
          (simp [A_chi, toFlatPlane, basis2, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three]; try ring)
      have hSaInn : ∀ i j : Fin 2, ⟪S_a (basis2 i), S_a (basis2 j)⟫_ℝ = A_a i j := by
        intro i j
        have hSval : ∀ k : Fin 2, S_a (basis2 k) = toFlatPlane (basis2 k) (ma (basis2 k)) :=
          fun k => by simp [S_a, ma]
        rw [hSval i, hSval j]
        fin_cases i <;> fin_cases j <;>
          (simp [A_a, toFlatPlane, basis2, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three]; try ring)
      ext i j
      rw [← hSaInn i j, ← hGramEq (basis2 i) (basis2 j)]
      have hGi : S_chi (G' (basis2 i)) =
          (G' (basis2 i)) 0 • S_chi (basis2 0) + (G' (basis2 i)) 1 • S_chi (basis2 1) := by
        conv_lhs => rw [hBasis2Exp (G' (basis2 i)), map_add, map_smul, map_smul]
      have hGj : S_chi (G' (basis2 j)) =
          (G' (basis2 j)) 0 • S_chi (basis2 0) + (G' (basis2 j)) 1 • S_chi (basis2 1) := by
        conv_lhs => rw [hBasis2Exp (G' (basis2 j)), map_add, map_smul, map_smul]
      rw [hGi, hGj]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hSchiInn 0 0, hSchiInn 0 1, hSchiInn 1 0, hSchiInn 1 1]
      fin_cases i <;> fin_cases j <;>
        simp [A_G, A_chi, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> ring
    have hDetChi : A_chi.det = 1 + ‖mχ‖ ^ 2 := by
      have hm := (riesz_transverse mχ).2
      rw [Matrix.det_fin_two]
      simp [A_chi, hm]
      ring
    have hDetA : A_a.det = 1 + ‖ma‖ ^ 2 := by
      have hm := (riesz_transverse ma).2
      rw [Matrix.det_fin_two]
      simp [A_a, hm]
      ring
    have hDetG : A_G.det = det2 G' := by
      rw [Matrix.det_fin_two]
      simp [A_G, det2]
      ring
    have hDetSq : 1 + ‖ma‖ ^ 2 = (1 + ‖mχ‖ ^ 2) * (det2 G') ^ 2 := by
      have hD := congrArg Matrix.det hMatEq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hDetA, hDetChi, hDetG] at hD
      linarith
    have hSqrt := congrArg Real.sqrt hDetSq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs] at hSqrt
    exact hSqrt.symm
  refine ⟨{
    p₀ := p₀
    p₀_eq := rfl
    e_rot := e_rot
    a_tan := a_tan
    r_tan := r_tan
    r_tan_pos := hr_tan
    K_tan := K_tan
    K_tan_nonneg := hKtan0
    r_dom := r_dom
    r_dom_pos := hr_dom
    r_dom_le_tan := hr_dom_tan
    jets := J_a
    budget := hBudget_a
    little_of := hLittle_a
    a_zero := uTanA₀_zero χ hj hrR hw₀.1 hw₀_le
    fderiv_zero := uTanA₀_fderiv_zero χ hj hrR hw₀.1 hw₀_le
    dom_ball_sub := hDom_ball_sub
    domain_eq := hDomain_eq
    wallMap := wallMap
    wall_contDiffOn := hWallContDiffOn
    wall_holder := ⟨B_wall, hBwall0, hWallHolder⟩
    wall_little := hWallLittle
    wall_maps_patch := hWallMapsPatch
    wall_graph_eq := hWallGraphEq
    wall_injOn := hWallInjOn
    wall_preimage_ball := hWallPreimageBall
    wall_area := hWallArea
  }, rfl, rfl, rfl, hWallHolder⟩

end UniformTangentBounds

/-! ## Section 2: Half-Box Jet Seminorms, Compact Extension, Cutoff, and Interpolation -/

section HalfBoxJetsAndInterpolation

open scoped Convolution Pointwise

/-! ### Part 2A: `flatQ` geometry -/

lemma isOpen_flatQ (r : ℝ) : IsOpen (flatQ r) :=
  isOpen_flatHalfSpace.inter isOpen_ball

lemma convex_flatQ (r : ℝ) : Convex ℝ (flatQ r) :=
  Lemma05CurvedFlattening.convex_flatQ r

lemma flatQ_subset_flatQ {s t : ℝ} (hst : s ≤ t) : flatQ s ⊆ flatQ t :=
  fun _ hx => ⟨hx.1, Metric.ball_subset_ball hst hx.2⟩

lemma flatQ_nonempty {r : ℝ} (hr : 0 < r) : (r / 2) • basis3 2 ∈ flatQ r := by
  refine ⟨?_, ?_⟩
  · change 0 < ((r / 2) • basis3 2) 2
    simp [basis3_apply]
    positivity
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_basis3, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith

lemma isCompact_closure_flatQ (r : ℝ) : IsCompact (closure (flatQ r)) := by
  have hSub : closure (flatQ r) ⊆ closedBall (0 : Cartesian) r :=
    closure_minimal (fun _ hx => ball_subset_closedBall hx.2) isClosed_closedBall
  exact (isCompact_closedBall (0 : Cartesian) r).of_isClosed_subset isClosed_closure hSub

lemma mem_closure_flatQ_iff {r : ℝ} (hr : 0 < r) {x : Cartesian} :
    x ∈ closure (flatQ r) ↔ 0 ≤ x 2 ∧ ‖x‖ ≤ r := by
  constructor
  · intro hx
    have hClosed : IsClosed {y : Cartesian | 0 ≤ y 2 ∧ ‖y‖ ≤ r} :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).inter
        (isClosed_le continuous_norm continuous_const)
    have hSub : flatQ r ⊆ {y : Cartesian | 0 ≤ y 2 ∧ ‖y‖ ≤ r} := fun y hy =>
      ⟨le_of_lt hy.1, (by simpa [Metric.mem_ball, dist_zero_right] using hy.2 : ‖y‖ < r).le⟩
    exact closure_minimal hSub hClosed hx
  · rintro ⟨hx2, hxNorm⟩
    let y : ℕ → Cartesian := fun n =>
      (1 - ((n + 2 : ℝ)⁻¹)) • x + (((n + 2 : ℝ)⁻¹) * (r / 2)) • basis3 2
    have hyMem : ∀ n : ℕ, y n ∈ flatQ r := by
      intro n
      have hnPos : (0 : ℝ) < n + 2 := by positivity
      have hInvPos : 0 < ((n + 2 : ℝ)⁻¹) := inv_pos.mpr hnPos
      have hInvLt1 : ((n + 2 : ℝ)⁻¹) < 1 := by
        rw [inv_lt_one_iff₀]
        right
        linarith
      refine ⟨?_, ?_⟩
      · change 0 < (y n) 2
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basis3_apply, ↓reduceIte,
          mul_one]
        have h1 : 0 ≤ (1 - (n + 2 : ℝ)⁻¹) * x 2 := mul_nonneg (by linarith) hx2
        have h2 : 0 < (n + 2 : ℝ)⁻¹ * (r / 2) := mul_pos hInvPos (half_pos hr)
        linarith
      · rw [Metric.mem_ball, dist_zero_right]
        dsimp only [y]
        calc
          ‖(1 - (n + 2 : ℝ)⁻¹) • x + ((n + 2 : ℝ)⁻¹ * (r / 2)) • basis3 2‖
              ≤ ‖(1 - (n + 2 : ℝ)⁻¹) • x‖ + ‖((n + 2 : ℝ)⁻¹ * (r / 2)) • basis3 2‖ :=
                norm_add_le _ _
          _ = (1 - (n + 2 : ℝ)⁻¹) * ‖x‖ + ((n + 2 : ℝ)⁻¹ * (r / 2)) * 1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg (by positivity), norm_basis3]
          _ ≤ (1 - (n + 2 : ℝ)⁻¹) * r + (n + 2 : ℝ)⁻¹ * (r / 2) := by
                nlinarith [norm_nonneg x]
          _ < r := by
                nlinarith [mul_pos hInvPos hr]
    have hTend : Tendsto y atTop (𝓝 x) := by
      have hInv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) • x) atTop (𝓝 (((1 : ℝ) - 0) • x)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hInv0).smul tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 2)⁻¹ * (r / 2)) • basis3 2) atTop
          (𝓝 ((0 * (r / 2)) • basis3 2)) :=
        (hInv0.mul tendsto_const_nhds).smul tendsto_const_nhds
      simpa only [sub_zero, one_smul, zero_mul, zero_smul, add_zero] using h1.add h2
    exact mem_closure_iff_seq_limit.mpr ⟨y, hyMem, hTend⟩

lemma diam_closure_flatQ_le {t : ℝ} (_ht : 0 ≤ t) {x y : Cartesian}
    (hx : x ∈ closure (flatQ t)) (hy : y ∈ closure (flatQ t)) : dist x y ≤ 2 * t := by
  have hxC : ‖x‖ ≤ t := by
    have := (closure_minimal (fun _ h => ball_subset_closedBall h.2) isClosed_closedBall) hx
    simpa [mem_closedBall, dist_zero_right] using this
  have hyC : ‖y‖ ≤ t := by
    have := (closure_minimal (fun _ h => ball_subset_closedBall h.2) isClosed_closedBall) hy
    simpa [mem_closedBall, dist_zero_right] using this
  calc
    dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 2 * t := by linarith

/-! ### Part 2B: Canonical `ClosedPatchJets` seminorms on `flatQ t` -/

def flatJetSup {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k) (m : ℕ) : ℝ :=
  sSup (insert 0 ((fun x => ‖J.jet m x‖) '' closure (flatQ t)))

def flatHolderSemi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k) (β : ℝ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ x ∈ closure (flatQ t), ∃ y ∈ closure (flatQ t),
    x ≠ y ∧ r = ‖J.jet k x - J.jet k y‖ / dist x y ^ β})

def flatHolderNorm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k) (β : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (k + 1), flatJetSup J m) + flatHolderSemi J β

lemma flatJetSup_nonneg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k) (m : ℕ)
    (hm : m ≤ k) :
    0 ≤ flatJetSup J m := by
  have hBdd : BddAbove (insert 0 ((fun x => ‖J.jet m x‖) '' closure (flatQ t))) := by
    have hComp : IsCompact ((fun x => ‖J.jet m x‖) '' closure (flatQ t)) :=
      (isCompact_closure_flatQ t).image_of_continuousOn (J.continuous m hm).norm
    exact (bddAbove_singleton.union hComp.bddAbove)
  exact le_csSup hBdd (mem_insert 0 _)

lemma norm_jet_le_flatJetSup {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {m : ℕ} (hm : m ≤ k) {x : Cartesian} (hx : x ∈ closure (flatQ t)) :
    ‖J.jet m x‖ ≤ flatJetSup J m := by
  have hComp : IsCompact ((fun x => ‖J.jet m x‖) '' closure (flatQ t)) :=
    (isCompact_closure_flatQ t).image_of_continuousOn (J.continuous m hm).norm
  have hBdd : BddAbove (insert 0 ((fun x => ‖J.jet m x‖) '' closure (flatQ t))) :=
    bddAbove_singleton.union hComp.bddAbove
  exact le_csSup hBdd (mem_insert_of_mem 0 ⟨x, hx, rfl⟩)

lemma flatJetSup_le_of_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B) (hBd : ∀ x ∈ closure (flatQ t), ‖J.jet m x‖ ≤ B) :
    flatJetSup J m ≤ B := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact hB
  · exact hBd x hx

lemma flatHolderSemi_nonneg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    0 ≤ flatHolderSemi J β := by
  obtain ⟨M, H, hBd, _⟩ := hJ
  refine le_csSup ⟨H, ?_⟩ (mem_insert 0 _)
  rintro r (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
  · exact hBd.H_nonneg
  · have hPos : 0 < dist x y ^ β := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    exact div_le_iff₀ hPos |>.mpr (hBd.increment_le x hx y hy hxy)

lemma flatHolderSemi_le_of_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β H : ℝ} (hH : 0 ≤ H)
    (hInc : ∀ x ∈ closure (flatQ t), ∀ y ∈ closure (flatQ t), x ≠ y →
      ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ β) :
    flatHolderSemi J β ≤ H := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
  · exact hH
  · have hPos : 0 < dist x y ^ β := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    exact (div_le_iff₀ hPos).mpr (hInc x hx y hy hxy)

lemma norm_jet_sub_le_flatHolderSemi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B)
    {x y : Cartesian} (hx : x ∈ closure (flatQ t)) (hy : y ∈ closure (flatQ t)) :
    ‖J.jet k x - J.jet k y‖ ≤ flatHolderSemi J β * dist x y ^ β := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero]
    exact mul_nonneg (flatHolderSemi_nonneg J hJ) (Real.rpow_nonneg dist_nonneg _)
  · obtain ⟨M, H, hBd, _⟩ := hJ
    have hBdd : BddAbove (insert 0 {r : ℝ | ∃ x ∈ closure (flatQ t), ∃ y ∈ closure (flatQ t),
        x ≠ y ∧ r = ‖J.jet k x - J.jet k y‖ / dist x y ^ β}) := by
      refine ⟨H, ?_⟩
      rintro r (rfl | ⟨x', hx', y', hy', hne', rfl⟩)
      · exact hBd.H_nonneg
      · have hPos : 0 < dist x' y' ^ β := Real.rpow_pos_of_pos (dist_pos.mpr hne') _
        exact (div_le_iff₀ hPos).mpr (hBd.increment_le x' hx' y' hy' hne')
    have hPos : 0 < dist x y ^ β := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    have hMem := le_csSup hBdd (mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
    exact (div_le_iff₀ hPos).mp hMem

lemma flatHolderNorm_nonneg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    0 ≤ flatHolderNorm J β := by
  dsimp only [flatHolderNorm]
  have hSum : 0 ≤ ∑ m ∈ Finset.range (k + 1), flatJetSup J m :=
    Finset.sum_nonneg fun m hm =>
      flatJetSup_nonneg J m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact add_nonneg hSum (flatHolderSemi_nonneg J hJ)

lemma flatHolderBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    J.HolderBound β (flatJetSup J) (flatHolderSemi J β) :=
  ⟨fun _ hm => flatJetSup_nonneg J _ hm, flatHolderSemi_nonneg J hJ,
    fun _ hm _ hx => norm_jet_le_flatJetSup J hm hx,
    fun _ hx _ hy _ => norm_jet_sub_le_flatHolderSemi J hJ hx hy⟩

lemma holderBudget_flatHolderNorm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget J β (flatHolderNorm J β) :=
  ⟨flatJetSup J, flatHolderSemi J β, flatHolderBound J hJ, le_rfl⟩

lemma flatHolderNorm_le_of_holderBudget {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    flatHolderNorm J β ≤ B := by
  obtain ⟨M, H, hBd, hSum⟩ := hJ
  have hSup : ∀ m ∈ Finset.range (k + 1), flatJetSup J m ≤ M m := fun m hm =>
    flatJetSup_le_of_bound J m (hBd.M_nonneg m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
      (hBd.jet_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  have hSemi : flatHolderSemi J β ≤ H :=
    flatHolderSemi_le_of_bound J hBd.H_nonneg hBd.increment_le
  dsimp only [flatHolderNorm]
  linarith [Finset.sum_le_sum hSup]

private lemma flatHolderNorm_le_of_holderBudget_other {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J J' : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hJ' : HolderBudget J' β B) :
    flatHolderNorm J β ≤ B := by
  have hJet : ∀ j ≤ k, ∀ x ∈ closure (flatQ t), J.jet j x = J'.jet j x :=
    fun _ hj _ hx => closedPatchJets_jet_unique J J' (fun _ _ => rfl) hj hx
  obtain ⟨M, H, hBd, hSum⟩ := hJ'
  exact flatHolderNorm_le_of_holderBudget J
    ⟨M, H, ⟨hBd.M_nonneg, hBd.H_nonneg,
      fun j hj x hx => by rw [hJet j hj x hx]; exact hBd.jet_le j hj x hx,
      fun x hx y hy hxy => by
        rw [hJet k le_rfl x hx, hJet k le_rfl y hy]
        exact hBd.increment_le x hx y hy hxy⟩, hSum⟩

lemma flatHolderNorm_le_of_holderData {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {w : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hW : HolderData (flatQ t) w k β B) :
    flatHolderNorm J β ≤ B := by
  obtain ⟨J', hJ'⟩ := hW
  exact flatHolderNorm_le_of_holderBudget_other J J' hJ'

lemma flatHolderNorm_restrict_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s ≤ t) {w : Cartesian → F} {k : ℕ}
    (J_s : ClosedPatchJets (flatQ s) w k) (J_t : ClosedPatchJets (flatQ t) w k)
    {β B : ℝ} (hBt : HolderBudget J_t β B) :
    flatHolderNorm J_s β ≤ flatHolderNorm J_t β := by
  obtain ⟨M, H, hBd, hSum⟩ := holderBudget_flatHolderNorm J_t hBt
  have hSub : closure (flatQ s) ⊆ closure (flatQ t) := closure_mono (flatQ_subset_flatQ hst)
  have hB1 : HolderBudget (J_t.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst)) β
      (flatHolderNorm J_t β) :=
    ⟨M, H, ⟨hBd.M_nonneg, hBd.H_nonneg,
      fun j hj x hx => hBd.jet_le j hj x (hSub hx),
      fun x hx y hy hxy => hBd.increment_le x (hSub hx) y (hSub hy) hxy⟩, hSum⟩
  exact flatHolderNorm_le_of_holderBudget_other J_s _ hB1

lemma flatHolderNorm_add_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {f g : Cartesian → F} {k : ℕ}
    (Jf : ClosedPatchJets (flatQ t) f k) (Jg : ClosedPatchJets (flatQ t) g k)
    (Jfg : ClosedPatchJets (flatQ t) (f + g) k)
    {β Bf Bg : ℝ} (hBf : HolderBudget Jf β Bf) (hBg : HolderBudget Jg β Bg) :
    flatHolderNorm Jfg β ≤ flatHolderNorm Jf β + flatHolderNorm Jg β := by
  have hSum : HolderBudget (closedPatchJetsAdd Jf Jg) β
      (flatHolderNorm Jf β + flatHolderNorm Jg β) :=
    holderBudget_closedPatchJetsAdd (holderBudget_flatHolderNorm Jf hBf)
      (holderBudget_flatHolderNorm Jg hBg)
  exact flatHolderNorm_le_of_holderBudget_other Jfg (closedPatchJetsAdd Jf Jg) hSum

lemma flatHolderNorm_compCLM_le {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂)
    {t : ℝ} {f : Cartesian → F₁} {k : ℕ}
    (Jf : ClosedPatchJets (flatQ t) f k) (JL : ClosedPatchJets (flatQ t) (fun x => L (f x)) k)
    {β B : ℝ} (hBf : HolderBudget Jf β B) :
    flatHolderNorm JL β ≤ ‖L‖ * flatHolderNorm Jf β := by
  have hC : HolderBudget (closedPatchJetsCompCLM L Jf) β (‖L‖ * flatHolderNorm Jf β) :=
    holderBudget_closedPatchJetsCompCLM L (holderBudget_flatHolderNorm Jf hBf)
  exact flatHolderNorm_le_of_holderBudget_other JL (closedPatchJetsCompCLM L Jf) hC

lemma flatHolderNorm_sub_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {f g : Cartesian → F} {k : ℕ}
    (Jf : ClosedPatchJets (flatQ t) f k) (Jg : ClosedPatchJets (flatQ t) g k)
    (Jsub : ClosedPatchJets (flatQ t) (f - g) k)
    {β Bf Bg : ℝ} (hBf : HolderBudget Jf β Bf) (hBg : HolderBudget Jg β Bg) :
    flatHolderNorm Jsub β ≤ flatHolderNorm Jf β + flatHolderNorm Jg β := by
  have hNeg : HolderBudget (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ F) Jg) β
      (flatHolderNorm Jg β) := by
    have h1 := holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ F)
      (holderBudget_flatHolderNorm Jg hBg)
    have hNorm : ‖-ContinuousLinearMap.id ℝ F‖ ≤ 1 := by
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    exact holderBudget_mono h1 (mul_le_of_le_one_left (flatHolderNorm_nonneg Jg hBg) hNorm)
  have hSum := holderBudget_closedPatchJetsAdd (holderBudget_flatHolderNorm Jf hBf) hNeg
  have hEq : (fun x => f x + (-ContinuousLinearMap.id ℝ F) (g x)) = f - g := by
    ext x; simp [sub_eq_add_neg]
  have hSubJet : HolderBudget Jsub β (flatHolderNorm Jf β + flatHolderNorm Jg β) := by
    let Jtmp := closedPatchJetsAdd Jf (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ F) Jg)
    have hJetEq : ∀ j ≤ k, ∀ x ∈ closure (flatQ t), Jsub.jet j x = Jtmp.jet j x :=
      fun _ hj _ hx => closedPatchJets_jet_unique Jsub Jtmp (fun y _ => (congrFun hEq y).symm) hj hx
    obtain ⟨M, H, hBd, hSumBd⟩ := hSum
    exact ⟨M, H, ⟨hBd.M_nonneg, hBd.H_nonneg,
      fun j hj x hx => by rw [hJetEq j hj x hx]; exact hBd.jet_le j hj x hx,
      fun x hx y hy hxy => by
        rw [hJetEq k le_rfl x hx, hJetEq k le_rfl y hy]
        exact hBd.increment_le x hx y hy hxy⟩, hSumBd⟩
  exact flatHolderNorm_le_of_holderBudget Jsub hSubJet

lemma flatHolderNorm_ofLe_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {w : Cartesian → F} {m k : ℕ} (hm : m ≤ k)
    (J : ClosedPatchJets (flatQ t) w k) (J_m : ClosedPatchJets (flatQ t) w m)
    {β B : ℝ} (_hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hJ : HolderBudget J β B) :
    flatHolderNorm J_m β ≤ ∑ i ∈ Finset.range (m + 1), flatJetSup J i +
      if m < k then flatJetSup J (m + 1) * (2 * t) ^ (1 - β) else flatHolderSemi J β := by
  have hBd := flatHolderBound J hJ
  have hEqJet : ∀ i ≤ m, ∀ x ∈ closure (flatQ t), J_m.jet i x = J.jet i x := fun _ hi _ hx =>
    closedPatchJets_jet_unique J_m (closedPatchJetsOfLe J hm) (fun _ _ => rfl) hi hx
  have hSupEq : ∀ i ∈ Finset.range (m + 1), flatJetSup J_m i ≤ flatJetSup J i := by
    intro i hi
    have hiLe : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine flatJetSup_le_of_bound J_m i (flatJetSup_nonneg J i (hiLe.trans hm)) fun x hx => ?_
    rw [hEqJet i hiLe x hx]
    exact norm_jet_le_flatJetSup J (hiLe.trans hm) hx
  have hSemiLe : flatHolderSemi J_m β ≤
      if m < k then flatJetSup J (m + 1) * (2 * t) ^ (1 - β) else flatHolderSemi J β := by
    split_ifs with hlt
    · refine flatHolderSemi_le_of_bound J_m
        (mul_nonneg (flatJetSup_nonneg J (m + 1) hlt) (Real.rpow_nonneg (by positivity) _)) ?_
      intro x hx y hy hxy
      rw [hEqJet m le_rfl x hx, hEqJet m le_rfl y hy]
      have hLip := norm_jet_sub_le_lipschitz_of_convex (convex_flatQ t) J hBd hlt hx hy
      have hDiam := diam_closure_flatQ_le ht.le hx hy
      have hPow : dist x y ≤ (2 * t) ^ (1 - β) * dist x y ^ β := by
        have hPow1 := Real.rpow_le_rpow dist_nonneg hDiam (sub_nonneg.mpr hβ₁)
        calc
          dist x y = dist x y ^ ((1 - β) + β) := by
              rw [sub_add_cancel, Real.rpow_one]
          _ = dist x y ^ (1 - β) * dist x y ^ β :=
              Real.rpow_add (dist_pos.mpr hxy) (1 - β) β
          _ ≤ (2 * t) ^ (1 - β) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right hPow1 (Real.rpow_nonneg dist_nonneg _)
      exact hLip.trans ((mul_le_mul_of_nonneg_left hPow (flatJetSup_nonneg J (m + 1) hlt)).trans_eq
        (mul_assoc _ _ _).symm)
    · obtain rfl : m = k := le_antisymm hm (not_lt.mp hlt)
      refine flatHolderSemi_le_of_bound J_m (flatHolderSemi_nonneg J hJ) fun x hx y hy _ => ?_
      rw [hEqJet m le_rfl x hx, hEqJet m le_rfl y hy]
      exact norm_jet_sub_le_flatHolderSemi J hJ hx hy
  dsimp only [flatHolderNorm]
  linarith [Finset.sum_le_sum hSupEq]

lemma holderBudget_ofLe_flatQ_inter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (_ht : 0 < t) {w : Cartesian → F} {k : ℕ}
    (J : ClosedPatchJets (flatQ t) w (k + 1)) {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hJ : HolderBudget J β B) {l : ℝ} (hl : 0 < l) :
    HolderBudget (closedPatchJetsOfLe J (Nat.le_succ k)) β
      (∑ i ∈ Finset.range (k + 1), flatJetSup J i +
        max (flatJetSup J (k + 1) * l ^ (1 - β)) (2 * flatJetSup J k * l ^ (-β))) := by
  have hBd : J.HolderBound β (fun i => flatJetSup J i) (flatHolderSemi J β) :=
    ⟨fun i hi => flatJetSup_nonneg J i hi, flatHolderSemi_nonneg J hJ,
      fun i hi x hx => norm_jet_le_flatJetSup J hi hx,
      fun x hx y hy _ => norm_jet_sub_le_flatHolderSemi J hJ hx hy⟩
  let H' := max (flatJetSup J (k + 1) * l ^ (1 - β)) (2 * flatJetSup J k * l ^ (-β))
  have hSupK1 : 0 ≤ flatJetSup J (k + 1) := flatJetSup_nonneg J (k + 1) le_rfl
  have hSupK : 0 ≤ flatJetSup J k := flatJetSup_nonneg J k (Nat.le_succ k)
  have hH'0 : 0 ≤ H' := le_max_of_le_left (mul_nonneg hSupK1 (Real.rpow_nonneg hl.le _))
  refine ⟨fun i => flatJetSup J i, H', ⟨fun i hi => flatJetSup_nonneg J i (hi.trans (Nat.le_succ k)),
    hH'0, fun i hi x hx => norm_jet_le_flatJetSup J (hi.trans (Nat.le_succ k)) hx, ?_⟩, le_rfl⟩
  intro x hx y hy hxy
  change ‖J.jet k x - J.jet k y‖ ≤ H' * dist x y ^ β
  by_cases hDist : dist x y ≤ l
  · have hLip := norm_jet_sub_le_lipschitz_of_convex (convex_flatQ t) J hBd (Nat.lt_succ_self k) hx hy
    have hDistPos : 0 < dist x y := dist_pos.mpr hxy
    have hPow : dist x y ≤ l ^ (1 - β) * dist x y ^ β := by
      have h1 := Real.rpow_le_rpow dist_nonneg hDist (sub_nonneg.mpr hβ₁)
      calc
        dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
            rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
        _ ≤ l ^ (1 - β) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _)
    calc
      ‖J.jet k x - J.jet k y‖ ≤ flatJetSup J (k + 1) * dist x y := hLip
      _ ≤ flatJetSup J (k + 1) * (l ^ (1 - β) * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left hPow hSupK1
      _ = (flatJetSup J (k + 1) * l ^ (1 - β)) * dist x y ^ β := by ring
      _ ≤ H' * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  · have hLle : l ≤ dist x y := (not_le.mp hDist).le
    have hPowL : 1 ≤ l ^ (-β) * dist x y ^ β := by
      have h1 : l ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hl.le hLle hβ₀
      have hPos : 0 < l ^ β := Real.rpow_pos_of_pos hl β
      calc
        (1 : ℝ) = l ^ (-β) * l ^ β := by
            rw [Real.rpow_neg hl.le, inv_mul_cancel₀ hPos.ne']
        _ ≤ l ^ (-β) * dist x y ^ β :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hl.le _)
    have hSub2 : ‖J.jet k x - J.jet k y‖ ≤ 2 * flatJetSup J k := by
      have hxLe := norm_jet_le_flatJetSup J (Nat.le_succ k) hx
      have hyLe := norm_jet_le_flatJetSup J (Nat.le_succ k) hy
      exact (norm_sub_le _ _).trans (by linarith)
    calc
      ‖J.jet k x - J.jet k y‖ ≤ 2 * flatJetSup J k := hSub2
      _ ≤ (2 * flatJetSup J k) * (l ^ (-β) * dist x y ^ β) :=
          le_mul_of_one_le_right (by positivity) hPowL
      _ = (2 * flatJetSup J k * l ^ (-β)) * dist x y ^ β := by ring
      _ ≤ H' * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

/-! ### Part 2C: Compact-support extension from `flatQ t` to `halfSpace` / `flatQ R₀` -/

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x :=
  (h.iteratedFDeriv ℝ j).eq_of_nhds

private lemma jet_eq_zero_of_not_mem_ball_tsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {g : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) g k)
    (hgSupp : tsupport g ⊆ ball (0 : Cartesian) t)
    {j : ℕ} (hj : j ≤ k) {x : Cartesian} (hx : x ∈ closure (flatQ t)) (hxN : t ≤ ‖x‖) :
    J.jet j x = 0 := by
  have hxNot : x ∉ tsupport g := fun h =>
    (not_lt.mpr hxN) (by simpa [Metric.mem_ball, dist_zero_right] using hgSupp h)
  have hOpenC : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp hOpenC x hxNot
  have hZeroBall : ∀ y ∈ ball x ε ∩ flatQ t, J.jet j y = 0 := by
    intro y hy
    have hEv : g =ᶠ[𝓝 y] (0 : Cartesian → F) := by
      filter_upwards [isOpen_ball.mem_nhds hy.1] with z hz
      have hzNot : z ∉ tsupport g := fun h => (hSub hz) h
      exact image_eq_zero_of_notMem_tsupport hzNot
    rw [J.agree j hj hy.2, iteratedFDerivWithin_of_isOpen j (isOpen_flatQ t) hy.2]
    rw [iteratedFDeriv_eq_of_eventuallyEq hEv j]
    change iteratedFDeriv ℝ j (fun _ : Cartesian => (0 : F)) y = 0
    rw [iteratedFDeriv_fun_zero]
    simp
  have hClos : x ∈ closure (ball x ε ∩ flatQ t) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hEx := Metric.mem_closure_iff.mp hx (min δ ε) (lt_min hδ hε)
    obtain ⟨y, hyQ, hyD⟩ := hEx
    exact ⟨y, ⟨mem_ball_comm.mp (lt_of_lt_of_le hyD (min_le_right _ _)), hyQ⟩,
      lt_of_lt_of_le hyD (min_le_left _ _)⟩
  have hContJ : ContinuousWithinAt (J.jet j) (ball x ε ∩ flatQ t) x :=
    (J.continuous j hj x hx).mono (inter_subset_right.trans subset_closure)
  have hNeBot : (𝓝[ball x ε ∩ flatQ t] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClos
  have hConst : Tendsto (J.jet j) (𝓝[ball x ε ∩ flatQ t] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hZeroBall y hy).symm)
  exact tendsto_nhds_unique hContJ.tendsto hConst

def closedPatchJetsExtendOfTsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {U_big : Set Cartesian} (hOpenBig : IsOpen U_big)
    (hSubHalf : U_big ⊆ flatHalfSpace) (_hSubBig : flatQ t ⊆ U_big)
    {g : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (flatQ t) g k)
    (hgSupp : tsupport g ⊆ ball (0 : Cartesian) t) :
    ClosedPatchJets U_big g k where
  isOpen := hOpenBig
  contDiffOn := by
    intro x hx
    by_cases hxBall : x ∈ ball (0 : Cartesian) t
    · have hxQ : x ∈ flatQ t := ⟨hSubHalf hx, hxBall⟩
      exact (J.contDiffOn x hxQ).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds ((isOpen_flatQ t).mem_nhds hxQ))
    · have hxNot : x ∉ tsupport g := fun h => hxBall (hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : Cartesian → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hxNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq
        (hEv.filter_mono nhdsWithin_le_nhds) (hEv.eq_of_nhds)
  jet j x := if ‖x‖ ≤ t then J.jet j x else 0
  agree j hj x hx := by
    dsimp only
    by_cases hxBall : ‖x‖ < t
    · have hxQ : x ∈ flatQ t := ⟨hSubHalf hx, by simpa [Metric.mem_ball, dist_zero_right] using hxBall⟩
      simp only [hxBall.le, ↓reduceIte]
      rw [J.agree j hj hxQ,
        iteratedFDerivWithin_of_isOpen j (isOpen_flatQ t) hxQ,
        iteratedFDerivWithin_of_isOpen j hOpenBig hx]
    · have hxGe : t ≤ ‖x‖ := not_lt.mp hxBall
      have hxNot : x ∉ tsupport g := fun h =>
        (not_lt.mpr hxGe) (by simpa [Metric.mem_ball, dist_zero_right] using hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : Cartesian → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hxNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [iteratedFDerivWithin_of_isOpen j hOpenBig hx, iteratedFDeriv_eq_of_eventuallyEq hEv j,
        show (0 : Cartesian → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_fun_zero]
      split_ifs with hxLe
      · have hx2 : 0 ≤ x 2 := le_of_lt (hSubHalf hx)
        have hxClos : x ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hx2, hxLe⟩
        exact jet_eq_zero_of_not_mem_ball_tsupport J hgSupp hj hxClos hxGe
      · rfl
  continuous j hj := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hSubClosHalf : closure U_big ⊆ flatClosedHalfSpace := by
      refine closure_minimal
        (hSubHalf.trans fun (y : Cartesian) (hy : y ∈ flatHalfSpace) =>
          (le_of_lt (show 0 < y 2 from hy) : 0 ≤ y 2)) ?_
      unfold flatClosedHalfSpace
      exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    have hx2 : 0 ≤ x 2 := hSubClosHalf hx
    by_cases hxLt : ‖x‖ < t
    · have hxQ : x ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hx2, hxLt.le⟩
      obtain ⟨δ₁, hδ₁, hCont⟩ := Metric.continuousOn_iff.mp (J.continuous j hj) x hxQ ε hε
      refine ⟨min δ₁ (t - ‖x‖), lt_min hδ₁ (sub_pos.mpr hxLt), fun y hy hDist => ?_⟩
      have hyN : ‖y‖ ≤ t := by
        have h1 : dist y x < t - ‖x‖ := lt_of_lt_of_le hDist (min_le_right _ _)
        rw [dist_eq_norm] at h1
        have := norm_sub_norm_le y x
        linarith
      have hy2 : 0 ≤ y 2 := hSubClosHalf hy
      have hyQ : y ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hy2, hyN⟩
      simp only [hxLt.le, hyN, ↓reduceIte]
      exact hCont y hyQ (lt_of_lt_of_le hDist (min_le_left _ _))
    · have hxGe : t ≤ ‖x‖ := not_lt.mp hxLt
      by_cases hxEq : ‖x‖ = t
      · have hxQ : x ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hx2, hxEq.le⟩
        have hJx0 : J.jet j x = 0 := jet_eq_zero_of_not_mem_ball_tsupport J hgSupp hj hxQ hxGe
        obtain ⟨δ₁, hδ₁, hCont⟩ := Metric.continuousOn_iff.mp (J.continuous j hj) x hxQ ε hε
        refine ⟨δ₁, hδ₁, fun y hy hDist => ?_⟩
        have hValX : (if ‖x‖ ≤ t then J.jet j x else 0) = 0 := by
          simp only [hxEq.le, ↓reduceIte, hJx0]
        rw [hValX, dist_zero_right]
        by_cases hyN : ‖y‖ ≤ t
        · have hy2 : 0 ≤ y 2 := hSubClosHalf hy
          have hyQ : y ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hy2, hyN⟩
          simp only [hyN, ↓reduceIte]
          simpa [dist_eq_norm, hJx0] using hCont y hyQ hDist
        · simp only [hyN, ↓reduceIte, norm_zero]
          exact hε
      · have hxGt : t < ‖x‖ := lt_of_le_of_ne hxGe (Ne.symm hxEq)
        refine ⟨‖x‖ - t, sub_pos.mpr hxGt, fun y _ hDist => ?_⟩
        have hyGt : t < ‖y‖ := by
          rw [dist_comm, dist_eq_norm] at hDist
          have := norm_sub_norm_le x y
          linarith
        have hNotX : ¬ ‖x‖ ≤ t := not_le.mpr hxGt
        have hNotY : ¬ ‖y‖ ≤ t := not_le.mpr hyGt
        simp only [hNotX, hNotY, ↓reduceIte, dist_self]
        exact hε

lemma extend_holderData_of_tsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {U_big : Set Cartesian} (hOpenBig : IsOpen U_big)
    (hSubHalf : U_big ⊆ flatHalfSpace) (hSubBig : flatQ t ⊆ U_big)
    {g : Cartesian → F} {k : ℕ} {β B : ℝ} (hβ₀ : 0 ≤ β)
    (hg : HolderData (flatQ t) g k β B) (hgSupp : tsupport g ⊆ ball (0 : Cartesian) t) :
    HolderData U_big g k β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hg
  let J_ext := closedPatchJetsExtendOfTsupport ht hOpenBig hSubHalf hSubBig J hgSupp
  have hClos2 : ∀ x ∈ closure U_big, 0 ≤ x 2 := by
    have hCl : IsClosed flatClosedHalfSpace := by
      unfold flatClosedHalfSpace
      exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    exact fun x hx =>
      closure_minimal
        (hSubHalf.trans fun (y : Cartesian) (hy : y ∈ flatHalfSpace) =>
          (le_of_lt (show 0 < y 2 from hy) : 0 ≤ y 2)) hCl hx
  have hJetLe : ∀ j ≤ k, ∀ x ∈ closure U_big, ‖J_ext.jet j x‖ ≤ M j := by
    intro j hj x hx
    dsimp only [J_ext, closedPatchJetsExtendOfTsupport]
    split_ifs with hxN
    · exact hBd.jet_le j hj x ((mem_closure_flatQ_iff ht).mpr ⟨hClos2 x hx, hxN⟩)
    · rw [norm_zero]
      exact hBd.M_nonneg j hj
  have hIncHalf : ∀ x ∈ closure U_big, ∀ y ∈ closure U_big, ‖x‖ ≤ t → t < ‖y‖ →
      ‖J.jet k x‖ ≤ H * dist x y ^ β := by
    intro x hx y hy hxLe hyGt
    let φ : ℝ → ℝ := fun s => ‖(1 - s) • x + s • y‖
    have hPhiCont : ContinuousOn φ (Icc 0 1) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).norm.continuousOn
    have hMemT : t ∈ Icc (φ 0) (φ 1) := by
      refine ⟨?_, ?_⟩
      · simpa [φ] using hxLe
      · simpa [φ] using hyGt.le
    obtain ⟨s, hs, hsEq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hPhiCont hMemT
    let z : Cartesian := (1 - s) • x + s • y
    have hzNorm : ‖z‖ = t := hsEq
    have hz2 : 0 ≤ z 2 := by
      dsimp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hClos2 x hx))
        (mul_nonneg hs.1 (hClos2 y hy))
    have hzClos : z ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hz2, hzNorm.le⟩
    have hz0 : J.jet k z = 0 := jet_eq_zero_of_not_mem_ball_tsupport J hgSupp le_rfl hzClos hzNorm.ge
    have hxClos : x ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hClos2 x hx, hxLe⟩
    have hDistXZ : dist x z ≤ dist x y := by
      have hEqXZ : x - z = s • (x - y) := by dsimp only [z]; module
      rw [dist_eq_norm, dist_eq_norm, hEqXZ, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hIncXZ : ‖J.jet k x - J.jet k z‖ ≤ H * dist x z ^ β := by
      by_cases hxz : x = z
      · rw [hxz, sub_self, norm_zero]
        exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg _)
      · exact hBd.increment_le x hxClos z hzClos hxz
    rw [hz0, sub_zero] at hIncXZ
    exact hIncXZ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀) hBd.H_nonneg)
  refine ⟨J_ext, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, hJetLe, fun x hx y hy hxy => ?_⟩, hSum⟩
  dsimp only [J_ext, closedPatchJetsExtendOfTsupport]
  by_cases hxN : ‖x‖ ≤ t <;> by_cases hyN : ‖y‖ ≤ t
  · simp only [hxN, hyN, ↓reduceIte]
    exact hBd.increment_le x ((mem_closure_flatQ_iff ht).mpr ⟨hClos2 x hx, hxN⟩)
      y ((mem_closure_flatQ_iff ht).mpr ⟨hClos2 y hy, hyN⟩) hxy
  · simp only [hxN, hyN, ↓reduceIte, sub_zero]
    exact hIncHalf x hx y hy hxN (not_le.mp hyN)
  · simp only [hxN, hyN, ↓reduceIte, zero_sub, norm_neg]
    rw [dist_comm]
    exact hIncHalf y hy x hx hyN (not_le.mp hxN)
  · simp only [hxN, hyN, ↓reduceIte, sub_zero, norm_zero]
    exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg _)

lemma extend_littleData_of_tsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {U_big : Set Cartesian} (hOpenBig : IsOpen U_big)
    (hSubHalf : U_big ⊆ flatHalfSpace) (hSubBig : flatQ t ⊆ U_big)
    {g : Cartesian → F} {k : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hg : LittleData (flatQ t) g k β) (hgSupp : tsupport g ⊆ ball (0 : Cartesian) t) :
    LittleData U_big g k β := by
  obtain ⟨J, hL⟩ := hg
  let J_ext := closedPatchJetsExtendOfTsupport ht hOpenBig hSubHalf hSubBig J hgSupp
  have hClos2 : ∀ x ∈ closure U_big, 0 ≤ x 2 := by
    have hCl : IsClosed flatClosedHalfSpace := by
      unfold flatClosedHalfSpace
      exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    exact fun x hx =>
      closure_minimal
        (hSubHalf.trans fun (y : Cartesian) (hy : y ∈ flatHalfSpace) =>
          (le_of_lt (show 0 < y 2 from hy) : 0 ≤ y 2)) hCl hx
  refine ⟨J_ext, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  refine ⟨δ, hδ, fun x hx y hy hDist => ?_⟩
  have hHalf : ∀ x ∈ closure U_big, ∀ y ∈ closure U_big, ‖x‖ ≤ t → t < ‖y‖ → dist x y < δ →
      ‖J.jet k x‖ ≤ ε * dist x y ^ β := by
    intro x hx y hy hxLe hyGt hD
    let φ : ℝ → ℝ := fun s => ‖(1 - s) • x + s • y‖
    have hPhiCont : ContinuousOn φ (Icc 0 1) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).norm.continuousOn
    obtain ⟨s, hs, hsEq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hPhiCont
      ⟨by simpa [φ] using hxLe, by simpa [φ] using hyGt.le⟩
    let z : Cartesian := (1 - s) • x + s • y
    have hz2 : 0 ≤ z 2 := by
      dsimp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hClos2 x hx))
        (mul_nonneg hs.1 (hClos2 y hy))
    have hzClos : z ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hz2, hsEq.le⟩
    have hz0 : J.jet k z = 0 := jet_eq_zero_of_not_mem_ball_tsupport J hgSupp le_rfl hzClos hsEq.ge
    have hxClos : x ∈ closure (flatQ t) := (mem_closure_flatQ_iff ht).mpr ⟨hClos2 x hx, hxLe⟩
    have hDistXZ : dist x z ≤ dist x y := by
      have hEqXZ : x - z = s • (x - y) := by dsimp only [z]; module
      rw [dist_eq_norm, dist_eq_norm, hEqXZ, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hXZ := hMod x hxClos z hzClos (hDistXZ.trans_lt hD)
    rw [hz0, sub_zero] at hXZ
    exact hXZ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀) hε.le)
  dsimp only [J_ext, closedPatchJetsExtendOfTsupport]
  by_cases hxN : ‖x‖ ≤ t <;> by_cases hyN : ‖y‖ ≤ t
  · simp only [hxN, hyN, ↓reduceIte]
    exact hMod x ((mem_closure_flatQ_iff ht).mpr ⟨hClos2 x hx, hxN⟩)
      y ((mem_closure_flatQ_iff ht).mpr ⟨hClos2 y hy, hyN⟩) hDist
  · simp only [hxN, hyN, ↓reduceIte, sub_zero]
    exact hHalf x hx y hy hxN (not_le.mp hyN) hDist
  · simp only [hxN, hyN, ↓reduceIte, zero_sub, norm_neg]
    rw [dist_comm]
    exact hHalf y hy x hx hyN (not_le.mp hxN) (by rwa [dist_comm])
  · simp only [hxN, hyN, ↓reduceIte, sub_zero, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)

lemma extend_forceBound_of_tsupport {t : ℝ} (ht : 0 < t) {U_big : Set Cartesian}
    (hOpenBig : IsOpen U_big) (hSubHalf : U_big ⊆ flatHalfSpace) (hSubBig : flatQ t ⊆ U_big)
    {f : Cartesian → Cartesian} {k : ℕ} {β Bf : ℝ} (hβ₀ : 0 ≤ β) (hBf : 0 ≤ Bf)
    (hf : ForceBound (flatQ t) β f Bf k) (hfSupp : tsupport f ⊆ ball (0 : Cartesian) t) :
    ForceBound U_big β f Bf k := by
  cases k with
  | zero =>
    obtain ⟨hfNonneg, hfMeas, hfAe⟩ := hf
    have hZero : ∀ x ∈ U_big \ flatQ t, f x = 0 := by
      intro x hx
      have hxNotBall : x ∉ ball (0 : Cartesian) t := fun h => hx.2 ⟨hSubHalf hx.1, h⟩
      exact image_eq_zero_of_notMem_tsupport fun h => hxNotBall (hfSupp h)
    refine ⟨hfNonneg, ?_, ?_⟩
    · have hSplit : U_big = flatQ t ∪ (U_big \ flatQ t) := (Set.union_sdiff_cancel hSubBig).symm
      rw [hSplit, aestronglyMeasurable_union_iff]
      refine ⟨hfMeas, aestronglyMeasurable_zero.congr ?_⟩
      exact (ae_restrict_mem (hOpenBig.measurableSet.diff (measurableSet_flatQ t))).mono
        fun x hx => (hZero x hx).symm
    · have hSplit : U_big = flatQ t ∪ (U_big \ flatQ t) := (Set.union_sdiff_cancel hSubBig).symm
      rw [hSplit, ae_restrict_union_iff]
      refine ⟨hfAe, ?_⟩
      filter_upwards [ae_restrict_mem (hOpenBig.measurableSet.diff (measurableSet_flatQ t))] with x hx
      rw [hZero x hx, norm_zero]
      exact hBf
  | succ m =>
    exact extend_holderData_of_tsupport ht hOpenBig hSubHalf hSubBig hβ₀ hf hfSupp

lemma extend_forceLittle_of_tsupport {t : ℝ} (ht : 0 < t) {U_big : Set Cartesian}
    (hOpenBig : IsOpen U_big) (hSubHalf : U_big ⊆ flatHalfSpace) (hSubBig : flatQ t ⊆ U_big)
    {f : Cartesian → Cartesian} {k : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hf : ForceLittle (flatQ t) β f k) (hfSupp : tsupport f ⊆ ball (0 : Cartesian) t) :
    ForceLittle U_big β f k := by
  cases k with
  | zero => trivial
  | succ m => exact extend_littleData_of_tsupport ht hOpenBig hSubHalf hSubBig hβ₀ hf hfSupp

/-! ### Part 2D: Scaled bumps, smooth radial shell cutoffs, and half-box interpolation -/

def unitBump : Cartesian → ℝ :=
  bumpKernel (E := Cartesian) 1 zero_lt_one

private lemma unitBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitBump :=
  bumpKernel_contDiff 1 zero_lt_one

private lemma unitBump_hasCompactSupport : HasCompactSupport unitBump :=
  bumpKernel_hasCompactSupport 1 zero_lt_one

private lemma unitBump_nonneg (x : Cartesian) : 0 ≤ unitBump x :=
  bumpKernel_nonneg 1 zero_lt_one x

private lemma unitBump_integral : ∫ x : Cartesian, unitBump x = 1 :=
  bumpKernel_integral 1 zero_lt_one

private lemma unitBump_tsupport : tsupport unitBump ⊆ closedBall (0 : Cartesian) 1 :=
  (bumpKernel_tsupport 1 zero_lt_one).subset

private lemma unitBump_eq_zero_of_lt {x : Cartesian} (hx : 1 < ‖x‖) : unitBump x = 0 :=
  bumpKernel_eq_zero_of_lt zero_lt_one hx

private lemma measure_map_smul_cartesian {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : Cartesian => r • x) volume = ENNReal.ofReal ((r ^ 3)⁻¹) • volume := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul r).measurable hs, Measure.smul_apply, smul_eq_mul]
  have hPre : (fun x : Cartesian => r • x) ⁻¹' s = r⁻¹ • s := by
    ext x
    simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
  rw [hPre, Measure.addHaar_smul volume r⁻¹ s, finrank_euclideanSpace_fin]
  congr 2
  rw [abs_of_pos (by positivity)]
  field_simp [hr.ne']

private lemma integral_smul_cartesian {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (f : Cartesian → F) (hf : AEStronglyMeasurable f volume) :
    ∫ x : Cartesian, f (r • x) = (r ^ 3)⁻¹ • ∫ y : Cartesian, f y := by
  have hMap := measure_map_smul_cartesian hr
  have hfMap : AEStronglyMeasurable f (Measure.map (fun x : Cartesian => r • x) volume) := by
    rw [hMap]
    exact hf.smul_measure _
  rw [← integral_map (continuous_const_smul r).aemeasurable hfMap, hMap, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

private lemma norm_precompR_le {E₁ E₂ E₃ E'' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖)
    (a : E₁) (B : E'' →L[ℝ] E₂) :
    ‖ContinuousLinearMap.precompR E'' L a B‖ ≤ ‖a‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg B)) fun v => ?_
  calc
    ‖(ContinuousLinearMap.precompR E'' L a B) v‖ = ‖L a (B v)‖ := rfl
    _ ≤ ‖a‖ * ‖B v‖ := hL a (B v)
    _ ≤ ‖a‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg a)
    _ = (‖a‖ * ‖B‖) * ‖v‖ := by ring

private lemma norm_iteratedFDeriv_convolution_right_le :
    ∀ (m : ℕ) {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      [CompleteSpace E₃] (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃),
      (∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖) →
      ∀ {h : Cartesian → E₁} {K : Cartesian → E₂},
        LocallyIntegrable h volume →
        ContDiff ℝ (⊤ : ℕ∞) K → HasCompactSupport K →
        ∀ z : Cartesian,
          Integrable (fun y => ‖h y‖ * ‖iteratedFDeriv ℝ m K (z - y)‖) volume →
          ‖iteratedFDeriv ℝ m (convolution h K L volume) z‖ ≤
            ∫ y : Cartesian, ‖h y‖ * ‖iteratedFDeriv ℝ m K (z - y)‖ := by
  intro m
  induction m with
  | zero =>
    intro E₁ E₂ E₃ _ _ _ _ _ _ _ L hL h K _hLoc _hKcd _hKsupp z hInt
    rw [iteratedFDeriv_zero_eq_comp]
    change ‖(continuousMultilinearCurryFin0 ℝ Cartesian E₃).symm (convolution h K L volume z)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, convolution_def]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ hInt ?_)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact Eventually.of_forall fun y => by
        dsimp only
        rw [norm_iteratedFDeriv_zero]
        exact hL (h y) (K (z - y))
  | succ m ih =>
    intro E₁ E₂ E₃ _ _ _ _ _ _ _ L hL h K hhLoc hKcd hKsupp z hInt
    have hKcd_succ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) :=
      hKcd.fderiv_right (by simp)
    have hKsupp_succ : HasCompactSupport (fderiv ℝ K) := hKsupp.fderiv ℝ
    have hFdEq : fderiv ℝ (convolution h K L volume) =
        convolution h (fderiv ℝ K) (ContinuousLinearMap.precompR Cartesian L) volume := by
      funext z'
      exact (hKsupp.hasFDerivAt_convolution_right L hhLoc (hKcd.of_le (by simp)) z').fderiv
    rw [iteratedFDeriv_succ_eq_comp_right]
    change ‖(continuousMultilinearCurryRightEquiv' ℝ m Cartesian E₃).symm
        (iteratedFDeriv ℝ m (fderiv ℝ (convolution h K L volume)) z)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, hFdEq]
    have hInt' : Integrable (fun y => ‖h y‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ K) (z - y)‖) volume := by
      refine hInt.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hIH := ih (ContinuousLinearMap.precompR Cartesian L) (norm_precompR_le L hL)
      hhLoc hKcd_succ hKsupp_succ z hInt'
    refine hIH.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]

private lemma iteratedFDeriv_convolution_left_scalar_apply :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : Cartesian → F} {K : Cartesian → ℝ},
      ContDiff ℝ m f → HasCompactSupport f →
      Continuous K → HasCompactSupport K →
      ∀ (z : Cartesian) (v : Fin m → Cartesian),
        iteratedFDeriv ℝ m (convolution f K ((ContinuousLinearMap.lsmul ℝ ℝ).flip) volume) z v =
          ∫ y : Cartesian, K (z - y) • iteratedFDeriv ℝ m f y v := by
  intro m
  induction m with
  | zero =>
    intro F _ _ _ f K _ _ _ _ z v
    simp [iteratedFDeriv_zero_apply, convolution_def]
  | succ m ih =>
    intro F _ _ _ f K hf hfsupp hKCont hKSupp z v
    let L₀ : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have hFd : ∀ x : Cartesian,
        fderiv ℝ (convolution f K L₀ volume) x =
          convolution (fderiv ℝ f) K (ContinuousLinearMap.precompL Cartesian L₀) volume x := fun x =>
      (hfsupp.hasFDerivAt_convolution_left L₀ hf1 hKCont.locallyIntegrable x).fderiv
    let w : Cartesian := v (Fin.last m)
    let ev : (Cartesian →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
    have hEvConv : (fun x => fderiv ℝ (convolution f K L₀ volume) x w) =
        convolution (fun y => fderiv ℝ f y w) K L₀ volume := by
      ext x
      rw [hFd x, convolution_def, convolution_def]
      have hSupp : HasCompactSupport
          (fun t => ContinuousLinearMap.precompL Cartesian L₀ (fderiv ℝ f t) (K (x - t))) :=
        HasCompactSupport.of_support_subset_isCompact (hfsupp.fderiv ℝ).isCompact fun t ht =>
          subset_closure fun h0 => ht (by simp [h0])
      have hCont : Continuous
          (fun t => ContinuousLinearMap.precompL Cartesian L₀ (fderiv ℝ f t) (K (x - t))) :=
        ((ContinuousLinearMap.precompL Cartesian L₀).continuous₂.comp
          ((hf1.continuous_fderiv one_ne_zero).prodMk (hKCont.comp (continuous_const.sub continuous_id))))
      have hInt : Integrable _ volume := hCont.integrable_of_hasCompactSupport hSupp
      change ev (∫ t, ContinuousLinearMap.precompL Cartesian L₀ (fderiv ℝ f t) (K (x - t))) = _
      rw [← ev.integral_comp_comm hInt]
      rfl
    have hCD : ContDiff ℝ m (fderiv ℝ (convolution f K L₀ volume)) := by
      have hKLoc : LocallyIntegrable K volume := hKCont.locallyIntegrable
      have hConvCD : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (convolution f K L₀ volume) :=
        hfsupp.contDiff_convolution_left (μ := volume) L₀ hf hKLoc
      exact hConvCD.fderiv_right (by norm_cast)
    have hEvIter := ev.iteratedFDeriv_comp_left (n := (m : WithTop ℕ∞))
      (hCD.contDiffAt (x := z)) (i := m) le_rfl
    have hEvFun : (⇑ev ∘ fderiv ℝ (convolution f K L₀ volume)) =
        convolution (fun y => fderiv ℝ f y w) K L₀ volume := hEvConv
    have hfDerivCD : ContDiff ℝ m (fun y => fderiv ℝ f y w) :=
      ev.contDiff.comp (hf.fderiv_right (by norm_cast))
    have hfDerivSupp : HasCompactSupport (fun y => fderiv ℝ f y w) :=
      HasCompactSupport.of_support_subset_isCompact (hfsupp.fderiv ℝ).isCompact fun y hy =>
        subset_closure fun h0 => hy (by simp [h0])
    have hLHS : iteratedFDeriv ℝ (m + 1) (convolution f K L₀ volume) z v =
        iteratedFDeriv ℝ m (convolution (fun y => fderiv ℝ f y w) K L₀ volume) z (Fin.init v) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      change ev (iteratedFDeriv ℝ m (fderiv ℝ (convolution f K L₀ volume)) z (Fin.init v)) = _
      have h1 := congrArg (fun M => M (Fin.init v)) hEvIter
      change (iteratedFDeriv ℝ m (⇑ev ∘ fderiv ℝ (convolution f K L₀ volume)) z) (Fin.init v) =
        ev (iteratedFDeriv ℝ m (fderiv ℝ (convolution f K L₀ volume)) z (Fin.init v)) at h1
      rw [← h1, hEvFun]
    rw [hLHS, ih hfDerivCD hfDerivSupp hKCont hKSupp z (Fin.init v)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hfEv := ev.iteratedFDeriv_comp_left (n := (m : WithTop ℕ∞))
      ((hf.fderiv_right (by norm_cast)).contDiffAt (x := y)) (i := m) le_rfl
    change K (z - y) • iteratedFDeriv ℝ m (⇑ev ∘ fderiv ℝ f) y (Fin.init v) =
      K (z - y) • iteratedFDeriv ℝ (m + 1) f y v
    rw [hfEv, iteratedFDeriv_succ_eq_comp_right]
    rfl

def scaledBump (r : ℝ) (x : Cartesian) : ℝ :=
  (r ^ 3)⁻¹ * unitBump (r⁻¹ • x)

lemma scaledBump_contDiff {r : ℝ} (_hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (scaledBump r) :=
  contDiff_const.mul (unitBump_contDiff.comp (contDiff_id.const_smul r⁻¹))

lemma scaledBump_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (scaledBump r) ⊆ closedBall (0 : Cartesian) r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra hLt
  have h1 : 1 < ‖r⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (one_lt_inv_mul₀ hr).mpr (not_le.mp hLt)
  exact hx (by simp [scaledBump, unitBump_eq_zero_of_lt h1])

lemma scaledBump_hasCompactSupport {r : ℝ} (hr : 0 < r) : HasCompactSupport (scaledBump r) :=
  (isCompact_closedBall (0 : Cartesian) r).of_isClosed_subset (isClosed_tsupport (scaledBump r))
    (scaledBump_tsupport hr)

lemma scaledBump_nonneg {r : ℝ} (hr : 0 < r) (x : Cartesian) : 0 ≤ scaledBump r x :=
  mul_nonneg (by positivity) (unitBump_nonneg _)

lemma scaledBump_integral {r : ℝ} (hr : 0 < r) : ∫ x : Cartesian, scaledBump r x = 1 := by
  dsimp only [scaledBump]
  rw [integral_const_mul, integral_smul_cartesian (inv_pos.mpr hr) unitBump
    unitBump_contDiff.continuous.aestronglyMeasurable, unitBump_integral, smul_eq_mul, mul_one]
  field_simp [hr.ne']

private lemma iteratedFDeriv_scaledBump_norm {r : ℝ} (hr : 0 < r) (m : ℕ) (x : Cartesian) :
    ‖iteratedFDeriv ℝ m (scaledBump r) x‖ =
      (r ^ 3)⁻¹ * (r⁻¹) ^ m * ‖iteratedFDeriv ℝ m unitBump (r⁻¹ • x)‖ := by
  have hU : iteratedFDeriv ℝ m (fun z : Cartesian => unitBump (r⁻¹ • z)) x =
      (r⁻¹) ^ m • iteratedFDeriv ℝ m unitBump (r⁻¹ • x) :=
    congrFun (iteratedFDeriv_comp_const_smul r⁻¹ (unitBump_contDiff.of_le (by simp))) x
  have hLin : scaledBump r = ⇑(ContinuousLinearMap.lsmul ℝ ℝ (r ^ 3)⁻¹) ∘
      (fun z : Cartesian => unitBump (r⁻¹ • z)) := by
    ext z; simp [scaledBump]
  have hComp := (ContinuousLinearMap.lsmul ℝ ℝ (r ^ 3)⁻¹).iteratedFDeriv_comp_left
    (((unitBump_contDiff.comp (contDiff_id.const_smul r⁻¹)).of_le (by simp)).contDiffAt (x := x))
    (i := m) le_rfl
  change iteratedFDeriv ℝ m (⇑(ContinuousLinearMap.lsmul ℝ ℝ (r ^ 3)⁻¹) ∘
      (fun z : Cartesian => unitBump (r⁻¹ • z))) x =
    (ContinuousLinearMap.lsmul ℝ ℝ (r ^ 3)⁻¹).compContinuousMultilinearMap
      (iteratedFDeriv ℝ m (fun z : Cartesian => unitBump (r⁻¹ • z)) x) at hComp
  rw [← hLin] at hComp
  rw [hComp, hU]
  have hEq : (ContinuousLinearMap.lsmul ℝ ℝ (r ^ 3)⁻¹).compContinuousMultilinearMap
      ((r⁻¹) ^ m • iteratedFDeriv ℝ m unitBump (r⁻¹ • x)) =
      ((r ^ 3)⁻¹ * (r⁻¹) ^ m) • iteratedFDeriv ℝ m unitBump (r⁻¹ • x) := by
    ext v; simp [mul_assoc]
  rw [hEq, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma scaledBump_l1_norm_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ ≤ C * (r⁻¹) ^ m := by
  let C : ℝ := ∫ y : Cartesian, ‖iteratedFDeriv ℝ m unitBump y‖
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C, hC0, fun {r} hr => ?_⟩
  have hInt : AEStronglyMeasurable (fun y : Cartesian => ‖iteratedFDeriv ℝ m unitBump y‖) volume :=
    ((unitBump_contDiff.continuous_iteratedFDeriv (by simp)).norm).aestronglyMeasurable
  have hEq : ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ = C * (r⁻¹) ^ m := by
    calc
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖
          = ∫ x : Cartesian, ((r ^ 3)⁻¹ * (r⁻¹) ^ m) * ‖iteratedFDeriv ℝ m unitBump (r⁻¹ • x)‖ := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            exact iteratedFDeriv_scaledBump_norm hr m x
      _ = ((r ^ 3)⁻¹ * (r⁻¹) ^ m) * ∫ x : Cartesian, ‖iteratedFDeriv ℝ m unitBump (r⁻¹ • x)‖ :=
            integral_const_mul _ _
      _ = ((r ^ 3)⁻¹ * (r⁻¹) ^ m) * (((r⁻¹) ^ 3)⁻¹ * C) := by
            rw [integral_smul_cartesian (inv_pos.mpr hr) _ hInt, smul_eq_mul]
      _ = C * (r⁻¹) ^ m := by
            field_simp [hr.ne']
  exact hEq.le

lemma scaledBump_l2_norm_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      (eLpNorm (iteratedFDeriv ℝ m (scaledBump r)) 2 volume).toReal ≤
        C * r ^ (-(3 / 2 : ℝ) - (m : ℝ)) := by
  have hContU : Continuous (fun y : Cartesian => ‖iteratedFDeriv ℝ m unitBump y‖) :=
    (unitBump_contDiff.continuous_iteratedFDeriv (by simp)).norm
  let I : ℝ := ∫ y : Cartesian, ‖iteratedFDeriv ℝ m unitBump y‖ ^ 2
  refine ⟨Real.sqrt I, Real.sqrt_nonneg I, fun {r} hr => ?_⟩
  have hContR : Continuous (fun x : Cartesian => ‖iteratedFDeriv ℝ m (scaledBump r) x‖) :=
    ((scaledBump_contDiff hr).continuous_iteratedFDeriv (by simp)).norm
  have hPowEq : (r ^ 3)⁻¹ * (r⁻¹) ^ (2 * m) = r ^ (-3 - 2 * (m : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast r 3, ← Real.rpow_natCast r (2 * m),
      ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    have hExp : (-(3 : ℕ) : ℝ) + -(2 * m : ℕ) = -3 - 2 * (m : ℝ) := by
      push_cast; ring
    rw [hExp]
  have hSqEq : ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ ^ 2 =
      (r ^ (-3 - 2 * (m : ℝ))) * I := by
    calc
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ ^ 2
          = ∫ x : Cartesian, (((r ^ 3)⁻¹ * (r⁻¹) ^ m) ^ 2) *
              ‖iteratedFDeriv ℝ m unitBump (r⁻¹ • x)‖ ^ 2 := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [iteratedFDeriv_scaledBump_norm hr m x, mul_pow]
      _ = ((r ^ 3)⁻¹ * (r⁻¹) ^ m) ^ 2 *
            ∫ x : Cartesian, ‖iteratedFDeriv ℝ m unitBump (r⁻¹ • x)‖ ^ 2 :=
            integral_const_mul _ _
      _ = ((r ^ 3)⁻¹ * (r⁻¹) ^ m) ^ 2 * (((r⁻¹) ^ 3)⁻¹ * I) := by
            rw [integral_smul_cartesian (inv_pos.mpr hr) (fun y => ‖iteratedFDeriv ℝ m unitBump y‖ ^ 2)
              (hContU.pow 2).aestronglyMeasurable, smul_eq_mul]
      _ = ((r ^ 3)⁻¹ * (r⁻¹) ^ (2 * m)) * I := by
            have hScale : ((r ^ 3)⁻¹ * (r⁻¹) ^ m) ^ 2 * ((r⁻¹) ^ 3)⁻¹ = (r ^ 3)⁻¹ * (r⁻¹) ^ (2 * m) := by
              rw [mul_pow, ← pow_mul (r⁻¹) m 2, mul_comm m 2]
              simp only [inv_pow, inv_inv]
              field_simp [hr.ne']
            rw [← mul_assoc, hScale]
      _ = r ^ (-3 - 2 * (m : ℝ)) * I := by rw [hPowEq]
  have hELpInt : (∫⁻ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ₑ ^ (2 : ℝ)).toReal =
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hContR.pow 2).aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]
    rfl
  have hELpSq : (eLpNorm (iteratedFDeriv ℝ m (scaledBump r)) 2 volume).toReal =
      Real.sqrt (∫ x : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump r) x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, hELpInt, Real.sqrt_eq_rpow, one_div]
  have hSqrtR : Real.sqrt (r ^ (-3 - 2 * (m : ℝ))) = r ^ (-(3 / 2 : ℝ) - (m : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [hELpSq, hSqEq, Real.sqrt_mul (Real.rpow_nonneg hr.le _), hSqrtR, mul_comm]

def shellCutoff (s t : ℝ) (x : Cartesian) : ℝ :=
  if 0 < t - s then
    let δ := (t - s) / 4
    let r_mid := (s + t) / 2
    convolution (Set.indicator (ball (0 : Cartesian) r_mid) (fun _ => (1 : ℝ)))
      (scaledBump δ) (ContinuousLinearMap.lsmul ℝ ℝ) volume x
  else 0

lemma shellCutoff_contDiff {s t : ℝ} (hst : s < t) :
    ContDiff ℝ (⊤ : ℕ∞) (shellCutoff s t) := by
  have hδ : 0 < (t - s) / 4 := by linarith
  have hFun : shellCutoff s t = convolution (Set.indicator (ball (0 : Cartesian) ((s + t) / 2))
      (fun _ => (1 : ℝ))) (scaledBump ((t - s) / 4)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [shellCutoff, sub_pos.mpr hst]
  rw [hFun]
  have hLoc : LocallyIntegrable (Set.indicator (ball (0 : Cartesian) ((s + t) / 2))
      (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne |>.integrable_indicator
      measurableSet_ball).locallyIntegrable
  exact (scaledBump_hasCompactSupport hδ).contDiff_convolution_right _ hLoc
    (scaledBump_contDiff hδ)

lemma shellCutoff_tsupport {s t : ℝ} (hst : s < t) :
    tsupport (shellCutoff s t) ⊆ closedBall (0 : Cartesian) ((s + 3 * t) / 4) := by
  have hδ : 0 < (t - s) / 4 := by linarith
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra hGt
  have hZero : shellCutoff s t x = 0 := by
    simp only [shellCutoff, sub_pos.mpr hst, ↓reduceIte, convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
    · have hyN : ‖y‖ < (s + t) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hDist : (t - s) / 4 < ‖x - y‖ := by
        have h1 : (s + 3 * t) / 4 < ‖x‖ := not_le.mp hGt
        have := norm_sub_norm_le x y
        linarith
      have hB0 : scaledBump ((t - s) / 4) (x - y) = 0 := by
        by_contra hNe
        have hMem := scaledBump_tsupport hδ (subset_closure hNe)
        rw [mem_closedBall, dist_zero_right] at hMem
        linarith
      simp [hB0]
    · simp [Set.indicator_of_notMem hy]
  exact hx hZero

lemma shellCutoff_tsupport_ball {s t : ℝ} (hst : s < t) :
    tsupport (shellCutoff s t) ⊆ ball (0 : Cartesian) t :=
  (shellCutoff_tsupport hst).trans (closedBall_subset_ball (by linarith))

lemma shellCutoff_hasCompactSupport {s t : ℝ} (hst : s < t) :
    HasCompactSupport (shellCutoff s t) :=
  (isCompact_closedBall (0 : Cartesian) ((s + 3 * t) / 4)).of_isClosed_subset
    (isClosed_tsupport (shellCutoff s t)) (shellCutoff_tsupport hst)

lemma shellCutoff_eq_one {s t : ℝ} (hst : s < t) {x : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s) :
    shellCutoff s t x = 1 := by
  have hδ : 0 < (t - s) / 4 := by linarith
  simp only [shellCutoff, sub_pos.mpr hst, ↓reduceIte, convolution_def]
  have hxN : ‖x‖ ≤ s := by simpa [mem_closedBall, dist_zero_right] using hx
  have hEq : (fun y : Cartesian =>
      (ContinuousLinearMap.lsmul ℝ ℝ) (Set.indicator (ball (0 : Cartesian) ((s + t) / 2))
        (fun _ => (1 : ℝ)) y) (scaledBump ((t - s) / 4) (x - y))) =
      fun y => scaledBump ((t - s) / 4) (x - y) := by
    ext y
    by_cases hy : ‖x - y‖ ≤ (t - s) / 4
    · have hyB : y ∈ ball (0 : Cartesian) ((s + t) / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        calc
          ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ ≤ s + (t - s) / 4 := add_le_add hxN hy
          _ < (s + t) / 2 := by linarith
      rw [Set.indicator_of_mem hyB]
      simp
    · have hB0 : scaledBump ((t - s) / 4) (x - y) = 0 := by
        by_contra hNe
        have hMem := scaledBump_tsupport hδ (subset_closure hNe)
        rw [mem_closedBall, dist_zero_right] at hMem
        exact hy hMem
      simp [hB0]
  rw [hEq, integral_sub_left_eq_self _ volume x, scaledBump_integral hδ]

lemma shellCutoff_bounds {s t : ℝ} (hst : s < t) (x : Cartesian) :
    0 ≤ shellCutoff s t x ∧ shellCutoff s t x ≤ 1 := by
  have hδ : 0 < (t - s) / 4 := by linarith
  simp only [shellCutoff, sub_pos.mpr hst, ↓reduceIte, convolution_def]
  have hBInt : Integrable (fun y => scaledBump ((t - s) / 4) (x - y)) volume :=
    ((scaledBump_contDiff hδ).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((scaledBump_hasCompactSupport hδ).comp_homeomorph (Homeomorph.subLeft x))
  have hInt : Integrable (fun y =>
      Set.indicator (ball (0 : Cartesian) ((s + t) / 2)) (fun _ => (1 : ℝ)) y *
        scaledBump ((t - s) / 4) (x - y)) volume := by
    refine hBInt.mono' (((measurable_const.indicator measurableSet_ball).aestronglyMeasurable.mul
      ((scaledBump_contDiff hδ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (scaledBump_nonneg hδ _)]
    by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
    · rw [Set.indicator_of_mem hy]; simp
    · rw [Set.indicator_of_notMem hy]; simp [scaledBump_nonneg hδ _]
  constructor
  · refine integral_nonneg fun y => ?_
    change 0 ≤ Set.indicator (ball (0 : Cartesian) ((s + t) / 2)) (fun _ => (1 : ℝ)) y *
      scaledBump ((t - s) / 4) (x - y)
    by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
    · rw [Set.indicator_of_mem hy]; simp [scaledBump_nonneg hδ _]
    · rw [Set.indicator_of_notMem hy]; simp
  · calc
      ∫ y : Cartesian, (ContinuousLinearMap.lsmul ℝ ℝ)
          (Set.indicator (ball (0 : Cartesian) ((s + t) / 2)) (fun _ => (1 : ℝ)) y)
          (scaledBump ((t - s) / 4) (x - y))
          ≤ ∫ y : Cartesian, scaledBump ((t - s) / 4) (x - y) := by
            refine integral_mono hInt hBInt fun y => ?_
            change Set.indicator (ball (0 : Cartesian) ((s + t) / 2)) (fun _ => (1 : ℝ)) y *
              scaledBump ((t - s) / 4) (x - y) ≤ scaledBump ((t - s) / 4) (x - y)
            by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
            · rw [Set.indicator_of_mem hy]; simp
            · rw [Set.indicator_of_notMem hy]; simp [scaledBump_nonneg hδ _]
      _ = 1 := by rw [integral_sub_left_eq_self _ volume x, scaledBump_integral hδ]

lemma norm_iteratedFDeriv_shellCutoff_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ}, s < t → ∀ x : Cartesian,
      ‖iteratedFDeriv ℝ m (shellCutoff s t) x‖ ≤ C * (t - s)⁻¹ ^ m := by
  obtain ⟨C₁, hC₁0, hBumpL1⟩ := scaledBump_l1_norm_le m
  refine ⟨C₁ * 4 ^ m, by positivity, fun {s t} hst x => ?_⟩
  have hδ : 0 < (t - s) / 4 := by linarith
  have hFun : shellCutoff s t = convolution (Set.indicator (ball (0 : Cartesian) ((s + t) / 2))
      (fun _ => (1 : ℝ))) (scaledBump ((t - s) / 4)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext z; simp [shellCutoff, sub_pos.mpr hst]
  rw [hFun]
  let h : Cartesian → ℝ := Set.indicator (ball (0 : Cartesian) ((s + t) / 2)) (fun _ => (1 : ℝ))
  have hLoc : LocallyIntegrable h volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne |>.integrable_indicator
      measurableSet_ball).locallyIntegrable
  have hBmInt : Integrable (fun y => ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) (x - y)‖) volume :=
    ((((scaledBump_contDiff hδ).continuous_iteratedFDeriv (by simp)).norm).comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (((scaledBump_hasCompactSupport hδ).iteratedFDeriv m).norm.comp_homeomorph (Homeomorph.subLeft x))
  have hProdInt : Integrable (fun y => ‖h y‖ * ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) (x - y)‖)
      volume := by
    refine hBmInt.mono' ((measurable_const.indicator measurableSet_ball).norm.aestronglyMeasurable.mul
      hBmInt.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    have hyLe : ‖h y‖ ≤ 1 := by
      dsimp only [h]
      by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    exact mul_le_of_le_one_left (norm_nonneg _) hyLe
  have hConv := norm_iteratedFDeriv_convolution_right_le m (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b => by change ‖a * b‖ ≤ _; rw [norm_mul]) hLoc (scaledBump_contDiff hδ)
    (scaledBump_hasCompactSupport hδ) x hProdInt
  have hLe1 : ∫ y : Cartesian, ‖h y‖ * ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) (x - y)‖ ≤
      ∫ y : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) (x - y)‖ := by
    refine integral_mono hProdInt hBmInt fun y => ?_
    have hyLe : ‖h y‖ ≤ 1 := by
      dsimp only [h]
      by_cases hy : y ∈ ball (0 : Cartesian) ((s + t) / 2)
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    exact mul_le_of_le_one_left (norm_nonneg _) hyLe
  have hL1 := hBumpL1 hδ
  rw [← integral_sub_left_eq_self (fun w => ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) w‖)
    volume x] at hL1
  calc
    ‖iteratedFDeriv ℝ m (convolution h (scaledBump ((t - s) / 4)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) x‖
        ≤ ∫ y : Cartesian, ‖iteratedFDeriv ℝ m (scaledBump ((t - s) / 4)) (x - y)‖ := hConv.trans hLe1
    _ ≤ C₁ * (((t - s) / 4)⁻¹) ^ m := hL1
    _ = (C₁ * 4 ^ m) * (t - s)⁻¹ ^ m := by
          have hInv : ((t - s) / 4)⁻¹ = 4 * (t - s)⁻¹ := by field_simp
          rw [hInv, mul_pow]
          ring

lemma holderData_of_global_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Cartesian} (hU : IsOpen U) {g : Cartesian → F} {m : ℕ}
    (hg : ContDiff ℝ (m + 1 : ℕ) g) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {M : ℕ → ℝ} (hM0 : ∀ j ≤ m + 1, 0 ≤ M j)
    (hBd : ∀ j ≤ m + 1, ∀ x : Cartesian, ‖iteratedFDeriv ℝ j g x‖ ≤ M j)
    {d : ℝ} (hd : 0 < d) :
    HolderData U g m β
      (∑ j ∈ Finset.range (m + 1), M j + max (M (m + 1) * d ^ (1 - β)) (2 * M m * d ^ (-β))) := by
  let H := max (M (m + 1) * d ^ (1 - β)) (2 * M m * d ^ (-β))
  have hH0 : 0 ≤ H := le_max_of_le_left (mul_nonneg (hM0 (m + 1) le_rfl) (Real.rpow_nonneg hd.le _))
  let J : ClosedPatchJets U g m :=
    { isOpen := hU
      contDiffOn := (hg.of_le (by exact_mod_cast Nat.le_succ m)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j g
      agree := fun j _ x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm
      continuous := fun j hj =>
        (hg.continuous_iteratedFDeriv (by exact_mod_cast (hj.trans (Nat.le_succ m)))).continuousOn }
  refine ⟨J, M, H, ⟨fun j hj => hM0 j (hj.trans (Nat.le_succ m)), hH0,
    fun j hj x _ => hBd j (hj.trans (Nat.le_succ m)) x, fun x _ y _ hxy => ?_⟩, le_rfl⟩
  change ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ H * dist x y ^ β
  by_cases hDist : dist x y ≤ d
  · have hDiffOn : DifferentiableOn ℝ (iteratedFDeriv ℝ m g) univ :=
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)).differentiableOn
    have hDerivBd : ∀ z ∈ (univ : Set Cartesian), ‖fderivWithin ℝ (iteratedFDeriv ℝ m g) univ z‖ ≤ M (m + 1) := by
      intro z _
      rw [fderivWithin_univ, ← LinearIsometryEquiv.norm_map
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cartesian) F).symm]
      change ‖iteratedFDeriv ℝ (m + 1) g z‖ ≤ M (m + 1)
      exact hBd (m + 1) le_rfl z
    have hLip : ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ M (m + 1) * dist x y := by
      simpa only [dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
        hDiffOn hDerivBd (mem_univ y) (mem_univ x)
    have hDistPos : 0 < dist x y := dist_pos.mpr hxy
    have hPow : dist x y ≤ d ^ (1 - β) * dist x y ^ β := by
      have h1 := Real.rpow_le_rpow dist_nonneg hDist (sub_nonneg.mpr hβ₁)
      calc
        dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = dist x y ^ ((1 - β) + β) := by rw [sub_add_cancel]
        _ = dist x y ^ (1 - β) * dist x y ^ β := Real.rpow_add hDistPos (1 - β) β
        _ ≤ d ^ (1 - β) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _)
    calc
      ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ M (m + 1) * dist x y := hLip
      _ ≤ M (m + 1) * (d ^ (1 - β) * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left hPow (hM0 (m + 1) le_rfl)
      _ = (M (m + 1) * d ^ (1 - β)) * dist x y ^ β := by ring
      _ ≤ H * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  · have hDle : d ≤ dist x y := (not_le.mp hDist).le
    have hPowD : 1 ≤ d ^ (-β) * dist x y ^ β := by
      have h1 : d ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hd.le hDle hβ₀
      have hPos : 0 < d ^ β := Real.rpow_pos_of_pos hd β
      calc
        (1 : ℝ) = d ^ (-β) * d ^ β := by rw [Real.rpow_neg hd.le, inv_mul_cancel₀ hPos.ne']
        _ ≤ d ^ (-β) * dist x y ^ β := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hd.le _)
    have hSub2 : ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ 2 * M m :=
      (norm_sub_le _ _).trans (by linarith [hBd m (Nat.le_succ m) x, hBd m (Nat.le_succ m) y])
    calc
      ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ 2 * M m := hSub2
      _ ≤ (2 * M m) * (d ^ (-β) * dist x y ^ β) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) (hM0 m (Nat.le_succ m))) hPowD
      _ = (2 * M m * d ^ (-β)) * dist x y ^ β := by ring
      _ ≤ H * dist x y ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

lemma holderData_shellCutoff (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set Cartesian}, IsOpen U → ∀ {s t : ℝ}, s < t →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 →
      HolderData U (shellCutoff s t) m β (C * (1 + (t - s)⁻¹) ^ (m + 1)) := by
  choose C_fn hC_nn hC_bd using norm_iteratedFDeriv_shellCutoff_le
  let C₀ := Finset.sup (Finset.range (m + 2)) (fun j => (⟨C_fn j, hC_nn j⟩ : NNReal))
  let C : ℝ := ((m : ℝ) + 1) * (C₀ : ℝ) + 2 * (C₀ : ℝ)
  have hC0_nn : 0 ≤ (C₀ : ℝ) := NNReal.coe_nonneg C₀
  have hC_pos : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) hC0_nn) (mul_nonneg (by norm_num) hC0_nn)
  refine ⟨C, hC_pos, fun {U} hU {s t} hst {β} hβ₀ hβ₁ => ?_⟩
  have hC_le : ∀ j ≤ m + 1, C_fn j ≤ (C₀ : ℝ) := fun j hj => by
    have hMem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => (⟨C_fn i, hC_nn i⟩ : NNReal)) hMem)
  let r_inv : ℝ := 1 + (t - s)⁻¹
  have hGapPos : 0 < t - s := sub_pos.mpr hst
  have hr1 : 1 ≤ r_inv := by dsimp only [r_inv]; linarith [inv_pos.mpr hGapPos]
  have hInvLe : (t - s)⁻¹ ≤ r_inv := by dsimp only [r_inv]; linarith
  let M : ℕ → ℝ := fun j => (C₀ : ℝ) * (t - s)⁻¹ ^ j
  have hM0 : ∀ j ≤ m + 1, 0 ≤ M j := fun _ _ =>
    mul_nonneg hC0_nn (pow_nonneg (inv_nonneg.mpr hGapPos.le) _)
  have hBd : ∀ j ≤ m + 1, ∀ x : Cartesian, ‖iteratedFDeriv ℝ j (shellCutoff s t) x‖ ≤ M j := by
    intro j hj x
    exact (hC_bd j hst x).trans (mul_le_mul_of_nonneg_right (hC_le j hj) (by positivity))
  let d : ℝ := min 1 (t - s)
  have hd : 0 < d := lt_min zero_lt_one hGapPos
  have hd_le1 : d ≤ 1 := min_le_left _ _
  have hd_leGap : d ≤ t - s := min_le_right _ _
  have hd_inv : d⁻¹ ≤ r_inv := by
    rw [inv_le_comm₀ hd (by linarith)]
    exact le_min (inv_le_one_of_one_le₀ hr1)
      (by
        dsimp only [r_inv]
        calc
          (1 + (t - s)⁻¹)⁻¹ ≤ ((t - s)⁻¹)⁻¹ :=
              (inv_le_inv₀ (by linarith) (inv_pos.mpr hGapPos)).mpr (by linarith)
          _ = t - s := inv_inv _)
  have hGlob := holderData_of_global_contDiff hU ((shellCutoff_contDiff hst).of_le (by simp)) hβ₀ hβ₁
    hM0 hBd hd
  refine holderData_mono hGlob ?_
  have hSumLe : ∑ j ∈ Finset.range (m + 1), M j ≤ ((m : ℝ) + 1) * (C₀ : ℝ) * r_inv ^ (m + 1) := by
    calc
      ∑ j ∈ Finset.range (m + 1), M j
          ≤ ∑ _j ∈ Finset.range (m + 1), (C₀ : ℝ) * r_inv ^ (m + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjLe : j ≤ m + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)
            refine mul_le_mul_of_nonneg_left ?_ hC0_nn
            calc
              (t - s)⁻¹ ^ j ≤ r_inv ^ j := pow_le_pow_left₀ (by positivity) hInvLe j
              _ ≤ r_inv ^ (m + 1) := pow_le_pow_right₀ hr1 hjLe
      _ = ((m : ℝ) + 1) * (C₀ : ℝ) * r_inv ^ (m + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h1 : M (m + 1) * d ^ (1 - β) ≤ (C₀ : ℝ) * r_inv ^ (m + 1) := by
    have hPow : d ^ (1 - β) ≤ 1 := Real.rpow_le_one hd.le hd_le1 (sub_nonneg.mpr hβ₁)
    calc
      M (m + 1) * d ^ (1 - β) ≤ M (m + 1) * 1 := mul_le_mul_of_nonneg_left hPow (hM0 (m + 1) le_rfl)
      _ = (C₀ : ℝ) * (t - s)⁻¹ ^ (m + 1) := mul_one _
      _ ≤ (C₀ : ℝ) * r_inv ^ (m + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hInvLe (m + 1)) hC0_nn
  have h2 : 2 * M m * d ^ (-β) ≤ 2 * (C₀ : ℝ) * r_inv ^ (m + 1) := by
    have hPow : d ^ (-β) ≤ r_inv := by
      rw [Real.rpow_neg hd.le]
      calc
        (d ^ β)⁻¹ ≤ (d ^ (1 : ℝ))⁻¹ := by
            refine (inv_le_inv₀ (Real.rpow_pos_of_pos hd β) (by simpa using hd)).mpr ?_
            exact Real.rpow_le_rpow_of_exponent_ge hd hd_le1 hβ₁
        _ = d⁻¹ := by simp
        _ ≤ r_inv := hd_inv
    calc
      2 * M m * d ^ (-β) ≤ 2 * M m * r_inv :=
          mul_le_mul_of_nonneg_left hPow (mul_nonneg (by norm_num) (hM0 m (Nat.le_succ m)))
      _ = 2 * (C₀ : ℝ) * ((t - s)⁻¹ ^ m * r_inv) := by dsimp only [M]; ring
      _ ≤ 2 * (C₀ : ℝ) * (r_inv ^ m * r_inv) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hInvLe m) (by linarith)) (mul_nonneg (by norm_num) hC0_nn)
      _ = 2 * (C₀ : ℝ) * r_inv ^ (m + 1) := by rw [← pow_succ]
  have hMaxLe : max (M (m + 1) * d ^ (1 - β)) (2 * M m * d ^ (-β)) ≤
      2 * (C₀ : ℝ) * r_inv ^ (m + 1) := by
    have hP0 : 0 ≤ (C₀ : ℝ) * r_inv ^ (m + 1) :=
      mul_nonneg hC0_nn (pow_nonneg (by linarith [hr1]) (m + 1))
    have h1' : M (m + 1) * d ^ (1 - β) ≤ 2 * (C₀ : ℝ) * r_inv ^ (m + 1) :=
      h1.trans (calc
        (C₀ : ℝ) * r_inv ^ (m + 1) = 1 * ((C₀ : ℝ) * r_inv ^ (m + 1)) := (one_mul _).symm
        _ ≤ 2 * ((C₀ : ℝ) * r_inv ^ (m + 1)) := mul_le_mul_of_nonneg_right one_le_two hP0
        _ = 2 * (C₀ : ℝ) * r_inv ^ (m + 1) := by ring)
    exact max_le h1' h2
  dsimp only [C]
  calc
    ∑ j ∈ Finset.range (m + 1), M j + max (M (m + 1) * d ^ (1 - β)) (2 * M m * d ^ (-β))
        ≤ ((m : ℝ) + 1) * (C₀ : ℝ) * r_inv ^ (m + 1) + 2 * (C₀ : ℝ) * r_inv ^ (m + 1) :=
          add_le_add hSumLe hMaxLe
    _ = (((m : ℝ) + 1) * (C₀ : ℝ) + 2 * (C₀ : ℝ)) * (1 + (t - s)⁻¹) ^ (m + 1) := by
          dsimp only [r_inv]; ring

private lemma contDiff_smul_of_tsupport {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Cartesian} (hU : IsOpen U) {η : Cartesian → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupp : tsupport η ⊆ U) {w : Cartesian → F} {k : ℕ} (hw : ContDiffOn ℝ k w U) :
    ContDiff ℝ k (fun y => η y • w y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · have hηAt : ContDiffAt ℝ k η y := (hη.of_le (by simp)).contDiffAt
    have hwAt : ContDiffAt ℝ k w y := hw.contDiffAt (hU.mem_nhds hy)
    exact hηAt.smul hwAt
  · have hyNot : y ∉ tsupport η := fun h => hy (hSupp h)
    have hEv : (fun z => η z • w z) =ᶠ[𝓝 y] (0 : Cartesian → F) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hyNot] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      rfl
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hEv

lemma halfBox_interpolation_core (m : ℕ) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {t l : ℝ}, 0 < t → 0 < l → 8 * l ≤ t →
      ∀ {w : Cartesian → F}, ContDiffOn ℝ m w (flatQ t) → MemLp w 2 (volume.restrict (flatQ t)) →
      ∀ {x : Cartesian}, x ∈ closure (flatQ t) →
      let z := (1 - 3 * l / t) • x + ((3 / 2 : ℝ) * l) • basis3 2
      dist x z ≤ (9 / 2 : ℝ) * l ∧ closedBall z l ⊆ flatQ t ∧
        ∃ W_val : SpatialJet Cartesian F m,
          ‖W_val - iteratedFDeriv ℝ m w z‖ ≤
            ∫ y : Cartesian, scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖ ∧
          ‖W_val‖ ≤ C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w := by
  obtain ⟨C_l2, hCl2_0, hBumpL2⟩ := scaledBump_l2_norm_le m
  refine ⟨C_l2, hCl2_0, fun {F} _ _ _ {t l} ht hl hlt {w} hw hwL2 {x} hx => ?_⟩
  intro z
  have hxClos := (mem_closure_flatQ_iff ht).mp hx
  have hDistXZ : dist x z ≤ (9 / 2 : ℝ) * l := by
    have hDiff : x - z = (3 * l / t) • x - ((3 / 2 : ℝ) * l) • basis3 2 := by
      dsimp only [z]; module
    rw [dist_eq_norm, hDiff]
    calc
      ‖(3 * l / t) • x - ((3 / 2 : ℝ) * l) • basis3 2‖
          ≤ ‖(3 * l / t) • x‖ + ‖((3 / 2 : ℝ) * l) • basis3 2‖ := norm_sub_le _ _
      _ = (3 * l / t) * ‖x‖ + ((3 / 2 : ℝ) * l) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), norm_basis3]
      _ ≤ (3 * l / t) * t + (3 / 2 : ℝ) * l := by
          nlinarith [show 0 ≤ 3 * l / t by positivity, hxClos.2]
      _ = (9 / 2 : ℝ) * l := by field_simp [ht.ne']; ring
  have hBallSub : closedBall z ((5 / 4 : ℝ) * l) ⊆ flatQ t := by
    intro y hy
    have hyZ : ‖y - z‖ ≤ (5 / 4 : ℝ) * l := by simpa [mem_closedBall, dist_eq_norm] using hy
    refine ⟨?_, ?_⟩
    · change 0 < y 2
      have hY2 : |(y - z) 2| ≤ ‖y - z‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 2
      have hZ2 : (3 / 2 : ℝ) * l ≤ z 2 := by
        dsimp only [z]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basis3_apply, ↓reduceIte, mul_one]
        have h1 : 0 ≤ (1 - 3 * l / t) * x 2 := mul_nonneg (by
          rw [sub_nonneg, div_le_one ht]; linarith) hxClos.1
        linarith
      have hy2Sub : y 2 = z 2 + (y - z) 2 := by simp [PiLp.sub_apply]
      linarith [neg_abs_le ((y - z) 2)]
    · rw [Metric.mem_ball, dist_zero_right]
      have hZNorm : ‖z‖ ≤ t - (3 / 2 : ℝ) * l := by
        dsimp only [z]
        have hCo : 0 ≤ 1 - 3 * l / t := by rw [sub_nonneg, div_le_one ht]; linarith
        calc
          ‖(1 - 3 * l / t) • x + ((3 / 2 : ℝ) * l) • basis3 2‖
              ≤ ‖(1 - 3 * l / t) • x‖ + ‖((3 / 2 : ℝ) * l) • basis3 2‖ := norm_add_le _ _
          _ = (1 - 3 * l / t) * ‖x‖ + (3 / 2 : ℝ) * l := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hCo, Real.norm_of_nonneg (by positivity),
                norm_basis3, mul_one]
          _ ≤ (1 - 3 * l / t) * t + (3 / 2 : ℝ) * l := by nlinarith [hxClos.2]
          _ = t - (3 / 2 : ℝ) * l := by field_simp [ht.ne']; ring
      calc
        ‖y‖ = ‖z + (y - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ < t := by linarith
  have hBallSubL : closedBall z l ⊆ flatQ t :=
    (closedBall_subset_closedBall (by linarith)).trans hBallSub
  refine ⟨hDistXZ, hBallSubL, ?_⟩
  let η : Cartesian → ℝ := fun y => shellCutoff ((17 / 16 : ℝ) * l) ((5 / 4 : ℝ) * l) (y - z)
  have hηCD : ContDiff ℝ (⊤ : ℕ∞) η :=
    (shellCutoff_contDiff (by linarith : (17 / 16 : ℝ) * l < (5 / 4 : ℝ) * l)).comp
      (contDiff_id.sub contDiff_const)
  have hηSupp : tsupport η ⊆ closedBall z ((5 / 4 : ℝ) * l) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hOut
    have hZOut : y - z ∉ tsupport (shellCutoff ((17 / 16 : ℝ) * l) ((5 / 4 : ℝ) * l)) := by
      intro hMem
      have hSub := shellCutoff_tsupport_ball (by linarith : (17 / 16 : ℝ) * l < (5 / 4 : ℝ) * l) hMem
      rw [Metric.mem_ball, dist_zero_right] at hSub
      rw [mem_closedBall, dist_eq_norm] at hOut
      exact hOut hSub.le
    dsimp only [η] at hy
    exact hy (image_eq_zero_of_notMem_tsupport hZOut)
  have hηSuppQ : tsupport η ⊆ flatQ t := hηSupp.trans hBallSub
  have hηOne : ∀ y ∈ closedBall z ((17 / 16 : ℝ) * l), η y = 1 := fun y hy =>
    shellCutoff_eq_one (by linarith : (17 / 16 : ℝ) * l < (5 / 4 : ℝ) * l)
      (by simpa [mem_closedBall, dist_eq_norm, dist_zero_right] using hy)
  let w_loc : Cartesian → F := fun y => η y • w y
  have hwLocCD : ContDiff ℝ m w_loc :=
    contDiff_smul_of_tsupport (isOpen_flatQ t) hηCD hηSuppQ hw
  have hwLocSupp : HasCompactSupport w_loc :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall z ((5 / 4 : ℝ) * l)).of_isClosed_subset (isClosed_tsupport η) hηSupp)
      fun y hy => subset_closure fun h0 => hy (by simp [w_loc, h0])
  let w_ext : Cartesian → F := Set.indicator (flatQ t) w
  let L₀ : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let W_l : Cartesian → F := convolution w_ext (scaledBump l) L₀ volume
  let W_loc_l : Cartesian → F := convolution w_loc (scaledBump l) L₀ volume
  refine ⟨iteratedFDeriv ℝ m W_l z, ?_, ?_⟩
  · have hEqNear : W_l =ᶠ[𝓝 z] W_loc_l := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 16))]
        with y' hy'
      dsimp only [W_l, W_loc_l, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : ‖y' - y‖ ≤ l
      · have hyZ : y ∈ closedBall z ((17 / 16 : ℝ) * l) := by
          rw [mem_closedBall, dist_eq_norm]
          have hy'N : ‖y' - z‖ < l / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
          calc
            ‖y - z‖ = ‖(y' - z) - (y' - y)‖ := by congr 1; abel
            _ ≤ ‖y' - z‖ + ‖y' - y‖ := norm_sub_le _ _
            _ ≤ l / 16 + l := add_le_add hy'N.le hy
            _ = (17 / 16 : ℝ) * l := by ring
        have hyQ : y ∈ flatQ t := hBallSub (closedBall_subset_closedBall (by linarith) hyZ)
        simp only [w_ext, Set.indicator_of_mem hyQ, w_loc, hηOne y hyZ, one_smul]
      · have hB0 : scaledBump l (y' - y) = 0 := by
          by_contra hNe
          exact hy (by simpa [mem_closedBall, dist_zero_right] using scaledBump_tsupport hl (subset_closure hNe))
        simp [L₀, hB0]
    rw [iteratedFDeriv_eq_of_eventuallyEq hEqNear m]
    have hLocAgree : ∀ y ∈ ball z ((17 / 16 : ℝ) * l),
        iteratedFDeriv ℝ m w_loc y = iteratedFDeriv ℝ m w y := by
      intro y hy
      have hEv : w_loc =ᶠ[𝓝 y] w := by
        filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
        simp [w_loc, hηOne y' (ball_subset_closedBall hy')]
      exact iteratedFDeriv_eq_of_eventuallyEq hEv m
    refine ContinuousMultilinearMap.opNorm_le_bound
      (integral_nonneg fun y => mul_nonneg (scaledBump_nonneg hl _)
        (norm_nonneg (iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y))) ?_
    intro v
    have hDiffApply : (iteratedFDeriv ℝ m W_loc_l z - iteratedFDeriv ℝ m w z) v =
        ∫ y : Cartesian, scaledBump l (z - y) • (iteratedFDeriv ℝ m w y v - iteratedFDeriv ℝ m w z v) := by
      rw [sub_apply,
        iteratedFDeriv_convolution_left_scalar_apply m hwLocCD hwLocSupp
          (scaledBump_contDiff hl).continuous (scaledBump_hasCompactSupport hl) z v]
      have hConstInt : ∫ y : Cartesian, scaledBump l (z - y) • iteratedFDeriv ℝ m w z v =
          iteratedFDeriv ℝ m w z v := by
        rw [integral_smul_const, integral_sub_left_eq_self _ volume z, scaledBump_integral hl, one_smul]
      have hSubInt1 : Integrable (fun y => scaledBump l (z - y) • iteratedFDeriv ℝ m w_loc y v) volume :=
        let hWLocIterSupp : HasCompactSupport (iteratedFDeriv ℝ m w_loc) := hwLocSupp.iteratedFDeriv m
        (((scaledBump_contDiff hl).continuous.comp (continuous_const.sub continuous_id)).smul
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Cartesian) F v).continuous.comp
            (hwLocCD.continuous_iteratedFDeriv le_rfl))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hWLocIterSupp.isCompact
            fun y hy => subset_closure fun h0 => hy (by
              change scaledBump l (z - y) • (iteratedFDeriv ℝ m w_loc y) v = 0
              rw [h0, zero_apply, smul_zero]))
      have hSubInt2 : Integrable (fun y => scaledBump l (z - y) • iteratedFDeriv ℝ m w z v) volume :=
        ((scaledBump_contDiff hl).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          ((scaledBump_hasCompactSupport hl).comp_homeomorph (Homeomorph.subLeft z)) |>.smul_const _
      have hSwap : (fun y : Cartesian => scaledBump l (z - y) • iteratedFDeriv ℝ m w_loc y v) =
          fun y => scaledBump l (z - y) • iteratedFDeriv ℝ m w y v := by
        ext y
        by_cases hy : ‖z - y‖ ≤ l
        · have hyBall : y ∈ ball z ((17 / 16 : ℝ) * l) := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm]; linarith
          rw [hLocAgree y hyBall]
        · have hB0 : scaledBump l (z - y) = 0 := by
            by_contra hNe
            exact hy (by simpa [mem_closedBall, dist_zero_right] using scaledBump_tsupport hl (subset_closure hNe))
          simp [hB0]
      calc
        (∫ y : Cartesian, scaledBump l (z - y) • iteratedFDeriv ℝ m w_loc y v) -
            iteratedFDeriv ℝ m w z v
            = (∫ y : Cartesian, scaledBump l (z - y) • iteratedFDeriv ℝ m w y v) -
                ∫ y : Cartesian, scaledBump l (z - y) • iteratedFDeriv ℝ m w z v := by
                  rw [hSwap, hConstInt]
        _ = ∫ y : Cartesian, (scaledBump l (z - y) • iteratedFDeriv ℝ m w y v -
                scaledBump l (z - y) • iteratedFDeriv ℝ m w z v) :=
              (integral_sub (hSubInt1.congr (Eventually.of_forall (congrFun hSwap))) hSubInt2).symm
        _ = ∫ y : Cartesian, scaledBump l (z - y) •
                (iteratedFDeriv ℝ m w y v - iteratedFDeriv ℝ m w z v) := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [smul_sub]
    rw [hDiffApply]
    have hNormInt : Integrable (fun y => scaledBump l (z - y) *
        ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖) volume := by
      have hEq2 : (fun y : Cartesian => scaledBump l (z - y) *
          ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖) =
          fun y => scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w_loc y‖ := by
        ext y
        by_cases hy : ‖z - y‖ ≤ l
        · have hyBall : y ∈ ball z ((17 / 16 : ℝ) * l) := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm]; linarith
          rw [hLocAgree y hyBall]
        · have hB0 : scaledBump l (z - y) = 0 := by
            by_contra hNe
            exact hy (by simpa [mem_closedBall, dist_zero_right] using scaledBump_tsupport hl (subset_closure hNe))
          simp [hB0]
      rw [hEq2]
      exact (((scaledBump_contDiff hl).continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.sub (hwLocCD.continuous_iteratedFDeriv le_rfl)).norm).integrable_of_hasCompactSupport
        (((scaledBump_hasCompactSupport hl).comp_homeomorph (Homeomorph.subLeft z)).mul_right)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hNormInt.mul_const (∏ i : Fin m, ‖v i‖)) (Eventually.of_forall fun y => ?_)).trans_eq
        (integral_mul_const _ _)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hl _)]
    have hOp : ‖iteratedFDeriv ℝ m w y v - iteratedFDeriv ℝ m w z v‖ ≤
        ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖ * ∏ i : Fin m, ‖v i‖ := by
      rw [← sub_apply]
      exact ((iteratedFDeriv ℝ m w y - iteratedFDeriv ℝ m w z).le_opNorm v).trans_eq
        (by rw [norm_sub_rev])
    calc
      scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w y v - iteratedFDeriv ℝ m w z v‖
          ≤ scaledBump l (z - y) * (‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖ * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul_of_nonneg_left hOp (scaledBump_nonneg hl _)
      _ = scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖ * ∏ i : Fin m, ‖v i‖ := by
            ring
  · have hwExtMemLp : MemLp w_ext 2 volume :=
      ⟨(aestronglyMeasurable_indicator_iff (measurableSet_flatQ t)).mpr hwL2.aestronglyMeasurable,
        by
          rw [show w_ext = Set.indicator (flatQ t) w from rfl,
            eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_flatQ t)]
          exact hwL2.eLpNorm_lt_top⟩
    have hWExtLoc : LocallyIntegrable w_ext volume := hwExtMemLp.locallyIntegrable (by norm_num)
    have hK_mMemLp : MemLp (fun y : Cartesian => iteratedFDeriv ℝ m (scaledBump l) (z - y)) 2 volume :=
      ((((scaledBump_contDiff hl).continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
        (((scaledBump_hasCompactSupport hl).iteratedFDeriv m).comp_homeomorph
          (Homeomorph.subLeft z)))
    have hProdInt : Integrable (fun y => ‖w_ext y‖ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖) volume := by
      have h1 := hwExtMemLp.norm
      have h2 := hK_mMemLp.norm
      exact h1.integrable_mul h2
    have hL₀ : ∀ (a : F) (b : ℝ), ‖L₀ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b => by
      dsimp only [L₀, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
      rw [norm_smul, mul_comm]
    have hConvBd := norm_iteratedFDeriv_convolution_right_le m L₀ hL₀
      hWExtLoc (scaledBump_contDiff hl) (scaledBump_hasCompactSupport hl) z hProdInt
    have hIntToLInt : ∫ y : Cartesian, ‖w_ext y‖ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖ =
        (∫⁻ y : Cartesian, ‖w_ext y‖ₑ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖ₑ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _)) hProdInt.aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hCS : ∫⁻ y : Cartesian, ‖w_ext y‖ₑ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖ₑ ≤
        eLpNorm w_ext 2 volume * eLpNorm (fun y => iteratedFDeriv ℝ m (scaledBump l) (z - y)) 2 volume := by
      have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hwExtMemLp.aestronglyMeasurable.enorm hK_mMemLp.aestronglyMeasurable.enorm
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
      dsimp only [Pi.mul_apply] at hC
      simpa only [ENNReal.toReal_ofNat, one_div] using hC
    have hELpShift : eLpNorm (fun y : Cartesian => iteratedFDeriv ℝ m (scaledBump l) (z - y)) 2 volume =
        eLpNorm (iteratedFDeriv ℝ m (scaledBump l)) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      rw [lintegral_sub_left_eq_self (fun w => ‖iteratedFDeriv ℝ m (scaledBump l) w‖ₑ ^ (2 : ℝ)) z]
    have hELpW : eLpNorm w_ext 2 volume = eLpNorm w 2 (volume.restrict (flatQ t)) := by
      simp only [w_ext, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_flatQ t)]
    have hWFin : eLpNorm w 2 (volume.restrict (flatQ t)) ≠ ⊤ := hwL2.eLpNorm_ne_top
    have hKFin : eLpNorm (iteratedFDeriv ℝ m (scaledBump l)) 2 volume ≠ ⊤ := by
      rw [← hELpShift]; exact hK_mMemLp.eLpNorm_ne_top
    have hRealLe : ∫ y : Cartesian, ‖w_ext y‖ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖ ≤
        l2Norm (flatQ t) w * (eLpNorm (iteratedFDeriv ℝ m (scaledBump l)) 2 volume).toReal := by
      rw [hIntToLInt]
      calc
        (∫⁻ y : Cartesian, ‖w_ext y‖ₑ * ‖iteratedFDeriv ℝ m (scaledBump l) (z - y)‖ₑ).toReal
            ≤ (eLpNorm w_ext 2 volume *
                eLpNorm (fun y => iteratedFDeriv ℝ m (scaledBump l) (z - y)) 2 volume).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top (by rwa [hELpW]) (by rwa [hELpShift])) hCS
        _ = (eLpNorm w 2 (volume.restrict (flatQ t))).toReal *
              (eLpNorm (iteratedFDeriv ℝ m (scaledBump l)) 2 volume).toReal := by
            rw [hELpW, hELpShift, ENNReal.toReal_mul]
    exact hConvBd.trans (hRealLe.trans (by
      calc
        l2Norm (flatQ t) w * (eLpNorm (iteratedFDeriv ℝ m (scaledBump l)) 2 volume).toReal
            ≤ l2Norm (flatQ t) w * (C_l2 * l ^ (-(3 / 2 : ℝ) - (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (hBumpL2 hl) ENNReal.toReal_nonneg
        _ = C_l2 * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w := by ring))

private lemma halfBox_approx_le_of_ball_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t l : ℝ} (hl : 0 < l) {w : Cartesian → F} {m k : ℕ} (hm : m ≤ k)
    (J : ClosedPatchJets (flatQ t) w k) {z : Cartesian} (hBallSub : closedBall z l ⊆ flatQ t)
    {M_err : ℝ} (hM0 : 0 ≤ M_err)
    (hBound : ∀ y ∈ closedBall z l, ‖J.jet m z - J.jet m y‖ ≤ M_err) :
    ∫ y : Cartesian, scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖ ≤ M_err := by
  have hzMemQ : z ∈ flatQ t := hBallSub (mem_closedBall_self hl.le)
  let φ : Cartesian → ℝ := Set.indicator (closedBall z l) (fun y => ‖J.jet m z - J.jet m y‖)
  have hEq : (fun y : Cartesian =>
      scaledBump l (z - y) * ‖iteratedFDeriv ℝ m w z - iteratedFDeriv ℝ m w y‖) =
      fun y => scaledBump l (z - y) * φ y := by
    ext y
    by_cases hy : y ∈ closedBall z l
    · have hyQ : y ∈ flatQ t := hBallSub hy
      dsimp only [φ]
      rw [Set.indicator_of_mem hy,
        ← iteratedFDerivWithin_of_isOpen m (isOpen_flatQ t) hzMemQ, ← J.agree m hm hzMemQ,
        ← iteratedFDerivWithin_of_isOpen m (isOpen_flatQ t) hyQ, ← J.agree m hm hyQ]
    · have hB0 : scaledBump l (z - y) = 0 := by
        by_contra hNe
        have hMem := scaledBump_tsupport hl (subset_closure hNe)
        rw [mem_closedBall, dist_zero_right] at hMem
        exact hy (by simpa [mem_closedBall, dist_comm, dist_eq_norm] using hMem)
      simp [hB0]
  rw [hEq]
  have hContJ : ContinuousOn (fun y => ‖J.jet m z - J.jet m y‖) (closedBall z l) :=
    (continuousOn_const.sub ((J.continuous m hm).mono (hBallSub.trans subset_closure))).norm
  have hPhiMeas : AEStronglyMeasurable φ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
      (hContJ.aestronglyMeasurable measurableSet_closedBall)
  have hBInt : Integrable (fun y => scaledBump l (z - y) * M_err) volume :=
    ((scaledBump_contDiff hl).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((scaledBump_hasCompactSupport hl).comp_homeomorph (Homeomorph.subLeft z)) |>.mul_const M_err
  have hInt1 : Integrable (fun y => scaledBump l (z - y) * φ y) volume := by
    refine hBInt.mono' (((scaledBump_contDiff hl).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hPhiMeas)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (scaledBump_nonneg hl _)]
    have hPhiLe : ‖φ y‖ ≤ M_err := by
      dsimp only [φ]
      by_cases hy : y ∈ closedBall z l
      · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_norm]
        exact hBound y hy
      · simp only [Set.indicator_of_notMem hy, norm_zero]
        exact hM0
    exact mul_le_mul_of_nonneg_left hPhiLe (scaledBump_nonneg hl _)
  calc
    ∫ y : Cartesian, scaledBump l (z - y) * φ y
        ≤ ∫ y : Cartesian, scaledBump l (z - y) * M_err := by
          refine integral_mono hInt1 hBInt fun y => ?_
          refine mul_le_mul_of_nonneg_left ?_ (scaledBump_nonneg hl _)
          dsimp only [φ]
          by_cases hy : y ∈ closedBall z l
          · rw [Set.indicator_of_mem hy]; exact hBound y hy
          · rw [Set.indicator_of_notMem hy]; exact hM0
    _ = (∫ y : Cartesian, scaledBump l (z - y)) * M_err := integral_mul_const _ _
    _ = M_err := by rw [integral_sub_left_eq_self _ volume z, scaledBump_integral hl, one_mul]

lemma halfBox_interpolation_top (m : ℕ) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {t l β B : ℝ}, 0 < t → 0 < l → 8 * l ≤ t → 0 ≤ β →
      ∀ {w : Cartesian → F} (J : ClosedPatchJets (flatQ t) w m),
      HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
      ∀ {x : Cartesian}, x ∈ closure (flatQ t) →
      ‖J.jet m x‖ ≤ ((9 / 2 : ℝ) ^ β + 1) * l ^ β * flatHolderSemi J β +
        C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w := by
  obtain ⟨C_int, hC0, hCore⟩ := halfBox_interpolation_core m
  refine ⟨C_int, hC0, fun {F} _ _ _ {t l β B} ht hl hlt hβ₀ {w} J hJ hwL2 {x} hx => ?_⟩
  obtain ⟨hDistXZ, hBallSub, W_val, hApprox, hL2⟩ := hCore ht hl hlt J.contDiffOn hwL2 hx
  let z := (1 - 3 * l / t) • x + ((3 / 2 : ℝ) * l) • basis3 2
  have hzMemQ : z ∈ flatQ t := hBallSub (mem_closedBall_self hl.le)
  have hDiffXZ : ‖J.jet m x - J.jet m z‖ ≤ flatHolderSemi J β * ((9 / 2 : ℝ) * l) ^ β := by
    have h1 := norm_jet_sub_le_flatHolderSemi J hJ hx (subset_closure hzMemQ)
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀)
      (flatHolderSemi_nonneg J hJ))
  have hAppLe : ‖W_val - J.jet m z‖ ≤ flatHolderSemi J β * l ^ β := by
    rw [J.agree m le_rfl hzMemQ, iteratedFDerivWithin_of_isOpen m (isOpen_flatQ t) hzMemQ]
    refine hApprox.trans (halfBox_approx_le_of_ball_bound hl le_rfl J hBallSub
      (mul_nonneg (flatHolderSemi_nonneg J hJ) (Real.rpow_nonneg hl.le _)) fun y hy => ?_)
    have h1 := norm_jet_sub_le_flatHolderSemi J hJ (subset_closure hzMemQ) (subset_closure (hBallSub hy))
    have hyDist : dist z y ≤ l := by simpa [mem_closedBall, dist_comm] using hy
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hyDist hβ₀)
      (flatHolderSemi_nonneg J hJ))
  have hTri : ‖J.jet m x‖ ≤ ‖J.jet m x - J.jet m z‖ + ‖W_val - J.jet m z‖ + ‖W_val‖ := by
    calc
      ‖J.jet m x‖ = ‖(J.jet m x - J.jet m z) - (W_val - J.jet m z) + W_val‖ := by
          congr 1; abel
      _ ≤ ‖(J.jet m x - J.jet m z) - (W_val - J.jet m z)‖ + ‖W_val‖ := norm_add_le _ _
      _ ≤ ‖J.jet m x - J.jet m z‖ + ‖W_val - J.jet m z‖ + ‖W_val‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  have hPowMul : ((9 / 2 : ℝ) * l) ^ β = (9 / 2 : ℝ) ^ β * l ^ β :=
    Real.mul_rpow (by norm_num) hl.le
  rw [hPowMul] at hDiffXZ
  calc
    ‖J.jet m x‖ ≤ ‖J.jet m x - J.jet m z‖ + ‖W_val - J.jet m z‖ + ‖W_val‖ := hTri
    _ ≤ flatHolderSemi J β * ((9 / 2 : ℝ) ^ β * l ^ β) + flatHolderSemi J β * l ^ β +
          C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w :=
        add_le_add (add_le_add hDiffXZ hAppLe) hL2
    _ = ((9 / 2 : ℝ) ^ β + 1) * l ^ β * flatHolderSemi J β +
          C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w := by ring

lemma halfBox_interpolation_lower (m : ℕ) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {t l β B : ℝ}, 0 < t → 0 < l → 8 * l ≤ t →
      ∀ {w : Cartesian → F} {k : ℕ}, m + 1 ≤ k → ∀ (J : ClosedPatchJets (flatQ t) w k),
      HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
      ∀ {x : Cartesian}, x ∈ closure (flatQ t) →
      ‖J.jet m x‖ ≤ (11 / 2 : ℝ) * l * flatJetSup J (m + 1) +
        C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w := by
  obtain ⟨C_int, hC0, hCore⟩ := halfBox_interpolation_core m
  refine ⟨C_int, hC0, fun {F} _ _ _ {t l β B} ht hl hlt {w} {k} hm J hJ hwL2 {x} hx => ?_⟩
  obtain ⟨hDistXZ, hBallSub, W_val, hApprox, hL2⟩ :=
    hCore ht hl hlt (J.contDiffOn.of_le (by exact_mod_cast (Nat.le_of_succ_le hm))) hwL2 hx
  let z := (1 - 3 * l / t) • x + ((3 / 2 : ℝ) * l) • basis3 2
  have hzMemQ : z ∈ flatQ t := hBallSub (mem_closedBall_self hl.le)
  have hBd := flatHolderBound J hJ
  have hSup0 : 0 ≤ flatJetSup J (m + 1) := flatJetSup_nonneg J (m + 1) hm
  have hDiffXZ : ‖J.jet m x - J.jet m z‖ ≤ (9 / 2 : ℝ) * l * flatJetSup J (m + 1) := by
    have h1 := norm_jet_sub_le_lipschitz_of_convex (convex_flatQ t) J hBd hm hx (subset_closure hzMemQ)
    exact h1.trans ((mul_le_mul_of_nonneg_left hDistXZ hSup0).trans_eq (by ring))
  have hAppLe : ‖W_val - J.jet m z‖ ≤ l * flatJetSup J (m + 1) := by
    rw [J.agree m (Nat.le_of_succ_le hm) hzMemQ, iteratedFDerivWithin_of_isOpen m (isOpen_flatQ t) hzMemQ]
    refine hApprox.trans (halfBox_approx_le_of_ball_bound hl (Nat.le_of_succ_le hm) J hBallSub
      (mul_nonneg hl.le hSup0) fun y hy => ?_)
    have h1 := norm_jet_sub_le_lipschitz_of_convex (convex_flatQ t) J hBd hm
      (subset_closure hzMemQ) (subset_closure (hBallSub hy))
    have hyDist : dist z y ≤ l := by simpa [mem_closedBall, dist_comm] using hy
    exact h1.trans ((mul_le_mul_of_nonneg_left hyDist hSup0).trans_eq (by ring))
  have hTri : ‖J.jet m x‖ ≤ ‖J.jet m x - J.jet m z‖ + ‖W_val - J.jet m z‖ + ‖W_val‖ := by
    calc
      ‖J.jet m x‖ = ‖(J.jet m x - J.jet m z) - (W_val - J.jet m z) + W_val‖ := by
          congr 1; abel
      _ ≤ ‖(J.jet m x - J.jet m z) - (W_val - J.jet m z)‖ + ‖W_val‖ := norm_add_le _ _
      _ ≤ ‖J.jet m x - J.jet m z‖ + ‖W_val - J.jet m z‖ + ‖W_val‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  linarith

private lemma halfBox_jetSup_top (m : ℕ) :
    ∃ C_l : ℝ, 0 ≤ C_l ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {t l β B : ℝ}, 0 < t → 0 < l → l ≤ 1 → 8 * l ≤ t → 0 ≤ β → β ≤ 1 →
        ∀ {w : Cartesian → F} (J : ClosedPatchJets (flatQ t) w m),
        HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
        flatJetSup J m ≤ (11 / 2 : ℝ) * l ^ β * flatHolderSemi J β +
          C_l * (l⁻¹) ^ (m + 2) * l2Norm (flatQ t) w := by
  obtain ⟨C_int, hC0, hTop⟩ := halfBox_interpolation_top m
  refine ⟨C_int, hC0, fun {F} _ _ _ {t l β B} ht hl hl1 hlt hβ₀ hβ₁ {w} J hJ hwL2 => ?_⟩
  have hS0 : 0 ≤ flatHolderSemi J β := flatHolderSemi_nonneg J hJ
  have hPowNine : (9 / 2 : ℝ) ^ β + 1 ≤ 11 / 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9 / 2) hβ₁
    rw [Real.rpow_one] at h1
    linarith
  have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
  have hLNeg : l ^ (-(3 / 2 : ℝ) - (m : ℝ)) ≤ (l⁻¹) ^ (m + 2) := by
    rw [show (-(3 / 2 : ℝ) - (m : ℝ)) = -((3 / 2 : ℝ) + (m : ℝ)) by ring,
      Real.rpow_neg hl.le, ← Real.inv_rpow hl.le]
    calc
      (l⁻¹) ^ ((3 / 2 : ℝ) + (m : ℝ)) ≤ (l⁻¹) ^ ((m + 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hInvGe1 (by push_cast; linarith)
      _ = (l⁻¹) ^ (m + 2) := Real.rpow_natCast _ _
  refine flatJetSup_le_of_bound J m
    (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hl.le _)) hS0)
      (mul_nonneg (mul_nonneg hC0 (by positivity)) ENNReal.toReal_nonneg)) fun x hx => ?_
  have hPt := hTop ht hl hlt hβ₀ J hJ hwL2 hx
  have h1 : ((9 / 2 : ℝ) ^ β + 1) * l ^ β * flatHolderSemi J β ≤
      (11 / 2 : ℝ) * l ^ β * flatHolderSemi J β :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPowNine (Real.rpow_nonneg hl.le _)) hS0
  have h2 : C_int * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w ≤
      C_int * (l⁻¹) ^ (m + 2) * l2Norm (flatQ t) w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLNeg hC0) ENNReal.toReal_nonneg
  exact hPt.trans (add_le_add h1 h2)

private lemma halfBox_jetSup_down (k : ℕ) :
    ∀ (r : ℕ), ∃ C_s C_l : ℝ, 0 ≤ C_s ∧ 0 ≤ C_l ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {t l β B : ℝ}, 0 < t → 0 < l → l ≤ 1 → 8 * l ≤ t → 0 ≤ β → β ≤ 1 →
        ∀ {w : Cartesian → F} (J : ClosedPatchJets (flatQ t) w (k + 1)),
        HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
        ∀ m : ℕ, m + r = k →
          flatJetSup J m ≤ C_s * l ^ (1 + β) * flatHolderSemi J β +
            C_l * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w := by
  intro r
  induction r with
  | zero =>
    obtain ⟨C_t, hCt0, hTop⟩ := halfBox_jetSup_top (k + 1)
    obtain ⟨C_low, hClow0, hLow⟩ := halfBox_interpolation_lower k
    refine ⟨(11 / 2 : ℝ) * (11 / 2 : ℝ), (11 / 2 : ℝ) * C_t + C_low,
      by positivity, by positivity, ?_⟩
    intro F _ _ _ t l β B ht hl hl1 hlt hβ₀ hβ₁ w J hJ hwL2 m hmEq
    obtain rfl : m = k := by omega
    have hS0 : 0 ≤ flatHolderSemi J β := flatHolderSemi_nonneg J hJ
    have hTopBd := hTop ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2
    have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
    have hLNeg : l ^ (-(3 / 2 : ℝ) - (m : ℝ)) ≤ (l⁻¹) ^ (m + 3) := by
      rw [show (-(3 / 2 : ℝ) - (m : ℝ)) = -((3 / 2 : ℝ) + (m : ℝ)) by ring,
        Real.rpow_neg hl.le, ← Real.inv_rpow hl.le]
      calc
        (l⁻¹) ^ ((3 / 2 : ℝ) + (m : ℝ)) ≤ (l⁻¹) ^ ((m + 3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hInvGe1 (by push_cast; linarith)
        _ = (l⁻¹) ^ (m + 3) := Real.rpow_natCast _ _
    have hLS : l * l ^ β = l ^ (1 + β) := by
      calc
        l * l ^ β = l ^ (1 : ℝ) * l ^ β := by rw [Real.rpow_one]
        _ = l ^ (1 + β) := (Real.rpow_add hl 1 β).symm
    refine flatJetSup_le_of_bound J m
      (add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hl.le _)) hS0)
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) ENNReal.toReal_nonneg)) fun x hx => ?_
    have hPt := hLow ht hl hlt le_rfl J hJ hwL2 hx
    have hL2 : C_low * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w ≤
        C_low * (l⁻¹) ^ (m + 3) * l2Norm (flatQ t) w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLNeg hClow0) ENNReal.toReal_nonneg
    have hTopL : (11 / 2 : ℝ) * l * flatJetSup J (m + 1) ≤
        ((11 / 2 : ℝ) * (11 / 2 : ℝ)) * l ^ (1 + β) * flatHolderSemi J β +
          ((11 / 2 : ℝ) * C_t) * (l⁻¹) ^ (m + 3) * l2Norm (flatQ t) w := by
      calc
        (11 / 2 : ℝ) * l * flatJetSup J (m + 1)
            ≤ (11 / 2 : ℝ) * l * ((11 / 2 : ℝ) * l ^ β * flatHolderSemi J β +
                C_t * (l⁻¹) ^ (m + 3) * l2Norm (flatQ t) w) :=
              mul_le_mul_of_nonneg_left hTopBd (by positivity)
        _ = ((11 / 2 : ℝ) * (11 / 2 : ℝ)) * (l * l ^ β) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_t) * (l * (l⁻¹) ^ (m + 3)) * l2Norm (flatQ t) w := by ring
        _ ≤ ((11 / 2 : ℝ) * (11 / 2 : ℝ)) * l ^ (1 + β) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_t) * (1 * (l⁻¹) ^ (m + 3)) * l2Norm (flatQ t) w := by
              rw [hLS]
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1 (by positivity))
                  (by positivity)) ENNReal.toReal_nonneg)
        _ = ((11 / 2 : ℝ) * (11 / 2 : ℝ)) * l ^ (1 + β) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_t) * (l⁻¹) ^ (m + 3) * l2Norm (flatQ t) w := by ring
    linarith
  | succ r ih =>
    obtain ⟨C_sr, C_lr, hCs0, hCl0, hIH⟩ := ih
    choose C_low hClow0 hLow using halfBox_interpolation_lower
    let C_sup_nn : NNReal :=
      Finset.sup (Finset.range (k + 1)) fun i => (⟨C_low i, hClow0 i⟩ : NNReal)
    let C_sup_low : ℝ := (C_sup_nn : ℝ)
    have hCsup0 : 0 ≤ C_sup_low := NNReal.coe_nonneg C_sup_nn
    refine ⟨(11 / 2 : ℝ) * C_sr, (11 / 2 : ℝ) * C_lr + C_sup_low,
      by positivity, by positivity, ?_⟩
    intro F _ _ _ t l β B ht hl hl1 hlt hβ₀ hβ₁ w J hJ hwL2 m hmEq
    have hm1Le : m + 1 ≤ k + 1 := by omega
    have hmK : m ≤ k := by omega
    have hIH_m1 := hIH ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2 (m + 1) (by omega)
    have hClow_le : C_low m ≤ C_sup_low :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => (⟨C_low i, hClow0 i⟩ : NNReal))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)))
    have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
    have hmK_real : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmK
    have hLNeg : l ^ (-(3 / 2 : ℝ) - (m : ℝ)) ≤ (l⁻¹) ^ (k + 3) := by
      rw [show (-(3 / 2 : ℝ) - (m : ℝ)) = -((3 / 2 : ℝ) + (m : ℝ)) by ring,
        Real.rpow_neg hl.le, ← Real.inv_rpow hl.le]
      calc
        (l⁻¹) ^ ((3 / 2 : ℝ) + (m : ℝ)) ≤ (l⁻¹) ^ ((k + 3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hInvGe1 (by push_cast; linarith [hmK_real])
        _ = (l⁻¹) ^ (k + 3) := Real.rpow_natCast _ _
    have hS0 : 0 ≤ flatHolderSemi J β := flatHolderSemi_nonneg J hJ
    refine flatJetSup_le_of_bound J m
      (add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hl.le _)) hS0)
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) ENNReal.toReal_nonneg)) fun x hx => ?_
    have hPt := hLow m ht hl hlt hm1Le J hJ hwL2 hx
    have hL2 : C_low m * l ^ (-(3 / 2 : ℝ) - (m : ℝ)) * l2Norm (flatQ t) w ≤
        C_sup_low * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w :=
      mul_le_mul_of_nonneg_right (mul_le_mul hClow_le hLNeg (Real.rpow_nonneg hl.le _) hCsup0)
        ENNReal.toReal_nonneg
    have hNext : (11 / 2 : ℝ) * l * flatJetSup J (m + 1) ≤
        ((11 / 2 : ℝ) * C_sr) * l ^ (1 + β) * flatHolderSemi J β +
          ((11 / 2 : ℝ) * C_lr) * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w := by
      calc
        (11 / 2 : ℝ) * l * flatJetSup J (m + 1)
            ≤ (11 / 2 : ℝ) * l * (C_sr * l ^ (1 + β) * flatHolderSemi J β +
                C_lr * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w) :=
              mul_le_mul_of_nonneg_left hIH_m1 (by positivity)
        _ = ((11 / 2 : ℝ) * C_sr) * (l * l ^ (1 + β)) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_lr) * (l * (l⁻¹) ^ (k + 3)) * l2Norm (flatQ t) w := by ring
        _ ≤ ((11 / 2 : ℝ) * C_sr) * (1 * l ^ (1 + β)) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_lr) * (1 * (l⁻¹) ^ (k + 3)) * l2Norm (flatQ t) w := by
              refine add_le_add
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hl1 (Real.rpow_nonneg hl.le _)) (by positivity)) hS0)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hl1 (by positivity)) (by positivity))
                  ENNReal.toReal_nonneg)
        _ = ((11 / 2 : ℝ) * C_sr) * l ^ (1 + β) * flatHolderSemi J β +
              ((11 / 2 : ℝ) * C_lr) * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w := by ring
    linarith

lemma halfBox_interpolation_lower_norm (k : ℕ) :
    ∃ C_a C_b : ℝ, 0 ≤ C_a ∧ 0 ≤ C_b ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {t l β B : ℝ}, 0 < t → 0 < l → l ≤ 1 → 8 * l ≤ t → 0 ≤ β → β ≤ 1 →
        ∀ {w : Cartesian → F} (J : ClosedPatchJets (flatQ t) w (k + 1)),
        HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
        flatHolderNorm (closedPatchJetsOfLe J (Nat.le_succ k)) β ≤
          C_a * l * flatHolderSemi J β + C_b * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
  choose C_sr C_lr hCs0 hCl0 hDown using halfBox_jetSup_down k
  obtain ⟨C_t, hCt0, hTop⟩ := halfBox_jetSup_top (k + 1)
  let C_s_nn : NNReal := Finset.sup (Finset.range (k + 1)) fun r => (⟨C_sr r, hCs0 r⟩ : NNReal)
  let C_l_nn : NNReal := Finset.sup (Finset.range (k + 1)) fun r => (⟨C_lr r, hCl0 r⟩ : NNReal)
  let C_s : ℝ := (C_s_nn : ℝ)
  let C_l : ℝ := (C_l_nn : ℝ)
  have hCs_nn : 0 ≤ C_s := NNReal.coe_nonneg C_s_nn
  have hCl_nn : 0 ≤ C_l := NNReal.coe_nonneg C_l_nn
  let C_max_s : ℝ := max (11 / 2 : ℝ) (2 * C_sr 0)
  let C_max_l : ℝ := max C_t (2 * C_lr 0)
  refine ⟨((k : ℝ) + 1) * C_s + C_max_s, ((k : ℝ) + 1) * C_l + C_max_l,
    by positivity, by positivity, ?_⟩
  intro F _ _ _ t l β B ht hl hl1 hlt hβ₀ hβ₁ w J hJ hwL2
  have hB_le := flatHolderNorm_le_of_holderBudget _
    (holderBudget_ofLe_flatQ_inter ht J hβ₀ hβ₁ hJ hl)
  have hS0 : 0 ≤ flatHolderSemi J β := flatHolderSemi_nonneg J hJ
  have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
  have hDown_m : ∀ m ≤ k, flatJetSup J m ≤ C_s * l ^ (1 + β) * flatHolderSemi J β +
      C_l * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w := by
    intro m hm
    have hkLe : k - m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have h1 : C_sr (k - m) ≤ C_s :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r => (⟨C_sr r, hCs0 r⟩ : NNReal)) hkLe)
    have h2 : C_lr (k - m) ≤ C_l :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r => (⟨C_lr r, hCl0 r⟩ : NNReal)) hkLe)
    refine (hDown (k - m) ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2 m (by omega)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl.le _)) hS0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
        ENNReal.toReal_nonneg
  have hLPow1B : l ^ (1 + β) ≤ l := by
    calc
      l ^ (1 + β) = l ^ (1 : ℝ) * l ^ β := Real.rpow_add hl 1 β
      _ = l * l ^ β := by rw [Real.rpow_one]
      _ ≤ l * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hl.le hl1 hβ₀) hl.le
      _ = l := mul_one l
  have hInv34 : (l⁻¹) ^ (k + 3) ≤ (l⁻¹) ^ (k + 4) :=
    pow_le_pow_right₀ hInvGe1 (by omega)
  have hSumLe : ∑ i ∈ Finset.range (k + 1), flatJetSup J i ≤
      (((k : ℝ) + 1) * C_s) * l * flatHolderSemi J β +
        (((k : ℝ) + 1) * C_l) * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
    calc
      ∑ i ∈ Finset.range (k + 1), flatJetSup J i
          ≤ ∑ _i ∈ Finset.range (k + 1),
              (C_s * l * flatHolderSemi J β + C_l * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiK : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            refine (hDown_m i hiK).trans (add_le_add ?_ ?_)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLPow1B hCs_nn) hS0
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv34 hCl_nn)
                ENNReal.toReal_nonneg
      _ = (((k : ℝ) + 1) * C_s) * l * flatHolderSemi J β +
            (((k : ℝ) + 1) * C_l) * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hTopTerm : flatJetSup J (k + 1) * l ^ (1 - β) ≤
      (11 / 2 : ℝ) * l * flatHolderSemi J β + C_t * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
    have hTopBd := hTop ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2
    have hL1B : l ^ β * l ^ (1 - β) = l := by
      rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]
    have hL1B_le1 : l ^ (1 - β) ≤ 1 := Real.rpow_le_one hl.le hl1 (sub_nonneg.mpr hβ₁)
    calc
      flatJetSup J (k + 1) * l ^ (1 - β)
          ≤ ((11 / 2 : ℝ) * l ^ β * flatHolderSemi J β +
              C_t * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w) * l ^ (1 - β) :=
            mul_le_mul_of_nonneg_right hTopBd (Real.rpow_nonneg hl.le _)
      _ = (11 / 2 : ℝ) * (l ^ β * l ^ (1 - β)) * flatHolderSemi J β +
            C_t * ((l⁻¹) ^ (k + 3) * l ^ (1 - β)) * l2Norm (flatQ t) w := by ring
      _ ≤ (11 / 2 : ℝ) * l * flatHolderSemi J β +
            C_t * ((l⁻¹) ^ (k + 4) * 1) * l2Norm (flatQ t) w := by
            rw [hL1B]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hInv34 hL1B_le1 (Real.rpow_nonneg hl.le _) (by positivity)) hCt0)
              ENNReal.toReal_nonneg)
      _ = (11 / 2 : ℝ) * l * flatHolderSemi J β + C_t * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
            ring
  have hKTerm : 2 * flatJetSup J k * l ^ (-β) ≤
      (2 * C_sr 0) * l * flatHolderSemi J β + (2 * C_lr 0) * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
    have hKBd := hDown 0 ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2 k (Nat.add_zero k)
    have hLS : l ^ (1 + β) * l ^ (-β) = l := by
      rw [← Real.rpow_add hl, add_neg_cancel_right, Real.rpow_one]
    have hLNegB : l ^ (-β) ≤ l⁻¹ := by
      rw [Real.rpow_neg hl.le, ← Real.inv_rpow hl.le]
      exact (Real.rpow_le_rpow_of_exponent_le hInvGe1 hβ₁).trans_eq (Real.rpow_one _)
    have hInvMul : (l⁻¹) ^ (k + 3) * l ^ (-β) ≤ (l⁻¹) ^ (k + 4) := by
      calc
        (l⁻¹) ^ (k + 3) * l ^ (-β) ≤ (l⁻¹) ^ (k + 3) * l⁻¹ :=
            mul_le_mul_of_nonneg_left hLNegB (by positivity)
        _ = (l⁻¹) ^ (k + 4) := by rw [← pow_succ]
    calc
      2 * flatJetSup J k * l ^ (-β)
          ≤ 2 * (C_sr 0 * l ^ (1 + β) * flatHolderSemi J β +
              C_lr 0 * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) w) * l ^ (-β) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKBd (by norm_num))
              (Real.rpow_nonneg hl.le _)
      _ = (2 * C_sr 0) * (l ^ (1 + β) * l ^ (-β)) * flatHolderSemi J β +
            (2 * C_lr 0) * ((l⁻¹) ^ (k + 3) * l ^ (-β)) * l2Norm (flatQ t) w := by ring
      _ ≤ (2 * C_sr 0) * l * flatHolderSemi J β +
            (2 * C_lr 0) * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
            rw [hLS]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hInvMul (mul_nonneg (by norm_num) (hCl0 0)))
              ENNReal.toReal_nonneg)
  have hMaxLe : max (flatJetSup J (k + 1) * l ^ (1 - β)) (2 * flatJetSup J k * l ^ (-β)) ≤
      C_max_s * l * flatHolderSemi J β + C_max_l * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
    have hMaxS1 : (11 / 2 : ℝ) ≤ C_max_s := le_max_left _ _
    have hMaxS2 : 2 * C_sr 0 ≤ C_max_s := le_max_right _ _
    have hMaxL1 : C_t ≤ C_max_l := le_max_left _ _
    have hMaxL2 : 2 * C_lr 0 ≤ C_max_l := le_max_right _ _
    refine max_le (hTopTerm.trans (add_le_add ?_ ?_)) (hKTerm.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMaxS1 hl.le) hS0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMaxL1 (by positivity))
        ENNReal.toReal_nonneg
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMaxS2 hl.le) hS0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMaxL2 (by positivity))
        ENNReal.toReal_nonneg
  calc
    flatHolderNorm (closedPatchJetsOfLe J (Nat.le_succ k)) β
        ≤ ∑ i ∈ Finset.range (k + 1), flatJetSup J i +
            max (flatJetSup J (k + 1) * l ^ (1 - β)) (2 * flatJetSup J k * l ^ (-β)) := hB_le
    _ ≤ (((k : ℝ) + 1) * C_s + C_max_s) * l * flatHolderSemi J β +
          (((k : ℝ) + 1) * C_l + C_max_l) * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) w := by
          linarith [hSumLe, hMaxLe]

end HalfBoxJetsAndInterpolation

/-! ## Section 3: Half-space cutoff, perturbation absorption, and dyadic iteration -/

section FlatHalfSpaceCutoffAndPerturbation

/-! ### Part 3A: Half-space Schauder specification, bilinear split, and cutoff Stokes identity -/

private lemma flatHalfSpace_eq_halfSpace : flatHalfSpace = halfSpace := rfl

private lemma flatClosedHalfSpace_eq_closedHalfSpace : flatClosedHalfSpace = closedHalfSpace := rfl

private lemma toFlatPlane_eq_toHalfSpace (w : Transverse) (y : ℝ) :
    toFlatPlane w y = toHalfSpace w y := rfl

private lemma flatQ_eq_halfSpace_inter (r : ℝ) :
    flatQ r = halfSpace ∩ ball (0 : Cartesian) r := rfl

private lemma flatWallPairing_eq_halfSpace (b ψ : Cartesian → Cartesian) :
    flatWallPairing b ψ = ∫ z' : Transverse, ⟪b (toHalfSpace z' 0), ψ (toHalfSpace z' 0)⟫_ℝ := rfl

private lemma frobeniusPairing_add_right (S A₁ A₂ : Tensor) :
    frobeniusPairing S (A₁ + A₂) = frobeniusPairing S A₁ + frobeniusPairing S A₂ := by
  simp [frobeniusPairing, inner_add_right, Finset.sum_add_distrib]

private lemma frobeniusPairing_smul_right (c : ℝ) (S A : Tensor) :
    frobeniusPairing S (c • A) = c * frobeniusPairing S A := by
  simp [frobeniusPairing, real_inner_smul_right, Finset.mul_sum]

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := strain
      map_add' := fun A B => by
        ext x
        simp only [strain, add_apply, smul_apply, map_add]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c A => by
        ext x
        have hAdj : ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A :=
          ContinuousLinearMap.adjoint.map_smul c A
        simp only [strain, smul_apply, add_apply, hAdj, RingHom.id_apply]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
    1
    (fun A => by
      rw [one_mul]
      change ‖(1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)‖ ≤ ‖A‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hAdj : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ :=
        ContinuousLinearMap.adjoint.norm_map A
      calc
        (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
          ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖A‖ := by rw [hAdj]; ring)

private lemma exists_global_norm_bound_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    {g : Cartesian → G} (hg : HasCompactSupport g) (hcont : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Cartesian, ‖g x‖ ≤ C := by
  obtain ⟨R₀, hR₀⟩ := hg.isCompact.isBounded.subset_ball (0 : Cartesian)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Cartesian) R₀).image_of_continuousOn
    hcont.continuousOn).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ ball (0 : Cartesian) R₀
  · exact (hC (g x) ⟨x, ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _)
  · have hNot : x ∉ tsupport g := fun hm => hx (hR₀ hm)
    rw [image_eq_zero_of_notMem_tsupport hNot, norm_zero]
    exact le_max_right _ _

/-- Continuous linear map turning a covector `g : Cartesian →L[ℝ] ℝ` into its Euclidean
gradient vector `∑ i, g (e_i) e_i`. -/
private def gradVecCLM : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
  ∑ i : Fin 3, (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).smulRight (basis3 i)

private lemma gradVecCLM_apply (g : Cartesian →L[ℝ] ℝ) :
    gradVecCLM g = ∑ i : Fin 3, g (basis3 i) • basis3 i := by
  simp [gradVecCLM]

private lemma frobeniusPairing_smulRight_eq (S : Tensor) (g : Cartesian →L[ℝ] ℝ)
    (v : Cartesian) :
    frobeniusPairing S (g.smulRight v) = ⟪S (gradVecCLM g), v⟫_ℝ := by
  unfold frobeniusPairing
  rw [gradVecCLM_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hCoord : EuclideanSpace.single j (1 : ℝ) = basis3 j := rfl
  simp only [ContinuousLinearMap.smulRight_apply, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  rfl

private lemma divergenceOf_smulRight_eq (g : Cartesian →L[ℝ] ℝ) (v : Cartesian) :
    divergenceOf (g.smulRight v) = g v := by
  unfold divergenceOf
  have hv : v = ∑ j : Fin 3, v j • basis3 j := expand_cartesian v
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, map_smul]
  have hCoord : EuclideanSpace.single j (1 : ℝ) = basis3 j := rfl
  rw [hCoord, mul_comm]

private lemma stress_cutoff_eq (η c p : ℝ) (A B : Tensor) :
    stress η (c * p) (c • A + B) = c • stress η p A + (2 * η) • strain B := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
    map_smul]
  module

/-- Restricting a `HolderBound` to order `m` strictly below `k + 1` on a convex patch drops
the top Hölder seminorm completely. -/
private lemma holderBudget_ofLe_convex_sups {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hConv : Convex ℝ U) {f : E → F} {m : ℕ}
    (J : ClosedPatchJets U f (m + 1)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {M : ℕ → ℝ} {H : ℝ} (hBound : J.HolderBound β M H) :
    HolderBudget (closedPatchJetsOfLe J (Nat.le_succ m)) β
      (4 * ∑ j ∈ Finset.range (m + 2), M j) := by
  let H' : ℝ := 2 * M m + M (m + 1)
  have hMm_nn : 0 ≤ M m := hBound.M_nonneg m (Nat.le_succ m)
  have hMm1_nn : 0 ≤ M (m + 1) := hBound.M_nonneg (m + 1) le_rfl
  have hH'0 : 0 ≤ H' := add_nonneg (mul_nonneg (by norm_num) hMm_nn) hMm1_nn
  refine ⟨M, H', ⟨fun j hj => hBound.M_nonneg j (hj.trans (Nat.le_succ m)), hH'0,
    fun j hj => hBound.jet_le j (hj.trans (Nat.le_succ m)), ?_⟩, ?_⟩
  · intro x hx y hy hxy
    change ‖J.jet m x - J.jet m y‖ ≤ (2 * M m + M (m + 1)) * dist x y ^ β
    by_cases hd : dist x y ≤ 1
    · have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J hBound (Nat.lt_succ_self m) hx hy
      have hDistPos : 0 < dist x y := dist_pos.mpr hxy
      have hPow : dist x y ≤ dist x y ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁
      calc
        ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y := hLip
        _ ≤ M (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hMm1_nn
        _ ≤ (2 * M m + M (m + 1)) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
    · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
      have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
      have hSup : ‖J.jet m x - J.jet m y‖ ≤ 2 * M m :=
        (norm_sub_le _ _).trans (by
          linarith [hBound.jet_le m (Nat.le_succ m) x hx, hBound.jet_le m (Nat.le_succ m) y hy])
      calc
        ‖J.jet m x - J.jet m y‖ ≤ 2 * M m := hSup
        _ ≤ (2 * M m) * dist x y ^ β := le_mul_of_one_le_right (by positivity) hPow
        _ ≤ (2 * M m + M (m + 1)) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
  · have hM_nonneg_all : ∀ j ∈ Finset.range (m + 2), 0 ≤ M j := fun j hj =>
      hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hSub : ∑ j ∈ Finset.range (m + 1), M j ≤ ∑ j ∈ Finset.range (m + 2), M j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (m + 1)))
        fun j hj _ => hM_nonneg_all j hj
    have hMm_le : M m ≤ ∑ j ∈ Finset.range (m + 2), M j :=
      Finset.single_le_sum hM_nonneg_all (Finset.mem_range.mpr (by omega))
    have hMm1_le : M (m + 1) ≤ ∑ j ∈ Finset.range (m + 2), M j :=
      Finset.single_le_sum hM_nonneg_all (Finset.mem_range.mpr (by omega))
    dsimp [H']
    linarith

/-- Sharpened bilinear Hölder product estimate on a convex open patch: the `C^0` norm of `f`
multiplies the top Hölder seminorm `H_g` of `g`, while `‖f‖_{C^{k,β}}` only multiplies the sum
of derivative suprema of `g` (strictly lower order under interpolation). -/
private theorem exists_closedPatchJets_bilinear_split {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∃ C ≥ 0, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      {β Bf Mf₀ : ℝ} {Mg : ℕ → ℝ} {Hg : ℝ},
      0 ≤ β → β ≤ 1 → HolderBudget Jf β Bf →
      0 ≤ Mf₀ → (∀ x ∈ closure U, ‖Jf.jet 0 x‖ ≤ Mf₀) →
      Jg.HolderBound β Mg Hg →
      ∃ J : ClosedPatchJets U (fun x => B (f x) (g x)) k,
        HolderBudget J β (C * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * ∑ j ∈ Finset.range (k + 1), Mg j)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U _hConv f g Jf Jg β Bf Mf₀ Mg Hg
      _hβ₀ _hβ₁ hJf hMf0_nn hMf0_bd hBg
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF ⊢
    have hMf_nn : 0 ≤ Mf 0 := hBf.M_nonneg 0 le_rfl
    have hMg_nn : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hHf_le : Hf ≤ Bf := by linarith
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq₀ : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J := closedPatchJetsZero Jf.isOpen hCont hEq₀
    have hH_nn : 0 ≤ Bnorm * (Mf₀ * Hg + Hf * Mg 0) :=
      mul_nonneg hBnorm0 (add_nonneg (mul_nonneg hMf0_nn hBg.H_nonneg) (mul_nonneg hBf.H_nonneg hMg_nn))
    refine ⟨J, fun _ => Bnorm * Mf₀ * Mg 0, Bnorm * (Mf₀ * Hg + Hf * Mg 0),
      holderBound_closedPatchJetsZero Jf.isOpen hCont hEq₀
        (mul_nonneg (mul_nonneg hBnorm0 hMf0_nn) hMg_nn) hH_nn ?_ ?_, ?_⟩
    · intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf₀ := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hMf0_bd x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Mf₀ * Mg 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx (norm_nonneg _)
              (mul_nonneg hBnorm0 hMf0_nn)
    · intro x hx y hy hxy
      have hfx : ‖Jf.value x‖ ≤ Mf₀ := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hMf0_bd x hx
      have hgy : ‖Jg.value y‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl y hy
      have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ Hf * dist x y ^ β := by
        have hSub : Jf.value x - Jf.value y =
            (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
          rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBf.increment_le x hx y hy hxy
      have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ Hg * dist x y ^ β := by
        have hSub : Jg.value x - Jg.value y =
            (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
          rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBg.increment_le x hx y hy hxy
      have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
          B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
        simp [map_sub]
      rw [hSplit]
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ ‖B (Jf.value x) (Jg.value x - Jg.value y)‖ +
                ‖B (Jf.value x - Jf.value y) (Jg.value y)‖ := norm_add_le _ _
        _ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
              Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
            add_le_add (hBnorm _ _) (hBnorm _ _)
        _ ≤ Bnorm * Mf₀ * (Hg * dist x y ^ β) + Bnorm * (Hf * dist x y ^ β) * Mg 0 :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
                (mul_nonneg hBnorm0 hMf0_nn))
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
                (mul_nonneg hBnorm0 (mul_nonneg hBf.H_nonneg (Real.rpow_nonneg dist_nonneg _))))
        _ = Bnorm * (Mf₀ * Hg + Hf * Mg 0) * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h2 : Bnorm * (Hf * Mg 0) ≤ Bnorm * (Bf * Mg 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHf_le hMg_nn) hBnorm0
      have h3 : 0 ≤ Bnorm * (Mf₀ * Hg) := mul_nonneg hBnorm0 (mul_nonneg hMf0_nn hBg.H_nonneg)
      have h4 : 0 ≤ Bnorm * (Mf₀ * Mg 0) := mul_nonneg hBnorm0 (mul_nonneg hMf0_nn hMg_nn)
      have h5 : 0 ≤ Bnorm * (Bf * Mg 0) :=
        mul_nonneg hBnorm0 (mul_nonneg (hBf.H_nonneg.trans hHf_le) hMg_nn)
      have hEqL : Bnorm * Mf₀ * Mg 0 + Bnorm * (Mf₀ * Hg + Hf * Mg 0) =
          Bnorm * (Mf₀ * Mg 0) + Bnorm * (Mf₀ * Hg) + Bnorm * (Hf * Mg 0) := by ring
      have hEqR : 2 * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * Mg 0) =
          2 * (Bnorm * (Mf₀ * Hg)) + 2 * (Bnorm * (Mf₀ * Mg 0)) + 2 * (Bnorm * (Bf * Mg 0)) := by ring
      rw [hEqL, hEqR]
      linarith
  | succ k ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    refine ⟨1 + 4 * C + 4 * C_bil, by linarith, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U hConv f g Jf Jg β Bf Mf₀ Mg Hg
      hβ₀ hβ₁ hJf hMf0_nn hMf0_bd hBg
    have hBf_nn : 0 ≤ Bf := holderBudget_nonneg hJf
    let B₁ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₂ W).comp B
    let B₂ : U₂ →L[ℝ] (E →L[ℝ] U₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₁ W).comp B.flip
    have hB₁_norm : ∀ u L, ‖B₁ u L‖ ≤ Bnorm * ‖u‖ * ‖L‖ := fun u L => by
      change ‖(B u).comp L‖ ≤ Bnorm * ‖u‖ * ‖L‖
      have hu : ‖B u‖ ≤ Bnorm * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg u)) fun v => by
          simpa only [mul_assoc] using hBnorm u v
      exact (ContinuousLinearMap.opNorm_comp_le (B u) L).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg L))
    have hB₂_norm : ∀ v L, ‖B₂ v L‖ ≤ Bnorm * ‖v‖ * ‖L‖ := fun v L => by
      change ‖(B.flip v).comp L‖ ≤ Bnorm * ‖v‖ * ‖L‖
      have hv : ‖B.flip v‖ ≤ Bnorm * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg v)) fun u => by
          change ‖B u v‖ ≤ Bnorm * ‖v‖ * ‖u‖
          exact (hBnorm u v).trans_eq (by ring)
      exact (ContinuousLinearMap.opNorm_comp_le (B.flip v) L).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
    have hJfLe : HolderBudget (closedPatchJetsOfLe Jf (Nat.le_succ k)) β (4 * Bf) :=
      holderBudget_ofLe_convex hConv Jf hβ₀ hβ₁ hJf (Nat.le_succ k)
    have hJgLe : HolderBudget (closedPatchJetsOfLe Jg (Nat.le_succ k)) β
        (4 * ∑ j ∈ Finset.range (k + 2), Mg j) :=
      holderBudget_ofLe_convex_sups hConv Jg hβ₀ hβ₁ hBg
    have hJfD : HolderBudget Jf.derivative β Bf := by
      obtain ⟨M, H, hB, hSum⟩ := hJf
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hMf0_le : ∀ x ∈ closure U, ‖(closedPatchJetsOfLe Jf (Nat.le_succ k)).jet 0 x‖ ≤ Mf₀ :=
      fun x hx => hMf0_bd x hx
    obtain ⟨J₁, hJ₁⟩ := hIH B₁ Bnorm hBnorm0 hB₁_norm hConv
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβ₁ hJfLe hMf0_nn hMf0_le
      hBg.derivative
    obtain ⟨J₂, hJ₂⟩ := hBil B₂ Bnorm hBnorm0 hB₂_norm hConv
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative hβ₀ hβ₁ hJgLe hJfD
    let J' := closedPatchJetsAdd J₁ J₂
    let S_g : ℝ := ∑ j ∈ Finset.range (k + 2), Mg j
    have hMg0_nn : 0 ≤ Mg 0 := hBg.M_nonneg 0 (Nat.zero_le _)
    have hS_g_nn : 0 ≤ S_g := Finset.sum_nonneg fun j hj =>
      hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hDerivSum : ∑ j ∈ Finset.range (k + 1), Mg (j + 1) ≤ S_g := by
      dsimp only [S_g]
      conv_rhs => rw [Finset.sum_range_succ']
      linarith
    have hJ' : HolderBudget J' β
        ((4 * C + 4 * C_bil) * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g)) := by
      have hSum := holderBudget_closedPatchJetsAdd hJ₁ hJ₂
      have hJ1_bd : C * Bnorm * (Mf₀ * Hg + (Mf₀ + 4 * Bf) * ∑ j ∈ Finset.range (k + 1), Mg (j + 1)) ≤
          4 * C * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by
        have hA : Mf₀ * Hg + (Mf₀ + 4 * Bf) * ∑ j ∈ Finset.range (k + 1), Mg (j + 1) ≤
            4 * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by
          have h1 : (Mf₀ + 4 * Bf) * ∑ j ∈ Finset.range (k + 1), Mg (j + 1) ≤
              (4 * (Mf₀ + Bf)) * S_g := by
            refine mul_le_mul (by linarith) hDerivSum
              (Finset.sum_nonneg fun j hj => hBg.M_nonneg (j + 1) (by
                have := Finset.mem_range.mp hj; omega))
              (by linarith)
          linarith [mul_nonneg hMf0_nn hBg.H_nonneg]
        calc
          C * Bnorm * (Mf₀ * Hg + (Mf₀ + 4 * Bf) * ∑ j ∈ Finset.range (k + 1), Mg (j + 1))
              ≤ C * Bnorm * (4 * (Mf₀ * Hg + (Mf₀ + Bf) * S_g)) :=
                mul_le_mul_of_nonneg_left hA (mul_nonneg hC hBnorm0)
          _ = 4 * C * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by ring
      have hJ2_bd : C_bil * Bnorm * (4 * S_g) * Bf ≤
          4 * C_bil * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by
        have hProd : S_g * Bf ≤ Mf₀ * Hg + (Mf₀ + Bf) * S_g := by
          nlinarith [mul_nonneg hMf0_nn hBg.H_nonneg, mul_nonneg hMf0_nn hS_g_nn]
        calc
          C_bil * Bnorm * (4 * S_g) * Bf = 4 * C_bil * Bnorm * (S_g * Bf) := by ring
          _ ≤ 4 * C_bil * Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) :=
              mul_le_mul_of_nonneg_left hProd (by positivity)
      exact holderBudget_mono hSum (by linarith)
    have hCont0 : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq0 : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => B (f y) (g y))
        (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x := by
      intro x hx
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp := hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [B₁, B₂, ContinuousLinearMap.compL_apply, IsBoundedBilinearMap.deriv_apply]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    have hTop : ∀ x ∈ closure U, ‖B (Jf.value x) (Jg.value x)‖ ≤
        Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by
      intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf₀ := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hMf0_bd x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) x hx
      have hMg0_le : Mg 0 ≤ S_g :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (by omega))
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Mf₀ * Mg 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx (norm_nonneg _)
              (mul_nonneg hBnorm0 hMf0_nn)
        _ ≤ Bnorm * (Mf₀ * S_g) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMg0_le hMf0_nn) hBnorm0
        _ ≤ Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g) := by
            refine mul_le_mul_of_nonneg_left ?_ hBnorm0
            nlinarith [mul_nonneg hMf0_nn hBg.H_nonneg, mul_nonneg hBf_nn hS_g_nn]
    let B0 : ℝ := Bnorm * (Mf₀ * Hg + (Mf₀ + Bf) * S_g)
    have hB0_nn : 0 ≤ B0 :=
      mul_nonneg hBnorm0 (add_nonneg (mul_nonneg hMf0_nn hBg.H_nonneg)
        (mul_nonneg (add_nonneg hMf0_nn hBf_nn) hS_g_nn))
    refine ⟨closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J',
      fun j => match j with | 0 => B0 | j + 1 => M' j, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' hB0_nn hTop, ?_⟩
    rw [Finset.sum_range_succ']
    have hEqSum : ∑ x ∈ Finset.range (k + 1), (match x + 1 with | 0 => B0 | j + 1 => M' j) =
        ∑ x ∈ Finset.range (k + 1), M' x := rfl
    rw [hEqSum]
    linarith

private lemma shellCutoff_eq_zero_of_not_ball {s t : ℝ} (hst : s < t) {x : Cartesian}
    (hx : x ∉ ball (0 : Cartesian) t) :
    shellCutoff s t x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (shellCutoff_tsupport_ball hst h)

private lemma fderiv_shellCutoff_eq_zero_of_not_ball {s t : ℝ} (hst : s < t) {x : Cartesian}
    (hx : x ∉ ball (0 : Cartesian) t) :
    fderiv ℝ (shellCutoff s t) x = 0 := by
  have hNot : x ∉ tsupport (shellCutoff s t) := fun h => hx (shellCutoff_tsupport_ball hst h)
  exact (notMem_tsupport_iff_eventuallyEq.mp hNot).fderiv_eq.trans (by simp)

private lemma contDiffOn_cutoff_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s < t) {m : ℕ} {w : Cartesian → F}
    (hw : ContDiffOn ℝ m w (flatQ t)) :
    ContDiffOn ℝ m (fun x => shellCutoff s t x • w x) halfSpace := by
  intro x hx
  refine (contDiffWithinAt_iff_contDiffAt (isOpen_halfSpace.mem_nhds hx)).mpr ?_
  by_cases hBall : x ∈ ball (0 : Cartesian) t
  · have hxQ : x ∈ flatQ t := ⟨hx, hBall⟩
    exact ((shellCutoff_contDiff hst).of_le (by simp)).contDiffAt.smul
      ((hw x hxQ).contDiffAt ((isOpen_flatQ t).mem_nhds hxQ))
  · have hNotT : x ∉ tsupport (shellCutoff s t) :=
      fun h => hBall (shellCutoff_tsupport_ball hst h)
    have hEv : (fun y => shellCutoff s t y • w y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hNotT] with y hy
      have hy0 : shellCutoff s t y = 0 := hy
      simp [hy0]
    exact contDiffAt_const.congr_of_eventuallyEq hEv

private lemma fderiv_cutoff_smul_eq_on_flatQ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s < t) {w : Cartesian → F} (hw : ContDiffOn ℝ 1 w (flatQ t))
    {x : Cartesian} (hx : x ∈ flatQ t) :
    fderiv ℝ (fun y => shellCutoff s t y • w y) x =
      shellCutoff s t x • fderiv ℝ w x + (fderiv ℝ (shellCutoff s t) x).smulRight (w x) := by
  have hζ : HasFDerivAt (shellCutoff s t) (fderiv ℝ (shellCutoff s t) x) x :=
    ((shellCutoff_contDiff hst).differentiable (by norm_num) x).hasFDerivAt
  have hwAt : HasFDerivAt w (fderiv ℝ w x) x :=
    ((hw.differentiableOn one_ne_zero x hx).differentiableAt ((isOpen_flatQ t).mem_nhds hx)).hasFDerivAt
  exact (hζ.smul hwAt).fderiv

private lemma fderiv_cutoff_smul_eq_zero_of_not_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s < t) {w : Cartesian → F} {x : Cartesian}
    (hx : x ∉ ball (0 : Cartesian) t) :
    fderiv ℝ (fun y => shellCutoff s t y • w y) x = 0 := by
  have hNotT : x ∉ tsupport (shellCutoff s t) :=
    fun h => hx (shellCutoff_tsupport_ball hst h)
  have hEv : (fun y => shellCutoff s t y • w y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hNotT] with y hy
    have hy0 : shellCutoff s t y = 0 := hy
    simp [hy0]
  exact hEv.fderiv_eq.trans (by simp)

private lemma hasCompactSupport_cutoff_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s < t) (g : Cartesian → F) :
    tsupport (fun x => shellCutoff s t x • g x) ⊆ ball (0 : Cartesian) t ∧
      HasCompactSupport (fun x => shellCutoff s t x • g x) := by
  have hSub : tsupport (fun x => shellCutoff s t x • g x) ⊆ tsupport (shellCutoff s t) :=
    closure_mono (Function.support_smul_subset_left _ _)
  refine ⟨hSub.trans (shellCutoff_tsupport_ball hst), ?_⟩
  exact (shellCutoff_hasCompactSupport hst).of_isClosed_subset (isClosed_tsupport _) hSub

private lemma tsupport_fderiv_shellCutoff_subset {s t : ℝ} (hst : s < t) :
    tsupport (fderiv ℝ (shellCutoff s t)) ⊆ ball (0 : Cartesian) t := by
  have hSub : tsupport (fderiv ℝ (shellCutoff s t)) ⊆ tsupport (shellCutoff s t) :=
    tsupport_fderiv_subset ℝ
  exact hSub.trans (shellCutoff_tsupport_ball hst)

private lemma memLp_of_bounded_compact_flatQ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (_ht : 0 < t) {g : Cartesian → F}
    (hgMeas : AEStronglyMeasurable g (volume.restrict halfSpace))
    (hgSupp : ∀ x ∈ halfSpace, t ≤ ‖x‖ → g x = 0)
    {C : ℝ} (hgBd : ∀ x ∈ flatQ t, ‖g x‖ ≤ C) :
    ∀ p : ℝ≥0∞, MemLp g p (volume.restrict halfSpace) := by
  intro p
  have hBallSub : flatQ t ⊆ ball (0 : Cartesian) t := inter_subset_right
  have : IsFiniteMeasure (volume.restrict (flatQ t)) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (measure_mono hBallSub).trans_lt measure_ball_lt_top⟩
  have hAeEq : g =ᵐ[volume.restrict halfSpace] (ball (0 : Cartesian) t).indicator g := by
    refine (ae_restrict_iff' isOpen_halfSpace.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
    by_cases hB : x ∈ ball (0 : Cartesian) t
    · simp [hB]
    · have h0 : g x = 0 := hgSupp x hx (by simpa [Metric.mem_ball, dist_zero_right] using hB)
      simp [hB, h0]
  refine MemLp.ae_eq hAeEq.symm ?_
  rw [memLp_indicator_iff_restrict measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_comm]
  change MemLp g p (volume.restrict (flatQ t))
  have hgMeasQ : AEStronglyMeasurable g (volume.restrict (flatQ t)) :=
    hgMeas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hBoundQ : ∀ᵐ x ∂volume.restrict (flatQ t), ‖g x‖ ≤ max C 0 :=
    (ae_restrict_iff' (isOpen_flatQ t).measurableSet).mpr
      (Eventually.of_forall fun x hx => (hgBd x hx).trans (le_max_left C 0))
  exact (memLp_top_of_bound hgMeasQ (max C 0) hBoundQ).mono_exponent le_top

private lemma continuousOn_cutoff_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s < t) {w : Cartesian → F} (hw : ContinuousOn w (flatQ t)) :
    ContinuousOn (fun x => shellCutoff s t x • w x) halfSpace := by
  intro x hx
  refine (continuousWithinAt_iff_continuousAt (isOpen_halfSpace.mem_nhds hx)).mpr ?_
  by_cases hBall : x ∈ ball (0 : Cartesian) t
  · have hxQ : x ∈ flatQ t := ⟨hx, hBall⟩
    exact (shellCutoff_contDiff hst).continuous.continuousAt.smul
      ((hw x hxQ).continuousAt ((isOpen_flatQ t).mem_nhds hxQ))
  · have hNotT : x ∉ tsupport (shellCutoff s t) :=
      fun h => hBall (shellCutoff_tsupport_ball hst h)
    have hEv : (fun y => shellCutoff s t y • w y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hNotT] with y hy
      have hy0 : shellCutoff s t y = 0 := hy
      simp [hy0]
    exact continuousAt_const.congr hEv.symm

private lemma memLp_fun_add {F : Type*} [NormedAddCommGroup F] {μ : Measure Cartesian}
    {f g : Cartesian → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => f x + g x) 2 μ :=
  (hf.add hg).ae_eq (Eventually.of_forall fun _ => rfl)

private lemma memLp_stress_plus_of_localWeak {η t : ℝ} {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    {Φ : Cartesian → Tensor} (hp : MemLp p 2 (volume.restrict (flatQ t)))
    (hG : MemLp (fderiv ℝ u) 2 (volume.restrict (flatQ t)))
    (hΦ : MemLp Φ 2 (volume.restrict (flatQ t))) :
    MemLp (fun x => stress η (p x) (fderiv ℝ u x) + Φ x) 2 (volume.restrict (flatQ t)) := by
  have hId : MemLp (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian) 2
      (volume.restrict (flatQ t)) := by
    have hM : AEStronglyMeasurable (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian)
        (volume.restrict (flatQ t)) :=
      hp.neg.aestronglyMeasurable.smul_const (ContinuousLinearMap.id ℝ Cartesian)
    refine hp.neg.of_le_mul (c := ‖ContinuousLinearMap.id ℝ Cartesian‖) hM (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left le_rfl (norm_nonneg _)
  have hStr : MemLp (fun x => (2 * η) • strain (fderiv ℝ u x)) 2 (volume.restrict (flatQ t)) :=
    (strainCLM.comp_memLp' hG).const_smul (2 * η)
  exact memLp_fun_add (memLp_fun_add hId hStr) hΦ

private lemma integrable_frobeniusPairing_flatQ {μ : Measure Cartesian} {S A : Cartesian → Tensor}
    (hS : MemLp S 2 μ) (hA : MemLp A 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (A x)) μ := by
  have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (S x) (A x)) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    have hSj : AEStronglyMeasurable (fun x => S x (basis3 j)) μ :=
      (ContinuousLinearMap.apply ℝ Cartesian (basis3 j)).continuous.comp_aestronglyMeasurable
        hS.aestronglyMeasurable
    have hAj : AEStronglyMeasurable (fun x => A x (basis3 j)) μ :=
      (ContinuousLinearMap.apply ℝ Cartesian (basis3 j)).continuous.comp_aestronglyMeasurable
        hA.aestronglyMeasurable
    exact hSj.inner hAj
  have hProd : Integrable (fun x => ‖S x‖ * ‖A x‖) μ :=
    hS.norm.integrable_mul hA.norm (p := 2) (q := 2)
  refine (hProd.const_mul 3).mono hMeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_frobeniusPairing_le (S x) (A x)).trans_eq (by ring)

private lemma setIntegral_halfSpace_eq_flatQ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {g : Cartesian → F} (hg : ∀ x ∈ halfSpace, x ∉ ball (0 : Cartesian) t → g x = 0) :
    ∫ x in halfSpace, g x = ∫ x in flatQ t, g x := by
  rw [← integral_indicator isOpen_halfSpace.measurableSet,
    ← integral_indicator (isOpen_flatQ t).measurableSet]
  congr 1
  ext x
  rw [show flatQ t = halfSpace ∩ ball (0 : Cartesian) t from rfl]
  by_cases hxH : x ∈ halfSpace
  · by_cases hxB : x ∈ ball (0 : Cartesian) t
    · simp [hxH, hxB]
    · have h0 : g x = 0 := hg x hxH hxB
      simp [hxH, hxB, h0]
  · simp [hxH]

private lemma setIntegral_flatQ_eq_flatQ_of_subset {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t t₀ : ℝ} (ht : t ≤ t₀) {g : Cartesian → F}
    (hg : ∀ x ∈ flatQ t₀, x ∉ ball (0 : Cartesian) t → g x = 0) :
    ∫ x in flatQ t₀, g x = ∫ x in flatQ t, g x := by
  rw [← integral_indicator (isOpen_flatQ t₀).measurableSet,
    ← integral_indicator (isOpen_flatQ t).measurableSet]
  congr 1
  ext x
  by_cases hxQ0 : x ∈ flatQ t₀
  · by_cases hxB : x ∈ ball (0 : Cartesian) t
    · have hxQ : x ∈ flatQ t := ⟨hxQ0.1, hxB⟩
      simp [hxQ0, hxQ]
    · have h0 : g x = 0 := hg x hxQ0 hxB
      have hxNotQ : x ∉ flatQ t := fun h => hxB h.2
      simp [hxQ0, hxNotQ, h0]
  · have hxNotQ : x ∉ flatQ t := fun h => hxQ0 (flatQ_subset_flatQ ht h)
    simp [hxQ0, hxNotQ]

private lemma flatCutoff_weakDerivative {η : ℝ} {t₀ s t : ℝ} (hst : s < t) (ht : t ≤ t₀)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (flatQ t₀) (ball (0 : Cartesian) t₀) flatWallPairing
      u (fderiv ℝ u) p f Φ d b)
    (hu_cd : ContDiffOn ℝ 1 u (flatQ t)) :
    WeakDerivative volume halfSpace (fun x => shellCutoff s t x • u x)
      (fderiv ℝ (fun x => shellCutoff s t x • u x)) := by
  let ζ := shellCutoff s t
  let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
  have hζ_cont : Continuous ζ := (shellCutoff_contDiff hst).continuous
  have hdζ_cont : Continuous (fderiv ℝ ζ) := (shellCutoff_contDiff hst).continuous_fderiv (by norm_num)
  intro e φ hφ_cd hφ_supp hφ_sub
  let ηφ : Cartesian → ℝ := fun x => φ x * ζ x
  have hηφ_cd : ContDiff ℝ (⊤ : ℕ∞) ηφ := hφ_cd.mul (shellCutoff_contDiff hst)
  have hηφ_supp : HasCompactSupport ηφ := hφ_supp.mul_right
  have hηφ_sub : tsupport ηφ ⊆ flatQ t₀ :=
    subset_inter (tsupport_mul_subset_left.trans hφ_sub)
      ((tsupport_mul_subset_right.trans (shellCutoff_tsupport_ball hst)).trans (ball_subset_ball ht))
  have hW0 := hSol.weakGradient e ηφ hηφ_cd hηφ_supp hηφ_sub
  have hu_memQ : MemLp u 2 (volume.restrict (flatQ t)) :=
    hSol.velocity_memLp.mono_measure (Measure.restrict_mono (flatQ_subset_flatQ ht) le_rfl)
  have hG_memQ : MemLp (fderiv ℝ u) 2 (volume.restrict (flatQ t)) :=
    hSol.gradient_memLp.mono_measure (Measure.restrict_mono (flatQ_subset_flatQ ht) le_rfl)
  have hGe_memQ : MemLp (fun x => fderiv ℝ u x e) 2 (volume.restrict (flatQ t)) :=
    (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hG_memQ
  have hMemScalar : ∀ {c : Cartesian → ℝ}, Continuous c → HasCompactSupport c →
      MemLp c 2 (volume.restrict (flatQ t)) := fun hc hcs =>
    (hc.memLp_of_hasCompactSupport hcs).restrict (flatQ t)
  have hDφ_cont : Continuous (fun x => fderiv ℝ φ x e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ_cd.continuous_fderiv (by norm_num))
  have hDφ_supp : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
    (hφ_supp.fderiv ℝ).mono fun x hx h0 =>
      hx (by change (fderiv ℝ φ x) e = 0; rw [h0, zero_apply])
  have hDζ_cont : Continuous (fun x => fderiv ℝ ζ x e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp hdζ_cont
  have hInt1 : Integrable (fun x => fderiv ℝ φ x e • u_ζ x) (volume.restrict (flatQ t)) :=
    (memLp_one_iff_integrable.mp
      (hu_memQ.smul (hMemScalar (hDφ_cont.mul hζ_cont) hDφ_supp.mul_right))).congr
      (Eventually.of_forall fun x => by simp [u_ζ, mul_comm, smul_smul])
  have hInt2 : Integrable (fun x => (φ x * fderiv ℝ ζ x e) • u x) (volume.restrict (flatQ t)) :=
    memLp_one_iff_integrable.mp
      (hu_memQ.smul (hMemScalar (hφ_cd.continuous.mul hDζ_cont) hφ_supp.mul_right))
  have hInt3 : Integrable (fun x => φ x • (ζ x • fderiv ℝ u x e)) (volume.restrict (flatQ t)) :=
    (memLp_one_iff_integrable.mp
      (hGe_memQ.smul (hMemScalar (hφ_cd.continuous.mul hζ_cont) hφ_supp.mul_right))).congr
      (Eventually.of_forall fun x => by simp [smul_smul])
  have hDiff_prod : ∀ x, fderiv ℝ ηφ x e = fderiv ℝ φ x e * ζ x + φ x * fderiv ℝ ζ x e := fun x => by
    have hD : HasFDerivAt ηφ (φ x • fderiv ℝ ζ x + ζ x • fderiv ℝ φ x) x :=
      (hφ_cd.differentiable (by norm_num) x).hasFDerivAt.mul
        ((shellCutoff_contDiff hst).differentiable (by norm_num) x).hasFDerivAt
    change (fderiv ℝ ηφ x) e = _
    rw [hD.fderiv]
    simp [add_apply, smul_apply, smul_eq_mul]
    ring
  have hL_flat0 : ∫ x in flatQ t₀, fderiv ℝ ηφ x e • u x =
      ∫ x in flatQ t, fderiv ℝ ηφ x e • u x := by
    refine setIntegral_flatQ_eq_flatQ_of_subset ht fun x _ hxB => ?_
    rw [hDiff_prod x, show ζ x = 0 from shellCutoff_eq_zero_of_not_ball hst hxB,
      show fderiv ℝ ζ x = 0 from fderiv_shellCutoff_eq_zero_of_not_ball hst hxB]
    simp
  have hR_flat0 : ∫ x in flatQ t₀, ηφ x • fderiv ℝ u x e =
      ∫ x in flatQ t, ηφ x • fderiv ℝ u x e := by
    refine setIntegral_flatQ_eq_flatQ_of_subset ht fun x _ hxB => ?_
    dsimp only [ηφ, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hxB, mul_zero, zero_smul]
  have hL_half : ∫ x in halfSpace, fderiv ℝ φ x e • u_ζ x =
      ∫ x in flatQ t, fderiv ℝ φ x e • u_ζ x := by
    refine setIntegral_halfSpace_eq_flatQ fun x _ hxB => ?_
    dsimp only [u_ζ, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hxB, zero_smul, smul_zero]
  have hR_half : ∫ x in halfSpace, φ x • fderiv ℝ u_ζ x e =
      ∫ x in flatQ t, φ x • fderiv ℝ u_ζ x e := by
    refine setIntegral_halfSpace_eq_flatQ fun x _ hxB => ?_
    dsimp only [u_ζ, ζ]
    rw [fderiv_cutoff_smul_eq_zero_of_not_ball hst hxB, zero_apply, smul_zero]
  rw [hL_flat0, hR_flat0] at hW0
  rw [hL_half, hR_half]
  have hSplitL : (∫ x in flatQ t, fderiv ℝ ηφ x e • u x) =
      (∫ x in flatQ t, fderiv ℝ φ x e • u_ζ x) +
        ∫ x in flatQ t, (φ x * fderiv ℝ ζ x e) • u x := by
    rw [← integral_add hInt1 hInt2]
    refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ => ?_
    rw [hDiff_prod x, add_smul]
    simp [u_ζ, mul_comm, smul_smul]
  have hSplitR : (∫ x in flatQ t, ηφ x • fderiv ℝ u x e) =
      ∫ x in flatQ t, φ x • (ζ x • fderiv ℝ u x e) := by
    refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ => ?_
    dsimp only [ηφ]
    rw [smul_smul, mul_comm, ← smul_smul]
  have hSplitR_ζ : (∫ x in flatQ t, φ x • fderiv ℝ u_ζ x e) =
      (∫ x in flatQ t, φ x • (ζ x • fderiv ℝ u x e)) +
        ∫ x in flatQ t, (φ x * fderiv ℝ ζ x e) • u x := by
    rw [← integral_add hInt3 hInt2]
    refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x hx => ?_
    dsimp only [u_ζ, ζ]
    rw [fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hx]
    simp [ContinuousLinearMap.smulRight_apply, smul_add, smul_smul]
  rw [hSplitL, hSplitR] at hW0
  rw [hSplitR_ζ, eq_sub_of_add_eq hW0]
  abel

private lemma flatCutoff_divergence_ae {η : ℝ} {t₀ s t : ℝ} (hst : s < t) (ht : t ≤ t₀)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (flatQ t₀) (ball (0 : Cartesian) t₀) flatWallPairing
      u (fderiv ℝ u) p f Φ d b)
    (hu_cd : ContDiffOn ℝ 1 u (flatQ t)) :
    ∀ᵐ x ∂volume.restrict halfSpace,
      divergenceOf (fderiv ℝ (fun y => shellCutoff s t y • u y) x) =
        shellCutoff s t x * d x + fderiv ℝ (shellCutoff s t) x (u x) := by
  have hDivQ : ∀ᵐ x ∂volume.restrict (flatQ t), divergenceOf (fderiv ℝ u x) = d x :=
    ae_restrict_of_ae_restrict_of_subset (flatQ_subset_flatQ ht) hSol.divergence
  have hDivHalf : ∀ᵐ x ∂volume.restrict halfSpace, x ∈ ball (0 : Cartesian) t →
      divergenceOf (fderiv ℝ u x) = d x := by
    rw [ae_restrict_iff' isOpen_halfSpace.measurableSet]
    have hQ := (ae_restrict_iff' (isOpen_flatQ t).measurableSet).mp hDivQ
    filter_upwards [hQ] with x hx hH hB
    exact hx ⟨hH, hB⟩
  rw [ae_restrict_iff' isOpen_halfSpace.measurableSet]
  filter_upwards [(ae_restrict_iff' isOpen_halfSpace.measurableSet).mp hDivHalf] with x hx hxH
  by_cases hxB : x ∈ ball (0 : Cartesian) t
  · have hxQ : x ∈ flatQ t := ⟨hxH, hxB⟩
    rw [fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hxQ]
    have hLin : ∀ (c : ℝ) (A B : Tensor),
        divergenceOf (c • A + B) = c * divergenceOf A + divergenceOf B := fun c A B => by
      simp only [divergenceOf, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hLin, divergenceOf_smulRight_eq, hx hxH hxB]
  · rw [fderiv_cutoff_smul_eq_zero_of_not_ball hst hxB,
      shellCutoff_eq_zero_of_not_ball hst hxB, fderiv_shellCutoff_eq_zero_of_not_ball hst hxB]
    simp [divergenceOf]

private lemma flatCutoff_momentum {η : ℝ} {t₀ s t : ℝ} (hst : s < t) (ht : t ≤ t₀)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (flatQ t₀) (ball (0 : Cartesian) t₀) flatWallPairing
      u (fderiv ℝ u) p f Φ d b)
    (hu_cd : ContDiffOn ℝ 1 u (flatQ t))
    (hΦ_mem : MemLp Φ 2 (volume.restrict (flatQ t)))
    (hf_int : IntegrableOn f (flatQ t)) :
    let ζ := shellCutoff s t
    let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
    let p_ζ : Cartesian → ℝ := fun x => ζ x • p x
    let f_cut : Cartesian → Cartesian := fun x =>
      ζ x • f x - (stress η (p x) (fderiv ℝ u x) + Φ x) (gradVecCLM (fderiv ℝ ζ x))
    let Φ_cut : Cartesian → Tensor := fun x =>
      ζ x • Φ x - (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x))
    let b_cut : Transverse → Cartesian := fun z' => ζ (toHalfSpace z' 0) • b (toHalfSpace z' 0)
    ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x)
        (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f_cut x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b_cut z', ψ (toHalfSpace z' 0)⟫_ℝ := by
  intro ζ u_ζ p_ζ f_cut Φ_cut b_cut ψ hψ_cd hψ_supp
  have hζ_cont : Continuous ζ := (shellCutoff_contDiff hst).continuous
  have hdζ_cont : Continuous (fderiv ℝ ζ) := (shellCutoff_contDiff hst).continuous_fderiv (by norm_num)
  have hζ_le1 : ∀ x : Cartesian, |ζ x| ≤ 1 := fun x =>
    abs_le.mpr ⟨by linarith [(shellCutoff_bounds hst x).1], (shellCutoff_bounds hst x).2⟩
  let φ : Cartesian → Cartesian := fun x => ζ x • ψ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (shellCutoff_contDiff hst).smul hψ_cd
  have hφ_supp : HasCompactSupport φ :=
    (shellCutoff_hasCompactSupport hst).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (Function.support_smul_subset_left ζ ψ))
  have hφ_sub : tsupport φ ⊆ ball (0 : Cartesian) t₀ :=
    ((closure_mono (Function.support_smul_subset_left ζ ψ)).trans
      (shellCutoff_tsupport_ball hst)).trans (ball_subset_ball ht)
  have hMom0 := hSol.momentum φ hφ_cd hφ_supp hφ_sub
  let S : Cartesian → Tensor := fun x => stress η (p x) (fderiv ℝ u x) + Φ x
  have hS_memQ : MemLp S 2 (volume.restrict (flatQ t)) :=
    memLp_stress_plus_of_localWeak
      (hSol.pressure_memLp.mono_measure (Measure.restrict_mono (flatQ_subset_flatQ ht) le_rfl))
      (hSol.gradient_memLp.mono_measure (Measure.restrict_mono (flatQ_subset_flatQ ht) le_rfl))
      hΦ_mem
  have hDψ_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by norm_num)
  have hMemTen : ∀ {T : Cartesian → Tensor}, Continuous T → HasCompactSupport T →
      MemLp T 2 (volume.restrict (flatQ t)) := fun hT hTs =>
    (hT.memLp_of_hasCompactSupport hTs).restrict (flatQ t)
  have hA_cont : Continuous (fun x => ζ x • fderiv ℝ ψ x) := hζ_cont.smul hDψ_cont
  have hA_supp : HasCompactSupport (fun x => ζ x • fderiv ℝ ψ x) :=
    (shellCutoff_hasCompactSupport hst).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (Function.support_smul_subset_left ζ (fderiv ℝ ψ)))
  have hB_cont : Continuous (fun x => (fderiv ℝ ζ x).smulRight (ψ x)) := by
    have hFun : (fun x => (fderiv ℝ ζ x).smulRight (ψ x)) =
        fun x => (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ ζ x)) (ψ x) := rfl
    rw [hFun]
    exact (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous₂.comp
      (hdζ_cont.prodMk hψ_cd.continuous)
  have hB_supp : HasCompactSupport (fun x => (fderiv ℝ ζ x).smulRight (ψ x)) :=
    ((shellCutoff_hasCompactSupport hst).fderiv ℝ).mono fun x hx h0 =>
      hx (by change (fderiv ℝ ζ x).smulRight (ψ x) = 0; rw [h0]; ext v; simp)
  have hInt_L : Integrable (fun x => frobeniusPairing (S x) (ζ x • fderiv ℝ ψ x))
      (volume.restrict (flatQ t)) :=
    integrable_frobeniusPairing_flatQ hS_memQ (hMemTen hA_cont hA_supp)
  have hInt_M : Integrable (fun x => frobeniusPairing (S x) ((fderiv ℝ ζ x).smulRight (ψ x)))
      (volume.restrict (flatQ t)) :=
    integrable_frobeniusPairing_flatQ hS_memQ (hMemTen hB_cont hB_supp)
  have hInt_fζψ : Integrable (fun x => ⟪ζ x • f x, ψ x⟫_ℝ) (volume.restrict (flatQ t)) := by
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_global_norm_bound_of_hasCompactSupport hψ_supp hψ_cd.continuous
    have hMeas : AEStronglyMeasurable (fun x => ⟪ζ x • f x, ψ x⟫_ℝ) (volume.restrict (flatQ t)) :=
      ((hζ_cont.aestronglyMeasurable.smul hf_int.aestronglyMeasurable).inner
        hψ_cd.continuous.aestronglyMeasurable)
    refine (hf_int.norm.const_mul Mψ).mono hMeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hMψ_nn, Real.norm_of_nonneg (norm_nonneg _)]
    calc
      |⟪ζ x • f x, ψ x⟫_ℝ| ≤ ‖ζ x • f x‖ * ‖ψ x‖ := abs_real_inner_le_norm _ _
      _ = (|ζ x| * ‖f x‖) * ‖ψ x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 * ‖f x‖) * Mψ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hζ_le1 x) (norm_nonneg _)) (hMψ x)
            (norm_nonneg _) (by positivity)
      _ = Mψ * ‖f x‖ := by ring
  have hfderiv_φ : ∀ x, fderiv ℝ φ x = ζ x • fderiv ℝ ψ x + (fderiv ℝ ζ x).smulRight (ψ x) :=
    fun x => (((shellCutoff_contDiff hst).differentiable (by norm_num) x).hasFDerivAt.smul
      ((hψ_cd.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  have hLHS_half :
      ∫ x in halfSpace,
        frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x) (fderiv ℝ ψ x) =
        ∫ x in flatQ t, frobeniusPairing (S x) (ζ x • fderiv ℝ ψ x) := by
    rw [setIntegral_halfSpace_eq_flatQ fun x _ hxB => ?_]
    · refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x hxQ => ?_
      have hStr : stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x = ζ x • S x := by
        dsimp only [p_ζ, Φ_cut, S]
        rw [smul_eq_mul, fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hxQ, stress_cutoff_eq, smul_add]
        abel
      rw [hStr, frobeniusPairing_smul_left, ← frobeniusPairing_smul_right]
    · dsimp only [p_ζ, u_ζ, Φ_cut, ζ]
      rw [shellCutoff_eq_zero_of_not_ball hst hxB, fderiv_shellCutoff_eq_zero_of_not_ball hst hxB,
        fderiv_cutoff_smul_eq_zero_of_not_ball hst hxB]
      simp [stress, strain, frobeniusPairing]
  have hLHS_flat0 :
      ∫ x in flatQ t₀, frobeniusPairing (S x) (fderiv ℝ φ x) =
        (∫ x in flatQ t, frobeniusPairing (S x) (ζ x • fderiv ℝ ψ x)) +
          ∫ x in flatQ t, frobeniusPairing (S x) ((fderiv ℝ ζ x).smulRight (ψ x)) := by
    have hSub0 : ∫ x in flatQ t₀, frobeniusPairing (S x) (fderiv ℝ φ x) =
        ∫ x in flatQ t, frobeniusPairing (S x) (fderiv ℝ φ x) := by
      refine setIntegral_flatQ_eq_flatQ_of_subset ht fun x _ hxB => ?_
      rw [hfderiv_φ x, show ζ x = 0 from shellCutoff_eq_zero_of_not_ball hst hxB,
        show fderiv ℝ ζ x = 0 from fderiv_shellCutoff_eq_zero_of_not_ball hst hxB]
      simp [frobeniusPairing]
    rw [hSub0, ← integral_add hInt_L hInt_M]
    refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ => ?_
    rw [hfderiv_φ x, frobeniusPairing_add_right]
  have hRHS_f0 :
      ∫ x in flatQ t₀, ⟪f x, φ x⟫_ℝ = ∫ x in flatQ t, ⟪ζ x • f x, ψ x⟫_ℝ := by
    have hSub0 : ∫ x in flatQ t₀, ⟪f x, φ x⟫_ℝ = ∫ x in flatQ t, ⟪f x, φ x⟫_ℝ := by
      refine setIntegral_flatQ_eq_flatQ_of_subset ht fun x _ hxB => ?_
      dsimp only [φ, ζ]
      rw [shellCutoff_eq_zero_of_not_ball hst hxB, zero_smul, inner_zero_right]
    rw [hSub0]
    refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ => ?_
    dsimp only [φ]
    rw [real_inner_smul_right, real_inner_smul_left]
  have hRHS_fcut :
      ∫ x in halfSpace, ⟪f_cut x, ψ x⟫_ℝ =
        (∫ x in flatQ t, ⟪ζ x • f x, ψ x⟫_ℝ) -
          ∫ x in flatQ t, frobeniusPairing (S x) ((fderiv ℝ ζ x).smulRight (ψ x)) := by
    rw [setIntegral_halfSpace_eq_flatQ (t := t) fun x _ hxB => ?_]
    · have hInt_M' : Integrable (fun x => ⟪S x (gradVecCLM (fderiv ℝ ζ x)), ψ x⟫_ℝ)
          (volume.restrict (flatQ t)) :=
        hInt_M.congr (Eventually.of_forall fun x => frobeniusPairing_smulRight_eq (S x) (fderiv ℝ ζ x) (ψ x))
      have hMEq : ∫ x in flatQ t, frobeniusPairing (S x) ((fderiv ℝ ζ x).smulRight (ψ x)) =
          ∫ x in flatQ t, ⟪S x (gradVecCLM (fderiv ℝ ζ x)), ψ x⟫_ℝ :=
        setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ =>
          frobeniusPairing_smulRight_eq (S x) (fderiv ℝ ζ x) (ψ x)
      rw [hMEq, ← integral_sub hInt_fζψ hInt_M']
      refine setIntegral_congr_fun (isOpen_flatQ t).measurableSet fun x _ => ?_
      dsimp only [f_cut]
      rw [inner_sub_left]
    · rw [show f_cut x = 0 by
        dsimp only [f_cut, ζ]
        rw [shellCutoff_eq_zero_of_not_ball hst hxB, fderiv_shellCutoff_eq_zero_of_not_ball hst hxB]
        simp, inner_zero_left]
  have hWall : flatWallPairing b φ = ∫ z' : Transverse, ⟪b_cut z', ψ (toHalfSpace z' 0)⟫_ℝ := by
    rw [flatWallPairing_eq_halfSpace]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    dsimp only [φ, b_cut]
    rw [real_inner_smul_right, real_inner_smul_left]
  rw [hLHS_flat0, hRHS_f0, hWall] at hMom0
  rw [hLHS_half, hRHS_fcut]
  linarith

/-- Multiplying `(u, p)` on `flatQ t₀` by `ζ = shellCutoff s t` produces a global half-space
weak solution with explicit lower-order cutoff source terms vanishing outside `ball 0 t`. -/
private lemma flatCutoff_stokes_halfSpace {η : ℝ} {t₀ s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ t₀)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (flatQ t₀) (ball (0 : Cartesian) t₀) flatWallPairing
      u (fderiv ℝ u) p f Φ d b)
    (hu_cd : ContDiffOn ℝ 1 u (flatQ t))
    (hp_cont : ContinuousOn p (flatQ t))
    (hΦ_mem : MemLp Φ 2 (volume.restrict (flatQ t)))
    (hf_int : IntegrableOn f (flatQ t))
    {Cu Cdu Cp : ℝ}
    (hu_bd : ∀ x ∈ flatQ t, ‖u x‖ ≤ Cu)
    (hdu_bd : ∀ x ∈ flatQ t, ‖fderiv ℝ u x‖ ≤ Cdu)
    (hp_bd : ∀ x ∈ flatQ t, ‖p x‖ ≤ Cp) :
    let ζ := shellCutoff s t
    let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
    let p_ζ : Cartesian → ℝ := fun x => ζ x • p x
    let f_cut : Cartesian → Cartesian := fun x =>
      ζ x • f x - (stress η (p x) (fderiv ℝ u x) + Φ x) (gradVecCLM (fderiv ℝ ζ x))
    let Φ_cut : Cartesian → Tensor := fun x =>
      ζ x • Φ x - (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x))
    let d_cut : Cartesian → ℝ := fun x => ζ x * d x + fderiv ℝ ζ x (u x)
    let b_cut : Transverse → Cartesian := fun z' => ζ (toHalfSpace z' 0) • b (toHalfSpace z' 0)
    ContinuousOn u_ζ halfSpace ∧
    ContinuousOn p_ζ halfSpace ∧
    WeakDerivative volume halfSpace u_ζ (fderiv ℝ u_ζ) ∧
    (∀ R : ℝ, 0 < R → MemLp u_ζ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R))) ∧
    MemLp u_ζ 6 (volume.restrict halfSpace) ∧
    MemLp (fderiv ℝ u_ζ) 2 (volume.restrict halfSpace) ∧
    MemLp p_ζ 2 (volume.restrict halfSpace) ∧
    (∀ x ∈ halfSpace, t ≤ ‖x‖ → f_cut x = 0) ∧
    (∀ x ∈ halfSpace, t ≤ ‖x‖ → Φ_cut x = 0) ∧
    (∀ x ∈ halfSpace, t ≤ ‖x‖ → d_cut x = 0) ∧
    (∀ z' : Transverse, t ≤ ‖z'‖ → b_cut z' = 0) ∧
    (∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (fderiv ℝ u_ζ x) = d_cut x) ∧
    (∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x)
        (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f_cut x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b_cut z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
  intro ζ u_ζ p_ζ f_cut Φ_cut d_cut b_cut
  have ht_pos : 0 < t := hs.trans hst
  have huζ_cd : ContDiffOn ℝ 1 u_ζ halfSpace := contDiffOn_cutoff_smul hst hu_cd
  have huζ_cont : ContinuousOn u_ζ halfSpace := huζ_cd.continuousOn
  have hpζ_cont : ContinuousOn p_ζ halfSpace := continuousOn_cutoff_smul hst hp_cont
  have hduζ_cont : ContinuousOn (fderiv ℝ u_ζ) halfSpace :=
    (huζ_cd.continuousOn_fderivWithin isOpen_halfSpace.uniqueDiffOn le_rfl).congr
      fun x hx => (fderivWithin_of_isOpen isOpen_halfSpace hx).symm
  have hdζ_cont : Continuous (fderiv ℝ ζ) := (shellCutoff_contDiff hst).continuous_fderiv (by norm_num)
  have hdζ_supp : HasCompactSupport (fderiv ℝ ζ) := (shellCutoff_hasCompactSupport hst).fderiv ℝ
  obtain ⟨Mζ₁, hMζ₁_nn, hMζ₁⟩ :=
    exists_global_norm_bound_of_hasCompactSupport hdζ_supp hdζ_cont
  have hζ_le1 : ∀ x : Cartesian, |ζ x| ≤ 1 := fun x =>
    abs_le.mpr ⟨by linarith [(shellCutoff_bounds hst x).1], (shellCutoff_bounds hst x).2⟩
  have huζ_bd : ∀ x ∈ flatQ t, ‖u_ζ x‖ ≤ 1 * max Cu 0 := fun x hx => by
    dsimp only [u_ζ]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hζ_le1 x) ((hu_bd x hx).trans (le_max_left Cu 0)) (norm_nonneg _) zero_le_one
  have hpζ_bd : ∀ x ∈ flatQ t, ‖p_ζ x‖ ≤ 1 * max Cp 0 := fun x hx => by
    dsimp only [p_ζ]
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hζ_le1 x)
      ((by simpa [Real.norm_eq_abs] using hp_bd x hx : |p x| ≤ Cp).trans (le_max_left Cp 0))
      (abs_nonneg _) zero_le_one
  have hduζ_bd : ∀ x ∈ flatQ t, ‖fderiv ℝ u_ζ x‖ ≤ 1 * max Cdu 0 + Mζ₁ * max Cu 0 := fun x hx => by
    rw [fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hx]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖ζ x • fderiv ℝ u x‖ ≤ 1 * max Cdu 0 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hζ_le1 x) ((hdu_bd x hx).trans (le_max_left Cdu 0))
        (norm_nonneg _) zero_le_one
    have h2 : ‖(fderiv ℝ ζ x).smulRight (u x)‖ ≤ Mζ₁ * max Cu 0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMζ₁_nn (le_max_right Cu 0)) fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      have hg : |fderiv ℝ ζ x v| ≤ Mζ₁ * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact (fderiv ℝ ζ x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hMζ₁ x) (norm_nonneg v))
      calc
        |fderiv ℝ ζ x v| * ‖u x‖ ≤ (Mζ₁ * ‖v‖) * max Cu 0 :=
            mul_le_mul hg ((hu_bd x hx).trans (le_max_left Cu 0)) (norm_nonneg _)
              (mul_nonneg hMζ₁_nn (norm_nonneg v))
        _ = Mζ₁ * max Cu 0 * ‖v‖ := by ring
    exact add_le_add h1 h2
  have huζ_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → u_ζ x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    dsimp only [u_ζ, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, zero_smul]
  have hpζ_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → p_ζ x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    dsimp only [p_ζ, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, zero_smul]
  have hduζ_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → fderiv ℝ u_ζ x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact fderiv_cutoff_smul_eq_zero_of_not_ball hst hNot
  have huζ_mem6 : MemLp u_ζ 6 (volume.restrict halfSpace) :=
    memLp_of_bounded_compact_flatQ ht_pos (huζ_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet)
      huζ_zero huζ_bd 6
  have huζ_mem2 : MemLp u_ζ 2 (volume.restrict halfSpace) :=
    memLp_of_bounded_compact_flatQ ht_pos (huζ_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet)
      huζ_zero huζ_bd 2
  have huζ_loc : ∀ R : ℝ, 0 < R → MemLp u_ζ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) :=
    fun _ _ => huζ_mem2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hduζ_mem2 : MemLp (fderiv ℝ u_ζ) 2 (volume.restrict halfSpace) :=
    memLp_of_bounded_compact_flatQ ht_pos (hduζ_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet)
      hduζ_zero hduζ_bd 2
  have hpζ_mem2 : MemLp p_ζ 2 (volume.restrict halfSpace) :=
    memLp_of_bounded_compact_flatQ ht_pos (hpζ_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet)
      hpζ_zero hpζ_bd 2
  have hfcut_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → f_cut x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    dsimp only [f_cut, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, fderiv_shellCutoff_eq_zero_of_not_ball hst hNot]
    simp
  have hΦcut_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → Φ_cut x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    dsimp only [Φ_cut, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, fderiv_shellCutoff_eq_zero_of_not_ball hst hNot]
    ext v
    simp [strain]
  have hdcut_zero : ∀ x ∈ halfSpace, t ≤ ‖x‖ → d_cut x = 0 := fun x _ hx => by
    have hNot : x ∉ ball (0 : Cartesian) t := by simpa [Metric.mem_ball, dist_zero_right] using hx
    dsimp only [d_cut, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, fderiv_shellCutoff_eq_zero_of_not_ball hst hNot]
    simp
  have hbcut_zero : ∀ z' : Transverse, t ≤ ‖z'‖ → b_cut z' = 0 := fun z' hz' => by
    have hNorm : ‖toHalfSpace z' 0‖ = ‖z'‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z'),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp [toHalfSpace]
    have hNot : toHalfSpace z' 0 ∉ ball (0 : Cartesian) t := by
      simpa [Metric.mem_ball, dist_zero_right, hNorm] using hz'
    dsimp only [b_cut, ζ]
    rw [shellCutoff_eq_zero_of_not_ball hst hNot, zero_smul]
  exact ⟨huζ_cont, hpζ_cont, flatCutoff_weakDerivative hst ht hSol hu_cd,
    huζ_loc, huζ_mem6, hduζ_mem2, hpζ_mem2,
    hfcut_zero, hΦcut_zero, hdcut_zero, hbcut_zero,
    flatCutoff_divergence_ae hst ht hSol hu_cd,
    flatCutoff_momentum hst ht hSol hu_cd hΦ_mem hf_int⟩

/-! ### Part 3B: Perturbation bounds, one-step Schauder cutoff estimate, and dyadic iteration -/

private noncomputable def scalarToTensorCLM : ℝ →L[ℝ] Tensor :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)

@[simp] private lemma scalarToTensorCLM_apply (s : ℝ) :
    scalarToTensorCLM s = s • ContinuousLinearMap.id ℝ Cartesian := rfl

private lemma norm_scalarToTensorCLM_le : ‖scalarToTensorCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
  rw [one_mul, scalarToTensorCLM_apply, norm_smul, Real.norm_eq_abs]
  have hid : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  calc
    |s| * ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hid (abs_nonneg s)
    _ = ‖s‖ := by rw [mul_one, Real.norm_eq_abs]

private lemma norm_strainCLM_le (A : Tensor) : ‖strainCLM A‖ ≤ ‖A‖ := by
  change ‖strain A‖ ≤ ‖A‖
  exact (strainCLM.le_opNorm A).trans (mul_le_of_le_one_left (norm_nonneg A)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma flatSumJetSup_le (m : ℕ) :
    ∃ C_s C_l : ℝ, 0 ≤ C_s ∧ 0 ≤ C_l ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {t l β B : ℝ}, 0 < t → 0 < l → l ≤ 1 → 8 * l ≤ t → 0 ≤ β → β ≤ 1 →
        ∀ {w : Cartesian → F} (J : ClosedPatchJets (flatQ t) w m),
        HolderBudget J β B → MemLp w 2 (volume.restrict (flatQ t)) →
        ∑ j ∈ Finset.range (m + 1), flatJetSup J j ≤
          C_s * l ^ β * flatHolderSemi J β + C_l * (l⁻¹) ^ (m + 3) * l2Norm (flatQ t) w := by
  cases m with
  | zero =>
    obtain ⟨C_l, hCl0, hTop⟩ := halfBox_jetSup_top 0
    refine ⟨11 / 2, C_l, by norm_num, hCl0, ?_⟩
    intro F _ _ _ t l β B ht hl hl1 hlt hβ₀ hβ₁ w J hJ hwL2
    rw [Finset.sum_range_one]
    have hT := hTop ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2
    have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
    have hPow : (l⁻¹) ^ (0 + 2 : ℕ) ≤ (l⁻¹) ^ (0 + 3 : ℕ) := pow_le_pow_right₀ hInvGe1 (by omega)
    have hL2nn : 0 ≤ l2Norm (flatQ t) w := ENNReal.toReal_nonneg
    have hT2 : C_l * (l⁻¹) ^ (0 + 2 : ℕ) * l2Norm (flatQ t) w ≤
        C_l * (l⁻¹) ^ (0 + 3 : ℕ) * l2Norm (flatQ t) w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hCl0) hL2nn
    linarith
  | succ n =>
    obtain ⟨C_a, C_b, hCa0, hCb0, hLow⟩ := halfBox_interpolation_lower_norm n
    obtain ⟨C_t, hCt0, hTop⟩ := halfBox_jetSup_top (n + 1)
    refine ⟨C_a + 11 / 2, C_b + C_t, by positivity, by positivity, ?_⟩
    intro F _ _ _ t l β B ht hl hl1 hlt hβ₀ hβ₁ w J hJ hwL2
    rw [Finset.sum_range_succ]
    have hLowLe := hLow ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2
    have hTopLe := hTop ht hl hl1 hlt hβ₀ hβ₁ J hJ hwL2
    have hJLeSum : ∑ i ∈ Finset.range (n + 1), flatJetSup J i ≤
        flatHolderNorm (closedPatchJetsOfLe J (Nat.le_succ n)) β := by
      have hEq : ∑ i ∈ Finset.range (n + 1), flatJetSup (closedPatchJetsOfLe J (Nat.le_succ n)) i =
          ∑ i ∈ Finset.range (n + 1), flatJetSup J i :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [← hEq]
      dsimp only [flatHolderNorm]
      have hS0 : 0 ≤ flatHolderSemi (closedPatchJetsOfLe J (Nat.le_succ n)) β :=
        flatHolderSemi_nonneg _ (holderBudget_ofLe_flatQ_inter ht J hβ₀ hβ₁ hJ hl)
      linarith
    have hLleβ : l ≤ l ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl hl1 hβ₁
    have hInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
    have hInvPow : (l⁻¹) ^ (n + 1 + 2 : ℕ) ≤ (l⁻¹) ^ (n + 1 + 3 : ℕ) :=
      pow_le_pow_right₀ hInvGe1 (by omega)
    have hInvPow4 : (l⁻¹) ^ (n + 4 : ℕ) = (l⁻¹) ^ (n + 1 + 3 : ℕ) := by ring_nf
    rw [hInvPow4] at hLowLe
    have hSemi0 : 0 ≤ flatHolderSemi J β := flatHolderSemi_nonneg J hJ
    have hL2nn : 0 ≤ l2Norm (flatQ t) w := ENNReal.toReal_nonneg
    have hS1 : C_a * l * flatHolderSemi J β ≤ C_a * l ^ β * flatHolderSemi J β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLleβ hCa0) hSemi0
    have hS2 : C_t * (l⁻¹) ^ (n + 1 + 2 : ℕ) * l2Norm (flatQ t) w ≤
        C_t * (l⁻¹) ^ (n + 1 + 3 : ℕ) * l2Norm (flatQ t) w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvPow hCt0) hL2nn
    linarith

/-- Extend `HolderData` from `ball 0 t` to `ball 0 R_big` when `tsupport g ⊆ ball 0 t` (`0 < t ≤ R_big`). -/
private lemma extend_ball_holderData_of_tsupport {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t R_big : ℝ} (ht : 0 < t) (_htR : t ≤ R_big) {g : E → F} {k : ℕ} {β B : ℝ}
    (hβ₀ : 0 ≤ β) (hg : HolderData (ball (0 : E) t) g k β B)
    (hgSupp : tsupport g ⊆ ball (0 : E) t) :
    HolderData (ball (0 : E) R_big) g k β B := by
  classical
  obtain ⟨J, M, H, hBd, hSum⟩ := hg
  have hJetZero : ∀ j ≤ k, ∀ x ∈ closure (ball (0 : E) t), x ∉ ball (0 : E) t → J.jet j x = 0 := by
    intro j hj x hxCl hxNot
    have hxNotT : x ∉ tsupport g := fun h => hxNot (hgSupp h)
    have hOpenC : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
    have hIn : (tsupport g)ᶜ ∈ 𝓝[ball (0 : E) t] x :=
      nhdsWithin_le_nhds (hOpenC.mem_nhds hxNotT)
    have hZeroOn : ∀ y ∈ ball (0 : E) t ∩ (tsupport g)ᶜ, J.jet j y = 0 := by
      intro y hy
      rw [J.agree j hj hy.1, iteratedFDerivWithin_of_isOpen j isOpen_ball hy.1]
      have hEvY : g =ᶠ[𝓝 y] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy.2] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [iteratedFDeriv_eq_of_eventuallyEq hEvY j,
        show (0 : E → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_fun_zero]
      rfl
    have hTend : Tendsto (J.jet j) (𝓝[ball (0 : E) t] x) (𝓝 (J.jet j x)) :=
      (J.continuous j hj x hxCl).mono_left (nhdsWithin_mono x subset_closure)
    have hZeroTend : Tendsto (J.jet j) (𝓝[ball (0 : E) t] x) (𝓝 (0 : SpatialJet E F j)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hIn] with y hyB hyC
      exact (hZeroOn y ⟨hyB, hyC⟩).symm
    have : NeBot (𝓝[ball (0 : E) t] x) := mem_closure_iff_nhdsWithin_neBot.mp hxCl
    exact tendsto_nhds_unique hTend hZeroTend
  let jetExt : ∀ j : ℕ, E → SpatialJet E F j :=
    fun j x => if x ∈ closure (ball (0 : E) t) then J.jet j x else 0
  have hContExt : ∀ j ≤ k, ContinuousOn (jetExt j) (closure (ball (0 : E) R_big)) := by
    intro j hj
    rw [Metric.continuousOn_iff]
    intro x _ ε hε
    by_cases hxCl : x ∈ closure (ball (0 : E) t)
    · have hContX := (Metric.continuousOn_iff.mp (J.continuous j hj)) x hxCl ε hε
      obtain ⟨δ, hδ, hδ_bd⟩ := hContX
      by_cases hxB : x ∈ ball (0 : E) t
      · rw [mem_ball_zero_iff] at hxB
        refine ⟨min δ (t - ‖x‖), lt_min hδ (sub_pos.mpr hxB), fun y _ hyDist => ?_⟩
        have hyNorm : ‖y‖ < t := by
          have hyD : ‖y - x‖ < t - ‖x‖ := by
            rw [← dist_eq_norm]
            exact (mem_ball.mp hyDist).trans_le (min_le_right _ _)
          linarith [norm_sub_norm_le y x]
        have hyCl : y ∈ closure (ball (0 : E) t) := subset_closure (by simpa [mem_ball_zero_iff] using hyNorm)
        dsimp only [jetExt]
        simp only [hyCl, ↓reduceIte, hxCl]
        exact hδ_bd y hyCl ((mem_ball.mp hyDist).trans_le (min_le_left _ _))
      · have hxZero : J.jet j x = 0 := hJetZero j hj x hxCl hxB
        refine ⟨δ, hδ, fun y _ hyDist => ?_⟩
        dsimp only [jetExt]
        simp only [hxCl, ↓reduceIte, hxZero]
        by_cases hyCl : y ∈ closure (ball (0 : E) t)
        · simp only [hyCl, ↓reduceIte]
          rw [← hxZero]
          exact hδ_bd y hyCl hyDist
        · simp only [hyCl, ↓reduceIte, dist_self]
          exact hε
    · rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff, not_le] at hxCl
      refine ⟨‖x‖ - t, sub_pos.mpr hxCl, fun y _ hyDist => ?_⟩
      have hxNotCl : x ∉ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff]
        exact hxCl.not_ge
      have hyOut : y ∉ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff, not_le]
        have hyD : ‖y - x‖ < ‖x‖ - t := by
          rw [← dist_eq_norm]
          exact mem_ball.mp hyDist
        rw [norm_sub_rev] at hyD
        linarith [norm_sub_norm_le x y]
      dsimp only [jetExt]
      simp only [hyOut, ↓reduceIte, hxNotCl, dist_self]
      exact hε
  have hContCD : ContDiffOn ℝ k g (ball (0 : E) R_big) := by
    intro x _
    by_cases hxB : x ∈ ball (0 : E) t
    · exact (J.contDiffOn x hxB).contDiffAt (isOpen_ball.mem_nhds hxB) |>.contDiffWithinAt
    · have hNot : x ∉ tsupport g := fun h => hxB (hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
  have hAgree : ∀ j ≤ k, EqOn (jetExt j) (iteratedFDerivWithin ℝ j g (ball (0 : E) R_big))
      (ball (0 : E) R_big) := by
    intro j hj x hx
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
    by_cases hxB : x ∈ ball (0 : E) t
    · dsimp only [jetExt]
      simp only [subset_closure hxB, ↓reduceIte]
      rw [J.agree j hj hxB, iteratedFDerivWithin_of_isOpen j isOpen_ball hxB]
    · have hNot : x ∉ tsupport g := fun h => hxB (hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [iteratedFDeriv_eq_of_eventuallyEq hEv j,
        show (0 : E → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_fun_zero]
      dsimp only [jetExt]
      split_ifs with hxCl
      · exact hJetZero j hj x hxCl hxB
      · rfl
  let J_ext : ClosedPatchJets (ball (0 : E) R_big) g k :=
    { isOpen := isOpen_ball
      contDiffOn := hContCD
      jet := jetExt
      agree := hAgree
      continuous := hContExt }
  refine ⟨J_ext, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x _
    dsimp only [J_ext, jetExt]
    split_ifs with hxCl
    · exact hBd.jet_le j hj x hxCl
    · rw [norm_zero]; exact hBd.M_nonneg j hj
  · intro x _ y _ hxy
    dsimp only [J_ext, jetExt]
    by_cases hx : x ∈ closure (ball (0 : E) t) <;> by_cases hy : y ∈ closure (ball (0 : E) t)
    · simp only [hx, ↓reduceIte, hy]
      exact hBd.increment_le x hx y hy hxy
    · have hyOut : t < ‖y‖ := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hy
        exact lt_of_not_ge hy
      have hxLe : ‖x‖ ≤ t := by
        rwa [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hx
      let fNorm : ℝ → ℝ := fun r => ‖(1 - r) • x + r • y‖ - t
      have hfCont : ContinuousOn fNorm (Icc 0 1) :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).norm.sub continuous_const |>.continuousOn
      have hf0 : fNorm 0 ≤ 0 := by simp [fNorm]; exact hxLe
      have hf1 : 0 ≤ fNorm 1 := by simp [fNorm]; exact hyOut.le
      obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc zero_le_one hfCont ⟨hf0, hf1⟩
      let z : E := (1 - s) • x + s • y
      have hzNorm : ‖z‖ = t := sub_eq_zero.mp hsEq
      have hzCl : z ∈ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff]
        exact hzNorm.le
      have hzNot : z ∉ ball (0 : E) t := by
        rw [mem_ball_zero_iff]; exact hzNorm.not_lt
      have hzJet0 : J.jet k z = 0 := hJetZero k le_rfl z hzCl hzNot
      have hDistXZ : dist x z ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hEqZ : x - z = s • (x - y) := by
          dsimp only [z]
          module
        rw [hEqZ, norm_smul, Real.norm_of_nonneg hsIcc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hsIcc.2
      simp only [hx, ↓reduceIte, hy]
      rw [sub_zero]
      by_cases hxz : x = z
      · rw [hxz, hzJet0, norm_zero]
        exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg _)
      · calc
          ‖J.jet k x‖ = ‖J.jet k x - J.jet k z‖ := by rw [hzJet0, sub_zero]
          _ ≤ H * dist x z ^ β := hBd.increment_le x hx z hzCl hxz
          _ ≤ H * dist x y ^ β :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀) hBd.H_nonneg
    · have hxOut : t < ‖x‖ := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hx
        exact lt_of_not_ge hx
      have hyLe : ‖y‖ ≤ t := by
        rwa [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hy
      let fNorm : ℝ → ℝ := fun r => ‖(1 - r) • y + r • x‖ - t
      have hfCont : ContinuousOn fNorm (Icc 0 1) :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).norm.sub continuous_const |>.continuousOn
      have hf0 : fNorm 0 ≤ 0 := by simp [fNorm]; exact hyLe
      have hf1 : 0 ≤ fNorm 1 := by simp [fNorm]; exact hxOut.le
      obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc zero_le_one hfCont ⟨hf0, hf1⟩
      let z : E := (1 - s) • y + s • x
      have hzNorm : ‖z‖ = t := sub_eq_zero.mp hsEq
      have hzCl : z ∈ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff]
        exact hzNorm.le
      have hzNot : z ∉ ball (0 : E) t := by
        rw [mem_ball_zero_iff]; exact hzNorm.not_lt
      have hzJet0 : J.jet k z = 0 := hJetZero k le_rfl z hzCl hzNot
      have hDistZY : dist z y ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hEqZ : z - y = s • (x - y) := by
          dsimp only [z]
          module
        rw [hEqZ, norm_smul, Real.norm_of_nonneg hsIcc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hsIcc.2
      simp only [hx, ↓reduceIte, hy]
      rw [zero_sub, norm_neg]
      by_cases hyz : z = y
      · rw [← hyz, hzJet0, norm_zero]
        exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg _)
      · calc
          ‖J.jet k y‖ = ‖J.jet k z - J.jet k y‖ := by rw [hzJet0, zero_sub, norm_neg]
          _ ≤ H * dist z y ^ β := hBd.increment_le z hzCl y hy hyz
          _ ≤ H * dist x y ^ β :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistZY hβ₀) hBd.H_nonneg
    · simp only [hx, ↓reduceIte, hy, sub_zero, norm_zero]
      exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg _)

private noncomputable def toFlatZeroCLM : Transverse →L[ℝ] Cartesian :=
  toFlatPlaneCLM.comp (ContinuousLinearMap.inl ℝ Transverse ℝ)

@[simp] private lemma toFlatZeroCLM_apply (w : Transverse) :
    toFlatZeroCLM w = toHalfSpace w 0 := by
  change toFlatPlaneCLM (w, 0) = toHalfSpace w 0
  rw [toFlatPlaneCLM_apply]
  rfl

private lemma norm_toFlatZeroCLM_apply (w : Transverse) : ‖toFlatZeroCLM w‖ = ‖w‖ := by
  rw [toFlatZeroCLM_apply]
  exact norm_toFlatPlane_zero w

private lemma holderData_shellCutoff_plane (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ {s t : ℝ}, s < t →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 →
      HolderData (ball (0 : Transverse) r) (fun z' => shellCutoff s t (toHalfSpace z' 0)) m β
        (C * (1 + (t - s)⁻¹) ^ (m + 1)) := by
  obtain ⟨C, hC0, hCut⟩ := holderData_shellCutoff m
  refine ⟨C, hC0, fun {r} hr {s t} hst {β} hβ₀ hβ₁ => ?_⟩
  have hGlob := hCut (isOpen_ball (x := (0 : Cartesian)) (ε := r)) hst hβ₀ hβ₁
  have hLNorm : ‖toFlatZeroCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul, norm_toFlatZeroCLM_apply]
  have hL : ∀ w ∈ ball (0 : Transverse) r, toFlatZeroCLM w ∈ ball (0 : Cartesian) r := fun w hw => by
    rwa [mem_ball_zero_iff, norm_toFlatZeroCLM_apply, ← mem_ball_zero_iff]
  have hCl : ∀ w ∈ closure (ball (0 : Transverse) r),
      toFlatZeroCLM w ∈ closure (ball (0 : Cartesian) r) := fun w hw => by
    rw [closure_ball (0 : Transverse) hr.ne', mem_closedBall_zero_iff] at hw
    rw [closure_ball (0 : Cartesian) hr.ne', mem_closedBall_zero_iff, norm_toFlatZeroCLM_apply]
    exact hw
  exact holderData_congr (fun w _ => by simp)
    (holderData_compLinear toFlatZeroCLM hLNorm hβ₀ hL hCl hGlob)

/-- Local version of `holderData_errStressOf` on `flatQ t` (`0 < t ≤ r_flat`) at any regularity
`m ≤ k`. -/
private lemma holderData_errStressOf_flatQ (m : ℕ) (β r_flat : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {k : ℕ} {lam t : ℝ} (F : ScaledFlattening T k lam r_flat),
      m ≤ k → 0 < t → t ≤ r_flat → ∀ {η : ℝ}, 0 ≤ η →
      ∀ {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor} {Bp' BG' BΦ' : ℝ},
      0 ≤ Bp' → 0 ≤ BG' → 0 ≤ BΦ' →
      HolderData (flatQ t) p' m β Bp' →
      HolderData (flatQ t) G' m β BG' →
      HolderData (flatQ t) Φ' m β BΦ' →
      HolderData (flatQ t) (F.errStressOf η p' G' Φ') m β
        (C * (T.K_tan * lam) * (η * BG' + Bp' + BΦ')) := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) m
  let B_J : ℝ := 4 * (1 + (3 * r_flat + 2) / (2 * r_flat))
  have hBJ0 : 0 ≤ B_J := by dsimp [B_J]; positivity
  let C_tot : ℝ := 8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J + 8 * C_bil * (3 * r_flat + 2)
  have hCtot0 : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hCtot0, ?_⟩
  intro U c R j K χ w₀ T k lam t F hm ht htr η hη p' G' Φ' Bp' BG' BΦ' hBp0 hBG0 hBΦ0
    hp' hG' hΦ'
  have hKtl : T.K_tan * lam ≤ 1 / (2 * r_flat) :=
    (le_div_iff₀ (mul_pos (by norm_num) hrFlat)).mpr (by linarith [F.scale_lip])
  have hSubQ : flatQ t ⊆ ball (0 : Cartesian) r_flat :=
    inter_subset_right.trans (ball_subset_ball htr)
  have hJSub := holderData_restrict (isOpen_flatQ t) hSubQ
    (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_flat) hm hβ₀ hβ₁ F.J_sub_holder)
  have hJAdjSub := holderData_restrict (isOpen_flatQ t) hSubQ
    (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_flat) hm hβ₀ hβ₁ F.J_adj_sub_holder)
  have hJ := holderData_restrict (isOpen_flatQ t) hSubQ
    (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_flat) hm hβ₀ hβ₁ F.J_holder)
  have hJNN : 0 ≤ 4 * (1 + (3 * r_flat + 2) * T.K_tan * lam) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by linarith) T.K_tan_nonneg) F.lam_pos.le))
  have hJAdj : HolderData (flatQ t) (fun y => ContinuousLinearMap.adjoint (F.J y)) m β B_J := by
    have hC := Lemma05CurvedFlattening.holderData_compCLM adjointCLM hJ
    have hBd : ‖adjointCLM‖ * (4 * (1 + (3 * r_flat + 2) * T.K_tan * lam)) ≤ B_J := by
      calc
        ‖adjointCLM‖ * (4 * (1 + (3 * r_flat + 2) * T.K_tan * lam))
            ≤ 1 * (4 * (1 + (3 * r_flat + 2) * T.K_tan * lam)) :=
              mul_le_mul_of_nonneg_right norm_adjointCLM_le hJNN
        _ = 4 * (1 + (3 * r_flat + 2) * (T.K_tan * lam)) := by ring
        _ ≤ 4 * (1 + (3 * r_flat + 2) * (1 / (2 * r_flat))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left hKtl (by linarith)) 1) (by norm_num)
        _ = B_J := by dsimp only [B_J]; ring
    exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hDiffG := hBil compB 1 zero_le_one hCompNorm (convex_flatQ t) hβ₀ hβ₁ hG' hJSub
  let symEta : Tensor →L[ℝ] Tensor := η • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)
  have hSymNorm : ‖symEta‖ ≤ 2 * η :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hη) fun A => by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hη, add_apply, ContinuousLinearMap.id_apply]
      have hAdjA : ‖adjointCLM A‖ ≤ ‖A‖ := by
        change ‖ContinuousLinearMap.adjoint A‖ ≤ ‖A‖
        rw [ContinuousLinearMap.adjoint.norm_map]
      calc
        η * ‖A + adjointCLM A‖ ≤ η * (‖A‖ + ‖adjointCLM A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hη
        _ ≤ η * (‖A‖ + ‖A‖) := mul_le_mul_of_nonneg_left (add_le_add_right hAdjA _) hη
        _ = 2 * η * ‖A‖ := by ring
  have hDiffBdNN : 0 ≤ C_bil * 1 * BG' * (4 * ((3 * r_flat + 2) * T.K_tan * lam)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBG0)
      (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by linarith) T.K_tan_nonneg) F.lam_pos.le))
  have hSymDiff := holderData_mono (Lemma05CurvedFlattening.holderData_compCLM symEta hDiffG)
    (mul_le_mul_of_nonneg_right hSymNorm hDiffBdNN)
  have hT1 := hBil compB 1 zero_le_one hCompNorm (convex_flatQ t) hβ₀ hβ₁ hSymDiff hJAdj
  have hT1_bd :
      C_bil * 1 * (2 * η * (C_bil * 1 * BG' * (4 * ((3 * r_flat + 2) * T.K_tan * lam)))) * B_J =
        8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG') := by ring
  have hT1' : HolderData (flatQ t)
      (fun y => (η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
          (ContinuousLinearMap.adjoint (F.J y)))
      m β (8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG')) :=
    holderData_congr (fun _ _ => rfl) (holderData_mono hT1 hT1_bd.le)
  have hP_ten : HolderData (flatQ t) (fun y => (-p' y) • ContinuousLinearMap.id ℝ Cartesian) m β Bp' := by
    have hNeg := Lemma05CurvedFlattening.holderData_compCLM (-scalarToTensorCLM) hp'
    have hNormNeg : ‖-scalarToTensorCLM‖ * Bp' ≤ Bp' := by
      rw [norm_neg scalarToTensorCLM]
      exact mul_le_of_le_one_left hBp0 norm_scalarToTensorCLM_le
    exact holderData_congr (fun y _ => by
      rw [neg_apply, scalarToTensorCLM_apply]
      exact (neg_smul (p' y) (ContinuousLinearMap.id ℝ Cartesian)).symm)
      (holderData_mono hNeg hNormNeg)
  have hStrain : HolderData (flatQ t) (fun y => (2 * η) • strain (G' y)) m β (2 * η * BG') := by
    have hC := Lemma05CurvedFlattening.holderData_compCLM ((2 * η) • strainCLM) hG'
    have hN : ‖(2 * η) • strainCLM‖ ≤ 2 * η := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_strainCLM_le A) (by positivity)
    exact holderData_congr (fun _ _ => rfl)
      (holderData_mono hC (mul_le_mul_of_nonneg_right hN hBG0))
  have hStressPhi : HolderData (flatQ t) (fun y => stress η (p' y) (G' y) + Φ' y) m β
      (2 * (η * BG' + Bp' + BΦ')) := by
    have hStr : HolderData (flatQ t) (fun y => stress η (p' y) (G' y)) m β (Bp' + 2 * η * BG') :=
      holderData_congr (fun _ _ => rfl) (Lemma05CurvedFlattening.holderData_add hP_ten hStrain)
    have hAdd := Lemma05CurvedFlattening.holderData_add hStr hΦ'
    exact holderData_mono hAdd (by linarith)
  have hT2 := hBil compB 1 zero_le_one hCompNorm (convex_flatQ t) hβ₀ hβ₁ hStressPhi hJAdjSub
  have hT2_bd :
      C_bil * 1 * (2 * (η * BG' + Bp' + BΦ')) * (4 * ((3 * r_flat + 2) * T.K_tan * lam)) =
        8 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by ring
  have hT2' : HolderData (flatQ t)
      (fun y => (stress η (p' y) (G' y) + Φ' y).comp
        (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian))
      m β (8 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ')) :=
    holderData_congr (fun _ _ => rfl) (holderData_mono hT2 hT2_bd.le)
  have hTot := Lemma05CurvedFlattening.holderData_add hT1' hT2'
  have hSumLe :
      8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG') +
          8 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') ≤
        C_tot * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by
    have hKtl_nn : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
    have hE1 : η * BG' ≤ η * BG' + Bp' + BΦ' := by linarith
    have h1 : 8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG') ≤
        8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by
      gcongr
    have hEq :
        8 * C_bil ^ 2 * (3 * r_flat + 2) * B_J * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') +
            8 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') =
          C_tot * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by
      dsimp only [C_tot]; ring
    linarith
  exact holderData_congr (fun y _ => rfl) (holderData_mono hTot hSumLe)

private lemma errDivOf_cutoff_split {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ}
    {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat)
    (ζ : Cartesian → ℝ) (G B : Cartesian → Tensor) (y : Cartesian) :
    F.errDivOf (fun z => ζ z • G z + B z) y = ζ y * F.errDivOf G y + F.errDivOf B y := by
  dsimp only [ScaledFlattening.errDivOf]
  have hLin : ∀ (c : ℝ) (A₁ A₂ : Tensor),
      divergenceOf (c • A₁ + A₂) = c * divergenceOf A₁ + divergenceOf A₂ := fun c A₁ A₂ => by
    simp only [divergenceOf, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hLin]
  ring

private lemma errStressOf_cutoff_split {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ}
    {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    (ζ : Cartesian → ℝ) (p : Cartesian → ℝ) (G B Φ : Cartesian → Tensor) (y : Cartesian) :
    F.errStressOf η (fun z => ζ z * p z) (fun z => ζ z • G z + B z) (fun z => ζ z • Φ z) y =
      ζ y • F.errStressOf η p G Φ y + F.errStressOf η 0 B 0 y := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ScaledFlattening.errStressOf, stress, strain,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, Pi.zero_apply, zero_apply]
  module

private lemma forceBound_integrableOn_flatQ {t β Bf : ℝ} (_ht : 0 < t)
    {f : Cartesian → Cartesian} {k : ℕ} (hf : ForceBound (flatQ t) β f Bf k) :
    IntegrableOn f (flatQ t) := by
  have : IsFiniteMeasure (volume.restrict (flatQ t)) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  cases k with
  | zero =>
    exact (memLp_top_of_bound hf.2.1 Bf hf.2.2).integrable le_top
  | succ m =>
    obtain ⟨J, M, H, hBd, _⟩ := hf
    have hMeas : AEStronglyMeasurable f (volume.restrict (flatQ t)) :=
      J.contDiffOn.continuousOn.aestronglyMeasurable (isOpen_flatQ t).measurableSet
    have hAe : ∀ᵐ x ∂volume.restrict (flatQ t), ‖f x‖ ≤ M 0 := by
      refine (ae_restrict_iff' (isOpen_flatQ t).measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
      rw [← J.value_eq hx, value_eq_curryFin0 J x, LinearIsometryEquiv.norm_map]
      exact hBd.jet_le 0 (Nat.zero_le _) x (subset_closure hx)
    exact (memLp_top_of_bound hMeas (M 0) hAe).integrable le_top

private lemma memLp_of_holderData_flatQ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t β B : ℝ} {g : Cartesian → F} {k : ℕ} (hg : HolderData (flatQ t) g k β B) :
    MemLp g 2 (volume.restrict (flatQ t)) := by
  have : IsFiniteMeasure (volume.restrict (flatQ t)) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  obtain ⟨J, M, H, hBd, _⟩ := hg
  have hMeas : AEStronglyMeasurable g (volume.restrict (flatQ t)) :=
    J.contDiffOn.continuousOn.aestronglyMeasurable (isOpen_flatQ t).measurableSet
  have hAe : ∀ᵐ x ∂volume.restrict (flatQ t), ‖g x‖ ≤ M 0 := by
    refine (ae_restrict_iff' (isOpen_flatQ t).measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
    rw [← J.value_eq hx, value_eq_curryFin0 J x, LinearIsometryEquiv.norm_map]
    exact hBd.jet_le 0 (Nat.zero_le _) x (subset_closure hx)
  exact (memLp_top_of_bound hMeas (M 0) hAe).mono_exponent le_top

private lemma l2Norm_flatQ_mono {F : Type} [NormedAddCommGroup F]
    {s t : ℝ} (hst : s ≤ t) {w : Cartesian → F} (hw : MemLp w 2 (volume.restrict (flatQ t))) :
    l2Norm (flatQ s) w ≤ l2Norm (flatQ t) w := by
  dsimp only [l2Norm]
  exact ENNReal.toReal_mono hw.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono (flatQ_subset_flatQ hst) le_rfl))

private noncomputable def dyadicNExp (k : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (((k : ℝ) + 2) / β) + 1

private noncomputable def dyadicMExp (k : ℕ) (β : ℝ) : ℕ :=
  (k + 2) + dyadicNExp k β * (k + 4)

private lemma dyadicNExp_ge {k : ℕ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    1 ≤ dyadicNExp k β ∧ (k : ℝ) + 2 ≤ (dyadicNExp k β : ℝ) * β ∧ k + 2 ≤ dyadicNExp k β := by
  have h1 : 1 ≤ dyadicNExp k β := by dsimp [dyadicNExp]; omega
  have hCeil : ((k : ℝ) + 2) / β ≤ (Nat.ceil (((k : ℝ) + 2) / β) : ℝ) := Nat.le_ceil _
  have hDiv : ((k : ℝ) + 2) / β ≤ (dyadicNExp k β : ℝ) := by
    dsimp [dyadicNExp]
    push_cast
    linarith
  have h2 : (k : ℝ) + 2 ≤ (dyadicNExp k β : ℝ) * β := by
    rwa [div_le_iff₀ hβ₀] at hDiv
  have h3 : k + 2 ≤ dyadicNExp k β := by
    have hReal : (k : ℝ) + 2 ≤ (dyadicNExp k β : ℝ) := by
      have hN0 : (0 : ℝ) ≤ dyadicNExp k β := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast hReal
  exact ⟨h1, h2, h3⟩

private lemma gap_scaling_bounds {k : ℕ} {β s t δ₀ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hs1 : 1 ≤ s) (hst : s < t) (hts : t - s ≤ 1)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 16) :
    let N := dyadicNExp k β
    let M := dyadicMExp k β
    let l := δ₀ * (t - s) ^ N
    let I := (t - s)⁻¹
    0 < l ∧ l ≤ 1 ∧ 8 * l ≤ t ∧ 1 ≤ I ∧ 1 ≤ δ₀⁻¹ ∧
      (∀ m ≤ k + 2, (1 + I) ^ m ≤ 2 ^ (k + 2) * I ^ M) ∧
      (∀ m ≤ k + 2, (1 + I) ^ m * l ≤ 2 ^ (k + 2) * δ₀) ∧
      (∀ m ≤ k + 2, (1 + I) ^ m * l ^ β ≤ 2 ^ (k + 2) * δ₀ ^ β) ∧
      (∀ m ≤ k + 2, ∀ j ≤ k + 4, (1 + I) ^ m * (l⁻¹) ^ j ≤
        2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M) := by
  intro N M l I
  have hGapPos : 0 < t - s := sub_pos.mpr hst
  have hGapPowLe1 : (t - s) ^ N ≤ 1 := pow_le_one₀ hGapPos.le hts
  have hlPos : 0 < l := mul_pos hδ₀_pos (pow_pos hGapPos N)
  have hlLe1 : l ≤ 1 := by
    calc l = δ₀ * (t - s) ^ N := rfl
      _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul hδ₀_le hGapPowLe1 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have h8l : 8 * l ≤ t := by
    have hl16 : l ≤ 1 / 16 := (mul_le_mul hδ₀_le hGapPowLe1 (by positivity) (by norm_num)).trans_eq (by norm_num)
    linarith
  have hIGe1 : 1 ≤ I := (one_le_inv₀ hGapPos).mpr hts
  have hδInvGe1 : 1 ≤ δ₀⁻¹ := (one_le_inv₀ hδ₀_pos).mpr (by linarith)
  obtain ⟨_, hNβ, hNk⟩ := dyadicNExp_ge (k := k) hβ₀ hβ₁
  have hOneAdd : ∀ m ≤ k + 2, (1 + I) ^ m ≤ 2 ^ (k + 2) * I ^ (k + 2) := fun m hm => by
    have h1I : 1 + I ≤ 2 * I := by linarith
    have hPow1 : (1 + I) ^ m ≤ (2 * I) ^ m := pow_le_pow_left₀ (by linarith) h1I m
    have h2I_ge1 : 1 ≤ 2 * I := by linarith
    have hPow2 : (2 * I) ^ m ≤ (2 * I) ^ (k + 2) := pow_le_pow_right₀ h2I_ge1 hm
    exact hPow1.trans (hPow2.trans_eq (mul_pow 2 I (k + 2)))
  refine ⟨hlPos, hlLe1, h8l, hIGe1, hδInvGe1, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hIM : I ^ (k + 2) ≤ I ^ M := pow_le_pow_right₀ hIGe1 (Nat.le_add_right _ _)
    calc (1 + I) ^ m ≤ 2 ^ (k + 2) * I ^ (k + 2) := hOneAdd m hm
      _ ≤ 2 ^ (k + 2) * I ^ M := mul_le_mul_of_nonneg_left hIM (by positivity)
  · intro m hm
    have hGapPow : (t - s) ^ N ≤ (t - s) ^ (k + 2) := pow_le_pow_of_le_one hGapPos.le hts hNk
    have hCancel : I ^ (k + 2) * (t - s) ^ (k + 2) = 1 := by
      dsimp only [I]
      rw [← mul_pow, inv_mul_cancel₀ hGapPos.ne', one_pow]
    calc (1 + I) ^ m * l ≤ (2 ^ (k + 2) * I ^ (k + 2)) * l :=
          mul_le_mul_of_nonneg_right (hOneAdd m hm) hlPos.le
      _ ≤ (2 ^ (k + 2) * I ^ (k + 2)) * (δ₀ * (t - s) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGapPow hδ₀_pos.le) (by positivity)
      _ = 2 ^ (k + 2) * δ₀ * (I ^ (k + 2) * (t - s) ^ (k + 2)) := by ring
      _ = 2 ^ (k + 2) * δ₀ := by rw [hCancel, mul_one]
  · intro m hm
    have hlβ : l ^ β = δ₀ ^ β * ((t - s) ^ N) ^ β :=
      Real.mul_rpow hδ₀_pos.le (pow_nonneg hGapPos.le N)
    have hPowMul : ((t - s) ^ N) ^ β = (t - s) ^ ((N : ℝ) * β) := by
      rw [← Real.rpow_natCast (t - s) N, ← Real.rpow_mul hGapPos.le]
    have hPowLe : (t - s) ^ ((N : ℝ) * β) ≤ (t - s) ^ (k + 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hGapPos hts hNβ
      have hCast : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      calc (t - s) ^ ((N : ℝ) * β) ≤ (t - s) ^ ((k : ℝ) + 2) := h1
        _ = (t - s) ^ ((k + 2 : ℕ) : ℝ) := by rw [hCast]
        _ = (t - s) ^ (k + 2) := Real.rpow_natCast (t - s) (k + 2)
    have hCancel : I ^ (k + 2) * (t - s) ^ (k + 2) = 1 := by
      dsimp only [I]
      rw [← mul_pow, inv_mul_cancel₀ hGapPos.ne', one_pow]
    calc (1 + I) ^ m * l ^ β ≤ (2 ^ (k + 2) * I ^ (k + 2)) * l ^ β :=
          mul_le_mul_of_nonneg_right (hOneAdd m hm) (Real.rpow_nonneg hlPos.le β)
      _ = 2 ^ (k + 2) * I ^ (k + 2) * (δ₀ ^ β * (t - s) ^ ((N : ℝ) * β)) := by rw [hlβ, hPowMul]
      _ ≤ 2 ^ (k + 2) * I ^ (k + 2) * (δ₀ ^ β * (t - s) ^ (k + 2)) := by gcongr
      _ = 2 ^ (k + 2) * δ₀ ^ β * (I ^ (k + 2) * (t - s) ^ (k + 2)) := by ring
      _ = 2 ^ (k + 2) * δ₀ ^ β := by rw [hCancel, mul_one]
  · intro m hm j hj
    have hlInv : l⁻¹ = δ₀⁻¹ * I ^ N := by
      dsimp only [l, I]
      rw [mul_inv, inv_pow]
    have hlInvGe1 : 1 ≤ l⁻¹ := (one_le_inv₀ hlPos).mpr hlLe1
    have hPowJ : (l⁻¹) ^ j ≤ (l⁻¹) ^ (k + 4) := pow_le_pow_right₀ hlInvGe1 hj
    have hExpand : (l⁻¹) ^ (k + 4) = (δ₀⁻¹) ^ (k + 4) * I ^ (N * (k + 4)) := by
      rw [hlInv, mul_pow, ← pow_mul]
    calc (1 + I) ^ m * (l⁻¹) ^ j ≤ (2 ^ (k + 2) * I ^ (k + 2)) * (l⁻¹) ^ (k + 4) :=
          mul_le_mul (hOneAdd m hm) hPowJ (pow_nonneg (inv_nonneg.mpr hlPos.le) j) (by positivity)
      _ = 2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * (I ^ (k + 2) * I ^ (N * (k + 4))) := by rw [hExpand]; ring
      _ = 2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M := by rw [← pow_add]; rfl

private lemma norm_gradVecCLM_le (g : Cartesian →L[ℝ] ℝ) : ‖gradVecCLM g‖ ≤ 3 * ‖g‖ := by
  rw [gradVecCLM_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 3, ‖g (basis3 i) • basis3 i‖
      = ∑ i : Fin 3, ‖g (basis3 i)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, norm_basis3, mul_one]
    _ ≤ ∑ _i : Fin 3, ‖g‖ := Finset.sum_le_sum fun i _ => by
        simpa [norm_basis3] using g.le_opNorm (basis3 i)
    _ = 3 * ‖g‖ := by simp

private lemma norm_errStressOf_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat)
    {η : ℝ} (hη : 0 ≤ η) {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor}
    {y : Cartesian} (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.errStressOf η p' G' Φ' y‖ ≤
      ((3 * r_flat + 2) * (T.K_tan * lam)) *
        ((4 + 2 * ((3 * r_flat + 2) * (T.K_tan * lam))) * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) := by
  let δJ : ℝ := (3 * r_flat + 2) * (T.K_tan * lam)
  have hδJ_nn : 0 ≤ δJ := mul_nonneg (by linarith [F.r_flat_pos])
    (mul_nonneg T.K_tan_nonneg F.lam_pos.le)
  have hJSub : ‖F.J y - ContinuousLinearMap.id ℝ Cartesian‖ ≤ δJ := by
    simpa only [δJ, mul_assoc] using norm_le_of_holderData F.J_sub_holder hy
  have hJAdjSub : ‖ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian‖ ≤ δJ := by
    simpa only [δJ, mul_assoc] using norm_le_of_holderData F.J_adj_sub_holder hy
  have hJAdjNorm : ‖ContinuousLinearMap.adjoint (F.J y)‖ ≤ 1 + δJ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [δJ, mul_assoc] using norm_le_of_holderData F.J_holder hy
  have hProdNorm : ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ ≤ ‖G' y‖ * δJ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hJSub (norm_nonneg _))
  have hAdjProdNorm :
      ‖ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))‖ ≤
        ‖G' y‖ * δJ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hProdNorm
  have hT1 :
      ‖(η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
        ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
          (ContinuousLinearMap.adjoint (F.J y))‖ ≤
        δJ * (2 * (1 + δJ) * (η * ‖G' y‖)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hIn :
        ‖η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
          ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))‖ ≤
          2 * η * ‖G' y‖ * δJ := by
      rw [norm_smul, Real.norm_of_nonneg hη]
      calc η * ‖((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
            ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))‖
          ≤ η * (‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ +
              ‖ContinuousLinearMap.adjoint
                ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hη
        _ ≤ η * (‖G' y‖ * δJ + ‖G' y‖ * δJ) :=
            mul_le_mul_of_nonneg_left (add_le_add hProdNorm hAdjProdNorm) hη
        _ = 2 * η * ‖G' y‖ * δJ := by ring
    calc ‖η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
            ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))‖ *
          ‖ContinuousLinearMap.adjoint (F.J y)‖
        ≤ (2 * η * ‖G' y‖ * δJ) * (1 + δJ) :=
          mul_le_mul hIn hJAdjNorm (norm_nonneg _) (by positivity)
      _ = δJ * (2 * (1 + δJ) * (η * ‖G' y‖)) := by ring
  have hStressNorm : ‖stress η (p' y) (G' y)‖ ≤ ‖p' y‖ + 2 * η * ‖G' y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    have hAdjG : ‖ContinuousLinearMap.adjoint (G' y) v‖ ≤ ‖G' y‖ * ‖v‖ := by
      have hAdjN : ‖ContinuousLinearMap.adjoint (G' y)‖ = ‖G' y‖ :=
        ContinuousLinearMap.adjoint.norm_map (G' y)
      calc ‖ContinuousLinearMap.adjoint (G' y) v‖
          ≤ ‖ContinuousLinearMap.adjoint (G' y)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ = ‖G' y‖ * ‖v‖ := by rw [hAdjN]
    calc ‖-p' y • v + (2 * η) • ((1 / 2 : ℝ) • (G' y v + ContinuousLinearMap.adjoint (G' y) v))‖
        ≤ ‖-p' y • v‖ + ‖(2 * η) • ((1 / 2 : ℝ) • (G' y v + ContinuousLinearMap.adjoint (G' y) v))‖ :=
          norm_add_le _ _
      _ ≤ ‖p' y‖ * ‖v‖ + 2 * η * (1 / 2 * (‖G' y‖ * ‖v‖ + ‖G' y‖ * ‖v‖)) := by
          rw [norm_smul, norm_neg, Real.norm_eq_abs, norm_smul, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by norm_num) hη),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine add_le_add_right ?_ _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add ((G' y).le_opNorm v) hAdjG))
              (by norm_num))
            (mul_nonneg (by norm_num) hη)
      _ = (‖p' y‖ + 2 * η * ‖G' y‖) * ‖v‖ := by ring
  have hT2 :
      ‖(stress η (p' y) (G' y) + Φ' y).comp
        (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)‖ ≤
        δJ * (2 * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hIn : ‖stress η (p' y) (G' y) + Φ' y‖ ≤ 2 * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖ :=
      (norm_add_le _ _).trans (by linarith [hStressNorm])
    calc ‖stress η (p' y) (G' y) + Φ' y‖ *
          ‖ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian‖
        ≤ (2 * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) * δJ :=
          mul_le_mul hIn hJAdjSub (norm_nonneg _) (by positivity)
      _ = δJ * (2 * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) := by ring
  dsimp only [ScaledFlattening.errStressOf]
  calc ‖(η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
          ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
            (ContinuousLinearMap.adjoint (F.J y)) +
          (stress η (p' y) (G' y) + Φ' y).comp
            (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)‖
      ≤ ‖(η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
          ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
            (ContinuousLinearMap.adjoint (F.J y))‖ +
        ‖(stress η (p' y) (G' y) + Φ' y).comp
          (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)‖ :=
        norm_add_le _ _
    _ ≤ δJ * (2 * (1 + δJ) * (η * ‖G' y‖)) + δJ * (2 * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) :=
        add_le_add hT1 hT2
    _ = δJ * ((4 + 2 * δJ) * (η * ‖G' y‖) + ‖p' y‖ + ‖Φ' y‖) := by ring

private lemma flat_cutoff_up_holder (k : ℕ) :
    ∃ C_u C_l : ℝ, 0 ≤ C_u ∧ 0 ≤ C_l ∧
      ∀ {β s t δ₀ Bu₀ Bp₀ : ℝ}, 0 < β → β < 1 → 1 ≤ s → s < t → t < 2 → t - s ≤ 1 →
        0 < δ₀ → δ₀ ≤ 1 / 16 →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let B_u := C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
          C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
        let B_p := C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
          C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p
        0 ≤ B_u ∧ 0 ≤ B_p ∧
          HolderData (flatQ 3) (fun x => ζ x • u x) (k + 1) β B_u ∧
          HolderData (flatQ 3) (fun x => ζ x • p x) k β B_p := by
  obtain ⟨C_bil_u, hCbu0, hBilU⟩ := exists_closedPatchJets_bilinear_split (E := Cartesian) (k + 1)
  obtain ⟨C_bil_p, hCbp0, hBilP⟩ := exists_closedPatchJets_bilinear_split (E := Cartesian) k
  obtain ⟨C_ζu, hCζu0, hCutU⟩ := holderData_shellCutoff (k + 1)
  obtain ⟨C_ζp, hCζp0, hCutP⟩ := holderData_shellCutoff k
  obtain ⟨C_su, C_lu, hCsu0, hClu0, hSumU⟩ := flatSumJetSup_le (k + 1)
  obtain ⟨C_sp, C_lp, hCsp0, hClp0, hSumP⟩ := flatSumJetSup_le k
  let C_u_top := max (C_bil_u * (1 + (1 + C_ζu) * 2 ^ (k + 2) * C_su))
    (C_bil_p * (1 + (1 + C_ζp) * 2 ^ (k + 2) * C_sp))
  let C_l_top := max (C_bil_u * (1 + C_ζu) * 2 ^ (k + 2) * C_lu)
    (C_bil_p * (1 + C_ζp) * 2 ^ (k + 2) * C_lp)
  refine ⟨C_u_top, C_l_top, by positivity, by positivity, ?_⟩
  intro β s t δ₀ Bu₀ Bp₀ hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le u p Ju Jp hJu hJp huL2 hpL2 ζ I M B_u B_p
  have ht_pos : 0 < t := by linarith
  have hGapPos : 0 < t - s := sub_pos.mpr hst
  have hScale := gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  rcases hScale with ⟨hlPos, hlLe1, h8lt, hIGe1, hδInvGe1, _, _, hPowβ, hPowNeg⟩
  let l : ℝ := δ₀ * (t - s) ^ dyadicNExp k β
  have hCutU_data := hCutU (isOpen_flatQ t) hst hβ₀.le hβ₁.le
  have hCutP_data := hCutP (isOpen_flatQ t) hst hβ₀.le hβ₁.le
  obtain ⟨Jζu, hJζu⟩ := hCutU_data
  obtain ⟨Jζp, hJζp⟩ := hCutP_data
  have hζBd : ∀ {m : ℕ} (Jζ : ClosedPatchJets (flatQ t) ζ m),
      ∀ x ∈ closure (flatQ t), ‖Jζ.jet 0 x‖ ≤ 1 := fun {m} Jζ x hx => by
    have hVal : Jζ.value x = ζ x := by
      have hCont : ContinuousOn (fun y => Jζ.value y - ζ y) (closure (flatQ t)) :=
        (closedPatchJets_value_continuousOn Jζ).sub (shellCutoff_contDiff hst).continuous.continuousOn
      have hEq : EqOn (fun y => Jζ.value y - ζ y) 0 (flatQ t) := fun y hy => by
        simp [Jζ.value_eq hy, ζ]
      have h0 : Jζ.value x - ζ x = 0 := by
        have hTend : Tendsto (fun y => Jζ.value y - ζ y) (𝓝[flatQ t] x) (𝓝 (Jζ.value x - ζ x)) :=
          (hCont x hx).mono_left (nhdsWithin_mono x subset_closure)
        have hZ : Tendsto (fun y => Jζ.value y - ζ y) (𝓝[flatQ t] x) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => (hEq hy).symm)
        have : NeBot (𝓝[flatQ t] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
        exact tendsto_nhds_unique hTend hZ
      exact sub_eq_zero.mp h0
    rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ Cartesian ℝ),
      ← value_eq_curryFin0 Jζ x, hVal, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(shellCutoff_bounds hst x).1], (shellCutoff_bounds hst x).2⟩
  have hζuBd := hζBd Jζu
  have hζpBd := hζBd Jζp
  have hOneAddGe1 : 1 ≤ 1 + I := by dsimp [I]; linarith
  have hSemiU_nn : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hSemiP_nn : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
  have hL2U_nn : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hL2P_nn : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
  have hBu_nn : 0 ≤ B_u := by dsimp [B_u]; positivity
  have hBp_nn : 0 ≤ B_p := by dsimp [B_p]; positivity
  let smulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)
  let smulReal : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hSmulCartNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ :=
    fun a v => by
      rw [one_mul]
      change ‖a • v‖ ≤ ‖a‖ * ‖v‖
      rw [norm_smul]
  have hSmulRealNorm : ∀ (a b : ℝ), ‖smulReal a b‖ ≤ 1 * ‖a‖ * ‖b‖ :=
    fun a b => by
      rw [one_mul, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨J_prod_u, hJ_prod_u⟩ :=
    hBilU smulCart 1 zero_le_one hSmulCartNorm (convex_flatQ t) Jζu Ju (hβ₀.le) (hβ₁.le)
      hJζu zero_le_one hζuBd (flatHolderBound Ju hJu)
  obtain ⟨J_prod_p, hJ_prod_p⟩ :=
    hBilP smulReal 1 zero_le_one hSmulRealNorm (convex_flatQ t) Jζp Jp (hβ₀.le) (hβ₁.le)
      hJζp zero_le_one hζpBd (flatHolderBound Jp hJp)
  have hProdU : HolderData (flatQ t) (fun x => ζ x • u x) (k + 1) β
      (C_bil_u * 1 * (1 * flatHolderSemi Ju β +
        (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j)) :=
    holderData_congr
      (fun x _ => by
        dsimp only [smulCart, ζ]
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.id_apply])
      ⟨J_prod_u, by simpa only [I, add_assoc] using hJ_prod_u⟩
  have hProdP : HolderData (flatQ t) (fun x => ζ x • p x) k β
      (C_bil_p * 1 * (1 * flatHolderSemi Jp β +
        (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j)) :=
    holderData_congr
      (fun x _ => by
        dsimp only [smulReal, ζ]
        rw [ContinuousLinearMap.lsmul_apply])
      ⟨J_prod_p, by simpa only [I, add_assoc] using hJ_prod_p⟩
  have hSumJetU := hSumU ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Ju hJu huL2
  have hSumJetP := hSumP ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Jp hJp hpL2
  have hU_bd :
      C_bil_u * 1 * (1 * flatHolderSemi Ju β +
        (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j) ≤ B_u := by
    have h1 : 1 + C_ζu * (1 + I) ^ (k + 2) ≤ (1 + C_ζu) * (1 + I) ^ (k + 2) := by
      have hPow1 : 1 ≤ (1 + I) ^ (k + 2) := one_le_pow₀ hOneAddGe1
      linarith
    have hSumLe : ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j ≤
        C_su * l ^ β * flatHolderSemi Ju β + C_lu * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u := by
      simpa [l, add_assoc] using hSumJetU
    have hPowL_u : (1 + I) ^ (k + 2) * l ^ β ≤ 2 ^ (k + 2) * δ₀ ^ β := hPowβ (k + 2) le_rfl
    have hPowNeg_u : (1 + I) ^ (k + 2) * (l⁻¹) ^ (k + 4) ≤ 2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M :=
      hPowNeg (k + 2) le_rfl (k + 4) le_rfl
    have hDeltaNonneg : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le β
    have hTerm :
        (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j ≤
          (1 + C_ζu) * 2 ^ (k + 2) * C_su * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
            (1 + C_ζu) * 2 ^ (k + 2) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u := by
      have hB : 0 ≤ ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j :=
        Finset.sum_nonneg fun j hj => flatJetSup_nonneg Ju j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j
          ≤ ((1 + C_ζu) * (1 + I) ^ (k + 2)) *
              (C_su * l ^ β * flatHolderSemi Ju β + C_lu * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u) :=
            mul_le_mul h1 hSumLe hB (by positivity)
        _ = (1 + C_ζu) * C_su * ((1 + I) ^ (k + 2) * l ^ β) * flatHolderSemi Ju β +
              (1 + C_ζu) * C_lu * ((1 + I) ^ (k + 2) * (l⁻¹) ^ (k + 4)) * l2Norm (flatQ t) u := by ring
        _ ≤ (1 + C_ζu) * C_su * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Ju β +
              (1 + C_ζu) * C_lu * (2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M) * l2Norm (flatQ t) u := by
            gcongr
        _ ≤ (1 + C_ζu) * 2 ^ (k + 2) * C_su * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
              (1 + C_ζu) * 2 ^ (k + 2) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u := by
            have hSub : δ₀ ^ β ≤ 1 + δ₀ ^ β := by linarith
            have hLin : (1 + C_ζu) * C_su * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Ju β ≤
                (1 + C_ζu) * 2 ^ (k + 2) * C_su * (1 + δ₀ ^ β) * flatHolderSemi Ju β := by
              calc (1 + C_ζu) * C_su * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Ju β
                  = (1 + C_ζu) * 2 ^ (k + 2) * C_su * δ₀ ^ β * flatHolderSemi Ju β := by ring
                _ ≤ (1 + C_ζu) * 2 ^ (k + 2) * C_su * (1 + δ₀ ^ β) * flatHolderSemi Ju β := by gcongr
            linarith
    have hMain :
        C_bil_u * 1 * (1 * flatHolderSemi Ju β +
          (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j) ≤
          C_bil_u * (1 + (1 + C_ζu) * 2 ^ (k + 2) * C_su) * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
            C_bil_u * (1 + C_ζu) * 2 ^ (k + 2) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u := by
      have hS1 : flatHolderSemi Ju β ≤ (1 + δ₀ ^ β) * flatHolderSemi Ju β :=
        le_mul_of_one_le_left hSemiU_nn (by linarith)
      calc C_bil_u * 1 * (1 * flatHolderSemi Ju β +
              (1 + C_ζu * (1 + I) ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j)
          ≤ C_bil_u * ((1 + δ₀ ^ β) * flatHolderSemi Ju β +
              ((1 + C_ζu) * 2 ^ (k + 2) * C_su * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
                (1 + C_ζu) * 2 ^ (k + 2) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u)) := by
            rw [mul_one, one_mul]
            exact mul_le_mul_of_nonneg_left (add_le_add hS1 hTerm) hCbu0
        _ = C_bil_u * (1 + (1 + C_ζu) * 2 ^ (k + 2) * C_su) * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
              C_bil_u * (1 + C_ζu) * 2 ^ (k + 2) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u := by ring
    have hCuLe : C_bil_u * (1 + (1 + C_ζu) * 2 ^ (k + 2) * C_su) ≤ C_u_top := le_max_left _ _
    have hClLe : C_bil_u * (1 + C_ζu) * 2 ^ (k + 2) * C_lu ≤ C_l_top := le_max_left _ _
    refine hMain.trans ?_
    dsimp [B_u]
    gcongr
  have hP_bd :
      C_bil_p * 1 * (1 * flatHolderSemi Jp β +
        (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j) ≤ B_p := by
    have h1 : 1 + C_ζp * (1 + I) ^ (k + 1) ≤ (1 + C_ζp) * (1 + I) ^ (k + 1) := by
      have hPow1 : 1 ≤ (1 + I) ^ (k + 1) := one_le_pow₀ hOneAddGe1
      linarith
    have hPowL_p : (1 + I) ^ (k + 1) * l ^ β ≤ 2 ^ (k + 2) * δ₀ ^ β := hPowβ (k + 1) (by omega)
    have hPowNeg_p : (1 + I) ^ (k + 1) * (l⁻¹) ^ (k + 3) ≤ 2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M :=
      hPowNeg (k + 1) (by omega) (k + 3) (by omega)
    have hDeltaNonneg : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le β
    have hTerm :
        (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j ≤
          (1 + C_ζp) * 2 ^ (k + 2) * C_sp * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
            (1 + C_ζp) * 2 ^ (k + 2) * C_lp * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p := by
      have hB : 0 ≤ ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j :=
        Finset.sum_nonneg fun j hj => flatJetSup_nonneg Jp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j
          ≤ ((1 + C_ζp) * (1 + I) ^ (k + 1)) *
              (C_sp * l ^ β * flatHolderSemi Jp β + C_lp * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) p) :=
            mul_le_mul h1 hSumJetP hB (by positivity)
        _ = (1 + C_ζp) * C_sp * ((1 + I) ^ (k + 1) * l ^ β) * flatHolderSemi Jp β +
              (1 + C_ζp) * C_lp * ((1 + I) ^ (k + 1) * (l⁻¹) ^ (k + 3)) * l2Norm (flatQ t) p := by ring
        _ ≤ (1 + C_ζp) * C_sp * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Jp β +
              (1 + C_ζp) * C_lp * (2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M) * l2Norm (flatQ t) p := by
            gcongr
        _ ≤ (1 + C_ζp) * 2 ^ (k + 2) * C_sp * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
              (1 + C_ζp) * 2 ^ (k + 2) * C_lp * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p := by
            have hSub : δ₀ ^ β ≤ 1 + δ₀ ^ β := by linarith
            have hLin : (1 + C_ζp) * C_sp * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Jp β ≤
                (1 + C_ζp) * 2 ^ (k + 2) * C_sp * (1 + δ₀ ^ β) * flatHolderSemi Jp β := by
              calc (1 + C_ζp) * C_sp * (2 ^ (k + 2) * δ₀ ^ β) * flatHolderSemi Jp β
                  = (1 + C_ζp) * 2 ^ (k + 2) * C_sp * δ₀ ^ β * flatHolderSemi Jp β := by ring
                _ ≤ (1 + C_ζp) * 2 ^ (k + 2) * C_sp * (1 + δ₀ ^ β) * flatHolderSemi Jp β := by gcongr
            linarith
    have hMain :
        C_bil_p * 1 * (1 * flatHolderSemi Jp β +
          (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j) ≤
          C_bil_p * (1 + (1 + C_ζp) * 2 ^ (k + 2) * C_sp) * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
            C_bil_p * (1 + C_ζp) * 2 ^ (k + 2) * C_lp * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p := by
      have hS1 : flatHolderSemi Jp β ≤ (1 + δ₀ ^ β) * flatHolderSemi Jp β :=
        le_mul_of_one_le_left hSemiP_nn (by linarith)
      calc C_bil_p * 1 * (1 * flatHolderSemi Jp β +
              (1 + C_ζp * (1 + I) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j)
          ≤ C_bil_p * ((1 + δ₀ ^ β) * flatHolderSemi Jp β +
              ((1 + C_ζp) * 2 ^ (k + 2) * C_sp * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
                (1 + C_ζp) * 2 ^ (k + 2) * C_lp * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p)) := by
            rw [mul_one, one_mul]
            exact mul_le_mul_of_nonneg_left (add_le_add hS1 hTerm) hCbp0
        _ = C_bil_p * (1 + (1 + C_ζp) * 2 ^ (k + 2) * C_sp) * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
              C_bil_p * (1 + C_ζp) * 2 ^ (k + 2) * C_lp * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p := by ring
    have hCpLe : C_bil_p * (1 + (1 + C_ζp) * 2 ^ (k + 2) * C_sp) ≤ C_u_top := le_max_right _ _
    have hClpLe : C_bil_p * (1 + C_ζp) * 2 ^ (k + 2) * C_lp ≤ C_l_top := le_max_right _ _
    refine hMain.trans ?_
    dsimp [B_p]
    gcongr
  have hSuppU : tsupport (fun x => ζ x • u x) ⊆ ball (0 : Cartesian) t :=
    (tsupport_smul_subset_left ζ u).trans (shellCutoff_tsupport_ball hst)
  have hSuppP : tsupport (fun x => ζ x • p x) ⊆ ball (0 : Cartesian) t :=
    (tsupport_smul_subset_left ζ p).trans (shellCutoff_tsupport_ball hst)
  have hQSub : flatQ t ⊆ flatQ 3 := flatQ_subset_flatQ (by linarith)
  refine ⟨hBu_nn, hBp_nn, ?_, ?_⟩
  · exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub hβ₀.le
      (holderData_mono hProdU hU_bd) hSuppU
  · exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub hβ₀.le
      (holderData_mono hProdP hP_bd) hSuppP

end FlatHalfSpaceCutoffAndPerturbation

section FlatDyadicSchauderIteration

private noncomputable def smulRightBil : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
  LinearMap.mkContinuous₂
    { toFun := fun g =>
        { toFun := fun v => g.smulRight v
          map_add' := fun v₁ v₂ => by ext x i; simp
          map_smul' := fun c v => by ext x i; simp; ring }
      map_add' := fun g₁ g₂ => by ext v x i; simp [add_mul]
      map_smul' := fun c g => by ext v x i; simp; ring }
    1
    (fun g v => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg g) (norm_nonneg v))
        fun w => ?_
      change ‖g w • v‖ ≤ ‖g‖ * ‖v‖ * ‖w‖
      rw [norm_smul, Real.norm_eq_abs]
      calc |g w| * ‖v‖ ≤ (‖g‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using g.le_opNorm w) (norm_nonneg v)
        _ = ‖g‖ * ‖v‖ * ‖w‖ := by ring)

private lemma smulRightBil_apply (g : Cartesian →L[ℝ] ℝ) (v : Cartesian) :
    smulRightBil g v = g.smulRight v := rfl

private lemma norm_smulRightBil_le (g : Cartesian →L[ℝ] ℝ) (v : Cartesian) :
    ‖smulRightBil g v‖ ≤ 1 * ‖g‖ * ‖v‖ := by
  rw [one_mul, smulRightBil_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg g) (norm_nonneg v)) fun w => ?_
  change ‖g w • v‖ ≤ ‖g‖ * ‖v‖ * ‖w‖
  rw [norm_smul, Real.norm_eq_abs]
  calc |g w| * ‖v‖ ≤ (‖g‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using g.le_opNorm w) (norm_nonneg v)
    _ = ‖g‖ * ‖v‖ * ‖w‖ := by ring

private lemma memLp_stress_halfSpace {η : ℝ} {p : Cartesian → ℝ} {G : Cartesian → Tensor}
    (hp2 : MemLp p 2 (volume.restrict halfSpace))
    (hG2 : MemLp G 2 (volume.restrict halfSpace)) :
    MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict halfSpace) := by
  have hEq : (fun x => stress η (p x) (G x)) =
      fun x => (-scalarToTensorCLM) (p x) + (2 * η) • strainCLM (G x) := by
    ext x v i
    change stress η (p x) (G x) v i =
      ((-scalarToTensorCLM) (p x) + (2 * η) • strain (G x)) v i
    simp [stress, strain, scalarToTensorCLM, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
  rw [hEq]
  exact memLp_fun_add ((-scalarToTensorCLM).comp_memLp' hp2)
    (((2 * η) • strainCLM).comp_memLp' hG2)

private lemma holderData_fderiv_flatQ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t β B : ℝ} {u : Cartesian → F} {m : ℕ}
    (hu : HolderData (flatQ t) u (m + 1) β B) :
    HolderData (flatQ t) (fderiv ℝ u) m β B :=
  holderData_congr (fun _ hx => fderivWithin_of_isOpen (isOpen_flatQ t) hx)
    (Lemma05CurvedFlattening.holderData_fderivWithin hu)

private lemma tsupport_subset_ball_of_zero_outside_cutoff {F : Type} [Zero F]
    {s t : ℝ} (hst : s < t) {g : Cartesian → F}
    (hg : ∀ x, fderiv ℝ (shellCutoff s t) x = 0 → shellCutoff s t x = 0 → g x = 0) :
    tsupport g ⊆ ball (0 : Cartesian) t := by
  refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith : (s + 3 * t) / 4 < t))
  by_contra hNot
  have hNotT : x ∉ tsupport (shellCutoff s t) := fun h => hNot (shellCutoff_tsupport hst h)
  have hEv : shellCutoff s t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNotT
  have hZ0 : shellCutoff s t x = 0 := hEv.eq_of_nhds
  have hZ1 : fderiv ℝ (shellCutoff s t) x = 0 := hEv.fderiv_eq.trans (by simp)
  exact hx (hg x hZ1 hZ0)

private lemma flat_fderiv_cutoff_holder (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ {s : ℝ}, s < t →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 →
      HolderData (flatQ t) (fderiv ℝ (shellCutoff s t)) m β (C * (1 + (t - s)⁻¹) ^ (m + 2)) ∧
      HolderData (flatQ t) (fun x => gradVecCLM (fderiv ℝ (shellCutoff s t) x)) m β
        (3 * C * (1 + (t - s)⁻¹) ^ (m + 2)) := by
  obtain ⟨C_ζ, hCζ0, hCut⟩ := holderData_shellCutoff (m + 1)
  refine ⟨C_ζ, hCζ0, fun {t} _ht {s} hst {β} hβ₀ hβ₁ => ?_⟩
  have hFd : HolderData (flatQ t) (fderiv ℝ (shellCutoff s t)) m β
      (C_ζ * (1 + (t - s)⁻¹) ^ (m + 2)) := by
    simpa only [add_assoc] using holderData_fderiv_flatQ (hCut (isOpen_flatQ t) hst hβ₀ hβ₁)
  have hGradNorm : ‖gradVecCLM‖ ≤ 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g => norm_gradVecCLM_le g
  have hGrad := holderData_mono (Lemma05CurvedFlattening.holderData_compCLM gradVecCLM hFd)
    (mul_le_mul_of_nonneg_right hGradNorm (by positivity))
  refine ⟨hFd, ?_⟩
  simpa only [mul_assoc] using holderData_congr (fun _ _ => rfl) hGrad

private lemma forceBound_sub {Q : Set Cartesian} {β B₁ B₂ : ℝ} {f₁ f₂ : Cartesian → Cartesian}
    {k : ℕ} (h₁ : ForceBound Q β f₁ B₁ k) (h₂ : ForceBound Q β f₂ B₂ k) :
    ForceBound Q β (fun x => f₁ x - f₂ x) (B₁ + B₂) k := by
  cases k with
  | zero =>
    refine ⟨add_nonneg h₁.1 h₂.1, h₁.2.1.sub h₂.2.1, ?_⟩
    filter_upwards [h₁.2.2, h₂.2.2] with x hx₁ hx₂
    exact (norm_sub_le _ _).trans (add_le_add hx₁ hx₂)
  | succ m =>
    exact Lemma05CurvedFlattening.holderData_sub h₁ h₂

private lemma flat_lower_interp_bounds (k : ℕ) :
    ∃ C_s C_l : ℝ, 0 ≤ C_s ∧ 0 ≤ C_l ∧
      ∀ {β s t δ₀ Bu₀ Bp₀ : ℝ}, 0 < β → β < 1 → 1 ≤ s → s < t → t < 2 → t - s ≤ 1 →
        0 < δ₀ → δ₀ ≤ 1 / 16 →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        let l := δ₀ * (t - s) ^ dyadicNExp k β
        let B_u_lo := C_s * l * flatHolderSemi Ju β + C_l * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u
        let B_du_0 := C_s * l ^ β * flatHolderSemi Ju β + C_l * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u
        let B_p_0 := C_s * l ^ β * flatHolderSemi Jp β + C_l * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) p
        0 ≤ B_u_lo ∧ 0 ≤ B_du_0 ∧ 0 ≤ B_p_0 ∧
          HolderData (flatQ t) u k β B_u_lo ∧
          (∀ x ∈ flatQ t, ‖u x‖ ≤ B_u_lo) ∧
          (∀ x ∈ flatQ t, ‖fderiv ℝ u x‖ ≤ B_du_0) ∧
          (∀ x ∈ flatQ t, ‖p x‖ ≤ B_p_0) ∧
          (∀ m : ℕ, k = m + 1 →
            let B_p_lo := C_s * l * flatHolderSemi Jp β +
              C_l * (l⁻¹) ^ (k + 3) * l2Norm (flatQ t) p
            0 ≤ B_p_lo ∧
              HolderData (flatQ t) (fderiv ℝ u) m β B_u_lo ∧
              HolderData (flatQ t) p m β B_p_lo) := by
  obtain ⟨C_au, C_bu, hCau0, hCbu0, hLowU⟩ := halfBox_interpolation_lower_norm k
  obtain ⟨C_su, C_lu, hCsu0, hClu0, hSumU⟩ := flatSumJetSup_le (k + 1)
  obtain ⟨C_sp, C_lp, hCsp0, hClp0, hSumP⟩ := flatSumJetSup_le k
  obtain ⟨C_ap, C_bp, hCap0, hCbp0, hLowP⟩ := halfBox_interpolation_lower_norm (k - 1)
  let C_s : ℝ := max (max C_au C_su) (max C_sp C_ap)
  let C_l : ℝ := max (max C_bu C_lu) (max C_lp C_bp)
  refine ⟨C_s, C_l, by positivity, by positivity, ?_⟩
  intro β s t δ₀ Bu₀ Bp₀ hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le u p Ju Jp hJu hJp huL2 hpL2
    l B_u_lo B_du_0 B_p_0
  have ht_pos : 0 < t := by linarith
  obtain ⟨hlPos, hlLe1, h8lt, _, _, _, _, _, _⟩ :=
    gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  change 0 < l at hlPos
  change l ≤ 1 at hlLe1
  change 8 * l ≤ t at h8lt
  have hSemiU_nn : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hSemiP_nn : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
  have hL2U_nn : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hL2P_nn : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
  have hBuLo_nn : 0 ≤ B_u_lo := by dsimp [B_u_lo]; positivity
  have hBdu0_nn : 0 ≤ B_du_0 := by dsimp [B_du_0]; positivity
  have hBp0_nn : 0 ≤ B_p_0 := by dsimp [B_p_0]; positivity
  have hU_lo_norm : flatHolderNorm (closedPatchJetsOfLe Ju (Nat.le_succ k)) β ≤ B_u_lo := by
    have h1 := hLowU ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Ju hJu huL2
    have hCs : C_au ≤ C_s := (le_max_left _ _).trans (le_max_left _ _)
    have hCl : C_bu ≤ C_l := (le_max_left _ _).trans (le_max_left _ _)
    refine h1.trans ?_
    dsimp [B_u_lo]
    gcongr
  have hU_k_data : HolderData (flatQ t) u k β B_u_lo := by
    have hBud := holderBudget_flatHolderNorm (closedPatchJetsOfLe Ju (Nat.le_succ k))
      (holderBudget_ofLe_flatQ_inter ht_pos Ju hβ₀.le hβ₁.le hJu hlPos)
    exact holderData_mono ⟨closedPatchJetsOfLe Ju (Nat.le_succ k), hBud⟩ hU_lo_norm
  have hU_pt : ∀ x ∈ flatQ t, ‖u x‖ ≤ B_u_lo := fun x hx => norm_le_of_holderData hU_k_data hx
  have hDu_pt : ∀ x ∈ flatQ t, ‖fderiv ℝ u x‖ ≤ B_du_0 := fun x hx => by
    have hFdEq : ‖fderiv ℝ u x‖ = ‖Ju.jet 1 x‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), ← iteratedFDerivWithin_of_isOpen 1 (isOpen_flatQ t) hx,
        ← Ju.agree 1 (Nat.succ_le_succ (Nat.zero_le k)) hx]
    have hJet1 : ‖Ju.jet 1 x‖ ≤ flatJetSup Ju 1 :=
      norm_jet_le_flatJetSup Ju (Nat.succ_le_succ (Nat.zero_le k)) (subset_closure hx)
    have hInSum : flatJetSup Ju 1 ≤ ∑ j ∈ Finset.range (k + 2), flatJetSup Ju j :=
      Finset.single_le_sum (fun j hj =>
          flatJetSup_nonneg Ju j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (by omega))
    have hSumBd := hSumU ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Ju hJu huL2
    have hCs : C_su ≤ C_s := (le_max_right _ _).trans (le_max_left _ _)
    have hCl : C_lu ≤ C_l := (le_max_right _ _).trans (le_max_left _ _)
    rw [hFdEq]
    refine (hJet1.trans (hInSum.trans hSumBd)).trans ?_
    dsimp [B_du_0]
    gcongr
  have hP_pt : ∀ x ∈ flatQ t, ‖p x‖ ≤ B_p_0 := fun x hx => by
    have hVal : ‖p x‖ = ‖Jp.jet 0 x‖ := by
      rw [← Jp.value_eq hx, ← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ Cartesian ℝ),
        ← value_eq_curryFin0 Jp x]
    have hJet0 : ‖Jp.jet 0 x‖ ≤ flatJetSup Jp 0 :=
      norm_jet_le_flatJetSup Jp (Nat.zero_le k) (subset_closure hx)
    have hInSum : flatJetSup Jp 0 ≤ ∑ j ∈ Finset.range (k + 1), flatJetSup Jp j :=
      Finset.single_le_sum (fun j hj =>
          flatJetSup_nonneg Jp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    have hSumBd := hSumP ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Jp hJp hpL2
    have hCs : C_sp ≤ C_s := (le_max_left _ _).trans (le_max_right _ _)
    have hCl : C_lp ≤ C_l := (le_max_left _ _).trans (le_max_right _ _)
    rw [hVal]
    refine (hJet0.trans (hInSum.trans hSumBd)).trans ?_
    dsimp [B_p_0]
    gcongr
  refine ⟨hBuLo_nn, hBdu0_nn, hBp0_nn, hU_k_data, hU_pt, hDu_pt, hP_pt, ?_⟩
  intro m hm
  subst hm
  intro B_p_lo
  have hBpLo_nn : 0 ≤ B_p_lo := by dsimp [B_p_lo]; positivity
  refine ⟨hBpLo_nn, holderData_fderiv_flatQ hU_k_data, ?_⟩
  have hLowP' := hLowP ht_pos hlPos hlLe1 h8lt hβ₀.le hβ₁.le Jp hJp hpL2
  have hP_lo_norm : flatHolderNorm (closedPatchJetsOfLe Jp (Nat.le_succ m)) β ≤ B_p_lo := by
    have h1 : flatHolderNorm (closedPatchJetsOfLe Jp (Nat.le_succ m)) β ≤
        C_ap * l * flatHolderSemi Jp β + C_bp * (l⁻¹) ^ (m + 4) * l2Norm (flatQ t) p := hLowP'
    have hCs : C_ap ≤ C_s := (le_max_right _ _).trans (le_max_right _ _)
    have hCl : C_bp ≤ C_l := (le_max_right _ _).trans (le_max_right _ _)
    refine h1.trans ?_
    dsimp [B_p_lo]
    have hPowEq : m + 4 = (m + 1) + 3 := by omega
    rw [hPowEq]
    gcongr
  have hBudP := holderBudget_flatHolderNorm (closedPatchJetsOfLe Jp (Nat.le_succ m))
    (holderBudget_ofLe_flatQ_inter ht_pos Jp hβ₀.le hβ₁.le hJp hlPos)
  exact holderData_mono ⟨closedPatchJetsOfLe Jp (Nat.le_succ m), hBudP⟩ hP_lo_norm

private lemma flat_cutoff_grad_comm_holder (k : ℕ) :
    ∃ C_u C_l : ℝ, 0 ≤ C_u ∧ 0 ≤ C_l ∧
      ∀ {β s t δ₀ Bu₀ Bp₀ : ℝ}, 0 < β → β < 1 → 1 ≤ s → s < t → t < 2 → t - s ≤ 1 →
        0 < δ₀ → δ₀ ≤ 1 / 16 →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let B_comm := C_u * δ₀ * flatHolderSemi Ju β +
          C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
        0 ≤ B_comm ∧
          HolderData (flatQ 3) (fun x => fderiv ℝ ζ x (u x)) k β B_comm ∧
          HolderData (flatQ 3) (fun x => (fderiv ℝ ζ x).smulRight (u x)) k β B_comm := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) k
  obtain ⟨C_ζ, hCζ0, hCutFd⟩ := flat_fderiv_cutoff_holder k
  obtain ⟨C_s, C_l0, hCs0, hCl00, hInterp⟩ := flat_lower_interp_bounds k
  refine ⟨C_bil * C_ζ * 2 ^ (k + 2) * C_s, C_bil * C_ζ * 2 ^ (k + 2) * C_l0,
    by positivity, by positivity, ?_⟩
  intro β s t δ₀ Bu₀ Bp₀ hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le u p Ju Jp hJu hJp huL2 hpL2 ζ I M B_comm
  have ht_pos : 0 < t := by linarith
  have hScale := gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  rcases hScale with ⟨hlPos, hlLe1, _, _, _, _, hPowL, _, hPowNeg⟩
  let l := δ₀ * (t - s) ^ dyadicNExp k β
  obtain ⟨hBuLo0, _, _, hU_data, _, _, _, _⟩ :=
    hInterp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  obtain ⟨hFdζ, _⟩ := hCutFd ht_pos hst hβ₀.le hβ₁.le
  have hSemiU0 : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hL2U0 : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hBcomm_nn : 0 ≤ B_comm := by dsimp [B_comm]; positivity
  let evalBil : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] ℝ)
  have hEvalNorm : ∀ (g : Cartesian →L[ℝ] ℝ) (v : Cartesian), ‖evalBil g v‖ ≤ 1 * ‖g‖ * ‖v‖ :=
    fun g v => by rw [one_mul]; exact g.le_opNorm v
  have hEvalProd := hBil evalBil 1 zero_le_one hEvalNorm (convex_flatQ t) hβ₀.le hβ₁.le hFdζ hU_data
  have hSmulProd := hBil smulRightBil 1 zero_le_one norm_smulRightBil_le (convex_flatQ t)
    hβ₀.le hβ₁.le hFdζ hU_data
  have hBd :
      C_bil * 1 * (C_ζ * (1 + I) ^ (k + 2)) *
          (C_s * l * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u) ≤ B_comm := by
    have hL1 : (1 + I) ^ (k + 2) * l ≤ 2 ^ (k + 2) * δ₀ := hPowL (k + 2) le_rfl
    have hL2 : (1 + I) ^ (k + 2) * (l⁻¹) ^ (k + 4) ≤ 2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M :=
      hPowNeg (k + 2) le_rfl (k + 4) le_rfl
    calc C_bil * 1 * (C_ζ * (1 + I) ^ (k + 2)) *
            (C_s * l * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ (k + 4) * l2Norm (flatQ t) u)
        = C_bil * C_ζ * (C_s * ((1 + I) ^ (k + 2) * l) * flatHolderSemi Ju β +
            C_l0 * ((1 + I) ^ (k + 2) * (l⁻¹) ^ (k + 4)) * l2Norm (flatQ t) u) := by ring
      _ ≤ C_bil * C_ζ * (C_s * (2 ^ (k + 2) * δ₀) * flatHolderSemi Ju β +
            C_l0 * (2 ^ (k + 2) * (δ₀⁻¹) ^ (k + 4) * I ^ M) * l2Norm (flatQ t) u) := by gcongr
      _ = B_comm := by dsimp [B_comm]; ring
  have hSupp1 : tsupport (fun x => fderiv ℝ ζ x (u x)) ⊆ ball (0 : Cartesian) t :=
    tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by rw [hfd, zero_apply]
  have hSupp2 : tsupport (fun x => (fderiv ℝ ζ x).smulRight (u x)) ⊆ ball (0 : Cartesian) t :=
    tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by
      rw [hfd, ContinuousLinearMap.zero_smulRight]
  have hQSub : flatQ t ⊆ flatQ 3 := flatQ_subset_flatQ (by linarith)
  refine ⟨hBcomm_nn, ?_, ?_⟩
  · exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub hβ₀.le
      (holderData_mono (holderData_congr (fun _ _ => rfl) hEvalProd) hBd) hSupp1
  · exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub hβ₀.le
      (holderData_mono (holderData_congr (fun _ _ => rfl) hSmulProd) hBd) hSupp2

private lemma forceBound_mono_zero {Q : Set Cartesian} {β B₁ B₂ : ℝ} {f : Cartesian → Cartesian}
    (hf : ForceBound Q β f B₁ 0) (hB : B₁ ≤ B₂) : ForceBound Q β f B₂ 0 :=
  ⟨hf.1.trans hB, hf.2.1, hf.2.2.mono fun _ h => h.trans hB⟩

private lemma norm_stress_le {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (A : Tensor) :
    ‖stress η p A‖ ≤ ‖p‖ + 2 * η * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hAdjA : ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖A‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
  calc ‖-p • v + (2 * η) • ((1 / 2 : ℝ) • (A v + ContinuousLinearMap.adjoint A v))‖
      ≤ ‖-p • v‖ + ‖(2 * η) • ((1 / 2 : ℝ) • (A v + ContinuousLinearMap.adjoint A v))‖ :=
        norm_add_le _ _
    _ ≤ ‖p‖ * ‖v‖ + 2 * η * (1 / 2 * (‖A‖ * ‖v‖ + ‖A‖ * ‖v‖)) := by
        rw [norm_smul, norm_neg, Real.norm_eq_abs, norm_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by norm_num) hη),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine add_le_add_right ?_ _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (A.le_opNorm v) hAdjA)) (by norm_num))
          (mul_nonneg (by norm_num) hη)
    _ = (‖p‖ + 2 * η * ‖A‖) * ‖v‖ := by ring

private lemma flat_fcut_forceBound_zero {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C_δ C_l C_f : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_l ∧ 0 ≤ C_f ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T 0 lam 2)
        {s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 →
        0 ≤ Bf₀ → 0 ≤ BΦ₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
          (Ju : ClosedPatchJets (flatQ t) u 1) (Jp : ClosedPatchJets (flatQ t) p 0),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        ForceBound (flatQ 2) β f₀ Bf₀ 0 →
        HolderData (flatQ 2) Φ₀ 0 β BΦ₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp 0 β
        let B_fcut := C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          C_f * I ^ M * (Bf₀ + BΦ₀)
        0 ≤ B_fcut ∧
          ForceBound (flatQ 3) β
            (fun x => ζ x • f₀ x -
              (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
                F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x)))
            B_fcut 0 := by
  obtain ⟨C_s, C_l0, hCs0, hCl0, hInterp⟩ := flat_lower_interp_bounds 0
  obtain ⟨C_ζ1, hCζ1_0, hCutFd1⟩ := flat_fderiv_cutoff_holder 0
  let C_grad : ℝ := 3 * C_ζ1
  let C_δ : ℝ := C_grad * (2 : ℝ) ^ 2 * (18 * η + 3) * C_s
  let C_l : ℝ := C_grad * (2 : ℝ) ^ 2 * (18 * η + 3) * C_l0
  let C_f : ℝ := 1 + C_grad * (2 : ℝ) ^ 2 * 3
  have hCgrad0 : 0 ≤ C_grad := mul_nonneg (by norm_num) hCζ1_0
  have hCδ0 : 0 ≤ C_δ := by positivity
  have hCl0_nn : 0 ≤ C_l := by positivity
  have hCf0 : 0 ≤ C_f := by positivity
  refine ⟨C_δ, C_l, C_f, hCδ0, hCl0_nn, hCf0, ?_⟩
  intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀
    hs1 hst ht2 hts hδ₀_pos hδ₀_le hBf0 hBΦ0 u p f₀ Φ₀ Ju Jp hJu hJp huL2 hpL2 hf₀ hΦ₀
    ζ I M B_fcut
  have ht_pos : 0 < t := by linarith
  have hScale := gap_scaling_bounds (k := 0) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  rcases hScale with ⟨hlPos, hlLe1, _, hIGe1, _, hPow1, _, hPowβ, hPowNeg⟩
  let l := δ₀ * (t - s) ^ dyadicNExp 0 β
  obtain ⟨_, hBdu0_nn, hBp0_nn, _, _, hDu_pt, hP_pt, _⟩ :=
    hInterp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  have hSemiU0 : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hSemiP0 : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
  have hL2U0 : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hL2P0 : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
  have hIM0 : 0 ≤ I ^ M := pow_nonneg (zero_le_one.trans hIGe1) _
  have hδInv4_0 : 0 ≤ (δ₀⁻¹) ^ 4 := pow_nonneg (inv_nonneg.mpr hδ₀_pos.le) _
  have hδB0 : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le _
  have hgCommB_nn : 0 ≤ C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
      C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
      (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀ :=
    add_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg hCδ0 hδB0) (add_nonneg hSemiU0 hSemiP0))
        (mul_nonneg (mul_nonneg (mul_nonneg hCl0_nn hδInv4_0) hIM0) (add_nonneg hL2U0 hL2P0)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCgrad0 (by norm_num)) (by norm_num)) hIM0) hBΦ0)
  have hBfcut_nn : 0 ≤ B_fcut := by
    dsimp only [B_fcut]
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg hCδ0 hδB0) (add_nonneg hSemiU0 hSemiP0))
        (mul_nonneg (mul_nonneg (mul_nonneg hCl0_nn hδInv4_0) hIM0) (add_nonneg hL2U0 hL2P0)))
      (mul_nonneg (mul_nonneg hCf0 hIM0) (add_nonneg hBf0 hBΦ0))
  have hKtl_le : T.K_tan * lam ≤ 1 / 4 := by linarith [F.scale_lip]
  have hKtl_0 : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hDeltaJ_le : (3 * (2 : ℝ) + 2) * (T.K_tan * lam) ≤ 2 := by linarith
  have hIM_ge1 : 1 ≤ I ^ M := one_le_pow₀ hIGe1
  have hZetaF0 : ForceBound (flatQ 3) β (fun x => ζ x • f₀ x) Bf₀ 0 := by
    have hSubQ : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
    have hfMeasT : AEStronglyMeasurable f₀ (volume.restrict (flatQ t)) :=
      hf₀.2.1.mono_measure (Measure.restrict_mono hSubQ le_rfl)
    have hfBdT : ∀ᵐ x ∂volume.restrict (flatQ t), ‖f₀ x‖ ≤ Bf₀ :=
      ae_mono (Measure.restrict_mono hSubQ le_rfl) hf₀.2.2
    have hEqInd : EqOn (fun x => ζ x • f₀ x) ((flatQ t).indicator (fun x => ζ x • f₀ x)) (flatQ 3) := by
      intro x hx
      by_cases hxT : x ∈ flatQ t
      · rw [Set.indicator_of_mem hxT]
      · have hxNotB : x ∉ ball (0 : Cartesian) t := fun hb => hxT ⟨hx.1, hb⟩
        have hxNotSupp : x ∉ tsupport ζ := fun h => hxNotB (shellCutoff_tsupport_ball hst h)
        have hZ0 : ζ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxNotSupp).eq_of_nhds
        dsimp only
        rw [Set.indicator_of_notMem hxT, hZ0, zero_smul]
    have hMeasInd : AEStronglyMeasurable ((flatQ t).indicator (fun x => ζ x • f₀ x))
        (volume.restrict (flatQ 3)) := by
      rw [aestronglyMeasurable_indicator_iff (isOpen_flatQ t).measurableSet,
        Measure.restrict_restrict (isOpen_flatQ t).measurableSet,
        inter_eq_self_of_subset_left (flatQ_subset_flatQ (by linarith))]
      exact (shellCutoff_contDiff hst).continuous.aestronglyMeasurable.smul hfMeasT
    refine ⟨hf₀.1,
      hMeasInd.congr (ae_restrict_mem (measurableSet_flatQ 3) |>.mono fun x hx => (hEqInd hx).symm),
      ?_⟩
    have hAeT : ∀ᵐ x ∂volume.restrict (flatQ 3), x ∈ flatQ t → ‖f₀ x‖ ≤ Bf₀ := by
      rw [← ae_restrict_iff' (isOpen_flatQ t).measurableSet,
        Measure.restrict_restrict (isOpen_flatQ t).measurableSet,
        inter_eq_self_of_subset_left (flatQ_subset_flatQ (by linarith))]
      exact hfBdT
    filter_upwards [ae_restrict_mem (measurableSet_flatQ 3), hAeT] with x hx3 hxT
    by_cases hxMem : x ∈ flatQ t
    · rw [norm_smul, Real.norm_eq_abs]
      have hζ1 : |ζ x| ≤ 1 := abs_le.mpr
        ⟨by linarith [(shellCutoff_bounds hst x).1], (shellCutoff_bounds hst x).2⟩
      calc |ζ x| * ‖f₀ x‖ ≤ 1 * Bf₀ := mul_le_mul hζ1 (hxT hxMem) (norm_nonneg _) zero_le_one
        _ = Bf₀ := one_mul Bf₀
    · have hInd : ζ x • f₀ x = (flatQ t).indicator (fun y => ζ y • f₀ y) x := hEqInd hx3
      rw [hInd, Set.indicator_of_notMem hxMem, norm_zero]
      exact hBf0
  let g_comm : Cartesian → Cartesian := fun x =>
    (stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x)
      (gradVecCLM (fderiv ℝ ζ x))
  have hg_comm_bd : ForceBound (flatQ 3) β g_comm
      (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
        (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀) 0 := by
    have hContG : ContinuousOn g_comm (flatQ t) := by
      have hSubQ : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
      have hu_cd : ContDiffOn ℝ 1 u (flatQ t) := Ju.contDiffOn.of_le (by simp)
      have hdu_cont : ContinuousOn (fderiv ℝ u) (flatQ t) :=
        hu_cd.continuousOn_fderiv_of_isOpen (isOpen_flatQ t) (by simp)
      have hp_cont : ContinuousOn p (flatQ t) := Jp.contDiffOn.continuousOn
      obtain ⟨JΦ, _⟩ := hΦ₀
      have hΦ_cont : ContinuousOn Φ₀ (flatQ t) := JΦ.contDiffOn.continuousOn.mono hSubQ
      have hJ_cont : ContinuousOn F.J (flatQ t) := by
        obtain ⟨JJ, _⟩ := F.J_holder
        exact JJ.contDiffOn.continuousOn.mono (hSubQ.trans inter_subset_right)
      have hJadj_cont : ContinuousOn (fun y => ContinuousLinearMap.adjoint (F.J y)) (flatQ t) :=
        adjointCLM.continuous.comp_continuousOn hJ_cont
      have hStress_cont : ContinuousOn (fun x => stress η (p x) (fderiv ℝ u x)) (flatQ t) := by
        have hEq : (fun x => stress η (p x) (fderiv ℝ u x)) =
            fun x => (-scalarToTensorCLM) (p x) + (2 * η) • strainCLM (fderiv ℝ u x) := by
          ext x v i
          change stress η (p x) (fderiv ℝ u x) v i =
            ((-scalarToTensorCLM) (p x) + (2 * η) • strain (fderiv ℝ u x)) v i
          simp [stress, strain, scalarToTensorCLM, PiLp.add_apply, PiLp.neg_apply,
            PiLp.smul_apply, smul_eq_mul]
        rw [hEq]
        exact ((-scalarToTensorCLM).continuous.comp_continuousOn hp_cont).add
          (((2 * η) • strainCLM).continuous.comp_continuousOn hdu_cont)
      have hErr_cont : ContinuousOn (fun x => F.errStressOf η p (fderiv ℝ u) Φ₀ x) (flatQ t) := by
        have hDiff : ContinuousOn
            (fun x => (fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian)) (flatQ t) :=
          hdu_cont.clm_comp (hJ_cont.sub continuousOn_const)
        have hT1c : ContinuousOn (fun x =>
            (η • ((fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian) +
              ContinuousLinearMap.adjoint ((fderiv ℝ u x).comp
                (F.J x - ContinuousLinearMap.id ℝ Cartesian)))).comp
                  (ContinuousLinearMap.adjoint (F.J x))) (flatQ t) :=
          ((η • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)).continuous.comp_continuousOn hDiff).clm_comp
            hJadj_cont
        have hT2c : ContinuousOn (fun x =>
            (stress η (p x) (fderiv ℝ u x) + Φ₀ x).comp
              (ContinuousLinearMap.adjoint (F.J x) - ContinuousLinearMap.id ℝ Cartesian)) (flatQ t) :=
          (hStress_cont.add hΦ_cont).clm_comp (hJadj_cont.sub continuousOn_const)
        exact hT1c.add hT2c
      have hGradZ_cont : ContinuousOn (fun x => gradVecCLM (fderiv ℝ ζ x)) (flatQ t) :=
        (gradVecCLM.continuous.comp ((shellCutoff_contDiff hst).continuous_fderiv (by norm_num))).continuousOn
      exact ((hStress_cont.add hΦ_cont).add hErr_cont).clm_apply hGradZ_cont
    have hEqInd : EqOn g_comm ((flatQ t).indicator g_comm) (flatQ 3) := by
      intro x hx
      by_cases hxT : x ∈ flatQ t
      · rw [Set.indicator_of_mem hxT]
      · have hxNotB : x ∉ ball (0 : Cartesian) t := fun hb => hxT ⟨hx.1, hb⟩
        have hxNotSupp : x ∉ tsupport ζ := fun h => hxNotB (shellCutoff_tsupport_ball hst h)
        have hFd0 : fderiv ℝ ζ x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hxNotSupp).fderiv_eq.trans (by simp)
        rw [Set.indicator_of_notMem hxT]
        dsimp [g_comm]
        rw [hFd0, map_zero, map_zero]
    have hMeas : AEStronglyMeasurable g_comm (volume.restrict (flatQ 3)) := by
      have hInd : AEStronglyMeasurable ((flatQ t).indicator g_comm) (volume.restrict (flatQ 3)) := by
        rw [aestronglyMeasurable_indicator_iff (isOpen_flatQ t).measurableSet,
          Measure.restrict_restrict (isOpen_flatQ t).measurableSet,
          inter_eq_self_of_subset_left (flatQ_subset_flatQ (by linarith))]
        exact hContG.aestronglyMeasurable (isOpen_flatQ t).measurableSet
      exact hInd.congr (ae_restrict_mem (measurableSet_flatQ 3) |>.mono fun x hx => (hEqInd hx).symm)
    refine ⟨hgCommB_nn, hMeas, ae_restrict_mem (measurableSet_flatQ 3) |>.mono fun x hx3 => ?_⟩
    by_cases hxT : x ∈ flatQ t
    · obtain ⟨_, hGradZ⟩ := hCutFd1 ht_pos hst hβ₀.le hβ₁.le
      have hGradPt : ‖gradVecCLM (fderiv ℝ ζ x)‖ ≤ C_grad * (1 + I) ^ 2 := by
        simpa [C_grad, I] using norm_le_of_holderData hGradZ hxT
      have hStressPt := norm_stress_le hη.le (p x) (fderiv ℝ u x)
      have hΦPt : ‖Φ₀ x‖ ≤ BΦ₀ :=
        norm_le_of_holderData hΦ₀ ⟨hxT.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hxT.2).trans ht2)⟩
      have hErrPt : ‖F.errStressOf η p (fderiv ℝ u) Φ₀ x‖ ≤
          2 * (8 * (η * ‖fderiv ℝ u x‖) + ‖p x‖ + ‖Φ₀ x‖) := by
        have h1 := norm_errStressOf_le F hη.le (p' := p) (G' := fderiv ℝ u) (Φ' := Φ₀)
          (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hxT.2).trans ht2))
        have hNorms0 : 0 ≤ (4 + 2 * ((3 * (2 : ℝ) + 2) * (T.K_tan * lam))) * (η * ‖fderiv ℝ u x‖) +
            ‖p x‖ + ‖Φ₀ x‖ := by positivity
        have hStep1 :
            ((3 * (2 : ℝ) + 2) * (T.K_tan * lam)) *
              ((4 + 2 * ((3 * (2 : ℝ) + 2) * (T.K_tan * lam))) * (η * ‖fderiv ℝ u x‖) +
                ‖p x‖ + ‖Φ₀ x‖) ≤
            2 * ((4 + 2 * 2) * (η * ‖fderiv ℝ u x‖) + ‖p x‖ + ‖Φ₀ x‖) := by
          have hInner :
              (4 + 2 * ((3 * (2 : ℝ) + 2) * (T.K_tan * lam))) * (η * ‖fderiv ℝ u x‖) +
                ‖p x‖ + ‖Φ₀ x‖ ≤
              (4 + 2 * 2) * (η * ‖fderiv ℝ u x‖) + ‖p x‖ + ‖Φ₀ x‖ := by
            have hEtaDu0 : 0 ≤ η * ‖fderiv ℝ u x‖ := mul_nonneg hη.le (norm_nonneg _)
            have hL := mul_le_mul_of_nonneg_right
              (add_le_add (le_rfl : (4 : ℝ) ≤ 4)
                (mul_le_mul_of_nonneg_left hDeltaJ_le (by norm_num : (0 : ℝ) ≤ 2))) hEtaDu0
            exact add_le_add (add_le_add hL le_rfl) le_rfl
          exact mul_le_mul hDeltaJ_le hInner hNorms0 (by norm_num)
        refine h1.trans (hStep1.trans_eq ?_)
        ring
      have hDuX := hDu_pt x hxT
      have hPX := hP_pt x hxT
      have h18η3_nn : 0 ≤ 18 * η + 3 := by positivity
      have hTenPt :
          ‖stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x‖ ≤
            (18 * η + 3) *
              ((C_s * l ^ β * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ 4 * l2Norm (flatQ t) u) +
                (C_s * l ^ β * flatHolderSemi Jp β + C_l0 * (l⁻¹) ^ 3 * l2Norm (flatQ t) p)) +
              3 * BΦ₀ := by
        have hTri :
            ‖stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x‖ ≤
              18 * η * ‖fderiv ℝ u x‖ + 3 * ‖p x‖ + 3 * ‖Φ₀ x‖ := by
          calc ‖stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x‖
              ≤ ‖stress η (p x) (fderiv ℝ u x)‖ + ‖Φ₀ x‖ +
                  ‖F.errStressOf η p (fderiv ℝ u) Φ₀ x‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ (‖p x‖ + 2 * η * ‖fderiv ℝ u x‖) + ‖Φ₀ x‖ +
                  2 * (8 * (η * ‖fderiv ℝ u x‖) + ‖p x‖ + ‖Φ₀ x‖) :=
                add_le_add (add_le_add hStressPt le_rfl) hErrPt
            _ = 18 * η * ‖fderiv ℝ u x‖ + 3 * ‖p x‖ + 3 * ‖Φ₀ x‖ := by ring
        have h18 : 18 * η * ‖fderiv ℝ u x‖ + 3 * ‖p x‖ ≤
            (18 * η + 3) * (‖fderiv ℝ u x‖ + ‖p x‖) := by
          calc 18 * η * ‖fderiv ℝ u x‖ + 3 * ‖p x‖
              ≤ (18 * η + 3) * ‖fderiv ℝ u x‖ + (18 * η + 3) * ‖p x‖ :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg (by norm_num) hη.le)) (norm_nonneg _))
            _ = (18 * η + 3) * (‖fderiv ℝ u x‖ + ‖p x‖) := by ring
        refine hTri.trans ?_
        have h20 := add_le_add h18 (mul_le_mul_of_nonneg_left hΦPt (by norm_num : (0 : ℝ) ≤ 3))
        exact h20.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hDuX hPX) h18η3_nn) le_rfl)
      have hPowB2 : (1 + I) ^ 2 * l ^ β ≤ 2 ^ 2 * δ₀ ^ β := hPowβ 2 le_rfl
      have hPowN4 : (1 + I) ^ 2 * (l⁻¹) ^ 4 ≤ 2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M := hPowNeg 2 le_rfl 4 le_rfl
      have hPowN3 : (1 + I) ^ 2 * (l⁻¹) ^ 3 ≤ 2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M := hPowNeg 2 le_rfl 3 (by omega)
      have hPow1_2 : (1 + I) ^ 2 ≤ 2 ^ 2 * I ^ M := hPow1 2 le_rfl
      have hProdScale :
          C_grad * (18 * η + 3) *
            (C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Ju β +
              C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 4) * l2Norm (flatQ t) u +
              C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Jp β +
              C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 3) * l2Norm (flatQ t) p) +
            (C_grad * 3 * (1 + I) ^ 2) * BΦ₀ ≤
          C_grad * (18 * η + 3) *
            (C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Ju β +
              C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) u +
              C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Jp β +
              C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) p) +
            (C_grad * 3 * (2 ^ 2 * I ^ M)) * BΦ₀ := by
        have hT1 : C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Ju β ≤
            C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Ju β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowB2 hCs0) hSemiU0
        have hT2 : C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 4) * l2Norm (flatQ t) u ≤
            C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowN4 hCl0) hL2U0
        have hT3 : C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Jp β ≤
            C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Jp β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowB2 hCs0) hSemiP0
        have hT4 : C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 3) * l2Norm (flatQ t) p ≤
            C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowN3 hCl0) hL2P0
        have hSum4 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
        have hLeft := mul_le_mul_of_nonneg_left hSum4 (mul_nonneg hCgrad0 h18η3_nn)
        have hRight := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow1_2 (mul_nonneg hCgrad0 (by norm_num : (0 : ℝ) ≤ 3))) hBΦ0
        exact add_le_add hLeft hRight
      have hTenRHS0 : 0 ≤ (18 * η + 3) *
            ((C_s * l ^ β * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ 4 * l2Norm (flatQ t) u) +
              (C_s * l ^ β * flatHolderSemi Jp β + C_l0 * (l⁻¹) ^ 3 * l2Norm (flatQ t) p)) +
            3 * BΦ₀ :=
        add_nonneg
          (mul_nonneg h18η3_nn
            (add_nonneg
              (add_nonneg (mul_nonneg (mul_nonneg hCs0 (Real.rpow_nonneg hlPos.le _)) hSemiU0)
                (mul_nonneg (mul_nonneg hCl0 (pow_nonneg (inv_nonneg.mpr hlPos.le) _)) hL2U0))
              (add_nonneg (mul_nonneg (mul_nonneg hCs0 (Real.rpow_nonneg hlPos.le _)) hSemiP0)
                (mul_nonneg (mul_nonneg hCl0 (pow_nonneg (inv_nonneg.mpr hlPos.le) _)) hL2P0))))
          (mul_nonneg (by norm_num) hBΦ0)
      calc ‖g_comm x‖
          ≤ ‖stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x‖ *
              ‖gradVecCLM (fderiv ℝ ζ x)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (((18 * η + 3) *
              ((C_s * l ^ β * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ 4 * l2Norm (flatQ t) u) +
                (C_s * l ^ β * flatHolderSemi Jp β + C_l0 * (l⁻¹) ^ 3 * l2Norm (flatQ t) p)) +
              3 * BΦ₀)) * (C_grad * (1 + I) ^ 2) :=
            mul_le_mul hTenPt hGradPt (norm_nonneg _) hTenRHS0
        _ = C_grad * (18 * η + 3) *
              (C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Ju β +
                C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 4) * l2Norm (flatQ t) u +
                C_s * ((1 + I) ^ 2 * l ^ β) * flatHolderSemi Jp β +
                C_l0 * ((1 + I) ^ 2 * (l⁻¹) ^ 3) * l2Norm (flatQ t) p) +
              (C_grad * 3 * (1 + I) ^ 2) * BΦ₀ := by ring
        _ ≤ C_grad * (18 * η + 3) *
              (C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Ju β +
                C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) u +
                C_s * (2 ^ 2 * δ₀ ^ β) * flatHolderSemi Jp β +
                C_l0 * (2 ^ 2 * (δ₀⁻¹) ^ 4 * I ^ M) * l2Norm (flatQ t) p) +
              (C_grad * 3 * (2 ^ 2 * I ^ M)) * BΦ₀ := hProdScale
        _ = C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
              C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
              (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀ := by
            dsimp only [C_δ, C_l]; ring
    · have hInd : g_comm x = (flatQ t).indicator g_comm x := hEqInd hx3
      rw [hInd, Set.indicator_of_notMem hxT, norm_zero]
      exact hgCommB_nn
  refine ⟨hBfcut_nn, ?_⟩
  have hSub := forceBound_sub hZetaF0 hg_comm_bd
  have hSumLe :
      Bf₀ + (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀) ≤ B_fcut := by
    have h1Le : 1 ≤ C_f * I ^ M := by
      have h1 : 1 ≤ C_f := by
        dsimp only [C_f]
        have hnn : 0 ≤ C_grad * (2 : ℝ) ^ 2 * 3 := mul_nonneg (mul_nonneg hCgrad0 (by norm_num)) (by norm_num)
        linarith
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ C_f * I ^ M := mul_le_mul h1 hIM_ge1 zero_le_one hCf0
    have hBfLe : Bf₀ ≤ C_f * I ^ M * Bf₀ := by
      calc Bf₀ = 1 * Bf₀ := (one_mul _).symm
        _ ≤ (C_f * I ^ M) * Bf₀ := mul_le_mul_of_nonneg_right h1Le hBf0
    have hPhiLe : (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀ ≤ C_f * I ^ M * BΦ₀ := by
      have hC : C_grad * (2 : ℝ) ^ 2 * 3 ≤ C_f := by dsimp only [C_f]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hIM0) hBΦ0
    have hPow4Eq : (δ₀⁻¹) ^ (0 + 4) = (δ₀⁻¹) ^ 4 := rfl
    calc Bf₀ + (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          (C_grad * (2 : ℝ) ^ 2 * 3) * I ^ M * BΦ₀)
        ≤ C_f * I ^ M * Bf₀ + (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ 4 * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            C_f * I ^ M * BΦ₀) := add_le_add hBfLe (add_le_add le_rfl hPhiLe)
      _ = B_fcut := by dsimp only [B_fcut]; rw [hPow4Eq]; ring
  exact forceBound_mono_zero hSub hSumLe

private lemma flat_fcut_forceBound_succ {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℕ) :
    ∃ C_δ C_l C_f : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_l ∧ 0 ≤ C_f ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2)
        {s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 →
        0 ≤ Bf₀ → 0 ≤ BΦ₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
          (Ju : ClosedPatchJets (flatQ t) u (m + 2)) (Jp : ClosedPatchJets (flatQ t) p (m + 1)),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        ForceBound (flatQ 2) β f₀ Bf₀ (m + 1) →
        HolderData (flatQ 2) Φ₀ (m + 1) β BΦ₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp (m + 1) β
        let B_fcut := C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          C_f * I ^ M * (Bf₀ + BΦ₀)
        0 ≤ B_fcut ∧
          ForceBound (flatQ 3) β
            (fun x => ζ x • f₀ x -
              (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
                F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x)))
            B_fcut (m + 1) := by
    obtain ⟨C_s, C_l0, hCs0, hCl0, hInterp⟩ := flat_lower_interp_bounds (m + 1)
    obtain ⟨C_ζ0, hCζ0_0, hCut0⟩ := holderData_shellCutoff m
    obtain ⟨C_ζ1, hCζ1_0, hCutFd1⟩ := flat_fderiv_cutoff_holder m
    obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) m
    obtain ⟨C_err, hCerr0, hErr⟩ := holderData_errStressOf_flatQ m β 2 hβ₀.le hβ₁.le zero_lt_two
    let K_s : ℝ := max (2 * η + C_err / 4 * η) (1 + C_err / 4)
    let C_δ : ℝ := C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * K_s * C_s
    let C_l : ℝ := C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * K_s * C_l0
    let C_f : ℝ := C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3) +
      C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))
    have hCδ0 : 0 ≤ C_δ := by positivity
    have hCl0_nn : 0 ≤ C_l := by positivity
    have hCf0 : 0 ≤ C_f := by positivity
    refine ⟨C_δ, C_l, C_f, hCδ0, hCl0_nn, hCf0, ?_⟩
    intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀
      hs1 hst ht2 hts hδ₀_pos hδ₀_le hBf0 hBΦ0 u p f₀ Φ₀ Ju Jp hJu hJp huL2 hpL2 hf₀ hΦ₀
      ζ I M B_fcut
    have ht_pos : 0 < t := by linarith
    have hScale := gap_scaling_bounds (k := m + 1) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
    rcases hScale with ⟨hlPos, hlLe1, _, hIGe1, _, hPow1, hPowL, _, hPowNeg⟩
    let l := δ₀ * (t - s) ^ dyadicNExp (m + 1) β
    obtain ⟨hBuLo_nn, _, _, _, _, _, _, hSucc⟩ :=
      hInterp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
    obtain ⟨hBpLo_nn, hDu_data, hP_data⟩ := hSucc m rfl
    have hSemiU0 : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
    have hSemiP0 : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
    have hL2U0 : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
    have hL2P0 : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
    have hBfcut_nn : 0 ≤ B_fcut := by
      dsimp only [B_fcut]
      exact add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg hCδ0 (Real.rpow_nonneg hδ₀_pos.le _)) (add_nonneg hSemiU0 hSemiP0))
          (mul_nonneg (mul_nonneg (mul_nonneg hCl0_nn (pow_nonneg (inv_nonneg.mpr hδ₀_pos.le) _))
            (pow_nonneg (zero_le_one.trans hIGe1) _)) (add_nonneg hL2U0 hL2P0)))
        (mul_nonneg (mul_nonneg hCf0 (pow_nonneg (zero_le_one.trans hIGe1) _)) (add_nonneg hBf0 hBΦ0))
    have hSubQ : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
    have hQSub3 : flatQ t ⊆ flatQ 3 := flatQ_subset_flatQ (by linarith)
    have hf₀_t : HolderData (flatQ t) f₀ m β Bf₀ :=
      holderData_restrict (isOpen_flatQ t) hSubQ hf₀
    have hZetaM := hCut0 (isOpen_flatQ t) hst hβ₀.le hβ₁.le
    let smulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)
    have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
      rw [one_mul]; change ‖a • v‖ ≤ ‖a‖ * ‖v‖; rw [norm_smul]
    have hZetaF_t := hBil smulCart 1 zero_le_one hSmulNorm (convex_flatQ t) hβ₀.le hβ₁.le hZetaM hf₀_t
    have hPow1_m1 : (1 + I) ^ (m + 1) ≤ 2 ^ (m + 3) * I ^ M := hPow1 (m + 1) (by omega)
    have hZetaF_bd :
        C_bil * 1 * (C_ζ0 * (1 + I) ^ (m + 1)) * Bf₀ ≤
          (C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀ := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow1_m1 (mul_nonneg hCbil0 hCζ0_0)) hBf0
      calc C_bil * 1 * (C_ζ0 * (1 + I) ^ (m + 1)) * Bf₀
          = (C_bil * C_ζ0 * (1 + I) ^ (m + 1)) * Bf₀ := by ring
        _ ≤ (C_bil * C_ζ0 * (2 ^ (m + 3) * I ^ M)) * Bf₀ := h1
        _ = (C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀ := by ring
    have hZetaF_3 : HolderData (flatQ 3) (fun x => ζ x • f₀ x) m β
        ((C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀) := by
      have hSupp : tsupport (fun x => ζ x • f₀ x) ⊆ ball (0 : Cartesian) t :=
        (tsupport_smul_subset_left ζ f₀).trans (shellCutoff_tsupport_ball hst)
      exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub3 hβ₀.le
        (holderData_mono (holderData_congr (fun _ _ => by simp [smulCart, ζ]) hZetaF_t) hZetaF_bd) hSupp
    have hΦ₀_t : HolderData (flatQ t) Φ₀ m β (4 * BΦ₀) :=
      Lemma05CurvedFlattening.holderData_ofLe_convex (convex_flatQ t) (Nat.le_succ m) hβ₀.le hβ₁.le
        (holderData_restrict (isOpen_flatQ t) hSubQ hΦ₀)
    let B_u_lo : ℝ := C_s * l * flatHolderSemi Ju β + C_l0 * (l⁻¹) ^ (m + 5) * l2Norm (flatQ t) u
    let B_p_lo : ℝ := C_s * l * flatHolderSemi Jp β + C_l0 * (l⁻¹) ^ (m + 4) * l2Norm (flatQ t) p
    have hStress_t : HolderData (flatQ t) (fun x => stress η (p x) (fderiv ℝ u x)) m β
        (B_p_lo + 2 * η * B_u_lo) := by
      have hP_ten : HolderData (flatQ t) (fun y => (-p y) • ContinuousLinearMap.id ℝ Cartesian) m β B_p_lo := by
        have hNeg := Lemma05CurvedFlattening.holderData_compCLM (-scalarToTensorCLM) hP_data
        have hNormNeg : ‖-scalarToTensorCLM‖ * B_p_lo ≤ B_p_lo := by
          rw [norm_neg scalarToTensorCLM]
          exact mul_le_of_le_one_left hBpLo_nn norm_scalarToTensorCLM_le
        exact holderData_congr (fun y _ => by
          rw [neg_apply, scalarToTensorCLM_apply]
          exact (neg_smul (p y) (ContinuousLinearMap.id ℝ Cartesian)).symm)
          (holderData_mono hNeg hNormNeg)
      have hStrain : HolderData (flatQ t) (fun y => (2 * η) • strain (fderiv ℝ u y)) m β (2 * η * B_u_lo) := by
        have hC := Lemma05CurvedFlattening.holderData_compCLM ((2 * η) • strainCLM) hDu_data
        have hN : ‖(2 * η) • strainCLM‖ ≤ 2 * η := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
          rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_strainCLM_le A) (by positivity)
        exact holderData_congr (fun _ _ => rfl)
          (holderData_mono hC (mul_le_mul_of_nonneg_right hN hBuLo_nn))
      exact holderData_congr (fun _ _ => rfl) (Lemma05CurvedFlattening.holderData_add hP_ten hStrain)
    have hErr_t : HolderData (flatQ t) (F.errStressOf η p (fderiv ℝ u) Φ₀) m β
        (C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) := by
      have h1 := hErr F (Nat.le_succ m) ht_pos ht2.le hη.le hBpLo_nn hBuLo_nn (mul_nonneg (by norm_num) hBΦ0)
        hP_data hDu_data hΦ₀_t
      have hKtl_le : T.K_tan * lam ≤ 1 / 4 := by linarith [F.scale_lip]
      have hKtl_0 : 0 ≤ η * B_u_lo + B_p_lo + 4 * BΦ₀ := by positivity
      have hBd : C_err * (T.K_tan * lam) * (η * B_u_lo + B_p_lo + 4 * BΦ₀) ≤
          C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtl_le hCerr0) hKtl_0
      exact holderData_mono h1 hBd
    have hTen_t : HolderData (flatQ t)
        (fun x => stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x) m β
        ((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) :=
      Lemma05CurvedFlattening.holderData_add
        (Lemma05CurvedFlattening.holderData_add hStress_t hΦ₀_t) hErr_t
    obtain ⟨_, hGradZ⟩ := hCutFd1 ht_pos hst hβ₀.le hβ₁.le
    let evalTen : Tensor →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.id ℝ Tensor
    have hEvalTenNorm : ∀ (S : Tensor) (v : Cartesian), ‖evalTen S v‖ ≤ 1 * ‖S‖ * ‖v‖ :=
      fun S v => by rw [one_mul]; exact S.le_opNorm v
    have hComm_t := hBil evalTen 1 zero_le_one hEvalTenNorm (convex_flatQ t) hβ₀.le hβ₁.le hTen_t hGradZ
    have hDeltaLeBeta : δ₀ ≤ δ₀ ^ β := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith) hβ₁.le
      rwa [Real.rpow_one] at h1
    have hPowL_m2 : (1 + I) ^ (m + 2) * l ≤ 2 ^ (m + 3) * δ₀ ^ β := by
      calc (1 + I) ^ (m + 2) * l ≤ 2 ^ (m + 3) * δ₀ := by
            simpa only [add_assoc] using hPowL (m + 2) (by omega)
        _ ≤ 2 ^ (m + 3) * δ₀ ^ β :=
            mul_le_mul_of_nonneg_left hDeltaLeBeta (by positivity)
    have hPowN5 : (1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 5) ≤
        2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M := by
      simpa only [add_assoc] using hPowNeg (m + 2) (by omega) (m + 5) (by omega)
    have hPowN4 : (1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 4) ≤
        2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M := by
      simpa only [add_assoc] using hPowNeg (m + 2) (by omega) (m + 4) (by omega)
    have hPow1_m2 : (1 + I) ^ (m + 2) ≤ 2 ^ (m + 3) * I ^ M := by
      simpa only [add_assoc] using hPow1 (m + 2) (by omega)
    have hComm_bd :
        C_bil * 1 *
          ((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) *
          (3 * C_ζ1 * (1 + I) ^ (m + 2)) ≤
          C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀ := by
      have hTenLe :
          (B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀) ≤
            K_s * (B_u_lo + B_p_lo) + (1 + C_err / 4) * (4 * BΦ₀) := by
        have h1 : 2 * η + C_err / 4 * η ≤ K_s := le_max_left _ _
        have h2 : 1 + C_err / 4 ≤ K_s := le_max_right _ _
        calc (B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)
            = (2 * η + C_err / 4 * η) * B_u_lo + (1 + C_err / 4) * B_p_lo + (1 + C_err / 4) * (4 * BΦ₀) := by ring
          _ ≤ K_s * B_u_lo + K_s * B_p_lo + (1 + C_err / 4) * (4 * BΦ₀) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hBuLo_nn)
                (mul_le_mul_of_nonneg_right h2 hBpLo_nn)) le_rfl
          _ = K_s * (B_u_lo + B_p_lo) + (1 + C_err / 4) * (4 * BΦ₀) := by ring
      have hKs0 : 0 ≤ K_s := le_max_of_le_right (by positivity)
      have hProdScale2 :
          C_bil * (3 * C_ζ1) * (K_s *
                ((C_s * ((1 + I) ^ (m + 2) * l) * flatHolderSemi Ju β +
                    C_l0 * ((1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 5)) * l2Norm (flatQ t) u) +
                  (C_s * ((1 + I) ^ (m + 2) * l) * flatHolderSemi Jp β +
                    C_l0 * ((1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 4)) * l2Norm (flatQ t) p)) +
                (1 + C_err / 4) * (1 + I) ^ (m + 2) * (4 * BΦ₀)) ≤
          C_bil * (3 * C_ζ1) * (K_s *
                ((C_s * (2 ^ (m + 3) * δ₀ ^ β) * flatHolderSemi Ju β +
                    C_l0 * (2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M) * l2Norm (flatQ t) u) +
                  (C_s * (2 ^ (m + 3) * δ₀ ^ β) * flatHolderSemi Jp β +
                    C_l0 * (2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M) * l2Norm (flatQ t) p)) +
                (1 + C_err / 4) * (2 ^ (m + 3) * I ^ M) * (4 * BΦ₀)) := by
        have hT1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowL_m2 hCs0) hSemiU0
        have hT2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowN5 hCl0) hL2U0
        have hT3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowL_m2 hCs0) hSemiP0
        have hT4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowN4 hCl0) hL2P0
        have hPhi := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow1_m2 (by positivity : 0 ≤ 1 + C_err / 4))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBΦ0)
        have hInner := add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)) hKs0)
          hPhi
        exact mul_le_mul_of_nonneg_left hInner (mul_nonneg hCbil0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCζ1_0))
      calc C_bil * 1 *
              ((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) *
              (3 * C_ζ1 * (1 + I) ^ (m + 2))
          ≤ C_bil * (3 * C_ζ1) * (K_s * ((1 + I) ^ (m + 2) * B_u_lo + (1 + I) ^ (m + 2) * B_p_lo) +
              (1 + C_err / 4) * (1 + I) ^ (m + 2) * (4 * BΦ₀)) := by
            have hEq1 : C_bil * 1 *
                  ((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) *
                  (3 * C_ζ1 * (1 + I) ^ (m + 2)) =
                C_bil * (3 * C_ζ1) *
                  (((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) *
                    (1 + I) ^ (m + 2)) := by ring
            rw [hEq1]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ((B_p_lo + 2 * η * B_u_lo) + 4 * BΦ₀ + C_err * (1 / 4 : ℝ) * (η * B_u_lo + B_p_lo + 4 * BΦ₀)) *
                    (1 + I) ^ (m + 2)
                ≤ (K_s * (B_u_lo + B_p_lo) + (1 + C_err / 4) * (4 * BΦ₀)) * (1 + I) ^ (m + 2) :=
                  mul_le_mul_of_nonneg_right hTenLe (by positivity)
              _ = K_s * ((1 + I) ^ (m + 2) * B_u_lo + (1 + I) ^ (m + 2) * B_p_lo) +
                    (1 + C_err / 4) * (1 + I) ^ (m + 2) * (4 * BΦ₀) := by ring
        _ = C_bil * (3 * C_ζ1) * (K_s *
              ((C_s * ((1 + I) ^ (m + 2) * l) * flatHolderSemi Ju β +
                  C_l0 * ((1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 5)) * l2Norm (flatQ t) u) +
                (C_s * ((1 + I) ^ (m + 2) * l) * flatHolderSemi Jp β +
                  C_l0 * ((1 + I) ^ (m + 2) * (l⁻¹) ^ (m + 4)) * l2Norm (flatQ t) p)) +
              (1 + C_err / 4) * (1 + I) ^ (m + 2) * (4 * BΦ₀)) := by dsimp only [B_u_lo, B_p_lo]; ring
        _ ≤ C_bil * (3 * C_ζ1) * (K_s *
              ((C_s * (2 ^ (m + 3) * δ₀ ^ β) * flatHolderSemi Ju β +
                  C_l0 * (2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M) * l2Norm (flatQ t) u) +
                (C_s * (2 ^ (m + 3) * δ₀ ^ β) * flatHolderSemi Jp β +
                  C_l0 * (2 ^ (m + 3) * (δ₀⁻¹) ^ (m + 5) * I ^ M) * l2Norm (flatQ t) p)) +
              (1 + C_err / 4) * (2 ^ (m + 3) * I ^ M) * (4 * BΦ₀)) := hProdScale2
        _ = C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
              C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
              (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀ := by
            dsimp only [C_δ, C_l]; ring
    have hComm_3 : HolderData (flatQ 3)
        (fun x => (stress η (p x) (fderiv ℝ u x) + Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x)
          (gradVecCLM (fderiv ℝ ζ x))) m β
        (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀) := by
      have hSupp : tsupport (fun x => (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
          F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x))) ⊆ ball (0 : Cartesian) t :=
        tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by
          rw [hfd, map_zero, map_zero]
      exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hQSub3 hβ₀.le
        (holderData_mono (holderData_congr (fun _ _ => rfl) hComm_t) hComm_bd) hSupp
    refine ⟨hBfcut_nn, ?_⟩
    have hSub := forceBound_sub (k := m + 1) hZetaF_3 hComm_3
    have hSumLe :
        (C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀ +
          (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀) ≤ B_fcut := by
      have hIM0 : 0 ≤ I ^ M := pow_nonneg (zero_le_one.trans hIGe1) _
      have hCa0 : 0 ≤ C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3) := by positivity
      have hCb0 : 0 ≤ C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4)) := by positivity
      have hBfLe : (C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀ ≤ C_f * I ^ M * Bf₀ := by
        have hC : C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3) ≤ C_f := by dsimp only [C_f]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hIM0) hBf0
      have hPhiLe : (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀ ≤
          C_f * I ^ M * BΦ₀ := by
        have hC : C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4)) ≤ C_f := by
          dsimp only [C_f]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hIM0) hBΦ0
      have hPowAdd : m + 1 + 4 = m + 5 := by omega
      calc (C_bil * C_ζ0 * (2 : ℝ) ^ (m + 3)) * I ^ M * Bf₀ +
            (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
              C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
              (C_bil * (3 * C_ζ1) * (2 : ℝ) ^ (m + 3) * (4 * (1 + C_err / 4))) * I ^ M * BΦ₀)
          ≤ C_f * I ^ M * Bf₀ +
              (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
                C_l * (δ₀⁻¹) ^ (m + 5) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
                C_f * I ^ M * BΦ₀) := add_le_add hBfLe (add_le_add le_rfl hPhiLe)
        _ = B_fcut := by dsimp only [B_fcut]; rw [hPowAdd]; ring
    exact holderData_mono hSub hSumLe

private lemma flat_fcut_forceBound {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_δ C_l C_f : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_l ∧ 0 ≤ C_f ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2)
        {s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 →
        0 ≤ Bf₀ → 0 ≤ BΦ₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        ForceBound (flatQ 2) β f₀ Bf₀ k →
        HolderData (flatQ 2) Φ₀ k β BΦ₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let B_fcut := C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
          C_f * I ^ M * (Bf₀ + BΦ₀)
        0 ≤ B_fcut ∧
          ForceBound (flatQ 3) β
            (fun x => ζ x • f₀ x -
              (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
                F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x)))
            B_fcut k := by
  cases k with
  | zero => exact flat_fcut_forceBound_zero hη hβ₀ hβ₁
  | succ m => exact flat_fcut_forceBound_succ hη hβ₀ hβ₁ m

private lemma memLp_halfSpace_of_holderData_flatQ3 {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Cartesian → F} {k : ℕ} {β B : ℝ}
    (hg : HolderData (flatQ 3) g k β B)
    (hgSupp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → g x = 0) :
    MemLp g 2 (volume.restrict halfSpace) := by
  have hQ3 : MemLp g 2 (volume.restrict (flatQ 3)) := memLp_of_holderData_flatQ hg
  have hEq : EqOn ((flatQ 3).indicator g) g halfSpace := fun x hx => by
    by_cases hx3 : x ∈ flatQ 3
    · rw [Set.indicator_of_mem hx3]
    · have hxGe : (2 : ℝ) ≤ ‖x‖ := by
        by_contra hLt
        exact hx3 ⟨hx, mem_ball_zero_iff.mpr ((not_le.mp hLt).trans (by norm_num))⟩
      rw [Set.indicator_of_notMem hx3, hgSupp x hx hxGe]
  have hInter : flatQ 3 ∩ halfSpace = flatQ 3 := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  have hInd : MemLp ((flatQ 3).indicator g) 2 (volume.restrict halfSpace) := by
    have hMeas : AEStronglyMeasurable ((flatQ 3).indicator g) (volume.restrict halfSpace) := by
      rw [aestronglyMeasurable_indicator_iff (isOpen_flatQ 3).measurableSet,
        Measure.restrict_restrict (isOpen_flatQ 3).measurableSet, hInter]
      exact hQ3.aestronglyMeasurable
    refine ⟨hMeas, ?_⟩
    calc eLpNorm ((flatQ 3).indicator g) 2 (volume.restrict halfSpace)
        = eLpNorm g 2 ((volume.restrict halfSpace).restrict (flatQ 3)) :=
          eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_flatQ 3).measurableSet
      _ = eLpNorm g 2 (volume.restrict (flatQ 3)) := by
          rw [Measure.restrict_restrict (isOpen_flatQ 3).measurableSet, hInter]
      _ < ⊤ := hQ3.eLpNorm_lt_top
  have hEqAe : (flatQ 3).indicator g =ᵐ[volume.restrict halfSpace] g :=
    ae_restrict_mem isOpen_halfSpace.measurableSet |>.mono fun x hx => hEq hx
  exact ⟨hInd.1.congr hEqAe, by rw [← eLpNorm_congr_ae hEqAe]; exact hInd.2⟩

private lemma flat_bcut_holder {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_db : ℝ, 0 ≤ C_db ∧
      ∀ {s t Bb₀ : ℝ}, 1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 ≤ Bb₀ →
        ∀ {b₀ : Cartesian → Cartesian},
        HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) k β Bb₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let b_cut : Transverse → Cartesian := fun z' => ζ (toHalfSpace z' 0) • b₀ (toHalfSpace z' 0)
        HolderData (ball (0 : Transverse) 3) b_cut k β (C_db * I ^ M * Bb₀) := by
  obtain ⟨C_bil_p, hCbp0, hBilP⟩ := holderData_bilinear (E := Transverse) k
  obtain ⟨C_ζp, hCζp0, hCutP⟩ := holderData_shellCutoff_plane k
  let C_db : ℝ := C_bil_p * C_ζp * (2 : ℝ) ^ (k + 2)
  have hCdb0 : 0 ≤ C_db := by positivity
  refine ⟨C_db, hCdb0, ?_⟩
  intro s t Bb₀ hs1 hst ht2 hts hBb0 b₀ hb₀ ζ I M b_cut
  have ht_pos : 0 < t := by linarith
  obtain ⟨_, _, _, _, _, hPow1, _, _, _⟩ :=
    gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
  have hPow1_k1 : (1 + I) ^ (k + 1) ≤ 2 ^ (k + 2) * I ^ M := hPow1 (k + 1) (by omega)
  let smulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)
  have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    rw [one_mul]; change ‖a • v‖ ≤ ‖a‖ * ‖v‖; rw [norm_smul]
  have hB_t : HolderData (ball (0 : Transverse) t) (fun w => b₀ (toHalfSpace w 0)) k β Bb₀ :=
    holderData_congr (fun w _ => by rw [toFlatPlane_eq_toHalfSpace])
      (holderData_restrict isOpen_ball (ball_subset_ball ht2.le) hb₀)
  have hProd := hBilP smulCart 1 zero_le_one hSmulNorm (convex_ball (0 : Transverse) t) hβ₀.le
    hβ₁.le (hCutP ht_pos hst hβ₀.le hβ₁.le) hB_t
  have hBd : C_bil_p * 1 * (C_ζp * (1 + I) ^ (k + 1)) * Bb₀ ≤ C_db * I ^ M * Bb₀ := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPow1_k1 (mul_nonneg hCbp0 hCζp0)) hBb0
    calc C_bil_p * 1 * (C_ζp * (1 + I) ^ (k + 1)) * Bb₀
        = (C_bil_p * C_ζp * (1 + I) ^ (k + 1)) * Bb₀ := by ring
      _ ≤ (C_bil_p * C_ζp * (2 ^ (k + 2) * I ^ M)) * Bb₀ := h1
      _ = C_db * I ^ M * Bb₀ := by dsimp only [C_db]; ring
  have hSupp : tsupport b_cut ⊆ ball (0 : Transverse) t := by
    refine (closure_minimal (fun w hw => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith : (s + 3 * t) / 4 < t))
    by_contra hNot
    have hNotCart : toHalfSpace w 0 ∉ closedBall (0 : Cartesian) ((s + 3 * t) / 4) := by
      intro hMem
      rw [mem_closedBall_zero_iff, ← toFlatPlane_eq_toHalfSpace, norm_toFlatPlane_zero] at hMem
      exact hNot (mem_closedBall_zero_iff.mpr hMem)
    have hZ0 : ζ (toHalfSpace w 0) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hNotCart (shellCutoff_tsupport hst h))).eq_of_nhds
    apply hw
    dsimp [b_cut]
    rw [hZ0, zero_smul]
  exact extend_ball_holderData_of_tsupport ht_pos (by linarith : t ≤ 3) hβ₀.le
    (holderData_mono (holderData_congr (fun _ _ => by simp [smulCart, b_cut, ζ]) hProd) hBd) hSupp

private lemma flat_Φeff_holder {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_δ C_err C_l C_data : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_err ∧ 0 ≤ C_l ∧ 0 ≤ C_data ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2)
        {s t δ₀ Bu₀ Bp₀ BΦ₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 → 0 ≤ BΦ₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {Φ₀ : Cartesian → Tensor}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        HolderData (flatQ 2) Φ₀ k β BΦ₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
        let p_ζ : Cartesian → ℝ := fun x => ζ x • p x
        let Φ_eff : Cartesian → Tensor := fun x =>
          (ζ x • Φ₀ x - (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x)) -
            F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x) +
            F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x
        let B_S :=
          C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            C_data * I ^ M * BΦ₀
        HolderData (flatQ 3) Φ_eff k β B_S := by
  obtain ⟨C_u, C_lu, hCu0, hClu0, hUp⟩ := flat_cutoff_up_holder k
  obtain ⟨C_gc, C_lgc, hCgc0, hClgc0, hGradComm⟩ := flat_cutoff_grad_comm_holder k
  obtain ⟨C_bil_c, hCbc0, hBilC⟩ := holderData_bilinear (E := Cartesian) k
  obtain ⟨C_ζc, hCζc0, hCutC⟩ := holderData_shellCutoff k
  obtain ⟨C_errS, hCerrS0, hErrS⟩ := holderData_errStressOf_flatQ k β 2 hβ₀.le hβ₁.le zero_lt_two
  let C_comm_S : ℝ := 2 * η + C_errS / 4 * η
  let C_δ : ℝ := C_comm_S * C_gc
  let C_err : ℝ := 2 * C_errS * max η 1 * C_u
  let C_l : ℝ := C_comm_S * C_lgc + C_errS / 4 * max η 1 * C_lu
  let C_data : ℝ := (1 + C_errS / 4) * (C_bil_c * C_ζc * (2 : ℝ) ^ (k + 2))
  have hCcomm0 : 0 ≤ C_comm_S := by dsimp only [C_comm_S]; positivity
  have hCδ0 : 0 ≤ C_δ := mul_nonneg hCcomm0 hCgc0
  have hCerr0 : 0 ≤ C_err := by dsimp only [C_err]; positivity
  have hCl0_nn : 0 ≤ C_l := by dsimp only [C_l]; positivity
  have hCdata0 : 0 ≤ C_data := by dsimp only [C_data]; positivity
  refine ⟨C_δ, C_err, C_l, C_data, hCδ0, hCerr0, hCl0_nn, hCdata0, ?_⟩
  intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ BΦ₀
    hs1 hst ht2 hts hδ₀_pos hδ₀_le hBΦ0 u p Φ₀ Ju Jp hJu hJp huL2 hpL2 hΦ₀
    ζ I M u_ζ p_ζ Φ_eff B_S
  have ht_pos : 0 < t := by linarith
  have hScale := gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  rcases hScale with ⟨_, _, _, hIGe1, _, hPow1, _, _, _⟩
  obtain ⟨hBu_nn, hBp_nn, huζ_3, hpζ_3⟩ :=
    hUp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  obtain ⟨hBcomm_nn, _, hSmulU_3⟩ :=
    hGradComm hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  have hSemiU0 : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hSemiP0 : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
  have hL2U0 : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hL2P0 : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
  have hIM0 : 0 ≤ I ^ M := pow_nonneg (zero_le_one.trans hIGe1) _
  have hδInvk4_0 : 0 ≤ (δ₀⁻¹) ^ (k + 4) := pow_nonneg (inv_nonneg.mpr hδ₀_pos.le) _
  have hδB0 : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le _
  have hKtl_0 : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hKtl_le : T.K_tan * lam ≤ 1 / 4 := by linarith [F.scale_lip]
  have hDeltaLeBeta : δ₀ ≤ δ₀ ^ β := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith) hβ₁.le
    rwa [Real.rpow_one] at h1
  have hOnePlusDelta : 1 + δ₀ ^ β ≤ 2 := by
    have h1 : δ₀ ^ β ≤ 1 := Real.rpow_le_one hδ₀_pos.le (by linarith) hβ₀.le
    linarith
  have hSubQ2 : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
  have hSubQ3 : flatQ t ⊆ flatQ 3 := flatQ_subset_flatQ (by linarith)
  have hSubQ23 : flatQ 2 ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  have hPow1_k1 : (1 + I) ^ (k + 1) ≤ 2 ^ (k + 2) * I ^ M := hPow1 (k + 1) (by omega)
  let B_ζΦ : ℝ := C_bil_c * C_ζc * (2 : ℝ) ^ (k + 2) * I ^ M * BΦ₀
  have hZetaPhi_3 : HolderData (flatQ 3) (fun x => ζ x • Φ₀ x) k β B_ζΦ := by
    let smulTen : ℝ →L[ℝ] Tensor →L[ℝ] Tensor :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Tensor)
    have hSmulTenNorm : ∀ (a : ℝ) (A : Tensor), ‖smulTen a A‖ ≤ 1 * ‖a‖ * ‖A‖ := fun a A => by
      rw [one_mul]; change ‖a • A‖ ≤ ‖a‖ * ‖A‖; rw [norm_smul]
    have hProd := hBilC smulTen 1 zero_le_one hSmulTenNorm (convex_flatQ t) hβ₀.le hβ₁.le
      (hCutC (isOpen_flatQ t) hst hβ₀.le hβ₁.le) (holderData_restrict (isOpen_flatQ t) hSubQ2 hΦ₀)
    have hBd : C_bil_c * 1 * (C_ζc * (1 + I) ^ (k + 1)) * BΦ₀ ≤ B_ζΦ := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow1_k1 (mul_nonneg hCbc0 hCζc0)) hBΦ0
      calc C_bil_c * 1 * (C_ζc * (1 + I) ^ (k + 1)) * BΦ₀
          = (C_bil_c * C_ζc * (1 + I) ^ (k + 1)) * BΦ₀ := by ring
        _ ≤ (C_bil_c * C_ζc * (2 ^ (k + 2) * I ^ M)) * BΦ₀ := h1
        _ = B_ζΦ := by dsimp only [B_ζΦ]; ring
    have hSupp : tsupport (fun x => ζ x • Φ₀ x) ⊆ ball (0 : Cartesian) t :=
      (tsupport_smul_subset_left ζ Φ₀).trans (shellCutoff_tsupport_ball hst)
    exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hSubQ3 hβ₀.le
      (holderData_mono (holderData_congr (fun _ _ => by simp [smulTen, ζ]) hProd) hBd) hSupp
  let B_comm : ℝ := C_gc * δ₀ * flatHolderSemi Ju β +
    C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
  have hStrainComm_3 : HolderData (flatQ 3)
      (fun x => (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x))) k β (2 * η * B_comm) := by
    have hC := Lemma05CurvedFlattening.holderData_compCLM ((2 * η) • strainCLM) hSmulU_3
    have hN : ‖(2 * η) • strainCLM‖ ≤ 2 * η := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_strainCLM_le A) (by positivity)
    exact holderData_congr (fun _ _ => rfl)
      (holderData_mono hC (mul_le_mul_of_nonneg_right hN hBcomm_nn))
  have hErrStressComm_3 : HolderData (flatQ 3)
      (fun x => F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x) k β
      (C_errS * (1 / 4 : ℝ) * (η * B_comm)) := by
    have hSmul2 := holderData_restrict (isOpen_flatQ 2) hSubQ23 hSmulU_3
    have hZero2 : HolderData (flatQ 2) (fun _ : Cartesian => (0 : ℝ)) k β 0 := by
      simpa only [norm_zero] using holderData_const (E := Cartesian) (isOpen_flatQ 2) (0 : ℝ) k (β := β)
    have hZeroT2 : HolderData (flatQ 2) (fun _ : Cartesian => (0 : Tensor)) k β 0 := by
      simpa only [norm_zero] using holderData_const (E := Cartesian) (isOpen_flatQ 2) (0 : Tensor) k (β := β)
    have h2 := hErrS F le_rfl zero_lt_two le_rfl hη.le le_rfl hBcomm_nn le_rfl hZero2 hSmul2 hZeroT2
    have hBd : C_errS * (T.K_tan * lam) * (η * B_comm + 0 + 0) ≤ C_errS * (1 / 4 : ℝ) * (η * B_comm) := by
      rw [add_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtl_le hCerrS0)
        (mul_nonneg hη.le hBcomm_nn)
    have hSupp : tsupport (fun x => F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x) ⊆
        ball (0 : Cartesian) 2 :=
      (tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by
        dsimp [ScaledFlattening.errStressOf]
        rw [hfd]
        ext v i
        simp [stress, strain]).trans (ball_subset_ball ht2.le)
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀.le
      (holderData_mono h2 hBd) hSupp
  let B_u : ℝ := C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
    C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
  let B_p : ℝ := C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β +
    C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p
  have hduζ_2 : HolderData (flatQ 2) (fderiv ℝ u_ζ) k β B_u :=
    holderData_fderiv_flatQ (holderData_restrict (isOpen_flatQ 2) hSubQ23 huζ_3)
  have hpζ_2 : HolderData (flatQ 2) p_ζ k β B_p :=
    holderData_restrict (isOpen_flatQ 2) hSubQ23 hpζ_3
  have hζΦ_2 : HolderData (flatQ 2) (fun z => ζ z • Φ₀ z) k β B_ζΦ :=
    holderData_restrict (isOpen_flatQ 2) hSubQ23 hZetaPhi_3
  have hErrS_main_3 : HolderData (flatQ 3)
      (fun x => F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x) k β
      (C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ)) := by
    have hBζΦ0 : 0 ≤ B_ζΦ := by
      dsimp only [B_ζΦ]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbc0 hCζc0) (pow_nonneg (by norm_num) _)) hIM0) hBΦ0
    have h2 := hErrS F le_rfl zero_lt_two le_rfl hη.le hBp_nn hBu_nn hBζΦ0 hpζ_2 hduζ_2 hζΦ_2
    have hSupp : tsupport (fun x => F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x) ⊆
        ball (0 : Cartesian) 2 := by
      refine ((closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
        (closedBall_subset_ball (by linarith : (s + 3 * t) / 4 < t))).trans (ball_subset_ball ht2.le)
      by_contra hNot
      have hNotT : x ∉ tsupport ζ := fun h => hNot (shellCutoff_tsupport hst h)
      have hEvZ : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNotT
      have hZ0 : ζ x = 0 := hEvZ.eq_of_nhds
      have hEvU : u_ζ =ᶠ[𝓝 x] 0 := hEvZ.mono fun y hy => by simp [u_ζ, hy]
      have hFdU0 : fderiv ℝ u_ζ x = 0 := hEvU.fderiv_eq.trans (by simp)
      apply hx
      dsimp [ScaledFlattening.errStressOf, p_ζ]
      rw [hZ0, hFdU0]
      ext v i
      simp [stress, strain]
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀.le
      h2 hSupp
  have hTot := Lemma05CurvedFlattening.holderData_add
    (Lemma05CurvedFlattening.holderData_sub
      (Lemma05CurvedFlattening.holderData_sub hZetaPhi_3 hStrainComm_3) hErrStressComm_3)
    hErrS_main_3
  have hCommTerm : C_comm_S * B_comm ≤
      C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_comm_S * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
    have h2 : B_comm ≤ C_gc * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
      dsimp only [B_comm]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hDeltaLeBeta hCgc0) (le_add_of_nonneg_right hSemiP0)
          hSemiU0 (mul_nonneg hCgc0 hδB0))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL2P0)
          (mul_nonneg (mul_nonneg hClgc0 hδInvk4_0) hIM0))
    calc C_comm_S * B_comm
        ≤ C_comm_S * (C_gc * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) :=
          mul_le_mul_of_nonneg_left h2 hCcomm0
      _ = C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_comm_S * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
          dsimp only [C_δ]; ring
  have hMainS : C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ) ≤
      C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        (C_errS / 4 * max η 1 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
          (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
        (C_errS / 4) * B_ζΦ := by
    have hEtaMax : η ≤ max η 1 := le_max_left _ _
    have hOneMax : (1 : ℝ) ≤ max η 1 := le_max_right _ _
    have hMax0 : 0 ≤ max η 1 := zero_le_one.trans hOneMax
    have hSemiPart :
        C_errS * (T.K_tan * lam) *
            (η * (C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β) +
              C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β) ≤
          C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) := by
      have hJU : η * (C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β) ≤
          max η 1 * (C_u * 2 * flatHolderSemi Ju β) :=
        mul_le_mul hEtaMax (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hOnePlusDelta hCu0) hSemiU0)
          (mul_nonneg (mul_nonneg hCu0 (by linarith)) hSemiU0) hMax0
      have hJP : C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β ≤
          max η 1 * (C_u * 2 * flatHolderSemi Jp β) := by
        have h1 : C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β ≤ C_u * 2 * flatHolderSemi Jp β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOnePlusDelta hCu0) hSemiP0
        exact h1.trans (le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg hCu0 (by norm_num)) hSemiP0) hOneMax)
      calc C_errS * (T.K_tan * lam) *
              (η * (C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β) +
                C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β)
          ≤ C_errS * (T.K_tan * lam) *
              (max η 1 * (C_u * 2 * flatHolderSemi Ju β) +
                max η 1 * (C_u * 2 * flatHolderSemi Jp β)) :=
            mul_le_mul_of_nonneg_left (add_le_add hJU hJP) (mul_nonneg hCerrS0 hKtl_0)
        _ = C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) := by
            dsimp only [C_err]; ring
    have hL2Part :
        C_errS * (T.K_tan * lam) *
            (η * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) +
              C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p) ≤
          (C_errS / 4 * max η 1 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
            (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
      have hCoeff0 : 0 ≤ C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M :=
        mul_nonneg (mul_nonneg hClu0 hδInvk4_0) hIM0
      have hLU : η * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) ≤
          max η 1 * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) :=
        mul_le_mul_of_nonneg_right hEtaMax (mul_nonneg hCoeff0 hL2U0)
      have hLP : C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p ≤
          max η 1 * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p) :=
        le_mul_of_one_le_left (mul_nonneg hCoeff0 hL2P0) hOneMax
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hKtl_le hCerrS0) (add_le_add hLU hLP)
        (add_nonneg (mul_nonneg hη.le (mul_nonneg hCoeff0 hL2U0)) (mul_nonneg hCoeff0 hL2P0))
        (mul_nonneg hCerrS0 (by norm_num))
      calc C_errS * (T.K_tan * lam) *
              (η * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) +
                C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p)
          ≤ C_errS * (1 / 4 : ℝ) *
              (max η 1 * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) +
                max η 1 * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p)) := h1
        _ = (C_errS / 4 * max η 1 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
              (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by ring
    have hPhiPart : C_errS * (T.K_tan * lam) * B_ζΦ ≤ (C_errS / 4) * B_ζΦ := by
      have hBζΦ0 : 0 ≤ B_ζΦ := by
        dsimp only [B_ζΦ]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbc0 hCζc0) (pow_nonneg (by norm_num) _)) hIM0) hBΦ0
      calc C_errS * (T.K_tan * lam) * B_ζΦ
          ≤ C_errS * (1 / 4 : ℝ) * B_ζΦ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtl_le hCerrS0) hBζΦ0
        _ = (C_errS / 4) * B_ζΦ := by ring
    calc C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ)
        = C_errS * (T.K_tan * lam) *
            (η * (C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β) +
              C_u * (1 + δ₀ ^ β) * flatHolderSemi Jp β) +
          C_errS * (T.K_tan * lam) *
            (η * (C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u) +
              C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) p) +
          C_errS * (T.K_tan * lam) * B_ζΦ := by dsimp only [B_u, B_p]; ring
      _ ≤ _ := add_le_add (add_le_add hSemiPart hL2Part) hPhiPart
  have hBd :
      ((B_ζΦ + 2 * η * B_comm) + C_errS * (1 / 4 : ℝ) * (η * B_comm)) +
        C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ) ≤ B_S := by
    calc ((B_ζΦ + 2 * η * B_comm) + C_errS * (1 / 4 : ℝ) * (η * B_comm)) +
          C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ)
        = C_comm_S * B_comm + (1 + C_errS / 4) * B_ζΦ +
            (C_errS * (T.K_tan * lam) * (η * B_u + B_p + B_ζΦ) - (C_errS / 4) * B_ζΦ) := by
          dsimp only [C_comm_S]; ring
      _ ≤ (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_comm_S * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) +
            C_data * I ^ M * BΦ₀ +
            (C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
              (C_errS / 4 * max η 1 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
                (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) := by
          refine add_le_add (add_le_add hCommTerm ?_) (sub_le_iff_le_add.mpr hMainS)
          dsimp only [C_data, B_ζΦ]; exact le_of_eq (by ring)
      _ = B_S := by dsimp only [B_S, C_l]; ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hTot hBd)

private lemma flat_deff_holder {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_δ C_err C_l C_data : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_err ∧ 0 ≤ C_l ∧ 0 ≤ C_data ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2)
        {s t δ₀ Bu₀ Bp₀ Bd₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 → 0 ≤ Bd₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {d₀ : Cartesian → ℝ}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        HolderData (flatQ 2) d₀ k β Bd₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
        let d_eff : Cartesian → ℝ := fun x =>
          (ζ x * d₀ x + fderiv ℝ ζ x (u x) -
            F.errDivOf (fun z => (fderiv ℝ ζ z).smulRight (u z)) x) +
            F.errDivOf (fderiv ℝ u_ζ) x
        let B_D :=
          C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            C_data * I ^ M * Bd₀
        HolderData (flatQ 3) d_eff k β B_D := by
  obtain ⟨C_u, C_lu, hCu0, hClu0, hUp⟩ := flat_cutoff_up_holder k
  obtain ⟨C_gc, C_lgc, hCgc0, hClgc0, hGradComm⟩ := flat_cutoff_grad_comm_holder k
  obtain ⟨C_bil_c, hCbc0, hBilC⟩ := holderData_bilinear (E := Cartesian) k
  obtain ⟨C_ζc, hCζc0, hCutC⟩ := holderData_shellCutoff k
  obtain ⟨C_errD, hCerrD0, hErrD⟩ :=
    ScaledFlattening.holderData_errDivOf k β 2 hβ₀.le hβ₁.le zero_lt_two
  let C_comm_D : ℝ := 1 + C_errD / 4
  let C_δ : ℝ := C_comm_D * C_gc
  let C_err : ℝ := 2 * C_errD * C_u
  let C_l : ℝ := C_comm_D * C_lgc + C_errD / 4 * C_lu
  let C_data : ℝ := C_bil_c * C_ζc * (2 : ℝ) ^ (k + 2)
  have hCcomm0 : 0 ≤ C_comm_D := by dsimp only [C_comm_D]; positivity
  have hCδ0 : 0 ≤ C_δ := mul_nonneg hCcomm0 hCgc0
  have hCerr0 : 0 ≤ C_err := by dsimp only [C_err]; positivity
  have hCl0_nn : 0 ≤ C_l := by dsimp only [C_l]; positivity
  have hCdata0 : 0 ≤ C_data := by dsimp only [C_data]; positivity
  refine ⟨C_δ, C_err, C_l, C_data, hCδ0, hCerr0, hCl0_nn, hCdata0, ?_⟩
  intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ Bd₀
    hs1 hst ht2 hts hδ₀_pos hδ₀_le hBd0 u p d₀ Ju Jp hJu hJp huL2 hpL2 hd₀
    ζ I M u_ζ d_eff B_D
  have ht_pos : 0 < t := by linarith
  have hScale := gap_scaling_bounds (k := k) hβ₀ hβ₁ hs1 hst hts hδ₀_pos hδ₀_le
  rcases hScale with ⟨_, _, _, hIGe1, _, hPow1, _, _, _⟩
  obtain ⟨hBu_nn, _, huζ_3, _⟩ :=
    hUp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  obtain ⟨hBcomm_nn, hFdU_3, hSmulU_3⟩ :=
    hGradComm hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  have hSemiU0 : 0 ≤ flatHolderSemi Ju β := flatHolderSemi_nonneg Ju hJu
  have hSemiP0 : 0 ≤ flatHolderSemi Jp β := flatHolderSemi_nonneg Jp hJp
  have hL2U0 : 0 ≤ l2Norm (flatQ t) u := by dsimp [l2Norm]; positivity
  have hL2P0 : 0 ≤ l2Norm (flatQ t) p := by dsimp [l2Norm]; positivity
  have hIM0 : 0 ≤ I ^ M := pow_nonneg (zero_le_one.trans hIGe1) _
  have hδInvk4_0 : 0 ≤ (δ₀⁻¹) ^ (k + 4) := pow_nonneg (inv_nonneg.mpr hδ₀_pos.le) _
  have hδB0 : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le _
  have hKtl_0 : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hKtl_le : T.K_tan * lam ≤ 1 / 4 := by linarith [F.scale_lip]
  have hDeltaLeBeta : δ₀ ≤ δ₀ ^ β := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith) hβ₁.le
    rwa [Real.rpow_one] at h1
  have hOnePlusDelta : 1 + δ₀ ^ β ≤ 2 := by
    have h1 : δ₀ ^ β ≤ 1 := Real.rpow_le_one hδ₀_pos.le (by linarith) hβ₀.le
    linarith
  have hSubQ2 : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
  have hSubQ3 : flatQ t ⊆ flatQ 3 := flatQ_subset_flatQ (by linarith)
  have hSubQ23 : flatQ 2 ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  have hPow1_k1 : (1 + I) ^ (k + 1) ≤ 2 ^ (k + 2) * I ^ M := hPow1 (k + 1) (by omega)
  let B_ζd : ℝ := C_data * I ^ M * Bd₀
  have hZetaD_3 : HolderData (flatQ 3) (fun x => ζ x * d₀ x) k β B_ζd := by
    let smulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hSmulRNorm : ∀ (a b : ℝ), ‖smulR a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
      rw [one_mul, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have hProd := hBilC smulR 1 zero_le_one hSmulRNorm (convex_flatQ t) hβ₀.le hβ₁.le
      (hCutC (isOpen_flatQ t) hst hβ₀.le hβ₁.le) (holderData_restrict (isOpen_flatQ t) hSubQ2 hd₀)
    have hBd : C_bil_c * 1 * (C_ζc * (1 + I) ^ (k + 1)) * Bd₀ ≤ B_ζd := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow1_k1 (mul_nonneg hCbc0 hCζc0)) hBd0
      calc C_bil_c * 1 * (C_ζc * (1 + I) ^ (k + 1)) * Bd₀
          = (C_bil_c * C_ζc * (1 + I) ^ (k + 1)) * Bd₀ := by ring
        _ ≤ (C_bil_c * C_ζc * (2 ^ (k + 2) * I ^ M)) * Bd₀ := h1
        _ = B_ζd := by dsimp only [B_ζd, C_data]; ring
    have hSupp : tsupport (fun x => ζ x * d₀ x) ⊆ ball (0 : Cartesian) t :=
      (tsupport_mul_subset_left (f := ζ) (g := d₀)).trans (shellCutoff_tsupport_ball hst)
    exact extend_holderData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hSubQ3 hβ₀.le
      (holderData_mono (holderData_congr (fun _ _ => by simp [smulR, ζ]) hProd) hBd) hSupp
  let B_comm : ℝ := C_gc * δ₀ * flatHolderSemi Ju β +
    C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
  have hErrDivComm_3 : HolderData (flatQ 3)
      (fun x => F.errDivOf (fun z => (fderiv ℝ ζ z).smulRight (u z)) x) k β
      (C_errD * (1 / 4 : ℝ) * B_comm) := by
    have hSmul2 := holderData_restrict (isOpen_flatQ 2) hSubQ23 hSmulU_3
    have h2 := hErrD F hBcomm_nn hSmul2
    have hBd : C_errD * (T.K_tan * lam) * B_comm ≤ C_errD * (1 / 4 : ℝ) * B_comm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtl_le hCerrD0) hBcomm_nn
    have hSupp : tsupport (fun x => F.errDivOf (fun z => (fderiv ℝ ζ z).smulRight (u z)) x) ⊆
        ball (0 : Cartesian) 2 :=
      (tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by
        dsimp [ScaledFlattening.errDivOf]
        rw [hfd, ContinuousLinearMap.zero_smulRight, ContinuousLinearMap.zero_comp]
        simp [divergenceOf]).trans (ball_subset_ball ht2.le)
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀.le
      (holderData_mono h2 hBd) hSupp
  let B_u : ℝ := C_u * (1 + δ₀ ^ β) * flatHolderSemi Ju β +
    C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u
  have hduζ_2 : HolderData (flatQ 2) (fderiv ℝ u_ζ) k β B_u :=
    holderData_fderiv_flatQ (holderData_restrict (isOpen_flatQ 2) hSubQ23 huζ_3)
  have hErrD_main_3 : HolderData (flatQ 3) (fun x => F.errDivOf (fderiv ℝ u_ζ) x) k β
      (C_errD * (T.K_tan * lam) * B_u) := by
    have h2 := hErrD F hBu_nn hduζ_2
    have hSupp : tsupport (fun x => F.errDivOf (fderiv ℝ u_ζ) x) ⊆ ball (0 : Cartesian) 2 := by
      refine ((closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
        (closedBall_subset_ball (by linarith : (s + 3 * t) / 4 < t))).trans (ball_subset_ball ht2.le)
      by_contra hNot
      have hNotT : x ∉ tsupport ζ := fun h => hNot (shellCutoff_tsupport hst h)
      have hEvU : u_ζ =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hNotT).mono fun y hy => by simp [u_ζ, hy]
      have hFdU0 : fderiv ℝ u_ζ x = 0 := hEvU.fderiv_eq.trans (by simp)
      apply hx
      dsimp [ScaledFlattening.errDivOf]
      rw [hFdU0, ContinuousLinearMap.zero_comp]
      simp [divergenceOf]
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀.le
      h2 hSupp
  have hTot := Lemma05CurvedFlattening.holderData_add
    (Lemma05CurvedFlattening.holderData_sub
      (Lemma05CurvedFlattening.holderData_add hZetaD_3 hFdU_3) hErrDivComm_3)
    hErrD_main_3
  have hCommTerm : C_comm_D * B_comm ≤
      C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_comm_D * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
    have h2 : B_comm ≤ C_gc * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
      dsimp only [B_comm]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hDeltaLeBeta hCgc0) (le_add_of_nonneg_right hSemiP0)
          hSemiU0 (mul_nonneg hCgc0 hδB0))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL2P0)
          (mul_nonneg (mul_nonneg hClgc0 hδInvk4_0) hIM0))
    calc C_comm_D * B_comm
        ≤ C_comm_D * (C_gc * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) :=
          mul_le_mul_of_nonneg_left h2 hCcomm0
      _ = C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_comm_D * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
          dsimp only [C_δ]; ring
  have hMainD : C_errD * (T.K_tan * lam) * B_u ≤
      C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        (C_errD / 4 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
    have hT1 : (C_errD * C_u * (1 + δ₀ ^ β)) * (T.K_tan * lam) * flatHolderSemi Ju β ≤
        C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) := by
      have h2Cu : C_errD * C_u * (1 + δ₀ ^ β) ≤ C_err := by
        calc C_errD * C_u * (1 + δ₀ ^ β) ≤ C_errD * C_u * 2 :=
              mul_le_mul_of_nonneg_left hOnePlusDelta (mul_nonneg hCerrD0 hCu0)
          _ = C_err := by dsimp only [C_err]; ring
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2Cu hKtl_0)
        (le_add_of_nonneg_right hSemiP0) hSemiU0 (mul_nonneg hCerr0 hKtl_0)
    have hT2 : C_errD * (T.K_tan * lam) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u ≤
        (C_errD / 4 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := by
      have h1 : C_errD * (T.K_tan * lam) * C_lu ≤ C_errD / 4 * C_lu := by
        calc C_errD * (T.K_tan * lam) * C_lu
            ≤ C_errD * (1 / 4 : ℝ) * C_lu :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtl_le hCerrD0) hClu0
          _ = C_errD / 4 * C_lu := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hδInvk4_0) hIM0)
        (le_add_of_nonneg_right hL2P0) hL2U0
        (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hCerrD0 (by norm_num)) hClu0) hδInvk4_0) hIM0)
    calc C_errD * (T.K_tan * lam) * B_u
        = (C_errD * C_u * (1 + δ₀ ^ β)) * (T.K_tan * lam) * flatHolderSemi Ju β +
            C_errD * (T.K_tan * lam) * C_lu * (δ₀⁻¹) ^ (k + 4) * I ^ M * l2Norm (flatQ t) u := by
          dsimp only [B_u]; ring
      _ ≤ C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            (C_errD / 4 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
              (l2Norm (flatQ t) u + l2Norm (flatQ t) p) := add_le_add hT1 hT2
  have hBd :
      ((B_ζd + B_comm) + C_errD * (1 / 4 : ℝ) * B_comm) +
        C_errD * (T.K_tan * lam) * B_u ≤ B_D := by
    calc ((B_ζd + B_comm) + C_errD * (1 / 4 : ℝ) * B_comm) + C_errD * (T.K_tan * lam) * B_u
        = C_comm_D * B_comm + B_ζd + C_errD * (T.K_tan * lam) * B_u := by
          dsimp only [C_comm_D]; ring
      _ ≤ (C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_comm_D * C_lgc * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) +
            B_ζd +
            (C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
              (C_errD / 4 * C_lu) * (δ₀⁻¹) ^ (k + 4) * I ^ M *
                (l2Norm (flatQ t) u + l2Norm (flatQ t) p)) :=
          add_le_add (add_le_add hCommTerm le_rfl) hMainD
      _ = B_D := by dsimp only [B_D, B_ζd, C_l]; ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hTot hBd)

private lemma flat_Φd_b_cut_holder {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_δ C_err C_l C_data : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_err ∧ 0 ≤ C_l ∧ 0 ≤ C_data ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2)
        {s t δ₀ Bu₀ Bp₀ BΦ₀ Bd₀ Bb₀ : ℝ},
        1 ≤ s → s < t → t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 →
        0 ≤ BΦ₀ → 0 ≤ Bd₀ → 0 ≤ Bb₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {Φ₀ : Cartesian → Tensor} {d₀ : Cartesian → ℝ} {b₀ : Cartesian → Cartesian}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ t)) → MemLp p 2 (volume.restrict (flatQ t)) →
        HolderData (flatQ 2) Φ₀ k β BΦ₀ →
        HolderData (flatQ 2) d₀ k β Bd₀ →
        HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) k β Bb₀ →
        let ζ := shellCutoff s t
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
        let p_ζ : Cartesian → ℝ := fun x => ζ x • p x
        let Φ_eff : Cartesian → Tensor := fun x =>
          (ζ x • Φ₀ x - (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x)) -
            F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x) +
            F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x
        let d_eff : Cartesian → ℝ := fun x =>
          (ζ x * d₀ x + fderiv ℝ ζ x (u x) -
            F.errDivOf (fun z => (fderiv ℝ ζ z).smulRight (u z)) x) +
            F.errDivOf (fderiv ℝ u_ζ) x
        let b_cut : Transverse → Cartesian := fun z' => ζ (toHalfSpace z' 0) • b₀ (toHalfSpace z' 0)
        let B_main :=
          C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
            C_data * I ^ M * (BΦ₀ + Bd₀ + Bb₀)
        0 ≤ B_main ∧
          HolderData (flatQ 3) Φ_eff k β B_main ∧
          HolderData (flatQ 3) d_eff k β B_main ∧
          HolderData (ball (0 : Transverse) 3) b_cut k β B_main := by
  obtain ⟨C_db, hCdb0, hBcut⟩ := flat_bcut_holder hβ₀ hβ₁ k
  obtain ⟨C_δS, C_errS, C_lS, C_dS, hCδS0, hCerrS0, hClS0, hCdS0, hPhi⟩ :=
    flat_Φeff_holder hη hβ₀ hβ₁ k
  obtain ⟨C_δD, C_errD, C_lD, C_dD, hCδD0, hCerrD0, hClD0, hCdD0, hDeff⟩ :=
    flat_deff_holder hβ₀ hβ₁ k
  let C_δ := max C_δS C_δD
  let C_err := max C_errS C_errD
  let C_l := max C_lS C_lD
  let C_data := max (max C_dS C_dD) C_db
  have hCδ0 : 0 ≤ C_δ := le_max_of_le_left hCδS0
  have hCerr0 : 0 ≤ C_err := le_max_of_le_left hCerrS0
  have hCl0 : 0 ≤ C_l := le_max_of_le_left hClS0
  have hCd0 : 0 ≤ C_data := le_max_of_le_right hCdb0
  refine ⟨C_δ, C_err, C_l, C_data, hCδ0, hCerr0, hCl0, hCd0, ?_⟩
  intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ BΦ₀ Bd₀ Bb₀
    hs1 hst ht2 hts hδ₀_pos hδ₀_le hBΦ0 hBd0 hBb0 u p Φ₀ d₀ b₀ Ju Jp hJu hJp huL2 hpL2 hΦ₀ hd₀ hb₀
    ζ I M u_ζ p_ζ Φ_eff d_eff b_cut B_main
  have hIGe1 : 1 ≤ I := (one_le_inv₀ (sub_pos.mpr hst)).mpr hts
  have hIM0 : 0 ≤ I ^ M := pow_nonneg (zero_le_one.trans hIGe1) _
  have hδInv0 : 0 ≤ (δ₀⁻¹) ^ (k + 4) := pow_nonneg (inv_nonneg.mpr hδ₀_pos.le) _
  have hδB0 : 0 ≤ δ₀ ^ β := Real.rpow_nonneg hδ₀_pos.le _
  have hSemiTot0 : 0 ≤ flatHolderSemi Ju β + flatHolderSemi Jp β :=
    add_nonneg (flatHolderSemi_nonneg Ju hJu) (flatHolderSemi_nonneg Jp hJp)
  have hL2Tot0 : 0 ≤ l2Norm (flatQ t) u + l2Norm (flatQ t) p :=
    add_nonneg (by dsimp [l2Norm]; positivity) (by dsimp [l2Norm]; positivity)
  have hKtl0 : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hT1_nn : 0 ≤ C_δ * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) :=
    mul_nonneg (mul_nonneg hCδ0 hδB0) hSemiTot0
  have hT2_nn : 0 ≤ C_err * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) :=
    mul_nonneg (mul_nonneg hCerr0 hKtl0) hSemiTot0
  have hT3_nn : 0 ≤ C_l * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCl0 hδInv0) hIM0) hL2Tot0
  have hT4_nn : 0 ≤ C_data * I ^ M * (BΦ₀ + Bd₀ + Bb₀) :=
    mul_nonneg (mul_nonneg hCd0 hIM0) (add_nonneg (add_nonneg hBΦ0 hBd0) hBb0)
  have hBmain_nn : 0 ≤ B_main := by
    dsimp only [B_main]; exact add_nonneg (add_nonneg (add_nonneg hT1_nn hT2_nn) hT3_nn) hT4_nn
  have hS := hPhi F hs1 hst ht2 hts hδ₀_pos hδ₀_le hBΦ0 Ju Jp hJu hJp huL2 hpL2 hΦ₀
  have hD := hDeff F hs1 hst ht2 hts hδ₀_pos hδ₀_le hBd0 Ju Jp hJu hJp huL2 hpL2 hd₀
  have hB := hBcut hs1 hst ht2 hts hBb0 hb₀
  have hS_le :
      C_δS * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_errS * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_lS * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
        C_dS * I ^ M * BΦ₀ ≤ B_main := by
    have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_δS C_δD) hδB0) hSemiTot0
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_errS C_errD) hKtl0) hSemiTot0
    have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_lS C_lD) hδInv0) hIM0) hL2Tot0
    have a4 := mul_le_mul (mul_le_mul_of_nonneg_right
      ((le_max_left C_dS C_dD).trans (le_max_left _ _)) hIM0) (by linarith : BΦ₀ ≤ BΦ₀ + Bd₀ + Bb₀)
      hBΦ0 (mul_nonneg hCd0 hIM0)
    dsimp only [B_main]
    exact add_le_add (add_le_add (add_le_add a1 a2) a3) a4
  have hD_le :
      C_δD * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_errD * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
        C_lD * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
        C_dD * I ^ M * Bd₀ ≤ B_main := by
    have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_δS C_δD) hδB0) hSemiTot0
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_errS C_errD) hKtl0) hSemiTot0
    have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_lS C_lD) hδInv0) hIM0) hL2Tot0
    have a4 := mul_le_mul (mul_le_mul_of_nonneg_right
      ((le_max_right C_dS C_dD).trans (le_max_left _ _)) hIM0) (by linarith : Bd₀ ≤ BΦ₀ + Bd₀ + Bb₀)
      hBd0 (mul_nonneg hCd0 hIM0)
    dsimp only [B_main]
    exact add_le_add (add_le_add (add_le_add a1 a2) a3) a4
  have hB_le : C_db * I ^ M * Bb₀ ≤ B_main := by
    have a4 := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ C_db) hIM0)
      (by linarith : Bb₀ ≤ BΦ₀ + Bd₀ + Bb₀) hBb0 (mul_nonneg hCd0 hIM0)
    dsimp only [B_main]
    exact a4.trans (le_add_of_nonneg_of_le (add_nonneg (add_nonneg hT1_nn hT2_nn) hT3_nn) le_rfl)
  exact ⟨hBmain_nn, holderData_mono hS hS_le, holderData_mono hD hD_le, holderData_mono hB hB_le⟩

private lemma flat_apriori_step_arith
    {C_h C_δf C_lf C_ff C_δm C_errm C_lm C_datam δB δInv iPow semi l2t l2_2 bf bPhi bd bb ktl : ℝ}
    (hCh0 : 0 ≤ C_h) (hClf0 : 0 ≤ C_lf) (hCff0 : 0 ≤ C_ff)
    (hClm0 : 0 ≤ C_lm) (hCdm0 : 0 ≤ C_datam)
    (hδPowGe1 : 1 ≤ δInv) (hiPow0 : 0 ≤ iPow)
    (hL2Le : l2t ≤ l2_2) (hl2t0 : 0 ≤ l2t)
    (hbf0 : 0 ≤ bf) (hbPhi0 : 0 ≤ bPhi) (hbd0 : 0 ≤ bd) (hbb0 : 0 ≤ bb) :
    2 * (C_h * ((C_δf * δB * semi + C_lf * δInv * iPow * l2t + C_ff * iPow * (bf + bPhi)) +
        3 * (C_δm * δB * semi + C_errm * ktl * semi + C_lm * δInv * iPow * l2t +
          C_datam * iPow * (bPhi + bd + bb)))) ≤
      (2 * C_h * (C_δf + 3 * C_δm) * δB + 2 * C_h * (3 * C_errm) * ktl) * semi +
        (2 * C_h * ((C_lf + 3 * C_lm) + (C_ff + 3 * C_datam))) * δInv * iPow *
          (bf + bPhi + bd + bb + l2_2) := by
  have hδInv0 : 0 ≤ δInv := zero_le_one.trans hδPowGe1
  have hRHS0 : 0 ≤ bf + bPhi + bd + bb + l2_2 := by linarith
  have h1 : l2t ≤ bf + bPhi + bd + bb + l2_2 := by linarith
  have h2 : bf + bPhi ≤ δInv * (bf + bPhi + bd + bb + l2_2) :=
    calc bf + bPhi = 1 * (bf + bPhi) := (one_mul _).symm
      _ ≤ δInv * (bf + bPhi + bd + bb + l2_2) :=
        mul_le_mul hδPowGe1 (by linarith) (by linarith) hδInv0
  have h3 : bPhi + bd + bb ≤ δInv * (bf + bPhi + bd + bb + l2_2) :=
    calc bPhi + bd + bb = 1 * (bPhi + bd + bb) := (one_mul _).symm
      _ ≤ δInv * (bf + bPhi + bd + bb + l2_2) :=
        mul_le_mul hδPowGe1 (by linarith) (by linarith) hδInv0
  have hT1 : (2 * C_h * (C_lf + 3 * C_lm)) * δInv * iPow * l2t ≤
      (2 * C_h * (C_lf + 3 * C_lm)) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hT2 : (2 * C_h * C_ff) * iPow * (bf + bPhi) ≤
      (2 * C_h * C_ff) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) := by
    calc (2 * C_h * C_ff) * iPow * (bf + bPhi)
        = (2 * C_h * C_ff) * iPow * (bf + bPhi) := rfl
      _ ≤ (2 * C_h * C_ff) * iPow * (δInv * (bf + bPhi + bd + bb + l2_2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * C_h * C_ff) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) := by ring
  have hT3 : (2 * C_h * (3 * C_datam)) * iPow * (bPhi + bd + bb) ≤
      (2 * C_h * (3 * C_datam)) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) := by
    calc (2 * C_h * (3 * C_datam)) * iPow * (bPhi + bd + bb)
        ≤ (2 * C_h * (3 * C_datam)) * iPow * (δInv * (bf + bPhi + bd + bb + l2_2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * C_h * (3 * C_datam)) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) := by ring
  calc 2 * (C_h * ((C_δf * δB * semi + C_lf * δInv * iPow * l2t + C_ff * iPow * (bf + bPhi)) +
          3 * (C_δm * δB * semi + C_errm * ktl * semi + C_lm * δInv * iPow * l2t +
            C_datam * iPow * (bPhi + bd + bb))))
      = (2 * C_h * (C_δf + 3 * C_δm) * δB + 2 * C_h * (3 * C_errm) * ktl) * semi +
          ((2 * C_h * (C_lf + 3 * C_lm)) * δInv * iPow * l2t +
            (2 * C_h * C_ff) * iPow * (bf + bPhi) +
            (2 * C_h * (3 * C_datam)) * iPow * (bPhi + bd + bb)) := by ring
    _ ≤ (2 * C_h * (C_δf + 3 * C_δm) * δB + 2 * C_h * (3 * C_errm) * ktl) * semi +
          ((2 * C_h * (C_lf + 3 * C_lm)) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) +
            (2 * C_h * C_ff) * δInv * iPow * (bf + bPhi + bd + bb + l2_2) +
            (2 * C_h * (3 * C_datam)) * δInv * iPow * (bf + bPhi + bd + bb + l2_2)) :=
        add_le_add le_rfl (add_le_add (add_le_add hT1 hT2) hT3)
    _ = (2 * C_h * (C_δf + 3 * C_δm) * δB + 2 * C_h * (3 * C_errm) * ktl) * semi +
          (2 * C_h * ((C_lf + 3 * C_lm) + (C_ff + 3 * C_datam))) * δInv * iPow *
            (bf + bPhi + bd + bb + l2_2) := by ring

private lemma flat_apriori_step {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C_δ C_err C_data : ℝ, 0 ≤ C_δ ∧ 0 ≤ C_err ∧ 0 ≤ C_data ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2)
        {s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀ Bd₀ Bb₀ : ℝ},
        1 ≤ s → ∀ (hst : s < t), t < 2 → t - s ≤ 1 → 0 < δ₀ → δ₀ ≤ 1 / 16 →
        0 ≤ Bf₀ → 0 ≤ BΦ₀ → 0 ≤ Bd₀ → 0 ≤ Bb₀ →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor} {d₀ : Cartesian → ℝ}
          {b₀ : Cartesian → Cartesian}
          (Ju : ClosedPatchJets (flatQ t) u (k + 1)) (Jp : ClosedPatchJets (flatQ t) p k),
        HolderBudget Ju β Bu₀ → HolderBudget Jp β Bp₀ →
        MemLp u 2 (volume.restrict (flatQ 2)) → MemLp p 2 (volume.restrict (flatQ 2)) →
        LocalWeakSolution η (flatQ 2) (ball (0 : Cartesian) 2) flatWallPairing
          u (fderiv ℝ u) p f₀
          (fun y => Φ₀ y + F.errStressOf η p (fderiv ℝ u) Φ₀ y)
          (fun y => d₀ y + F.errDivOf (fderiv ℝ u) y) b₀ →
        ForceBound (flatQ 2) β f₀ Bf₀ k →
        HolderData (flatQ 2) Φ₀ k β BΦ₀ →
        HolderData (flatQ 2) d₀ k β Bd₀ →
        HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) k β Bb₀ →
        let I := (t - s)⁻¹
        let M := dyadicMExp k β
        flatHolderNorm (Ju.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) β +
          flatHolderNorm (Jp.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) β ≤
            (C_δ * δ₀ ^ β + C_err * (T.K_tan * lam)) *
              (flatHolderSemi Ju β + flatHolderSemi Jp β) +
            C_data * (δ₀⁻¹) ^ (k + 4) * I ^ M *
              (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p) := by
  obtain ⟨C_h, _C_e, hCh0, _hCe0, hSchauder⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ k zero_lt_two (by norm_num : (2 : ℝ) < 3)
  obtain ⟨C_δf, C_lf, C_ff, hCδf0, hClf0, hCff0, hFcut⟩ :=
    flat_fcut_forceBound hη hβ₀ hβ₁ k
  obtain ⟨C_δm, C_errm, C_lm, C_datam, hCδm0, hCerrm0, hClm0, hCdm0, hMainCut⟩ :=
    flat_Φd_b_cut_holder hη hβ₀ hβ₁ k
  obtain ⟨_, _, _, _, hInterp⟩ := flat_lower_interp_bounds k
  obtain ⟨C_errS0, hCerrS0, hErrS0⟩ := holderData_errStressOf_flatQ 0 β 2 hβ₀.le hβ₁.le zero_lt_two
  let C_δ : ℝ := 2 * C_h * (C_δf + 3 * C_δm)
  let C_err : ℝ := 2 * C_h * (3 * C_errm)
  let C_data : ℝ := 2 * C_h * ((C_lf + 3 * C_lm) + (C_ff + 3 * C_datam))
  refine ⟨C_δ, C_err, C_data, by positivity, by positivity, by positivity, ?_⟩
  intro U c R j K χ w₀ T lam F s t δ₀ Bu₀ Bp₀ Bf₀ BΦ₀ Bd₀ Bb₀
    hs1 hst ht2 hts hδ₀_pos hδ₀_le hBf0 hBΦ0 hBd0 hBb0 u p f₀ Φ₀ d₀ b₀ Ju Jp hJu hJp
    huL2_2 hpL2_2 hSol hf₀ hΦ₀ hd₀ hb₀ I M
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < s := by linarith
  have hu_cd : ContDiffOn ℝ 1 u (flatQ t) := Ju.contDiffOn.of_le (by simp)
  have hp_cont : ContinuousOn p (flatQ t) := Jp.contDiffOn.continuousOn
  have huL2 : MemLp u 2 (volume.restrict (flatQ t)) :=
    memLp_of_holderData_flatQ ⟨Ju, hJu⟩
  have hpL2 : MemLp p 2 (volume.restrict (flatQ t)) :=
    memLp_of_holderData_flatQ ⟨Jp, hJp⟩
  have hSubQ2 : flatQ t ⊆ flatQ 2 := flatQ_subset_flatQ ht2.le
  have hΦ_mem : MemLp (fun y => Φ₀ y + F.errStressOf η p (fderiv ℝ u) Φ₀ y) 2
      (volume.restrict (flatQ t)) := by
    have hΦ₀_t : HolderData (flatQ t) Φ₀ 0 β (4 * BΦ₀) :=
      Lemma05CurvedFlattening.holderData_ofLe_convex (convex_flatQ t) (Nat.zero_le k) hβ₀.le hβ₁.le
        (holderData_restrict (isOpen_flatQ t) hSubQ2 hΦ₀)
    have hp_t : HolderData (flatQ t) p 0 β (4 * Bp₀) :=
      Lemma05CurvedFlattening.holderData_ofLe_convex (convex_flatQ t) (Nat.zero_le k) hβ₀.le hβ₁.le
        ⟨Jp, hJp⟩
    have hdu_t : HolderData (flatQ t) (fderiv ℝ u) 0 β (4 * Bu₀) :=
      holderData_fderiv_flatQ
        (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_flatQ t) (by omega : 1 ≤ k + 1)
          hβ₀.le hβ₁.le ⟨Ju, hJu⟩)
    have hBu₀0 : 0 ≤ Bu₀ := holderBudget_nonneg hJu
    have hBp₀0 : 0 ≤ Bp₀ := holderBudget_nonneg hJp
    have hErr0 := hErrS0 F (Nat.zero_le k) ht_pos ht2.le hη.le
      (mul_nonneg (by norm_num) hBp₀0) (mul_nonneg (by norm_num) hBu₀0)
      (mul_nonneg (by norm_num) hBΦ0) hp_t hdu_t hΦ₀_t
    exact memLp_fun_add (memLp_of_holderData_flatQ hΦ₀_t) (memLp_of_holderData_flatQ hErr0)
  have hf_int : IntegrableOn f₀ (flatQ t) :=
    (forceBound_integrableOn_flatQ zero_lt_two hf₀).mono_set hSubQ2
  obtain ⟨hBuLo_nn, hBdu0_nn, hBp0_nn, _, hu_pt, hdu_pt, hp_pt, _⟩ :=
    hInterp hβ₀ hβ₁ hs1 hst ht2 hts hδ₀_pos hδ₀_le Ju Jp hJu hJp huL2 hpL2
  have hCutoff := flatCutoff_stokes_halfSpace hs_pos hst ht2.le hSol hu_cd hp_cont hΦ_mem hf_int
    hu_pt hdu_pt hp_pt
  rcases hCutoff with ⟨huζ_cont, hpζ_cont, huζ_wd, huζ_loc, huζ_6, hduζ_2, hpζ_2,
    hf_supp, hΦ_supp, hd_supp, hb_supp, hDiv_ζ, hMom_ζ⟩
  obtain ⟨hBfcut_nn, hFcut_3⟩ :=
    hFcut F hs1 hst ht2 hts hδ₀_pos hδ₀_le hBf0 hBΦ0 Ju Jp hJu hJp huL2 hpL2 hf₀ hΦ₀
  obtain ⟨hBmain_nn, hΦeff_3, hDeff_3, hBcut_3⟩ :=
    hMainCut F hs1 hst ht2 hts hδ₀_pos hδ₀_le hBΦ0 hBd0 hBb0 Ju Jp hJu hJp huL2 hpL2 hΦ₀ hd₀ hb₀
  let ζ := shellCutoff s t
  let u_ζ : Cartesian → Cartesian := fun x => ζ x • u x
  let p_ζ : Cartesian → ℝ := fun x => ζ x • p x
  let f_cut : Cartesian → Cartesian := fun x =>
    ζ x • f₀ x - (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
      F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x))
  let Φ_cut : Cartesian → Tensor := fun x =>
    ζ x • (Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x) -
      (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x))
  let d_cut : Cartesian → ℝ := fun x =>
    ζ x * (d₀ x + F.errDivOf (fderiv ℝ u) x) + fderiv ℝ ζ x (u x)
  let Φ_eff : Cartesian → Tensor := fun x =>
    (ζ x • Φ₀ x - (2 * η) • strain ((fderiv ℝ ζ x).smulRight (u x)) -
      F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x) +
      F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x
  let d_eff : Cartesian → ℝ := fun x =>
    (ζ x * d₀ x + fderiv ℝ ζ x (u x) -
      F.errDivOf (fun z => (fderiv ℝ ζ z).smulRight (u z)) x) +
      F.errDivOf (fderiv ℝ u_ζ) x
  let b_cut : Transverse → Cartesian := fun z' => ζ (toHalfSpace z' 0) • b₀ (toHalfSpace z' 0)
  have hΦ_eq_eff : ∀ x ∈ halfSpace, Φ_cut x = Φ_eff x := fun x hx => by
    by_cases hxT : x ∈ flatQ t
    · have hFd : fderiv ℝ u_ζ x = ζ x • fderiv ℝ u x + (fderiv ℝ ζ x).smulRight (u x) :=
        fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hxT
      have hSplit := errStressOf_cutoff_split F η ζ p (fderiv ℝ u)
        (fun z => (fderiv ℝ ζ z).smulRight (u z)) Φ₀ x
      have hSub : F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x -
          F.errStressOf η 0 (fun z => (fderiv ℝ ζ z).smulRight (u z)) 0 x =
          ζ x • F.errStressOf η p (fderiv ℝ u) Φ₀ x := by
        have hpEq : (fun z => ζ z * p z) = p_ζ := rfl
        have hduEq : fderiv ℝ u_ζ x =
            (fun z => ζ z • fderiv ℝ u z + (fderiv ℝ ζ z).smulRight (u z)) x := hFd
        dsimp only [Φ_eff] at *
        have hSame : F.errStressOf η p_ζ (fderiv ℝ u_ζ) (fun z => ζ z • Φ₀ z) x =
            F.errStressOf η (fun z => ζ z * p z)
              (fun z => ζ z • fderiv ℝ u z + (fderiv ℝ ζ z).smulRight (u z))
              (fun z => ζ z • Φ₀ z) x := by
          dsimp only [ScaledFlattening.errStressOf, p_ζ]
          rw [hFd]; simp [smul_eq_mul]
        rw [hSame, hSplit]
        abel
      dsimp only [Φ_cut, Φ_eff]
      rw [smul_add, ← hSub]
      abel
    · have hxNotB : x ∉ ball (0 : Cartesian) t :=
        fun hb => hxT (by rw [flatQ_eq_halfSpace_inter]; exact ⟨hx, hb⟩)
      have hxNotSupp : x ∉ tsupport ζ := fun h => hxNotB (shellCutoff_tsupport_ball hst h)
      have hEvZ : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNotSupp
      have hZ0 : ζ x = 0 := hEvZ.eq_of_nhds
      have hFdZ0 : fderiv ℝ ζ x = 0 := hEvZ.fderiv_eq.trans (by simp)
      have hFdU0 : fderiv ℝ u_ζ x = 0 := fderiv_cutoff_smul_eq_zero_of_not_ball hst hxNotB
      dsimp only [Φ_cut, Φ_eff, ScaledFlattening.errStressOf, p_ζ]
      rw [hZ0, hFdZ0, hFdU0]
      ext v i
      simp [stress, strain]
  have hd_eq_eff : ∀ x ∈ halfSpace, d_cut x = d_eff x := fun x hx => by
    by_cases hxT : x ∈ flatQ t
    · have hFd : fderiv ℝ u_ζ x = ζ x • fderiv ℝ u x + (fderiv ℝ ζ x).smulRight (u x) :=
        fderiv_cutoff_smul_eq_on_flatQ hst hu_cd hxT
      have hSplit := errDivOf_cutoff_split F ζ (fderiv ℝ u)
        (fun z => (fderiv ℝ ζ z).smulRight (u z)) x
      have hSame : F.errDivOf (fderiv ℝ u_ζ) x =
          F.errDivOf (fun z => ζ z • fderiv ℝ u z + (fderiv ℝ ζ z).smulRight (u z)) x := by
        dsimp only [ScaledFlattening.errDivOf]
        rw [hFd]
      dsimp only [d_cut, d_eff]
      rw [hSame, hSplit]
      ring
    · have hxNotB : x ∉ ball (0 : Cartesian) t :=
        fun hb => hxT (by rw [flatQ_eq_halfSpace_inter]; exact ⟨hx, hb⟩)
      have hxNotSupp : x ∉ tsupport ζ := fun h => hxNotB (shellCutoff_tsupport_ball hst h)
      have hEvZ : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNotSupp
      have hZ0 : ζ x = 0 := hEvZ.eq_of_nhds
      have hFdZ0 : fderiv ℝ ζ x = 0 := hEvZ.fderiv_eq.trans (by simp)
      have hFdU0 : fderiv ℝ u_ζ x = 0 := fderiv_cutoff_smul_eq_zero_of_not_ball hst hxNotB
      dsimp only [d_cut, d_eff, ScaledFlattening.errDivOf]
      rw [hZ0, hFdZ0, hFdU0]
      simp [divergenceOf]
  have hf_supp2 : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f_cut x = 0 := fun x hx hx2 => by
    simpa only [f_cut, ζ, add_assoc] using hf_supp x hx (ht2.le.trans hx2)
  have hΦeff_supp2 : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ_eff x = 0 := fun x hx hx2 => by
    rw [← hΦ_eq_eff x hx]
    exact hΦ_supp x hx (ht2.le.trans hx2)
  have hdeff_supp2 : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d_eff x = 0 := fun x hx hx2 => by
    rw [← hd_eq_eff x hx]
    exact hd_supp x hx (ht2.le.trans hx2)
  have hb_supp2 : ∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b_cut z' = 0 := fun z' hz2 =>
    hb_supp z' (ht2.le.trans hz2)
  rw [flatQ_eq_halfSpace_inter (r := 3)] at hFcut_3 hΦeff_3 hDeff_3
  obtain ⟨u_sol, p_sol, hu_cd_sol, hp_cd_sol, hu_cl_sol, hp_cl_sol,
      hu_hold_sol, hp_hold_sol, hu_eLp6_sol, hdu_eLp2_sol, hp_eLp2_sol, hDiv_sol, hMom_sol⟩ :=
    hSchauder hBfcut_nn hBmain_nn hBmain_nn hBmain_nn
      hf_supp2 hΦeff_supp2 hdeff_supp2 hb_supp2
      hFcut_3 hΦeff_3 hDeff_3 hBcut_3
  have hu_sol_cont : ContinuousOn u_sol halfSpace := hu_cd_sol.continuousOn
  have hp_sol_cont : ContinuousOn p_sol halfSpace := hp_cd_sol.continuousOn
  have hu_sol_wd : WeakDerivative volume halfSpace u_sol (fderiv ℝ u_sol) :=
    weakDerivative_of_contDiffOn_halfSpace (hu_cd_sol.of_le (by simp))
  have hDiv_eq : ∀ᵐ x ∂volume.restrict halfSpace,
      divergenceOf (fderiv ℝ u_ζ x) = divergenceOf (fderiv ℝ u_sol x) := by
    filter_upwards [hDiv_ζ, ae_restrict_mem isOpen_halfSpace.measurableSet] with x hxζ hxHS
    rw [hxζ]
    change d_cut x = divergenceOf (fderiv ℝ u_sol x)
    rw [hd_eq_eff x hxHS, hDiv_sol x hxHS]
  have hdu_mem_sol : MemLp (fderiv ℝ u_sol) 2 (volume.restrict halfSpace) := by
    refine ⟨(hu_cd_sol.continuousOn_fderiv_of_isOpen isOpen_halfSpace (by simp)).aestronglyMeasurable
      isOpen_halfSpace.measurableSet, ?_⟩
    exact hdu_eLp2_sol.trans_lt ENNReal.ofReal_lt_top
  have hp_mem_sol : MemLp p_sol 2 (volume.restrict halfSpace) :=
    ⟨hp_sol_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet,
      hp_eLp2_sol.trans_lt ENNReal.ofReal_lt_top⟩
  have hu_mem6_sol : MemLp u_sol 6 (volume.restrict halfSpace) :=
    ⟨hu_sol_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet,
      hu_eLp6_sol.trans_lt ENNReal.ofReal_lt_top⟩
  have hLoc_sol : ∀ R_loc : ℝ, 0 < R_loc →
      MemLp u_sol 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R_loc)) := fun R_loc _ => by
    have : IsFiniteMeasure (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R_loc)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
    exact (hu_mem6_sol.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono_exponent
      (by norm_num)
  have hFar_sol : ∃ r₂ : ℝ, 0 < r₂ ∧
      MemLp u_sol 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₂)) :=
    ⟨1, zero_lt_one, hu_mem6_sol.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)⟩
  have hFar_ζ : ∃ r₁ : ℝ, 0 < r₁ ∧
      MemLp u_ζ 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₁)) :=
    ⟨1, zero_lt_one, huζ_6.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)⟩
  have hPhiEff_mem : MemLp Φ_eff 2 (volume.restrict halfSpace) :=
    memLp_halfSpace_of_holderData_flatQ3 hΦeff_3 hΦeff_supp2
  have hMom_eq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x)) (fderiv ℝ ψ x) =
        ∫ x in halfSpace, frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x)) (fderiv ℝ ψ x) := by
    intro ψ hψ_cd hψ_supp
    have hDψ_mem : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
      ((hψ_cd.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport
        (hψ_supp.fderiv ℝ)).restrict halfSpace
    have hI_Sζ := integrable_frobeniusPairing_flatQ (memLp_stress_halfSpace (η := η) hpζ_2 hduζ_2) hDψ_mem
    have hI_Ssol := integrable_frobeniusPairing_flatQ
      (memLp_stress_halfSpace (η := η) hp_mem_sol hdu_mem_sol) hDψ_mem
    have hI_Φ := integrable_frobeniusPairing_flatQ hPhiEff_mem hDψ_mem
    have hLinζ : (∫ x in halfSpace,
          frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x) (fderiv ℝ ψ x)) =
        (∫ x in halfSpace, frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x)) (fderiv ℝ ψ x)) +
          ∫ x in halfSpace, frobeniusPairing (Φ_eff x) (fderiv ℝ ψ x) := by
      have hEq1 : Set.EqOn
          (fun x => frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x) (fderiv ℝ ψ x))
          (fun x => frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x)) (fderiv ℝ ψ x) +
            frobeniusPairing (Φ_eff x) (fderiv ℝ ψ x)) halfSpace := fun x hx => by
        dsimp only
        rw [hΦ_eq_eff x hx]
        dsimp [frobeniusPairing]
        simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
      rw [setIntegral_congr_fun isOpen_halfSpace.measurableSet hEq1, integral_add hI_Sζ hI_Φ]
    have hLinSol : (∫ x in halfSpace,
          frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x) + Φ_eff x) (fderiv ℝ ψ x)) =
        (∫ x in halfSpace, frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x)) (fderiv ℝ ψ x)) +
          ∫ x in halfSpace, frobeniusPairing (Φ_eff x) (fderiv ℝ ψ x) := by
      have hEq1 : (fun x => frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x) + Φ_eff x) (fderiv ℝ ψ x)) =
          (fun x => frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x)) (fderiv ℝ ψ x) +
            frobeniusPairing (Φ_eff x) (fderiv ℝ ψ x)) := by
        ext x
        dsimp [frobeniusPairing]
        simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
      rw [hEq1, integral_add hI_Ssol hI_Φ]
    have h1 := hMom_ζ ψ hψ_cd hψ_supp
    have h2 := hMom_sol ψ hψ_cd hψ_supp
    change (∫ x in halfSpace,
        frobeniusPairing (stress η (p_ζ x) (fderiv ℝ u_ζ x) + Φ_cut x) (fderiv ℝ ψ x)) = _ at h1
    change (∫ x in halfSpace,
        frobeniusPairing (stress η (p_sol x) (fderiv ℝ u_sol x) + Φ_eff x) (fderiv ℝ ψ x)) = _ at h2
    have hRhsEq :
        (∫ x in halfSpace, ⟪(fun x => shellCutoff s t x • f₀ x -
            (stress η (p x) (fderiv ℝ u x) + (Φ₀ x + F.errStressOf η p (fderiv ℝ u) Φ₀ x))
              (gradVecCLM (fderiv ℝ (shellCutoff s t) x))) x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪(fun z' => shellCutoff s t (toHalfSpace z' 0) •
            b₀ (toHalfSpace z' 0)) z', ψ (toHalfSpace z' 0)⟫_ℝ =
        (∫ x in halfSpace, ⟪f_cut x, ψ x⟫_ℝ) +
          ∫ z' : Lemma05AnnularKernel.Plane, ⟪b_cut z', ψ (toHalfSpace z' 0)⟫_ℝ := by
      simp only [f_cut, b_cut, ζ, add_assoc]
    have hEqLhs := h1.trans (hRhsEq.trans h2.symm)
    rw [hLinζ, hLinSol] at hEqLhs
    exact add_right_cancel hEqLhs
  obtain ⟨hu_eq, hp_eq⟩ := halfSpace_energy_uniqueness_continuous hη huζ_cont hu_sol_cont hpζ_cont
    hp_sol_cont huζ_wd hu_sol_wd hDiv_eq hMom_eq hduζ_2 hdu_mem_sol hpζ_2 hp_mem_sol
    huζ_loc hLoc_sol hFar_ζ hFar_sol
  let B_fcut_val := C_δf * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
    C_lf * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
    C_ff * I ^ M * (Bf₀ + BΦ₀)
  let B_main_val := C_δm * δ₀ ^ β * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
    C_errm * (T.K_tan * lam) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
    C_lm * (δ₀⁻¹) ^ (k + 4) * I ^ M * (l2Norm (flatQ t) u + l2Norm (flatQ t) p) +
    C_datam * I ^ M * (BΦ₀ + Bd₀ + Bb₀)
  have hu_hold_s : HolderData (flatQ s) u (k + 1) β (C_h * (B_fcut_val + 3 * B_main_val)) := by
    have hSolS : HolderData (flatQ s) u_sol (k + 1) β
        (C_h * (B_fcut_val + B_main_val + B_main_val + B_main_val)) := by
      simpa only [flatQ_eq_halfSpace_inter (r := s)] using hu_hold_sol s hs_pos
    have hEqS : Set.EqOn u_sol u (flatQ s) := fun x hx => by
      rw [← hu_eq x hx.1, shellCutoff_eq_one hst (ball_subset_closedBall hx.2), one_smul]
    have h1 := holderData_congr hEqS hSolS
    exact holderData_mono h1 (mul_le_mul_of_nonneg_left (le_of_eq (by ring)) hCh0)
  have hp_hold_s : HolderData (flatQ s) p k β (C_h * (B_fcut_val + 3 * B_main_val)) := by
    have hSolS : HolderData (flatQ s) p_sol k β
        (C_h * (B_fcut_val + B_main_val + B_main_val + B_main_val)) := by
      simpa only [flatQ_eq_halfSpace_inter (r := s)] using hp_hold_sol s hs_pos
    have hEqS : Set.EqOn p_sol p (flatQ s) := fun x hx => by
      rw [← hp_eq x hx.1, shellCutoff_eq_one hst (ball_subset_closedBall hx.2), smul_eq_mul, one_mul]
    have h1 := holderData_congr hEqS hSolS
    exact holderData_mono h1 (mul_le_mul_of_nonneg_left (le_of_eq (by ring)) hCh0)
  have huNorm_le := flatHolderNorm_le_of_holderData
    (Ju.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) hu_hold_s
  have hpNorm_le := flatHolderNorm_le_of_holderData
    (Jp.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) hp_hold_s
  have hL2u_mono : l2Norm (flatQ t) u ≤ l2Norm (flatQ 2) u := l2Norm_flatQ_mono ht2.le huL2_2
  have hL2p_mono : l2Norm (flatQ t) p ≤ l2Norm (flatQ 2) p := l2Norm_flatQ_mono ht2.le hpL2_2
  have hGapPos : 0 < t - s := sub_pos.mpr hst
  have hIGe1 : 1 ≤ I := (one_le_inv₀ hGapPos).mpr hts
  have hδInvGe1 : 1 ≤ δ₀⁻¹ := (one_le_inv₀ hδ₀_pos).mpr (by linarith)
  have hδPowGe1 : 1 ≤ (δ₀⁻¹) ^ (k + 4) := one_le_pow₀ hδInvGe1
  have hl2t0 : 0 ≤ l2Norm (flatQ t) u + l2Norm (flatQ t) p :=
    add_nonneg (by dsimp [l2Norm]; positivity) (by dsimp [l2Norm]; positivity)
  have hArith := flat_apriori_step_arith (C_δf := C_δf) (C_δm := C_δm) (C_errm := C_errm)
    (δB := δ₀ ^ β) (iPow := I ^ M) (semi := flatHolderSemi Ju β + flatHolderSemi Jp β)
    (ktl := T.K_tan * lam) hCh0 hClf0 hCff0 hClm0 hCdm0 hδPowGe1
    (pow_nonneg (zero_le_one.trans hIGe1) M) (add_le_add hL2u_mono hL2p_mono) hl2t0
    hBf0 hBΦ0 hBd0 hBb0
  calc flatHolderNorm (Ju.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) β +
        flatHolderNorm (Jp.restrict (isOpen_flatQ s) (flatQ_subset_flatQ hst.le)) β
      ≤ 2 * (C_h * (B_fcut_val + 3 * B_main_val)) :=
        (add_le_add huNorm_le hpNorm_le).trans_eq (by ring)
    _ ≤ (C_δ * δ₀ ^ β + C_err * (T.K_tan * lam)) * (flatHolderSemi Ju β + flatHolderSemi Jp β) +
          C_data * (δ₀⁻¹) ^ (k + 4) * I ^ M *
            (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p) := by
        dsimp only [B_fcut_val, B_main_val, C_δ, C_err, C_data]
        simpa only [add_assoc] using hArith

private lemma flat_apriori_dyadic {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) :
    ∃ lam_max C_dyad : ℝ, 0 < lam_max ∧ lam_max ≤ 1 / 4 ∧ 0 ≤ C_dyad ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T k lam 2),
        T.K_tan * lam ≤ lam_max →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor} {d₀ : Cartesian → ℝ}
          {b₀ : Cartesian → Cartesian} {Bf₀ BΦ₀ Bd₀ Bb₀ Bu₀ Bp₀ : ℝ},
          0 ≤ Bf₀ → 0 ≤ BΦ₀ → 0 ≤ Bd₀ → 0 ≤ Bb₀ →
          LocalWeakSolution η (flatQ 2) (ball (0 : Cartesian) 2) flatWallPairing
            u (fderiv ℝ u) p f₀
            (fun y => Φ₀ y + F.errStressOf η p (fderiv ℝ u) Φ₀ y)
            (fun y => d₀ y + F.errDivOf (fderiv ℝ u) y) b₀ →
          HolderData (flatQ 2) u (k + 1) β Bu₀ →
          HolderData (flatQ 2) p k β Bp₀ →
          ForceBound (flatQ 2) β f₀ Bf₀ k →
          HolderData (flatQ 2) Φ₀ k β BΦ₀ →
          HolderData (flatQ 2) d₀ k β Bd₀ →
          HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) k β Bb₀ →
          HolderData (flatQ 1) u (k + 1) β
            (C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p)) ∧
          HolderData (flatQ 1) p k β
            (C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p)) := by
  obtain ⟨C_δ, C_err, C_data, hCδ0, hCerr0, hCdata0, hStepAll⟩ :=
    flat_apriori_step hη hβ₀ hβ₁ k
  let M : ℕ := dyadicMExp k β
  let δ₀ : ℝ := min (1 / 16 : ℝ) (((4 * (C_δ + 1) * (2 : ℝ) ^ M)⁻¹) ^ (1 / β))
  let lam_max : ℝ := min (1 / 4 : ℝ) ((4 * (C_err + 1) * (2 : ℝ) ^ M)⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_le : δ₀ ≤ 1 / 16 := min_le_left _ _
  have hLam_pos : 0 < lam_max := lt_min (by norm_num) (by positivity)
  have hLam_le : lam_max ≤ 1 / 4 := min_le_left _ _
  let C_dyad : ℝ := 2 * C_data * (δ₀⁻¹) ^ (k + 4) * (2 : ℝ) ^ M
  refine ⟨lam_max, C_dyad, hLam_pos, hLam_le, by positivity, ?_⟩
  intro U c R j K χ w₀ T lam F hLamBound u p f₀ Φ₀ d₀ b₀ Bf₀ BΦ₀ Bd₀ Bb₀ Bu₀ Bp₀
    hBf0 hBΦ0 hBd0 hBb0 hSol hu₀ hp₀ hf₀ hΦ₀ hd₀ hb₀
  obtain ⟨Ju₀, hJu₀⟩ := hu₀
  obtain ⟨Jp₀, hJp₀⟩ := hp₀
  have huL2_2 : MemLp u 2 (volume.restrict (flatQ 2)) := memLp_of_holderData_flatQ ⟨Ju₀, hJu₀⟩
  have hpL2_2 : MemLp p 2 (volume.restrict (flatQ 2)) := memLp_of_holderData_flatQ ⟨Jp₀, hJp₀⟩
  let ρ : ℕ → ℝ := fun n => 2 - ((2 : ℝ)⁻¹) ^ n
  have hρ_ge1 : ∀ n : ℕ, 1 ≤ ρ n := fun n => by
    dsimp [ρ]
    have : ((2 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hρ_lt : ∀ n : ℕ, ρ n < ρ (n + 1) := fun n => by
    dsimp [ρ]
    have hPos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (n + 1) := by positivity
    rw [pow_succ] at *
    linarith
  have hρ_lt2 : ∀ n : ℕ, ρ n < 2 := fun n => by
    dsimp [ρ]
    have hPos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    linarith
  have hρ_gap_eq : ∀ n : ℕ, ρ (n + 1) - ρ n = ((2 : ℝ)⁻¹) ^ (n + 1) := fun n => by
    have h := Lemma05GeometricIteration.dyadic_radius_gap n
    dsimp [ρ]
    linarith
  have hρ_gap_le : ∀ n : ℕ, ρ (n + 1) - ρ n ≤ 1 := fun n => by
    rw [hρ_gap_eq n]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let Ju : ∀ n : ℕ, ClosedPatchJets (flatQ (ρ n)) u (k + 1) := fun n =>
    Ju₀.restrict (isOpen_flatQ (ρ n)) (flatQ_subset_flatQ (hρ_lt2 n).le)
  let Jp : ∀ n : ℕ, ClosedPatchJets (flatQ (ρ n)) p k := fun n =>
    Jp₀.restrict (isOpen_flatQ (ρ n)) (flatQ_subset_flatQ (hρ_lt2 n).le)
  have hJu_bud : ∀ n : ℕ, HolderBudget (Ju n) β Bu₀ := fun n => by
    obtain ⟨M_u, H_u, hBdu, hSumU⟩ := hJu₀
    exact ⟨M_u, H_u, ⟨hBdu.M_nonneg, hBdu.H_nonneg,
      fun i hi x hx => hBdu.jet_le i hi x (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hx),
      fun x hx y hy hxy => hBdu.increment_le x (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hx)
        y (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hy) hxy⟩, hSumU⟩
  have hJp_bud : ∀ n : ℕ, HolderBudget (Jp n) β Bp₀ := fun n => by
    obtain ⟨M_p, H_p, hBdp, hSumP⟩ := hJp₀
    exact ⟨M_p, H_p, ⟨hBdp.M_nonneg, hBdp.H_nonneg,
      fun i hi x hx => hBdp.jet_le i hi x (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hx),
      fun x hx y hy hxy => hBdp.increment_le x (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hx)
        y (closure_mono (flatQ_subset_flatQ (hρ_lt2 n).le) hy) hxy⟩, hSumP⟩
  let X : ℕ → ℝ := fun n => flatHolderNorm (Ju n) β + flatHolderNorm (Jp n) β
  let θ : ℝ := C_δ * δ₀ ^ β + C_err * lam_max
  have hθ0 : 0 ≤ θ := by positivity
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hContract1 : C_δ * δ₀ ^ β * (2 : ℝ) ^ (M : ℝ) ≤ 1 / 4 := by
    have hδ_le : δ₀ ≤ ((4 * (C_δ + 1) * (2 : ℝ) ^ M)⁻¹) ^ (1 / β) := min_le_right _ _
    have hδ_pow : δ₀ ^ β ≤ (4 * (C_δ + 1) * (2 : ℝ) ^ M)⁻¹ := by
      have h1 := Real.rpow_le_rpow hδ₀_pos.le hδ_le hβ₀.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_natCast]
    calc C_δ * δ₀ ^ β * (2 : ℝ) ^ M
        ≤ C_δ * (4 * (C_δ + 1) * (2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M := by gcongr
      _ = (C_δ / (C_δ + 1)) * (1 / 4 : ℝ) := by field_simp
      _ ≤ 1 * (1 / 4 : ℝ) := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = 1 / 4 := one_mul _
  have hContract2 : C_err * lam_max * (2 : ℝ) ^ (M : ℝ) ≤ 1 / 4 := by
    have hL_le : lam_max ≤ (4 * (C_err + 1) * (2 : ℝ) ^ M)⁻¹ := min_le_right _ _
    rw [Real.rpow_natCast]
    calc C_err * lam_max * (2 : ℝ) ^ M
        ≤ C_err * (4 * (C_err + 1) * (2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M := by gcongr
      _ = (C_err / (C_err + 1)) * (1 / 4 : ℝ) := by field_simp
      _ ≤ 1 * (1 / 4 : ℝ) := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = 1 / 4 := one_mul _
  have hContract : θ * (2 : ℝ) ^ (M : ℝ) < 1 := by
    have hSum : θ * (2 : ℝ) ^ (M : ℝ) ≤ 1 / 2 := by
      calc θ * (2 : ℝ) ^ (M : ℝ) =
            C_δ * δ₀ ^ β * (2 : ℝ) ^ (M : ℝ) + C_err * lam_max * (2 : ℝ) ^ (M : ℝ) := by ring
        _ ≤ 1 / 4 + 1 / 4 := add_le_add hContract1 hContract2
        _ = 1 / 2 := by norm_num
    linarith
  have hBounded : ∃ M_bd : ℝ, ∀ n : ℕ, X n ≤ M_bd := by
    refine ⟨flatHolderNorm Ju₀ β + flatHolderNorm Jp₀ β, fun n => ?_⟩
    exact add_le_add
      (flatHolderNorm_restrict_le (hρ_lt2 n).le (Ju n) Ju₀ hJu₀)
      (flatHolderNorm_restrict_le (hρ_lt2 n).le (Jp n) Jp₀ hJp₀)
  let A : ℝ := C_data * (δ₀⁻¹) ^ (k + 4) *
    (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p)
  have hA0 : 0 ≤ A := by
    have hL2u0 : 0 ≤ l2Norm (flatQ 2) u := by dsimp [l2Norm]; positivity
    have hL2p0 : 0 ≤ l2Norm (flatQ 2) p := by dsimp [l2Norm]; positivity
    dsimp [A]; positivity
  have hStep : ∀ n : ℕ, X n ≤ θ * X (n + 1) + A * ((2 : ℝ) ^ (M : ℝ)) ^ (n + 1) := fun n => by
    have h1 := hStepAll F (hρ_ge1 n) (hρ_lt n) (hρ_lt2 (n + 1)) (hρ_gap_le n) hδ₀_pos hδ₀_le
      hBf0 hBΦ0 hBd0 hBb0 (Ju (n + 1)) (Jp (n + 1)) (hJu_bud (n + 1)) (hJp_bud (n + 1))
      huL2_2 hpL2_2 hSol hf₀ hΦ₀ hd₀ hb₀
    have hJuEq : (Ju (n + 1)).restrict (isOpen_flatQ (ρ n)) (flatQ_subset_flatQ (hρ_lt n).le) = Ju n := rfl
    have hJpEq : (Jp (n + 1)).restrict (isOpen_flatQ (ρ n)) (flatQ_subset_flatQ (hρ_lt n).le) = Jp n := rfl
    rw [hJuEq, hJpEq] at h1
    have hInvEq : (ρ (n + 1) - ρ n)⁻¹ = (2 : ℝ) ^ (n + 1) := by
      rw [hρ_gap_eq n, ← inv_pow, inv_inv]
    have hPowEq : ((ρ (n + 1) - ρ n)⁻¹) ^ dyadicMExp k β = ((2 : ℝ) ^ (M : ℝ)) ^ (n + 1) := by
      rw [hInvEq, Real.rpow_natCast]
      dsimp only [M]
      rw [← pow_mul, mul_comm, pow_mul]
    have hSemiLe : flatHolderSemi (Ju (n + 1)) β + flatHolderSemi (Jp (n + 1)) β ≤ X (n + 1) := by
      have hUsum : 0 ≤ ∑ j ∈ Finset.range (k + 2), flatJetSup (Ju (n + 1)) j :=
        Finset.sum_nonneg fun j hj => flatJetSup_nonneg (Ju (n + 1)) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hPsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), flatJetSup (Jp (n + 1)) j :=
        Finset.sum_nonneg fun j hj => flatJetSup_nonneg (Jp (n + 1)) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      dsimp [X, flatHolderNorm]
      linarith
    have hθLe : C_δ * δ₀ ^ β + C_err * (T.K_tan * lam) ≤ θ := by
      dsimp [θ]; gcongr
    have hS0 : 0 ≤ flatHolderSemi (Ju (n + 1)) β + flatHolderSemi (Jp (n + 1)) β :=
      add_nonneg (flatHolderSemi_nonneg _ (hJu_bud (n + 1))) (flatHolderSemi_nonneg _ (hJp_bud (n + 1)))
    have hX1_0 : 0 ≤ X (n + 1) := add_nonneg (flatHolderNorm_nonneg _ (hJu_bud (n + 1)))
      (flatHolderNorm_nonneg _ (hJp_bud (n + 1)))
    calc X n ≤ (C_δ * δ₀ ^ β + C_err * (T.K_tan * lam)) *
              (flatHolderSemi (Ju (n + 1)) β + flatHolderSemi (Jp (n + 1)) β) +
            C_data * (δ₀⁻¹) ^ (k + 4) * ((ρ (n + 1) - ρ n)⁻¹) ^ dyadicMExp k β *
              (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p) := h1
      _ ≤ θ * X (n + 1) + A * ((2 : ℝ) ^ (M : ℝ)) ^ (n + 1) := by
          rw [hPowEq]
          refine add_le_add (mul_le_mul hθLe hSemiLe hS0 hθ0) ?_
          dsimp [A]; ring_nf; rfl
  have hIter := Lemma05GeometricIteration.dyadic_geometric_iteration hθ0 hM0 hContract hBounded hStep
  have hDenom : (1 / 2 : ℝ) ≤ 1 - θ * (2 : ℝ) ^ (M : ℝ) := by
    calc (1 / 2 : ℝ) = 1 - (1 / 4 + 1 / 4) := by norm_num
      _ ≤ 1 - (C_δ * δ₀ ^ β * (2 : ℝ) ^ (M : ℝ) + C_err * lam_max * (2 : ℝ) ^ (M : ℝ)) := by
          linarith [hContract1, hContract2]
      _ = 1 - θ * (2 : ℝ) ^ (M : ℝ) := by ring
  have hX0_le : X 0 ≤ C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p) := by
    calc X 0 ≤ A * (2 : ℝ) ^ (M : ℝ) / (1 - θ * (2 : ℝ) ^ (M : ℝ)) := hIter
      _ ≤ A * (2 : ℝ) ^ (M : ℝ) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hA0 (Real.rpow_nonneg (by norm_num) _))
            (by norm_num) hDenom
      _ = C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p) := by
          rw [Real.rpow_natCast]
          dsimp [C_dyad, A]
          ring
  have hρ0_eq : ρ 0 = 1 := by dsimp [ρ]; norm_num
  have hJu0_nn : 0 ≤ flatHolderNorm (Ju 0) β := flatHolderNorm_nonneg _ (hJu_bud 0)
  have hJp0_nn : 0 ≤ flatHolderNorm (Jp 0) β := flatHolderNorm_nonneg _ (hJp_bud 0)
  have hu_res : HolderData (flatQ 1) u (k + 1) β
      (C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p)) := by
    have h1 : HolderData (flatQ 1) u (k + 1) β (flatHolderNorm (Ju 0) β) :=
      holderData_restrict (isOpen_flatQ 1) (flatQ_subset_flatQ hρ0_eq.ge)
        ⟨Ju 0, holderBudget_flatHolderNorm (Ju 0) (hJu_bud 0)⟩
    exact holderData_mono h1 (by dsimp [X] at hX0_le; linarith)
  have hp_res : HolderData (flatQ 1) p k β
      (C_dyad * (Bf₀ + BΦ₀ + Bd₀ + Bb₀ + l2Norm (flatQ 2) u + l2Norm (flatQ 2) p)) := by
    have h1 : HolderData (flatQ 1) p k β (flatHolderNorm (Jp 0) β) :=
      holderData_restrict (isOpen_flatQ 1) (flatQ_subset_flatQ hρ0_eq.ge)
        ⟨Jp 0, holderBudget_flatHolderNorm (Jp 0) (hJp_bud 0)⟩
    exact holderData_mono h1 (by dsimp [X] at hX0_le; linarith)
  exact ⟨hu_res, hp_res⟩

end FlatDyadicSchauderIteration

/-! ## Section 4: Little-Hölder Bootstrapping, Interior/Boundary Zones, and Main Theorems -/

section LittleHolderAndPicard

open scoped ContDiff Topology Convolution Pointwise

private lemma closedPatchJets_jet_eqOn_closure {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f g : E → F} {k : ℕ}
    (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
    (hEq : Set.EqOn f g U) {m : ℕ} (hm : m ≤ k) :
    Set.EqOn (Jf.jet m) (Jg.jet m) (closure U) := by
  have hU : Set.EqOn (Jf.jet m) (Jg.jet m) U := fun y hy => by
    rw [Jf.agree m hm hy, Jg.agree m hm hy]
    exact iteratedFDerivWithin_congr hEq hy m
  intro x hx
  have hNe : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hTf : Tendsto (Jf.jet m) (𝓝[U] x) (𝓝 (Jf.jet m x)) :=
    (Jf.continuous m hm x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hTg : Tendsto (Jg.jet m) (𝓝[U] x) (𝓝 (Jf.jet m x)) :=
    hTf.congr' (eventually_nhdsWithin_of_forall hU)
  have hTg' : Tendsto (Jg.jet m) (𝓝[U] x) (𝓝 (Jg.jet m x)) :=
    (Jg.continuous m hm x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact tendsto_nhds_unique' hNe hTg hTg'

lemma holderBudget_and_littleTop_of {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hfH : HolderData U f k β B) (hfL : LittleData U f k β) :
    ∃ J : ClosedPatchJets U f k, HolderBudget J β B ∧ LittleTop J β := by
  obtain ⟨Jh, hBud⟩ := hfH
  obtain ⟨Jl, hLit⟩ := hfL
  refine ⟨Jh, hBud, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hLit ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [closedPatchJets_jet_eqOn_closure Jh Jl (fun _ _ => rfl) le_rfl hx,
    closedPatchJets_jet_eqOn_closure Jh Jl (fun _ _ => rfl) le_rfl hy]
  exact hMod x hx y hy hxy

/-- A full Hölder limit of little Hölder functions is little Hölder. -/
lemma littleData_of_holder_approx {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {g : E → F} {k : ℕ} {β B : ℝ}
    (hgHold : HolderData U g k β B)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ g_ε : E → F,
      LittleData U g_ε k β ∧ HolderData U (fun x => g x - g_ε x) k β ε) :
    LittleData U g k β := by
  obtain ⟨Jg, _hBud⟩ := hgHold
  refine ⟨Jg, fun ε hε => ?_⟩
  obtain ⟨g_ε, ⟨Jε, hLε⟩, ⟨Jd, Md, Hd, hBd, hSumd⟩⟩ := hApprox (ε / 4) (by positivity)
  have hHd_le : Hd ≤ ε / 4 := by
    have hM : 0 ≤ ∑ j ∈ Finset.range (k + 1), Md j :=
      Finset.sum_nonneg fun j hj => hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linarith
  obtain ⟨δ, hδ, hModε⟩ := hLε (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hEq : Set.EqOn g (fun z => (g z - g_ε z) + g_ε z) U := fun z _ => by abel
  let Jsum := closedPatchJetsAdd Jd Jε
  have hJx := closedPatchJets_jet_eqOn_closure Jg Jsum hEq le_rfl hx
  have hJy := closedPatchJets_jet_eqOn_closure Jg Jsum hEq le_rfl hy
  change Jg.jet k x = Jd.jet k x + Jε.jet k x at hJx
  change Jg.jet k y = Jd.jet k y + Jε.jet k y at hJy
  rw [hJx, hJy]
  have hSubEq : (Jd.jet k x + Jε.jet k x) - (Jd.jet k y + Jε.jet k y) =
      (Jd.jet k x - Jd.jet k y) + (Jε.jet k x - Jε.jet k y) := by abel
  rw [hSubEq]
  have hIncD : ‖Jd.jet k x - Jd.jet k y‖ ≤ (ε / 4) * dist x y ^ β := by
    by_cases hne : x = y
    · subst hne; simp; positivity
    · exact (hBd.increment_le x hx y hy hne).trans
        (mul_le_mul_of_nonneg_right hHd_le (Real.rpow_nonneg dist_nonneg _))
  have hIncε : ‖Jε.jet k x - Jε.jet k y‖ ≤ (ε / 2) * dist x y ^ β := hModε x hx y hy hxy
  calc ‖(Jd.jet k x - Jd.jet k y) + (Jε.jet k x - Jε.jet k y)‖
      ≤ ‖Jd.jet k x - Jd.jet k y‖ + ‖Jε.jet k x - Jε.jet k y‖ := norm_add_le _ _
    _ ≤ (ε / 4) * dist x y ^ β + (ε / 2) * dist x y ^ β := add_le_add hIncD hIncε
    _ ≤ (3 / 4 : ℝ) * ε * dist x y ^ β := by ring_nf; rfl
    _ ≤ ε * dist x y ^ β :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)

private lemma isClosed_closedHalfSpace_local : IsClosed closedHalfSpace :=
  isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

private lemma mem_closedHalfSpace_closedBall_of_mem_closure {r : ℝ} (_hr : 0 < r)
    {x : Cartesian} (hx : x ∈ closure (halfSpace ∩ ball (0 : Cartesian) r)) :
    x ∈ closedHalfSpace ∧ x ∈ closedBall (0 : Cartesian) r := by
  have hSub : closure (halfSpace ∩ ball (0 : Cartesian) r) ⊆
      closedHalfSpace ∩ closedBall (0 : Cartesian) r :=
    closure_minimal
      (fun z hz => ⟨(le_of_lt (show 0 < z 2 from hz.1) : z ∈ closedHalfSpace),
        ball_subset_closedBall hz.2⟩)
      (isClosed_closedHalfSpace_local.inter isClosed_closedBall)
  exact hSub hx

private lemma mem_closure_halfSpace_inter_ball_iff {r : ℝ} (hr : 0 < r) {x : Cartesian} :
    x ∈ closure (halfSpace ∩ ball (0 : Cartesian) r) ↔
      x ∈ closedHalfSpace ∧ x ∈ closedBall (0 : Cartesian) r := by
  refine ⟨mem_closedHalfSpace_closedBall_of_mem_closure hr, fun ⟨hxHS, hxB⟩ => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (2 * (r + 1)))
  have htPos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have htLeHalf : t ≤ 1 / 2 := min_le_left _ _
  have h1t : 0 ≤ 1 - t := by linarith
  have htrPos : 0 < t * (r / 2) := mul_pos htPos (by linarith)
  have hB1 : ‖basis3 2‖ = 1 := by simp [basis3, PiLp.norm_single]
  have hNormX : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  let y : Cartesian := (1 - t) • x + (t * (r / 2)) • basis3 2
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · change 0 < y 2
    have hb : basis3 2 2 = 1 := by simp [basis3]
    have hEqY2 : y 2 = (1 - t) * x 2 + t * (r / 2) := by
      dsimp [y]
      change (1 - t) * x 2 + (t * (r / 2)) * basis3 2 2 = _
      rw [hb, mul_one]
    rw [hEqY2]
    have hxHS' : 0 ≤ x 2 := hxHS
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1t hxHS') htrPos
  · rw [Metric.mem_ball, dist_zero_right]
    dsimp [y]
    calc ‖(1 - t) • x + (t * (r / 2)) • basis3 2‖
        ≤ ‖(1 - t) • x‖ + ‖(t * (r / 2)) • basis3 2‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * (r / 2) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t,
            Real.norm_of_nonneg htrPos.le, hB1]
      _ ≤ (1 - t) * r + t * (r / 2) := by nlinarith
      _ < r := by linarith
  · rw [dist_eq_norm]
    have hSub : x - y = t • (x - (r / 2) • basis3 2) := by
      dsimp [y]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hDiffNorm : ‖x - (r / 2) • basis3 2‖ ≤ 3 * r / 2 := by
      calc ‖x - (r / 2) • basis3 2‖
          ≤ ‖x‖ + ‖(r / 2) • basis3 2‖ := norm_sub_le _ _
        _ = ‖x‖ + (r / 2) * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hB1]
        _ ≤ r + r / 2 := by linarith
        _ = 3 * r / 2 := by ring
    have htEps : t ≤ ε / (2 * (r + 1)) := min_le_right _ _
    have h3r2 : 0 ≤ 3 * r / 2 := by linarith
    have hR1 : 0 < 2 * (r + 1) := by linarith
    calc ‖x - y‖
        = t * ‖x - (r / 2) • basis3 2‖ := by
          rw [hSub, norm_smul, Real.norm_of_nonneg htPos.le]
      _ ≤ t * (3 * r / 2) := mul_le_mul_of_nonneg_left hDiffNorm htPos.le
      _ ≤ (ε / (2 * (r + 1))) * (3 * r / 2) := mul_le_mul_of_nonneg_right htEps h3r2
      _ = ε * ((3 * r / 2) / (2 * (r + 1))) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hR1]
          linarith
      _ = ε := mul_one ε

private lemma littleData_of_holder_succ_convex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hConv : Convex ℝ U) {f : E → F} {k : ℕ} {β B : ℝ}
    (hβ₁ : β < 1) (hf : HolderData U f (k + 1) β B) :
    LittleData U f k β := by
  obtain ⟨J, M, H, hBd, _hSum⟩ := hf
  let J' : ClosedPatchJets U f k := closedPatchJetsOfLe J (Nat.le_succ k)
  refine ⟨J', fun ε hε => ?_⟩
  have hMnn : 0 ≤ M (k + 1) := hBd.M_nonneg (k + 1) le_rfl
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let M₁ : ℝ := M (k + 1) + 1
  have hM₁ : 0 < M₁ := by positivity
  let δ : ℝ := (ε / M₁) ^ (1 / (1 - β))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hM₁) _
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  change ‖J.jet k x - J.jet k y‖ ≤ ε * dist x y ^ β
  have hLip : ‖J.jet k x - J.jet k y‖ ≤ M (k + 1) * dist x y :=
    norm_jet_sub_le_lipschitz_of_convex hConv J hBd (Nat.lt_succ_self k) hx hy
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hDistPos
  · have hEq : x = y := dist_eq_zero.mp h0.symm
    subst hEq
    simp only [sub_self, norm_zero]
    positivity
  · have hPow1β : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
      Real.rpow_le_rpow dist_nonneg hxy.le h1β.le
    have hDeltaPow : δ ^ (1 - β) = ε / M₁ := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hε hM₁).le, one_div_mul_cancel h1β.ne', Real.rpow_one]
    have hDistEq : dist x y ^ (1 - β) * dist x y ^ β = dist x y := by
      rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
    calc ‖J.jet k x - J.jet k y‖
        ≤ M (k + 1) * dist x y := hLip
      _ = M (k + 1) * (dist x y ^ (1 - β) * dist x y ^ β) := by rw [hDistEq]
      _ = (M (k + 1) * dist x y ^ (1 - β)) * dist x y ^ β := by ring
      _ ≤ (M₁ * δ ^ (1 - β)) * dist x y ^ β := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          exact mul_le_mul (by linarith) hPow1β (Real.rpow_nonneg dist_nonneg _) hM₁.le
      _ = ε * dist x y ^ β := by rw [hDeltaPow]; field_simp [hM₁.ne']

private lemma le_rpow_of_le_one {x β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : x ≤ x ^ β := by
  rcases eq_or_lt_of_le hx0 with rfl | hxPos
  · by_cases hβz : β = 0
    · subst hβz; simp
    · rw [Real.zero_rpow hβz]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxPos hx1 hβ1

private lemma jet_add_neg_eq {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (A B : SpatialJet E F m) :
    A + (-ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap B = A - B := by
  ext v
  simp [sub_eq_add_neg]

private lemma closedPatchJets_jet_eq_zero_of_gt_radius {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {k : ℕ}
    (Jf : ClosedPatchJets U f k) {r₀ : ℝ}
    (hfSupp : ∀ y ∈ U, r₀ < ‖y‖ → f y = 0)
    {m : ℕ} (hm : m ≤ k) {x : E} (hx : x ∈ closure U) (hxGt : r₀ < ‖x‖) :
    Jf.jet m x = 0 := by
  have hV_open : IsOpen (closedBall (0 : E) r₀)ᶜ := isClosed_closedBall.isOpen_compl
  have hxV : x ∈ (closedBall (0 : E) r₀)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff]
    exact not_le.mpr hxGt
  have hZeroU : ∀ y ∈ U ∩ (closedBall (0 : E) r₀)ᶜ, Jf.jet m y = 0 := by
    intro y hy
    rw [Jf.agree m hm hy.1, iteratedFDerivWithin_of_isOpen m hU hy.1]
    have hEv0 : f =ᶠ[𝓝 y] (0 : E → F) := by
      filter_upwards [hU.mem_nhds hy.1, hV_open.mem_nhds hy.2] with z hzU hzV
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hzV
      exact hfSupp z hzU hzV
    rw [iteratedFDeriv_eq_of_eventuallyEq hEv0 m]
    change iteratedFDeriv ℝ m (fun _ : E => (0 : F)) y = 0
    simp [iteratedFDeriv_fun_zero]
  have hNe : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hTendJ : Tendsto (Jf.jet m) (𝓝[U] x) (𝓝 (Jf.jet m x)) :=
    (Jf.continuous m hm x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hTend0 : Tendsto (Jf.jet m) (𝓝[U] x) (𝓝 (0 : SpatialJet E F m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV_open.mem_nhds hxV)] with y hyU hyV
    exact (hZeroU y ⟨hyU, hyV⟩).symm
  exact tendsto_nhds_unique' hNe hTendJ hTend0

lemma holderData_and_littleData_of_contDiff_compactSupport {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (hConv : Convex ℝ U)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (hSupp : HasCompactSupport g)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ HolderData U g j β B ∧ LittleData U g j β := by
  have hBound_m (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ m g x‖ ≤ C := by
    have hCont : Continuous (iteratedFDeriv ℝ m g) := hg.continuous_iteratedFDeriv (by simp)
    obtain ⟨C, hC⟩ := hSupp.exists_bound_of_continuousOn hCont.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hC x hx).trans (le_max_right _ _)
    · have hEv : g =ᶠ[𝓝 x] (0 : E → F) := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [iteratedFDeriv_eq_of_eventuallyEq hEv m]
      have hZ : iteratedFDeriv ℝ m (fun _ : E => (0 : F)) x = 0 := by
        simp [iteratedFDeriv_fun_zero]
      change ‖iteratedFDeriv ℝ m (fun _ : E => (0 : F)) x‖ ≤ max 0 C
      rw [hZ, norm_zero]
      exact le_max_left _ _
  choose M hM0 hBd using hBound_m
  let m₁ : ℕ := j + 1
  have hg' : ContDiff ℝ ((m₁ + 1 : ℕ) : ℕ∞) g := hg.of_le (by simp)
  let H : ℝ := max (M (m₁ + 1)) (2 * M m₁)
  have hH0 : 0 ≤ H := le_max_of_le_left (hM0 (m₁ + 1))
  let J₁ : ClosedPatchJets U g m₁ :=
    { isOpen := hU
      contDiffOn := (hg'.of_le (by exact_mod_cast Nat.le_succ m₁)).contDiffOn
      jet := fun m => iteratedFDeriv ℝ m g
      agree := fun m _ x hx => (iteratedFDerivWithin_of_isOpen m hU hx).symm
      continuous := fun m _ => (hg.continuous_iteratedFDeriv (by simp)).continuousOn }
  let B₁ : ℝ := ∑ m ∈ Finset.range (m₁ + 1), M m + H
  have hB₁_nn : 0 ≤ B₁ := by
    have hSumNN : 0 ≤ ∑ m ∈ Finset.range (m₁ + 1), M m :=
      Finset.sum_nonneg fun m _ => hM0 m
    linarith
  have hHold₁ : HolderData U g m₁ β B₁ := by
    refine ⟨J₁, M, H, ⟨fun m _ => hM0 m, hH0, fun m _ x _ => hBd m x, fun x _ y _ hxy => ?_⟩,
      le_rfl⟩
    change ‖iteratedFDeriv ℝ m₁ g x - iteratedFDeriv ℝ m₁ g y‖ ≤ H * dist x y ^ β
    by_cases hDist : dist x y ≤ 1
    · have hDiffOn : DifferentiableOn ℝ (iteratedFDeriv ℝ m₁ g) univ :=
        (hg'.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m₁)).differentiableOn
      have hDerivBd : ∀ z ∈ (univ : Set E), ‖fderivWithin ℝ (iteratedFDeriv ℝ m₁ g) univ z‖ ≤ M (m₁ + 1) := by
        intro z _
        rw [fderivWithin_univ, ← LinearIsometryEquiv.norm_map
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m₁ + 1) => E) F).symm]
        exact hBd (m₁ + 1) z
      have hLip : ‖iteratedFDeriv ℝ m₁ g x - iteratedFDeriv ℝ m₁ g y‖ ≤ M (m₁ + 1) * dist x y := by
        simpa only [dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
          hDiffOn hDerivBd (mem_univ y) (mem_univ x)
      have hPow : dist x y ≤ dist x y ^ β :=
        le_rpow_of_le_one dist_nonneg hDist hβ₀.le hβ₁.le
      calc ‖iteratedFDeriv ℝ m₁ g x - iteratedFDeriv ℝ m₁ g y‖
          ≤ M (m₁ + 1) * dist x y := hLip
        _ ≤ M (m₁ + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (hM0 (m₁ + 1))
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
    · have hDgt : (1 : ℝ) ≤ dist x y := (not_le.mp hDist).le
      have hPow1 : (1 : ℝ) ≤ dist x y ^ β := Real.one_le_rpow hDgt hβ₀.le
      have hSub2 : ‖iteratedFDeriv ℝ m₁ g x - iteratedFDeriv ℝ m₁ g y‖ ≤ 2 * M m₁ :=
        (norm_sub_le _ _).trans (by linarith [hBd m₁ x, hBd m₁ y])
      calc ‖iteratedFDeriv ℝ m₁ g x - iteratedFDeriv ℝ m₁ g y‖
          ≤ 2 * M m₁ := hSub2
        _ ≤ (2 * M m₁) * dist x y ^ β :=
            le_mul_of_one_le_right (mul_nonneg (by norm_num) (hM0 m₁)) hPow1
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  have hHoldJ : HolderData U g j β (4 * B₁) :=
    Lemma05CurvedFlattening.holderData_ofLe_convex hConv (Nat.le_succ j) hβ₀.le hβ₁.le hHold₁
  have hLitJ : LittleData U g j β := littleData_of_holder_succ_convex hConv hβ₁ hHold₁
  exact ⟨4 * B₁, mul_nonneg (by norm_num) hB₁_nn, hHoldJ, hLitJ⟩

private lemma integrable_bumpKernel_smul {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (hr : 0 < r) {H : E → F}
    (hCont : ContinuousOn H (closedBall (0 : E) r)) :
    Integrable (fun t : E => bumpKernel (E := E) r hr t • H t) volume := by
  have hK_cont : Continuous (bumpKernel (E := E) r hr) :=
    (bumpKernel_contDiff r hr).continuous
  have hInd : (fun t : E => bumpKernel (E := E) r hr t • H t) =
      (closedBall (0 : E) r).indicator (fun t : E => bumpKernel (E := E) r hr t • H t) := by
    ext t
    by_cases ht : t ∈ closedBall (0 : E) r
    · simp [Set.indicator_of_mem ht]
    · have hKt : bumpKernel (E := E) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      simp [Set.indicator_of_notMem ht, hKt]
  rw [hInd]
  refine (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr ?_
  exact (hK_cont.continuousOn.smul hCont).integrableOn_compact (isCompact_closedBall (0 : E) r)

private lemma norm_integral_bumpKernel_smul_le {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C) {H : E → F}
    (hCont : ContinuousOn H (closedBall (0 : E) r))
    (hBd : ∀ t ∈ closedBall (0 : E) r, ‖H t‖ ≤ C) :
    ‖∫ t : E, bumpKernel (E := E) r hr t • H t‖ ≤ C := by
  have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
    (bumpKernel_contDiff r hr).continuous.integrable_of_hasCompactSupport
      (bumpKernel_hasCompactSupport r hr)
  have hIntH : Integrable (fun t : E => bumpKernel (E := E) r hr t • H t) volume :=
    integrable_bumpKernel_smul hr hCont
  calc ‖∫ t : E, bumpKernel (E := E) r hr t • H t‖
      ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • H t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * C := by
        refine integral_mono hIntH.norm (hK_int.mul_const C) fun t => ?_
        rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
        by_cases ht : t ∈ closedBall (0 : E) r
        · exact mul_le_mul_of_nonneg_left (hBd t ht) (bumpKernel_nonneg r hr t)
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
    _ = C := by rw [integral_mul_const, bumpKernel_integral, one_mul]

private lemma holderData_and_littleData_shifted_mollify {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {β Bg : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {g : Cartesian → F}
    (hgSupp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → g x = 0)
    (hgHold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) g k β Bg)
    (hgLit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) g k β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g_ε : Cartesian → F,
      ContDiff ℝ ∞ g_ε ∧
      HasCompactSupport g_ε ∧
      (∀ x : Cartesian, (5 / 2 : ℝ) ≤ ‖x‖ → g_ε x = 0) ∧
      (∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧
        HolderData (halfSpace ∩ ball (0 : Cartesian) 3) g_ε j β B_j ∧
        LittleData (halfSpace ∩ ball (0 : Cartesian) 3) g_ε j β) ∧
      HolderData (halfSpace ∩ ball (0 : Cartesian) 3) (fun x => g x - g_ε x) k β ε := by
  obtain ⟨Jg, hBud, hLit⟩ := holderBudget_and_littleTop_of hgHold hgLit
  rcases hBud with ⟨M, H, hBd, hSum⟩
  have hBg_nn : 0 ≤ Bg := by
    have hMsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_nonneg fun j hj =>
        hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linarith [hBd.H_nonneg]
  obtain ⟨_, _, hg_cd, _hg_supp, hg_tsupp, hg_hs, _⟩ :=
    hestenesPatchExtend_contDiff_holder (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 2) (by norm_num) hβ₀ hβ₁ Jg ⟨M, H, hBd, hSum⟩ hgSupp
  let g_ext : Cartesian → F := hestenesPatchExtend k Jg
  obtain ⟨δ_L, hδ_L, hModL⟩ := hLit (ε / 4) (by positivity)
  let ρ : ℝ := min (1 / 8) δ_L
  have hρ_pos : 0 < ρ := lt_min (by norm_num) hδ_L
  have hρ_le_8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρ_le_L : ρ ≤ δ_L := min_le_right _ _
  let M_target : ℝ := ε / (2 * ((k : ℝ) + 2))
  let η_target : ℝ := min M_target ((ε / 4) * ρ ^ β)
  have hM_target_pos : 0 < M_target := by positivity
  have hη_target_pos : 0 < η_target :=
    lt_min hM_target_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hρ_pos β))
  let ratio : ℝ := min (1 / 2) (η_target / (Bg + 1))
  have hRatio_pos : 0 < ratio := lt_min (by norm_num) (div_pos hη_target_pos (by positivity))
  let r : ℝ := min (1 / 24) ((1 / 3) * ratio ^ (1 / β))
  have hr : 0 < r :=
    lt_min (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hRatio_pos _))
  have hr_le_24 : r ≤ 1 / 24 := min_le_left _ _
  have hr_3_le_1 : 3 * r ≤ 1 := by linarith
  have hModErr_le : (Bg + 1) * (3 * r) ^ β ≤ η_target := by
    have h3r_le : 3 * r ≤ ratio ^ (1 / β) := by
      have h2 := min_le_right (1 / 24 : ℝ) ((1 / 3) * ratio ^ (1 / β))
      change r ≤ (1 / 3) * ratio ^ (1 / β) at h2
      linarith
    have hPow_le : (3 * r) ^ β ≤ (ratio ^ (1 / β)) ^ β :=
      Real.rpow_le_rpow (by positivity) h3r_le hβ₀.le
    have hRP : (ratio ^ (1 / β)) ^ β = ratio := by
      rw [← Real.rpow_mul hRatio_pos.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have h3rβ : (3 * r) ^ β ≤ η_target / (Bg + 1) :=
      (hPow_le.trans_eq hRP).trans (min_le_right (1 / 2) (η_target / (Bg + 1)))
    calc (Bg + 1) * (3 * r) ^ β ≤ (Bg + 1) * (η_target / (Bg + 1)) :=
          mul_le_mul_of_nonneg_left h3rβ (by positivity)
      _ = η_target := by field_simp [show Bg + 1 ≠ 0 by positivity]
  let shiftVec : Cartesian := (2 * r) • basis3 2
  have hB2 : ‖basis3 2‖ = 1 := by simp [basis3, PiLp.norm_single]
  have hShiftNorm : ‖shiftVec‖ = 2 * r := by
    dsimp [shiftVec]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hB2, mul_one]
  let g_r : Cartesian → F := fun x =>
    mollify volume (bumpKernel (E := Cartesian) r hr) g_ext (x + shiftVec)
  have hg_moll_cd : ContDiff ℝ (⊤ : ℕ∞) (mollify volume (bumpKernel (E := Cartesian) r hr) g_ext) :=
    contDiff_mollify volume (bumpKernel_contDiff r hr) (bumpKernel_hasCompactSupport r hr)
      hg_cd.continuous.locallyIntegrable
  have hgr_cd : ContDiff ℝ ∞ g_r := hg_moll_cd.comp (contDiff_id.add contDiff_const)
  have hgr_vanish_94 : ∀ x : Cartesian, (9 / 4 : ℝ) ≤ ‖x‖ → g_r x = 0 := by
    intro x hx
    dsimp [g_r]
    rw [mollify_bump_eq_translate_integral hr (x + shiftVec)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => show _ = (0 : F) from ?_)
    by_cases ht : t ∈ closedBall (0 : Cartesian) r
    · have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
      have hGt2 : (2 : ℝ) < ‖x + shiftVec - t‖ := by
        have ha := norm_sub_norm_le (x + shiftVec) t
        have hb := norm_sub_norm_le x (-shiftVec)
        rw [sub_neg_eq_add, norm_neg] at hb
        linarith
      have hNotT : x + shiftVec - t ∉ tsupport g_ext := fun hmem =>
        (not_le_of_gt hGt2) (mem_closedBall_zero_iff.mp (hg_tsupp hmem))
      have hZ : g_ext (x + shiftVec - t) = 0 := image_eq_zero_of_notMem_tsupport hNotT
      simp [hZ]
    · have hKt : bumpKernel (E := Cartesian) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      simp [hKt]
  have hgr_vanish : ∀ x : Cartesian, (5 / 2 : ℝ) ≤ ‖x‖ → g_r x = 0 := fun x hx =>
    hgr_vanish_94 x (by linarith)
  have hgr_tsupp : tsupport g_r ⊆ closedBall (0 : Cartesian) (5 / 2) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    exact hx (hgr_vanish x (not_le.mp hGt).le)
  have hgr_supp : HasCompactSupport g_r :=
    (isCompact_closedBall (0 : Cartesian) (5 / 2)).of_isClosed_subset (isClosed_tsupport g_r)
      hgr_tsupp
  have hOpenU : IsOpen (halfSpace ∩ ball (0 : Cartesian) 3) := isOpen_halfSpace.inter isOpen_ball
  have hConvU : Convex ℝ (halfSpace ∩ ball (0 : Cartesian) 3) := by
    simpa [flatQ_eq_halfSpace_inter] using convex_flatQ 3
  have hIterEq : ∀ m ≤ k, ∀ x : Cartesian,
      iteratedFDeriv ℝ m g_r x =
        ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t •
          iteratedFDeriv ℝ m g_ext (x + shiftVec - t) := by
    intro m hm x
    have h1 : g_r = fun y =>
        mollify volume (bumpKernel (E := Cartesian) r hr) g_ext (shiftVec + y) := by
      ext y; rw [add_comm]
    rw [h1]
    have hCD : ContDiffOn ℝ m (mollify volume (bumpKernel (E := Cartesian) r hr) g_ext) univ :=
      (hg_moll_cd.of_le (by simp)).contDiffOn
    have hTr := iteratedFDerivWithin_translate isOpen_univ shiftVec hCD (z := x)
      (by simp [translatePreimage])
    have hUniv : ({z : Cartesian | shiftVec + z ∈ (univ : Set Cartesian)} : Set Cartesian) = univ := by
      simp
    simp only [translatePreimage, hUniv, iteratedFDerivWithin_univ] at hTr
    rw [hTr, add_comm shiftVec x, iteratedFDeriv_mollify_bump_eq hr hg_cd m hm (x + shiftVec),
      mollify_bump_eq_translate_integral hr (x + shiftVec)]
  have hShiftMem : ∀ z ∈ closure (halfSpace ∩ ball (0 : Cartesian) 3), ‖z‖ < 11 / 4 →
      ∀ t ∈ closedBall (0 : Cartesian) r, z + shiftVec - t ∈ halfSpace ∩ ball (0 : Cartesian) 3 := by
    intro z hz hzNorm t ht
    obtain ⟨hzHS, _⟩ := mem_closedHalfSpace_closedBall_of_mem_closure (by norm_num : (0 : ℝ) < 3) hz
    have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
    have ht2 : |t 2| ≤ r := (PiLp.norm_apply_le t 2).trans htN
    have ht2_le : t 2 ≤ r := (abs_le.mp ht2).2
    refine ⟨?_, ?_⟩
    · change 0 < (z + shiftVec - t) 2
      have hb : basis3 2 2 = 1 := by simp [basis3]
      simp only [shiftVec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb,
        mul_one]
      have hz2 : 0 ≤ z 2 := hzHS
      linarith
    · rw [mem_ball_zero_iff]
      calc ‖z + shiftVec - t‖
          ≤ ‖z‖ + ‖shiftVec‖ + ‖t‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < 11 / 4 + 2 * r + r := by linarith
        _ ≤ 3 := by linarith
  have hJetExtEq : ∀ m ≤ k, ∀ w ∈ halfSpace ∩ ball (0 : Cartesian) 3,
      iteratedFDeriv ℝ m g_ext w = Jg.jet m w := by
    intro m hm w hw
    rw [← iteratedFDerivWithin_of_isOpen m hOpenU hw,
      iteratedFDerivWithin_congr (fun y hy => hg_hs y hy.1) hw m,
      ← Jg.agree m hm hw]
  have hJetDiffLe : ∀ m ≤ k, ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) 3),
      ‖Jg.jet m x - iteratedFDeriv ℝ m g_r x‖ ≤ η_target := by
    intro m hm x hx
    rw [hIterEq m hm x]
    by_cases hxSmall : ‖x‖ < 5 / 2
    · have hx11 : ‖x‖ < 11 / 4 := by linarith
      have hContH : ContinuousOn
          (fun t : Cartesian => Jg.jet m x - Jg.jet m (x + shiftVec - t))
          (closedBall (0 : Cartesian) r) := by
        refine continuousOn_const.sub ?_
        refine (Jg.continuous m hm).comp ?_ fun t ht => subset_closure (hShiftMem x hx hx11 t ht)
        exact (continuous_const.sub continuous_id).continuousOn
      have hEqInt : ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t •
            iteratedFDeriv ℝ m g_ext (x + shiftVec - t) =
          ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t •
            Jg.jet m (x + shiftVec - t) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : t ∈ closedBall (0 : Cartesian) r
        · rw [hJetExtEq m hm (x + shiftVec - t) (hShiftMem x hx hx11 t ht)]
        · have hKt : bumpKernel (E := Cartesian) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      have hConstInt : Jg.jet m x =
          ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t • Jg.jet m x := by
        rw [integral_smul_const, bumpKernel_integral, one_smul]
      rw [hEqInt]
      conv_lhs => arg 1; arg 1; rw [hConstInt]
      have hInt1 : Integrable (fun t : Cartesian =>
          bumpKernel (E := Cartesian) r hr t • Jg.jet m x) volume :=
        integrable_bumpKernel_smul hr continuousOn_const
      have hInt2 : Integrable (fun t : Cartesian =>
          bumpKernel (E := Cartesian) r hr t • Jg.jet m (x + shiftVec - t)) volume := by
        refine integrable_bumpKernel_smul hr ?_
        exact (Jg.continuous m hm).comp (continuous_const.sub continuous_id).continuousOn
          fun t ht => subset_closure (hShiftMem x hx hx11 t ht)
      rw [← integral_sub hInt1 hInt2]
      have hSubSmul : (fun t : Cartesian =>
          bumpKernel (E := Cartesian) r hr t • Jg.jet m x -
            bumpKernel (E := Cartesian) r hr t • Jg.jet m (x + shiftVec - t)) =
          fun t : Cartesian => bumpKernel (E := Cartesian) r hr t •
            (Jg.jet m x - Jg.jet m (x + shiftVec - t)) := by
        ext t; rw [smul_sub]
      rw [hSubSmul]
      refine (norm_integral_bumpKernel_smul_le hr (by positivity) hContH fun t ht => ?_).trans
        hModErr_le
      have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
      have hDistXZ : dist x (x + shiftVec - t) ≤ 3 * r := by
        rw [dist_eq_norm]
        have hEqXZ : x - (x + shiftVec - t) = t - shiftVec := by module
        rw [hEqXZ]
        calc ‖t - shiftVec‖ ≤ ‖t‖ + ‖shiftVec‖ := norm_sub_le _ _
          _ ≤ r + 2 * r := by linarith
          _ = 3 * r := by ring
      have hzClos : x + shiftVec - t ∈ closure (halfSpace ∩ ball (0 : Cartesian) 3) :=
        subset_closure (hShiftMem x hx hx11 t ht)
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · have hH_le : H ≤ Bg := by
          have hMsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), M j :=
            Finset.sum_nonneg fun j hj =>
              hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith
        have hPow : dist x (x + shiftVec - t) ^ β ≤ (3 * r) ^ β :=
          Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀.le
        by_cases hne : x = x + shiftVec - t
        · rw [← hne, sub_self, norm_zero]
          positivity
        · calc ‖Jg.jet m x - Jg.jet m (x + shiftVec - t)‖
              ≤ H * dist x (x + shiftVec - t) ^ β := hBd.increment_le x hx _ hzClos hne
            _ ≤ Bg * (3 * r) ^ β :=
                mul_le_mul hH_le hPow (Real.rpow_nonneg dist_nonneg _) hBg_nn
            _ ≤ (Bg + 1) * (3 * r) ^ β :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
      · have hLip := norm_jet_sub_le_lipschitz_of_convex hConvU Jg hBd hmlt hx hzClos
        have hM_le : M (m + 1) ≤ Bg := by
          have hSingle : M (m + 1) ≤ ∑ j ∈ Finset.range (k + 1), M j :=
            Finset.single_le_sum
              (fun j hj => hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
              (Finset.mem_range.mpr (by omega))
          linarith [hBd.H_nonneg]
        have hPow3r : 3 * r ≤ (3 * r) ^ β :=
          le_rpow_of_le_one (by positivity) hr_3_le_1 hβ₀.le hβ₁.le
        calc ‖Jg.jet m x - Jg.jet m (x + shiftVec - t)‖
            ≤ M (m + 1) * dist x (x + shiftVec - t) := hLip
          _ ≤ Bg * (3 * r) := mul_le_mul hM_le hDistXZ dist_nonneg hBg_nn
          _ ≤ Bg * (3 * r) ^ β := mul_le_mul_of_nonneg_left hPow3r hBg_nn
          _ ≤ (Bg + 1) * (3 * r) ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
    · have hxGe : (5 / 2 : ℝ) ≤ ‖x‖ := not_lt.mp hxSmall
      have hfSupp' : ∀ y ∈ halfSpace ∩ ball (0 : Cartesian) 3, (2 : ℝ) < ‖y‖ → g y = 0 :=
        fun y hy hyGt => hgSupp y hy.1 hyGt.le
      have hJ0 : Jg.jet m x = 0 :=
        closedPatchJets_jet_eq_zero_of_gt_radius hOpenU Jg hfSupp' hm hx (by linarith)
      have hGr0 : ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t •
            iteratedFDeriv ℝ m g_ext (x + shiftVec - t) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t =>
          show _ = (0 : SpatialJet Cartesian F m) from ?_)
        dsimp only
        by_cases ht : t ∈ closedBall (0 : Cartesian) r
        · have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
          have hGt2 : (2 : ℝ) < ‖x + shiftVec - t‖ := by
            have ha := norm_sub_norm_le (x + shiftVec) t
            have hb := norm_sub_norm_le x (-shiftVec)
            rw [sub_neg_eq_add, norm_neg] at hb
            linarith
          have hNotT : x + shiftVec - t ∉ tsupport g_ext := fun hmem =>
            (not_le_of_gt hGt2) (mem_closedBall_zero_iff.mp (hg_tsupp hmem))
          have hEv0 : g_ext =ᶠ[𝓝 (x + shiftVec - t)] (0 : Cartesian → F) :=
            notMem_tsupport_iff_eventuallyEq.mp hNotT
          have hIt0 : iteratedFDeriv ℝ m g_ext (x + shiftVec - t) = 0 := by
            rw [iteratedFDeriv_eq_of_eventuallyEq hEv0 m]
            change iteratedFDeriv ℝ m (fun _ : Cartesian => (0 : F)) _ = 0
            simp [iteratedFDeriv_fun_zero]
          rw [hIt0, smul_zero]
        · have hKt : bumpKernel (E := Cartesian) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      rw [hJ0, hGr0, sub_zero, norm_zero]
      exact hη_target_pos.le
  let Jgr : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) 3) g_r k :=
    { isOpen := hOpenU
      contDiffOn := (hgr_cd.of_le (by simp)).contDiffOn
      jet := fun m => iteratedFDeriv ℝ m g_r
      agree := fun m _ x hx => (iteratedFDerivWithin_of_isOpen m hOpenU hx).symm
      continuous := fun _ _ => (hgr_cd.continuous_iteratedFDeriv (by simp)).continuousOn }
  have hDiffEq : EqOn (fun x => g x + (-ContinuousLinearMap.id ℝ F) (g_r x))
      (fun x => g x - g_r x) (halfSpace ∩ ball (0 : Cartesian) 3) := fun x _ => by
    simp [sub_eq_add_neg]
  let Jdiff : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) 3) (fun x => g x - g_r x) k :=
    (closedPatchJetsAdd Jg (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ F) Jgr)).transfer
      hDiffEq
  have hJdiff_eq : ∀ m x, Jdiff.jet m x = Jg.jet m x - iteratedFDeriv ℝ m g_r x := fun m x =>
    jet_add_neg_eq (Jg.jet m x) (iteratedFDeriv ℝ m g_r x)
  refine ⟨g_r, hgr_cd, hgr_supp, hgr_vanish,
    fun j => holderData_and_littleData_of_contDiff_compactSupport hOpenU hConvU hgr_cd hgr_supp
      hβ₀ hβ₁ j, ?_⟩
  refine ⟨Jdiff, fun _ => M_target, ε / 2, ⟨fun _ _ => hM_target_pos.le, by positivity, ?_, ?_⟩, ?_⟩
  · intro m hm x hx
    rw [hJdiff_eq m x]
    exact (hJetDiffLe m hm x hx).trans (min_le_left _ _)
  · intro x hx y hy _
    rw [hJdiff_eq k x, hJdiff_eq k y]
    by_cases hLarge : ρ ≤ dist x y
    · have hX := (hJetDiffLe k le_rfl x hx).trans (min_le_right M_target ((ε / 4) * ρ ^ β))
      have hY := (hJetDiffLe k le_rfl y hy).trans (min_le_right M_target ((ε / 4) * ρ ^ β))
      have hPow : ρ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hρ_pos.le hLarge hβ₀.le
      calc ‖(Jg.jet k x - iteratedFDeriv ℝ k g_r x) -
              (Jg.jet k y - iteratedFDeriv ℝ k g_r y)‖
          ≤ ‖Jg.jet k x - iteratedFDeriv ℝ k g_r x‖ +
              ‖Jg.jet k y - iteratedFDeriv ℝ k g_r y‖ := norm_sub_le _ _
        _ ≤ 2 * ((ε / 4) * ρ ^ β) := by linarith
        _ = (ε / 2) * ρ ^ β := by ring
        _ ≤ (ε / 2) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (by positivity)
    · have hDistLt : dist x y < ρ := not_le.mp hLarge
      have hDistLtL : dist x y < δ_L := hDistLt.trans_le hρ_le_L
      have hDistLt8 : dist x y < 1 / 8 := hDistLt.trans_le hρ_le_8
      have hEqSplit : (Jg.jet k x - iteratedFDeriv ℝ k g_r x) -
            (Jg.jet k y - iteratedFDeriv ℝ k g_r y) =
          (Jg.jet k x - Jg.jet k y) -
            (iteratedFDeriv ℝ k g_r x - iteratedFDeriv ℝ k g_r y) := by abel
      rw [hEqSplit]
      have hPiece1 : ‖Jg.jet k x - Jg.jet k y‖ ≤ (ε / 4) * dist x y ^ β :=
        hModL x hx y hy hDistLtL
      have hPiece2 : ‖iteratedFDeriv ℝ k g_r x - iteratedFDeriv ℝ k g_r y‖ ≤
          (ε / 4) * dist x y ^ β := by
        have hGrad0 : ∀ z : Cartesian, (5 / 2 : ℝ) ≤ ‖z‖ → iteratedFDeriv ℝ k g_r z = 0 := by
          intro z hz
          have hOpenOut : IsOpen (closedBall (0 : Cartesian) (9 / 4))ᶜ :=
            isClosed_closedBall.isOpen_compl
          have hzOut : z ∈ (closedBall (0 : Cartesian) (9 / 4))ᶜ := by
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
            linarith
          have hEv0 : g_r =ᶠ[𝓝 z] (0 : Cartesian → F) := by
            filter_upwards [hOpenOut.mem_nhds hzOut] with w hw
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
            exact hgr_vanish_94 w hw.le
          rw [iteratedFDeriv_eq_of_eventuallyEq hEv0 k]
          change iteratedFDeriv ℝ k (fun _ : Cartesian => (0 : F)) z = 0
          simp [iteratedFDeriv_fun_zero]
        by_cases hBothFar : (5 / 2 : ℝ) ≤ ‖x‖ ∧ (5 / 2 : ℝ) ≤ ‖y‖
        · rw [hGrad0 x hBothFar.1, hGrad0 y hBothFar.2, sub_zero, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
        · have hx11 : ‖x‖ < 11 / 4 := by
            rw [not_and_or, not_le, not_le] at hBothFar
            rcases hBothFar with hxLt | hyLt
            · linarith
            · have hxyN : ‖x - y‖ < 1 / 8 := by simpa [dist_eq_norm] using hDistLt8
              linarith [norm_sub_norm_le x y]
          have hy11 : ‖y‖ < 11 / 4 := by
            rw [not_and_or, not_le, not_le] at hBothFar
            rcases hBothFar with hxLt | hyLt
            · have hyxN : ‖y - x‖ < 1 / 8 := by
                rw [dist_eq_norm, norm_sub_rev] at hDistLt8
                exact hDistLt8
              linarith [norm_sub_norm_le y x]
            · linarith
          have hEqSide : ∀ z ∈ closure (halfSpace ∩ ball (0 : Cartesian) 3), ‖z‖ < 11 / 4 →
              iteratedFDeriv ℝ k g_r z =
                ∫ t : Cartesian, bumpKernel (E := Cartesian) r hr t •
                  Jg.jet k (z + shiftVec - t) := by
            intro z hz hz11
            rw [hIterEq k le_rfl z]
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            by_cases ht : t ∈ closedBall (0 : Cartesian) r
            · rw [hJetExtEq k le_rfl (z + shiftVec - t) (hShiftMem z hz hz11 t ht)]
            · have hKt : bumpKernel (E := Cartesian) r hr t = 0 :=
                image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
              simp [hKt]
          rw [hEqSide x hx hx11, hEqSide y hy hy11]
          have hIntX : Integrable (fun t : Cartesian =>
              bumpKernel (E := Cartesian) r hr t • Jg.jet k (x + shiftVec - t)) volume :=
            integrable_bumpKernel_smul hr
              ((Jg.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
                fun t ht => subset_closure (hShiftMem x hx hx11 t ht))
          have hIntY : Integrable (fun t : Cartesian =>
              bumpKernel (E := Cartesian) r hr t • Jg.jet k (y + shiftVec - t)) volume :=
            integrable_bumpKernel_smul hr
              ((Jg.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
                fun t ht => subset_closure (hShiftMem y hy hy11 t ht))
          rw [← integral_sub hIntX hIntY]
          have hSubEq : (fun t : Cartesian =>
              bumpKernel (E := Cartesian) r hr t • Jg.jet k (x + shiftVec - t) -
                bumpKernel (E := Cartesian) r hr t • Jg.jet k (y + shiftVec - t)) =
              fun t : Cartesian => bumpKernel (E := Cartesian) r hr t •
                (Jg.jet k (x + shiftVec - t) - Jg.jet k (y + shiftVec - t)) := by
            ext t; rw [smul_sub]
          rw [hSubEq]
          have hContDiff : ContinuousOn
              (fun t : Cartesian =>
                Jg.jet k (x + shiftVec - t) - Jg.jet k (y + shiftVec - t))
              (closedBall (0 : Cartesian) r) :=
            ((Jg.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
              fun t ht => subset_closure (hShiftMem x hx hx11 t ht)).sub
              ((Jg.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
                fun t ht => subset_closure (hShiftMem y hy hy11 t ht))
          refine norm_integral_bumpKernel_smul_le hr
            (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)) hContDiff fun t ht => ?_
          have hDistT : dist (x + shiftVec - t) (y + shiftVec - t) = dist x y := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1; module
          have hEst := hModL (x + shiftVec - t) (subset_closure (hShiftMem x hx hx11 t ht))
            (y + shiftVec - t) (subset_closure (hShiftMem y hy hy11 t ht))
            (by simpa [hDistT] using hDistLtL)
          simpa [hDistT] using hEst
      exact (norm_sub_le _ _).trans (by linarith)
  · simp [Finset.sum_const, Finset.card_range, M_target]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 2))) + ε / 2
        ≤ ((k : ℝ) + 2) * (ε / (2 * ((k : ℝ) + 2))) + ε / 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl
      _ = ε := by field_simp [hk2.ne']; ring

/-- Full Hölder approximation of supported little Hölder data by mollification. -/
lemma holderData_and_littleData_mollify
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {β Bb : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {b : E → F}
    (hbSupp : ∀ z' : E, (2 : ℝ) ≤ ‖z'‖ → b z' = 0)
    (hbHold : HolderData (ball (0 : E) 3) b k β Bb)
    (hbLit : LittleData (ball (0 : E) 3) b k β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b_ε : E → F,
      ContDiff ℝ ∞ b_ε ∧
      HasCompactSupport b_ε ∧
      (∀ z' : E, (5 / 2 : ℝ) ≤ ‖z'‖ → b_ε z' = 0) ∧
      (∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧
        HolderData (ball (0 : E) 3) b_ε j β B_j ∧
        LittleData (ball (0 : E) 3) b_ε j β) ∧
      HolderData (ball (0 : E) 3) (fun z' => b z' - b_ε z') k β ε := by
  obtain ⟨Jb, hBud, hLit⟩ := holderBudget_and_littleTop_of hbHold hbLit
  rcases hBud with ⟨M, H, hBd, hSum⟩
  have hBb_nn : 0 ≤ Bb := by
    have hMsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_nonneg fun j hj =>
        hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linarith [hBd.H_nonneg]
  have hb_cd : ContDiff ℝ k b := by
    rw [contDiff_iff_contDiffAt]
    intro z'
    by_cases hz : ‖z'‖ < 3
    · exact Jb.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    · have hz_gt : (2 : ℝ) < ‖z'‖ := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (not_lt.mp hz)
      have hOpen_out : IsOpen (closedBall (0 : E) 2)ᶜ := isClosed_closedBall.isOpen_compl
      have hz_out : z' ∈ (closedBall (0 : E) 2)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff]; exact not_le.mpr hz_gt
      have hEv0 : b =ᶠ[𝓝 z'] 0 := by
        filter_upwards [hOpen_out.mem_nhds hz_out] with w hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        exact hbSupp w hw.le
      exact contDiffAt_const.congr_of_eventuallyEq hEv0
  obtain ⟨δ_L, hδ_L, hModL⟩ := hLit (ε / 4) (by positivity)
  let ρ : ℝ := min (1 / 8) δ_L
  have hρ_pos : 0 < ρ := lt_min (by norm_num) hδ_L
  have hρ_le_8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρ_le_L : ρ ≤ δ_L := min_le_right _ _
  let M_target : ℝ := ε / (2 * ((k : ℝ) + 2))
  let η_target : ℝ := min M_target ((ε / 4) * ρ ^ β)
  have hM_target_pos : 0 < M_target := by positivity
  have hη_target_pos : 0 < η_target :=
    lt_min hM_target_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hρ_pos β))
  let ratio : ℝ := min (1 / 2) (η_target / (Bb + 1))
  have hRatio_pos : 0 < ratio := lt_min (by norm_num) (div_pos hη_target_pos (by positivity))
  let r : ℝ := min (1 / 24) (ratio ^ (1 / β))
  have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos hRatio_pos _)
  have hr_le_24 : r ≤ 1 / 24 := min_le_left _ _
  have hr_le_1 : r ≤ 1 := by linarith
  have hModErr_le : (Bb + 1) * r ^ β ≤ η_target := by
    have hr_le : r ≤ ratio ^ (1 / β) := min_le_right _ _
    have hPow_le : r ^ β ≤ (ratio ^ (1 / β)) ^ β := Real.rpow_le_rpow hr.le hr_le hβ₀.le
    have hRP : (ratio ^ (1 / β)) ^ β = ratio := by
      rw [← Real.rpow_mul hRatio_pos.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have hrβ : r ^ β ≤ η_target / (Bb + 1) :=
      (hPow_le.trans_eq hRP).trans (min_le_right (1 / 2) (η_target / (Bb + 1)))
    calc (Bb + 1) * r ^ β ≤ (Bb + 1) * (η_target / (Bb + 1)) :=
          mul_le_mul_of_nonneg_left hrβ (by positivity)
      _ = η_target := by field_simp [show Bb + 1 ≠ 0 by positivity]
  let b_r : E → F := mollify volume (bumpKernel (E := E) r hr) b
  have hbr_cd : ContDiff ℝ ∞ b_r :=
    contDiff_mollify volume (bumpKernel_contDiff r hr) (bumpKernel_hasCompactSupport r hr)
      hb_cd.continuous.locallyIntegrable
  have hbr_vanish_94 : ∀ z' : E, (9 / 4 : ℝ) ≤ ‖z'‖ → b_r z' = 0 := by
    intro z' hz'
    dsimp [b_r]
    rw [mollify_bump_eq_translate_integral hr z']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => show _ = (0 : F) from ?_)
    dsimp only
    by_cases ht : t ∈ closedBall (0 : E) r
    · have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
      have hGe2 : (2 : ℝ) ≤ ‖z' - t‖ := by
        linarith [norm_sub_norm_le z' t]
      rw [hbSupp (z' - t) hGe2, smul_zero]
    · have hKt : bumpKernel (E := E) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      simp [hKt]
  have hbr_vanish : ∀ z' : E, (5 / 2 : ℝ) ≤ ‖z'‖ → b_r z' = 0 := fun z' hz' =>
    hbr_vanish_94 z' (by linarith)
  have hbr_tsupp : tsupport b_r ⊆ closedBall (0 : E) (5 / 2) := by
    refine closure_minimal (fun z' hz' => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    exact hz' (hbr_vanish z' (not_le.mp hGt).le)
  have hbr_supp : HasCompactSupport b_r :=
    (isCompact_closedBall (0 : E) (5 / 2)).of_isClosed_subset (isClosed_tsupport b_r)
      hbr_tsupp
  have hShiftMem : ∀ z ∈ closure (ball (0 : E) 3), ‖z‖ < 11 / 4 →
      ∀ t ∈ closedBall (0 : E) r, z - t ∈ ball (0 : E) 3 := by
    intro z _ hzNorm t ht
    have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
    rw [mem_ball_zero_iff]
    calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le _ _
      _ < 11 / 4 + r := by linarith
      _ ≤ 3 := by linarith
  have hJetB_eq : ∀ m ≤ k, ∀ w ∈ ball (0 : E) 3,
      iteratedFDeriv ℝ m b w = Jb.jet m w := by
    intro m hm w hw
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_ball hw, ← Jb.agree m hm hw]
  have hJetDiffLe : ∀ m ≤ k, ∀ z' ∈ closure (ball (0 : E) 3),
      ‖Jb.jet m z' - iteratedFDeriv ℝ m b_r z'‖ ≤ η_target := by
    intro m hm z' hz'
    rw [iteratedFDeriv_mollify_bump_eq hr hb_cd m hm z', mollify_bump_eq_translate_integral hr z']
    by_cases hzSmall : ‖z'‖ < 5 / 2
    · have hz11 : ‖z'‖ < 11 / 4 := by linarith
      have hContH : ContinuousOn (fun t : E => Jb.jet m z' - Jb.jet m (z' - t))
          (closedBall (0 : E) r) :=
        continuousOn_const.sub ((Jb.continuous m hm).comp
          (continuous_const.sub continuous_id).continuousOn
          fun t ht => subset_closure (hShiftMem z' hz' hz11 t ht))
      have hEqInt : ∫ t : E, bumpKernel (E := E) r hr t •
            iteratedFDeriv ℝ m b (z' - t) =
          ∫ t : E, bumpKernel (E := E) r hr t • Jb.jet m (z' - t) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : t ∈ closedBall (0 : E) r
        · rw [hJetB_eq m hm (z' - t) (hShiftMem z' hz' hz11 t ht)]
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      have hConstInt : Jb.jet m z' =
          ∫ t : E, bumpKernel (E := E) r hr t • Jb.jet m z' := by
        rw [integral_smul_const, bumpKernel_integral, one_smul]
      rw [hEqInt]
      conv_lhs => arg 1; arg 1; rw [hConstInt]
      have hInt1 : Integrable (fun t : E => bumpKernel (E := E) r hr t • Jb.jet m z')
          volume := integrable_bumpKernel_smul hr continuousOn_const
      have hInt2 : Integrable (fun t : E => bumpKernel (E := E) r hr t •
          Jb.jet m (z' - t)) volume :=
        integrable_bumpKernel_smul hr ((Jb.continuous m hm).comp
          (continuous_const.sub continuous_id).continuousOn
          fun t ht => subset_closure (hShiftMem z' hz' hz11 t ht))
      rw [← integral_sub hInt1 hInt2]
      have hSubSmul : (fun t : E => bumpKernel (E := E) r hr t • Jb.jet m z' -
            bumpKernel (E := E) r hr t • Jb.jet m (z' - t)) =
          fun t : E => bumpKernel (E := E) r hr t • (Jb.jet m z' - Jb.jet m (z' - t)) := by
        ext t; rw [smul_sub]
      rw [hSubSmul]
      refine (norm_integral_bumpKernel_smul_le hr (by positivity) hContH fun t ht => ?_).trans
        hModErr_le
      have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
      have hDistXZ : dist z' (z' - t) ≤ r := by
        rw [dist_eq_norm, sub_sub_cancel]; exact htN
      have hztClos : z' - t ∈ closure (ball (0 : E) 3) :=
        subset_closure (hShiftMem z' hz' hz11 t ht)
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · have hH_le : H ≤ Bb := by
          have hMsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), M j :=
            Finset.sum_nonneg fun j hj =>
              hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith
        have hPow : dist z' (z' - t) ^ β ≤ r ^ β :=
          Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀.le
        by_cases hne : z' = z' - t
        · rw [← hne, sub_self, norm_zero]; positivity
        · calc ‖Jb.jet m z' - Jb.jet m (z' - t)‖
              ≤ H * dist z' (z' - t) ^ β := hBd.increment_le z' hz' _ hztClos hne
            _ ≤ Bb * r ^ β := mul_le_mul hH_le hPow (Real.rpow_nonneg dist_nonneg _) hBb_nn
            _ ≤ (Bb + 1) * r ^ β :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _)
      · have hLip := norm_jet_sub_le_lipschitz_of_convex (convex_ball (0 : E) 3) Jb hBd
          hmlt hz' hztClos
        have hM_le : M (m + 1) ≤ Bb := by
          have hSingle : M (m + 1) ≤ ∑ j ∈ Finset.range (k + 1), M j :=
            Finset.single_le_sum
              (fun j hj => hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
              (Finset.mem_range.mpr (by omega))
          linarith [hBd.H_nonneg]
        have hPowr : r ≤ r ^ β := le_rpow_of_le_one hr.le hr_le_1 hβ₀.le hβ₁.le
        calc ‖Jb.jet m z' - Jb.jet m (z' - t)‖
            ≤ M (m + 1) * dist z' (z' - t) := hLip
          _ ≤ Bb * r := mul_le_mul hM_le hDistXZ dist_nonneg hBb_nn
          _ ≤ Bb * r ^ β := mul_le_mul_of_nonneg_left hPowr hBb_nn
          _ ≤ (Bb + 1) * r ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _)
    · have hzGe : (5 / 2 : ℝ) ≤ ‖z'‖ := not_lt.mp hzSmall
      have hbSupp' : ∀ w ∈ ball (0 : E) 3, (2 : ℝ) < ‖w‖ → b w = 0 :=
        fun w _ hwGt => hbSupp w hwGt.le
      have hJ0 : Jb.jet m z' = 0 :=
        closedPatchJets_jet_eq_zero_of_gt_radius isOpen_ball Jb hbSupp' hm hz' (by linarith)
      have hBr0 : ∫ t : E, bumpKernel (E := E) r hr t •
            iteratedFDeriv ℝ m b (z' - t) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t =>
          show _ = (0 : SpatialJet E F m) from ?_)
        dsimp only
        by_cases ht : t ∈ closedBall (0 : E) r
        · have htN : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
          have hGt2 : (2 : ℝ) < ‖z' - t‖ := by linarith [norm_sub_norm_le z' t]
          have hOpenOut : IsOpen (closedBall (0 : E) 2)ᶜ := isClosed_closedBall.isOpen_compl
          have hEv0 : b =ᶠ[𝓝 (z' - t)] (0 : E → F) := by
            filter_upwards [hOpenOut.mem_nhds (by
              rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hGt2)] with w hw
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
            exact hbSupp w hw.le
          have hIt0 : iteratedFDeriv ℝ m b (z' - t) = 0 := by
            rw [iteratedFDeriv_eq_of_eventuallyEq hEv0 m]
            change iteratedFDeriv ℝ m (fun _ : E => (0 : F)) _ = 0
            simp [iteratedFDeriv_fun_zero]
          rw [hIt0, smul_zero]
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      rw [hJ0, hBr0, sub_zero, norm_zero]
      exact hη_target_pos.le
  let Jbr : ClosedPatchJets (ball (0 : E) 3) b_r k :=
    { isOpen := isOpen_ball
      contDiffOn := (hbr_cd.of_le (by simp)).contDiffOn
      jet := fun m => iteratedFDeriv ℝ m b_r
      agree := fun m _ z' hz' => (iteratedFDerivWithin_of_isOpen m isOpen_ball hz').symm
      continuous := fun _ _ => (hbr_cd.continuous_iteratedFDeriv (by simp)).continuousOn }
  have hDiffEq : EqOn (fun z' => b z' + (-ContinuousLinearMap.id ℝ F) (b_r z'))
      (fun z' => b z' - b_r z') (ball (0 : E) 3) := fun z' _ => by
    simp [sub_eq_add_neg]
  let Jdiff : ClosedPatchJets (ball (0 : E) 3) (fun z' => b z' - b_r z') k :=
    (closedPatchJetsAdd Jb (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ F) Jbr)).transfer
      hDiffEq
  have hJdiff_eq : ∀ m z', Jdiff.jet m z' = Jb.jet m z' - iteratedFDeriv ℝ m b_r z' :=
    fun m z' => jet_add_neg_eq (Jb.jet m z') (iteratedFDeriv ℝ m b_r z')
  refine ⟨b_r, hbr_cd, hbr_supp, hbr_vanish,
    fun j => holderData_and_littleData_of_contDiff_compactSupport isOpen_ball
      (convex_ball (0 : E) 3) hbr_cd hbr_supp hβ₀ hβ₁ j, ?_⟩
  refine ⟨Jdiff, fun _ => M_target, ε / 2, ⟨fun _ _ => hM_target_pos.le, by positivity, ?_, ?_⟩, ?_⟩
  · intro m hm z' hz'
    rw [hJdiff_eq m z']
    exact (hJetDiffLe m hm z' hz').trans (min_le_left _ _)
  · intro x hx y hy _
    rw [hJdiff_eq k x, hJdiff_eq k y]
    by_cases hLarge : ρ ≤ dist x y
    · have hX := (hJetDiffLe k le_rfl x hx).trans (min_le_right M_target ((ε / 4) * ρ ^ β))
      have hY := (hJetDiffLe k le_rfl y hy).trans (min_le_right M_target ((ε / 4) * ρ ^ β))
      have hPow : ρ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hρ_pos.le hLarge hβ₀.le
      calc ‖(Jb.jet k x - iteratedFDeriv ℝ k b_r x) -
              (Jb.jet k y - iteratedFDeriv ℝ k b_r y)‖
          ≤ ‖Jb.jet k x - iteratedFDeriv ℝ k b_r x‖ +
              ‖Jb.jet k y - iteratedFDeriv ℝ k b_r y‖ := norm_sub_le _ _
        _ ≤ 2 * ((ε / 4) * ρ ^ β) := by linarith
        _ = (ε / 2) * ρ ^ β := by ring
        _ ≤ (ε / 2) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (by positivity)
    · have hDistLt : dist x y < ρ := not_le.mp hLarge
      have hDistLtL : dist x y < δ_L := hDistLt.trans_le hρ_le_L
      have hDistLt8 : dist x y < 1 / 8 := hDistLt.trans_le hρ_le_8
      have hEqSplit : (Jb.jet k x - iteratedFDeriv ℝ k b_r x) -
            (Jb.jet k y - iteratedFDeriv ℝ k b_r y) =
          (Jb.jet k x - Jb.jet k y) -
            (iteratedFDeriv ℝ k b_r x - iteratedFDeriv ℝ k b_r y) := by abel
      rw [hEqSplit]
      have hPiece1 : ‖Jb.jet k x - Jb.jet k y‖ ≤ (ε / 4) * dist x y ^ β :=
        hModL x hx y hy hDistLtL
      have hPiece2 : ‖iteratedFDeriv ℝ k b_r x - iteratedFDeriv ℝ k b_r y‖ ≤
          (ε / 4) * dist x y ^ β := by
        have hGrad0 : ∀ z : E, (5 / 2 : ℝ) ≤ ‖z‖ → iteratedFDeriv ℝ k b_r z = 0 := by
          intro z hz
          have hOpenOut : IsOpen (closedBall (0 : E) (9 / 4))ᶜ :=
            isClosed_closedBall.isOpen_compl
          have hzOut : z ∈ (closedBall (0 : E) (9 / 4))ᶜ := by
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
            linarith
          have hEv0 : b_r =ᶠ[𝓝 z] (0 : E → F) := by
            filter_upwards [hOpenOut.mem_nhds hzOut] with w hw
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
            exact hbr_vanish_94 w hw.le
          rw [iteratedFDeriv_eq_of_eventuallyEq hEv0 k]
          change iteratedFDeriv ℝ k (fun _ : E => (0 : F)) z = 0
          simp [iteratedFDeriv_fun_zero]
        by_cases hBothFar : (5 / 2 : ℝ) ≤ ‖x‖ ∧ (5 / 2 : ℝ) ≤ ‖y‖
        · rw [hGrad0 x hBothFar.1, hGrad0 y hBothFar.2, sub_zero, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
        · have hx11 : ‖x‖ < 11 / 4 := by
            rw [not_and_or, not_le, not_le] at hBothFar
            rcases hBothFar with hxLt | hyLt
            · linarith
            · have hxyN : ‖x - y‖ < 1 / 8 := by simpa [dist_eq_norm] using hDistLt8
              linarith [norm_sub_norm_le x y]
          have hy11 : ‖y‖ < 11 / 4 := by
            rw [not_and_or, not_le, not_le] at hBothFar
            rcases hBothFar with hxLt | hyLt
            · have hyxN : ‖y - x‖ < 1 / 8 := by
                rw [dist_eq_norm, norm_sub_rev] at hDistLt8
                exact hDistLt8
              linarith [norm_sub_norm_le y x]
            · linarith
          have hEqSide : ∀ z ∈ closure (ball (0 : E) 3), ‖z‖ < 11 / 4 →
              iteratedFDeriv ℝ k b_r z =
                ∫ t : E, bumpKernel (E := E) r hr t • Jb.jet k (z - t) := by
            intro z hz hz11
            rw [iteratedFDeriv_mollify_bump_eq hr hb_cd k le_rfl z,
              mollify_bump_eq_translate_integral hr z]
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            by_cases ht : t ∈ closedBall (0 : E) r
            · rw [hJetB_eq k le_rfl (z - t) (hShiftMem z hz hz11 t ht)]
            · have hKt : bumpKernel (E := E) r hr t = 0 :=
                image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
              simp [hKt]
          rw [hEqSide x hx hx11, hEqSide y hy hy11]
          have hIntX : Integrable (fun t : E =>
              bumpKernel (E := E) r hr t • Jb.jet k (x - t)) volume :=
            integrable_bumpKernel_smul hr ((Jb.continuous k le_rfl).comp
              (continuous_const.sub continuous_id).continuousOn
              fun t ht => subset_closure (hShiftMem x hx hx11 t ht))
          have hIntY : Integrable (fun t : E =>
              bumpKernel (E := E) r hr t • Jb.jet k (y - t)) volume :=
            integrable_bumpKernel_smul hr ((Jb.continuous k le_rfl).comp
              (continuous_const.sub continuous_id).continuousOn
              fun t ht => subset_closure (hShiftMem y hy hy11 t ht))
          rw [← integral_sub hIntX hIntY]
          have hSubEq : (fun t : E => bumpKernel (E := E) r hr t • Jb.jet k (x - t) -
                bumpKernel (E := E) r hr t • Jb.jet k (y - t)) =
              fun t : E => bumpKernel (E := E) r hr t •
                (Jb.jet k (x - t) - Jb.jet k (y - t)) := by
            ext t; rw [smul_sub]
          rw [hSubEq]
          have hContDiff : ContinuousOn
              (fun t : E => Jb.jet k (x - t) - Jb.jet k (y - t))
              (closedBall (0 : E) r) :=
            ((Jb.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
              fun t ht => subset_closure (hShiftMem x hx hx11 t ht)).sub
              ((Jb.continuous k le_rfl).comp (continuous_const.sub continuous_id).continuousOn
                fun t ht => subset_closure (hShiftMem y hy hy11 t ht))
          refine norm_integral_bumpKernel_smul_le hr
            (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)) hContDiff fun t ht => ?_
          have hDistT : dist (x - t) (y - t) = dist x y := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1; module
          have hEst := hModL (x - t) (subset_closure (hShiftMem x hx hx11 t ht))
            (y - t) (subset_closure (hShiftMem y hy hy11 t ht))
            (by simpa [hDistT] using hDistLtL)
          simpa [hDistT] using hEst
      exact (norm_sub_le _ _).trans (by linarith)
  · simp [Finset.sum_const, Finset.card_range, M_target]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 2))) + ε / 2
        ≤ ((k : ℝ) + 2) * (ε / (2 * ((k : ℝ) + 2))) + ε / 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl
      _ = ε := by field_simp [hk2.ne']; ring

/-- Cut off a little Hölder graph in the normalized wall coordinates and mollify
it with convergence in the full Hölder norm on the common transverse ball. -/
lemma exists_smooth_normalized_littleGraph
    {j : ℕ} {β B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {a : Transverse → ℝ}
    (ha : HolderData (ball (0 : Transverse) 3) a j β B)
    (ha_little : LittleData (ball (0 : Transverse) 3) a j β) :
    ∃ (a_ext : Transverse → ℝ) (a_n : ℕ → Transverse → ℝ) (B_ext : ℝ),
      0 ≤ B_ext ∧ ContDiff ℝ j a_ext ∧ HasCompactSupport a_ext ∧
      EqOn a_ext a (closedBall (0 : Transverse) 1) ∧
      (∀ n, ContDiff ℝ ∞ (a_n n)) ∧ (∀ n, HasCompactSupport (a_n n)) ∧
      (∀ n, HolderData (ball (0 : Transverse) 3) (a_n n) j β B_ext) ∧
      (∀ n, HolderData (ball (0 : Transverse) 3)
        (fun x => a_ext x - a_n n x) j β (1 / ((n : ℝ) + 1))) := by
  classical
  let χ : ContDiffBump (0 : Transverse) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let a_ext : Transverse → ℝ := fun x => χ x * a x
  have hSupp : tsupport a_ext ⊆ tsupport (χ : Transverse → ℝ) :=
    tsupport_mul_subset_left
  have hSuppχ : tsupport (χ : Transverse → ℝ) ⊆ ball (0 : Transverse) 3 := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [χ])
  have ha_ext_cd : ContDiff ℝ j a_ext := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : Transverse) 3
    · exact ((χ.contDiff : ContDiff ℝ j χ).contDiffAt).mul
        (ha.choose.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hNot : x ∉ tsupport a_ext := fun h => hx (hSuppχ (hSupp h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hNot)
  have ha_ext_cs : HasCompactSupport a_ext :=
    IsCompact.of_isClosed_subset χ.hasCompactSupport (isClosed_tsupport _) hSupp
  have ha_ext_eq : EqOn a_ext a (closedBall (0 : Transverse) 1) := by
    intro x hx
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall hx
    simp [a_ext, hχ1]
  have ha_ext_supp : ∀ x : Transverse, (2 : ℝ) ≤ ‖x‖ → a_ext x = 0 := by
    intro x hx
    have hχ0 : χ x = 0 := Function.notMem_support.mp fun hs => by
      rw [χ.support_eq, mem_ball_zero_iff] at hs
      exact (not_lt_of_ge ((by norm_num : (3 / 2 : ℝ) ≤ 2).trans hx)) hs
    simp [a_ext, hχ0]
  obtain ⟨Bχ, _, hχ, hχ_little⟩ := holderData_and_littleData_of_contDiff_compactSupport
    (isOpen_ball : IsOpen (ball (0 : Transverse) 3)) (convex_ball _ _)
    χ.contDiff χ.hasCompactSupport hβ₀ hβ₁ j
  obtain ⟨C, hC, hBil⟩ := holderData_bilinear (E := Transverse) j
  let mulL : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hNorm : ∀ x y : ℝ, ‖mulL x y‖ ≤ 1 * ‖x‖ * ‖y‖ := fun x y => by
    simp [mulL, norm_mul]
  have hExt : HolderData (ball (0 : Transverse) 3) a_ext j β (C * 1 * Bχ * B) :=
    holderData_congr (fun _ _ => rfl)
      (hBil mulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁.le hχ ha)
  have hExt_little : LittleData (ball (0 : Transverse) 3) a_ext j β :=
    littleData_congr (fun _ _ => rfl)
      (littleData_bilinear j mulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁
        hχ ha hχ_little ha_little)
  have hEach (n : ℕ) : ∃ an : Transverse → ℝ, ContDiff ℝ ∞ an ∧
      HasCompactSupport an ∧ HolderData (ball (0 : Transverse) 3)
        (fun x => a_ext x - an x) j β (1 / ((n : ℝ) + 1)) := by
    obtain ⟨an, han, hcs, _, _, hDiff⟩ :=
      holderData_and_littleData_mollify hβ₀ hβ₁ ha_ext_supp hExt hExt_little
        (show 0 < (1 / ((n : ℝ) + 1)) by positivity)
    exact ⟨an, han, hcs, hDiff⟩
  choose a_n hSmooth hComp hDif using hEach
  let B_ext := C * 1 * Bχ * B + 1
  have hB := holderBudget_nonneg hExt.choose_spec
  refine ⟨a_ext, a_n, B_ext, by dsimp only [B_ext]; linarith,
    ha_ext_cd, ha_ext_cs, ha_ext_eq, hSmooth, hComp, ?_, hDif⟩
  intro n
  exact holderData_mono
    (holderData_congr (fun x _ => sub_sub_cancel (a_ext x) (a_n n x)) (holderData_sub hExt (hDif n)))
    (add_le_add le_rfl
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)))


/-- For a supported inner volume datum, reflect the matching boundary jets
first, then mollify in the full Hölder norm. -/
lemma exists_supported_halfSpace_little_mollify
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {R₀ r₀ r β B : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀)
    (hr₀R₀ : r₀ < R₀) (hr₀₂ : r₀ < 2) (hr₃ : r ≤ 3)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hJ : HolderBudget J β B) (hLittle : LittleTop J β)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∃ B_full : ℝ, 0 ≤ B_full ∧ ∃ f_n : ℕ → Cartesian → F,
      (∀ n, ContDiff ℝ ∞ (f_n n)) ∧
      (∀ n, HasCompactSupport (f_n n)) ∧
      (∀ n, HolderData (ball (0 : Cartesian) 3) (f_n n) k β B_full) ∧
      (∀ n, HolderData (halfSpace ∩ ball (0 : Cartesian) r)
        (fun x => f x - f_n n x) k β (1 / ((n : ℝ) + 1))) := by
  classical
  let f_ext := hestenesPatchExtend k J
  obtain ⟨C, _, hExt⟩ := hestenesPatchExtend_contDiff_holder_uniform (F := F)
    k hR₀ hr₀ hr₀R₀ hβ₀ hβ₁
  obtain ⟨_, _, hSupp, hAgree, hHold⟩ := hExt J hJ hfSupp
  have hF : HolderData (ball (0 : Cartesian) 3) f_ext k β (C * B) :=
    hHold 3 (by norm_num)
  have hL : LittleData (ball (0 : Cartesian) 3) f_ext k β :=
    hestenesPatchExtend_littleData hR₀ hr₀ hr₀R₀ hβ₀ hβ₁ J hJ hLittle hfSupp
  have hZero : ∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → f_ext x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp (hSupp hs)))
      (hr₀₂.trans_le hx)
  have hEach (n : ℕ) : ∃ u : Cartesian → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      HolderData (ball (0 : Cartesian) 3) (fun x => f_ext x - u x) k β (1 / ((n : ℝ) + 1)) := by
    obtain ⟨u, hu, hcs, _, _, hD⟩ := holderData_and_littleData_mollify hβ₀ hβ₁ hZero hF hL
      (show 0 < (1 / ((n : ℝ) + 1)) by positivity)
    exact ⟨u, hu, hcs, hD⟩
  choose f_n hSmooth hCompact hDiff using hEach
  have hCB : 0 ≤ C * B := holderBudget_nonneg hF.choose_spec
  refine ⟨C * B + 1, by linarith, f_n, hSmooth, hCompact, ?_, ?_⟩
  · intro n
    exact holderData_mono
      (holderData_congr (fun x _ => sub_sub_cancel (f_ext x) (f_n n x))
        (holderData_sub hF (hDiff n)))
      (add_le_add le_rfl
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
          (by positivity)))
  · intro n
    have hSub : halfSpace ∩ ball (0 : Cartesian) r ⊆ ball (0 : Cartesian) 3 :=
      inter_subset_right.trans (ball_subset_ball hr₃)
    exact holderData_congr (fun x hx => congrArg (fun y => y - f_n n x) (hAgree x hx.1))
      (holderData_restrict (isOpen_halfSpace.inter isOpen_ball) hSub (hDiff n))


private lemma stress_add_linear (η p₁ p₂ : ℝ) (G₁ G₂ : Tensor) :
    stress η (p₁ + p₂) (G₁ + G₂) = stress η p₁ G₁ + stress η p₂ G₂ := by
  ext v i
  simp only [stress, strain, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma divergenceOf_add (A B : Tensor) :
    divergenceOf (A + B) = divergenceOf A + divergenceOf B := by
  simp [divergenceOf, Finset.sum_add_distrib]

private lemma memLp_two_halfSpace_inter_ball_of_continuousOn {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : Cartesian → G}
    (hu_cont : ContinuousOn u closedHalfSpace)
    (hu_meas : AEStronglyMeasurable u (volume.restrict halfSpace))
    (R : ℝ) (_hR : 0 < R) :
    MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) := by
  have hK : IsCompact (closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
    (isCompact_closedBall (0 : Cartesian) R).inter_left isClosed_closedHalfSpace_local
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu_cont.mono inter_subset_left)
  let M' : ℝ := max 0 M
  have hAeBd : ∀ᵐ x ∂volume.restrict (halfSpace ∩ ball (0 : Cartesian) R), ‖u x‖ ≤ M' := by
    refine (ae_restrict_mem (isOpen_halfSpace.measurableSet.inter measurableSet_ball)).mono
      fun x hx => ?_
    exact (hM x ⟨(le_of_lt (show 0 < x 2 from hx.1) : x ∈ closedHalfSpace),
      ball_subset_closedBall hx.2⟩).trans (le_max_right _ _)
  have hELp := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAeBd
  refine ⟨hu_meas.mono_set inter_subset_left, hELp.trans_lt ?_⟩
  have hMeasFin : (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hMeasFin.ne)
    ENNReal.ofReal_lt_top

private lemma halfSpace_holder_compact_data_meas_bound {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {m : ℕ} {β Bg : ℝ}
    (hgHold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) g m β Bg)
    (hgSupp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → g x = 0) :
    AEStronglyMeasurable g (volume.restrict halfSpace) ∧
      0 ≤ Bg ∧ ∀ x ∈ halfSpace, ‖g x‖ ≤ Bg := by
  obtain ⟨Jg, M, H, hBd, hSum⟩ := hgHold
  have hM0_le : M 0 ≤ Bg := by
    have hMsum_le : M 0 ≤ ∑ j ∈ Finset.range (m + 1), M j :=
      Finset.single_le_sum (fun j hj => hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    linarith [hBd.H_nonneg]
  have hBg_nn : 0 ≤ Bg := (hBd.M_nonneg 0 (Nat.zero_le m)).trans hM0_le
  have hBdG : ∀ x ∈ halfSpace, ‖g x‖ ≤ Bg := by
    intro x hx
    by_cases hxN : ‖x‖ < 5 / 2
    · have hxMem : x ∈ halfSpace ∩ ball (0 : Cartesian) 3 := ⟨hx, mem_ball_zero_iff.mpr (by linarith)⟩
      rw [← Jg.value_eq hxMem]
      have hV : ‖Jg.value x‖ = ‖Jg.jet 0 x‖ := by
        change ‖Jg.jet 0 x Fin.elim0‖ = ‖Jg.jet 0 x‖
        refine le_antisymm ?_ ?_
        · exact (Jg.jet 0 x).le_opNorm Fin.elim0 |>.trans_eq (by simp)
        · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
          have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
          subst hv
          simp
      rw [hV]
      exact (hBd.jet_le 0 (Nat.zero_le m) x (subset_closure hxMem)).trans hM0_le
    · rw [hgSupp x hx (not_lt.mp hxN), norm_zero]
      exact hBg_nn
  have hG_meas : AEStronglyMeasurable g (volume.restrict halfSpace) := by
    let Q52 : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) (5 / 2)
    have hQ52_meas : MeasurableSet Q52 := isOpen_halfSpace.measurableSet.inter measurableSet_ball
    have hContV : ContinuousOn Jg.value Q52 := by
      intro x hx
      have hx3 : x ∈ closure (halfSpace ∩ ball (0 : Cartesian) 3) :=
        subset_closure ⟨hx.1, mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.2])⟩
      have hQ52_sub : Q52 ⊆ closure (halfSpace ∩ ball (0 : Cartesian) 3) := fun z hz =>
        subset_closure ⟨hz.1, mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.2])⟩
      have hAt : ContinuousWithinAt Jg.value (closure (halfSpace ∩ ball (0 : Cartesian) 3)) x :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) F
          Fin.elim0).continuous.continuousAt).comp_continuousWithinAt
            (Jg.continuous 0 (Nat.zero_le m) x hx3)
      exact hAt.mono hQ52_sub
    have hContG : ContinuousOn g Q52 := hContV.congr fun x hx =>
      (Jg.value_eq ⟨hx.1, mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.2])⟩).symm
    have hIndMeas : AEStronglyMeasurable (Q52.indicator g) (volume.restrict halfSpace) := by
      have hSubMeas : AEStronglyMeasurable g ((volume.restrict halfSpace).restrict Q52) := by
        rw [Measure.restrict_restrict_of_subset Set.inter_subset_left]
        exact hContG.aestronglyMeasurable hQ52_meas
      exact (aestronglyMeasurable_indicator_iff hQ52_meas).mpr hSubMeas
    refine hIndMeas.congr ?_
    filter_upwards [ae_restrict_mem isOpen_halfSpace.measurableSet] with x hx
    by_cases hxN : ‖x‖ < 5 / 2
    · have hxQ : x ∈ Q52 := ⟨hx, mem_ball_zero_iff.mpr hxN⟩
      exact Set.indicator_of_mem hxQ g
    · rw [Set.indicator_of_notMem (fun h => hxN (mem_ball_zero_iff.mp h.2)),
        hgSupp x hx (not_lt.mp hxN)]
  exact ⟨hG_meas, hBg_nn, hBdG⟩

private lemma halfSpace_subset_closedHalfSpace_local : halfSpace ⊆ closedHalfSpace :=
  fun _ hx => show (0 : ℝ) ≤ _ from le_of_lt hx

private lemma integrable_frobeniusPairing_compact_holder
    {Φ : Cartesian → Tensor} {m : ℕ} {β BΦ : ℝ}
    (hΦ_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ m β BΦ)
    (hΦ_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ x = 0)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun x : Cartesian => frobeniusPairing (Φ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) := by
  obtain ⟨hΦ_meas, _, hBd⟩ := halfSpace_holder_compact_data_meas_bound hΦ_hold hΦ_supp
  have hDψ_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
  have hDψ_supp : HasCompactSupport (fderiv ℝ ψ) := hψ_supp.fderiv ℝ
  have hMeas : AEStronglyMeasurable
      (fun x : Cartesian => frobeniusPairing (Φ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    have hΦj : AEStronglyMeasurable (fun x : Cartesian => Φ x (basis3 j))
        (volume.restrict halfSpace) :=
      (ContinuousLinearMap.apply ℝ Cartesian (basis3 j)).continuous.comp_aestronglyMeasurable
        hΦ_meas
    have hAj : AEStronglyMeasurable (fun x : Cartesian => fderiv ℝ ψ x (basis3 j))
        (volume.restrict halfSpace) :=
      ((ContinuousLinearMap.apply ℝ Cartesian (basis3 j)).continuous.comp
        hDψ_cont).aestronglyMeasurable
    exact hΦj.inner hAj
  have hDom : Integrable (fun x : Cartesian => (3 * BΦ) * ‖fderiv ℝ ψ x‖)
      (volume.restrict halfSpace) :=
    ((continuous_const.mul hDψ_cont.norm).integrable_of_hasCompactSupport
      hDψ_supp.norm.mul_left).integrableOn
  refine hDom.mono' hMeas ?_
  filter_upwards [ae_restrict_mem isOpen_halfSpace.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  calc |frobeniusPairing (Φ x) (fderiv ℝ ψ x)|
      ≤ 3 * ‖Φ x‖ * ‖fderiv ℝ ψ x‖ := Lemma05CurvedFlattening.norm_frobeniusPairing_le _ _
    _ ≤ 3 * BΦ * ‖fderiv ℝ ψ x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (hBd x hx) (by norm_num)

private lemma integrable_inner_compact_holder
    {f : Cartesian → Cartesian} {m : ℕ} {β Bf : ℝ}
    (hf_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f m β Bf)
    (hf_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f x = 0)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun x : Cartesian => ⟪f x, ψ x⟫_ℝ) (volume.restrict halfSpace) := by
  obtain ⟨hf_meas, _, hBd⟩ := halfSpace_holder_compact_data_meas_bound hf_hold hf_supp
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hDom : Integrable (fun x : Cartesian => Bf * ‖ψ x‖) (volume.restrict halfSpace) :=
    ((continuous_const.mul hψ_cont.norm).integrable_of_hasCompactSupport
      hψ_supp.norm.mul_left).integrableOn
  refine hDom.mono' (continuous_inner.comp_aestronglyMeasurable
      (hf_meas.prodMk hψ_cont.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem isOpen_halfSpace.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (f x) (ψ x)).trans
    (mul_le_mul_of_nonneg_right (hBd x hx) (norm_nonneg _))

private lemma integrable_plane_inner_compact_holder
    {b : Transverse → Cartesian} {m : ℕ} {β Bb : ℝ}
    (hb_hold : HolderData (ball (0 : Transverse) 3) b m β Bb)
    (hb_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b z' = 0)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ ∞ ψ) :
    Integrable (fun z' : Transverse => ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) volume := by
  obtain ⟨Jb, _⟩ := hb_hold
  have hb_cont : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro z'
    by_cases hz : ‖z'‖ < 3
    · exact Jb.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    · have hOpenOut : IsOpen (closedBall (0 : Transverse) (5 / 2))ᶜ :=
        isClosed_closedBall.isOpen_compl
      have hzOut : z' ∈ (closedBall (0 : Transverse) (5 / 2))ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith [not_lt.mp hz]
      have hEv0 : b =ᶠ[𝓝 z'] (0 : Transverse → Cartesian) := by
        filter_upwards [hOpenOut.mem_nhds hzOut] with w hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        exact hb_supp w hw.le
      exact continuousAt_const.congr hEv0.symm
  let toHalfLM : Transverse →ₗ[ℝ] Cartesian :=
    { toFun := fun z' => toHalfSpace z' 0
      map_add' := fun a₁ a₂ => by ext i; fin_cases i <;> simp [toHalfSpace]
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [toHalfSpace] }
  have hToHalf_cont : Continuous (fun z' : Transverse => toHalfSpace z' 0) :=
    toHalfLM.continuous_of_finiteDimensional
  have hCont : Continuous (fun z' : Transverse => ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) :=
    hb_cont.inner (hψ_cd.continuous.comp hToHalf_cont)
  have hSupp : HasCompactSupport (fun z' : Transverse => ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
    refine (isCompact_closedBall (0 : Transverse) (5 / 2)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun z' hz' => ?_) isClosed_closedBall)
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    exact hz' (by simp [hb_supp z' (not_le.mp hGt).le])
  exact hCont.integrable_of_hasCompactSupport hSupp

private lemma halfSpace_eq_of_same_weak {η : ℝ} (hη : 0 < η)
    {u₁ u₂ : Cartesian → Cartesian} {p₁ p₂ : Cartesian → ℝ}
    {Φ : Cartesian → Tensor} {m : ℕ} {β BΦ : ℝ}
    (hΦ_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ m β BΦ)
    (hΦ_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ x = 0)
    (hu₁_cd1 : ContDiffOn ℝ 1 u₁ halfSpace) (hu₂_cd1 : ContDiffOn ℝ 1 u₂ halfSpace)
    (hu₁_cont : ContinuousOn u₁ closedHalfSpace) (hu₂_cont : ContinuousOn u₂ closedHalfSpace)
    (hp₁_cont : ContinuousOn p₁ closedHalfSpace) (hp₂_cont : ContinuousOn p₂ closedHalfSpace)
    (hu₁_6 : MemLp u₁ 6 (volume.restrict halfSpace))
    (hu₂_6 : MemLp u₂ 6 (volume.restrict halfSpace))
    (hdu₁_2 : MemLp (fderiv ℝ u₁) 2 (volume.restrict halfSpace))
    (hdu₂_2 : MemLp (fderiv ℝ u₂) 2 (volume.restrict halfSpace))
    (hp₁_2 : MemLp p₁ 2 (volume.restrict halfSpace))
    (hp₂_2 : MemLp p₂ 2 (volume.restrict halfSpace))
    (hDiv : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u₁ x) = divergenceOf (fderiv ℝ u₂ x))
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ x) (fderiv ℝ ψ x) =
        ∫ x in halfSpace, frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ x) (fderiv ℝ ψ x)) :
    (∀ x ∈ halfSpace, u₁ x = u₂ x) ∧ (∀ x ∈ halfSpace, p₁ x = p₂ x) := by
  have hSubHS : halfSpace ⊆ closedHalfSpace := halfSpace_subset_closedHalfSpace_local
  refine halfSpace_energy_uniqueness_continuous hη
    (hu₁_cont.mono hSubHS) (hu₂_cont.mono hSubHS)
    (hp₁_cont.mono hSubHS) (hp₂_cont.mono hSubHS)
    (weakDerivative_of_contDiffOn_halfSpace hu₁_cd1)
    (weakDerivative_of_contDiffOn_halfSpace hu₂_cd1)
    ((ae_restrict_mem isOpen_halfSpace.measurableSet).mono fun x hx => hDiv x hx) ?_
    hdu₁_2 hdu₂_2 hp₁_2 hp₂_2
    (fun R hR => memLp_two_halfSpace_inter_ball_of_continuousOn hu₁_cont hu₁_6.1 R hR)
    (fun R hR => memLp_two_halfSpace_inter_ball_of_continuousOn hu₂_cont hu₂_6.1 R hR)
    ⟨1, zero_lt_one, hu₁_6.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)⟩
    ⟨1, zero_lt_one, hu₂_6.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)⟩
  intro ψ hψ_cd hψ_supp
  have hDψ_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
  have hDψ_supp : HasCompactSupport (fderiv ℝ ψ) := hψ_supp.fderiv ℝ
  have hDψ_2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
    (hDψ_cont.memLp_of_hasCompactSupport hDψ_supp).restrict halfSpace
  have hInt1 : Integrable (fun x => frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x))
      (fderiv ℝ ψ x)) (volume.restrict halfSpace) :=
    integrable_frobeniusPairing_flatQ (memLp_stress_halfSpace (η := η) hp₁_2 hdu₁_2) hDψ_2
  have hInt2 : Integrable (fun x => frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x))
      (fderiv ℝ ψ x)) (volume.restrict halfSpace) :=
    integrable_frobeniusPairing_flatQ (memLp_stress_halfSpace (η := η) hp₂_2 hdu₂_2) hDψ_2
  have hIntΦ : Integrable (fun x => frobeniusPairing (Φ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) :=
    integrable_frobeniusPairing_compact_holder hΦ_hold hΦ_supp hψ_cd hψ_supp
  have hEq := hMom ψ hψ_cd hψ_supp
  have hSplit1 : (fun x => frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ x)
      (fderiv ℝ ψ x)) =
      fun x => frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x)) (fderiv ℝ ψ x) +
        frobeniusPairing (Φ x) (fderiv ℝ ψ x) := by
    ext x; exact Lemma05CurvedFlattening.frobeniusPairing_add_left _ _ _
  have hSplit2 : (fun x => frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ x)
      (fderiv ℝ ψ x)) =
      fun x => frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x)) (fderiv ℝ ψ x) +
        frobeniusPairing (Φ x) (fderiv ℝ ψ x) := by
    ext x; exact Lemma05CurvedFlattening.frobeniusPairing_add_left _ _ _
  rw [hSplit1, hSplit2, integral_add hInt1 hIntΦ, integral_add hInt2 hIntΦ] at hEq
  linarith

private lemma halfSpace_sum_mom_eq {η β : ℝ}
    {m n : ℕ} {Bf₁ Bf₂ BΦ₁ BΦ₂ Bb₁ Bb₂ : ℝ}
    {f f₁ f₂ : Cartesian → Cartesian} {Φ Φ₁ Φ₂ : Cartesian → Tensor}
    {b b₁ b₂ : Transverse → Cartesian}
    (hf_eq : ∀ x ∈ halfSpace, f x = f₁ x + f₂ x)
    (hΦ_eq : ∀ x ∈ halfSpace, Φ x = Φ₁ x + Φ₂ x)
    (hb_eq : ∀ z' : Transverse, b z' = b₁ z' + b₂ z')
    (hf₁_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f₁ n β Bf₁)
    (hf₂_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f₂ m β Bf₂)
    (hf₁_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f₁ x = 0)
    (hf₂_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f₂ x = 0)
    (hΦ₁_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₁ (n + 1) β BΦ₁)
    (hΦ₂_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₂ (m + 1) β BΦ₂)
    (hΦ₁_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ₁ x = 0)
    (hΦ₂_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ₂ x = 0)
    (hb₁_hold : HolderData (ball (0 : Transverse) 3) b₁ (n + 1) β Bb₁)
    (hb₂_hold : HolderData (ball (0 : Transverse) 3) b₂ (m + 1) β Bb₂)
    (hb₁_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b₁ z' = 0)
    (hb₂_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b₂ z' = 0)
    {u₁ u₂ : Cartesian → Cartesian} {p₁ p₂ : Cartesian → ℝ}
    (hdu₁_2 : MemLp (fderiv ℝ u₁) 2 (volume.restrict halfSpace))
    (hdu₂_2 : MemLp (fderiv ℝ u₂) 2 (volume.restrict halfSpace))
    (hp₁_2 : MemLp p₁ 2 (volume.restrict halfSpace))
    (hp₂_2 : MemLp p₂ 2 (volume.restrict halfSpace))
    (hfderiv_sum : ∀ x ∈ halfSpace, fderiv ℝ (u₁ + u₂) x = fderiv ℝ u₁ x + fderiv ℝ u₂ x)
    (hMom₁ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f₁ x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ)
    (hMom₂ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f₂ x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) :
    ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
        ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ =
      ∫ x in halfSpace,
        frobeniusPairing (stress η ((p₁ + p₂) x) (fderiv ℝ (u₁ + u₂) x) + Φ x)
          (fderiv ℝ ψ x) := by
  intro ψ hψ_cd hψ_supp
  have hDψ_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
  have hDψ_supp : HasCompactSupport (fderiv ℝ ψ) := hψ_supp.fderiv ℝ
  have hDψ_2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
    (hDψ_cont.memLp_of_hasCompactSupport hDψ_supp).restrict halfSpace
  have hI_lhs1 : Integrable (fun x =>
      frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) := by
    have hS1 := integrable_frobeniusPairing_flatQ
      (memLp_stress_halfSpace (η := η) hp₁_2 hdu₁_2) hDψ_2
    have hΦ1 := integrable_frobeniusPairing_compact_holder hΦ₁_hold hΦ₁_supp hψ_cd hψ_supp
    have hAdd1 := hS1.add hΦ1
    rw [show (fun x => frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x)) =
        (fun x => frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x)) (fderiv ℝ ψ x) +
          frobeniusPairing (Φ₁ x) (fderiv ℝ ψ x)) from
      funext fun x => Lemma05CurvedFlattening.frobeniusPairing_add_left _ _ _]
    exact hAdd1
  have hI_lhs2 : Integrable (fun x =>
      frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) := by
    have hS2 := integrable_frobeniusPairing_flatQ
      (memLp_stress_halfSpace (η := η) hp₂_2 hdu₂_2) hDψ_2
    have hΦ2 := integrable_frobeniusPairing_compact_holder hΦ₂_hold hΦ₂_supp hψ_cd hψ_supp
    have hAdd2 := hS2.add hΦ2
    rw [show (fun x => frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x)) =
        (fun x => frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x)) (fderiv ℝ ψ x) +
          frobeniusPairing (Φ₂ x) (fderiv ℝ ψ x)) from
      funext fun x => Lemma05CurvedFlattening.frobeniusPairing_add_left _ _ _]
    exact hAdd2
  have hI_f1 : Integrable (fun x => ⟪f₁ x, ψ x⟫_ℝ) (volume.restrict halfSpace) :=
    integrable_inner_compact_holder hf₁_hold hf₁_supp hψ_cd hψ_supp
  have hI_f2 : Integrable (fun x => ⟪f₂ x, ψ x⟫_ℝ) (volume.restrict halfSpace) :=
    integrable_inner_compact_holder hf₂_hold hf₂_supp hψ_cd hψ_supp
  have hI_b1 : Integrable (fun z' : Transverse => ⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ) volume :=
    integrable_plane_inner_compact_holder hb₁_hold hb₁_supp hψ_cd
  have hI_b2 : Integrable (fun z' : Transverse => ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) volume :=
    integrable_plane_inner_compact_holder hb₂_hold hb₂_supp hψ_cd
  have hLHS_congr : ∫ x in halfSpace,
        frobeniusPairing (stress η ((p₁ + p₂) x) (fderiv ℝ (u₁ + u₂) x) + Φ x) (fderiv ℝ ψ x) =
      ∫ x in halfSpace,
        (frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x) +
          frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x)) := by
    refine setIntegral_congr_fun isOpen_halfSpace.measurableSet fun x hx => ?_
    rw [Pi.add_apply, hfderiv_sum x hx, stress_add_linear, hΦ_eq x hx]
    have hSw :
        (stress η (p₁ x) (fderiv ℝ u₁ x) + stress η (p₂ x) (fderiv ℝ u₂ x)) + (Φ₁ x + Φ₂ x) =
          (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) +
            (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) := add_add_add_comm _ _ _ _
    rw [hSw, Lemma05CurvedFlattening.frobeniusPairing_add_left]
  have hInt_f_congr : ∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ =
      ∫ x in halfSpace, (⟪f₁ x, ψ x⟫_ℝ + ⟪f₂ x, ψ x⟫_ℝ) := by
    refine setIntegral_congr_fun isOpen_halfSpace.measurableSet fun x hx => ?_
    rw [hf_eq x hx, inner_add_left]
  have hInt_b_congr : ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ =
      ∫ z' : Transverse, (⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ + ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    dsimp only
    rw [hb_eq z', inner_add_left]
  calc (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) + ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ
      = ((∫ x in halfSpace, ⟪f₁ x, ψ x⟫_ℝ) + ∫ x in halfSpace, ⟪f₂ x, ψ x⟫_ℝ) +
          ((∫ z' : Transverse, ⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ) +
            ∫ z' : Transverse, ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
          rw [hInt_f_congr, integral_add hI_f1 hI_f2, hInt_b_congr, integral_add hI_b1 hI_b2]
    _ = ((∫ x in halfSpace, ⟪f₁ x, ψ x⟫_ℝ) +
            ∫ z' : Transverse, ⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ) +
          ((∫ x in halfSpace, ⟪f₂ x, ψ x⟫_ℝ) +
            ∫ z' : Transverse, ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) := add_add_add_comm _ _ _ _
    _ = (∫ x in halfSpace,
            frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x)) +
          ∫ x in halfSpace,
            frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x) := by
          rw [← hMom₁ ψ hψ_cd hψ_supp, ← hMom₂ ψ hψ_cd hψ_supp]
    _ = ∫ x in halfSpace,
          frobeniusPairing (stress η ((p₁ + p₂) x) (fderiv ℝ (u₁ + u₂) x) + Φ x)
            (fderiv ℝ ψ x) := by
          rw [← integral_add hI_lhs1 hI_lhs2, ← hLHS_congr]

private lemma halfSpace_sum_eq_sol {η β : ℝ} (hη : 0 < η)
    {m n : ℕ} {BΦ BΦ₁ BΦ₂ Bf₁ Bf₂ Bb₁ Bb₂ : ℝ}
    {f f₁ f₂ : Cartesian → Cartesian} {Φ Φ₁ Φ₂ : Cartesian → Tensor}
    {d d₁ d₂ : Cartesian → ℝ} {b b₁ b₂ : Transverse → Cartesian}
    (hf_eq : ∀ x ∈ halfSpace, f x = f₁ x + f₂ x)
    (hΦ_eq : ∀ x ∈ halfSpace, Φ x = Φ₁ x + Φ₂ x)
    (hd_eq : ∀ x ∈ halfSpace, d x = d₁ x + d₂ x)
    (hb_eq : ∀ z' : Transverse, b z' = b₁ z' + b₂ z')
    (hΦ_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β BΦ)
    (hΦ_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ x = 0)
    (hf₁_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f₁ n β Bf₁)
    (hf₂_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f₂ m β Bf₂)
    (hf₁_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f₁ x = 0)
    (hf₂_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f₂ x = 0)
    (hΦ₁_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₁ (n + 1) β BΦ₁)
    (hΦ₂_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₂ (m + 1) β BΦ₂)
    (hΦ₁_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ₁ x = 0)
    (hΦ₂_supp : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ₂ x = 0)
    (hb₁_hold : HolderData (ball (0 : Transverse) 3) b₁ (n + 1) β Bb₁)
    (hb₂_hold : HolderData (ball (0 : Transverse) 3) b₂ (m + 1) β Bb₂)
    (hb₁_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b₁ z' = 0)
    (hb₂_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b₂ z' = 0)
    {u u₁ u₂ : Cartesian → Cartesian} {p p₁ p₂ : Cartesian → ℝ}
    (hu_cd1 : ContDiffOn ℝ 1 u halfSpace)
    (hu₁_cd1 : ContDiffOn ℝ 1 u₁ halfSpace) (hu₂_cd1 : ContDiffOn ℝ 1 u₂ halfSpace)
    (hu_cont : ContinuousOn u closedHalfSpace) (hu₁_cont : ContinuousOn u₁ closedHalfSpace)
    (hu₂_cont : ContinuousOn u₂ closedHalfSpace)
    (hp_cont : ContinuousOn p closedHalfSpace) (hp₁_cont : ContinuousOn p₁ closedHalfSpace)
    (hp₂_cont : ContinuousOn p₂ closedHalfSpace)
    (hu_6 : MemLp u 6 (volume.restrict halfSpace))
    (hu₁_6 : MemLp u₁ 6 (volume.restrict halfSpace))
    (hu₂_6 : MemLp u₂ 6 (volume.restrict halfSpace))
    (hdu_2 : MemLp (fderiv ℝ u) 2 (volume.restrict halfSpace))
    (hdu₁_2 : MemLp (fderiv ℝ u₁) 2 (volume.restrict halfSpace))
    (hdu₂_2 : MemLp (fderiv ℝ u₂) 2 (volume.restrict halfSpace))
    (hp_2 : MemLp p 2 (volume.restrict halfSpace))
    (hp₁_2 : MemLp p₁ 2 (volume.restrict halfSpace))
    (hp₂_2 : MemLp p₂ 2 (volume.restrict halfSpace))
    (hDiv : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x)
    (hDiv₁ : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u₁ x) = d₁ x)
    (hDiv₂ : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u₂ x) = d₂ x)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ)
    (hMom₁ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f₁ x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b₁ z', ψ (toHalfSpace z' 0)⟫_ℝ)
    (hMom₂ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f₂ x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b₂ z', ψ (toHalfSpace z' 0)⟫_ℝ) :
    (∀ x ∈ halfSpace, u x = u₁ x + u₂ x) ∧ (∀ x ∈ halfSpace, p x = p₁ x + p₂ x) := by
  have hfderiv_sum : ∀ x ∈ halfSpace,
      fderiv ℝ (fun x => u₁ x + u₂ x) x = fderiv ℝ u₁ x + fderiv ℝ u₂ x := by
    intro x hx
    have hD₁ : DifferentiableAt ℝ u₁ x :=
      ((hu₁_cd1.differentiableOn one_ne_zero) x hx).differentiableAt
        (isOpen_halfSpace.mem_nhds hx)
    have hD₂ : DifferentiableAt ℝ u₂ x :=
      ((hu₂_cd1.differentiableOn one_ne_zero) x hx).differentiableAt
        (isOpen_halfSpace.mem_nhds hx)
    exact fderiv_add hD₁ hD₂
  have hdu_sum_2 : MemLp (fderiv ℝ (fun x => u₁ x + u₂ x)) 2 (volume.restrict halfSpace) :=
    MemLp.ae_eq
      ((ae_restrict_mem isOpen_halfSpace.measurableSet).mono fun x hx => (hfderiv_sum x hx).symm)
      (memLp_fun_add hdu₁_2 hdu₂_2)
  have hu_cd_sum : ContDiffOn ℝ 1 (fun x => u₁ x + u₂ x) halfSpace := hu₁_cd1.add hu₂_cd1
  have hu_cont_sum : ContinuousOn (fun x => u₁ x + u₂ x) closedHalfSpace := by
    have h := hu₁_cont.add hu₂_cont
    rw [Pi.add_def] at h
    exact h
  have hp_cont_sum : ContinuousOn (fun x => p₁ x + p₂ x) closedHalfSpace := by
    have h := hp₁_cont.add hp₂_cont
    rw [Pi.add_def] at h
    exact h
  have hu_6_sum : MemLp (fun x => u₁ x + u₂ x) 6 (volume.restrict halfSpace) := by
    have h := hu₁_6.add hu₂_6
    rw [Pi.add_def] at h
    exact h
  have hp_2_sum : MemLp (fun x => p₁ x + p₂ x) 2 (volume.restrict halfSpace) :=
    memLp_fun_add hp₁_2 hp₂_2
  have hDiv_eq : ∀ x ∈ halfSpace,
      divergenceOf (fderiv ℝ u x) = divergenceOf (fderiv ℝ (fun x => u₁ x + u₂ x) x) := by
    intro x hx
    rw [hDiv x hx, hfderiv_sum x hx, divergenceOf_add, hDiv₁ x hx, hDiv₂ x hx, hd_eq x hx]
  have hMom_eq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        ∫ x in halfSpace,
          frobeniusPairing (stress η (p₁ x + p₂ x) (fderiv ℝ (fun x => u₁ x + u₂ x) x) + Φ x)
            (fderiv ℝ ψ x) := by
    intro ψ hψ_cd hψ_supp
    rw [hMom ψ hψ_cd hψ_supp]
    have hfderiv_sum' : ∀ x ∈ halfSpace,
        fderiv ℝ (u₁ + u₂) x = fderiv ℝ u₁ x + fderiv ℝ u₂ x := by
      simpa only [Pi.add_def] using hfderiv_sum
    have hSumMom := halfSpace_sum_mom_eq hf_eq hΦ_eq hb_eq hf₁_hold hf₂_hold hf₁_supp hf₂_supp
      hΦ₁_hold hΦ₂_hold hΦ₁_supp hΦ₂_supp hb₁_hold hb₂_hold hb₁_supp hb₂_supp
      hdu₁_2 hdu₂_2 hp₁_2 hp₂_2 hfderiv_sum' hMom₁ hMom₂ ψ hψ_cd hψ_supp
    simpa only [Pi.add_def, Pi.add_apply] using hSumMom
  exact halfSpace_eq_of_same_weak hη hΦ_hold hΦ_supp hu_cd1 hu_cd_sum
    hu_cont hu_cont_sum hp_cont hp_cont_sum
    hu_6 hu_6_sum hdu_2 hdu_sum_2 hp_2 hp_2_sum
    hDiv_eq hMom_eq

private lemma memLp_halfSpace_of_schauder
    {v : Cartesian → Cartesian} {q : Cartesian → ℝ} {C : ℝ}
    (hv_cd : ContDiffOn ℝ 1 v halfSpace)
    (hq_cont : ContinuousOn q closedHalfSpace)
    (hv_6 : eLpNorm v 6 (volume.restrict halfSpace) ≤ ENNReal.ofReal C)
    (hdv_2 : eLpNorm (fderiv ℝ v) 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal C)
    (hq_2 : eLpNorm q 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal C) :
    MemLp v 6 (volume.restrict halfSpace) ∧
      MemLp (fderiv ℝ v) 2 (volume.restrict halfSpace) ∧
      MemLp q 2 (volume.restrict halfSpace) := by
  have hdv_cont : ContinuousOn (fderiv ℝ v) halfSpace := by
    refine (hv_cd.continuousOn_fderivWithin isOpen_halfSpace.uniqueDiffOn le_rfl).congr ?_
    intro x hx
    exact (fderivWithin_eq_fderiv (isOpen_halfSpace.uniqueDiffOn x hx)
      ((hv_cd.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_halfSpace.mem_nhds hx))).symm
  exact
    ⟨⟨hv_cd.continuousOn.aestronglyMeasurable isOpen_halfSpace.measurableSet,
        hv_6.trans_lt ENNReal.ofReal_lt_top⟩,
     ⟨hdv_cont.aestronglyMeasurable isOpen_halfSpace.measurableSet,
        hdv_2.trans_lt ENNReal.ofReal_lt_top⟩,
     ⟨(hq_cont.mono halfSpace_subset_closedHalfSpace_local).aestronglyMeasurable
        isOpen_halfSpace.measurableSet,
        hq_2.trans_lt ENNReal.ofReal_lt_top⟩⟩

private lemma halfSpace_little_approx_step {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) {Bf BΦ Bd Bb : ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor}
    {d : Cartesian → ℝ} {b : Transverse → Cartesian}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (hf_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f x = 0)
    (hΦ_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ x = 0)
    (hd_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d x = 0)
    (hb_supp : ∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b z' = 0)
    (hf_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f m β Bf)
    (hΦ_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β BΦ)
    (hd_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β Bd)
    (hb_hold : HolderData (ball (0 : Transverse) 3) b (m + 1) β Bb)
    (hf_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) f m β)
    (hΦ_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β)
    (hd_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β)
    (hb_lit : LittleData (ball (0 : Transverse) 3) b (m + 1) β)
    (hu_cd1 : ContDiffOn ℝ 1 u halfSpace)
    (hu_cont : ContinuousOn u closedHalfSpace)
    (hp_cont : ContinuousOn p closedHalfSpace)
    (hu_6 : MemLp u 6 (volume.restrict halfSpace))
    (hdu_2 : MemLp (fderiv ℝ u) 2 (volume.restrict halfSpace))
    (hp_2 : MemLp p 2 (volume.restrict halfSpace))
    (hDiv : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u₁ : Cartesian → Cartesian) (p₁ : Cartesian → ℝ),
      LittleData (halfSpace ∩ ball (0 : Cartesian) 2) u₁ (m + 2) β ∧
      LittleData (halfSpace ∩ ball (0 : Cartesian) 2) p₁ (m + 1) β ∧
      HolderData (halfSpace ∩ ball (0 : Cartesian) 2) (fun x => u x - u₁ x) (m + 2) β ε ∧
      HolderData (halfSpace ∩ ball (0 : Cartesian) 2) (fun x => p x - p₁ x) (m + 1) β ε := by
  obtain ⟨_C_h1, _C_e1, _hCh1_nn, _hCe1_nn, hComp1⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ (m + 2)
      (by norm_num : (0 : ℝ) < 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)
  obtain ⟨C_h0, _C_e0, hCh0_nn, _hCe0_nn, hComp0⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ (m + 1)
      (by norm_num : (0 : ℝ) < 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)
  let δ : ℝ := ε / (4 * (C_h0 + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨f₁, _hf₁_cd, _hf₁_cs, hf₁_supp, hf₁_all, hf_sub⟩ :=
    holderData_and_littleData_shifted_mollify hβ₀ hβ₁ hf_supp hf_hold hf_lit hδ_pos
  obtain ⟨Φ₁, _hΦ₁_cd, _hΦ₁_cs, hΦ₁_supp, hΦ₁_all, hΦ_sub⟩ :=
    holderData_and_littleData_shifted_mollify hβ₀ hβ₁ hΦ_supp hΦ_hold hΦ_lit hδ_pos
  obtain ⟨d₁, _hd₁_cd, _hd₁_cs, hd₁_supp, hd₁_all, hd_sub⟩ :=
    holderData_and_littleData_shifted_mollify hβ₀ hβ₁ hd_supp hd_hold hd_lit hδ_pos
  obtain ⟨b₁, _hb₁_cd, _hb₁_cs, hb₁_supp, hb₁_all, hb_sub⟩ :=
    holderData_and_littleData_mollify hβ₀ hβ₁ hb_supp hb_hold hb_lit hδ_pos
  let f₂ : Cartesian → Cartesian := fun x => f x - f₁ x
  let Φ₂ : Cartesian → Tensor := fun x => Φ x - Φ₁ x
  let d₂ : Cartesian → ℝ := fun x => d x - d₁ x
  let b₂ : Transverse → Cartesian := fun z' => b z' - b₁ z'
  have hf₂_hs : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → f₂ x = 0 := fun x hx hnorm => by
    simp [f₂, hf_supp x hx (by linarith), hf₁_supp x hnorm]
  have hΦ₂_hs : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → Φ₂ x = 0 := fun x hx hnorm => by
    simp [Φ₂, hΦ_supp x hx (by linarith), hΦ₁_supp x hnorm]
  have hd₂_hs : ∀ x ∈ halfSpace, (5 / 2 : ℝ) ≤ ‖x‖ → d₂ x = 0 := fun x hx hnorm => by
    simp [d₂, hd_supp x hx (by linarith), hd₁_supp x hnorm]
  have hb₂_supp : ∀ z' : Transverse, (5 / 2 : ℝ) ≤ ‖z'‖ → b₂ z' = 0 := fun z' hnorm => by
    simp [b₂, hb_supp z' (by linarith), hb₁_supp z' hnorm]
  obtain ⟨Bf₁, hBf₁_nn, hf₁_m1, _⟩ := hf₁_all (m + 1)
  obtain ⟨BΦ₁, hBΦ₁_nn, hΦ₁_m2, _⟩ := hΦ₁_all (m + 2)
  obtain ⟨Bd₁, hBd₁_nn, hd₁_m2, _⟩ := hd₁_all (m + 2)
  obtain ⟨Bb₁, hBb₁_nn, hb₁_m2, _⟩ := hb₁_all (m + 2)
  have hf₁_fb2 : ForceBound (halfSpace ∩ ball (0 : Cartesian) 3) β f₁ Bf₁ (m + 2) := hf₁_m1
  have hf₂_fb1 : ForceBound (halfSpace ∩ ball (0 : Cartesian) 3) β f₂ δ (m + 1) := hf_sub
  obtain ⟨u₁, p₁, hu₁_cd, _hp₁_cd, hu₁_cont, hp₁_cont, hu₁_hold, hp₁_hold,
      hu₁_6_le, hdu₁_2_le, hp₁_2_le, hDiv₁, hMom₁⟩ :=
    hComp1 hBf₁_nn hBΦ₁_nn hBd₁_nn hBb₁_nn
      (fun x _ hx => hf₁_supp x hx) (fun x _ hx => hΦ₁_supp x hx)
      (fun x _ hx => hd₁_supp x hx) hb₁_supp
      hf₁_fb2 hΦ₁_m2 hd₁_m2 hb₁_m2
  obtain ⟨u₂, p₂, hu₂_cd, _hp₂_cd, hu₂_cont, hp₂_cont, hu₂_hold, hp₂_hold,
      hu₂_6_le, hdu₂_2_le, hp₂_2_le, hDiv₂, hMom₂⟩ :=
    hComp0 hδ_pos.le hδ_pos.le hδ_pos.le hδ_pos.le
      hf₂_hs hΦ₂_hs hd₂_hs hb₂_supp hf₂_fb1 hΦ_sub hd_sub hb_sub
  have hu₁_cd1 : ContDiffOn ℝ 1 u₁ halfSpace := hu₁_cd.of_le le_add_self
  have hu₂_cd1 : ContDiffOn ℝ 1 u₂ halfSpace := hu₂_cd.of_le le_add_self
  obtain ⟨hu₁_6, hdu₁_2, hp₁_2⟩ :=
    memLp_halfSpace_of_schauder hu₁_cd1 hp₁_cont hu₁_6_le hdu₁_2_le hp₁_2_le
  obtain ⟨hu₂_6, hdu₂_2, hp₂_2⟩ :=
    memLp_halfSpace_of_schauder hu₂_cd1 hp₂_cont hu₂_6_le hdu₂_2_le hp₂_2_le
  obtain ⟨hu_eq, hp_eq⟩ := halfSpace_sum_eq_sol hη
    (f₁ := f₁) (f₂ := f₂) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (d₁ := d₁) (d₂ := d₂) (b₁ := b₁) (b₂ := b₂)
    (fun x _ => by simp [f₂]) (fun x _ => by simp [Φ₂])
    (fun x _ => by simp [d₂]) (fun z' => by simp [b₂])
    hΦ_hold (fun x hx hnorm => hΦ_supp x hx (by linarith))
    hf₁_m1 hf_sub (fun x _ hx => hf₁_supp x hx) hf₂_hs
    hΦ₁_m2 hΦ_sub (fun x _ hx => hΦ₁_supp x hx) hΦ₂_hs
    hb₁_m2 hb_sub hb₁_supp hb₂_supp
    hu_cd1 hu₁_cd1 hu₂_cd1 hu_cont hu₁_cont hu₂_cont hp_cont hp₁_cont hp₂_cont
    hu_6 hu₁_6 hu₂_6 hdu_2 hdu₁_2 hdu₂_2 hp_2 hp₁_2 hp₂_2
    hDiv hDiv₁ hDiv₂ hMom hMom₁ hMom₂
  have hConv2 : Convex ℝ (halfSpace ∩ ball (0 : Cartesian) 2) := by
    simpa [flatQ_eq_halfSpace_inter] using convex_flatQ 2
  have hu₁_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 2) u₁ (m + 2) β :=
    littleData_of_holder_succ_convex hConv2 hβ₁ (hu₁_hold 2 zero_lt_two)
  have hp₁_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 2) p₁ (m + 1) β :=
    littleData_of_holder_succ_convex hConv2 hβ₁ (hp₁_hold 2 zero_lt_two)
  have hBound_le : C_h0 * (δ + δ + δ + δ) ≤ ε := by
    have h4 : C_h0 * (δ + δ + δ + δ) = ε * (C_h0 / (C_h0 + 1)) := by
      simp only [δ]; field_simp; ring
    have hDiv_le : C_h0 / (C_h0 + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [h4]
    exact mul_le_of_le_one_right hε.le hDiv_le
  have hu_sub_hold :
      HolderData (halfSpace ∩ ball (0 : Cartesian) 2) (fun x => u x - u₁ x) (m + 2) β ε := by
    refine Lemma05CurvedFlattening.holderData_congr ?_
      (Lemma05CurvedFlattening.holderData_mono (hu₂_hold 2 zero_lt_two) hBound_le)
    intro x hx
    simp [hu_eq x hx.1]
  have hp_sub_hold :
      HolderData (halfSpace ∩ ball (0 : Cartesian) 2) (fun x => p x - p₁ x) (m + 1) β ε := by
    refine Lemma05CurvedFlattening.holderData_congr ?_
      (Lemma05CurvedFlattening.holderData_mono (hp₂_hold 2 zero_lt_two) hBound_le)
    intro x hx
    simp [hp_eq x hx.1]
  exact ⟨u₁, p₁, hu₁_lit, hp₁_lit, hu_sub_hold, hp_sub_hold⟩

private lemma halfSpace_little_of_weak {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {m : ℕ} {Bf BΦ Bd Bb : ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor}
    {d : Cartesian → ℝ} {b : Transverse → Cartesian}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (hf_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f x = 0)
    (hΦ_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ x = 0)
    (hd_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d x = 0)
    (hb_supp : ∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b z' = 0)
    (hf_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f m β Bf)
    (hΦ_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β BΦ)
    (hd_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β Bd)
    (hb_hold : HolderData (ball (0 : Transverse) 3) b (m + 1) β Bb)
    (hf_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) f m β)
    (hΦ_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β)
    (hd_lit : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β)
    (hb_lit : LittleData (ball (0 : Transverse) 3) b (m + 1) β)
    (hu_cd1 : ContDiffOn ℝ 1 u halfSpace)
    (hu_cont : ContinuousOn u closedHalfSpace)
    (hp_cont : ContinuousOn p closedHalfSpace)
    (hu_6 : MemLp u 6 (volume.restrict halfSpace))
    (hdu_2 : MemLp (fderiv ℝ u) 2 (volume.restrict halfSpace))
    (hp_2 : MemLp p 2 (volume.restrict halfSpace))
    (hDiv : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
          ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ)
    {Bu Bp : ℝ}
    (hu_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 2) u (m + 2) β Bu)
    (hp_hold : HolderData (halfSpace ∩ ball (0 : Cartesian) 2) p (m + 1) β Bp) :
    LittleData (halfSpace ∩ ball (0 : Cartesian) 2) u (m + 2) β ∧
      LittleData (halfSpace ∩ ball (0 : Cartesian) 2) p (m + 1) β := by
  refine ⟨littleData_of_holder_approx hu_hold fun ε hε => ?_,
    littleData_of_holder_approx hp_hold fun ε hε => ?_⟩
  · obtain ⟨u₁, _p₁, hu₁_lit, _hp₁_lit, hu_sub, _hp_sub⟩ :=
      halfSpace_little_approx_step hη hβ₀ hβ₁ m hf_supp hΦ_supp hd_supp hb_supp
        hf_hold hΦ_hold hd_hold hb_hold hf_lit hΦ_lit hd_lit hb_lit
        hu_cd1 hu_cont hp_cont hu_6 hdu_2 hp_2 hDiv hMom hε
    exact ⟨u₁, hu₁_lit, hu_sub⟩
  · obtain ⟨_u₁, p₁, _hu₁_lit, hp₁_lit, _hu_sub, hp_sub⟩ :=
      halfSpace_little_approx_step hη hβ₀ hβ₁ m hf_supp hΦ_supp hd_supp hb_supp
        hf_hold hΦ_hold hd_hold hb_hold hf_lit hΦ_lit hd_lit hb_lit
        hu_cd1 hu_cont hp_cont hu_6 hdu_2 hp_2 hDiv hMom hε
    exact ⟨p₁, hp₁_lit, hp_sub⟩

/-- Quantitative `C^{m + 1, β}` Hölder bounds on `flatQ 3` for the linear curved-flattening error
slots `outerCutoff • F.errStressOf η p (fderiv ℝ u) 0` and `outerCutoff • F.errDivOf (fderiv ℝ u)` multiplied by the
fixed radial cutoff `outerCutoff := shellCutoff (3 / 2) (7 / 4)` (which is compactly supported in `ball 0 2`
and equals `1` on `tsupport (shellCutoff 1 (3 / 2))`). The constant `C` depends only on
`(η, β, m)` and is independent of the boundary chart, tangent graph, scale `lam`, and fields. -/
private lemma flat_picard_cutoff_err_holder {η β : ℝ} (hη : 0 ≤ η) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2)
        {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {Bu Bp : ℝ},
        HolderData (flatQ 2) u (m + 2) β Bu →
        HolderData (flatQ 2) p (m + 1) β Bp →
        let outerCutoff : Cartesian → ℝ := shellCutoff (3 / 2) (7 / 4);
        (∀ x ∈ tsupport (shellCutoff 1 (3 / 2)), outerCutoff x = 1) ∧
        (∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x = 0) ∧
        (∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → outerCutoff x • F.errDivOf (fderiv ℝ u) x = 0) ∧
        HolderData (flatQ 3) (fun x => outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x) (m + 1) β
          (C * (T.K_tan * lam) * (Bu + Bp)) ∧
        HolderData (flatQ 3) (fun x => outerCutoff x • F.errDivOf (fderiv ℝ u) x) (m + 1) β
          (C * (T.K_tan * lam) * (Bu + Bp)) := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) (m + 1)
  obtain ⟨C_outerCutoff, hCouterCutoff0, hCutouterCutoff⟩ := holderData_shellCutoff (m + 1)
  obtain ⟨C_errS, hCerrS0, hErrS⟩ :=
    holderData_errStressOf_flatQ (m + 1) β 2 hβ₀ hβ₁ zero_lt_two
  obtain ⟨C_errD, hCerrD0, hErrD⟩ :=
    ScaledFlattening.holderData_errDivOf (m + 1) β 2 hβ₀ hβ₁ zero_lt_two
  let B_outerCutoff : ℝ := C_outerCutoff * (1 + ((7 / 4 : ℝ) - 3 / 2)⁻¹) ^ (m + 2)
  have h5 : (0 : ℝ) ≤ 1 + ((7 / 4 : ℝ) - 3 / 2)⁻¹ := by norm_num
  have hBouterCutoff0 : 0 ≤ B_outerCutoff := mul_nonneg hCouterCutoff0 (pow_nonneg h5 _)
  let C_S : ℝ := C_bil * B_outerCutoff * C_errS * max η 1
  let C_D : ℝ := C_bil * B_outerCutoff * C_errD
  let C : ℝ := max C_S C_D
  have hMaxη0 : 0 ≤ max η 1 := le_max_of_le_right zero_le_one
  have hCS0 : 0 ≤ C_S := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 hBouterCutoff0) hCerrS0) hMaxη0
  have hCD0 : 0 ≤ C_D := mul_nonneg (mul_nonneg hCbil0 hBouterCutoff0) hCerrD0
  have hC0 : 0 ≤ C := le_max_of_le_left hCS0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam F u p Bu Bp hu hp outerCutoff
  have hBu0 : 0 ≤ Bu := by
    obtain ⟨_, hJu⟩ := hu
    exact holderBudget_nonneg hJu
  have hBp0 : 0 ≤ Bp := by
    obtain ⟨_, hJp⟩ := hp
    exact holderBudget_nonneg hJp
  have hKtl0 : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have houterCutoff_lt : (3 / 2 : ℝ) < 7 / 4 := by norm_num
  have houterCutoff_supp : tsupport outerCutoff ⊆ ball (0 : Cartesian) 2 :=
    (shellCutoff_tsupport_ball houterCutoff_lt).trans (ball_subset_ball (by norm_num))
  have houterCutoff_one : ∀ x ∈ tsupport (shellCutoff 1 (3 / 2)), outerCutoff x = 1 := fun x hx =>
    shellCutoff_eq_one houterCutoff_lt
      (closedBall_subset_closedBall (by norm_num : ((1 : ℝ) + 3 * (3 / 2)) / 4 ≤ 3 / 2)
        (shellCutoff_tsupport (by norm_num : (1 : ℝ) < 3 / 2) hx))
  have houterCutoff_zero : ∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → outerCutoff x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hMem =>
      (not_lt.mpr hx) (mem_ball_zero_iff.mp (houterCutoff_supp hMem))
  have houterCutoff_2 : HolderData (flatQ 2) outerCutoff (m + 1) β B_outerCutoff :=
    hCutouterCutoff (isOpen_flatQ 2) houterCutoff_lt hβ₀ hβ₁
  have hdu_2 : HolderData (flatQ 2) (fderiv ℝ u) (m + 1) β Bu :=
    holderData_fderiv_flatQ hu
  have hZeroT_2 : HolderData (flatQ 2) (0 : Cartesian → Tensor) (m + 1) β 0 :=
    Lemma05CurvedFlattening.holderData_zero (isOpen_flatQ 2) (m + 1) (β := β)
  have hErrS_2 := hErrS F le_rfl zero_lt_two le_rfl hη hBp0 hBu0 le_rfl hp hdu_2 hZeroT_2
  have hErrD_2 := hErrD F hBu0 hdu_2
  have hSubQ23 : flatQ 2 ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  have hStress_3 :
      HolderData (flatQ 3) (fun x => outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x) (m + 1) β
        (C * (T.K_tan * lam) * (Bu + Bp)) := by
    let smulTen : ℝ →L[ℝ] Tensor →L[ℝ] Tensor :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Tensor)
    have hSmulTenNorm : ∀ (a : ℝ) (A : Tensor), ‖smulTen a A‖ ≤ 1 * ‖a‖ * ‖A‖ := fun a A => by
      rw [one_mul]; change ‖a • A‖ ≤ ‖a‖ * ‖A‖; rw [norm_smul]
    have hProd := hBil smulTen 1 zero_le_one hSmulTenNorm (convex_flatQ 2) hβ₀ hβ₁ houterCutoff_2 hErrS_2
    have hEtaBu : η * Bu ≤ max η 1 * Bu := mul_le_mul_of_nonneg_right (le_max_left η 1) hBu0
    have hOneBp : Bp ≤ max η 1 * Bp := le_mul_of_one_le_left hBp0 (le_max_right η 1)
    have hSum : η * Bu + Bp + 0 ≤ max η 1 * (Bu + Bp) := by
      calc η * Bu + Bp + 0 = η * Bu + Bp := add_zero _
        _ ≤ max η 1 * Bu + max η 1 * Bp := add_le_add hEtaBu hOneBp
        _ = max η 1 * (Bu + Bp) := by ring
    have hBd : C_bil * 1 * B_outerCutoff * (C_errS * (T.K_tan * lam) * (η * Bu + Bp + 0)) ≤
        C * (T.K_tan * lam) * (Bu + Bp) := by
      calc C_bil * 1 * B_outerCutoff * (C_errS * (T.K_tan * lam) * (η * Bu + Bp + 0))
          = (C_bil * B_outerCutoff * C_errS * (T.K_tan * lam)) * (η * Bu + Bp + 0) := by ring
        _ ≤ (C_bil * B_outerCutoff * C_errS * (T.K_tan * lam)) * (max η 1 * (Bu + Bp)) :=
            mul_le_mul_of_nonneg_left hSum
              (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 hBouterCutoff0) hCerrS0) hKtl0)
        _ = C_S * (T.K_tan * lam) * (Bu + Bp) := by dsimp only [C_S]; ring
        _ ≤ C * (T.K_tan * lam) * (Bu + Bp) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_S C_D) hKtl0)
              (add_nonneg hBu0 hBp0)
    have hSupp : tsupport (fun x => outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x) ⊆
        ball (0 : Cartesian) 2 :=
      (tsupport_smul_subset_left outerCutoff (F.errStressOf η p (fderiv ℝ u) 0)).trans houterCutoff_supp
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀
      (Lemma05CurvedFlattening.holderData_mono
        (Lemma05CurvedFlattening.holderData_congr (fun _ _ => by simp [smulTen, outerCutoff]) hProd) hBd)
      hSupp
  have hDiv_3 :
      HolderData (flatQ 3) (fun x => outerCutoff x • F.errDivOf (fderiv ℝ u) x) (m + 1) β
        (C * (T.K_tan * lam) * (Bu + Bp)) := by
    let smulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hSmulRNorm : ∀ (a b : ℝ), ‖smulR a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
      rw [one_mul, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have hProd := hBil smulR 1 zero_le_one hSmulRNorm (convex_flatQ 2) hβ₀ hβ₁ houterCutoff_2 hErrD_2
    have hBd : C_bil * 1 * B_outerCutoff * (C_errD * (T.K_tan * lam) * Bu) ≤
        C * (T.K_tan * lam) * (Bu + Bp) := by
      calc C_bil * 1 * B_outerCutoff * (C_errD * (T.K_tan * lam) * Bu)
          = C_D * (T.K_tan * lam) * Bu := by dsimp only [C_D]; ring
        _ ≤ C * (T.K_tan * lam) * (Bu + Bp) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right C_S C_D) hKtl0)
              (le_add_of_nonneg_right hBp0) hBu0 (mul_nonneg hC0 hKtl0)
    have hSupp : tsupport (fun x => outerCutoff x • F.errDivOf (fderiv ℝ u) x) ⊆
        ball (0 : Cartesian) 2 :=
      (tsupport_smul_subset_left outerCutoff (F.errDivOf (fderiv ℝ u))).trans houterCutoff_supp
    exact extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀
      (Lemma05CurvedFlattening.holderData_mono
        (Lemma05CurvedFlattening.holderData_congr
          (fun _ _ => by dsimp only [smulR]; rw [ContinuousLinearMap.lsmul_apply]) hProd) hBd)
      hSupp
  exact ⟨houterCutoff_one,
    fun x hx => by
      rw [houterCutoff_zero x hx]
      exact zero_smul ℝ (F.errStressOf η p (fderiv ℝ u) 0 x),
    fun x hx => by
      rw [houterCutoff_zero x hx]
      exact zero_smul ℝ (F.errDivOf (fderiv ℝ u) x),
    hStress_3, hDiv_3⟩

private lemma flat_picard_cutoff_mul_little
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {g : Cartesian → W}
    (hg_hold : HolderData (flatQ 2) g (m + 1) β B)
    (hg_lit : LittleData (flatQ 2) g (m + 1) β) :
    LittleData (flatQ 3) (fun x => shellCutoff (3 / 2) (7 / 4) x • g x) (m + 1) β := by
  let outerCutoff : Cartesian → ℝ := shellCutoff (3 / 2) (7 / 4)
  have houterCutoff_lt : (3 / 2 : ℝ) < 7 / 4 := by norm_num
  have houterCutoff_supp : tsupport outerCutoff ⊆ ball (0 : Cartesian) 2 :=
    (shellCutoff_tsupport_ball houterCutoff_lt).trans (ball_subset_ball (by norm_num))
  obtain ⟨C_outerCutoff, _hCouterCutoff0, hCutouterCutoff⟩ := holderData_shellCutoff (m + 1)
  have houterCutoff_hold : HolderData (flatQ 2) outerCutoff (m + 1) β
      (C_outerCutoff * (1 + ((7 / 4 : ℝ) - 3 / 2)⁻¹) ^ (m + 2)) :=
    hCutouterCutoff (isOpen_flatQ 2) houterCutoff_lt hβ₀ hβ₁.le
  obtain ⟨C_outerCutoff', _hCouterCutoff'0, hCutouterCutoff'⟩ := holderData_shellCutoff (m + 2)
  have houterCutoff_hold_succ : HolderData (flatQ 2) outerCutoff (m + 2) β
      (C_outerCutoff' * (1 + ((7 / 4 : ℝ) - 3 / 2)⁻¹) ^ (m + 3)) :=
    hCutouterCutoff' (isOpen_flatQ 2) houterCutoff_lt hβ₀ hβ₁.le
  have houterCutoff_lit : LittleData (flatQ 2) outerCutoff (m + 1) β :=
    littleData_of_holder_succ_convex (convex_flatQ 2) hβ₁ houterCutoff_hold_succ
  let smulW : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hSmulNorm : ∀ (a : ℝ) (v : W), ‖smulW a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    change ‖a • v‖ ≤ 1 * ‖a‖ * ‖v‖
    rw [one_mul, norm_smul]
  have hProd_2 : LittleData (flatQ 2) (fun x => outerCutoff x • g x) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr
      (fun _ _ => by dsimp only [smulW]; rw [ContinuousLinearMap.lsmul_apply])
      (Lemma05CurvedFlattening.littleData_bilinear (E := Cartesian) (m + 1)
        smulW 1 zero_le_one hSmulNorm (convex_flatQ 2) hβ₀ hβ₁
        houterCutoff_hold hg_hold houterCutoff_lit hg_lit)
  have hSubQ23 : flatQ 2 ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  have hSupp : tsupport (fun x => outerCutoff x • g x) ⊆ ball (0 : Cartesian) 2 :=
    (tsupport_smul_subset_left outerCutoff g).trans houterCutoff_supp
  exact extend_littleData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSubQ23 hβ₀
    hProd_2 hSupp

/-- `LittleData` preservation on `flatQ 3` for the two cut-off linear curved-flattening
perturbation slots `outerCutoff • F.errStressOf η p (fderiv ℝ u) 0` and `outerCutoff • F.errDivOf (fderiv ℝ u)`
used in the Picard iteration, where `outerCutoff := shellCutoff (3 / 2) (7 / 4)`. -/
private lemma flat_picard_cutoff_err_little
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {m : ℕ} {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2) (η : ℝ) (hη : 0 ≤ η)
    (hChart : LittleTop χ.jets β)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {Bu Bp : ℝ}
    (hu_hold : HolderData (flatQ 2) u (m + 2) β Bu)
    (hp_hold : HolderData (flatQ 2) p (m + 1) β Bp)
    (hu_lit : LittleData (flatQ 2) u (m + 2) β)
    (hp_lit : LittleData (flatQ 2) p (m + 1) β) :
    let outerCutoff : Cartesian → ℝ := shellCutoff (3 / 2) (7 / 4);
    LittleData (flatQ 3) (fun x => outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x) (m + 1) β ∧
      LittleData (flatQ 3) (fun x => outerCutoff x • F.errDivOf (fderiv ℝ u) x) (m + 1) β := by
  intro outerCutoff
  have hβ₀ : 0 ≤ β := F.beta_nonneg
  have hβ₁ : β < 1 := F.beta_lt_one
  have hBu0 : 0 ≤ Bu := by
    obtain ⟨_, hJu⟩ := hu_hold
    exact holderBudget_nonneg hJu
  have hdu_hold : HolderData (flatQ 2) (fderiv ℝ u) (m + 1) β Bu :=
    holderData_fderiv_flatQ hu_hold
  have hdu_lit : LittleData (flatQ 2) (fderiv ℝ u) (m + 1) β := by
    obtain ⟨Ju, hJu_lit⟩ := hu_lit
    exact Lemma05CurvedFlattening.littleData_congr
      (fun _ hx => fderivWithin_of_isOpen (isOpen_flatQ 2) hx)
      ⟨Ju.derivative, (Lemma05CurvedFlattening.littleTop_iff_derivative Ju).mp hJu_lit⟩
  have hZeroT_hold : HolderData (flatQ 2) (0 : Cartesian → Tensor) (m + 1) β 0 :=
    Lemma05CurvedFlattening.holderData_zero (isOpen_flatQ 2) (m + 1) (β := β)
  have hZeroT_lit : LittleData (flatQ 2) (0 : Cartesian → Tensor) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.littleData_const (E := Cartesian) (isOpen_flatQ 2) (0 : Tensor)
        (m + 1) (β := β))
  have hErrS_lit : LittleData (flatQ 2) (F.errStressOf η p (fderiv ℝ u) 0) (m + 1) β :=
    F.littleData_errStressOf η hp_hold hdu_hold hZeroT_hold hp_lit hdu_lit hZeroT_lit hChart
  have hErrD_lit : LittleData (flatQ 2) (F.errDivOf (fderiv ℝ u)) (m + 1) β :=
    F.littleData_errDivOf hdu_hold hdu_lit hChart
  obtain ⟨_C_errD, _hCerrD0, hErrD⟩ :=
    ScaledFlattening.holderData_errDivOf (m + 1) β 2 hβ₀ hβ₁.le zero_lt_two
  have hErrD_hold := hErrD F hBu0 hdu_hold
  have hBp0 : 0 ≤ Bp := by
    obtain ⟨_, hJp⟩ := hp_hold
    exact holderBudget_nonneg hJp
  obtain ⟨_C_errS, _hCerrS0, hErrS⟩ :=
    holderData_errStressOf_flatQ (m + 1) β 2 hβ₀ hβ₁.le zero_lt_two
  have hErrS_hold :=
    hErrS F le_rfl zero_lt_two le_rfl hη hBp0 hBu0 le_rfl hp_hold hdu_hold hZeroT_hold
  exact ⟨flat_picard_cutoff_mul_little hβ₀ hβ₁ hErrS_hold hErrS_lit,
    flat_picard_cutoff_mul_little hβ₀ hβ₁ hErrD_hold hErrD_lit⟩

/-- For the fixed shell cutoff `ζ := shellCutoff 1 (3 / 2)`, if `(u, p, Φ₀)` have big Hölder
regularity on `flatQ 2` at orders `(m + 2, m + 1, m + 1)` and `f₀` lies in `c^{m,β}(flatQ 2)`,
then the cutoff force term from `flat_fcut_forceBound_succ` lies in `c^{m,β}(flatQ 3)`. -/
private lemma flat_picard_forceCut_little
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) {m : ℕ}
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2)
    {Bu Bp BΦ Bf : ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    {f₀ : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
    (hu : HolderData (flatQ 2) u (m + 2) β Bu)
    (hp : HolderData (flatQ 2) p (m + 1) β Bp)
    (hΦ₀ : HolderData (flatQ 2) Φ₀ (m + 1) β BΦ)
    (hf₀ : HolderData (flatQ 2) f₀ m β Bf)
    (hf₀_lit : LittleData (flatQ 2) f₀ m β) :
    let ζ := shellCutoff 1 (3 / 2)
    LittleData (flatQ 3)
      (fun x => ζ x • f₀ x -
        (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
          F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x)))
      m β := by
  intro ζ
  have hst : (1 : ℝ) < 3 / 2 := by norm_num
  have ht_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have ht2 : (3 / 2 : ℝ) ≤ 2 := by norm_num
  have hSub2 : flatQ (3 / 2) ⊆ flatQ 2 := flatQ_subset_flatQ ht2
  have hSub3 : flatQ (3 / 2) ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  have hBu0 : 0 ≤ Bu := holderBudget_nonneg hu.choose_spec
  have hBp0 : 0 ≤ Bp := holderBudget_nonneg hp.choose_spec
  have hBΦ0 : 0 ≤ BΦ := holderBudget_nonneg hΦ₀.choose_spec
  obtain ⟨_, _, hCut0⟩ := holderData_shellCutoff m
  obtain ⟨_, _, hCut1⟩ := holderData_shellCutoff (m + 1)
  have hZetaH := hCut0 (isOpen_flatQ (3 / 2)) hst hβ₀.le hβ₁.le
  have hZetaL : LittleData (flatQ (3 / 2)) ζ m β :=
    littleData_of_holder_succ_convex (convex_flatQ (3 / 2)) hβ₁
      (hCut1 (isOpen_flatQ (3 / 2)) hst hβ₀.le hβ₁.le)
  have hf₀_t : HolderData (flatQ (3 / 2)) f₀ m β Bf :=
    holderData_restrict (isOpen_flatQ (3 / 2)) hSub2 hf₀
  have hf₀_lit_t : LittleData (flatQ (3 / 2)) f₀ m β :=
    littleData_restrict (isOpen_flatQ (3 / 2)) hSub2 hf₀_lit
  let smulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)
  have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    rw [one_mul]; change ‖a • v‖ ≤ ‖a‖ * ‖v‖; rw [norm_smul]
  have hZetaF_t : LittleData (flatQ (3 / 2)) (fun x => ζ x • f₀ x) m β :=
    littleData_congr (fun _ _ => by simp [smulCart, ζ])
      (littleData_bilinear m smulCart 1 zero_le_one hSmulNorm (convex_flatQ (3 / 2))
        hβ₀.le hβ₁ hZetaH hf₀_t hZetaL hf₀_lit_t)
  have hZetaF_3 : LittleData (flatQ 3) (fun x => ζ x • f₀ x) m β := by
    have hSupp : tsupport (fun x => ζ x • f₀ x) ⊆ ball (0 : Cartesian) (3 / 2) :=
      (tsupport_smul_subset_left ζ f₀).trans (shellCutoff_tsupport_ball hst)
    exact extend_littleData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hSub3
      hβ₀.le hZetaF_t hSupp
  have hu_t : HolderData (flatQ (3 / 2)) u (m + 2) β Bu :=
    holderData_restrict (isOpen_flatQ (3 / 2)) hSub2 hu
  have hdu_t : HolderData (flatQ (3 / 2)) (fderiv ℝ u) (m + 1) β Bu :=
    holderData_fderiv_flatQ hu_t
  have hp_t : HolderData (flatQ (3 / 2)) p (m + 1) β Bp :=
    holderData_restrict (isOpen_flatQ (3 / 2)) hSub2 hp
  have hΦ₀_t : HolderData (flatQ (3 / 2)) Φ₀ (m + 1) β BΦ :=
    holderData_restrict (isOpen_flatQ (3 / 2)) hSub2 hΦ₀
  have hStress_t : HolderData (flatQ (3 / 2)) (fun x => stress η (p x) (fderiv ℝ u x)) (m + 1) β
      (Bp + 2 * η * Bu) := by
    have hP_ten : HolderData (flatQ (3 / 2))
        (fun y => (-p y) • ContinuousLinearMap.id ℝ Cartesian) (m + 1) β Bp := by
      have hNeg := Lemma05CurvedFlattening.holderData_compCLM (-scalarToTensorCLM) hp_t
      have hNormNeg : ‖-scalarToTensorCLM‖ * Bp ≤ Bp := by
        rw [norm_neg scalarToTensorCLM]
        exact mul_le_of_le_one_left hBp0 norm_scalarToTensorCLM_le
      exact holderData_congr (fun y _ => by
        rw [neg_apply, scalarToTensorCLM_apply]
        exact (neg_smul (p y) (ContinuousLinearMap.id ℝ Cartesian)).symm)
        (holderData_mono hNeg hNormNeg)
    have hStrain : HolderData (flatQ (3 / 2))
        (fun y => (2 * η) • strain (fderiv ℝ u y)) (m + 1) β (2 * η * Bu) := by
      have hC := Lemma05CurvedFlattening.holderData_compCLM ((2 * η) • strainCLM) hdu_t
      have hN : ‖(2 * η) • strainCLM‖ ≤ 2 * η := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
        rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_strainCLM_le A) (by positivity)
      exact holderData_congr (fun _ _ => rfl)
        (holderData_mono hC (mul_le_mul_of_nonneg_right hN hBu0))
    exact holderData_congr (fun _ _ => rfl) (Lemma05CurvedFlattening.holderData_add hP_ten hStrain)
  obtain ⟨_, _, hErr⟩ := holderData_errStressOf_flatQ (m + 1) β 2 hβ₀.le hβ₁.le zero_lt_two
  have hErr_t := hErr F le_rfl ht_pos ht2 hη.le hBp0 hBu0 hBΦ0 hp_t hdu_t hΦ₀_t
  have hTen_t := Lemma05CurvedFlattening.holderData_add
    (Lemma05CurvedFlattening.holderData_add hStress_t hΦ₀_t) hErr_t
  obtain ⟨_, _, hCutFd⟩ := flat_fderiv_cutoff_holder (m + 1)
  obtain ⟨_, hGradZ⟩ := hCutFd ht_pos hst hβ₀.le hβ₁.le
  obtain ⟨_, _, hBil⟩ := holderData_bilinear (E := Cartesian) (m + 1)
  let evalTen : Tensor →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.id ℝ Tensor
  have hEvalTenNorm : ∀ (S : Tensor) (v : Cartesian), ‖evalTen S v‖ ≤ 1 * ‖S‖ * ‖v‖ :=
    fun S v => by rw [one_mul]; exact S.le_opNorm v
  have hComm_hold_t := hBil evalTen 1 zero_le_one hEvalTenNorm (convex_flatQ (3 / 2))
    hβ₀.le hβ₁.le hTen_t hGradZ
  have hComm_lit_t : LittleData (flatQ (3 / 2))
      (fun x => (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
        F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x))) m β :=
    littleData_congr (fun _ _ => rfl)
      (littleData_of_holder_succ_convex (convex_flatQ (3 / 2)) hβ₁ hComm_hold_t)
  have hComm_3 : LittleData (flatQ 3)
      (fun x => (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
        F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x))) m β := by
    have hSupp : tsupport (fun x => (stress η (p x) (fderiv ℝ u x) + Φ₀ x +
        F.errStressOf η p (fderiv ℝ u) Φ₀ x) (gradVecCLM (fderiv ℝ ζ x))) ⊆
        ball (0 : Cartesian) (3 / 2) :=
      tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd _ => by
        dsimp only [ζ]
        rw [hfd, map_zero, map_zero]
    exact extend_littleData_of_tsupport ht_pos (isOpen_flatQ 3) inter_subset_left hSub3
      hβ₀.le hComm_lit_t hSupp
  exact littleData_congr (fun _ _ => rfl) (littleData_sub hZetaF_3 hComm_3)

private lemma extend_ball_littleData_of_tsupport {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t R_big : ℝ} (ht : 0 < t) (_htR : t ≤ R_big) {g : E → F} {k : ℕ} {β : ℝ}
    (hβ₀ : 0 ≤ β) (hg : LittleData (ball (0 : E) t) g k β)
    (hgSupp : tsupport g ⊆ ball (0 : E) t) :
    LittleData (ball (0 : E) R_big) g k β := by
  classical
  obtain ⟨J, hL⟩ := hg
  have hJetZero : ∀ j ≤ k, ∀ x ∈ closure (ball (0 : E) t), x ∉ ball (0 : E) t → J.jet j x = 0 := by
    intro j hj x hxCl hxNot
    have hxNotT : x ∉ tsupport g := fun h => hxNot (hgSupp h)
    have hOpenC : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
    have hIn : (tsupport g)ᶜ ∈ 𝓝[ball (0 : E) t] x :=
      nhdsWithin_le_nhds (hOpenC.mem_nhds hxNotT)
    have hZeroOn : ∀ y ∈ ball (0 : E) t ∩ (tsupport g)ᶜ, J.jet j y = 0 := by
      intro y hy
      rw [J.agree j hj hy.1, iteratedFDerivWithin_of_isOpen j isOpen_ball hy.1]
      have hEvY : g =ᶠ[𝓝 y] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy.2] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [iteratedFDeriv_eq_of_eventuallyEq hEvY j,
        show (0 : E → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_fun_zero]
      rfl
    have hTend : Tendsto (J.jet j) (𝓝[ball (0 : E) t] x) (𝓝 (J.jet j x)) :=
      (J.continuous j hj x hxCl).mono_left (nhdsWithin_mono x subset_closure)
    have hZeroTend : Tendsto (J.jet j) (𝓝[ball (0 : E) t] x) (𝓝 (0 : SpatialJet E F j)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hIn] with y hyB hyC
      exact (hZeroOn y ⟨hyB, hyC⟩).symm
    have : NeBot (𝓝[ball (0 : E) t] x) := mem_closure_iff_nhdsWithin_neBot.mp hxCl
    exact tendsto_nhds_unique hTend hZeroTend
  let jetExt : ∀ j : ℕ, E → SpatialJet E F j :=
    fun j x => if x ∈ closure (ball (0 : E) t) then J.jet j x else 0
  have hContExt : ∀ j ≤ k, ContinuousOn (jetExt j) (closure (ball (0 : E) R_big)) := by
    intro j hj
    rw [Metric.continuousOn_iff]
    intro x _ ε hε
    by_cases hxCl : x ∈ closure (ball (0 : E) t)
    · have hContX := (Metric.continuousOn_iff.mp (J.continuous j hj)) x hxCl ε hε
      obtain ⟨δ, hδ, hδ_bd⟩ := hContX
      by_cases hxB : x ∈ ball (0 : E) t
      · rw [mem_ball_zero_iff] at hxB
        refine ⟨min δ (t - ‖x‖), lt_min hδ (sub_pos.mpr hxB), fun y _ hyDist => ?_⟩
        have hyNorm : ‖y‖ < t := by
          have hyD : ‖y - x‖ < t - ‖x‖ := by
            rw [← dist_eq_norm]
            exact (mem_ball.mp hyDist).trans_le (min_le_right _ _)
          linarith [norm_sub_norm_le y x]
        have hyCl : y ∈ closure (ball (0 : E) t) :=
          subset_closure (by simpa [mem_ball_zero_iff] using hyNorm)
        dsimp only [jetExt]
        simp only [hyCl, ↓reduceIte, hxCl]
        exact hδ_bd y hyCl ((mem_ball.mp hyDist).trans_le (min_le_left _ _))
      · have hxZero : J.jet j x = 0 := hJetZero j hj x hxCl hxB
        refine ⟨δ, hδ, fun y _ hyDist => ?_⟩
        dsimp only [jetExt]
        simp only [hxCl, ↓reduceIte, hxZero]
        by_cases hyCl : y ∈ closure (ball (0 : E) t)
        · simp only [hyCl, ↓reduceIte]
          rw [← hxZero]
          exact hδ_bd y hyCl hyDist
        · simp only [hyCl, ↓reduceIte, dist_self]
          exact hε
    · rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff, not_le] at hxCl
      refine ⟨‖x‖ - t, sub_pos.mpr hxCl, fun y _ hyDist => ?_⟩
      have hxNotCl : x ∉ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff]
        exact hxCl.not_ge
      have hyOut : y ∉ closure (ball (0 : E) t) := by
        rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff, not_le]
        have hyD : ‖y - x‖ < ‖x‖ - t := by
          rw [← dist_eq_norm]
          exact mem_ball.mp hyDist
        rw [norm_sub_rev] at hyD
        linarith [norm_sub_norm_le x y]
      dsimp only [jetExt]
      simp only [hyOut, ↓reduceIte, hxNotCl, dist_self]
      exact hε
  have hContCD : ContDiffOn ℝ k g (ball (0 : E) R_big) := by
    intro x _
    by_cases hxB : x ∈ ball (0 : E) t
    · exact (J.contDiffOn x hxB).contDiffAt (isOpen_ball.mem_nhds hxB) |>.contDiffWithinAt
    · have hNot : x ∉ tsupport g := fun h => hxB (hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
  have hAgree : ∀ j ≤ k, EqOn (jetExt j) (iteratedFDerivWithin ℝ j g (ball (0 : E) R_big))
      (ball (0 : E) R_big) := by
    intro j hj x hx
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
    by_cases hxB : x ∈ ball (0 : E) t
    · dsimp only [jetExt]
      simp only [subset_closure hxB, ↓reduceIte]
      rw [J.agree j hj hxB, iteratedFDerivWithin_of_isOpen j isOpen_ball hxB]
    · have hNot : x ∉ tsupport g := fun h => hxB (hgSupp h)
      have hEv : g =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hNot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [iteratedFDeriv_eq_of_eventuallyEq hEv j,
        show (0 : E → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_fun_zero]
      dsimp only [jetExt]
      split_ifs with hxCl
      · exact hJetZero j hj x hxCl hxB
      · rfl
  let J_ext : ClosedPatchJets (ball (0 : E) R_big) g k :=
    { isOpen := isOpen_ball
      contDiffOn := hContCD
      jet := jetExt
      agree := hAgree
      continuous := hContExt }
  refine ⟨J_ext, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  refine ⟨δ, hδ, fun x _ y _ hDist => ?_⟩
  have hHalf : ∀ x y : E, x ∈ closure (ball (0 : E) t) → y ∉ closure (ball (0 : E) t) →
      dist x y < δ → ‖J.jet k x‖ ≤ ε * dist x y ^ β := by
    intro x y hx hy hD
    have hyOut : t < ‖y‖ := by
      rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hy
      exact lt_of_not_ge hy
    have hxLe : ‖x‖ ≤ t := by
      rwa [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff] at hx
    let fNorm : ℝ → ℝ := fun r => ‖(1 - r) • x + r • y‖ - t
    have hfCont : ContinuousOn fNorm (Icc 0 1) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).norm.sub continuous_const |>.continuousOn
    have hf0 : fNorm 0 ≤ 0 := by simp [fNorm]; exact hxLe
    have hf1 : 0 ≤ fNorm 1 := by simp [fNorm]; exact hyOut.le
    obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc zero_le_one hfCont ⟨hf0, hf1⟩
    let z : E := (1 - s) • x + s • y
    have hzNorm : ‖z‖ = t := sub_eq_zero.mp hsEq
    have hzCl : z ∈ closure (ball (0 : E) t) := by
      rw [closure_ball (0 : E) ht.ne', mem_closedBall_zero_iff]
      exact hzNorm.le
    have hzNot : z ∉ ball (0 : E) t := by
      rw [mem_ball_zero_iff]; exact hzNorm.not_lt
    have hzJet0 : J.jet k z = 0 := hJetZero k le_rfl z hzCl hzNot
    have hDistXZ : dist x z ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hEqZ : x - z = s • (x - y) := by
        dsimp only [z]
        module
      rw [hEqZ, norm_smul, Real.norm_of_nonneg hsIcc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hsIcc.2
    have hXZ := hMod x hx z hzCl (hDistXZ.trans_lt hD)
    rw [hzJet0, sub_zero] at hXZ
    exact hXZ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistXZ hβ₀) hε.le)
  dsimp only [J_ext, jetExt]
  by_cases hx : x ∈ closure (ball (0 : E) t) <;> by_cases hy : y ∈ closure (ball (0 : E) t)
  · simp only [hx, ↓reduceIte, hy]
    exact hMod x hx y hy hDist
  · simp only [hx, ↓reduceIte, hy, sub_zero]
    exact hHalf x y hx hy hDist
  · simp only [hx, ↓reduceIte, hy, zero_sub, norm_neg]
    rw [dist_comm]
    exact hHalf y x hy hx (by rwa [dist_comm])
  · simp only [hx, ↓reduceIte, hy, sub_zero, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)

private lemma flat_picard_wallCut_little {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {m : ℕ} {Bb₀ : ℝ} {b₀ : Cartesian → Cartesian}
    (hb₀_hold : HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) (m + 1) β Bb₀)
    (hb₀_lit : LittleData (ball (0 : Transverse) 2) (fun w => b₀ (toFlatPlane w 0)) (m + 1) β) :
    let ζ := shellCutoff 1 (3 / 2)
    LittleData (ball (0 : Transverse) 3) (fun w => ζ (toHalfSpace w 0) • b₀ (toHalfSpace w 0))
      (m + 1) β := by
  intro ζ
  have hst : (1 : ℝ) < 3 / 2 := by norm_num
  have hTwo : (0 : ℝ) < 2 := zero_lt_two
  obtain ⟨_C_ζ, _hCζ0, hCutSucc⟩ := holderData_shellCutoff_plane (m + 2)
  have hCutHoldSucc := hCutSucc hTwo hst hβ₀ hβ₁.le
  have hConv2 : Convex ℝ (ball (0 : Transverse) 2) := convex_ball (0 : Transverse) 2
  have hCutHold : HolderData (ball (0 : Transverse) 2) (fun w => ζ (toHalfSpace w 0)) (m + 1) β _ :=
    Lemma05CurvedFlattening.holderData_ofLe_convex hConv2 (Nat.le_succ (m + 1)) hβ₀ hβ₁.le
      hCutHoldSucc
  have hCutLit : LittleData (ball (0 : Transverse) 2) (fun w => ζ (toHalfSpace w 0)) (m + 1) β :=
    littleData_of_holder_succ_convex hConv2 hβ₁ hCutHoldSucc
  have hb₀_hold' : HolderData (ball (0 : Transverse) 2) (fun w => b₀ (toHalfSpace w 0)) (m + 1) β Bb₀ :=
    Lemma05CurvedFlattening.holderData_congr (fun w _ => by rw [toFlatPlane_eq_toHalfSpace]) hb₀_hold
  have hb₀_lit' : LittleData (ball (0 : Transverse) 2) (fun w => b₀ (toHalfSpace w 0)) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun w _ => by rw [toFlatPlane_eq_toHalfSpace]) hb₀_lit
  let smulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)
  have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    rw [one_mul]
    change ‖a • v‖ ≤ ‖a‖ * ‖v‖
    rw [norm_smul]
  have hProdLit2 : LittleData (ball (0 : Transverse) 2)
      (fun w => ζ (toHalfSpace w 0) • b₀ (toHalfSpace w 0)) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (littleData_bilinear (m + 1) smulCart 1 zero_le_one hSmulNorm hConv2 hβ₀ hβ₁
        hCutHold hb₀_hold' hCutLit hb₀_lit')
  have hSupp : tsupport (fun w : Transverse => ζ (toHalfSpace w 0) • b₀ (toHalfSpace w 0)) ⊆
      ball (0 : Transverse) 2 := by
    refine (closure_minimal (fun w hw => ?_) (show IsClosed (closedBall (0 : Transverse) (3 / 2)) from isClosed_closedBall)).trans
      (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2))
    by_contra hNot
    have hNotCart : toHalfSpace w 0 ∉ closedBall (0 : Cartesian) ((1 + 3 * (3 / 2 : ℝ)) / 4) := by
      intro hMem
      rw [mem_closedBall_zero_iff, ← toFlatPlane_eq_toHalfSpace, norm_toFlatPlane_zero] at hMem
      apply hNot
      rw [mem_closedBall_zero_iff]
      linarith
    have hZ0 : ζ (toHalfSpace w 0) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hNotCart (shellCutoff_tsupport hst h))).eq_of_nhds
    apply hw
    change ζ (toHalfSpace w 0) • b₀ (toHalfSpace w 0) = 0
    rw [hZ0, zero_smul]
  exact extend_ball_littleData_of_tsupport hTwo (by norm_num : (2 : ℝ) ≤ 3) hβ₀ hProdLit2 hSupp

/-- Pointwise linearity (subtraction) of the curved-flattening stress perturbation operator
`F.errStressOf` with zero extra stress at a point where `u` and `v` are differentiable. -/
private lemma flat_picard_errStressOf_sub
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    {u v : Cartesian → Cartesian} {p q : Cartesian → ℝ} {x : Cartesian}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    F.errStressOf η (fun y => p y - q y) (fderiv ℝ (fun y => u y - v y)) 0 x =
      F.errStressOf η p (fderiv ℝ u) 0 x - F.errStressOf η q (fderiv ℝ v) 0 x := by
  have hD : fderiv ℝ (fun y => u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  have hSubComp : ∀ (L₁ L₂ M : Tensor), (L₁ - L₂).comp M = L₁.comp M - L₂.comp M :=
    fun _ _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hStressSub :
      stress η (p x - q x) (fderiv ℝ u x - fderiv ℝ v x) =
        stress η (p x) (fderiv ℝ u x) - stress η (q x) (fderiv ℝ v x) := by
    refine eq_sub_iff_add_eq.mpr ?_
    rw [← stress_add_linear, sub_add_cancel, sub_add_cancel]
  dsimp only [ScaledFlattening.errStressOf]
  rw [hD, hSubComp, map_sub ContinuousLinearMap.adjoint]
  simp only [Pi.zero_apply, add_zero]
  rw [hStressSub, hSubComp]
  have hGrp :
      ((fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian) -
        (fderiv ℝ v x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian)) +
      (ContinuousLinearMap.adjoint ((fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian)) -
        ContinuousLinearMap.adjoint ((fderiv ℝ v x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian))) =
      ((fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((fderiv ℝ u x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian))) -
      ((fderiv ℝ v x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((fderiv ℝ v x).comp (F.J x - ContinuousLinearMap.id ℝ Cartesian))) := by
    abel
  rw [hGrp, smul_sub, hSubComp]
  abel

/-- Pointwise linearity (subtraction) of the curved-flattening divergence perturbation operator
`F.errDivOf` at a point where `u` and `v` are differentiable. -/
private lemma flat_picard_errDivOf_sub
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat)
    {u v : Cartesian → Cartesian} {x : Cartesian}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    F.errDivOf (fderiv ℝ (fun y => u y - v y)) x =
      F.errDivOf (fderiv ℝ u) x - F.errDivOf (fderiv ℝ v) x := by
  have hD : fderiv ℝ (fun y => u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  have hSubComp : ∀ (L₁ L₂ M : Tensor), (L₁ - L₂).comp M = L₁.comp M - L₂.comp M :=
    fun _ _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hDivSub : ∀ (A B : Tensor), divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
    intro A B
    refine eq_sub_iff_add_eq.mpr ?_
    rw [← divergenceOf_add, sub_add_cancel]
  dsimp only [ScaledFlattening.errDivOf]
  rw [hD, hSubComp, hDivSub]
  ring

/-- Pointwise subtraction identities on the entire `halfSpace` for the cut-off Picard perturbation
slots `outerCutoff • F.errStressOf η · (fderiv ℝ ·) 0` and `outerCutoff • F.errDivOf (fderiv ℝ ·)`
with `outerCutoff := shellCutoff (3 / 2) (7 / 4)`, assuming differentiability of `u` and `v` only
on `flatQ 2` (since `tsupport outerCutoff ⊆ ball 0 2`). -/
private lemma flat_picard_cutoff_err_sub
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    {u v : Cartesian → Cartesian} {p q : Cartesian → ℝ}
    (hu : DifferentiableOn ℝ u (flatQ 2)) (hv : DifferentiableOn ℝ v (flatQ 2)) :
    let outerCutoff : Cartesian → ℝ := shellCutoff (3 / 2) (7 / 4);
    (∀ x ∈ halfSpace,
      outerCutoff x • F.errStressOf η (fun y => p y - q y) (fderiv ℝ (fun y => u y - v y)) 0 x =
        outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x -
          outerCutoff x • F.errStressOf η q (fderiv ℝ v) 0 x) ∧
    (∀ x ∈ halfSpace,
      outerCutoff x • F.errDivOf (fderiv ℝ (fun y => u y - v y)) x =
        outerCutoff x • F.errDivOf (fderiv ℝ u) x -
          outerCutoff x • F.errDivOf (fderiv ℝ v) x) := by
  intro outerCutoff
  have houterCutoff_lt : (3 / 2 : ℝ) < 7 / 4 := by norm_num
  have houterCutoff_supp : tsupport outerCutoff ⊆ ball (0 : Cartesian) 2 :=
    (shellCutoff_tsupport_ball houterCutoff_lt).trans (ball_subset_ball (by norm_num))
  constructor
  · intro x hx
    by_cases hxBall : x ∈ ball (0 : Cartesian) 2
    · have hxQ : x ∈ flatQ 2 := by
        rw [flatQ_eq_halfSpace_inter]
        exact ⟨hx, hxBall⟩
      have huAt : DifferentiableAt ℝ u x :=
        (hu x hxQ).differentiableAt ((isOpen_flatQ 2).mem_nhds hxQ)
      have hvAt : DifferentiableAt ℝ v x :=
        (hv x hxQ).differentiableAt ((isOpen_flatQ 2).mem_nhds hxQ)
      rw [flat_picard_errStressOf_sub F η huAt hvAt, smul_sub]
    · have hZero : outerCutoff x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hMem => hxBall (houterCutoff_supp hMem)
      simp only [hZero, zero_smul (A := Tensor) ℝ, sub_zero]
  · intro x hx
    by_cases hxBall : x ∈ ball (0 : Cartesian) 2
    · have hxQ : x ∈ flatQ 2 := by
        rw [flatQ_eq_halfSpace_inter]
        exact ⟨hx, hxBall⟩
      have huAt : DifferentiableAt ℝ u x :=
        (hu x hxQ).differentiableAt ((isOpen_flatQ 2).mem_nhds hxQ)
      have hvAt : DifferentiableAt ℝ v x :=
        (hv x hxQ).differentiableAt ((isOpen_flatQ 2).mem_nhds hxQ)
      rw [flat_picard_errDivOf_sub F huAt hvAt, smul_sub]
    · have hZero : outerCutoff x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hMem => hxBall (houterCutoff_supp hMem)
      simp only [hZero, zero_smul, sub_zero]

/-- Generic geometric approximation step concluding `LittleData` on `flatQ 2` for `(u, p)` from
an initial little-Hölder approximant pair at error `B ≥ 0` and a halving step `E ↦ E / 2`. -/
private lemma flat_picard_little_of_geometric_step
    {ku kp : ℕ} {β Bu Bp B : ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (hu_hold : HolderData (flatQ 2) u ku β Bu)
    (hp_hold : HolderData (flatQ 2) p kp β Bp)
    (hB : 0 ≤ B)
    (hInit : ∃ (u₀ : Cartesian → Cartesian) (p₀ : Cartesian → ℝ),
      LittleData (flatQ 2) u₀ ku β ∧
      LittleData (flatQ 2) p₀ kp β ∧
      HolderData (flatQ 2) (fun x => u x - u₀ x) ku β B ∧
      HolderData (flatQ 2) (fun x => p x - p₀ x) kp β B)
    (hStep : ∀ {E : ℝ}, 0 ≤ E →
      ∀ {v : Cartesian → Cartesian} {q : Cartesian → ℝ},
        LittleData (flatQ 2) v ku β →
        LittleData (flatQ 2) q kp β →
        HolderData (flatQ 2) (fun x => u x - v x) ku β E →
        HolderData (flatQ 2) (fun x => p x - q x) kp β E →
        ∃ (v' : Cartesian → Cartesian) (q' : Cartesian → ℝ),
          LittleData (flatQ 2) v' ku β ∧
          LittleData (flatQ 2) q' kp β ∧
          HolderData (flatQ 2) (fun x => u x - v' x) ku β (E / 2) ∧
          HolderData (flatQ 2) (fun x => p x - q' x) kp β (E / 2)) :
    LittleData (flatQ 2) u ku β ∧ LittleData (flatQ 2) p kp β := by
  have hIter : ∀ n : ℕ, ∃ (un : Cartesian → Cartesian) (pn : Cartesian → ℝ),
      LittleData (flatQ 2) un ku β ∧
      LittleData (flatQ 2) pn kp β ∧
      HolderData (flatQ 2) (fun x => u x - un x) ku β ((1 / 2 : ℝ) ^ n * B) ∧
      HolderData (flatQ 2) (fun x => p x - pn x) kp β ((1 / 2 : ℝ) ^ n * B) := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, one_mul] using hInit
    | succ n ih =>
      obtain ⟨un, pn, hun_lit, hpn_lit, hun_err, hpn_err⟩ := ih
      have hEn : 0 ≤ (1 / 2 : ℝ) ^ n * B :=
        mul_nonneg (pow_nonneg (by norm_num) n) hB
      obtain ⟨un', pn', hun'_lit, hpn'_lit, hun'_err, hpn'_err⟩ :=
        hStep hEn hun_lit hpn_lit hun_err hpn_err
      have hHalf : ((1 / 2 : ℝ) ^ n * B) / 2 = (1 / 2 : ℝ) ^ (n + 1) * B := by
        rw [pow_succ]
        ring
      rw [hHalf] at hun'_err hpn'_err
      exact ⟨un', pn', hun'_lit, hpn'_lit, hun'_err, hpn'_err⟩
  have hDecay : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const B
  have hApproxBoth : ∀ ε : ℝ, 0 < ε →
      ∃ (u_ε : Cartesian → Cartesian) (p_ε : Cartesian → ℝ),
        LittleData (flatQ 2) u_ε ku β ∧
        LittleData (flatQ 2) p_ε kp β ∧
        HolderData (flatQ 2) (fun x => u x - u_ε x) ku β ε ∧
        HolderData (flatQ 2) (fun x => p x - p_ε x) kp β ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := (hDecay.eventually (gt_mem_nhds hε)).exists
    obtain ⟨un, pn, hun_lit, hpn_lit, hun_err, hpn_err⟩ := hIter n
    exact ⟨un, pn, hun_lit, hpn_lit,
      holderData_mono hun_err (le_of_lt hn),
      holderData_mono hpn_err (le_of_lt hn)⟩
  refine ⟨littleData_of_holder_approx hu_hold fun ε hε => ?_,
    littleData_of_holder_approx hp_hold fun ε hε => ?_⟩
  · obtain ⟨u_ε, _p_ε, hu_lit, _hp_lit, hu_err, _hp_err⟩ := hApproxBoth ε hε
    exact ⟨u_ε, hu_lit, hu_err⟩
  · obtain ⟨_u_ε, p_ε, _hu_lit, hp_lit, _hu_err, hp_err⟩ := hApproxBoth ε hε
    exact ⟨p_ε, hp_lit, hp_err⟩

/-- Bundled weak half-space Stokes solution properties matching the hypotheses of
`halfSpace_little_of_weak` and `halfSpace_eq_of_same_weak` / `halfSpace_sum_eq_sol`. -/
private structure FlatHalfSpaceWeakSol (η : ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor)
    (d : Cartesian → ℝ) (b : Transverse → Cartesian)
    (u : Cartesian → Cartesian) (p : Cartesian → ℝ) : Prop where
  u_cd1 : ContDiffOn ℝ 1 u halfSpace
  u_cont : ContinuousOn u closedHalfSpace
  p_cont : ContinuousOn p closedHalfSpace
  u_6 : MemLp u 6 (volume.restrict halfSpace)
  du_2 : MemLp (fderiv ℝ u) 2 (volume.restrict halfSpace)
  p_2 : MemLp p 2 (volume.restrict halfSpace)
  div_eq : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x
  mom_eq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
      (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
        ∫ z' : Transverse, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ

/-- Focused flat half-space weak solve wrapper for the Picard step: given compactly supported
little Hölder data `(f, Φ, d, b)` of orders `(m, m + 1, m + 1, m + 1)` on `flatQ 3` (and
`ball 0 3` for `b`) with support radius `2`, produces a weak half-space solution `(u, p)`
with uniform `HolderData` bounds `C * (Bf + BΦ + Bd + Bb)` and `LittleData` at orders
`(m + 2, m + 1)` on `flatQ 2`, together with `FlatHalfSpaceWeakSol`. -/
private lemma flat_picard_halfSpace_solve {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor}
        {d : Cartesian → ℝ} {b : Transverse → Cartesian},
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f x = 0) →
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ x = 0) →
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d x = 0) →
        (∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b z' = 0) →
        HolderData (flatQ 3) f m β Bf →
        HolderData (flatQ 3) Φ (m + 1) β BΦ →
        HolderData (flatQ 3) d (m + 1) β Bd →
        HolderData (ball (0 : Transverse) 3) b (m + 1) β Bb →
        LittleData (flatQ 3) f m β →
        LittleData (flatQ 3) Φ (m + 1) β →
        LittleData (flatQ 3) d (m + 1) β →
        LittleData (ball (0 : Transverse) 3) b (m + 1) β →
        ∃ (u : Cartesian → Cartesian) (p : Cartesian → ℝ),
          HolderData (flatQ 2) u (m + 2) β (C * (Bf + BΦ + Bd + Bb)) ∧
          HolderData (flatQ 2) p (m + 1) β (C * (Bf + BΦ + Bd + Bb)) ∧
          LittleData (flatQ 2) u (m + 2) β ∧
          LittleData (flatQ 2) p (m + 1) β ∧
          FlatHalfSpaceWeakSol η f Φ d b u p := by
  obtain ⟨C_h, _C_e, hCh_nn, _hCe_nn, hComp⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ (m + 1)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  refine ⟨C_h, hCh_nn, ?_⟩
  intro Bf BΦ Bd Bb hBf hBΦ hBd hBb f Φ d b hf_supp hΦ_supp hd_supp hb_supp
    hf_hold hΦ_hold hd_hold hb_hold hf_lit hΦ_lit hd_lit hb_lit
  have hf_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f m β Bf := by
    simpa only [flatQ_eq_halfSpace_inter] using hf_hold
  have hΦ_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β BΦ := by
    simpa only [flatQ_eq_halfSpace_inter] using hΦ_hold
  have hd_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β Bd := by
    simpa only [flatQ_eq_halfSpace_inter] using hd_hold
  have hf_lit' : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) f m β := by
    simpa only [flatQ_eq_halfSpace_inter] using hf_lit
  have hΦ_lit' : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) Φ (m + 1) β := by
    simpa only [flatQ_eq_halfSpace_inter] using hΦ_lit
  have hd_lit' : LittleData (halfSpace ∩ ball (0 : Cartesian) 3) d (m + 1) β := by
    simpa only [flatQ_eq_halfSpace_inter] using hd_lit
  have hf_fb : ForceBound (halfSpace ∩ ball (0 : Cartesian) 3) β f Bf (m + 1) := hf_hold'
  obtain ⟨u, p, hu_cd, _hp_cd, hu_cont, hp_cont, hu_hold, hp_hold,
      hu_6_le, hdu_2_le, hp_2_le, hDiv, hMom⟩ :=
    hComp hBf hBΦ hBd hBb hf_supp hΦ_supp hd_supp hb_supp hf_fb hΦ_hold' hd_hold' hb_hold
  have hu_cd1 : ContDiffOn ℝ 1 u halfSpace := hu_cd.of_le le_add_self
  obtain ⟨hu_6, hdu_2, hp_2⟩ :=
    memLp_halfSpace_of_schauder hu_cd1 hp_cont hu_6_le hdu_2_le hp_2_le
  have hu_hold2 : HolderData (halfSpace ∩ ball (0 : Cartesian) 2) u (m + 2) β
      (C_h * (Bf + BΦ + Bd + Bb)) := hu_hold 2 zero_lt_two
  have hp_hold2 : HolderData (halfSpace ∩ ball (0 : Cartesian) 2) p (m + 1) β
      (C_h * (Bf + BΦ + Bd + Bb)) := hp_hold 2 zero_lt_two
  obtain ⟨hu_lit2, hp_lit2⟩ :=
    halfSpace_little_of_weak hη hβ₀ hβ₁ hf_supp hΦ_supp hd_supp hb_supp
      hf_hold' hΦ_hold' hd_hold' hb_hold hf_lit' hΦ_lit' hd_lit' hb_lit
      hu_cd1 hu_cont hp_cont hu_6 hdu_2 hp_2 hDiv hMom hu_hold2 hp_hold2
  refine ⟨u, p, ?_, ?_, ?_, ?_, ⟨hu_cd1, hu_cont, hp_cont, hu_6, hdu_2, hp_2, hDiv, hMom⟩⟩
  · simpa only [flatQ_eq_halfSpace_inter] using hu_hold2
  · simpa only [flatQ_eq_halfSpace_inter] using hp_hold2
  · simpa only [flatQ_eq_halfSpace_inter] using hu_lit2
  · simpa only [flatQ_eq_halfSpace_inter] using hp_lit2

/-- Focused difference estimate with fixed force `f` and wall traction `b` for the flat
half-space Picard solve: given two `FlatHalfSpaceWeakSol` bundles `(u₀, p₀)` and `(u₁, p₁)`
with the same `(f, b)` and differing `(Φ₀, d₀)` and `(Φ₁, d₁)`, all compactly supported in
radius `2`, with `C^{m + 1, β}` Hölder budgets `BΦ, Bd` for `Φ₀ - Φ₁` and `d₀ - d₁` on `flatQ 3`,
the pointwise differences `(u₀ - u₁, p₀ - p₁)` satisfy uniform `HolderData` bounds `C * (BΦ + Bd)`
on `flatQ 2` at orders `(m + 2, m + 1)`, with `C` chosen before the inputs and without any
little-Hölder or extra smoothness assumptions on the data or solutions. -/
private lemma flat_picard_halfSpace_diff {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Bf BΦ₀ BΦ₁ Bb BΦ Bd : ℝ}
        {f : Cartesian → Cartesian} {b : Transverse → Cartesian}
        {Φ₀ Φ₁ : Cartesian → Tensor} {d₀ d₁ : Cartesian → ℝ}
        {u₀ u₁ : Cartesian → Cartesian} {p₀ p₁ : Cartesian → ℝ},
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f x = 0) →
        (∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b z' = 0) →
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ₀ x = 0) →
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ₁ x = 0) →
        (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d₀ x - d₁ x = 0) →
        HolderData (flatQ 3) f m β Bf →
        HolderData (ball (0 : Transverse) 3) b (m + 1) β Bb →
        HolderData (flatQ 3) Φ₀ (m + 1) β BΦ₀ →
        HolderData (flatQ 3) Φ₁ (m + 1) β BΦ₁ →
        HolderData (flatQ 3) (fun x => Φ₀ x - Φ₁ x) (m + 1) β BΦ →
        HolderData (flatQ 3) (fun x => d₀ x - d₁ x) (m + 1) β Bd →
        FlatHalfSpaceWeakSol η f Φ₀ d₀ b u₀ p₀ →
        FlatHalfSpaceWeakSol η f Φ₁ d₁ b u₁ p₁ →
        HolderData (flatQ 2) (fun x => u₀ x - u₁ x) (m + 2) β (C * (BΦ + Bd)) ∧
        HolderData (flatQ 2) (fun x => p₀ x - p₁ x) (m + 1) β (C * (BΦ + Bd)) := by
  obtain ⟨C_h, _C_e, hCh_nn, _hCe_nn, hComp⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ (m + 1)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  refine ⟨C_h, hCh_nn, ?_⟩
  intro Bf BΦ₀ BΦ₁ Bb BΦ Bd f b Φ₀ Φ₁ d₀ d₁ u₀ u₁ p₀ p₁
    hf_supp hb_supp hΦ₀_supp hΦ₁_supp hd_diff_supp
    hf_hold hb_hold hΦ₀_hold hΦ₁_hold hΦ_diff_hold hd_diff_hold hSol₀ hSol₁
  have hBΦ_nn : 0 ≤ BΦ := holderBudget_nonneg hΦ_diff_hold.choose_spec
  have hBd_nn : 0 ≤ Bd := holderBudget_nonneg hd_diff_hold.choose_spec
  have hf_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) f m β Bf := by
    simpa only [flatQ_eq_halfSpace_inter] using hf_hold
  have hΦ₀_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₀ (m + 1) β BΦ₀ := by
    simpa only [flatQ_eq_halfSpace_inter] using hΦ₀_hold
  have hΦ₁_hold' : HolderData (halfSpace ∩ ball (0 : Cartesian) 3) Φ₁ (m + 1) β BΦ₁ := by
    simpa only [flatQ_eq_halfSpace_inter] using hΦ₁_hold
  have hΦ_diff_hold' :
      HolderData (halfSpace ∩ ball (0 : Cartesian) 3) (fun x => Φ₀ x - Φ₁ x) (m + 1) β BΦ := by
    simpa only [flatQ_eq_halfSpace_inter] using hΦ_diff_hold
  have hd_diff_hold' :
      HolderData (halfSpace ∩ ball (0 : Cartesian) 3) (fun x => d₀ x - d₁ x) (m + 1) β Bd := by
    simpa only [flatQ_eq_halfSpace_inter] using hd_diff_hold
  have hf0_hold :
      HolderData (halfSpace ∩ ball (0 : Cartesian) 3) (0 : Cartesian → Cartesian) m β 0 :=
    Lemma05CurvedFlattening.holderData_zero (isOpen_halfSpace.inter isOpen_ball) m (β := β)
  have hf0_fb :
      ForceBound (halfSpace ∩ ball (0 : Cartesian) 3) β (0 : Cartesian → Cartesian) 0 (m + 1) :=
    hf0_hold
  have hb0_hold :
      HolderData (ball (0 : Transverse) 3) (0 : Transverse → Cartesian) (m + 1) β 0 :=
    Lemma05CurvedFlattening.holderData_zero isOpen_ball (m + 1) (β := β)
  have hΦ_diff_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ₀ x - Φ₁ x = 0 := fun x hx hnorm => by
    rw [hΦ₀_supp x hx hnorm, hΦ₁_supp x hx hnorm, sub_self]
  obtain ⟨u_diff, p_diff, hu_diff_cd, _hp_diff_cd, hu_diff_cont, hp_diff_cont,
      hu_diff_hold, hp_diff_hold, hu_diff_6_le, hdu_diff_2_le, hp_diff_2_le,
      hDiv_diff, hMom_diff⟩ :=
    hComp le_rfl hBΦ_nn hBd_nn le_rfl
      (fun _ _ _ => rfl) hΦ_diff_supp hd_diff_supp (fun _ _ => rfl)
      hf0_fb hΦ_diff_hold' hd_diff_hold' hb0_hold
  have hu_diff_cd1 : ContDiffOn ℝ 1 u_diff halfSpace := hu_diff_cd.of_le le_add_self
  obtain ⟨hu_diff_6, hdu_diff_2, hp_diff_2⟩ :=
    memLp_halfSpace_of_schauder hu_diff_cd1 hp_diff_cont hu_diff_6_le hdu_diff_2_le hp_diff_2_le
  obtain ⟨hu_eq, hp_eq⟩ := halfSpace_sum_eq_sol hη
    (f₁ := f) (f₂ := (0 : Cartesian → Cartesian))
    (Φ₁ := Φ₁) (Φ₂ := fun x => Φ₀ x - Φ₁ x)
    (d₁ := d₁) (d₂ := fun x => d₀ x - d₁ x)
    (b₁ := b) (b₂ := (0 : Transverse → Cartesian))
    (fun x _ => by simp)
    (fun x _ => by abel)
    (fun x _ => by ring)
    (fun z' => by simp)
    hΦ₀_hold' (fun x hx hnorm => hΦ₀_supp x hx (by linarith))
    hf_hold' hf0_hold (fun x hx hnorm => hf_supp x hx (by linarith)) (fun _ _ _ => rfl)
    hΦ₁_hold' hΦ_diff_hold'
    (fun x hx hnorm => hΦ₁_supp x hx (by linarith))
    (fun x hx hnorm => hΦ_diff_supp x hx (by linarith))
    hb_hold hb0_hold
    (fun z' hnorm => hb_supp z' (by linarith)) (fun _ _ => rfl)
    hSol₀.u_cd1 hSol₁.u_cd1 hu_diff_cd1
    hSol₀.u_cont hSol₁.u_cont hu_diff_cont
    hSol₀.p_cont hSol₁.p_cont hp_diff_cont
    hSol₀.u_6 hSol₁.u_6 hu_diff_6
    hSol₀.du_2 hSol₁.du_2 hdu_diff_2
    hSol₀.p_2 hSol₁.p_2 hp_diff_2
    hSol₀.div_eq hSol₁.div_eq hDiv_diff
    hSol₀.mom_eq hSol₁.mom_eq hMom_diff
  have hBudget : C_h * (0 + BΦ + Bd + 0) = C_h * (BΦ + Bd) := by ring
  have hu_diff_2 : HolderData (flatQ 2) u_diff (m + 2) β (C_h * (BΦ + Bd)) := by
    simpa only [flatQ_eq_halfSpace_inter, hBudget] using hu_diff_hold 2 zero_lt_two
  have hp_diff_2 : HolderData (flatQ 2) p_diff (m + 1) β (C_h * (BΦ + Bd)) := by
    simpa only [flatQ_eq_halfSpace_inter, hBudget] using hp_diff_hold 2 zero_lt_two
  refine
    ⟨Lemma05CurvedFlattening.holderData_congr (fun x hx => ?_) hu_diff_2,
     Lemma05CurvedFlattening.holderData_congr (fun x hx => ?_) hp_diff_2⟩
  · have hxHS : x ∈ halfSpace := by
      rw [flatQ_eq_halfSpace_inter] at hx
      exact hx.1
    rw [hu_eq x hxHS]
    abel
  · have hxHS : x ∈ halfSpace := by
      rw [flatQ_eq_halfSpace_inter] at hx
      exact hx.1
    rw [hp_eq x hxHS]
    ring

/-- For the fixed shell cutoff `ζ := shellCutoff 1 (3 / 2)` and cutoff gradient commutator
`Gcut x := (fderiv ℝ ζ x).smulRight (u x)`, the explicit known compact stress source
`ζ • Φ₀ - (2 * η) • strain Gcut - F.errStressOf η 0 Gcut 0 + F.errStressOf η 0 0 (ζ • Φ₀)`
vanishes for `2 ≤ ‖x‖` and has both `HolderData` and `LittleData` of order `m + 1` on `flatQ 3`,
assuming a little-Hölder boundary chart, `u ∈ C^{m + 2, β}(flatQ 2)`, and `Φ₀ ∈ c^{m + 1, β}(flatQ 2)`. -/
private lemma flat_picard_knownStress_little
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {m : ℕ} {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2) (η : ℝ) (hη : 0 ≤ η)
    (hChart : LittleTop χ.jets β)
    {Bu BΦ : ℝ} {u : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
    (hu_hold : HolderData (flatQ 2) u (m + 2) β Bu)
    (hΦ₀_hold : HolderData (flatQ 2) Φ₀ (m + 1) β BΦ)
    (hΦ₀_lit : LittleData (flatQ 2) Φ₀ (m + 1) β) :
    let ζ : Cartesian → ℝ := shellCutoff 1 (3 / 2)
    let Gcut : Cartesian → Tensor := fun x => (fderiv ℝ ζ x).smulRight (u x)
    let Φ_known : Cartesian → Tensor := fun x =>
      ζ x • Φ₀ x - (2 * η) • strain (Gcut x) - F.errStressOf η 0 Gcut 0 x +
        F.errStressOf η 0 0 (fun z => ζ z • Φ₀ z) x
    (∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → Φ_known x = 0) ∧
      (∃ B : ℝ, 0 ≤ B ∧ HolderData (flatQ 3) Φ_known (m + 1) β B) ∧
      LittleData (flatQ 3) Φ_known (m + 1) β := by
  intro ζ Gcut Φ_known
  have hst : (1 : ℝ) < 3 / 2 := by norm_num
  have hβ₀ : 0 ≤ β := F.beta_nonneg
  have hβ₁ : β < 1 := F.beta_lt_one
  have hSub23 : flatQ 2 ⊆ flatQ 3 := flatQ_subset_flatQ (by norm_num)
  obtain ⟨_C_ζ, _hCζ0, hCut⟩ := holderData_shellCutoff (m + 1)
  have hZeta_hold := hCut (isOpen_flatQ 2) hst hβ₀ hβ₁.le
  obtain ⟨_C_ζ', _hCζ'0, hCut'⟩ := holderData_shellCutoff (m + 2)
  have hZeta_hold_succ := hCut' (isOpen_flatQ 2) hst hβ₀ hβ₁.le
  have hZeta_lit : LittleData (flatQ 2) ζ (m + 1) β :=
    littleData_of_holder_succ_convex (convex_flatQ 2) hβ₁ hZeta_hold_succ
  let smulTen : ℝ →L[ℝ] Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Tensor)
  have hSmulTenNorm : ∀ (a : ℝ) (A : Tensor), ‖smulTen a A‖ ≤ 1 * ‖a‖ * ‖A‖ := fun a A => by
    rw [one_mul]; change ‖a • A‖ ≤ ‖a‖ * ‖A‖; rw [norm_smul]
  obtain ⟨_C_bil, _hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) (m + 1)
  have hZetaPhi_hold2 :=
    Lemma05CurvedFlattening.holderData_congr (g := fun x => ζ x • Φ₀ x)
      (fun _ _ => by simp [smulTen, ζ])
      (hBil smulTen 1 zero_le_one hSmulTenNorm (convex_flatQ 2) hβ₀ hβ₁.le hZeta_hold hΦ₀_hold)
  have hZetaPhi_lit2 : LittleData (flatQ 2) (fun x => ζ x • Φ₀ x) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => by simp [smulTen, ζ])
      (Lemma05CurvedFlattening.littleData_bilinear (E := Cartesian) (m + 1)
        smulTen 1 zero_le_one hSmulTenNorm (convex_flatQ 2) hβ₀ hβ₁
        hZeta_hold hΦ₀_hold hZeta_lit hΦ₀_lit)
  obtain ⟨_C_ζ3, _hCζ3, hCut3⟩ := holderData_shellCutoff (m + 3)
  have hFdZeta_hold_succ := holderData_fderiv_flatQ (hCut3 (isOpen_flatQ 2) hst hβ₀ hβ₁.le)
  obtain ⟨_C_bil2, _hCbil2, hBil2⟩ := holderData_bilinear (E := Cartesian) (m + 2)
  have hGcut_hold_succ :=
    Lemma05CurvedFlattening.holderData_congr (g := Gcut) (fun _ _ => rfl)
      (hBil2 smulRightBil 1 zero_le_one norm_smulRightBil_le (convex_flatQ 2) hβ₀ hβ₁.le
        hFdZeta_hold_succ hu_hold)
  have hGcut_hold2 :=
    Lemma05CurvedFlattening.holderData_ofLe_convex (convex_flatQ 2) (Nat.le_succ (m + 1))
      hβ₀ hβ₁.le hGcut_hold_succ
  have hGcut_lit2 : LittleData (flatQ 2) Gcut (m + 1) β :=
    littleData_of_holder_succ_convex (convex_flatQ 2) hβ₁ hGcut_hold_succ
  have hStrainGcut_hold2 :=
    Lemma05CurvedFlattening.holderData_congr (g := fun x => (2 * η) • strain (Gcut x))
      (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_compCLM ((2 * η) • strainCLM) hGcut_hold2)
  have hStrainGcut_lit2 : LittleData (flatQ 2) (fun x => (2 * η) • strain (Gcut x)) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.littleData_compCLM ((2 * η) • strainCLM) hGcut_lit2)
  have hZeroR_hold : HolderData (flatQ 2) (0 : Cartesian → ℝ) (m + 1) β 0 :=
    Lemma05CurvedFlattening.holderData_zero (isOpen_flatQ 2) (m + 1) (β := β)
  have hZeroR_lit : LittleData (flatQ 2) (0 : Cartesian → ℝ) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.littleData_const (E := Cartesian) (isOpen_flatQ 2) (0 : ℝ)
        (m + 1) (β := β))
  have hZeroT_hold : HolderData (flatQ 2) (0 : Cartesian → Tensor) (m + 1) β 0 :=
    Lemma05CurvedFlattening.holderData_zero (isOpen_flatQ 2) (m + 1) (β := β)
  have hZeroT_lit : LittleData (flatQ 2) (0 : Cartesian → Tensor) (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.littleData_const (E := Cartesian) (isOpen_flatQ 2) (0 : Tensor)
        (m + 1) (β := β))
  obtain ⟨_C_errS, _hCerrS0, hErrS⟩ :=
    holderData_errStressOf_flatQ (m + 1) β 2 hβ₀ hβ₁.le zero_lt_two
  have hBGcut0 := holderBudget_nonneg hGcut_hold2.choose_spec
  have hErrGcut_hold2 :=
    hErrS F le_rfl zero_lt_two le_rfl hη le_rfl hBGcut0 le_rfl hZeroR_hold hGcut_hold2 hZeroT_hold
  have hErrGcut_lit2 : LittleData (flatQ 2) (F.errStressOf η 0 Gcut 0) (m + 1) β :=
    F.littleData_errStressOf η hZeroR_hold hGcut_hold2 hZeroT_hold
      hZeroR_lit hGcut_lit2 hZeroT_lit hChart
  have hBζΦ0 := holderBudget_nonneg hZetaPhi_hold2.choose_spec
  have hErrZetaPhi_hold2 :=
    hErrS F le_rfl zero_lt_two le_rfl hη le_rfl le_rfl hBζΦ0 hZeroR_hold hZeroT_hold hZetaPhi_hold2
  have hErrZetaPhi_lit2 :
      LittleData (flatQ 2) (F.errStressOf η 0 0 (fun z => ζ z • Φ₀ z)) (m + 1) β :=
    F.littleData_errStressOf η hZeroR_hold hZeroT_hold hZetaPhi_hold2
      hZeroR_lit hZeroT_lit hZetaPhi_lit2 hChart
  have hKnown_hold2 :=
    Lemma05CurvedFlattening.holderData_congr (g := Φ_known) (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_add
        (Lemma05CurvedFlattening.holderData_sub
          (Lemma05CurvedFlattening.holderData_sub hZetaPhi_hold2 hStrainGcut_hold2)
          hErrGcut_hold2)
        hErrZetaPhi_hold2)
  have hKnown_lit2 : LittleData (flatQ 2) Φ_known (m + 1) β :=
    Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.littleData_add
        (Lemma05CurvedFlattening.littleData_sub
          (Lemma05CurvedFlattening.littleData_sub hZetaPhi_lit2 hStrainGcut_lit2)
          hErrGcut_lit2)
        hErrZetaPhi_lit2)
  have hSupp : tsupport Φ_known ⊆ ball (0 : Cartesian) 2 :=
    (tsupport_subset_ball_of_zero_outside_cutoff hst fun x hfd h0 => by
      dsimp only [Φ_known, Gcut, ζ, ScaledFlattening.errStressOf]
      rw [hfd, h0]
      ext v i
      simp [stress, strain]).trans (ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2))
  have hZeroOut : ∀ x : Cartesian, (2 : ℝ) ≤ ‖x‖ → Φ_known x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hMem =>
      (not_lt.mpr hx) (mem_ball_zero_iff.mp (hSupp hMem))
  have hKnown_hold3 :=
    extend_holderData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSub23 hβ₀
      hKnown_hold2 hSupp
  have hKnown_lit3 : LittleData (flatQ 3) Φ_known (m + 1) β :=
    extend_littleData_of_tsupport zero_lt_two (isOpen_flatQ 3) inter_subset_left hSub23 hβ₀
      hKnown_lit2 hSupp
  exact ⟨hZeroOut, ⟨_, holderBudget_nonneg hKnown_hold3.choose_spec, hKnown_hold3⟩, hKnown_lit3⟩

/-- Middle Picard little-Hölder bootstrap on the flat half-space: given a smallness threshold
`lam_max` chosen solely from `(η, β, m)`, any `ScaledFlattening T (m + 1) lam 2` with
`T.K_tan * lam ≤ lam_max` on a little-Hölder chart, fixed compactly supported little-Hölder data
`(f, Φ₀, d₀, b)` on `flatQ 3` / `ball 0 3`, and a target solution `(u, p)` with big Hölder
regularity on `flatQ 2` solving `FlatHalfSpaceWeakSol` with the cut-off metric perturbation slots
`outerCutoff • F.errStressOf η p (fderiv ℝ u) 0` and `outerCutoff • F.errDivOf (fderiv ℝ u)`
(`outerCutoff := shellCutoff (3 / 2) (7 / 4)`), the target `(u, p)` satisfies `LittleData` on
`flatQ 2` at orders `(m + 2, m + 1)`. -/
private lemma flat_picard_little_of_weak {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) :
    ∃ lam_max : ℝ, 0 < lam_max ∧ lam_max ≤ 1 / 4 ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
        {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
        {lam : ℝ} (F : ScaledFlattening T (m + 1) lam 2),
        T.K_tan * lam ≤ lam_max →
        LittleTop χ.jets β →
        ∀ {Bf BΦ₀ Bd₀ Bb Bu Bp : ℝ}
          {f : Cartesian → Cartesian} {Φ₀ : Cartesian → Tensor}
          {d₀ : Cartesian → ℝ} {b : Transverse → Cartesian}
          {u : Cartesian → Cartesian} {p : Cartesian → ℝ},
          (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → f x = 0) →
          (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ₀ x = 0) →
          (∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d₀ x = 0) →
          (∀ z' : Transverse, (2 : ℝ) ≤ ‖z'‖ → b z' = 0) →
          HolderData (flatQ 3) f m β Bf →
          HolderData (flatQ 3) Φ₀ (m + 1) β BΦ₀ →
          HolderData (flatQ 3) d₀ (m + 1) β Bd₀ →
          HolderData (ball (0 : Transverse) 3) b (m + 1) β Bb →
          LittleData (flatQ 3) f m β →
          LittleData (flatQ 3) Φ₀ (m + 1) β →
          LittleData (flatQ 3) d₀ (m + 1) β →
          LittleData (ball (0 : Transverse) 3) b (m + 1) β →
          HolderData (flatQ 2) u (m + 2) β Bu →
          HolderData (flatQ 2) p (m + 1) β Bp →
          FlatHalfSpaceWeakSol η f
            (fun x => Φ₀ x + shellCutoff (3 / 2) (7 / 4) x • F.errStressOf η p (fderiv ℝ u) 0 x)
            (fun x => d₀ x + shellCutoff (3 / 2) (7 / 4) x • F.errDivOf (fderiv ℝ u) x)
            b u p →
          LittleData (flatQ 2) u (m + 2) β ∧ LittleData (flatQ 2) p (m + 1) β := by
  obtain ⟨C_pert, hCpert_nn, hPert⟩ :=
    flat_picard_cutoff_err_holder hη.le hβ₀.le hβ₁.le m
  obtain ⟨_C_solve, _hCsolve_nn, hSolve⟩ :=
    flat_picard_halfSpace_solve hη hβ₀ hβ₁ m
  obtain ⟨C_diff, hCdiff_nn, hDiff⟩ :=
    flat_picard_halfSpace_diff hη hβ₀ hβ₁ m
  have hProd_nn : 0 ≤ C_diff * C_pert := mul_nonneg hCdiff_nn hCpert_nn
  have hDen1 : 0 < C_diff * C_pert + 1 := by linarith
  have hDenPos : 0 < 8 * (C_diff * C_pert + 1) := by linarith
  let lam_max : ℝ := 1 / (8 * (C_diff * C_pert + 1))
  have hLamMax_pos : 0 < lam_max := div_pos zero_lt_one hDenPos
  have hLamMax_le : lam_max ≤ 1 / 4 := by
    dsimp only [lam_max]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  refine ⟨lam_max, hLamMax_pos, hLamMax_le, ?_⟩
  intro U c R j K χ w₀ T lam F hLamBound hChart
    Bf BΦ₀ Bd₀ Bb Bu Bp f Φ₀ d₀ b u p
    hf_supp hΦ₀_supp hd₀_supp hb_supp
    hf_hold hΦ₀_hold hd₀_hold hb_hold
    hf_lit hΦ₀_lit hd₀_lit hb_lit
    hu_hold hp_hold hSol
  let outerCutoff : Cartesian → ℝ := shellCutoff (3 / 2) (7 / 4)
  have hBf_nn : 0 ≤ Bf := holderBudget_nonneg hf_hold.choose_spec
  have hBΦ₀_nn : 0 ≤ BΦ₀ := holderBudget_nonneg hΦ₀_hold.choose_spec
  have hBd₀_nn : 0 ≤ Bd₀ := holderBudget_nonneg hd₀_hold.choose_spec
  have hBb_nn : 0 ≤ Bb := holderBudget_nonneg hb_hold.choose_spec
  have hBu_nn : 0 ≤ Bu := holderBudget_nonneg hu_hold.choose_spec
  have hBp_nn : 0 ≤ Bp := holderBudget_nonneg hp_hold.choose_spec
  have hKtl_nn : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hu_cd1 : ContDiffOn ℝ 1 u (flatQ 2) :=
    hu_hold.choose.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m + 1)))
  have hu_diff : DifferentiableOn ℝ u (flatQ 2) := hu_cd1.differentiableOn one_ne_zero
  obtain ⟨_, hErrSu_supp, hErrDu_supp, hErrSu_hold, _hErrDu_hold⟩ := hPert F hu_hold hp_hold
  let Φ_u : Cartesian → Tensor :=
    fun x => Φ₀ x + outerCutoff x • F.errStressOf η p (fderiv ℝ u) 0 x
  let d_u : Cartesian → ℝ :=
    fun x => d₀ x + outerCutoff x • F.errDivOf (fderiv ℝ u) x
  have hΦu_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ_u x = 0 := fun x hx hnorm => by
    dsimp only [Φ_u, outerCutoff]
    rw [hΦ₀_supp x hx hnorm, hErrSu_supp x hnorm, add_zero]
  have hΦu_hold : HolderData (flatQ 3) Φ_u (m + 1) β
      (BΦ₀ + C_pert * (T.K_tan * lam) * (Bu + Bp)) :=
    Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_add hΦ₀_hold hErrSu_hold)
  let B₀ : ℝ := max Bu Bp
  have hB₀_nn : 0 ≤ B₀ := le_trans hBu_nn (le_max_left Bu Bp)
  refine flat_picard_little_of_geometric_step hu_hold hp_hold hB₀_nn ?_ ?_
  · refine ⟨fun _ => (0 : Cartesian), fun _ => (0 : ℝ),
      Lemma05CurvedFlattening.littleData_const (isOpen_flatQ 2) (0 : Cartesian) (m + 2) (β := β),
      Lemma05CurvedFlattening.littleData_const (isOpen_flatQ 2) (0 : ℝ) (m + 1) (β := β),
      Lemma05CurvedFlattening.holderData_congr (fun x _ => (sub_zero (u x)).symm)
        (Lemma05CurvedFlattening.holderData_mono hu_hold (le_max_left Bu Bp)),
      Lemma05CurvedFlattening.holderData_congr (fun x _ => (sub_zero (p x)).symm)
        (Lemma05CurvedFlattening.holderData_mono hp_hold (le_max_right Bu Bp))⟩
  · intro E hE v q hv_lit hq_lit huv_hold hpq_hold
    have hv_hold : HolderData (flatQ 2) v (m + 2) β (Bu + E) :=
      Lemma05CurvedFlattening.holderData_congr (fun x _ => sub_sub_cancel (u x) (v x))
        (Lemma05CurvedFlattening.holderData_sub hu_hold huv_hold)
    have hq_hold : HolderData (flatQ 2) q (m + 1) β (Bp + E) :=
      Lemma05CurvedFlattening.holderData_congr (fun x _ => sub_sub_cancel (p x) (q x))
        (Lemma05CurvedFlattening.holderData_sub hp_hold hpq_hold)
    have hv_cd1 : ContDiffOn ℝ 1 v (flatQ 2) :=
      hv_hold.choose.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m + 1)))
    have hv_diff : DifferentiableOn ℝ v (flatQ 2) := hv_cd1.differentiableOn one_ne_zero
    obtain ⟨_, hErrSv_supp, hErrDv_supp, hErrSv_hold, hErrDv_hold⟩ := hPert F hv_hold hq_hold
    obtain ⟨hErrSv_lit, hErrDv_lit⟩ :=
      flat_picard_cutoff_err_little F η hη.le hChart hv_hold hq_hold hv_lit hq_lit
    let Φ_v : Cartesian → Tensor :=
      fun x => Φ₀ x + outerCutoff x • F.errStressOf η q (fderiv ℝ v) 0 x
    let d_v : Cartesian → ℝ :=
      fun x => d₀ x + outerCutoff x • F.errDivOf (fderiv ℝ v) x
    let B_err_v : ℝ := C_pert * (T.K_tan * lam) * ((Bu + E) + (Bp + E))
    have hB_err_v_nn : 0 ≤ B_err_v :=
      mul_nonneg (mul_nonneg hCpert_nn hKtl_nn)
        (add_nonneg (add_nonneg hBu_nn hE) (add_nonneg hBp_nn hE))
    have hΦv_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → Φ_v x = 0 := fun x hx hnorm => by
      dsimp only [Φ_v, outerCutoff]
      rw [hΦ₀_supp x hx hnorm, hErrSv_supp x hnorm, add_zero]
    have hdv_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d_v x = 0 := fun x hx hnorm => by
      dsimp only [d_v, outerCutoff]
      rw [hd₀_supp x hx hnorm, hErrDv_supp x hnorm, add_zero]
    have hΦv_hold : HolderData (flatQ 3) Φ_v (m + 1) β (BΦ₀ + B_err_v) :=
      Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
        (Lemma05CurvedFlattening.holderData_add hΦ₀_hold hErrSv_hold)
    have hdv_hold : HolderData (flatQ 3) d_v (m + 1) β (Bd₀ + B_err_v) :=
      Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
        (Lemma05CurvedFlattening.holderData_add hd₀_hold hErrDv_hold)
    have hΦv_lit : LittleData (flatQ 3) Φ_v (m + 1) β :=
      Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
        (Lemma05CurvedFlattening.littleData_add hΦ₀_lit hErrSv_lit)
    have hdv_lit : LittleData (flatQ 3) d_v (m + 1) β :=
      Lemma05CurvedFlattening.littleData_congr (fun _ _ => rfl)
        (Lemma05CurvedFlattening.littleData_add hd₀_lit hErrDv_lit)
    obtain ⟨v', q', _hv'_hold, _hq'_hold, hv'_lit, hq'_lit, hSol'⟩ :=
      hSolve hBf_nn (add_nonneg hBΦ₀_nn hB_err_v_nn) (add_nonneg hBd₀_nn hB_err_v_nn) hBb_nn
        hf_supp hΦv_supp hdv_supp hb_supp
        hf_hold hΦv_hold hdv_hold hb_hold
        hf_lit hΦv_lit hdv_lit hb_lit
    obtain ⟨_, _hErrSdiff_supp, _hErrDdiff_supp, hErrSdiff_hold, hErrDdiff_hold⟩ :=
      hPert F huv_hold hpq_hold
    let B_err_diff : ℝ := C_pert * (T.K_tan * lam) * (E + E)
    obtain ⟨hSubS, hSubD⟩ := flat_picard_cutoff_err_sub F η (p := p) (q := q) hu_diff hv_diff
    have hΦdiff_hold : HolderData (flatQ 3) (fun x => Φ_u x - Φ_v x) (m + 1) β B_err_diff := by
      refine Lemma05CurvedFlattening.holderData_congr (fun x hx => ?_) hErrSdiff_hold
      have hxHS : x ∈ halfSpace := by
        rw [flatQ_eq_halfSpace_inter] at hx
        exact hx.1
      dsimp only [Φ_u, Φ_v, outerCutoff]
      rw [hSubS x hxHS]
      abel_nf
    have hddiff_hold : HolderData (flatQ 3) (fun x => d_u x - d_v x) (m + 1) β B_err_diff := by
      refine Lemma05CurvedFlattening.holderData_congr (fun x hx => ?_) hErrDdiff_hold
      have hxHS : x ∈ halfSpace := by
        rw [flatQ_eq_halfSpace_inter] at hx
        exact hx.1
      dsimp only [d_u, d_v, outerCutoff]
      rw [hSubD x hxHS]
      ring
    have hddiff_supp : ∀ x ∈ halfSpace, (2 : ℝ) ≤ ‖x‖ → d_u x - d_v x = 0 := fun x hx hnorm => by
      dsimp only [d_u, d_v, outerCutoff]
      rw [hd₀_supp x hx hnorm, hErrDu_supp x hnorm, hErrDv_supp x hnorm]
      ring
    obtain ⟨huv'_hold, hpq'_hold⟩ :=
      hDiff hf_supp hb_supp hΦu_supp hΦv_supp hddiff_supp
        hf_hold hb_hold hΦu_hold hΦv_hold hΦdiff_hold hddiff_hold hSol hSol'
    have hHalfLe : C_diff * (B_err_diff + B_err_diff) ≤ E / 2 := by
      have hFrac_le : (C_diff * C_pert) / (C_diff * C_pert + 1) ≤ 1 :=
        (div_le_one hDen1).mpr (by linarith)
      calc C_diff * (B_err_diff + B_err_diff)
          = 4 * (C_diff * C_pert) * (T.K_tan * lam) * E := by
              dsimp only [B_err_diff]
              ring
        _ ≤ 4 * (C_diff * C_pert) * lam_max * E := by
              refine mul_le_mul_of_nonneg_right ?_ hE
              exact mul_le_mul_of_nonneg_left hLamBound (mul_nonneg (by norm_num) hProd_nn)
        _ = ((C_diff * C_pert) / (C_diff * C_pert + 1)) * (E / 2) := by
              dsimp only [lam_max]
              field_simp [hDen1.ne']
              ring
        _ ≤ 1 * (E / 2) := mul_le_mul_of_nonneg_right hFrac_le (by linarith)
        _ = E / 2 := one_mul _
    exact ⟨v', q', hv'_lit, hq'_lit,
      Lemma05CurvedFlattening.holderData_mono huv'_hold hHalfLe,
      Lemma05CurvedFlattening.holderData_mono hpq'_hold hHalfLe⟩

end LittleHolderAndPicard

/-! ### Qualitative Hölder pullbacks and the weak Stokes identity -/

section QualitativePullbackAndFDeriv

/-- Pull back qualitative `(k + 1, β)` velocity Hölder jets from `U ∩ ball c R` to `flatQ r_flat`
along `F.psi`, bypassing the `m ≤ k` restriction in `holderData_pullback_half` via
`F.holderData_psi0_uniform.1` and `holderData_comp (k + 1)`. -/
private lemma holderData_flatVel_pullback (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {u : Cartesian → Cartesian} {Bu₀ : ℝ},
      HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
      HolderData (flatQ r_flat) (F.flatVel u) (k + 1) β (C * Bu₀) := by
  let B0 : ℝ := 5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat)
  have hB0 : 0 ≤ B0 := by positivity
  obtain ⟨C, hC0, hComp⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      (k + 1) β B0 hβ₀ hβ₁ hB0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam F u Bu₀ hu
  have hBu0 : 0 ≤ Bu₀ := by
    obtain ⟨_, hJu⟩ := hu
    exact holderBudget_nonneg hJu
  have hPsi0Q : HolderData (flatQ r_flat) F.psi0 (k + 1) β B0 :=
    Lemma05CurvedFlattening.holderData_restrict (isOpen_flatQ r_flat) inter_subset_right
      F.holderData_psi0_uniform.1
  have hPsi0Max : HolderData (flatQ r_flat) F.psi0 (max 1 (k + 1)) β B0 := by
    rw [Nat.max_eq_right (Nat.succ_pos k)]
    exact hPsi0Q
  have hTrans : HolderData (Lemma05CurvedFlattening.translatePreimage T.p₀ (U ∩ ball c R))
      (fun z => u (T.p₀ + z)) (k + 1) β Bu₀ :=
    Lemma05CurvedFlattening.holderData_translate T.p₀ hu
  have hMap : MapsTo F.psi0 (flatQ r_flat)
      (Lemma05CurvedFlattening.translatePreimage T.p₀ (U ∩ ball c R)) := by
    intro y hy
    change T.p₀ + F.psi0 y ∈ U ∩ ball c R
    rw [← F.psi_eq_add_psi0]
    exact F.psi_maps_half hy
  have hPull : HolderData (flatQ r_flat) (fun y => u (F.psi y)) (k + 1) β (C * Bu₀) :=
    Lemma05CurvedFlattening.holderData_congr (fun y _ => by rw [F.psi_eq_add_psi0])
      (hComp (convex_flatQ r_flat) hMap hPsi0Max hTrans)
  have hRotNorm : ‖T.e_rot.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖T.e_rot v‖ ≤ ‖v‖; rw [T.e_rot.norm_map]
  have hRot := Lemma05CurvedFlattening.holderData_compCLM T.e_rot.toContinuousLinearMap hPull
  exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
    (Lemma05CurvedFlattening.holderData_mono hRot
      (mul_le_of_le_one_left (mul_nonneg hC0 hBu0) hRotNorm))

/-- Pull back qualitative `(k, β)` pressure Hölder jets from `U ∩ ball c R` to `flatQ r_flat`
along `F.psi`. -/
private lemma holderData_flatPres_pullback (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {p : Cartesian → ℝ} {Bp₀ : ℝ},
      HolderData (U ∩ ball c R) p k β Bp₀ →
      HolderData (flatQ r_flat) (F.flatPres p) k β (C * lam * Bp₀) := by
  obtain ⟨C, hC0, hDiv⟩ := ScaledFlattening.holderData_flatDiv k β r_flat hβ₀ hβ₁ hrFlat
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam F p Bp₀ hp
  have hBp0 : 0 ≤ Bp₀ := by
    obtain ⟨_, hJp⟩ := hp
    exact holderBudget_nonneg hJp
  exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl) (hDiv F hBp0 hp)

/-- On `flatQ r_flat`, the actual Fréchet derivative of the flattened velocity `F.flatVel u`
equals the flattened gradient `F.flatGrad (fderiv ℝ u)` whenever `u` has qualitative
`C^{k + 1, β}` jets on `U ∩ ball c R`. -/
private lemma fderiv_flatVel_eq_flatGrad
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat)
    {u : Cartesian → Cartesian} {Bu₀ : ℝ}
    (hu : HolderData (U ∩ ball c R) u (k + 1) β Bu₀)
    {y : Cartesian} (hy : y ∈ flatQ r_flat) :
    fderiv ℝ (F.flatVel u) y = F.flatGrad (fderiv ℝ u) y := by
  obtain ⟨Ju₀, _⟩ := hu
  have hu_cd1 : ContDiffOn ℝ 1 u (U ∩ ball c R) :=
    Ju₀.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hDiffU : DifferentiableAt ℝ u (F.psi y) :=
    (hu_cd1.differentiableOn one_ne_zero (F.psi y) (F.psi_maps_half hy)).differentiableAt
      (Ju₀.isOpen.mem_nhds (F.psi_maps_half hy))
  have hDrot : HasFDerivAt (fun w : Cartesian => T.e_rot w)
      T.e_rot.toContinuousLinearMap (u (F.psi y)) :=
    T.e_rot.toContinuousLinearMap.hasFDerivAt
  have hComp : HasFDerivAt (F.flatVel u)
      (T.e_rot.toContinuousLinearMap.comp
        ((fderiv ℝ u (F.psi y)).comp
          ((lam • T.e_rot.symm.toContinuousLinearMap).comp (F.M_fwd y)))) y :=
    hDrot.comp y (hDiffU.hasFDerivAt.comp y (F.psi_hasFDerivAt y hy.2))
  rw [hComp.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ScaledFlattening.flatGrad, ScaledFlattening.flatGradRaw,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul]

/-- Rewrite the flattened weak Stokes problem `F.flattened_weak_stokes` so that the weak gradient
slot and both perturbation operators (`F.errStressOf`, `F.errDivOf`) use the actual Fréchet
derivative `fderiv ℝ (F.flatVel u)`. -/
private lemma flattened_weak_stokes_fderiv
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
    {k : ℕ} {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat) {η : ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian} {Bf BΦ Bb Bu₀ : ℝ}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u (fderiv ℝ u) p f Φ d b)
    (hu : HolderData (U ∩ ball c R) u (k + 1) β Bu₀)
    (hf : ForceBound (U ∩ ball c R) β f Bf k)
    (hΦ : HolderData (U ∩ ball c R) Φ k β BΦ)
    (hb : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb) :
    LocalWeakSolution η (flatQ r_flat) (ball (0 : Cartesian) r_flat) flatWallPairing
      (F.flatVel u) (fderiv ℝ (F.flatVel u)) (F.flatPres p) (F.flatForce f)
      (fun y => F.flatStress Φ y +
        F.errStressOf η (F.flatPres p) (fderiv ℝ (F.flatVel u)) (F.flatStress Φ) y)
      (fun y => F.flatDiv d y + F.errDivOf (fderiv ℝ (F.flatVel u)) y)
      (F.flatTraction b + F.flatErrTraction b) := by
  have hFlat := F.flattened_weak_stokes hSol hf hΦ hb
  have hEqGrad : ∀ y ∈ flatQ r_flat, fderiv ℝ (F.flatVel u) y = F.flatGrad (fderiv ℝ u) y :=
    fun y hy => fderiv_flatVel_eq_flatGrad F hu hy
  have hEqGrad_ae :
      fderiv ℝ (F.flatVel u) =ᵐ[volume.restrict (flatQ r_flat)] F.flatGrad (fderiv ℝ u) :=
    (ae_restrict_mem (measurableSet_flatQ r_flat)).mono fun y hy => hEqGrad y hy
  refine
    { velocity_memLp := hFlat.velocity_memLp
      gradient_memLp := hFlat.gradient_memLp.ae_eq hEqGrad_ae.symm
      pressure_memLp := hFlat.pressure_memLp
      weakGradient := ?_
      divergence := ?_
      momentum := ?_ }
  · intro e ψ hψ hψc hψQ
    rw [hFlat.weakGradient e ψ hψ hψc hψQ]
    congr 1
    exact setIntegral_congr_fun (measurableSet_flatQ r_flat) fun y hy => by
      change ψ y • (F.flatGrad (fderiv ℝ u) y) e = ψ y • (fderiv ℝ (F.flatVel u) y) e
      rw [hEqGrad y hy]
  · filter_upwards [hFlat.divergence, ae_restrict_mem (measurableSet_flatQ r_flat)] with y hDiv hy
    have hG : fderiv ℝ (F.flatVel u) y = F.flatGrad (fderiv ℝ u) y := hEqGrad y hy
    have hErr : F.errDivOf (fderiv ℝ (F.flatVel u)) y = F.flatErrDiv (fderiv ℝ u) y := by
      dsimp only [ScaledFlattening.flatErrDiv, ScaledFlattening.errDivOf]
      rw [hG]
    rw [hG, hErr]
    exact hDiv
  · intro ψ hψ hψc hψB
    rw [← hFlat.momentum ψ hψ hψc hψB]
    refine setIntegral_congr_fun (measurableSet_flatQ r_flat) fun y hy => ?_
    have hG : fderiv ℝ (F.flatVel u) y = F.flatGrad (fderiv ℝ u) y := hEqGrad y hy
    have hErr : F.errStressOf η (F.flatPres p) (fderiv ℝ (F.flatVel u)) (F.flatStress Φ) y =
        F.flatErrStress η p (fderiv ℝ u) Φ y := by
      dsimp only [ScaledFlattening.flatErrStress, ScaledFlattening.errStressOf]
      rw [hG]
    change frobeniusPairing
        (stress η (F.flatPres p y) (fderiv ℝ (F.flatVel u) y) +
          (F.flatStress Φ y +
            F.errStressOf η (F.flatPres p) (fderiv ℝ (F.flatVel u)) (F.flatStress Φ) y))
        (fderiv ℝ ψ y) =
      frobeniusPairing
        (stress η (F.flatPres p y) (F.flatGrad (fderiv ℝ u) y) +
          (F.flatStress Φ y + F.flatErrStress η p (fderiv ℝ u) Φ y))
        (fderiv ℝ ψ y)
    rw [hG, hErr]

end QualitativePullbackAndFDeriv

/-! ### Local big Hölder a priori estimate on a curved boundary sub-ball -/

section CurvedBoundarySubBallHolder

private lemma forceBound_nonneg_local {Q : Set Cartesian} {β : ℝ} {f : Cartesian → Cartesian}
    {Bf : ℝ} {k : ℕ} (hf : ForceBound Q β f Bf k) : 0 ≤ Bf := by
  cases k with
  | zero => exact hf.1
  | succ n =>
    obtain ⟨_, hJf⟩ := hf
    exact holderBudget_nonneg hJf

/-- Local big Hölder a priori estimate on a curved boundary sub-ball `U ∩ ball T.p₀ (lam / 2)`
for a fixed positive scale `lam` and an already constructed `ScaledFlattening T k lam 2`.
The constant `C` depends only on `(η, β, k, B_wall, lam)`, never on the qualitative Hölder
budgets `Bu₀, Bp₀` of `(u, p)` or on the particular chart/point/solution. -/
lemma curved_boundary_subBall_apriori_holder
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ lam_max : ℝ, 0 < lam_max ∧ lam_max ≤ 1 / 4 ∧
      ∀ {B_wall lam : ℝ}, 0 ≤ B_wall → 0 < lam →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
            {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
            (_F : ScaledFlattening T k lam 2),
            T.K_tan * lam ≤ lam_max →
            HolderData (ball (0 : Transverse) T.r_tan) T.wallMap j β B_wall →
            ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
              {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
              {b : Cartesian → Cartesian} {Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ},
              LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing
                u (fderiv ℝ u) p f Φ d b →
              HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
              HolderData (U ∩ ball c R) p k β Bp₀ →
              ForceBound (U ∩ ball c R) β f Bf k →
              HolderData (U ∩ ball c R) Φ k β BΦ →
              HolderData (U ∩ ball c R) d k β Bd →
              HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb →
              HolderData (U ∩ ball T.p₀ (lam / 2)) u (k + 1) β
                (C * (Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)) ∧
              HolderData (U ∩ ball T.p₀ (lam / 2)) p k β
                (C * (Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)) := by
  obtain ⟨lam_max, C_dyad, hLamMaxPos, hLamMaxLe, hCdyad0, hDyad⟩ :=
    flat_apriori_dyadic hη hβ₀ hβ₁ k
  refine ⟨lam_max, hLamMaxPos, hLamMaxLe, ?_⟩
  intro B_wall lam hBwall0 hLamPos
  obtain ⟨C_u, _hCu0, hPullU⟩ :=
    holderData_flatVel_pullback k β 2 hβ₀.le hβ₁.le zero_lt_two
  obtain ⟨C_p, _hCp0, hPullP⟩ :=
    holderData_flatPres_pullback k β 2 hβ₀.le hβ₁.le zero_lt_two
  obtain ⟨C_f, hCf0, hPullF⟩ :=
    ScaledFlattening.forceBound_flatForce k β 2 hβ₀.le hβ₁.le zero_lt_two
  obtain ⟨C_Φ, hCΦ0, hPullΦ⟩ :=
    ScaledFlattening.holderData_flatStress k β 2 hβ₀.le hβ₁.le zero_lt_two
  obtain ⟨C_d, hCd0, hPullD⟩ :=
    ScaledFlattening.holderData_flatDiv k β 2 hβ₀.le hβ₁.le zero_lt_two
  obtain ⟨C_tr, hCtr0, hPullTr⟩ :=
    ScaledFlattening.holderData_flatTraction_plane k β B_wall hβ₀.le hβ₁.le hBwall0
  obtain ⟨C_errTr, hCerrTr0, hPullErrTr⟩ :=
    ScaledFlattening.holderData_flatErrTraction_plane k β 2 B_wall hβ₀.le hβ₁ zero_lt_two hBwall0
  let B_inv : ℝ := lam⁻¹ * (lam * 2 + 4 + lam⁻¹)
  have hBinv0 : 0 ≤ B_inv :=
    mul_nonneg (inv_nonneg.mpr hLamPos.le)
      (add_nonneg (add_nonneg (mul_nonneg hLamPos.le (by norm_num)) (by norm_num))
        (inv_nonneg.mpr hLamPos.le))
  obtain ⟨C_pushU, hCpushU0, hPushU⟩ :=
    ScaledFlattening.holderData_pushVel_half k β B_inv hβ₀.le hβ₁.le hBinv0
  obtain ⟨C_pushP, hCpushP0, hPushP⟩ :=
    ScaledFlattening.holderData_pushPres_half k β B_inv hβ₀.le hβ₁.le hBinv0
  let C_trTot : ℝ := C_tr + C_errTr
  let C_l2 : ℝ := max (lam ^ (-(3 : ℝ) / 2)) (lam ^ (-(1 : ℝ) / 2))
  let C_data : ℝ := max (max C_f C_Φ) (max (max C_d C_trTot) C_l2)
  let C_push : ℝ := max C_pushU (C_pushP * lam⁻¹)
  let C : ℝ := C_push * C_dyad * C_data
  have hCf_le : C_f ≤ C_data := (le_max_left C_f C_Φ).trans (le_max_left _ _)
  have hCΦ_le : C_Φ ≤ C_data := (le_max_right C_f C_Φ).trans (le_max_left _ _)
  have hCd_le : C_d ≤ C_data :=
    ((le_max_left C_d C_trTot).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCtrTot_le : C_trTot ≤ C_data :=
    ((le_max_right C_d C_trTot).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCl2_le : C_l2 ≤ C_data := (le_max_right _ C_l2).trans (le_max_right _ _)
  have hLam32_le : lam ^ (-(3 : ℝ) / 2) ≤ C_data := (le_max_left _ _).trans hCl2_le
  have hLam12_le : lam ^ (-(1 : ℝ) / 2) ≤ C_data := (le_max_right _ _).trans hCl2_le
  have hCdata0 : 0 ≤ C_data := le_trans hCf0 hCf_le
  have hCpushU_le : C_pushU ≤ C_push := le_max_left _ _
  have hCpushP_le : C_pushP * lam⁻¹ ≤ C_push := le_max_right _ _
  have hCpush0 : 0 ≤ C_push := le_trans hCpushU0 hCpushU_le
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hCpush0 hCdyad0) hCdata0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T F hLamBound hWall u p f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀
    hSol hu hp hf hΦ hd hb
  have hBf0 : 0 ≤ Bf := forceBound_nonneg_local hf
  have hBΦ0 : 0 ≤ BΦ := by
    obtain ⟨_, hJΦ⟩ := hΦ
    exact holderBudget_nonneg hJΦ
  have hBd0 : 0 ≤ Bd := by
    obtain ⟨_, hJd⟩ := hd
    exact holderBudget_nonneg hJd
  have hBb0 : 0 ≤ Bb := by
    obtain ⟨_, hJb⟩ := hb
    exact holderBudget_nonneg hJb
  have hL2u0 : 0 ≤ l2Norm (U ∩ ball c R) u := by
    unfold l2Norm
    exact ENNReal.toReal_nonneg
  have hL2p0 : 0 ≤ l2Norm (U ∩ ball c R) p := by
    unfold l2Norm
    exact ENNReal.toReal_nonneg
  have hFlatSol := flattened_weak_stokes_fderiv F hSol hu hf hΦ hb
  have hFlatU := hPullU F hu
  have hFlatP := hPullP F hp
  have hFlatF := hPullF F hBf0 hf
  have hFlatΦ := hPullΦ F hBΦ0 hΦ
  have hFlatD := hPullD F hBd0 hd
  have hFlatTr := hPullTr F hWall hBb0 hb
  have hFlatErrTr := hPullErrTr F hWall hBb0 hb
  let Bb₀ : ℝ := C_tr * lam * Bb + C_errTr * (T.K_tan * lam) * (lam * Bb)
  have hFlatB : HolderData (ball (0 : Transverse) 2)
      (fun w => (F.flatTraction b + F.flatErrTraction b) (toFlatPlane w 0)) k β Bb₀ :=
    Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_add hFlatTr hFlatErrTr)
  have hBf₀_nn : 0 ≤ C_f * lam ^ 2 * Bf :=
    mul_nonneg (mul_nonneg hCf0 (sq_nonneg lam)) hBf0
  have hBΦ₀_nn : 0 ≤ C_Φ * lam * BΦ :=
    mul_nonneg (mul_nonneg hCΦ0 hLamPos.le) hBΦ0
  have hBd₀_nn : 0 ≤ C_d * lam * Bd :=
    mul_nonneg (mul_nonneg hCd0 hLamPos.le) hBd0
  have hBb₀_nn : 0 ≤ Bb₀ :=
    add_nonneg (mul_nonneg (mul_nonneg hCtr0 hLamPos.le) hBb0)
      (mul_nonneg (mul_nonneg hCerrTr0 (mul_nonneg T.K_tan_nonneg hLamPos.le))
        (mul_nonneg hLamPos.le hBb0))
  obtain ⟨hFlatU_est, hFlatP_est⟩ :=
    hDyad F hLamBound hBf₀_nn hBΦ₀_nn hBd₀_nn hBb₀_nn
      hFlatSol hFlatU hFlatP hFlatF hFlatΦ hFlatD hFlatB
  let D_phys : ℝ := Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p
  let D_flat : ℝ :=
    C_f * lam ^ 2 * Bf + C_Φ * lam * BΦ + C_d * lam * Bd + Bb₀ +
      l2Norm (flatQ 2) (F.flatVel u) + l2Norm (flatQ 2) (F.flatPres p)
  have hDphys0 : 0 ≤ D_phys :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hBf0 hBΦ0) hBd0) hBb0) hL2u0) hL2p0
  have hLamSqLe : lam ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_mul F.lam_le F.lam_le hLamPos.le zero_le_one).trans_eq (one_mul 1)
  have hT1 : C_f * lam ^ 2 * Bf ≤ C_data * Bf := by
    have h1 : C_f * lam ^ 2 ≤ C_data := by
      calc C_f * lam ^ 2 ≤ C_f * 1 := mul_le_mul_of_nonneg_left hLamSqLe hCf0
        _ = C_f := mul_one _
        _ ≤ C_data := hCf_le
    exact mul_le_mul_of_nonneg_right h1 hBf0
  have hT2 : C_Φ * lam * BΦ ≤ C_data * BΦ := by
    have h1 : C_Φ * lam ≤ C_data := by
      calc C_Φ * lam ≤ C_Φ * 1 := mul_le_mul_of_nonneg_left F.lam_le hCΦ0
        _ = C_Φ := mul_one _
        _ ≤ C_data := hCΦ_le
    exact mul_le_mul_of_nonneg_right h1 hBΦ0
  have hT3 : C_d * lam * Bd ≤ C_data * Bd := by
    have h1 : C_d * lam ≤ C_data := by
      calc C_d * lam ≤ C_d * 1 := mul_le_mul_of_nonneg_left F.lam_le hCd0
        _ = C_d := mul_one _
        _ ≤ C_data := hCd_le
    exact mul_le_mul_of_nonneg_right h1 hBd0
  have hKtlLe1 : T.K_tan * lam ≤ 1 := hLamBound.trans (hLamMaxLe.trans (by norm_num))
  have hT4 : Bb₀ ≤ C_data * Bb := by
    have h1 : C_tr * lam ≤ C_tr := by
      calc C_tr * lam ≤ C_tr * 1 := mul_le_mul_of_nonneg_left F.lam_le hCtr0
        _ = C_tr := mul_one _
    have h2 : C_errTr * (T.K_tan * lam) * lam ≤ C_errTr := by
      have hKL : (T.K_tan * lam) * lam ≤ 1 := by
        calc (T.K_tan * lam) * lam ≤ 1 * 1 :=
              mul_le_mul hKtlLe1 F.lam_le hLamPos.le zero_le_one
          _ = 1 := one_mul 1
      calc C_errTr * (T.K_tan * lam) * lam = C_errTr * ((T.K_tan * lam) * lam) := by ring
        _ ≤ C_errTr * 1 := mul_le_mul_of_nonneg_left hKL hCerrTr0
        _ = C_errTr := mul_one _
    have hSum : C_tr * lam + C_errTr * (T.K_tan * lam) * lam ≤ C_data :=
      (add_le_add h1 h2).trans hCtrTot_le
    calc Bb₀ = (C_tr * lam + C_errTr * (T.K_tan * lam) * lam) * Bb := by dsimp only [Bb₀]; ring
      _ ≤ C_data * Bb := mul_le_mul_of_nonneg_right hSum hBb0
  have hT5 : l2Norm (flatQ 2) (F.flatVel u) ≤ C_data * l2Norm (U ∩ ball c R) u :=
    (F.memLp_flatVel hSol.velocity_memLp).2.trans
      (mul_le_mul_of_nonneg_right hLam32_le hL2u0)
  have hT6 : l2Norm (flatQ 2) (F.flatPres p) ≤ C_data * l2Norm (U ∩ ball c R) p :=
    (F.memLp_flatPres hSol.pressure_memLp).2.trans
      (mul_le_mul_of_nonneg_right hLam12_le hL2p0)
  have hDflat_le : D_flat ≤ C_data * D_phys := by
    calc D_flat
        ≤ C_data * Bf + C_data * BΦ + C_data * Bd + C_data * Bb +
            C_data * l2Norm (U ∩ ball c R) u + C_data * l2Norm (U ∩ ball c R) p := by
          dsimp only [D_flat]
          exact add_le_add
            (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6
      _ = C_data * D_phys := by dsimp only [D_phys]; ring
  let B_flat : ℝ := C_dyad * (C_data * D_phys)
  have hBflat0 : 0 ≤ B_flat := mul_nonneg hCdyad0 (mul_nonneg hCdata0 hDphys0)
  have hFlatU_1 : HolderData (flatQ ((2 : ℝ) / 2)) (F.flatVel u) (k + 1) β B_flat := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    exact Lemma05CurvedFlattening.holderData_mono hFlatU_est
      (mul_le_mul_of_nonneg_left hDflat_le hCdyad0)
  have hFlatP_1 : HolderData (flatQ ((2 : ℝ) / 2)) (F.flatPres p) k β B_flat := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    exact Lemma05CurvedFlattening.holderData_mono hFlatP_est
      (mul_le_mul_of_nonneg_left hDflat_le hCdyad0)
  have hBinvLe : lam⁻¹ * (lam * 2 + 4 + 4 * T.K_tan) ≤ B_inv := by
    have h4K : 4 * T.K_tan ≤ lam⁻¹ := by
      have h4KL : 4 * T.K_tan * lam ≤ 1 := by
        calc 4 * T.K_tan * lam = 2 * (T.K_tan * lam * 2) := by ring
          _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left F.scale_lip (by norm_num)
          _ = 1 := by norm_num
      calc 4 * T.K_tan = (4 * T.K_tan * lam) * lam⁻¹ := by
            symm
            rw [mul_assoc, mul_inv_cancel₀ hLamPos.ne', mul_one]
        _ ≤ 1 * lam⁻¹ := mul_le_mul_of_nonneg_right h4KL (inv_nonneg.mpr hLamPos.le)
        _ = lam⁻¹ := one_mul _
    dsimp only [B_inv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h4K) (inv_nonneg.mpr hLamPos.le)
  have hPushU_est := hPushU F hBinvLe hBflat0 hFlatU_1
  have hPushP_est := hPushP F hBinvLe hBflat0 hFlatP_1
  have hRadEq : lam * 2 / 4 = lam / 2 := by ring
  rw [hRadEq] at hPushU_est hPushP_est
  have hPushPullU : EqOn (F.pushVel (F.flatVel u)) u (U ∩ ball T.p₀ (lam / 2)) := fun x _ => by
    dsimp only [ScaledFlattening.pushVel, ScaledFlattening.flatVel]
    rw [F.psi_comp_inv x, T.e_rot.symm_apply_apply]
  have hPushPullP : EqOn (F.pushPres (F.flatPres p)) p (U ∩ ball T.p₀ (lam / 2)) := fun x _ => by
    dsimp only [ScaledFlattening.pushPres, ScaledFlattening.flatPres]
    rw [F.psi_comp_inv x, ← mul_assoc, inv_mul_cancel₀ hLamPos.ne', one_mul]
  have hBdU : C_pushU * B_flat ≤ C * D_phys := by
    calc C_pushU * B_flat ≤ C_push * B_flat := mul_le_mul_of_nonneg_right hCpushU_le hBflat0
      _ = C * D_phys := by dsimp only [C, B_flat]; ring
  have hBdP : C_pushP * lam⁻¹ * B_flat ≤ C * D_phys := by
    calc C_pushP * lam⁻¹ * B_flat ≤ C_push * B_flat :=
          mul_le_mul_of_nonneg_right hCpushP_le hBflat0
      _ = C * D_phys := by dsimp only [C, B_flat]; ring
  exact
    ⟨Lemma05CurvedFlattening.holderData_congr hPushPullU
       (Lemma05CurvedFlattening.holderData_mono hPushU_est hBdU),
     Lemma05CurvedFlattening.holderData_congr hPushPullP
       (Lemma05CurvedFlattening.holderData_mono hPushP_est hBdP)⟩

/-- Uniform local big Hölder a priori estimate at any curved boundary point
`χ.graphPoint w₀ ∈ closedBall c r_mid`, combining `exists_uniform_tangentGraph`,
`ScaledFlattening.ofTangentGraph`, and `curved_boundary_subBall_apriori_holder`.
Both the sub-ball radius `r_sub > 0` and the constant `C ≥ 0` depend only on
`(η, β, k, r_mid, R, K)`, never on the qualitative Hölder budgets `Bu₀, Bp₀`. -/
lemma curved_boundary_point_apriori_holder
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) {r_mid R K : ℝ} (hR_pos : 0 < R) (hrR : r_mid < R) (hK : 0 ≤ K) :
    ∃ r_sub C : ℝ, 0 < r_sub ∧ 0 ≤ C ∧
      ∀ {U : Set Cartesian} {c : Cartesian}
        (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
        {w₀ : Transverse}, w₀ ∈ χ.wallPatch →
        χ.graphPoint w₀ ∈ closedBall c r_mid →
        ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
          {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
          {b : Cartesian → Cartesian} {Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ},
          LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing
            u (fderiv ℝ u) p f Φ d b →
          HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
          HolderData (U ∩ ball c R) p k β Bp₀ →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb →
          HolderData (U ∩ ball (χ.graphPoint w₀) r_sub) u (k + 1) β
            (C * (Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)) ∧
          HolderData (U ∩ ball (χ.graphPoint w₀) r_sub) p k β
            (C * (Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)) := by
  obtain ⟨_r_tan, r_dom, K_tan, B_wall, _hr_tan, hr_dom, _hr_le, hK_tan0, hBwall0, hTanAll⟩ :=
    exists_uniform_tangentGraph (le_max_left 2 (k + 1)) hβ₀.le hβ₁ hR_pos hrR hK
  obtain ⟨lam_max, hLamMaxPos, hLamMaxLe, hSubAll⟩ :=
    curved_boundary_subBall_apriori_holder hη hβ₀ hβ₁ k
  let lam : ℝ := min 1 (min (r_dom / 4) (lam_max / (K_tan + 1)))
  have hLamPos : 0 < lam :=
    lt_min zero_lt_one (lt_min (div_pos hr_dom (by norm_num))
      (div_pos hLamMaxPos (by linarith)))
  have hLamLe : lam ≤ 1 := min_le_left _ _
  have hLamDom : 2 * lam * 2 ≤ r_dom := by
    have h1 : lam ≤ r_dom / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hLamK : K_tan * lam ≤ lam_max := by
    have h1 : lam ≤ lam_max / (K_tan + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hPos1 : 0 < K_tan + 1 := by linarith
    calc K_tan * lam ≤ K_tan * (lam_max / (K_tan + 1)) :=
          mul_le_mul_of_nonneg_left h1 hK_tan0
      _ = (K_tan / (K_tan + 1)) * lam_max := by ring
      _ ≤ 1 * lam_max :=
          mul_le_mul_of_nonneg_right ((div_le_one hPos1).mpr (by linarith)) hLamMaxPos.le
      _ = lam_max := one_mul _
  have hLamLip : K_tan * lam * 2 ≤ 1 / 2 := by
    calc K_tan * lam * 2 ≤ lam_max * 2 := mul_le_mul_of_nonneg_right hLamK (by norm_num)
      _ ≤ (1 / 4) * 2 := mul_le_mul_of_nonneg_right hLamMaxLe (by norm_num)
      _ = 1 / 2 := by norm_num
  obtain ⟨C, hC0, hSub⟩ := hSubAll hBwall0 hLamPos
  refine ⟨lam / 2, C, half_pos hLamPos, hC0, ?_⟩
  intro U c χ w₀ hw₀ hw₀_mid u p f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀ hSol hu hp hf hΦ hd hb
  obtain ⟨T, _hTtan, hTdom, hTKtan, hTWall⟩ := hTanAll χ hw₀ hw₀_mid
  let F : ScaledFlattening T k lam 2 :=
    ScaledFlattening.ofTangentGraph T k le_rfl hβ₀.le hβ₁ hLamPos hLamLe zero_lt_two
      (by rw [hTdom]; exact hLamDom) (by rw [hTKtan]; exact hLamLip)
  have hEst := hSub F (by rw [hTKtan]; exact hLamK) hTWall hSol hu hp hf hΦ hd hb
  rwa [T.p₀_eq] at hEst

end CurvedBoundarySubBallHolder

/-! ## Quantitative gluing on balls of uniform radius -/

section UniformRadiusGluing

private lemma closure_inter_open_sub_local {E : Type*} [TopologicalSpace E]
    {U B : Set E} (hB : IsOpen B) : closure U ∩ B ⊆ closure (U ∩ B) := by
  intro x ⟨hxU, hxB⟩
  rw [_root_.mem_closure_iff]
  intro s hs hxs
  obtain ⟨y, ⟨hys, hyB⟩, hyU⟩ := _root_.mem_closure_iff.mp hxU (s ∩ B) (hs.inter hB) ⟨hxs, hxB⟩
  exact ⟨y, hys, hyU, hyB⟩

private lemma closedPatchJets_jet_agree_inter_local
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U₁ U₂ : Set E} {f : E → F} {k : ℕ}
    (J₁ : ClosedPatchJets U₁ f k) (J₂ : ClosedPatchJets U₂ f k)
    {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ closure (U₁ ∩ U₂)) :
    J₁.jet j x = J₂.jet j x := by
  have hOpen : IsOpen (U₁ ∩ U₂) := J₁.isOpen.inter J₂.isOpen
  exact closedPatchJets_jet_unique (J₁.restrict hOpen inter_subset_left)
    (J₂.restrict hOpen inter_subset_right) (fun _ _ => rfl) hj hx

/-- Glue local `ClosedPatchJets` of the same function `u` on uniform-radius balls
`V ∩ ball c ρ` (`c ∈ V`) into a single `ClosedPatchJets V u k`. -/
def glueUniformClosedPatchJets
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {ρ : ℝ} (hρ : 0 < ρ)
    {u : E → F} {k : ℕ}
    (J_loc : ∀ c : E, c ∈ V → ClosedPatchJets (V ∩ ball c ρ) u k) :
    ClosedPatchJets V u k := by
  classical
  let jet_glob : ∀ j : ℕ, E → SpatialJet E F j := fun j x =>
    if hx : x ∈ closure V then
      let hEx := Metric.mem_closure_iff.mp hx (ρ / 2) (half_pos hρ)
      (J_loc hEx.choose hEx.choose_spec.1).jet j x
    else 0
  have hAgree_clos : ∀ {c : E} (hc : c ∈ V) {x : E},
      x ∈ closure V → x ∈ ball c ρ → ∀ {j : ℕ}, j ≤ k →
      jet_glob j x = (J_loc c hc).jet j x := by
    intro c hc x hxV hxBc j hj
    dsimp only [jet_glob]
    rw [dite_eq_left hxV]
    let hEx := Metric.mem_closure_iff.mp hxV (ρ / 2) (half_pos hρ)
    let c' : E := hEx.choose
    have hc' : c' ∈ V := hEx.choose_spec.1
    have hxBc' : x ∈ ball c' ρ := by
      rw [mem_ball]
      exact lt_trans hEx.choose_spec.2 (half_lt_self hρ)
    have hEqSet : (V ∩ ball c' ρ) ∩ (V ∩ ball c ρ) = V ∩ (ball c' ρ ∩ ball c ρ) := by
      ext y; simp only [mem_inter_iff]; tauto
    have hxInter : x ∈ closure ((V ∩ ball c' ρ) ∩ (V ∩ ball c ρ)) := by
      rw [hEqSet]
      exact closure_inter_open_sub_local (isOpen_ball.inter isOpen_ball) ⟨hxV, hxBc', hxBc⟩
    exact closedPatchJets_jet_agree_inter_local (J_loc c' hc') (J_loc c hc) hj hxInter
  have hContDiff : ContDiffOn ℝ k u V := by
    intro x hxV
    have hxO : x ∈ V ∩ ball x ρ := ⟨hxV, mem_ball_self hρ⟩
    exact (((J_loc x hxV).contDiffOn x hxO).contDiffAt
      ((hV.inter isOpen_ball).mem_nhds hxO)).contDiffWithinAt
  have hAgree : ∀ j ≤ k, EqOn (jet_glob j) (iteratedFDerivWithin ℝ j u V) V := by
    intro j hj x hxV
    have hxO : x ∈ V ∩ ball x ρ := ⟨hxV, mem_ball_self hρ⟩
    rw [hAgree_clos hxV (subset_closure hxV) (mem_ball_self hρ) hj,
      (J_loc x hxV).agree j hj hxO]
    exact iteratedFDerivWithin_subset inter_subset_left
      (hV.inter isOpen_ball).uniqueDiffOn hV.uniqueDiffOn
      (hContDiff.of_le (by exact_mod_cast hj)) hxO
  have hContJ : ∀ j ≤ k, ContinuousOn (jet_glob j) (closure V) := by
    intro j hj x hxV
    obtain ⟨c, hcV, hdist⟩ := Metric.mem_closure_iff.mp hxV (ρ / 2) (half_pos hρ)
    have hxBc : x ∈ ball c ρ := by
      rw [mem_ball]
      exact lt_trans hdist (half_lt_self hρ)
    have hContLoc : ContinuousOn ((J_loc c hcV).jet j) (closure V ∩ ball c ρ) :=
      ((J_loc c hcV).continuous j hj).mono (closure_inter_open_sub_local isOpen_ball)
    have hCong : EqOn (jet_glob j) ((J_loc c hcV).jet j) (closure V ∩ ball c ρ) :=
      fun y hy => hAgree_clos hcV hy.1 hy.2 hj
    have hCw : ContinuousWithinAt (jet_glob j) (closure V ∩ ball c ρ) x :=
      (hContLoc.congr hCong) x ⟨hxV, hxBc⟩
    have hBallNhds : ball c ρ ∈ 𝓝[closure V] x :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxBc)
    exact hCw.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hBallNhds)
  exact
    { isOpen := hV
      contDiffOn := hContDiff
      jet := jet_glob
      agree := hAgree
      continuous := hContJ }

/-- On `closure V ∩ ball c ρ` (`c ∈ V`), the glued closed jet agrees with the local closed jet
`J_loc c hc`. -/
lemma glueUniformClosedPatchJets_jet_eq
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {ρ : ℝ} (hρ : 0 < ρ)
    {u : E → F} {k : ℕ}
    (J_loc : ∀ c : E, c ∈ V → ClosedPatchJets (V ∩ ball c ρ) u k)
    {c : E} (hc : c ∈ V) {x : E} (hxV : x ∈ closure V) (hxB : x ∈ ball c ρ)
    {j : ℕ} (hj : j ≤ k) :
    (glueUniformClosedPatchJets hV hρ J_loc).jet j x = (J_loc c hc).jet j x := by
  have hEqSet : V ∩ (V ∩ ball c ρ) = V ∩ ball c ρ := by ext y; simp only [mem_inter_iff]; tauto
  have hxInter : x ∈ closure (V ∩ (V ∩ ball c ρ)) := by
    rw [hEqSet]
    exact closure_inter_open_sub_local isOpen_ball ⟨hxV, hxB⟩
  exact closedPatchJets_jet_agree_inter_local
    (glueUniformClosedPatchJets hV hρ J_loc) (J_loc c hc) hj hxInter

/-- Explicit gluing constant `C(k, β, ρ)` for uniform-radius `HolderData` gluing. -/
def glueUniformHolderConst (k : ℕ) (β ρ : ℝ) : ℝ :=
  (k + 1 : ℝ) + max 1 (2 / (ρ / 2) ^ β)

lemma glueUniformHolderConst_nonneg (k : ℕ) (β ρ : ℝ) :
    0 ≤ glueUniformHolderConst k β ρ :=
  add_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))

/-- Quantitative uniform-radius gluing for `HolderData`: if `u` satisfies `HolderData` of order `k`
and budget `B` on `V ∩ ball c ρ` for every `c ∈ V` with `V` open and `ρ > 0`, then `u` satisfies
`HolderData V u k β (glueUniformHolderConst k β ρ * B)` with an explicit constant depending only
on `(k, β, ρ)`. -/
theorem glue_uniform_ball_holderData
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {ρ : ℝ} (hρ : 0 < ρ)
    {u : E → F} {k : ℕ} {β B : ℝ} (hβ₀ : 0 ≤ β) (hB : 0 ≤ B)
    (hLoc : ∀ c ∈ V, HolderData (V ∩ ball c ρ) u k β B) :
    HolderData V u k β (glueUniformHolderConst k β ρ * B) := by
  classical
  let J_loc : ∀ c : E, c ∈ V → ClosedPatchJets (V ∩ ball c ρ) u k :=
    fun c hc => (hLoc c hc).choose
  have hBud : ∀ c (hc : c ∈ V), HolderBudget (J_loc c hc) β B :=
    fun c hc => (hLoc c hc).choose_spec
  let J_glob : ClosedPatchJets V u k := glueUniformClosedPatchJets hV hρ J_loc
  have hLocJet_le : ∀ c (hc : c ∈ V), ∀ q ≤ k, ∀ x ∈ closure (V ∩ ball c ρ),
      ‖(J_loc c hc).jet q x‖ ≤ B := by
    intro c hc q hq x hx
    obtain ⟨Mc, Hc, hBc, hSc⟩ := hBud c hc
    have hMc_nn : ∀ j ∈ Finset.range (k + 1), 0 ≤ Mc j := fun j hj =>
      hBc.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hMc_le : Mc q ≤ B := by
      have h1 : Mc q ≤ ∑ j ∈ Finset.range (k + 1), Mc j :=
        Finset.single_le_sum hMc_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
      linarith [hBc.H_nonneg]
    exact (hBc.jet_le q hq x hx).trans hMc_le
  have hLocInc_le : ∀ c (hc : c ∈ V), ∀ x ∈ closure (V ∩ ball c ρ),
      ∀ y ∈ closure (V ∩ ball c ρ), x ≠ y →
      ‖(J_loc c hc).jet k x - (J_loc c hc).jet k y‖ ≤ B * dist x y ^ β := by
    intro c hc x hx y hy hxy
    obtain ⟨Mc, Hc, hBc, hSc⟩ := hBud c hc
    have hMc_nn : ∀ j ∈ Finset.range (k + 1), 0 ≤ Mc j := fun j hj =>
      hBc.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hSum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), Mc j := Finset.sum_nonneg hMc_nn
    have hHc_le : Hc ≤ B := by linarith
    exact (hBc.increment_le x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right hHc_le (Real.rpow_nonneg dist_nonneg _))
  let δ : ℝ := ρ / 2
  have hδ_pos : 0 < δ := half_pos hρ
  let M_glob : ℕ → ℝ := fun _ => B
  let H_glob : ℝ := max 1 (2 / δ ^ β) * B
  have hH_nn : 0 ≤ H_glob := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hB
  have hBound_glob : J_glob.HolderBound β M_glob H_glob := by
    refine ⟨fun _ _ => hB, hH_nn, ?_, ?_⟩
    · intro q hq x hxV
      obtain ⟨c, hcV, hxBc_half⟩ := Metric.mem_closure_iff.mp hxV δ hδ_pos
      have hxBc : x ∈ ball c ρ := by
        rw [mem_ball]
        exact lt_trans hxBc_half (half_lt_self hρ)
      have hxOc : x ∈ closure (V ∩ ball c ρ) :=
        closure_inter_open_sub_local isOpen_ball ⟨hxV, hxBc⟩
      dsimp only [J_glob, M_glob]
      rw [glueUniformClosedPatchJets_jet_eq hV hρ J_loc hcV hxV hxBc hq]
      exact hLocJet_le c hcV q hq x hxOc
    · intro x hxV y hyV hxy
      dsimp only [J_glob]
      by_cases hNear : dist x y < δ
      · obtain ⟨c, hcV, hxBc_half⟩ := Metric.mem_closure_iff.mp hxV δ hδ_pos
        have hxBc : x ∈ ball c ρ := by
          rw [mem_ball]
          exact lt_trans hxBc_half (half_lt_self hρ)
        have hyBc : y ∈ ball c ρ := by
          rw [mem_ball]
          calc dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
            _ = dist x y + dist x c := by rw [dist_comm]
            _ < δ + δ := add_lt_add hNear hxBc_half
            _ = ρ := add_halves ρ
        have hxOc : x ∈ closure (V ∩ ball c ρ) :=
          closure_inter_open_sub_local isOpen_ball ⟨hxV, hxBc⟩
        have hyOc : y ∈ closure (V ∩ ball c ρ) :=
          closure_inter_open_sub_local isOpen_ball ⟨hyV, hyBc⟩
        rw [glueUniformClosedPatchJets_jet_eq hV hρ J_loc hcV hxV hxBc le_rfl,
            glueUniformClosedPatchJets_jet_eq hV hρ J_loc hcV hyV hyBc le_rfl]
        have h1 : B ≤ H_glob := le_mul_of_one_le_left hB (le_max_left 1 _)
        exact (hLocInc_le c hcV x hxOc y hyOc hxy).trans
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _))
      · have hFar : δ ≤ dist x y := not_lt.mp hNear
        obtain ⟨cx, hcxV, hxB_half⟩ := Metric.mem_closure_iff.mp hxV δ hδ_pos
        obtain ⟨cy, hcyV, hyB_half⟩ := Metric.mem_closure_iff.mp hyV δ hδ_pos
        have hxB : x ∈ ball cx ρ := by
          rw [mem_ball]
          exact lt_trans hxB_half (half_lt_self hρ)
        have hyB : y ∈ ball cy ρ := by
          rw [mem_ball]
          exact lt_trans hyB_half (half_lt_self hρ)
        have hxOx : x ∈ closure (V ∩ ball cx ρ) :=
          closure_inter_open_sub_local isOpen_ball ⟨hxV, hxB⟩
        have hyOy : y ∈ closure (V ∩ ball cy ρ) :=
          closure_inter_open_sub_local isOpen_ball ⟨hyV, hyB⟩
        rw [glueUniformClosedPatchJets_jet_eq hV hρ J_loc hcxV hxV hxB le_rfl,
            glueUniformClosedPatchJets_jet_eq hV hρ J_loc hcyV hyV hyB le_rfl]
        have hNorm : ‖(J_loc cx hcxV).jet k x - (J_loc cy hcyV).jet k y‖ ≤ 2 * B := by
          calc ‖(J_loc cx hcxV).jet k x - (J_loc cy hcyV).jet k y‖
              ≤ ‖(J_loc cx hcxV).jet k x‖ + ‖(J_loc cy hcyV).jet k y‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hLocJet_le cx hcxV k le_rfl x hxOx)
                (hLocJet_le cy hcyV k le_rfl y hyOy)
            _ = 2 * B := by ring
        have hPow : δ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ_pos.le hFar hβ₀
        have hδPow : 0 < δ ^ β := Real.rpow_pos_of_pos hδ_pos β
        have h2 : 2 ≤ (2 / δ ^ β) * dist x y ^ β := by
          calc (2 : ℝ) = (2 / δ ^ β) * δ ^ β := by field_simp [hδPow.ne']
            _ ≤ (2 / δ ^ β) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (by positivity)
        calc ‖(J_loc cx hcxV).jet k x - (J_loc cy hcyV).jet k y‖
            ≤ 2 * B := hNorm
          _ ≤ ((2 / δ ^ β) * dist x y ^ β) * B := mul_le_mul_of_nonneg_right h2 hB
          _ = ((2 / δ ^ β) * B) * dist x y ^ β := by ring
          _ ≤ H_glob * dist x y ^ β := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
              exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hB
  refine ⟨J_glob, M_glob, H_glob, hBound_glob, ?_⟩
  have hSum : (∑ q ∈ Finset.range (k + 1), M_glob q) + H_glob =
      glueUniformHolderConst k β ρ * B := by
    simp only [M_glob, Finset.sum_const, Finset.card_range, nsmul_eq_mul, H_glob, δ,
      glueUniformHolderConst]
    push_cast
    ring
  exact hSum.le

/-- Uniform-radius gluing for `LittleData`: if `V` is open and bounded in a proper normed space
and `u` satisfies `LittleData (V ∩ ball c ρ) u k β` for every `c ∈ V` with `ρ > 0`, then
`LittleData V u k β`. -/
theorem glue_uniform_ball_littleData
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    {ρ : ℝ} (hρ : 0 < ρ)
    {u : E → F} {k : ℕ} {β : ℝ}
    (hLoc : ∀ c ∈ V, LittleData (V ∩ ball c ρ) u k β) :
    LittleData V u k β := by
  classical
  let J_loc : ∀ c : E, c ∈ V → ClosedPatchJets (V ∩ ball c ρ) u k :=
    fun c hc => (hLoc c hc).choose
  have hLittle : ∀ c (hc : c ∈ V), LittleTop (J_loc c hc) β :=
    fun c hc => (hLoc c hc).choose_spec
  let J_glob : ClosedPatchJets V u k := glueUniformClosedPatchJets hV hρ J_loc
  refine ⟨J_glob, fun ε hε => ?_⟩
  have hClos_cpt : IsCompact (closure V) := hV_bdd.isCompact_closure
  have hCover : closure V ⊆ ⋃ c : V, ball c.1 (ρ / 2) := by
    intro x hxV
    obtain ⟨c, hcV, hdist⟩ := Metric.mem_closure_iff.mp hxV (ρ / 2) (half_pos hρ)
    exact mem_iUnion.mpr ⟨⟨c, hcV⟩, by rwa [mem_ball]⟩
  obtain ⟨s, hs_cov⟩ := hClos_cpt.elim_finite_subcover
    (fun c : V => ball c.1 (ρ / 2))
    (fun _ => isOpen_ball)
    hCover
  by_cases hs_ne : s.Nonempty
  · let δ_loc : V → ℝ := fun c => (hLittle c.1 c.2 ε hε).choose
    have hδ_loc_pos : ∀ c : V, 0 < δ_loc c :=
      fun c => (hLittle c.1 c.2 ε hε).choose_spec.1
    have hδ_loc_mod : ∀ c : V, ∀ x ∈ closure (V ∩ ball c.1 ρ), ∀ y ∈ closure (V ∩ ball c.1 ρ),
        dist x y < δ_loc c →
        ‖(J_loc c.1 c.2).jet k x - (J_loc c.1 c.2).jet k y‖ ≤ ε * dist x y ^ β :=
      fun c => (hLittle c.1 c.2 ε hε).choose_spec.2
    let δ_min : ℝ := s.inf' hs_ne δ_loc
    have hδ_min_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff hs_ne).mpr fun c _ => hδ_loc_pos c
    refine ⟨min (ρ / 2) δ_min, lt_min (half_pos hρ) hδ_min_pos, ?_⟩
    intro x hxV y hyV hxy
    rcases mem_iUnion₂.mp (hs_cov hxV) with ⟨c, hcs, hxBc_half⟩
    have hxBc : x ∈ ball c.1 ρ :=
      ball_subset_ball (half_lt_self hρ).le hxBc_half
    have hyBc : y ∈ ball c.1 ρ := by
      rw [mem_ball] at hxBc_half ⊢
      calc dist y c.1 ≤ dist y x + dist x c.1 := dist_triangle _ _ _
        _ = dist x y + dist x c.1 := by rw [dist_comm]
        _ < min (ρ / 2) δ_min + ρ / 2 := add_lt_add hxy hxBc_half
        _ ≤ ρ / 2 + ρ / 2 := add_le_add (min_le_left _ _) le_rfl
        _ = ρ := add_halves ρ
    have hxOc : x ∈ closure (V ∩ ball c.1 ρ) :=
      closure_inter_open_sub_local isOpen_ball ⟨hxV, hxBc⟩
    have hyOc : y ∈ closure (V ∩ ball c.1 ρ) :=
      closure_inter_open_sub_local isOpen_ball ⟨hyV, hyBc⟩
    have hxy_c : dist x y < δ_loc c :=
      lt_of_lt_of_le (lt_of_lt_of_le hxy (min_le_right _ _)) (Finset.inf'_le δ_loc hcs)
    dsimp only [J_glob]
    rw [glueUniformClosedPatchJets_jet_eq hV hρ J_loc c.2 hxV hxBc le_rfl,
        glueUniformClosedPatchJets_jet_eq hV hρ J_loc c.2 hyV hyBc le_rfl]
    exact hδ_loc_mod c x hxOc y hyOc hxy_c
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hxV
    rcases mem_iUnion₂.mp (hs_cov hxV) with ⟨c, hcs, _⟩
    exact absurd ⟨c, hcs⟩ hs_ne

end UniformRadiusGluing

/-! ## Section 4: Interior-Ball Weak-Solution Restriction -/

section InteriorBallWeakRestriction

private lemma weakDerivative_restrict_subset {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure G} {V Ω : Set G} {u : G → F} {D : G → G →L[ℝ] F}
    (hV : V ⊆ Ω) (h : WeakDerivative μ Ω u D) : WeakDerivative μ V u D := by
  intro e ψ hψ hψc hψV
  have hval (x : G) (hx : x ∉ V) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hψV hs))]
    simp
  have hder (x : G) (hx : x ∉ V) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψV hs)), zero_smul]
  have htest := h e ψ hψ hψc (hψV.trans hV)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hval,
    setIntegral_eq_integral_of_forall_compl_eq_zero hder]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hval x (fun hx' => hx (hV hx'))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hder x (fun hx' => hx (hV hx')))] at htest

/-- Every wall graph point of a boundary chart lies outside the open chart domain
`U ∩ ball c R`, by the strict graph inequality in `χ.domain`. -/
lemma boundaryChart_graphPoint_notMem_domain {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (w : Transverse) :
    χ.graphPoint w ∉ U ∩ ball c R := by
  intro hmem
  rw [χ.domain] at hmem
  have hEq : χ.e (χ.graphPoint w - c) = WithLp.toLp 2 ![w 0, w 1, χ.a w] := by
    dsimp only [BoundaryChart.graphPoint]
    rw [add_sub_cancel_left, χ.e.apply_symm_apply]
  have hHor : horizontal (χ.e (χ.graphPoint w - c)) = w := by
    rw [hEq]
    ext i
    fin_cases i <;> rfl
  have hCoord2 : χ.e (χ.graphPoint w - c) 2 = χ.a w := by
    rw [hEq]
    rfl
  have hlt : χ.a w < χ.a w := by
    have hAbove := hmem.2
    rw [hHor, hCoord2] at hAbove
    exact hAbove
  exact lt_irrefl (χ.a w) hlt

/-- Any wall graph point in `χ.wallPatch` lies outside any subset `S ⊆ U ∩ ball c R`. -/
lemma boundaryChart_graphPoint_notMem_subset {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) {S : Set Cartesian}
    (hS : S ⊆ U ∩ ball c R) {w : Transverse} (_hw : w ∈ χ.wallPatch) :
    χ.graphPoint w ∉ S :=
  fun hwS => boundaryChart_graphPoint_notMem_domain χ w (hS hwS)

/-- A test field supported in a subset `S ⊆ U ∩ ball c R` has zero boundary-chart wall pairing. -/
lemma boundaryChart_wallPairing_eq_zero_of_tsupport_subset {U : Set Cartesian} {c : Cartesian}
    {R : ℝ} {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) {S : Set Cartesian}
    (hS : S ⊆ U ∩ ball c R) (b ψ : Cartesian → Cartesian) (hψS : tsupport ψ ⊆ S) :
    χ.wallPairing b ψ = 0 := by
  dsimp only [BoundaryChart.wallPairing]
  have hZero : ∀ w : Transverse,
      ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w = 0 := by
    intro w
    have hNotS : χ.graphPoint w ∉ S :=
      fun hwS => boundaryChart_graphPoint_notMem_domain χ w (hS hwS)
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hNotS (hψS hs)), inner_zero_right, zero_mul]
  simp [hZero]

/-- Restriction of a boundary-chart `LocalWeakSolution` on `Q = U ∩ ball c R` to an interior ball
`S = ball x R_s ⊆ Q`, with no wall contribution. -/
theorem localWeakSolution_boundary_restrict_interiorBall {η : ℝ} {U : Set Cartesian}
    {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K)
    {x : Cartesian} {R_s : ℝ} (hS : ball x R_s ⊆ U ∩ ball c R)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b) :
    LocalWeakSolution η (ball x R_s) (ball x R_s) (fun _ _ => 0) u G p f Φ d b where
  velocity_memLp := hSol.velocity_memLp.mono_measure (Measure.restrict_mono hS le_rfl)
  gradient_memLp := hSol.gradient_memLp.mono_measure (Measure.restrict_mono hS le_rfl)
  pressure_memLp := hSol.pressure_memLp.mono_measure (Measure.restrict_mono hS le_rfl)
  weakGradient := weakDerivative_restrict_subset hS hSol.weakGradient
  divergence := hSol.divergence.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))
  momentum := by
    intro ψ hψ hψc hψS
    have hψT : tsupport ψ ⊆ ball c R := hψS.trans (hS.trans inter_subset_right)
    have hMom := hSol.momentum ψ hψ hψc hψT
    have hWall : χ.wallPairing b ψ = 0 :=
      boundaryChart_wallPairing_eq_zero_of_tsupport_subset χ hS b ψ hψS
    have hLHS_zero : ∀ y ∉ ball x R_s,
        frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y) = 0 := by
      intro y hy
      rw [fderiv_of_notMem_tsupport ℝ (fun hs => hy (hψS hs))]
      simp [frobeniusPairing]
    have hRHS_zero : ∀ y ∉ ball x R_s, ⟪f y, ψ y⟫_ℝ = 0 := by
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hψS hs)), inner_zero_right]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hLHS_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero hRHS_zero, add_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hLHS_zero y (fun hyS => hy (hS hyS))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hRHS_zero y (fun hyS => hy (hS hyS))),
      hWall, add_zero] at hMom
    exact hMom

/-- Interior-chart packaging of `localWeakSolution_boundary_restrict_interiorBall`, matching the
`LocalChart.interior` signature used by `localStatement_interior`. -/
theorem localWeakSolution_boundary_restrict_localChart_interior {η : ℝ} {U : Set Cartesian}
    {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K)
    {x : Cartesian} {R_s : ℝ} (hS : ball x R_s ⊆ U ∩ ball c R)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b) :
    LocalWeakSolution η (U ∩ ball x R_s) (ball x R_s)
      (LocalChart.interior (j := j) (β := β) (K := K) (hS.trans inter_subset_left)).wallPairing
      u G p f Φ d b := by
  rw [inter_eq_right.mpr (hS.trans inter_subset_left)]
  exact localWeakSolution_boundary_restrict_interiorBall χ hS hSol

end InteriorBallWeakRestriction

/-- A uniform patch around each interior point either stays in the chart domain at twice
the radius or lies in a patch centered on a wall point. Convexity of the ball and continuity
of the graph locate the wall point along a crossing of the graph. -/
lemma exists_uniform_boundary_or_interior_ball
    {r r_mid R r_sub : ℝ} (hrMid : r < r_mid) (hMidR : r_mid < R)
    (hSub : 0 < r_sub) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {U : Set Cartesian} {c : Cartesian} {j : ℕ} {β K : ℝ}
        (χ : BoundaryChart U c R j β K) {x : Cartesian}, x ∈ U ∩ ball c r →
        ball x (2 * ρ) ⊆ U ∩ ball c R ∨
          ∃ w ∈ χ.wallPatch, χ.graphPoint w ∈ closedBall c r_mid ∧
            ball x ρ ⊆ ball (χ.graphPoint w) r_sub := by
  let ρ : ℝ := min (r_sub / 4) ((r_mid - r) / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρSub : ρ ≤ r_sub / 4 := min_le_left _ _
  have hρMid : ρ ≤ (r_mid - r) / 4 := min_le_right _ _
  refine ⟨ρ, hρ, ?_⟩
  intro U c j β K χ x hx
  by_cases hInside : ball x (2 * ρ) ⊆ U ∩ ball c R
  · exact Or.inl hInside
  right
  change ¬ ∀ z ∈ ball x (2 * ρ), z ∈ U ∩ ball c R at hInside
  push Not at hInside
  obtain ⟨y, hyBall, hy⟩ := hInside
  have hBallMid : ball x (2 * ρ) ⊆ ball c r_mid := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have hxc := mem_ball.mp hx.2
    linarith [dist_triangle z x c]
  have hBallR : ball x (2 * ρ) ⊆ ball c R :=
    hBallMid.trans (ball_subset_ball hMidR.le)
  let W : Cartesian → Transverse := fun z => horizontal (χ.e (z - c))
  have hW : MapsTo W (ball c R) (ball 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hNorm : ‖W z‖ ≤ ‖χ.e (z - c)‖ := by
      dsimp only [W]
      rw [← horizontalCLM_apply]
      exact ((horizontalCLM.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_horizontalCLM_le))
    rw [LinearIsometryEquiv.norm_map] at hNorm
    exact hNorm.trans_lt (by simpa [dist_eq_norm] using hz)
  let height : Cartesian → ℝ := fun z => χ.e (z - c) 2 - χ.a (W z)
  have hAffine : Continuous (fun z : Cartesian => χ.e (z - c)) :=
    χ.e.continuous.comp (continuous_id.sub continuous_const)
  have hWC : Continuous W :=
    (horizontalCLM.continuous.comp hAffine).congr fun z => horizontalCLM_apply (χ.e (z - c))
  have hHeight : ContinuousOn height (ball c R) :=
    (((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous.comp hAffine).continuousOn).sub
      (χ.jets.contDiffOn.continuousOn.comp hWC.continuousOn hW)
  have hxBall : x ∈ ball x (2 * ρ) := mem_ball_self (by positivity)
  have hxPos : 0 < height x := by
    have hxChart : x ∈ U ∩ ball c R := ⟨hx.1, hBallR hxBall⟩
    rw [χ.domain] at hxChart
    exact sub_pos.mpr hxChart.2
  have hyNonpos : height y ≤ 0 := by
    refine le_of_not_gt fun hPos => hy ?_
    rw [χ.domain]
    exact ⟨hBallR hyBall, sub_pos.mp hPos⟩
  obtain ⟨z, hz, hzHeight⟩ :=
    (convex_ball x (2 * ρ)).isPreconnected.intermediate_value hyBall hxBall
      (hHeight.mono hBallR) (show (0 : ℝ) ∈ Icc (height y) (height x) from
        ⟨hyNonpos, hxPos.le⟩)
  have hZCoord : χ.a (W z) = χ.e (z - c) 2 :=
    (sub_eq_zero.mp hzHeight).symm
  have hZ : χ.graphPoint (W z) = z := by
    have hCoords : WithLp.toLp 2 ![(W z) 0, (W z) 1, χ.a (W z)] = χ.e (z - c) := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hZCoord
    simp only [BoundaryChart.graphPoint, hCoords, χ.e.symm_apply_apply, add_sub_cancel]
  refine ⟨W z, ⟨hW (hBallR hz), hZ.symm ▸ hBallR hz⟩, ?_, ?_⟩
  · rw [hZ]
    exact ball_subset_closedBall (hBallMid hz)
  · rw [hZ]
    intro v hv
    rw [mem_ball] at hv hz ⊢
    linarith [dist_triangle v x z, dist_comm x z]

/-! ## Section 5: Global Curved-Boundary A Priori Schauder Estimate -/

section CurvedAprioriExports

private lemma forceBound_restrict_local {Q S : Set Cartesian} (hS : IsOpen S) (hSQ : S ⊆ Q)
    {β : ℝ} {f : Cartesian → Cartesian} {Bf : ℝ} {k : ℕ}
    (hf : ForceBound Q β f Bf k) : ForceBound S β f Bf k := by
  cases k with
  | zero =>
    exact ⟨hf.1, hf.2.1.mono_set hSQ,
      hf.2.2.filter_mono (ae_mono (Measure.restrict_mono hSQ le_rfl))⟩
  | succ _ =>
    exact Lemma05CurvedFlattening.holderData_restrict hS hSQ hf

private lemma l2Norm_mono_subset {G : Type*} [NormedAddCommGroup G]
    {S Q : Set Cartesian} (hSQ : S ⊆ Q) {w : Cartesian → G}
    (hw : MemLp w 2 (volume.restrict Q)) :
    l2Norm S w ≤ l2Norm Q w := by
  unfold l2Norm
  exact ENNReal.toReal_mono hw.2.ne (eLpNorm_mono_measure w (Measure.restrict_mono hSQ le_rfl))

/-- Uniform curved-boundary a priori Schauder estimate for solutions possessing qualitative
`HolderData` on the outer boundary chart (`U ∩ ball c R`). -/
theorem curved_apriori_boundary_holder :
    ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R → 0 ≤ K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ),
          LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u (fderiv ℝ u) p f Φ d b →
          HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
          HolderData (U ∩ ball c R) p k β Bp₀ →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          (LocalChart.boundary χ).TractionData b k β Bb →
          ∃ (Bu Bp : ℝ),
            HolderData (U ∩ ball c r) u (k + 1) β Bu ∧
            HolderData (U ∩ ball c r) p k β Bp ∧
            Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
              l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p) := by
  intro η β hη hβ₀ hβ₁ k r R K hr hrR hK
  have hR_pos : 0 < R := lt_trans hr hrR
  let r_mid : ℝ := (r + R) / 2
  have hr_mid : r < r_mid := by dsimp only [r_mid]; linarith
  have hmid_R : r_mid < R := by dsimp only [r_mid]; linarith
  obtain ⟨r_sub, C_bdry, hr_sub, hC_bdry0, hBdryPt⟩ :=
    curved_boundary_point_apriori_holder hη hβ₀ hβ₁ k hR_pos hmid_R hK
  obtain ⟨ρ, hρ, hCover⟩ :=
    exists_uniform_boundary_or_interior_ball hr_mid hmid_R hr_sub
  have hρ2 : ρ < 2 * ρ := by linarith
  obtain ⟨C_int, hC_int0, hIntAll⟩ :=
    Lemma05InteriorSchauder.localStatement_interior η β hη hβ₀ hβ₁ k ρ (2 * ρ) K hρ hρ2
  let C_loc : ℝ := max C_bdry C_int
  have hC_bdry_le : C_bdry ≤ C_loc := le_max_left _ _
  have hC_int_le : C_int ≤ C_loc := le_max_right _ _
  have hC_loc0 : 0 ≤ C_loc := le_trans hC_bdry0 hC_bdry_le
  let C : ℝ := (glueUniformHolderConst (k + 1) β ρ + glueUniformHolderConst k β ρ) * C_loc
  have hC0 : 0 ≤ C :=
    mul_nonneg
      (add_nonneg (glueUniformHolderConst_nonneg (k + 1) β ρ)
        (glueUniformHolderConst_nonneg k β ρ))
      hC_loc0
  refine ⟨C, hC0, ?_⟩
  intro U c χ u p f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀ hSol hu hp hf hΦ hd hb
  change HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb at hb
  have hBf0 : 0 ≤ Bf := forceBound_nonneg_local hf
  have hBΦ0 : 0 ≤ BΦ := holderBudget_nonneg hΦ.choose_spec
  have hBd0 : 0 ≤ Bd := holderBudget_nonneg hd.choose_spec
  have hBb0 : 0 ≤ Bb := holderBudget_nonneg hb.choose_spec
  have hL2u0 : 0 ≤ l2Norm (U ∩ ball c R) u := by
    unfold l2Norm
    exact ENNReal.toReal_nonneg
  have hL2p0 : 0 ≤ l2Norm (U ∩ ball c R) p := by
    unfold l2Norm
    exact ENNReal.toReal_nonneg
  let D : ℝ := Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p
  have hD0 : 0 ≤ D :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hBf0 hBΦ0) hBd0) hBb0) hL2u0) hL2p0
  let B_loc : ℝ := C_loc * D
  have hB_loc0 : 0 ≤ B_loc := mul_nonneg hC_loc0 hD0
  let V : Set Cartesian := U ∩ ball c r
  have hQ_open : IsOpen (U ∩ ball c R) := hu.choose.isOpen
  have hV_eq : V = (U ∩ ball c R) ∩ ball c r := by
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, ball_subset_ball hrR.le hy.2⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact hQ_open.inter isOpen_ball
  have hu_cont : ContinuousOn u (U ∩ ball c R) := hu.choose.contDiffOn.continuousOn
  have hp_cont : ContinuousOn p (U ∩ ball c R) := hp.choose.contDiffOn.continuousOn
  have hPatch : ∀ x ∈ V,
      HolderData (V ∩ ball x ρ) u (k + 1) β B_loc ∧
      HolderData (V ∩ ball x ρ) p k β B_loc := by
    intro x hxV
    have hVx_open : IsOpen (V ∩ ball x ρ) := hV_open.inter isOpen_ball
    rcases hCover χ hxV with hInt | ⟨w, hwPatch, hwMid, hBallSub⟩
    · let hBall2 : ball x (2 * ρ) ⊆ ball x (2 * ρ) := Subset.rfl
      have hInter2 : ball x (2 * ρ) ∩ ball x (2 * ρ) = ball x (2 * ρ) :=
        inter_self (ball x (2 * ρ))
      have hInter1 : ball x (2 * ρ) ∩ ball x ρ = ball x ρ :=
        inter_eq_right.mpr (ball_subset_ball hρ2.le)
      have hSol_int : LocalWeakSolution η (ball x (2 * ρ) ∩ ball x (2 * ρ)) (ball x (2 * ρ))
          (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall2).wallPairing
          u (fderiv ℝ u) p f Φ d b := by
        rw [hInter2]
        exact localWeakSolution_boundary_restrict_interiorBall χ hInt hSol
      have hf_int : ForceBound (ball x (2 * ρ) ∩ ball x (2 * ρ)) β f Bf k := by
        rw [hInter2]
        exact forceBound_restrict_local isOpen_ball hInt hf
      have hΦ_int : HolderData (ball x (2 * ρ) ∩ ball x (2 * ρ)) Φ k β BΦ := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hΦ
      have hd_int : HolderData (ball x (2 * ρ) ∩ ball x (2 * ρ)) d k β Bd := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hd
      have hb_int :
          (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall2).TractionData
            b k β 0 :=
        le_rfl
      obtain ⟨ur, pr, Bu_x, Bp_x, hur_ae, hpr_ae, hur_hold, hpr_hold, hBuBp_x, _⟩ :=
        hIntAll (ball x (2 * ρ)) x hBall2 u (fderiv ℝ u) p f Φ d b Bf BΦ Bd 0
          hSol_int hf_int hΦ_int hd_int hb_int
      rw [hInter1] at hur_ae hpr_ae hur_hold hpr_hold
      rw [hInter2] at hBuBp_x
      have hBu_x0 : 0 ≤ Bu_x := holderBudget_nonneg hur_hold.choose_spec
      have hBp_x0 : 0 ≤ Bp_x := holderBudget_nonneg hpr_hold.choose_spec
      have hl2_u : l2Norm (ball x (2 * ρ)) u ≤ l2Norm (U ∩ ball c R) u :=
        l2Norm_mono_subset hInt hSol.velocity_memLp
      have hl2_p : l2Norm (ball x (2 * ρ)) p ≤ l2Norm (U ∩ ball c R) p :=
        l2Norm_mono_subset hInt hSol.pressure_memLp
      have hData_le :
          Bf + BΦ + Bd + 0 + l2Norm (ball x (2 * ρ)) u + l2Norm (ball x (2 * ρ)) p ≤ D := by
        dsimp only [D]
        linarith [hBb0, hl2_u, hl2_p]
      have hSum_le : Bu_x + Bp_x ≤ B_loc :=
        hBuBp_x.trans ((mul_le_mul_of_nonneg_left hData_le hC_int0).trans
          (mul_le_mul_of_nonneg_right hC_int_le hD0))
      have hBu_le : Bu_x ≤ B_loc := by linarith [hBp_x0, hSum_le]
      have hBp_le : Bp_x ≤ B_loc := by linarith [hBu_x0, hSum_le]
      have hSub1 : ball x ρ ⊆ U ∩ ball c R := (ball_subset_ball hρ2.le).trans hInt
      have hur_eq : EqOn ur u (ball x ρ) :=
        Measure.eqOn_open_of_ae_eq hur_ae isOpen_ball hur_hold.choose.contDiffOn.continuousOn
          (hu_cont.mono hSub1)
      have hpr_eq : EqOn pr p (ball x ρ) :=
        Measure.eqOn_open_of_ae_eq hpr_ae isOpen_ball hpr_hold.choose.contDiffOn.continuousOn
          (hp_cont.mono hSub1)
      have hu_ball : HolderData (ball x ρ) u (k + 1) β B_loc :=
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_congr hur_eq hur_hold) hBu_le
      have hp_ball : HolderData (ball x ρ) p k β B_loc :=
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_congr hpr_eq hpr_hold) hBp_le
      exact ⟨Lemma05CurvedFlattening.holderData_restrict hVx_open inter_subset_right hu_ball,
        Lemma05CurvedFlattening.holderData_restrict hVx_open inter_subset_right hp_ball⟩
    · obtain ⟨hu_sub, hp_sub⟩ := hBdryPt χ hwPatch hwMid hSol hu hp hf hΦ hd hb
      have hVx_sub : V ∩ ball x ρ ⊆ U ∩ ball (χ.graphPoint w) r_sub :=
        fun z hz => ⟨hz.1.1, hBallSub hz.2⟩
      have hPad_bdry : C_bdry * D ≤ B_loc := mul_le_mul_of_nonneg_right hC_bdry_le hD0
      exact ⟨Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hVx_open hVx_sub hu_sub) hPad_bdry,
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hVx_open hVx_sub hp_sub) hPad_bdry⟩
  have hu_glob : HolderData V u (k + 1) β (glueUniformHolderConst (k + 1) β ρ * B_loc) :=
    glue_uniform_ball_holderData hV_open hρ hβ₀.le hB_loc0 fun x hx => (hPatch x hx).1
  have hp_glob : HolderData V p k β (glueUniformHolderConst k β ρ * B_loc) :=
    glue_uniform_ball_holderData hV_open hρ hβ₀.le hB_loc0 fun x hx => (hPatch x hx).2
  refine ⟨glueUniformHolderConst (k + 1) β ρ * B_loc,
    glueUniformHolderConst k β ρ * B_loc, hu_glob, hp_glob, ?_⟩
  have hEqBound :
      glueUniformHolderConst (k + 1) β ρ * B_loc + glueUniformHolderConst k β ρ * B_loc = C * D := by
    dsimp only [B_loc, C]
    ring
  exact hEqBound.le

/-- Glues the curved boundary sub-ball little estimates to the interior estimates on a
finite uniform-radius cover of the smaller chart. -/
theorem curved_apriori_boundary_little_of_boundary_points
    (hPoints :
      ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∀ (r_mid R K : ℝ), 0 < R → r_mid < R → 0 ≤ K →
      ∃ r_sub : ℝ, 0 < r_sub ∧
        ∀ {U : Set Cartesian} {c : Cartesian}
          (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          {w₀ : Transverse}, w₀ ∈ χ.wallPatch → χ.graphPoint w₀ ∈ closedBall c r_mid →
          ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
            {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
            {b : Cartesian → Cartesian} {Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ},
            LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u (fderiv ℝ u) p f Φ d b →
            HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
            HolderData (U ∩ ball c R) p k β Bp₀ →
            ForceBound (U ∩ ball c R) β f Bf k →
            HolderData (U ∩ ball c R) Φ k β BΦ →
            HolderData (U ∩ ball c R) d k β Bd →
            (LocalChart.boundary χ).TractionData b k β Bb →
            LittleTop χ.jets β →
            ForceLittle (U ∩ ball c R) β f k →
            LittleData (U ∩ ball c R) Φ k β →
            LittleData (U ∩ ball c R) d k β →
            (LocalChart.boundary χ).TractionLittle b k →
            LittleData (U ∩ ball (χ.graphPoint w₀) r_sub) u (k + 1) β ∧
            LittleData (U ∩ ball (χ.graphPoint w₀) r_sub) p k β) :
    Lemma05LittleHolderLocal.CurvedAprioriBoundaryLittleInput := by
  intro η β hη hβ₀ hβ₁ k hk r R K hr hrR hK
  have hR_pos : 0 < R := hr.trans hrR
  let r_mid : ℝ := (r + R) / 2
  have hr_mid : r < r_mid := by dsimp only [r_mid]; linarith
  have hmid_R : r_mid < R := by dsimp only [r_mid]; linarith
  obtain ⟨r_sub, hr_sub, hBoundary⟩ :=
    hPoints η β hη hβ₀ hβ₁ k hk r_mid R K hR_pos hmid_R hK
  obtain ⟨ρ, hρ, hCover⟩ := exists_uniform_boundary_or_interior_ball hr_mid hmid_R hr_sub
  have hρ2 : ρ < 2 * ρ := by linarith
  obtain ⟨_, _, hInterior⟩ :=
    Lemma05InteriorSchauder.localStatement_interior η β hη hβ₀ hβ₁ k ρ (2 * ρ) K hρ hρ2
  intro U c χ u p f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀ hSol hu hp hf hΦ hd hb hχL hfL hΦL hdL hbL
  let V : Set Cartesian := U ∩ ball c r
  have hV_open : IsOpen V := by
    have hV_eq : V = (U ∩ ball c R) ∩ ball c r := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, ball_subset_ball hrR.le hx.2⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [hV_eq]
    exact hu.choose.isOpen.inter isOpen_ball
  have hV_bdd : Bornology.IsBounded V := (isBounded_ball (x := c) (r := r)).subset inter_subset_right
  have hPatch : ∀ x ∈ V,
      LittleData (V ∩ ball x ρ) u (k + 1) β ∧ LittleData (V ∩ ball x ρ) p k β := by
    intro x hxV
    have hVx_open : IsOpen (V ∩ ball x ρ) := hV_open.inter isOpen_ball
    rcases hCover χ hxV with hInt | ⟨w, hwPatch, hwMid, hBallSub⟩
    · let hBall2 : ball x (2 * ρ) ⊆ ball x (2 * ρ) := Subset.rfl
      have hInter2 : ball x (2 * ρ) ∩ ball x (2 * ρ) = ball x (2 * ρ) :=
        inter_self (ball x (2 * ρ))
      have hInter1 : ball x (2 * ρ) ∩ ball x ρ = ball x ρ :=
        inter_eq_right.mpr (ball_subset_ball hρ2.le)
      have hSol_int : LocalWeakSolution η (ball x (2 * ρ) ∩ ball x (2 * ρ)) (ball x (2 * ρ))
          (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall2).wallPairing
          u (fderiv ℝ u) p f Φ d b := by
        rw [hInter2]
        exact localWeakSolution_boundary_restrict_interiorBall χ hInt hSol
      have hf_int : ForceBound (ball x (2 * ρ) ∩ ball x (2 * ρ)) β f Bf k := by
        rw [hInter2]
        exact Lemma05LittleHolderLocal.forceBound_restrict isOpen_ball hInt hf
      have hΦ_int : HolderData (ball x (2 * ρ) ∩ ball x (2 * ρ)) Φ k β BΦ := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hΦ
      have hd_int : HolderData (ball x (2 * ρ) ∩ ball x (2 * ρ)) d k β Bd := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hd
      have hb_int :
          (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall2).TractionData
            b k β 0 :=
        le_rfl
      have hfL_int : ForceLittle (ball x (2 * ρ) ∩ ball x (2 * ρ)) β f k := by
        rw [hInter2]
        exact Lemma05LittleHolderLocal.forceLittle_restrict isOpen_ball hInt hfL
      have hΦL_int : LittleData (ball x (2 * ρ) ∩ ball x (2 * ρ)) Φ k β := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.littleData_restrict isOpen_ball hInt hΦL
      have hdL_int : LittleData (ball x (2 * ρ) ∩ ball x (2 * ρ)) d k β := by
        rw [hInter2]
        exact Lemma05CurvedFlattening.littleData_restrict isOpen_ball hInt hdL
      obtain ⟨ur, pr, _, _, hur_ae, hpr_ae, hur_hold, hpr_hold, _, hLittle⟩ :=
        hInterior (ball x (2 * ρ)) x hBall2 u (fderiv ℝ u) p f Φ d b Bf BΦ Bd 0
          hSol_int hf_int hΦ_int hd_int hb_int
      obtain ⟨hur_lit, hpr_lit⟩ := hLittle hk trivial hfL_int hΦL_int hdL_int trivial
      rw [hInter1] at hur_ae hpr_ae hur_hold hpr_hold hur_lit hpr_lit
      have hSub1 : ball x ρ ⊆ U ∩ ball c R := (ball_subset_ball hρ2.le).trans hInt
      have hur_eq : EqOn ur u (ball x ρ) :=
        Measure.eqOn_open_of_ae_eq hur_ae isOpen_ball hur_hold.choose.contDiffOn.continuousOn
          (hu.choose.contDiffOn.continuousOn.mono hSub1)
      have hpr_eq : EqOn pr p (ball x ρ) :=
        Measure.eqOn_open_of_ae_eq hpr_ae isOpen_ball hpr_hold.choose.contDiffOn.continuousOn
          (hp.choose.contDiffOn.continuousOn.mono hSub1)
      exact ⟨Lemma05CurvedFlattening.littleData_restrict hVx_open inter_subset_right
          (Lemma05CurvedFlattening.littleData_congr hur_eq hur_lit),
        Lemma05CurvedFlattening.littleData_restrict hVx_open inter_subset_right
          (Lemma05CurvedFlattening.littleData_congr hpr_eq hpr_lit)⟩
    · obtain ⟨hu_sub, hp_sub⟩ :=
        hBoundary χ hwPatch hwMid hSol hu hp hf hΦ hd hb hχL hfL hΦL hdL hbL
      have hVx_sub : V ∩ ball x ρ ⊆ U ∩ ball (χ.graphPoint w) r_sub :=
        fun z hz => ⟨hz.1.1, hBallSub hz.2⟩
      exact ⟨Lemma05CurvedFlattening.littleData_restrict hVx_open hVx_sub hu_sub,
        Lemma05CurvedFlattening.littleData_restrict hVx_open hVx_sub hp_sub⟩
  exact ⟨glue_uniform_ball_littleData hV_open hV_bdd hρ fun x hx => (hPatch x hx).1,
    glue_uniform_ball_littleData hV_open hV_bdd hρ fun x hx => (hPatch x hx).2⟩

end CurvedAprioriExports


/-- A continuous representative inherits the little Hölder modulus of an
almost everywhere equal representative with one additional derivative. -/
theorem littleData_of_holder_succ_ae_eq {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set Cartesian}
    (hU : IsOpen U) (hConv : Convex ℝ U) {f g : Cartesian → F} {k : ℕ} {β Bf Bg : ℝ}
    (hβ : β < 1) (hf : HolderData U f (k + 1) β Bf) (hg : HolderData U g k β Bg)
    (hfg : f =ᵐ[volume.restrict U] g) : LittleData U g k β :=
  littleData_congr (Measure.eqOn_open_of_ae_eq hfg hU hf.choose.contDiffOn.continuousOn
    hg.choose.contDiffOn.continuousOn) (littleData_of_holder_succ_convex hConv hβ hf)

/-- Fixed-domain algebraic core for comparing two Jacobians.  `Aδ` is the change
in the pulled-back gradient, `Dadj` the change in the outer adjoint factor, and
`Sstar` the complete stress-plus-volume factor for the reference Jacobian.
The two stress terms are linear in these coefficient differences, while the
volume/divergence defect is controlled directly by `Aδ`. -/
lemma jacobian_stress_divergence_difference
    {η β : ℝ} {S : Set Cartesian} {k : ℕ}
    (hConv : Convex ℝ S) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {p : Cartesian → ℝ} {G : Cartesian → Tensor} {Φ : Cartesian → Tensor}
    {J Jstar Aδ Dadj Jadj Sstar : Cartesian → Tensor}
    {BAδ BSδ BDadj BJadj BSstar : ℝ}
    (hBAδ : 0 ≤ BAδ)
    (hSδ : HolderData (S) (fun x => stress η 0 (Aδ x)) k β BSδ)
    (hDadj : HolderData (S) Dadj k β BDadj)
    (hJadj : HolderData (S) Jadj k β BJadj)
    (hSstar : HolderData (S) Sstar k β BSstar)
    (hAδ : HolderData (S) Aδ k β BAδ)
    (hGrad : ∀ x ∈ S, G x ∘L J x = G x ∘L Jstar x + Aδ x)
    (hAdj : ∀ x ∈ S, (J x).adjoint = (Jstar x).adjoint + Dadj x)
    (hJadj_eq : ∀ x ∈ S, Jadj x = (J x).adjoint)
    (hSstar_eq : ∀ x ∈ S,
      Sstar x = stress η (p x) (G x ∘L Jstar x) + Φ x) :
    (∀ x ∈ S,
      (stress η (p x) (G x ∘L J x) + Φ x) ∘L (J x).adjoint -
        (stress η (p x) (G x ∘L Jstar x) + Φ x) ∘L (Jstar x).adjoint =
        (stress η 0 (Aδ x)) ∘L Jadj x + Sstar x ∘L Dadj x) ∧
    (∀ x ∈ S,
      divergenceOf (G x ∘L J x) - divergenceOf (G x ∘L Jstar x) =
        divergenceOf (Aδ x)) ∧
    (∃ Cbil : ℝ, 0 ≤ Cbil ∧
      HolderData (S)
        (fun x => (stress η 0 (Aδ x)) ∘L Jadj x) k β (Cbil * 1 * BSδ * BJadj) ∧
      HolderData (S) (fun x => Sstar x ∘L Dadj x) k β (Cbil * 1 * BSstar * BDadj) ∧
      HolderData (S) (fun x => divergenceOf (Aδ x)) k β (3 * BAδ)) := by
  have hSplit : ∀ x ∈ S,
      (stress η (p x) (G x ∘L J x) + Φ x) ∘L (J x).adjoint -
        (stress η (p x) (G x ∘L Jstar x) + Φ x) ∘L (Jstar x).adjoint =
        (stress η 0 (Aδ x)) ∘L Jadj x + Sstar x ∘L Dadj x := by
    intro x hx
    rw [hGrad x hx, hAdj x hx, hJadj_eq x hx, ← hSstar_eq x hx]
    have hStress : stress η (p x) (G x ∘L Jstar x + Aδ x) + Φ x =
        Sstar x + stress η 0 (Aδ x) := by
      rw [hSstar_eq x hx]
      ext v i
      simp only [stress, strain, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hStress, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_add]
    rw [hAdj x hx, ContinuousLinearMap.comp_add]
    abel
  have hDiv : ∀ x ∈ S,
      divergenceOf (G x ∘L J x) - divergenceOf (G x ∘L Jstar x) =
        divergenceOf (Aδ x) := by
    intro x hx
    rw [hGrad x hx]
    simp [divergenceOf, Finset.sum_add_distrib]
  obtain ⟨Cbil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) k
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := by
    intro A B
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_comp_le A B
  have hStressTerm : HolderData (S)
      (fun x => (stress η 0 (Aδ x)) ∘L Jadj x) k β
      (Cbil * 1 * BSδ * BJadj) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hSδ hJadj
    change HolderData (S) (fun x => compB (stress η 0 (Aδ x)) (Jadj x)) k β _
    exact h
  have hSecond : HolderData (S) (fun x => Sstar x ∘L Dadj x) k β
      (Cbil * 1 * BSstar * BDadj) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hSstar hDadj
    change HolderData (S) (fun x => compB (Sstar x) (Dadj x)) k β _
    exact h
  let divCLM : Tensor →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := divergenceOf
        map_add' := by intro A B; simp [divergenceOf, Finset.sum_add_distrib]
        map_smul' := by intro c A; simp [divergenceOf, smul_apply, PiLp.smul_apply,
          ← Finset.mul_sum, smul_eq_mul] }
      3 (by intro A; exact abs_divergenceOf_le A)
  have hDivHolder0 : HolderData (S) (fun x => divCLM (Aδ x)) k β
      (‖divCLM‖ * BAδ) := Lemma05CurvedFlattening.holderData_compCLM divCLM hAδ
  have hDivNorm : ‖divCLM‖ ≤ 3 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hAδ0 : 0 ≤ BAδ := hBAδ
  have hDivHolder : HolderData (S) (fun x => divergenceOf (Aδ x)) k β (3 * BAδ) := by
    have hMono := holderData_mono hDivHolder0 (mul_le_mul_of_nonneg_right hDivNorm hAδ0)
    exact holderData_congr (fun _ _ => rfl) hMono
  exact ⟨hSplit, hDiv, Cbil, hCbil0, hStressTerm, hSecond, hDivHolder⟩


/-- Quantitative fixed-patch comparison from raw coefficient budgets.  A common
constant is chosen before the fields; both the transformed stress flux (also
postcomposed with `K0†`) and divergence defects are bounded by that constant
 times the Jacobian difference budget `ε`. -/
lemma raw_jacobian_defect_holder
    {η β BJ BJ0 BG Bp BΦ BK0 : ℝ} {S : Set Cartesian} {k : ℕ}
    (_hη : 0 ≤ η) (hConv : Convex ℝ S) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hBJ : 0 ≤ BJ) (hBJ0 : 0 ≤ BJ0) (hBG : 0 ≤ BG) (hBp : 0 ≤ Bp)
    (hBΦ : 0 ≤ BΦ) (hBK0 : 0 ≤ BK0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε →
      ∀ {p : Cartesian → ℝ} {G Φ J Jstar K0 : Cartesian → Tensor},
        HolderData S p k β Bp → HolderData S G k β BG → HolderData S Φ k β BΦ →
        HolderData S J k β BJ → HolderData S Jstar k β BJ0 →
        HolderData S K0 k β BK0 →
        HolderData S (fun x => J x - Jstar x) k β ε →
        HolderData S (fun x => graphChangeFlux η (p x) (G x) (Φ x) (J x) (Jstar x) (K0 x))
          k β (C * ε) ∧
        HolderData S (fun x => divergenceOf (G x ∘L J x) - divergenceOf (G x ∘L Jstar x))
          k β (C * ε) := by
  obtain ⟨Cbil, hCbil0, hBil⟩ :=
    Lemma05CurvedFlattening.holderData_bilinear (E := Cartesian) k
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := by
    intro A B; rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  let stressMap : Tensor →L[ℝ] Tensor := (2 * η) • strainCLM
  let pressMap : ℝ →L[ℝ] Tensor := -scalarToTensorCLM
  let BSstar : ℝ := ‖pressMap‖ * Bp + ‖stressMap‖ * (Cbil * 1 * BG * BJ0) + BΦ
  let BFluxCoeff : ℝ := Cbil * 1 *
      (Cbil * 1 * (‖stressMap‖ * (Cbil * 1 * BG)) * BJ + Cbil * 1 * BSstar) * BK0
  let BDivCoeff : ℝ := 3 * Cbil * 1 * BG
  let Cfinal : ℝ := BFluxCoeff + BDivCoeff
  have hCfinal : 0 ≤ Cfinal := by dsimp [Cfinal, BFluxCoeff, BDivCoeff, BSstar]; positivity
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro ε hε p G Φ J Jstar K0 hp hG hΦ hJ hJstar hK0 hJdiff
  let D : Cartesian → Tensor := fun x => J x - Jstar x
  let Aδ : Cartesian → Tensor := fun x => G x ∘L D x
  let Dadj : Cartesian → Tensor := fun x => adjointCLM (D x)
  let Jadj : Cartesian → Tensor := fun x => adjointCLM (J x)
  let Astar : Cartesian → Tensor := fun x => G x ∘L Jstar x
  let Sstar : Cartesian → Tensor := fun x => stress η (p x) (Astar x) + Φ x
  let Bδ : ℝ := Cbil * 1 * BG * ε
  have hAδ : HolderData S Aδ k β Bδ := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hG hJdiff
    change HolderData S (fun x => compB (G x) (D x)) k β _ at h
    exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl) h
  have hDadj0 : HolderData S Dadj k β (‖adjointCLM‖ * ε) :=
    Lemma05CurvedFlattening.holderData_compCLM adjointCLM hJdiff
  have hDadj : HolderData S Dadj k β ε :=
    Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_mono hDadj0
        (mul_le_of_le_one_left hε Lemma05CurvedFlattening.norm_adjointCLM_le))
  have hJadj0 : HolderData S Jadj k β (‖adjointCLM‖ * BJ) :=
    Lemma05CurvedFlattening.holderData_compCLM adjointCLM hJ
  have hJadj : HolderData S Jadj k β BJ :=
    Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_mono hJadj0
        (mul_le_of_le_one_left hBJ Lemma05CurvedFlattening.norm_adjointCLM_le))
  have hAstar : HolderData S Astar k β (Cbil * 1 * BG * BJ0) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hG hJstar
    change HolderData S (fun x => compB (G x) (Jstar x)) k β _ at h
    exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl) h
  have hSδ0 : HolderData S (fun x => stress η 0 (Aδ x)) k β (‖stressMap‖ * Bδ) := by
    have h := Lemma05CurvedFlattening.holderData_compCLM stressMap hAδ
    exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => by
      ext v i
      simp [stressMap, strainCLM, strain, stress]) h
  have hPress : HolderData S (fun x => pressMap (p x)) k β (‖pressMap‖ * Bp) :=
    Lemma05CurvedFlattening.holderData_compCLM pressMap hp
  have hSstarGrad : HolderData S (fun x => stressMap (Astar x)) k β
      (‖stressMap‖ * (Cbil * 1 * BG * BJ0)) :=
    Lemma05CurvedFlattening.holderData_compCLM stressMap hAstar
  have hStressEq : ∀ x ∈ S,
      pressMap (p x) + stressMap (Astar x) = stress η (p x) (Astar x) := by
    intro x hx; ext v i
    simp [pressMap, stressMap, scalarToTensorCLM_apply, stress, strain, strainCLM]
  have hSstar : HolderData S Sstar k β BSstar := by
    have hSum := Lemma05CurvedFlattening.holderData_add hPress hSstarGrad
    have hFull := Lemma05CurvedFlattening.holderData_add hSum hΦ
    exact Lemma05CurvedFlattening.holderData_congr (fun x hx => by
      dsimp [Sstar]
      rw [← hStressEq x hx]) hFull
  have hGrad : ∀ x ∈ S, G x ∘L J x = G x ∘L Jstar x + Aδ x := by
    intro x hx; dsimp [Aδ, D]; ext v; simp [ContinuousLinearMap.comp_apply]
  have hAdjEq : ∀ x ∈ S, (J x).adjoint = (Jstar x).adjoint + Dadj x := by
    intro x hx; dsimp [Dadj, D]; simp [map_sub]
  have hJadjEq : ∀ x ∈ S, Jadj x = (J x).adjoint := by intro x hx; rfl
  have hBδnonneg : 0 ≤ Bδ := by dsimp [Bδ]; positivity
  obtain ⟨hSplitPoint, hDivPoint, _⟩ :=
    jacobian_stress_divergence_difference hConv hβ₀ hβ₁ hBδnonneg hSδ0 hDadj hJadj hSstar hAδ
      hGrad hAdjEq hJadjEq (fun x hx => rfl)
  have hTerm1 : HolderData S (fun x => stress η 0 (Aδ x) ∘L Jadj x) k β
      (Cbil * 1 * (‖stressMap‖ * Bδ) * BJ) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hSδ0 hJadj
    change HolderData S (fun x => compB (stress η 0 (Aδ x)) (Jadj x)) k β _ at h
    exact h
  have hTerm2 : HolderData S (fun x => Sstar x ∘L Dadj x) k β
      (Cbil * 1 * BSstar * ε) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hSstar hDadj
    change HolderData S (fun x => compB (Sstar x) (Dadj x)) k β _ at h
    exact h
  let Def : Cartesian → Tensor := fun x =>
    (stress η (p x) (G x ∘L J x) + Φ x) ∘L (J x).adjoint -
      (stress η (p x) (G x ∘L Jstar x) + Φ x) ∘L (Jstar x).adjoint
  let BDef : ℝ := Cbil * 1 * (‖stressMap‖ * Bδ) * BJ + Cbil * 1 * BSstar * ε
  have hDef : HolderData S Def k β BDef := by
    have hSum := Lemma05CurvedFlattening.holderData_add hTerm1 hTerm2
    have hEq : EqOn (fun x => (stress η 0 (Aδ x)) ∘L Jadj x + Sstar x ∘L Dadj x)
        Def S := fun x hx => (hSplitPoint x hx).symm
    exact Lemma05CurvedFlattening.holderData_congr hEq hSum
  let K0adj : Cartesian → Tensor := fun x => adjointCLM (K0 x)
  have hK0adj : HolderData S K0adj k β BK0 :=
    Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl)
      (Lemma05CurvedFlattening.holderData_mono
        (Lemma05CurvedFlattening.holderData_compCLM adjointCLM hK0)
        (mul_le_of_le_one_left hBK0 Lemma05CurvedFlattening.norm_adjointCLM_le))
  have hFlux0 : HolderData S (fun x => Def x ∘L (K0 x).adjoint) k β
      (Cbil * 1 * BDef * BK0) := by
    have h := hBil compB 1 zero_le_one hCompNorm hConv hβ₀ hβ₁ hDef hK0adj
    exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl) h
  have hFlux : HolderData S
      (fun x => graphChangeFlux η (p x) (G x) (Φ x) (J x) (Jstar x) (K0 x)) k β
      (BFluxCoeff * ε) := by
    have hEq : EqOn (fun x => Def x ∘L (K0 x).adjoint)
        (fun x => graphChangeFlux η (p x) (G x) (Φ x) (J x) (Jstar x) (K0 x)) S :=
      fun _ _ => rfl
    have hBudget : Cbil * 1 * BDef * BK0 = BFluxCoeff * ε := by
      dsimp [BDef, BFluxCoeff, Bδ, BSstar]
      ring
    have hMono := Lemma05CurvedFlattening.holderData_mono hFlux0 (le_of_eq hBudget)
    exact Lemma05CurvedFlattening.holderData_congr hEq hMono
  have hDiv0 : HolderData S (fun x => divergenceOf (Aδ x)) k β (3 * Bδ) := by
    let divCLM : Tensor →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := divergenceOf
          map_add' := by intro A B; simp [divergenceOf, Finset.sum_add_distrib]
          map_smul' := by intro c A; simp [divergenceOf, smul_apply, PiLp.smul_apply,
            ← Finset.mul_sum, smul_eq_mul] }
        3 (by intro A; exact abs_divergenceOf_le A)
    have h := Lemma05CurvedFlattening.holderData_compCLM divCLM hAδ
    have hNorm : ‖divCLM‖ ≤ 3 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    have hMono := Lemma05CurvedFlattening.holderData_mono h
      (mul_le_mul_of_nonneg_right hNorm (show 0 ≤ Bδ by positivity))
    exact Lemma05CurvedFlattening.holderData_congr (fun _ _ => rfl) hMono
  have hDivBound : HolderData S
      (fun x => divergenceOf (G x ∘L J x) - divergenceOf (G x ∘L Jstar x)) k β
      (BDivCoeff * ε) := by
    have hEq : EqOn (fun x => divergenceOf (Aδ x))
        (fun x => divergenceOf (G x ∘L J x) - divergenceOf (G x ∘L Jstar x)) S :=
      fun x hx => (hDivPoint x hx).symm
    have hBudget : 3 * Bδ = BDivCoeff * ε := by dsimp [Bδ, BDivCoeff]; ring
    exact Lemma05CurvedFlattening.holderData_congr hEq
      (Lemma05CurvedFlattening.holderData_mono hDiv0 (le_of_eq hBudget))
  exact ⟨Lemma05CurvedFlattening.holderData_mono hFlux
      (by dsimp [Cfinal]; nlinarith [mul_nonneg (show 0 ≤ BDivCoeff by positivity) hε]),
    Lemma05CurvedFlattening.holderData_mono hDivBound
      (by dsimp [Cfinal]; nlinarith [mul_nonneg (show 0 ≤ BFluxCoeff by positivity) hε])⟩
end

end DropFormation.Manuscript.AppA.Lemma05CurvedApriori
