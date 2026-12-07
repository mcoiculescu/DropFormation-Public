import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linearized traction at the cylinder

For the normal graph `R + s g`, the first variation of the pulled wall
load at `s = 0` gives the radial and axial data in Proposition C.1.
-/

namespace DropFormation.Manuscript.AppC.Prop01LinearizedTraction

open Prop01GraphBoundary

noncomputable section

/-- The outward radial unit vector at angle `θ` on the reference cylinder. -/
def radialUnit (θ : ℝ) : Cartesian := WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

private def perturbation (R : ℝ) (g : ℝ → ℝ) (s z : ℝ) : ℝ := R + s * g z

private theorem perturbation_zero (R : ℝ) (g : ℝ → ℝ) : perturbation R g 0 = fun _ => R := by
  funext z
  simp [perturbation]

private theorem deriv_perturbation (R s : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (perturbation R g s) = fun z => s * deriv g z := by
  funext z
  exact (((hg.differentiable (by norm_num) z).hasDerivAt.const_mul s).const_add R).deriv

private theorem deriv₂_perturbation (R s z : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (deriv (perturbation R g s)) z = s * deriv (deriv g) z := by
  have hg₁ : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
  rw [deriv_perturbation R s hg]
  exact ((hg₁.differentiable_one z).hasDerivAt.const_mul s).deriv

private theorem normalFactor_zero (R z : ℝ) (g : ℝ → ℝ) :
    normalFactor (perturbation R g 0) z = 1 := by
  simp [perturbation_zero, normalFactor]

private theorem graphCurvature_zero (R z : ℝ) (g : ℝ → ℝ) :
    graphCurvature (perturbation R g 0) z = 1 / R := by
  simp [perturbation_zero, graphCurvature, normalFactor]

private theorem hasDerivAt_perturbation (R z : ℝ) (g : ℝ → ℝ) :
    HasDerivAt (fun s => perturbation R g s z) (g z) 0 := by
  simpa only [perturbation, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (g z)).const_add R)

private theorem hasDerivAt_linear (a : ℝ) : HasDerivAt (fun s : ℝ => s * a) a 0 := by
  simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const a

private theorem hasDerivAt_normalFactor_perturbation (R z : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    HasDerivAt (fun s => normalFactor (perturbation R g s) z) 0 0 := by
  have hArg : HasDerivAt (fun s : ℝ => 1 + (s * deriv g z) ^ 2) 0 0 := by
    refine (((hasDerivAt_linear (deriv g z)).fun_pow 2).const_add 1).congr_deriv ?_
    norm_num
  have hFn : (fun s => normalFactor (perturbation R g s) z) =
      fun s => Real.sqrt (1 + (s * deriv g z) ^ 2) := by
    funext s
    rw [normalFactor, deriv_perturbation R s hg]
  rw [hFn]
  simpa only [zero_div] using hArg.sqrt (by norm_num)

/-- The curvature variation is the negative of the linearized radial traction. -/
theorem hasDerivAt_graphCurvature_cylinder {R : ℝ} (hR : 0 < R) (z : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    HasDerivAt (fun s => graphCurvature (fun x => R + s * g x) z)
      (-(deriv (deriv g) z + g z / R ^ 2)) 0 := by
  let N (s : ℝ) := normalFactor (perturbation R g s) z
  have hN : HasDerivAt N 0 0 := hasDerivAt_normalFactor_perturbation R z hg
  have hN₀ : N 0 = 1 := normalFactor_zero R z g
  have hR₀ : perturbation R g 0 z = R := congrFun (perturbation_zero R g) z
  have hDen : HasDerivAt (fun s => perturbation R g s z * N s) (g z) 0 := by
    refine ((hasDerivAt_perturbation R z g).fun_mul hN).congr_deriv ?_
    simp [hN₀]
  have hInv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hDen
    (by simpa only [hR₀, hN₀, mul_one] using hR.ne')
  have hN₃ : HasDerivAt (fun s => N s ^ 3) 0 0 := by
    simpa only [mul_zero] using hN.fun_pow 3
  have hAx := (hasDerivAt_linear (deriv (deriv g) z)).fun_div hN₃
    (by rw [hN₀, one_pow]; exact (one_ne_zero : (1 : ℝ) ≠ 0))
  change HasDerivAt (fun s => graphCurvature (perturbation R g s) z) _ 0
  have hFn : (fun s => graphCurvature (perturbation R g s) z) =
      fun s => 1 / (perturbation R g s z * N s) - s * deriv (deriv g) z / N s ^ 3 := by
    funext s
    unfold graphCurvature
    rw [deriv₂_perturbation R s z hg]
  rw [hFn]
  refine (hInv.fun_sub hAx).congr_deriv ?_
  calc
    _ = -(g z / R ^ 2) - deriv (deriv g) z := by simp [hR₀, hN₀, neg_div]
    _ = _ := by ring

private def residualTraction (R e : ℝ) (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  (-graphCurvature h z) • wallNormal h θ z - stretchStress R e (wallNormal h θ z)

private theorem residualTraction_eq (R e : ℝ) (h : ℝ → ℝ) (θ z : ℝ) :
    residualTraction R e h θ z = (normalFactor h z)⁻¹ •
      ((1 / R - graphCurvature h z) • radialUnit θ +
        (deriv h z * (graphCurvature h z - 1 / R + 3 * e)) • axialVector) := by
  ext i
  fin_cases i
  · simp only [residualTraction, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change (-graphCurvature h z) * wallNormal h θ z 0 - stretchStress R e (wallNormal h θ z) 0 = _
    rw [stretchStress_transverse R e (wallNormal h θ z) (by decide : (0 : Fin 3) ≠ 2)]
    change (-graphCurvature h z) * (Real.cos θ / normalFactor h z) -
      (-(1 / R)) * (Real.cos θ / normalFactor h z) = (normalFactor h z)⁻¹ *
        ((1 / R - graphCurvature h z) * Real.cos θ +
          (deriv h z * (graphCurvature h z - 1 / R + 3 * e)) * 0)
    ring
  · simp only [residualTraction, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change (-graphCurvature h z) * wallNormal h θ z 1 - stretchStress R e (wallNormal h θ z) 1 = _
    rw [stretchStress_transverse R e (wallNormal h θ z) (by decide : (1 : Fin 3) ≠ 2)]
    change (-graphCurvature h z) * (Real.sin θ / normalFactor h z) -
      (-(1 / R)) * (Real.sin θ / normalFactor h z) = (normalFactor h z)⁻¹ *
        ((1 / R - graphCurvature h z) * Real.sin θ +
          (deriv h z * (graphCurvature h z - 1 / R + 3 * e)) * 0)
    ring
  · simp only [residualTraction, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change (-graphCurvature h z) * wallNormal h θ z 2 - stretchStress R e (wallNormal h θ z) 2 = _
    rw [stretchStress_axial R e (wallNormal h θ z)]
    change (-graphCurvature h z) * (-(deriv h z) / normalFactor h z) -
      (-(1 / R) + 3 * e) * (-(deriv h z) / normalFactor h z) = (normalFactor h z)⁻¹ *
        ((1 / R - graphCurvature h z) * 0 +
          (deriv h z * (graphCurvature h z - 1 / R + 3 * e)) * 1)
    ring

private theorem residualTraction_zero (R e θ z : ℝ) (g : ℝ → ℝ) :
    residualTraction R e (perturbation R g 0) θ z = 0 := by
  rw [residualTraction_eq]
  simp [perturbation_zero, graphCurvature, normalFactor]

private theorem hasDerivAt_residualTraction_cylinder {R : ℝ} (hR : 0 < R) (e θ z : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    HasDerivAt (fun s => residualTraction R e (perturbation R g s) θ z)
      ((deriv (deriv g) z + g z / R ^ 2) • radialUnit θ + (3 * e * deriv g z) • axialVector) 0 := by
  let N (s : ℝ) := normalFactor (perturbation R g s) z
  let K (s : ℝ) := graphCurvature (perturbation R g s) z
  let A (s : ℝ) := (1 / R - K s) • radialUnit θ +
    (s * deriv g z * (K s - 1 / R + 3 * e)) • axialVector
  let rad := deriv (deriv g) z + g z / R ^ 2
  have hK : HasDerivAt K (-rad) 0 := hasDerivAt_graphCurvature_cylinder hR z hg
  have hK₀ : K 0 = 1 / R := graphCurvature_zero R z g
  have hN : HasDerivAt N 0 0 := hasDerivAt_normalFactor_perturbation R z hg
  have hN₀ : N 0 = 1 := normalFactor_zero R z g
  have hNi : HasDerivAt (fun s => (N s)⁻¹) 0 0 := by
    simpa only [neg_zero, zero_div] using hN.fun_inv (by rw [hN₀]; exact (one_ne_zero : (1 : ℝ) ≠ 0))
  have hRad : HasDerivAt (fun s => 1 / R - K s) rad 0 := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const (0 : ℝ) (1 / R)).fun_sub hK
  have hAx : HasDerivAt (fun s : ℝ => s * deriv g z * (K s - 1 / R + 3 * e))
      (3 * e * deriv g z) 0 := by
    refine ((hasDerivAt_linear (deriv g z)).fun_mul ((hK.sub_const (1 / R)).add_const (3 * e))).congr_deriv ?_
    simp [hK₀, mul_comm]
  have hA : HasDerivAt A (rad • radialUnit θ + (3 * e * deriv g z) • axialVector) 0 :=
    (hRad.smul_const (radialUnit θ)).fun_add (hAx.smul_const axialVector)
  have hEq : (fun s => residualTraction R e (perturbation R g s) θ z) = fun s => (N s)⁻¹ • A s := by
    funext s
    simp only [residualTraction_eq, deriv_perturbation R s hg, N, K, A]
  rw [hEq]
  refine (hNi.fun_smul hA).congr_deriv ?_
  simp only [hN₀, inv_one, one_smul, zero_smul, add_zero, rad]

/-- The shape derivative of the actual pulled wall load at a straight cylinder. -/
theorem hasDerivAt_wallLoad_cylinder {R : ℝ} (hR : 0 < R) (e θ z : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    HasDerivAt (fun s => wallLoad R e (fun x => R + s * g x) θ z)
      ((deriv (deriv g) z + g z / R ^ 2) • radialUnit θ + (3 * e * deriv g z) • axialVector) 0 := by
  let N (s : ℝ) := normalFactor (perturbation R g s) z
  let J (s : ℝ) := perturbation R g s z * N s / R
  have hN : HasDerivAt N 0 0 := hasDerivAt_normalFactor_perturbation R z hg
  have hN₀ : N 0 = 1 := normalFactor_zero R z g
  have hJ : HasDerivAt J (g z / R) 0 := by
    refine (((hasDerivAt_perturbation R z g).fun_mul hN).div_const R).congr_deriv ?_
    simp [hN₀]
  have hJ₀ : J 0 = 1 := by
    simp only [J, perturbation_zero, hN₀, mul_one, div_self hR.ne']
  have hStress := hasDerivAt_residualTraction_cylinder hR e θ z hg
  change HasDerivAt (fun s => J s • residualTraction R e (perturbation R g s) θ z) _ 0
  refine (hJ.fun_smul hStress).congr_deriv ?_
  rw [hJ₀, residualTraction_zero, one_smul, smul_zero, add_zero]

theorem deriv_wallLoad_cylinder {R : ℝ} (hR : 0 < R) (e θ z : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (fun s => wallLoad R e (fun x => R + s * g x) θ z) 0 =
      (deriv (deriv g) z + g z / R ^ 2) • radialUnit θ + (3 * e * deriv g z) • axialVector :=
  (hasDerivAt_wallLoad_cylinder hR e θ z hg).deriv

end

end DropFormation.Manuscript.AppC.Prop01LinearizedTraction
