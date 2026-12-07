import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lateral data for Proposition C.1

The angular parametrization uses reference surface measure `R dθ dz`.
The physical wall contributes the factor `h N / R` in this measure, and
the axial component of the pulled load is an exact derivative in `z`.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphBoundary

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

/-- The wall metric factor `N = √(1 + h'²)`. -/
def normalFactor (h : ℝ → ℝ) (z : ℝ) : ℝ := Real.sqrt (1 + deriv h z ^ 2)

theorem normalFactor_pos (h : ℝ → ℝ) (z : ℝ) : 0 < normalFactor h z :=
  Real.sqrt_pos.2 (by positivity)

/-- Capillary curvature for a graph on the whole axial line. -/
def graphCurvature (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 / (h z * normalFactor h z) - deriv (deriv h) z / normalFactor h z ^ 3

theorem graphCurvature_liftCircle {L : ℝ} (h : AddCircle L → ℝ) (z : ℝ) :
    graphCurvature (liftCircle L h) z = curvature h z := rfl

/-- The physical lateral wall, parametrized by angle and axial coordinate. -/
def wallParam (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![h z * Real.cos θ, h z * Real.sin θ, z]

def angularTangent (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![-(h z * Real.sin θ), h z * Real.cos θ, 0]

def axialTangent (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![deriv h z * Real.cos θ, deriv h z * Real.sin θ, 1]

private def toCartesian : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

theorem hasDerivAt_wallParam_angle (h : ℝ → ℝ) (θ z : ℝ) :
    HasDerivAt (fun t => wallParam h t z) (angularTangent h θ z) θ := by
  have hd : HasDerivAt
      (fun t : ℝ => (![h z * Real.cos t, h z * Real.sin t, z] : Fin 3 → ℝ))
      (![ -(h z * Real.sin θ), h z * Real.cos θ, 0] : Fin 3 → ℝ) θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun t => h z * Real.cos t) (-(h z * Real.sin θ)) θ
      simpa only [mul_neg] using (Real.hasDerivAt_cos θ).const_mul (h z)
    · change HasDerivAt (fun t => h z * Real.sin t) (h z * Real.cos θ) θ
      exact (Real.hasDerivAt_sin θ).const_mul (h z)
    · exact hasDerivAt_const θ z
  exact toCartesian.hasFDerivAt.comp_hasDerivAt θ hd

theorem hasDerivAt_wallParam_axial {h : ℝ → ℝ} {z : ℝ} (hh : DifferentiableAt ℝ h z)
    (θ : ℝ) : HasDerivAt (wallParam h θ) (axialTangent h θ z) z := by
  have hd : HasDerivAt
      (fun t : ℝ => (![h t * Real.cos θ, h t * Real.sin θ, t] : Fin 3 → ℝ))
      (![deriv h z * Real.cos θ, deriv h z * Real.sin θ, 1] : Fin 3 → ℝ) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hh.hasDerivAt.mul_const (Real.cos θ)
    · exact hh.hasDerivAt.mul_const (Real.sin θ)
    · exact hasDerivAt_id z
  exact toCartesian.hasFDerivAt.comp_hasDerivAt z hd

theorem tangent_inner (h : ℝ → ℝ) (θ z : ℝ) :
    ⟪angularTangent h θ z, axialTangent h θ z⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  change (-(h z * Real.sin θ)) * (deriv h z * Real.cos θ) +
    (h z * Real.cos θ) * (deriv h z * Real.sin θ) + 0 * 1 = 0
  ring

theorem angularTangent_norm_sq (h : ℝ → ℝ) (θ z : ℝ) :
    ‖angularTangent h θ z‖ ^ 2 = h z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (-(h z * Real.sin θ)) ^ 2 + (h z * Real.cos θ) ^ 2 + (0 : ℝ) ^ 2 = h z ^ 2
  calc
    _ = h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem axialTangent_norm_sq (h : ℝ → ℝ) (θ z : ℝ) :
    ‖axialTangent h θ z‖ ^ 2 = 1 + deriv h z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (deriv h z * Real.cos θ) ^ 2 + (deriv h z * Real.sin θ) ^ 2 + (1 : ℝ) ^ 2 = _
  calc
    _ = 1 + deriv h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The square root of the Gram determinant for the lateral parametrization. -/
def wallDensity (h : ℝ → ℝ) (θ z : ℝ) : ℝ :=
  Real.sqrt (‖angularTangent h θ z‖ ^ 2 * ‖axialTangent h θ z‖ ^ 2 -
    ⟪angularTangent h θ z, axialTangent h θ z⟫_ℝ ^ 2)

theorem wallDensity_eq {h : ℝ → ℝ} {z : ℝ} (hh : 0 ≤ h z) (θ : ℝ) :
    wallDensity h θ z = h z * normalFactor h z := by
  unfold wallDensity
  rw [angularTangent_norm_sq, axialTangent_norm_sq, tangent_inner, zero_pow two_ne_zero,
    sub_zero, Real.sqrt_mul (sq_nonneg (h z)), Real.sqrt_sq hh]
  rfl

/-- The surface Jacobian of `Θ` relative to the cylinder of radius `R`. -/
theorem wallDensity_ratio {R : ℝ} {h : ℝ → ℝ} {z : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h z) (θ : ℝ) :
    wallDensity h θ z / wallDensity (fun _ => R) θ z = h z * normalFactor h z / R := by
  rw [wallDensity_eq hh θ, wallDensity_eq (h := fun _ => R) (z := z) hR.le θ]
  simp [normalFactor]

/-- The unit normal with outward radial component on the lateral wall. -/
def wallNormal (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![Real.cos θ / normalFactor h z, Real.sin θ / normalFactor h z,
    -(deriv h z) / normalFactor h z]

@[simp] theorem wallNormal_axial (h : ℝ → ℝ) (θ z : ℝ) :
    wallNormal h θ z 2 = -(deriv h z) / normalFactor h z := rfl

theorem wallNormal_liftCircle {L : ℝ} (h : AddCircle L → ℝ) {z : ℝ}
    (hh : 0 < liftCircle L h z) (θ : ℝ) :
    wallNormal (liftCircle L h) θ z =
      outwardNormal h (WithLp.toLp 2 ![liftCircle L h z * Real.cos θ,
        liftCircle L h z * Real.sin θ]) z := by
  ext i
  fin_cases i
  · change Real.cos θ / normalFactor (liftCircle L h) z =
      (liftCircle L h z * Real.cos θ / liftCircle L h z) / normalFactor (liftCircle L h) z
    rw [mul_div_cancel_left₀ _ hh.ne']
  · change Real.sin θ / normalFactor (liftCircle L h) z =
      (liftCircle L h z * Real.sin θ / liftCircle L h z) / normalFactor (liftCircle L h) z
    rw [mul_div_cancel_left₀ _ hh.ne']
  · rfl

theorem wallNormal_norm_sq (h : ℝ → ℝ) (θ z : ℝ) : ‖wallNormal h θ z‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  let N := normalFactor h z
  change (Real.cos θ / N) ^ 2 + (Real.sin θ / N) ^ 2 + (-(deriv h z) / N) ^ 2 = 1
  have hN : 0 < N := normalFactor_pos h z
  have hN₂ : N ^ 2 = 1 + deriv h z ^ 2 := Real.sq_sqrt (by positivity)
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2 + deriv h z ^ 2) / N ^ 2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, ← hN₂, div_self (pow_ne_zero 2 hN.ne')]

theorem wallNormal_orthogonal (h : ℝ → ℝ) (θ z : ℝ) :
    ⟪wallNormal h θ z, angularTangent h θ z⟫_ℝ = 0 ∧
      ⟪wallNormal h θ z, axialTangent h θ z⟫_ℝ = 0 := by
  let N := normalFactor h z
  constructor <;> simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  · change (Real.cos θ / N) * (-(h z * Real.sin θ)) +
      (Real.sin θ / N) * (h z * Real.cos θ) + (-(deriv h z) / N) * 0 = 0
    ring
  · change (Real.cos θ / N) * (deriv h z * Real.cos θ) +
      (Real.sin θ / N) * (deriv h z * Real.sin θ) + (-(deriv h z) / N) * 1 = 0
    calc
      _ = deriv h z * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) / N := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero, zero_div]

theorem wallNormal_radial_inner (h : ℝ → ℝ) (θ z : ℝ) :
    ⟪wallNormal h θ z, (WithLp.toLp 2 ![h z * Real.cos θ, h z * Real.sin θ, 0] : Cartesian)⟫_ℝ =
      h z / normalFactor h z := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  let N := normalFactor h z
  change (Real.cos θ / N) * (h z * Real.cos θ) +
    (Real.sin θ / N) * (h z * Real.sin θ) + (-(deriv h z) / N) * 0 = _
  calc
    _ = h z * (Real.sin θ ^ 2 + Real.cos θ ^ 2) / N := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

def axialVector : Cartesian := EuclideanSpace.single 2 1

def axialProjection : Cartesian →L[ℝ] Cartesian :=
  InnerProductSpace.rankOne ℝ axialVector axialVector

theorem axialProjection_apply (v : Cartesian) : axialProjection v = v 2 • axialVector := by
  rw [axialProjection, InnerProductSpace.rankOne_apply]
  simp [axialVector, EuclideanSpace.inner_single_left]

/-- The gradient of the stretching field `e(-y'/2,z)`. -/
def stretchGradient (e : ℝ) : Cartesian →L[ℝ] Cartesian :=
  (-(e / 2)) • ContinuousLinearMap.id ℝ Cartesian + (3 * e / 2) • axialProjection

/-- The constant stretching stress `diag(-1/R,-1/R,-1/R+3e)`. -/
def stretchStress (R e : ℝ) : Cartesian →L[ℝ] Cartesian :=
  (-(1 / R)) • ContinuousLinearMap.id ℝ Cartesian + (3 * e) • axialProjection

theorem stretchStress_axial (R e : ℝ) (v : Cartesian) :
    stretchStress R e v 2 = (-(1 / R) + 3 * e) * v 2 := by
  simp only [stretchStress, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    axialProjection_apply, axialVector, PiLp.single_eq_same]
  ring

theorem stretchStress_transverse (R e : ℝ) (v : Cartesian) {i : Fin 3} (hi : i ≠ 2) :
    stretchStress R e v i = -(1 / R) * v i := by
  simp only [stretchStress, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    axialProjection_apply, axialVector, PiLp.single_eq_of_ne (p := 2) hi, mul_zero, add_zero]

theorem stretchStress_eq_stress (R e : ℝ) :
    stretchStress R e = stress 1 (1 / R - e) (stretchGradient e) := by
  have hadj : (stretchGradient e).adjoint = stretchGradient e := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff (stretchGradient e) (stretchGradient e)).2
    intro x y
    simp only [stretchGradient, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, axialProjection_apply, axialVector, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    ring
  rw [stress, strain, hadj]
  ext v i
  simp only [stretchStress, stretchGradient, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The wall load in `R dθ dz`, including the constant background stress. -/
def wallLoad (R e : ℝ) (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  (h z * normalFactor h z / R) •
    ((-graphCurvature h z) • wallNormal h θ z - stretchStress R e (wallNormal h θ z))

theorem wallDensity_smul_wallLoad {R : ℝ} (hR : 0 < R) (e : ℝ) {h : ℝ → ℝ} {z : ℝ}
    (hh : 0 ≤ h z) (θ : ℝ) :
    wallDensity (fun _ => R) θ z • wallLoad R e h θ z =
      wallDensity h θ z •
        ((-graphCurvature h z) • wallNormal h θ z - stretchStress R e (wallNormal h θ z)) := by
  have hN : normalFactor (fun _ => R) z = 1 := by simp [normalFactor]
  rw [wallDensity_eq (h := fun _ => R) (z := z) hR.le θ, wallDensity_eq hh θ,
    hN, mul_one, wallLoad, smul_smul, mul_comm R _, div_mul_cancel₀ _ hR.ne']

/-- The axial load after the angular reference measure contributes its factor `R`. -/
def axialDensity (R e : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  h z * deriv h z * (graphCurvature h z + (3 * e - 1 / R))

theorem wallLoad_axial {R : ℝ} (hR : R ≠ 0) (e : ℝ) (h : ℝ → ℝ) (θ z : ℝ) :
    R * wallLoad R e h θ z 2 = axialDensity R e h z := by
  simp only [wallLoad, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stretchStress_axial,
    wallNormal_axial, axialDensity]
  field_simp [(normalFactor_pos h z).ne', hR]
  ring

theorem integral_wallLoad_axial_angle {R : ℝ} (hR : R ≠ 0) (e : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2) =
      (2 * Real.pi) * axialDensity R e h z := by
  simp only [wallLoad_axial hR, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- A primitive of the axial load density. -/
def axialPrimitive (R e : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  h z / normalFactor h z + (3 * e - 1 / R) * h z ^ 2 / 2

theorem hasDerivAt_axialPrimitive {R e z : ℝ} {h : ℝ → ℝ} (hh : 0 < h z)
    (hd : HasDerivAt h (deriv h z) z) (hd₂ : HasDerivAt (deriv h) (deriv (deriv h) z) z) :
    HasDerivAt (axialPrimitive R e h) (axialDensity R e h z) z := by
  have hCap : HasDerivAt (fun x => h x / normalFactor h x)
      (h z * deriv h z * graphCurvature h z) z := by
    refine (DropFormation.Manuscript.S02.Prop01Slab.hasDerivAt_capillaryRadius hh hd hd₂).congr_deriv ?_
    change -(h z * normalFactor h z * graphCurvature h z *
      (-(deriv h z) / normalFactor h z)) = h z * deriv h z * graphCurvature h z
    field_simp [(normalFactor_pos h z).ne']
  have hStretch : HasDerivAt (fun x => (3 * e - 1 / R) * h x ^ 2 / 2)
      ((3 * e - 1 / R) * h z * deriv h z) z := by
    refine (((hd.fun_pow 2).const_mul (3 * e - 1 / R)).div_const 2).congr_deriv ?_
    norm_num
    ring
  exact (hCap.fun_add hStretch).congr_deriv (by unfold axialDensity; ring)

theorem continuous_axialDensity (R e : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hpos : ∀ z, 0 < h z) : Continuous (axialDensity R e h) := by
  have hs : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hN : Continuous (normalFactor h) := (continuous_const.add (hs.continuous.pow 2)).sqrt
  have hκ : Continuous (graphCurvature h) :=
    (continuous_const.div (hh.continuous.mul hN) (fun z =>
      (mul_pos (hpos z) (normalFactor_pos h z)).ne')).sub
      (hs.continuous_deriv_one.div (hN.pow 3) (fun z =>
        pow_ne_zero 3 (normalFactor_pos h z).ne'))
  exact (hh.continuous.mul hs.continuous).mul (hκ.add continuous_const)

theorem integral_axialDensity_eq_sub (R e a b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hpos : ∀ z, 0 < h z) :
    (∫ z in a..b, axialDensity R e h z) = axialPrimitive R e h b - axialPrimitive R e h a := by
  have hs : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((continuous_axialDensity R e hh hpos).intervalIntegrable a b)
  intro z _
  exact hasDerivAt_axialPrimitive (hpos z) ((hh.differentiable (by norm_num) z).hasDerivAt)
    ((hs.differentiable (by simp) z).hasDerivAt)

theorem integral_wallLoad_axial_eq_sub {R : ℝ} (hR : R ≠ 0) (e a b : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hpos : ∀ z, 0 < h z) :
    (∫ z in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2) =
      (2 * Real.pi) * (axialPrimitive R e h b - axialPrimitive R e h a) := by
  simp only [integral_wallLoad_axial_angle hR, intervalIntegral.integral_const_mul,
    integral_axialDensity_eq_sub R e a b hh hpos]

/-- The full wall load vanishes at a point where the graph is the straight cylinder. -/
theorem wallLoad_eq_zero_of_flat {R : ℝ} (e : ℝ) {h : ℝ → ℝ} {z : ℝ}
    (hh : h z = R) (hd : deriv h z = 0) (hd₂ : deriv (deriv h) z = 0) (θ : ℝ) :
    wallLoad R e h θ z = 0 := by
  have hk : graphCurvature h z = 1 / R := by simp [graphCurvature, normalFactor, hh, hd, hd₂]
  have hn : wallNormal h θ z 2 = 0 := by rw [wallNormal_axial, hd, neg_zero, zero_div]
  simp only [wallLoad, hk, stretchStress, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, axialProjection_apply, hn,
    zero_smul, smul_zero, add_zero, sub_self]

private theorem locally_constant_off_Icc {R a b z : ℝ} {h : ℝ → ℝ}
    (hflat : ∀ x ∉ Icc a b, h x = R) (hz : z ∉ Icc a b) :
    h =ᶠ[𝓝 z] fun _ => R := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx
  exact hflat x hx

private theorem deriv_eq_zero_off_Icc {R a b z : ℝ} {h : ℝ → ℝ}
    (hflat : ∀ x ∉ Icc a b, h x = R) (hz : z ∉ Icc a b) : deriv h z = 0 := by
  simpa only [deriv_const] using (locally_constant_off_Icc hflat hz).deriv_eq

theorem wallLoad_eq_zero_off_Icc {R a b : ℝ} (e : ℝ) {h : ℝ → ℝ}
    (hflat : ∀ x ∉ Icc a b, h x = R) {z : ℝ} (hz : z ∉ Icc a b) (θ : ℝ) :
    wallLoad R e h θ z = 0 :=
  wallLoad_eq_zero_of_flat e (hflat z hz) (deriv_eq_zero_off_Icc hflat hz)
    (deriv_eq_zero_off_Icc (fun _ hx => deriv_eq_zero_off_Icc hflat hx) hz) θ

theorem integrable_axialDensity_of_flat {R a b : ℝ} (e : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hpos : ∀ z, 0 < h z) (hflat : ∀ x ∉ Icc a b, h x = R) :
    Integrable (axialDensity R e h) := by
  apply (continuous_axialDensity R e hh hpos).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
  intro z hz
  by_contra hOutside
  exact hz (by simp only [axialDensity, deriv_eq_zero_off_Icc hflat hOutside, mul_zero, zero_mul])

theorem integrable_wallLoad_axial_of_flat {R a b : ℝ} (hR : R ≠ 0) (e : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hpos : ∀ z, 0 < h z) (hflat : ∀ x ∉ Icc a b, h x = R) :
    Integrable (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2) := by
  simp only [integral_wallLoad_axial_angle hR]
  exact (integrable_axialDensity_of_flat e hh hpos hflat).const_mul (2 * Real.pi)

private theorem endpoint_eq_of_flat {R a b : ℝ} {u : ℝ → ℝ} (hu : Continuous u)
    (hflat : ∀ x ∉ Icc a b, u x = R) : u a = R ∧ u b = R := by
  have hLeft : EqOn u (fun _ => R) (Iio a) := fun x hx => hflat x fun h => (not_lt_of_ge h.1) hx
  have hRight : EqOn u (fun _ => R) (Ioi b) := fun x hx => hflat x fun h => (not_lt_of_ge h.2) hx
  have hLeft' := hLeft.closure hu continuous_const
  have hRight' := hRight.closure hu continuous_const
  rw [closure_Iio] at hLeft'
  rw [closure_Ioi] at hRight'
  exact ⟨hLeft' (self_mem_Iic : a ∈ Iic a), hRight' (self_mem_Ici : b ∈ Ici b)⟩

/-- The capillary and stretching loads have zero total axial component on a straight-ended graph. -/
theorem integral_wallLoad_axial_zero {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (e : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ z, 0 < h z)
    (hflat : ∀ x ∉ Icc a b, h x = R) :
    (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2) = 0 := by
  have hs : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  obtain ⟨ha, hb⟩ := endpoint_eq_of_flat hh.continuous hflat
  obtain ⟨hda, hdb⟩ := endpoint_eq_of_flat hs.continuous
    (fun _ hx => deriv_eq_zero_off_Icc hflat hx)
  let G (z : ℝ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2
  have hG (z : ℝ) (hz : z ∉ Icc a b) : G z = 0 := by
    simp only [G, wallLoad_eq_zero_off_Icc e hflat hz, PiLp.zero_apply, mul_zero,
      intervalIntegral.integral_zero]
  change (∫ z, G z) = 0
  calc
    _ = ∫ z in Icc a b, G z := (setIntegral_eq_integral_of_forall_compl_eq_zero hG).symm
    _ = ∫ z in Ioc a b, G z := integral_Icc_eq_integral_Ioc
    _ = ∫ z in a..b, G z := (intervalIntegral.integral_of_le hab).symm
    _ = _ := by
      change (∫ z in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), R * wallLoad R e h θ z 2) = 0
      rw [integral_wallLoad_axial_eq_sub hR.ne' e a b hh hpos]
      simp [axialPrimitive, normalFactor, ha, hb, hda, hdb]

end

end DropFormation.Manuscript.AppC.Prop01GraphBoundary
