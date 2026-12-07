import DropFormation.Manuscript.AppA.Lemma01Piola
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The fixed-cylinder coordinate of Proposition C.1

The velocity in the reference coordinates is the ordinary pullback by
`Θ(y′,z) = (h(z)y′/R,z)`. Only the weak densities acquire a Jacobian factor.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphChange

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff

noncomputable section

private def transverse (x : Cartesian) : Transverse :=
  WithLp.toLp 2 ![x 0, x 1]

/-- The open tube over the full axial line. -/
def graphTube (h : ℝ → ℝ) : Set Cartesian := {x | ‖transverse x‖ < h (x 2)}

theorem isOpen_graphTube {h : ℝ → ℝ} (hc : Continuous h) : IsOpen (graphTube h) := by
  have ht : Continuous transverse := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
  exact isOpen_lt ht.norm (hc.comp (EuclideanSpace.proj (2 : Fin 3)).continuous)

/-- Radial scaling with the axial coordinate fixed. -/
def radialMap (a : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![a (x 2) * x 0, a (x 2) * x 1, x 2]

@[simp] theorem radialMap_zero (a : ℝ → ℝ) (x : Cartesian) :
    radialMap a x 0 = a (x 2) * x 0 := rfl

@[simp] theorem radialMap_one (a : ℝ → ℝ) (x : Cartesian) :
    radialMap a x 1 = a (x 2) * x 1 := rfl

@[simp] theorem radialMap_two (a : ℝ → ℝ) (x : Cartesian) :
    radialMap a x 2 = x 2 := rfl

theorem contDiff_radialMap {n : ℕ∞ω} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (radialMap a) := by
  have hZ : ContDiff ℝ n (fun x : Cartesian => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff
  have h0 : ContDiff ℝ n (fun x : Cartesian => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have h1 : ContDiff ℝ n (fun x : Cartesian => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  have hA := ha.comp hZ
  have hC : ContDiff ℝ n (fun x : Cartesian => ![a (x 2) * x 0, a (x 2) * x 1, x 2]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hA.mul h0
    · exact hA.mul h1
    · exact hZ
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hC

private theorem continuous_radialMap {a : ℝ → ℝ} (ha : Continuous a) : Continuous (radialMap a) := by
  have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
  have h0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
  have hA := ha.comp hZ
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hA.mul h0
  · exact hA.mul h1
  · exact hZ

private theorem radialMap_inv_comp {a : ℝ → ℝ} (ha : ∀ z, a z ≠ 0) (x : Cartesian) :
    radialMap (fun z => (a z)⁻¹) (radialMap a x) = x := by
  ext i
  fin_cases i <;> simp [ha]

/-- The chart from the cylinder of radius `R` to the graph of `h`. -/
def graphChart {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : Continuous h) (hh : ∀ z, 0 < h z) :
    Cartesian ≃ₜ Cartesian where
  toFun := radialMap (fun z => h z / R)
  invFun := radialMap (fun z => (h z / R)⁻¹)
  left_inv := radialMap_inv_comp (fun z => (div_pos (hh z) hR).ne')
  right_inv := fun x => by
    simpa only [inv_inv] using radialMap_inv_comp
      (a := fun z => (h z / R)⁻¹) (fun z => inv_ne_zero (div_pos (hh z) hR).ne') x
  continuous_toFun := continuous_radialMap (hc.div_const R)
  continuous_invFun := continuous_radialMap ((hc.div_const R).inv₀
    fun z => (div_pos (hh z) hR).ne')

theorem graphChart_contDiff {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) : ContDiff ℝ 1 (graphChart hR hc.continuous hh) :=
  contDiff_radialMap (hc.div_const R)

theorem graphChart_symm_contDiff {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) : ContDiff ℝ 1 (graphChart hR hc.continuous hh).symm :=
  contDiff_radialMap ((hc.div_const R).inv fun z => (div_pos (hh z) hR).ne')

theorem graphChart_preimage_tube {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) :
    graphChart hR hc hh ⁻¹' graphTube h = graphTube (fun _ => R) := by
  ext x
  let a := h (x 2) / R
  have ha : 0 < a := div_pos (hh (x 2)) hR
  have hx : transverse (radialMap (fun z => h z / R) x) = a • transverse x := by
    ext i
    fin_cases i <;> rfl
  change ‖transverse (radialMap (fun z => h z / R) x)‖ < h (x 2) ↔ ‖transverse x‖ < R
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [show h (x 2) = a * R from (div_mul_cancel₀ _ hR.ne').symm]
  exact mul_lt_mul_iff_right₀ ha

theorem graphChart_image_cylinder {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) :
    graphChart hR hc hh '' graphTube (fun _ => R) = graphTube h := by
  rw [← graphChart_preimage_tube hR hc hh]
  exact Set.image_preimage_eq _ (graphChart hR hc hh).surjective

private def withRows (A : Fin 3 → Cartesian →L[ℝ] ℝ) : Cartesian →L[ℝ] Cartesian :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi A)

/-- A triangular differential with transverse diagonal `a` and axial shear `b y′`. -/
def radialDifferential (a b : ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  withRows ![a • EuclideanSpace.proj 0 + (b * x 0) • EuclideanSpace.proj 2,
    a • EuclideanSpace.proj 1 + (b * x 1) • EuclideanSpace.proj 2, EuclideanSpace.proj 2]

@[simp] theorem radialDifferential_zero (a b : ℝ) (x v : Cartesian) :
    radialDifferential a b x v 0 = a * v 0 + b * x 0 * v 2 := rfl

@[simp] theorem radialDifferential_one (a b : ℝ) (x v : Cartesian) :
    radialDifferential a b x v 1 = a * v 1 + b * x 1 * v 2 := rfl

@[simp] theorem radialDifferential_two (a b : ℝ) (x v : Cartesian) :
    radialDifferential a b x v 2 = v 2 := rfl

theorem hasFDerivAt_radialMap {a : ℝ → ℝ} {b : ℝ} {x : Cartesian}
    (ha : HasDerivAt a b (x 2)) :
    HasFDerivAt (radialMap a) (radialDifferential (a (x 2)) b x) x := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hZ : HasFDerivAt (fun y : Cartesian => y 2) P x := P.hasFDerivAt
  have haZ : HasFDerivAt (fun y : Cartesian => a (y 2)) (b • P) x :=
    ha.comp_hasFDerivAt x hZ
  let A : Fin 3 → Cartesian →L[ℝ] ℝ :=
    ![a (x 2) • EuclideanSpace.proj 0 + (b * x 0) • EuclideanSpace.proj 2,
      a (x 2) • EuclideanSpace.proj 1 + (b * x 1) • EuclideanSpace.proj 2, EuclideanSpace.proj 2]
  have hRaw : HasFDerivAt (fun y : Cartesian => ![a (y 2) * y 0, a (y 2) * y 1, y 2])
      (ContinuousLinearMap.pi A) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasFDerivAt (fun y : Cartesian => a (y 2) * y 0) (A 0) x
      rw [show A 0 = a (x 2) • EuclideanSpace.proj 0 + x 0 • (b • EuclideanSpace.proj 2) by
        simp [A, smul_smul, mul_comm]]
      let Q : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
      have hQ : HasFDerivAt (fun y : Cartesian => y 0) Q x := Q.hasFDerivAt
      exact haZ.fun_mul hQ
    · change HasFDerivAt (fun y : Cartesian => a (y 2) * y 1) (A 1) x
      rw [show A 1 = a (x 2) • EuclideanSpace.proj 1 + x 1 • (b • EuclideanSpace.proj 2) by
        simp [A, smul_smul, mul_comm]]
      let Q : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
      have hQ : HasFDerivAt (fun y : Cartesian => y 1) Q x := Q.hasFDerivAt
      exact haZ.fun_mul hQ
    · exact hZ
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hRaw

/-- `DΘ` in the reference Cartesian coordinates. -/
def differential (R : ℝ) (h : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  radialDifferential (h (x 2) / R) (deriv h (x 2) / R) x

/-- `J=(DΘ)⁻¹` in the reference Cartesian coordinates. -/
def inverseDifferential (R : ℝ) (h : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  radialDifferential (R / h (x 2)) (-(deriv h (x 2) / h (x 2))) x

theorem hasFDerivAt_graphChart {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ z, 0 < h z) {x : Cartesian} (hd : DifferentiableAt ℝ h (x 2)) :
    HasFDerivAt (graphChart hR hc hh) (differential R h x) x :=
  hasFDerivAt_radialMap (hd.hasDerivAt.div_const R)

theorem differential_comp_inverse {R : ℝ} (hR : R ≠ 0) {h : ℝ → ℝ} {x : Cartesian}
    (hh : h (x 2) ≠ 0) :
    (differential R h x).comp (inverseDifferential R h x) = ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;> simp [differential, inverseDifferential] <;> field_simp [hR, hh] <;> ring

theorem inverse_comp_differential {R : ℝ} (hR : R ≠ 0) {h : ℝ → ℝ} {x : Cartesian}
    (hh : h (x 2) ≠ 0) :
    (inverseDifferential R h x).comp (differential R h x) = ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;> simp [differential, inverseDifferential] <;> field_simp [hR, hh] <;> ring

theorem fderiv_graphChart_symm_image {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 < h z) (x : Cartesian) :
    let F := graphChart hR hc.continuous hh
    fderiv ℝ F.symm (F x) = inverseDifferential R h x := by
  dsimp only
  let F := graphChart hR hc.continuous hh
  let A := fderiv ℝ F.symm (F x)
  have hF : HasFDerivAt F (differential R h x) x :=
    hasFDerivAt_graphChart hR hc.continuous hh (hc.differentiable (by norm_num) _)
  have hA : HasFDerivAt F.symm A (F x) :=
    ((graphChart_symm_contDiff hR hc hh).differentiable (by norm_num) _).hasFDerivAt
  have hcomp := hA.comp x hF
  have hId : (F.symm : Cartesian → Cartesian) ∘ F = id := funext F.symm_apply_apply
  rw [hId] at hcomp
  have hAJ := hcomp.unique (hasFDerivAt_id x)
  change A = inverseDifferential R h x
  calc
    A = A.comp ((differential R h x).comp (inverseDifferential R h x)) := by
      rw [differential_comp_inverse hR.ne' (hh _).ne', ContinuousLinearMap.comp_id]
    _ = inverseDifferential R h x := by
      rw [← ContinuousLinearMap.comp_assoc, hAJ, ContinuousLinearMap.id_comp]

theorem det_radialDifferential (a b : ℝ) (x : Cartesian) : (radialDifferential a b x).det = a ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hMatrix : LinearMap.toMatrix e e (radialDifferential a b x).toLinearMap =
      !![a, 0, b * x 0; 0, a, b * x 1; 0, 0, 1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e, hMatrix, Matrix.det_fin_three]
  simp [pow_two]

theorem graphChart_jacobian {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) (x : Cartesian) :
    AppA.Lemma01Piola.jacobian (graphChart hR hc.continuous hh) x = (h (x 2) / R) ^ 2 := by
  rw [AppA.Lemma01Piola.jacobian, (hasFDerivAt_graphChart hR hc.continuous hh
    (hc.differentiable (by norm_num) _)).fderiv, differential, det_radialDifferential,
    abs_of_nonneg (sq_nonneg _)]

/-- The pulled divergence test uses the contravariant flux of the ordinary
velocity pullback. -/
def pulledFlux (R : ℝ) (h : ℝ → ℝ) (V : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  (h (x 2) / R) ^ 2 • inverseDifferential R h x (V x)

theorem pushVelocity_pulledFlux {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) (u : Cartesian → Cartesian) :
    let F := graphChart hR hc.continuous hh
    AppA.Lemma01Piola.pushVelocity F (pulledFlux R h (u ∘ F)) = u := by
  dsimp only
  let F := graphChart hR hc.continuous hh
  funext y
  obtain ⟨x, rfl⟩ := F.surjective y
  have hD := (hasFDerivAt_graphChart hR hc.continuous hh
    (hc.differentiable (by norm_num) (x 2))).fderiv
  have hDJ := congrArg (fun A : Cartesian →L[ℝ] Cartesian => A (u (F x)))
    (differential_comp_inverse hR.ne' (hh (x 2)).ne')
  have hJ : (h (x 2) / R) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos (hh (x 2)) hR).ne'
  change AppA.Lemma01Piola.pushVelocity F (pulledFlux R h (u ∘ F)) (F x) = u (F x)
  rw [AppA.Lemma01Piola.pushVelocity_apply_image, graphChart_jacobian hR hc hh x,
    hD, pulledFlux, map_smul, smul_smul, inv_mul_cancel₀ hJ, one_smul]
  exact hDJ

/-- The A.1 Piola identity for divergence tests with the explicit graph chart. -/
theorem weakDivergence_of_pulledFlux {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U)
    {u : Cartesian → Cartesian} {q : Cartesian → ℝ}
    (hWeak : AppA.Lemma01Piola.WeakDivergence U
      (pulledFlux R h (u ∘ graphChart hR hc.continuous hh))
      (AppA.Lemma01Piola.pullDensity (graphChart hR hc.continuous hh) q)) :
    AppA.Lemma01Piola.WeakDivergence (graphChart hR hc.continuous hh '' U) u q := by
  have hp := AppA.Lemma01Piola.weakDivergence_pushVelocity _ (graphChart_contDiff hR hc hh)
    (graphChart_symm_contDiff hR hc hh) hU _ q hWeak
  rwa [pushVelocity_pulledFlux hR hc hh u] at hp

/-- The existing Piola change of variables specialized to the radius graph. -/
theorem integral_graphChart {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U) (g : Cartesian → ℝ) :
    (∫ y in graphChart hR hc.continuous hh '' U, g y) =
      ∫ x in U, (h (x 2) / R) ^ 2 * g (graphChart hR hc.continuous hh x) := by
  rw [← AppA.Lemma01Piola.integral_pullDensity _ (graphChart_contDiff hR hc hh) hU]
  apply setIntegral_congr_fun hU
  intro x _
  rw [AppA.Lemma01Piola.pullDensity, graphChart_jacobian hR hc hh x]

end

end DropFormation.Manuscript.AppC.Prop01GraphChange
