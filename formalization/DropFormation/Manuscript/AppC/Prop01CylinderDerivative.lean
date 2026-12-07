import DropFormation.Manuscript.AppC.Lemma04Ansatz
import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppC.Lemma04Traction
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Prop01AnalyticOperator
import DropFormation.Manuscript.AppC.Prop01CompactPrimitive
import DropFormation.Manuscript.AppC.Prop01CylinderZeroFreq
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cylindrical derivative of `unitVelocityOp`

At the unit cylinder `w = 0`, the Fréchet derivative of `unitVelocityOp` matches the
order-one Fourier multiplier `lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace DropFormation.Manuscript.AppC.Prop01CylinderDerivative

open Prop01CylinderHolder
open Prop01GraphChange
open Prop01LinearInverse
open Prop01AnalyticOperator
open Prop01CompactPrimitive
open Prop01RemoteGraphVelocity (WindowPerturbation)
open WindowSetting (backgroundStrain)
open Lemma02RampCancellation
open Lemma02Stress
open AppA.Lemma04Integral
open Lemma04Bessel
open Lemma04Traction
open Lemma04Ansatz
open Lemma04AngularKernelBounds
open Lemma04DyadicMultiplier
open Lemma04HolderInput
open Lemma04RealMultiplier
open Lemma06Kinematics
open AppA.Lemma03AffineTransport (cartesianSplit cartesianSplit_symm_apply
  measurePreserving_cartesianSplit)
open AppB.Lemma01PolarAverage
open AppB.Lemma01OrthogonalAction
open AppD.Lemma01Convolution
open AppD.Lemma01FrequencyTestInjective
open Prop01RadialTrace (radialMean)
open S02.Prop01Balance

noncomputable section

local notation "Tensor" => (Cartesian →L[ℝ] Cartesian)

/-! ## Section 1: `L²` integrability of the cylindrical wall trace -/

private def basisVec (i : Fin 3) : Cartesian := EuclideanSpace.single i (1 : ℝ)

private def strainCLM : Tensor →L[ℝ] Tensor :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + ContinuousLinearMap.adjoint.toContinuousLinearMap)

private def rotationCLM (φ : ℝ) : Tensor :=
  LinearMap.mkContinuous
    { toFun := rotateCartesian φ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring }
    1
    (fun x => by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change ‖rotateCartesian φ x 0‖ ^ 2 + ‖rotateCartesian φ x 1‖ ^ 2 + ‖rotateCartesian φ x 2‖ ^ 2 ≤
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2
      simp only [Real.norm_eq_abs, sq_abs, rotateCartesian, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      exact le_of_eq (by
        calc
          (Real.cos φ * x 0 - Real.sin φ * x 1) ^ 2 +
              (Real.sin φ * x 0 + Real.cos φ * x 1) ^ 2 + x 2 ^ 2
              = (x 0 ^ 2 + x 1 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + x 2 ^ 2 := by ring
          _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hcs, mul_one]))

private lemma rotationCLM_apply (φ : ℝ) (x : Cartesian) :
    rotationCLM φ x = rotateCartesian φ x := rfl

private lemma meridianPoint_mem_cylinderClosure_cyl {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (z : ℝ) :
    meridianPoint r z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  change ‖(WithLp.toLp 2 ![meridianPoint r z 0, meridianPoint r z 1] : Transverse)‖ ≤ unitCylH z
  have hN : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ = r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, hr₀]
  simpa [meridianPoint, unitCylH, hN] using hr₁

private lemma meridianPoint_mem_unitTube {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (z : ℝ) :
    meridianPoint r z ∈ graphTube unitCylH := by
  change ‖(WithLp.toLp 2 ![meridianPoint r z 0, meridianPoint r z 1] : Transverse)‖ < unitCylH z
  have hN : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ = r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, hr₀]
  simpa [meridianPoint, unitCylH, hN] using hr₁

private lemma vel_meridian_swirl_zero {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (z : ℝ) :
    L.linVel y (meridianPoint r z) 1 = 0 := by
  have hSw := L.vel_swirlFree y (meridianPoint r z)
    (meridianPoint_mem_cylinderClosure_cyl hr₀.le hr₁ z)
  simp only [meridianPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_zero, zero_mul, zero_add, mul_eq_zero] at hSw
  exact hSw.resolve_left hr₀.ne'

private lemma vel_angular_deriv {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (z : ℝ) :
    r * ((L.linGrad y).toCartesian (meridianPoint r z) (basisVec 1)) 1 =
      L.linVel y (meridianPoint r z) 0 := by
  let x₀ := meridianPoint r z
  have hx₀ : x₀ ∈ graphTube unitCylH := meridianPoint_mem_unitTube hr₀.le hr₁ z
  have hFd : HasFDerivAt (L.linVel y) ((L.linGrad y).toCartesian x₀) x₀ :=
    L.vel_hasFDerivAt y x₀ hx₀
  have hRotPath : HasDerivAt (fun φ : ℝ => rotateCartesian φ x₀) (r • basisVec 1) 0 := by
    let v₁ : Cartesian := WithLp.toLp 2 ![r, (0 : ℝ), 0]
    let v₂ : Cartesian := WithLp.toLp 2 ![(0 : ℝ), r, 0]
    let v₃ : Cartesian := WithLp.toLp 2 ![(0 : ℝ), 0, z]
    have hD := (((Real.hasDerivAt_cos 0).smul_const v₁).add
      ((Real.hasDerivAt_sin 0).smul_const v₂)).add_const v₃
    have hEqV : -Real.sin 0 • v₁ + Real.cos 0 • v₂ = r • basisVec 1 := by
      ext i; fin_cases i <;> simp [basisVec, v₁, v₂]
    refine (hD.congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv hEqV
    ext i; fin_cases i <;> simp [rotateCartesian, x₀, meridianPoint, v₁, v₂, v₃]
  have hPt0 : rotateCartesian 0 x₀ = x₀ := by
    ext i; fin_cases i <;> simp [rotateCartesian]
  have hFd0 : HasFDerivAt (L.linVel y) ((L.linGrad y).toCartesian x₀) (rotateCartesian 0 x₀) := by
    rw [hPt0]; exact hFd
  have hLHS : HasDerivAt (fun φ : ℝ => L.linVel y (rotateCartesian φ x₀))
      ((L.linGrad y).toCartesian x₀ (r • basisVec 1)) 0 :=
    hFd0.comp_hasDerivAt 0 hRotPath
  have hEq : (fun φ : ℝ => L.linVel y (rotateCartesian φ x₀)) =
      fun φ : ℝ => rotateCartesian φ (L.linVel y x₀) := funext fun φ =>
    L.vel_rotation y φ x₀ (meridianPoint_mem_cylinderClosure_cyl hr₀.le hr₁.le z)
  have hRHS1 : HasDerivAt (fun φ : ℝ => rotateCartesian φ (L.linVel y x₀) 1)
      (L.linVel y x₀ 0) 0 := by
    have hD := ((Real.hasDerivAt_sin 0).mul_const (L.linVel y x₀ 0)).add
      ((Real.hasDerivAt_cos 0).mul_const (L.linVel y x₀ 1))
    refine (hD.congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv (by simp)
    simp [rotateCartesian]
  have hLHS1 : HasDerivAt (fun φ : ℝ => L.linVel y (rotateCartesian φ x₀) 1)
      (r * ((L.linGrad y).toCartesian x₀ (basisVec 1)) 1) 0 := by
    have hC := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hLHS
    refine hC.congr_deriv ?_
    change ((L.linGrad y).toCartesian x₀ (r • basisVec 1)) 1 =
      r * ((L.linGrad y).toCartesian x₀ (basisVec 1)) 1
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have hLHS1' : HasDerivAt (fun φ : ℝ => (rotateCartesian φ (L.linVel y x₀)) 1)
      (r * ((L.linGrad y).toCartesian x₀ (basisVec 1)) 1) 0 :=
    hLHS1.congr_of_eventuallyEq (Eventually.of_forall fun φ =>
      congrArg (fun v : Cartesian => v 1) (congrFun hEq φ).symm)
  exact hLHS1'.unique hRHS1

private lemma strain_diag_eq (T : Tensor) (i : Fin 3) :
    (strain T (basisVec i)) i = (T (basisVec i)) i := by
  have hInner (v : Cartesian) (j : Fin 3) : v j = ⟪v, basisVec j⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, basisVec, PiLp.single_apply]
    fin_cases j <;> simp
  have hAdj : (T.adjoint (basisVec i)) i = (T (basisVec i)) i := by
    rw [hInner (T.adjoint (basisVec i)) i, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm, ← hInner (T (basisVec i)) i]
  simp only [strain, FunLike.coe_smul, FunLike.coe_add,
    Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hAdj]
  ring

private lemma strain_transverse_trace_rotation (T : Tensor) (φ : ℝ) :
    ((strain ((rotationCLM φ).comp (T.comp (rotationCLM (-φ)))) (basisVec 0)) 0 +
      (strain ((rotationCLM φ).comp (T.comp (rotationCLM (-φ)))) (basisVec 1)) 1) =
      (strain T (basisVec 0)) 0 + (strain T (basisVec 1)) 1 := by
  rw [strain_diag_eq, strain_diag_eq, strain_diag_eq, strain_diag_eq]
  simp only [ContinuousLinearMap.comp_apply, rotationCLM_apply]
  have hr0 : rotateCartesian (-φ) (basisVec 0) =
      Real.cos φ • basisVec 0 - Real.sin φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  have hr1 : rotateCartesian (-φ) (basisVec 1) =
      Real.sin φ • basisVec 0 + Real.cos φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  rw [hr0, hr1]
  simp only [map_sub, map_add, map_smul, rotateCartesian, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  calc
    Real.cos φ * (Real.cos φ * (T (basisVec 0)) 0 - Real.sin φ * (T (basisVec 1)) 0) -
        Real.sin φ * (Real.cos φ * (T (basisVec 0)) 1 - Real.sin φ * (T (basisVec 1)) 1) +
      (Real.sin φ * (Real.sin φ * (T (basisVec 0)) 0 + Real.cos φ * (T (basisVec 1)) 0) +
        Real.cos φ * (Real.sin φ * (T (basisVec 0)) 1 + Real.cos φ * (T (basisVec 1)) 1))
        = ((T (basisVec 0)) 0 + (T (basisVec 1)) 1) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (T (basisVec 0)) 0 + (T (basisVec 1)) 1 := by rw [Real.cos_sq_add_sin_sq φ, mul_one]

private lemma grad_rotation_equivariant {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : ℝ) {x : Cartesian} (hx : x ∈ graphTube unitCylH) :
    (L.linGrad y).toCartesian (rotateCartesian φ x) =
      (rotationCLM φ).comp (((L.linGrad y).toCartesian x).comp (rotationCLM (-φ))) := by
  have hRotMem : rotateCartesian φ x ∈ graphTube unitCylH := by
    change ‖(WithLp.toLp 2 ![rotateCartesian φ x 0, rotateCartesian φ x 1] : Transverse)‖ < unitCylH _
    have hNorm : ‖(WithLp.toLp 2 ![rotateCartesian φ x 0, rotateCartesian φ x 1] : Transverse)‖ =
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      congr 1
      simp only [Real.norm_eq_abs, sq_abs, rotateCartesian, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      nlinarith [hcs]
    have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2) := hx
    simpa [unitCylH, hNorm] using hx'
  have hFdRot := L.vel_hasFDerivAt y (rotateCartesian φ x) hRotMem
  have hFdX := L.vel_hasFDerivAt y x hx
  have hComp1 : HasFDerivAt (fun z => L.linVel y (rotateCartesian φ z))
      (((L.linGrad y).toCartesian (rotateCartesian φ x)).comp (rotationCLM φ)) x :=
    hFdRot.comp x (rotationCLM φ).hasFDerivAt
  have hComp2 : HasFDerivAt (fun z => rotateCartesian φ (L.linVel y z))
      ((rotationCLM φ).comp ((L.linGrad y).toCartesian x)) x :=
    (rotationCLM φ).hasFDerivAt.comp x hFdX
  have hOpen : IsOpen (graphTube unitCylH) := isOpen_graphTube continuous_const
  have hEv : (fun z => L.linVel y (rotateCartesian φ z)) =ᶠ[𝓝 x]
      fun z => rotateCartesian φ (L.linVel y z) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact L.vel_rotation y φ z (subset_closure hz)
  have hEqCLM := (hComp1.congr_of_eventuallyEq hEv.symm).unique hComp2
  have hCompNeg : (rotationCLM φ).comp (rotationCLM (-φ)) = ContinuousLinearMap.id ℝ Cartesian := by
    ext v i
    fin_cases i
    · change Real.cos φ * (Real.cos (-φ) * v 0 - Real.sin (-φ) * v 1) -
          Real.sin φ * (Real.sin (-φ) * v 0 + Real.cos (-φ) * v 1) = v 0
      rw [Real.cos_neg, Real.sin_neg]
      calc
        Real.cos φ * (Real.cos φ * v 0 - -Real.sin φ * v 1) -
            Real.sin φ * (-Real.sin φ * v 0 + Real.cos φ * v 1)
            = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * v 0 := by ring
        _ = v 0 := by rw [Real.cos_sq_add_sin_sq φ, one_mul]
    · change Real.sin φ * (Real.cos (-φ) * v 0 - Real.sin (-φ) * v 1) +
          Real.cos φ * (Real.sin (-φ) * v 0 + Real.cos (-φ) * v 1) = v 1
      rw [Real.cos_neg, Real.sin_neg]
      calc
        Real.sin φ * (Real.cos φ * v 0 - -Real.sin φ * v 1) +
            Real.cos φ * (-Real.sin φ * v 0 + Real.cos φ * v 1)
            = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * v 1 := by ring
        _ = v 1 := by rw [Real.cos_sq_add_sin_sq φ, one_mul]
    · rfl
  have hEq2 := congrArg (fun T : Tensor => T.comp (rotationCLM (-φ))) hEqCLM
  simp only [ContinuousLinearMap.comp_assoc, hCompNeg, ContinuousLinearMap.comp_id] at hEq2
  exact hEq2

private lemma wallTrace_eq_disc_integral {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (z : ℝ) :
    2 * Real.pi * (L.linWallTrace y).onReal z =
      ∫ q in Metric.ball (0 : Transverse) 1,
        ((strain ((L.linGrad y).toCartesian (sectionPoint q z)) (basisVec 0)) 0 +
          (strain ((L.linGrad y).toCartesian (sectionPoint q z)) (basisVec 1)) 1) := by
  let u := L.linVel y
  let A := (L.linGrad y).toCartesian
  let F : ℝ → ℝ := fun r => u (meridianPoint r z) 0
  let G : ℝ → ℝ := fun r => r * (((strain (A (meridianPoint r z)) (basisVec 0)) 0) +
    ((strain (A (meridianPoint r z)) (basisVec 1)) 1))
  have hMerCont : ContinuousOn (fun r : ℝ => meridianPoint r z) (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i; fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
  have hFCont : ContinuousOn F (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      ((L.vel_continuousOn y).comp hMerCont fun r hr =>
        meridianPoint_mem_cylinderClosure_cyl hr.1 hr.2 z)
  have hACont : ContinuousOn (fun r : ℝ => A (meridianPoint r z)) (Icc 0 1) :=
    (CylinderHolder.continuousOn_toCartesian (L.linGrad y)).comp hMerCont fun r hr =>
      meridianPoint_mem_cylinderClosure_cyl hr.1 hr.2 z
  have hGCont : ContinuousOn G (Icc 0 1) := by
    have hTrCont : ContinuousOn (fun T : Tensor =>
        (strain T (basisVec 0)) 0 + (strain T (basisVec 1)) 1) univ := by
      refine Continuous.continuousOn ?_
      have h0 : Continuous (fun T : Tensor => (T (basisVec 0)) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec 0)).continuous
      have h1 : Continuous (fun T : Tensor => (T (basisVec 1)) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec 1)).continuous
      have hEq : (fun T : Tensor => (strain T (basisVec 0)) 0 + (strain T (basisVec 1)) 1) =
          fun T => (T (basisVec 0)) 0 + (T (basisVec 1)) 1 := by
        ext T; rw [strain_diag_eq, strain_diag_eq]
      rw [hEq]
      exact h0.add h1
    exact continuous_id.continuousOn.mul (hTrCont.comp hACont fun _ _ => mem_univ _)
  have hDeriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => t * F t) (G r) r := by
    intro r hr
    have hMerD : HasDerivAt (fun t : ℝ => meridianPoint t z) (basisVec 0) r := by
      have hD := ((hasDerivAt_id r).smul_const (basisVec 0)).const_add (meridianPoint 0 z)
      refine (hD.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
      ext i; fin_cases i <;> simp [meridianPoint, basisVec]
    have hFD : HasDerivAt F ((A (meridianPoint r z) (basisVec 0)) 0) r := by
      have hU := L.vel_hasFDerivAt y (meridianPoint r z)
        (meridianPoint_mem_unitTube hr.1.le hr.2 z)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt r
        (hU.comp_hasDerivAt r hMerD)
    have hProd := (hasDerivAt_id r).mul hFD
    have hAng := vel_angular_deriv L y hr.1 hr.2 z
    have hEqVal : 1 * F r + r * (A (meridianPoint r z) (basisVec 0)) 0 = G r := by
      dsimp only [G]
      rw [strain_diag_eq, strain_diag_eq]
      have hF0 : F r = r * ((A (meridianPoint r z) (basisVec 1)) 1) := hAng.symm
      rw [one_mul, hF0]
      ring
    refine (hProd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simpa [id_eq] using hEqVal
  have hWallEq : (L.linWallTrace y).onReal z = ∫ r in (0 : ℝ)..1, G r := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (continuous_id.continuousOn.mul hFCont) hDeriv (hGCont.intervalIntegrable_of_Icc zero_le_one)
    rw [L.wallTrace_onReal y z]
    change F 1 = ∫ r in (0 : ℝ)..1, G r
    simp only [Pi.mul_apply, id_eq, one_mul, zero_mul, sub_zero] at hFTC
    exact hFTC.symm
  let Svec : Cartesian → Cartesian := fun x =>
    WithLp.toLp 2 ![0, 0, (strain (A x) (basisVec 0)) 0 + (strain (A x) (basisVec 1)) 1]
  have hSAxis : CartesianAxisymmetricOn (rampSlab unitCylH univ) Svec := fun x hx φ => by
    have hEq : Svec (rotateCartesian φ x) = Svec x := by
      ext i; fin_cases i
      · rfl
      · rfl
      · change (strain (A (rotateCartesian φ x)) (basisVec 0)) 0 +
            (strain (A (rotateCartesian φ x)) (basisVec 1)) 1 =
          (strain (A x) (basisVec 0)) 0 + (strain (A x) (basisVec 1)) 1
        dsimp only [A]
        rw [grad_rotation_equivariant L y φ hx.2]
        exact strain_transverse_trace_rotation ((L.linGrad y).toCartesian x) φ
    rw [hEq]
    ext i; fin_cases i <;> simp [Svec, rotateCartesian]
  have hDisc := sectionAxialMean_eq_disc (mem_univ z) one_pos hSAxis
  have hRad : sectionAxialMean unitCylH Svec z = 2 * ∫ r in (0 : ℝ)..1, G r := by
    simp [sectionAxialMean, radialMean, unitCylH, Svec, G]
  have hS2 : ∀ x, Svec x 2 = (strain (A x) (basisVec 0)) 0 + (strain (A x) (basisVec 1)) 1 :=
    fun _ => rfl
  have hD : 2 * ∫ r in (0 : ℝ)..1, G r =
      (∫ q in Metric.ball (0 : Transverse) 1,
        (strain (A (sectionPoint q z)) (basisVec 0)) 0 +
          (strain (A (sectionPoint q z)) (basisVec 1)) 1) / Real.pi := by
    rw [← hRad, hDisc]
    simp only [hS2, unitCylH, one_pow, mul_one]
  rw [hWallEq]
  calc
    2 * Real.pi * ∫ r in (0 : ℝ)..1, G r = Real.pi * (2 * ∫ r in (0 : ℝ)..1, G r) := by ring
    _ = Real.pi * ((∫ q in Metric.ball (0 : Transverse) 1,
        ((strain (A (sectionPoint q z)) (basisVec 0)) 0 +
          (strain (A (sectionPoint q z)) (basisVec 1)) 1)) / Real.pi) := by rw [hD]
    _ = _ := mul_div_cancel₀ _ Real.pi_pos.ne'

private lemma sq_integral_le_volume_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  by_cases h0 : μ.real Set.univ = 0
  · have hμ0 : μ = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      rcases h0 with h | h
      · exact Measure.measure_univ_eq_zero.mp h
      · exact absurd h (measure_ne_top μ Set.univ)
    simp [hμ0]
  have hPos : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
  let c : ℝ := (∫ x, f x ∂μ) / μ.real Set.univ
  have hfInt : Integrable f μ := hf.integrable one_le_two
  have hfSq : Integrable (fun x => f x ^ 2) μ := by
    simpa only [pow_two] using hf.integrable_sq
  have hNonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hExp : (fun x => (f x - c) ^ 2) =
      (fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2) := by
    ext x; ring
  rw [hExp] at hNonneg
  have hSubInt : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ :=
    hfSq.sub (hfInt.const_mul (2 * c))
  have hAddEq : (∫ x, (f x ^ 2 - 2 * c * f x) + c ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real Set.univ := by
    rw [integral_add hSubInt (integrable_const (c ^ 2)),
      integral_sub hfSq (hfInt.const_mul (2 * c)), integral_const_mul, integral_const, smul_eq_mul]
    ring
  rw [hAddEq] at hNonneg
  have hcEq : 2 * c * (∫ x, f x ∂μ) = 2 * ((∫ x, f x ∂μ) ^ 2 / μ.real Set.univ) := by
    dsimp only [c]; ring
  have hcSq : c ^ 2 * μ.real Set.univ = (∫ x, f x ∂μ) ^ 2 / μ.real Set.univ := by
    dsimp only [c]; field_simp [hPos.ne']
  have hIneq : 0 ≤ (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 / μ.real Set.univ := by linarith
  have hMul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hIneq) hPos.le
  rw [div_mul_cancel₀ _ hPos.ne', mul_comm (∫ x, f x ^ 2 ∂μ)] at hMul
  exact hMul

private lemma memLp_linWallTrace_L2 {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) :
    MemLp (fun z => ((L.linWallTrace y).onReal z : ℂ)) 2 volume := by
  let A := (L.linGrad y).toCartesian
  let S : Cartesian → ℝ := fun x => ‖strain (A x)‖
  let μB := (volume : Measure Transverse).restrict (Metric.ball (0 : Transverse) 1)
  let C_vol : ℝ := μB.real Set.univ
  have hCvol_nn : 0 ≤ C_vol := ENNReal.toReal_nonneg
  have hCont : Continuous (fun z => ((L.linWallTrace y).onReal z : ℂ)) :=
    Complex.continuous_ofReal.comp (L.linWallTrace y).contDiff.continuous
  have hPtBound : ∀ z : ℝ, ‖((L.linWallTrace y).onReal z : ℂ)‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (C_vol / Real.pi ^ 2) *
        ∫⁻ q : Transverse, ((graphTube unitCylH).indicator
          (fun x => ‖strain (A x)‖ₑ ^ (2 : ℕ))) (sectionPoint q z) := fun z => by
    have hEq := wallTrace_eq_disc_integral L y z
    let _ : IsFiniteMeasure μB := ⟨by simp [μB]⟩
    let g : Transverse → ℝ := fun q =>
      ((strain (A (sectionPoint q z)) (basisVec 0)) 0 +
        (strain (A (sectionPoint q z)) (basisVec 1)) 1)
    have hSecCont : ContinuousOn (fun q : Transverse => sectionPoint q z) (Metric.ball (0 : Transverse) 1) := by
      refine Continuous.continuousOn ?_
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const
    have hACont : ContinuousOn (fun q => A (sectionPoint q z)) (Metric.ball (0 : Transverse) 1) :=
      (CylinderHolder.continuousOn_toCartesian (L.linGrad y)).comp hSecCont fun q hq => by
        rw [mem_cylinderClosure_iff]
        change ‖(WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] : Transverse)‖ ≤ unitCylH (sectionPoint q z 2)
        have hqEq : WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] = q := by
          ext i; fin_cases i <;> rfl
        rw [hqEq]
        exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, unitCylH] using hq)
    have hSBound : ∀ q ∈ Metric.ball (0 : Transverse) 1, ‖S (sectionPoint q z)‖ ≤ ‖L.linGrad y‖ := fun q _ => by
      have hA : ‖A (sectionPoint q z)‖ ≤ ‖L.linGrad y‖ :=
        CylinderHolder.toCartesian_norm_le _ _
      have hN : ‖strain (A (sectionPoint q z))‖ ≤ ‖A (sectionPoint q z)‖ := by
        rw [strain]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        have hAdj : ‖(A (sectionPoint q z)).adjoint‖ = ‖A (sectionPoint q z)‖ :=
          ContinuousLinearMap.adjoint.norm_map _
        have hAdd : ‖A (sectionPoint q z) + (A (sectionPoint q z)).adjoint‖ ≤
            2 * ‖A (sectionPoint q z)‖ := by
          linarith [norm_add_le (A (sectionPoint q z)) (A (sectionPoint q z)).adjoint, hAdj]
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      simpa only [S, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN.trans hA
    have hgCont : ContinuousOn g (Metric.ball (0 : Transverse) 1) := by
      have hTr : Continuous (fun T : Tensor => (strain T (basisVec 0)) 0 + (strain T (basisVec 1)) 1) := by
        have hEqTr : (fun T : Tensor => (strain T (basisVec 0)) 0 + (strain T (basisVec 1)) 1) =
            fun T => (T (basisVec 0)) 0 + (T (basisVec 1)) 1 := by
          ext T; rw [strain_diag_eq, strain_diag_eq]
        rw [hEqTr]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec 0)).continuous).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec 1)).continuous)
      exact hTr.comp_continuousOn hACont
    have hSMem : MemLp (fun q => S (sectionPoint q z)) 2 μB := by
      have hSCont : ContinuousOn (fun q => S (sectionPoint q z)) (Metric.ball (0 : Transverse) 1) :=
        continuous_norm.comp_continuousOn (strainCLM.continuous.comp_continuousOn hACont)
      refine MemLp.of_bound (hSCont.aestronglyMeasurable measurableSet_ball) ‖L.linGrad y‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
      exact hSBound q hq
    have hBoundG : ∀ q : Transverse, |g q| ≤ 2 * S (sectionPoint q z) := fun q => by
      have hb0 : ‖basisVec 0‖ = 1 := by simp [basisVec, PiLp.norm_single]
      have hb1 : ‖basisVec 1‖ = 1 := by simp [basisVec, PiLp.norm_single]
      have h0 : |(strain (A (sectionPoint q z)) (basisVec 0)) 0| ≤ S (sectionPoint q z) := by
        have hle1 : |(strain (A (sectionPoint q z)) (basisVec 0)) 0| ≤
            ‖strain (A (sectionPoint q z)) (basisVec 0)‖ := by
          simpa using PiLp.norm_apply_le (strain (A (sectionPoint q z)) (basisVec 0)) 0
        have hle2 : ‖strain (A (sectionPoint q z)) (basisVec 0)‖ ≤ S (sectionPoint q z) * ‖basisVec 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
        rw [hb0, mul_one] at hle2
        exact hle1.trans hle2
      have h1 : |(strain (A (sectionPoint q z)) (basisVec 1)) 1| ≤ S (sectionPoint q z) := by
        have hle1 : |(strain (A (sectionPoint q z)) (basisVec 1)) 1| ≤
            ‖strain (A (sectionPoint q z)) (basisVec 1)‖ := by
          simpa using PiLp.norm_apply_le (strain (A (sectionPoint q z)) (basisVec 1)) 1
        have hle2 : ‖strain (A (sectionPoint q z)) (basisVec 1)‖ ≤ S (sectionPoint q z) * ‖basisVec 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
        rw [hb1, mul_one] at hle2
        exact hle1.trans hle2
      exact (abs_add_le _ _).trans (by linarith)
    have hGMem : MemLp g 2 μB := by
      refine MemLp.of_bound (hgCont.aestronglyMeasurable measurableSet_ball) (2 * ‖L.linGrad y‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
      have hBg : ‖g q‖ ≤ 2 * S (sectionPoint q z) := by
        simpa only [Real.norm_eq_abs] using hBoundG q
      have hS : S (sectionPoint q z) ≤ ‖L.linGrad y‖ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hSBound q hq)
      exact hBg.trans (by linarith)
    have hCS := sq_integral_le_volume_mul_integral_sq hGMem
    have hGIntSq : ∫ q in Metric.ball (0 : Transverse) 1, g q ^ 2 ≤
        4 * ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2 := by
      have hSInt : Integrable (fun q => S (sectionPoint q z) ^ 2) μB := by
        simpa only [pow_two] using hSMem.integrable_sq
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hSInt.const_mul 4) ?_
      filter_upwards with q
      have hSq := sq_le_sq' (abs_le.mp (hBoundG q)).1 (abs_le.mp (hBoundG q)).2
      linarith
    have hSqReal : ‖((L.linWallTrace y).onReal z : ℂ)‖ ^ 2 ≤
        (C_vol / Real.pi ^ 2) * ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2 := by
      have hSq : (2 * Real.pi * (L.linWallTrace y).onReal z) ^ 2 ≤
          4 * C_vol * ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2 := by
        rw [hEq]
        calc
          (∫ q in Metric.ball (0 : Transverse) 1, g q) ^ 2
              ≤ C_vol * ∫ q in Metric.ball (0 : Transverse) 1, g q ^ 2 := hCS
          _ ≤ C_vol * (4 * ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2) :=
              mul_le_mul_of_nonneg_left hGIntSq hCvol_nn
          _ = _ := by ring
      have hNorm : ‖((L.linWallTrace y).onReal z : ℂ)‖ ^ 2 = ((L.linWallTrace y).onReal z) ^ 2 := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hNorm]
      have hPi2 : 0 < 4 * Real.pi ^ 2 := by positivity
      have hMulLe : (4 * Real.pi ^ 2) * ((L.linWallTrace y).onReal z) ^ 2 ≤
          (4 * Real.pi ^ 2) * ((C_vol / Real.pi ^ 2) *
            ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2) := by
        have hL : (4 * Real.pi ^ 2) * ((L.linWallTrace y).onReal z) ^ 2 =
            (2 * Real.pi * (L.linWallTrace y).onReal z) ^ 2 := by ring
        have hR : (4 * Real.pi ^ 2) * ((C_vol / Real.pi ^ 2) *
            ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2) =
            4 * C_vol * ∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2 := by
          field_simp [Real.pi_pos.ne']
        rw [hL, hR]
        exact hSq
      exact le_of_mul_le_mul_left hMulLe hPi2
    have hEnormEq : ‖((L.linWallTrace y).onReal z : ℂ)‖ₑ ^ (2 : ℕ) =
        ENNReal.ofReal (‖((L.linWallTrace y).onReal z : ℂ)‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hIntEq : ENNReal.ofReal (∫ q in Metric.ball (0 : Transverse) 1, S (sectionPoint q z) ^ 2) =
        ∫⁻ q : Transverse, ((graphTube unitCylH).indicator
          (fun x => ‖strain (A x)‖ₑ ^ (2 : ℕ))) (sectionPoint q z) := by
      have hInt : Integrable (fun q => S (sectionPoint q z) ^ 2) μB := by
        simpa only [pow_two] using hSMem.integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ Metric.ball (0 : Transverse) 1
      · have hMemT : sectionPoint q z ∈ graphTube unitCylH := by
          change ‖(WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] : Transverse)‖ < unitCylH _
          have hqEq : WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] = q := by
            ext i; fin_cases i <;> rfl
          rw [hqEq]
          simpa [Metric.mem_ball, dist_zero_right, unitCylH] using hq
        simp only [indicator_of_mem hq, indicator_of_mem hMemT]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          show ‖strain (A (sectionPoint q z))‖ = S (sectionPoint q z) from rfl]
      · have hNotT : sectionPoint q z ∉ graphTube unitCylH := by
          intro hMemT
          apply hq
          change ‖(WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] : Transverse)‖ < unitCylH _ at hMemT
          have hqEq : WithLp.toLp 2 ![sectionPoint q z 0, sectionPoint q z 1] = q := by
            ext i; fin_cases i <;> rfl
          rw [hqEq] at hMemT
          simpa [Metric.mem_ball, dist_zero_right, unitCylH] using hMemT
        simp [indicator_of_notMem hq, indicator_of_notMem hNotT]
    rw [hEnormEq, ← hIntEq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hSqReal
  refine ⟨hCont.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  let F : Cartesian → ℝ≥0∞ := (graphTube unitCylH).indicator fun x => ‖strain (A x)‖ₑ ^ (2 : ℕ)
  have hTubeMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hAEMF : AEMeasurable F volume := by
    have h1 : AEMeasurable (fun x => ‖strain (A x)‖ₑ ^ (2 : ℕ)) (volume.restrict (graphTube unitCylH)) :=
      (L.grad_strainL2 y).1.enorm.pow_const 2
    exact (aemeasurable_indicator_iff hTubeMeas).mpr h1
  let F_meas : Cartesian → ℝ≥0∞ := hAEMF.mk F
  have hFM : Measurable F_meas := hAEMF.measurable_mk
  have hFEq : F =ᵐ[volume] F_meas := hAEMF.ae_eq_mk
  let cs := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  have hMP := (measurePreserving_cartesianSplit (Fin.last 2)).symm cs
  have hCsEq : ∀ p : Transverse × ℝ, cs.symm p = sectionPoint p.1 p.2 := fun p => by
    have h1 : cs.symm p = (cartesianSplit (Fin.last 2)).symm p := rfl
    rw [h1, cartesianSplit_symm_apply]
    ext i; fin_cases i <;> rfl
  have hProdMeas : Measurable (fun p : Transverse × ℝ => F_meas (sectionPoint p.1 p.2)) := by
    have hEq : (fun p : Transverse × ℝ => F_meas (sectionPoint p.1 p.2)) = F_meas ∘ cs.symm := by
      ext p
      dsimp only [Function.comp_apply]
      rw [hCsEq]
    rw [hEq]
    exact hFM.comp cs.symm.measurable
  have hSliceEq : (fun z : ℝ => ∫⁻ q : Transverse, F (sectionPoint q z)) =ᵐ[volume]
      fun z : ℝ => ∫⁻ q : Transverse, F_meas (sectionPoint q z) := by
    have hOnProd : ∀ᵐ p : Transverse × ℝ ∂((volume : Measure Transverse).prod (volume : Measure ℝ)),
        F (sectionPoint p.1 p.2) = F_meas (sectionPoint p.1 p.2) := by
      have hC := hMP.quasiMeasurePreserving.ae hFEq
      filter_upwards [hC] with p hp
      simpa only [hCsEq p] using hp
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hOnProd)]
      with z hz
    exact lintegral_congr_ae hz
  have hIntF : ∫⁻ z : ℝ, ∫⁻ q : Transverse, F (sectionPoint q z) =
      ∫⁻ x in graphTube unitCylH, ‖strain (A x)‖ₑ ^ (2 : ℕ) := by
    rw [lintegral_congr_ae hSliceEq, ← MeasureTheory.lintegral_prod_symm' _ hProdMeas]
    have hEq : (fun p : Transverse × ℝ => F_meas (sectionPoint p.1 p.2)) = fun p => F_meas (cs.symm p) := by
      ext p; rw [hCsEq]
    rw [hEq, hMP.lintegral_comp_emb cs.symm.measurableEmbedding, ← lintegral_congr_ae hFEq]
    exact lintegral_indicator hTubeMeas _
  have hFinF : ∫⁻ x in graphTube unitCylH, ‖strain (A x)‖ₑ ^ (2 : ℕ) < ⊤ := by
    have hLt := (L.grad_strainL2 y).eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at hLt
    simpa only [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using hLt
  calc
    ∫⁻ z : ℝ, ‖((L.linWallTrace y).onReal z : ℂ)‖ₑ ^ (2 : ℝ)
        = ∫⁻ z : ℝ, ‖((L.linWallTrace y).onReal z : ℂ)‖ₑ ^ (2 : ℕ) := by
          simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (C_vol / Real.pi ^ 2) * ∫⁻ q : Transverse, F (sectionPoint q z) :=
          lintegral_mono hPtBound
    _ = ENNReal.ofReal (C_vol / Real.pi ^ 2) * ∫⁻ z : ℝ, ∫⁻ q : Transverse, F (sectionPoint q z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C_vol / Real.pi ^ 2) * ∫⁻ x in graphTube unitCylH, ‖strain (A x)‖ₑ ^ (2 : ℕ) := by
          rw [hIntF]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinF

/-! ## Section 2A: Smooth cylindrical Stokes mode and exact PDE verification -/

private lemma hasDerivAt_const_add_at (a t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s) 1 t :=
  ((hasDerivAt_id t).const_add a).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_comp_add {f : ℝ → ℝ} {f' a t : ℝ} (hf : HasDerivAt f f' (a + t)) :
    HasDerivAt (fun s : ℝ => f (a + s)) f' t := by
  have h := hf.comp_of_eq t (hasDerivAt_const_add_at a t) rfl
  change HasDerivAt (fun s : ℝ => f (a + s)) (f' * 1) t at h
  rwa [mul_one] at h

private lemma hasDerivAt_comp_add_zero {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun s : ℝ => f (a + s)) f' 0 :=
  hasDerivAt_comp_add (a := a) (t := 0) (by rwa [add_zero])

private lemma hasDerivAt_comp_sq_add {H : ℝ → ℝ} {H' r t : ℝ} (hH : HasDerivAt H H' (r ^ 2 + t ^ 2)) :
    HasDerivAt (fun s : ℝ => H (r ^ 2 + s ^ 2)) (2 * t * H') t := by
  have hIn : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) (2 * t) t := by
    have hSq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hSq' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
      (hSq.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [sq])).congr_deriv
        (by ring)
    exact (hSq'.const_add (r ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact (hH.comp_of_eq t hIn rfl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_id_mul_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ => t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hEq : slope (fun t => t * f t) 0 =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [slope, vsub_eq_sub, sub_zero, smul_eq_mul, ht]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm

private lemma rotateCartesian_neg_rotateCartesian (φ : ℝ) (y : Cartesian) :
    rotateCartesian (-φ) (rotateCartesian φ y) = y := by
  ext i
  fin_cases i <;> simp [rotateCartesian, Real.cos_neg, Real.sin_neg]
  · calc
      Real.cos φ * (Real.cos φ * y 0 - Real.sin φ * y 1) +
          Real.sin φ * (Real.sin φ * y 0 + Real.cos φ * y 1)
          = y 0 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = y 0 := by rw [Real.cos_sq_add_sin_sq φ, mul_one]
  · calc
      -(Real.sin φ * (Real.cos φ * y 0 - Real.sin φ * y 1)) +
          Real.cos φ * (Real.sin φ * y 0 + Real.cos φ * y 1)
          = y 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = y 1 := by rw [Real.cos_sq_add_sin_sq φ, mul_one]

private def entireSeries (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, a n * t ^ n

private lemma contDiff_entireSeries {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |a n| * R ^ n)) :
    ContDiff ℝ ⊤ (entireSeries a) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hp_rad : p.radius = ⊤ := by
    by_contra hne
    obtain ⟨r, hr0, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hne)
    have hle : (r : ℝ≥0∞) ≤ p.radius := by
      refine p.le_radius_of_summable ?_
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using ha r r.coe_nonneg
    exact absurd hle (not_le.mpr hr0)
  have hp_ball : HasFPowerSeriesOnBall (entireSeries a) p 0 ⊤ := by
    refine ⟨hp_rad.symm.le, WithTop.top_pos, fun {y} _ => ?_⟩
    rw [zero_add]
    have hSumm : Summable (fun n : ℕ => a n * y ^ n) := by
      refine Summable.of_norm ?_
      simpa [Real.norm_eq_abs, abs_mul, abs_pow] using ha |y| (abs_nonneg y)
    have hEq : (fun n : ℕ => (p n) fun _ => y) = fun n : ℕ => a n * y ^ n := by
      funext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    rw [hEq]
    exact hSumm.hasSum
  have hAnal : AnalyticOnNhd ℝ (entireSeries a) Set.univ := by
    simpa [Metric.eball_top] using hp_ball.analyticOnNhd
  exact hAnal.contDiff

private def besselI0Coeff (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2

private def besselI1Coeff (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n / (2 * (n.factorial : ℝ) * ((n + 1).factorial : ℝ))

private lemma summable_besselI0Coeff (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => |besselI0Coeff n| * R ^ n) := by
  refine (Real.summable_pow_div_factorial (R / 4)).of_nonneg_of_le
    (fun n => by positivity) (fun n => ?_)
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [abs_of_nonneg (by unfold besselI0Coeff; positivity)]
  unfold besselI0Coeff
  have hdiv : (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2 * R ^ n =
      (R / 4) ^ n / (n.factorial : ℝ) * (1 / (n.factorial : ℝ)) := by
    rw [show (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2 * R ^ n =
      ((1 / 4 : ℝ) * R) ^ n / (n.factorial : ℝ) ^ 2 by rw [mul_pow]; ring]
    rw [show (1 / 4 : ℝ) * R = R / 4 by ring]
    ring
  rw [hdiv]
  have hinv : (1 : ℝ) / (n.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac (by positivity)
  calc
    (R / 4) ^ n / (n.factorial : ℝ) * (1 / (n.factorial : ℝ))
        ≤ (R / 4) ^ n / (n.factorial : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (R / 4) ^ n / (n.factorial : ℝ) := mul_one _

private lemma summable_besselI1Coeff (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => |besselI1Coeff n| * R ^ n) := by
  refine (summable_besselI0Coeff R hR).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  rw [abs_of_nonneg (by unfold besselI1Coeff; positivity),
    abs_of_nonneg (by unfold besselI0Coeff; positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR n)
  unfold besselI1Coeff besselI0Coeff
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  nlinarith [show (0 : ℝ) < n.factorial by positivity]

private def besselI0Even : ℝ → ℝ := entireSeries besselI0Coeff

private def besselI1Odd : ℝ → ℝ := entireSeries besselI1Coeff

private lemma contDiff_besselI0Even : ContDiff ℝ ⊤ besselI0Even :=
  contDiff_entireSeries summable_besselI0Coeff

private lemma contDiff_besselI1Odd : ContDiff ℝ ⊤ besselI1Odd :=
  contDiff_entireSeries summable_besselI1Coeff

private lemma besselI0_eq_even (x : ℝ) : besselI0 x = besselI0Even (x ^ 2) := by
  unfold besselI0 besselI0Even entireSeries
  refine tsum_congr fun n => ?_
  unfold AppA.Lemma04Integral.besselI0Term besselI0Coeff
  ring

private lemma besselI1_eq_odd (x : ℝ) : besselI1 x = x * besselI1Odd (x ^ 2) := by
  unfold besselI1 besselI1Odd entireSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold AppA.Lemma04Integral.besselI1Term besselI1Coeff
  ring

private lemma contDiff_besselI0 : ContDiff ℝ ⊤ besselI0 := by
  have heq : besselI0 = fun x => besselI0Even (x ^ 2) := funext besselI0_eq_even
  rw [heq]
  exact contDiff_besselI0Even.comp (contDiff_id.pow 2)

private lemma contDiff_besselI1 : ContDiff ℝ ⊤ besselI1 := by
  have heq : besselI1 = fun x => x * besselI1Odd (x ^ 2) := funext besselI1_eq_odd
  rw [heq]
  exact contDiff_id.mul (contDiff_besselI1Odd.comp (contDiff_id.pow 2))

private def unitDenom (x : ℝ) : ℝ :=
  2 * cylinderDenominator x (besselI0 x) (besselI1 x)

private lemma unitDenom_pos {x : ℝ} (hx : 0 < x) : 0 < unitDenom x :=
  mul_pos two_pos (cylinderDenominator_pos hx)

private lemma contDiff_unitDenom : ContDiff ℝ ⊤ unitDenom := by
  unfold unitDenom cylinderDenominator
  have h0 := contDiff_besselI0
  have h1 := contDiff_besselI1
  fun_prop

private def unitC₁ (x : ℝ) : ℝ := (x * besselI0 x + besselI1 x) / unitDenom x

private def unitP₁ (x : ℝ) : ℝ := -(2 * x * besselI1 x) / unitDenom x

private def unitP₁DivX (x : ℝ) : ℝ := -(2 * besselI1 x) / unitDenom x

private lemma unitP₁_div_x {x : ℝ} (hx : x ≠ 0) : unitP₁ x / x = unitP₁DivX x := by
  unfold unitP₁ unitP₁DivX
  field_simp [hx]

private lemma contDiffOn_unitC₁ : ContDiffOn ℝ ⊤ unitC₁ (Ioi 0) := by
  have hNum : ContDiff ℝ ⊤ (fun x : ℝ => x * besselI0 x + besselI1 x) :=
    (contDiff_id.mul contDiff_besselI0).add contDiff_besselI1
  exact hNum.contDiffOn.div contDiff_unitDenom.contDiffOn fun x hx => (unitDenom_pos hx).ne'

private lemma contDiffOn_unitP₁ : ContDiffOn ℝ ⊤ unitP₁ (Ioi 0) := by
  have hNum : ContDiff ℝ ⊤ (fun x : ℝ => -(2 * x * besselI1 x)) :=
    ((contDiff_const.mul contDiff_id).mul contDiff_besselI1).neg
  exact hNum.contDiffOn.div contDiff_unitDenom.contDiffOn fun x hx => (unitDenom_pos hx).ne'

private lemma contDiffOn_unitP₁DivX : ContDiffOn ℝ ⊤ unitP₁DivX (Ioi 0) := by
  have hNum : ContDiff ℝ ⊤ (fun x : ℝ => -(2 * besselI1 x)) :=
    (contDiff_const.mul contDiff_besselI1).neg
  exact hNum.contDiffOn.div contDiff_unitDenom.contDiffOn fun x hx => (unitDenom_pos hx).ne'

private lemma unit_normal_traction {x : ℝ} (hx : 0 < x) :
    2 * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) 1 -
      Lemma04Ansatz.pressure x (unitP₁ x) 1 = 1 := by
  rw [cylinderAnsatz_normal_traction hx]
  have hd : unitDenom x ≠ 0 := (unitDenom_pos hx).ne'
  have hnum :
      2 * (x * besselI0 x - besselI1 x) * unitC₁ x + x * besselI1 x * unitP₁ x =
        (2 * (x * besselI0 x - besselI1 x) * (x * besselI0 x + besselI1 x) +
          x * besselI1 x * -(2 * x * besselI1 x)) / unitDenom x := by
    unfold unitC₁ unitP₁
    ring
  rw [hnum, div_eq_one_iff_eq hd]
  unfold unitDenom cylinderDenominator
  ring

private lemma unit_shear_traction {x : ℝ} (hx : 0 < x) :
    x * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1 +
      deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) 1 = 0 := by
  rw [cylinderAnsatz_shear_traction hx]
  have hnum :
      2 * x * besselI1 x * unitC₁ x + (x * besselI0 x + besselI1 x) * unitP₁ x =
        (2 * x * besselI1 x * (x * besselI0 x + besselI1 x) +
          (x * besselI0 x + besselI1 x) * -(2 * x * besselI1 x)) / unitDenom x := by
    unfold unitC₁ unitP₁
    ring
  rw [hnum, div_eq_zero_iff]
  left
  ring

private lemma unit_radial_trace {x : ℝ} (hx : 0 < x) :
    (1 - x ^ 2) * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1 =
      cylinderOmega x (besselI0 x) (besselI1 x) := by
  unfold Lemma04Ansatz.radialVelocity unitC₁ unitP₁ cylinderOmega unitDenom
  simp only [mul_one, one_mul]
  field_simp [(cylinderDenominator_pos hx).ne']
  ring

private lemma unit_axial_trace {x : ℝ} (hx : 0 < x) (e : ℝ) :
    3 * e * x * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) 1 =
      e * cylinderBe x (besselI0 x) (besselI1 x) := by
  have hd : unitDenom x ≠ 0 := (unitDenom_pos hx).ne'
  unfold Lemma04Ansatz.axialVelocityAmplitude unitC₁ unitP₁ cylinderBe unitDenom cylinderDenominator
  simp only [mul_one, one_mul]
  field_simp [hx.ne', hd]
  ring

private def rhoSq (y : Cartesian) : ℝ := y 0 ^ 2 + y 1 ^ 2

private lemma contDiff_rhoSq : ContDiff ℝ ⊤ rhoSq := by
  unfold rhoSq
  have h0 : ContDiff ℝ ⊤ (fun y : Cartesian => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun y : Cartesian => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  exact (h0.pow 2).add (h1.pow 2)

private def radialFactor (x ρ2 : ℝ) : ℝ :=
  unitC₁ x * x * besselI1Odd (x ^ 2 * ρ2) + (unitP₁ x / 2) * besselI0Even (x ^ 2 * ρ2)

private def axialFactor (x ρ2 : ℝ) : ℝ :=
  (unitC₁ x + unitP₁DivX x) * besselI0Even (x ^ 2 * ρ2) +
    (unitP₁ x / 2) * x * ρ2 * besselI1Odd (x ^ 2 * ρ2)

private def pressFactor (x ρ2 : ℝ) : ℝ :=
  unitP₁ x * besselI0Even (x ^ 2 * ρ2)

private lemma contDiffOn_radialFactor :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => radialFactor p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold radialFactor
  have hFst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hSnd : ContDiff ℝ ⊤ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hc := contDiffOn_unitC₁.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hp := contDiffOn_unitP₁.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hb1 := contDiff_besselI1Odd.comp ((hFst.pow 2).mul hSnd)
  have hb0 := contDiff_besselI0Even.comp ((hFst.pow 2).mul hSnd)
  exact ((hc.mul hFst.contDiffOn).mul hb1.contDiffOn).add
    ((hp.div_const 2).mul hb0.contDiffOn)

private lemma contDiffOn_axialFactor :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => axialFactor p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold axialFactor
  have hFst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hSnd : ContDiff ℝ ⊤ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hc := contDiffOn_unitC₁.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hpx := contDiffOn_unitP₁DivX.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hp := contDiffOn_unitP₁.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hb0 := contDiff_besselI0Even.comp ((hFst.pow 2).mul hSnd)
  have hb1 := contDiff_besselI1Odd.comp ((hFst.pow 2).mul hSnd)
  exact ((hc.add hpx).mul hb0.contDiffOn).add
    ((((hp.div_const 2).mul hFst.contDiffOn).mul hSnd.contDiffOn).mul hb1.contDiffOn)

private lemma contDiffOn_pressFactor :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => pressFactor p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold pressFactor
  have hFst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hSnd : ContDiff ℝ ⊤ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hp := contDiffOn_unitP₁.comp (hFst.contDiffOn (s := Ioi 0 ×ˢ univ)) fun _ hp => hp.1
  have hb0 := contDiff_besselI0Even.comp ((hFst.pow 2).mul hSnd)
  exact hp.mul hb0.contDiffOn

private def modeOscRe (x : ℝ) (c : ℂ) (z : ℝ) : ℝ :=
  (c * Complex.exp (-Complex.I * (x * z : ℝ))).re

private def modeOscIm (x : ℝ) (c : ℂ) (z : ℝ) : ℝ :=
  (c * (-Complex.I) * Complex.exp (-Complex.I * (x * z : ℝ))).re

private lemma modeOscRe_eq (x : ℝ) (c : ℂ) (z : ℝ) :
    modeOscRe x c z = c.re * Real.cos (x * z) + c.im * Real.sin (x * z) := by
  unfold modeOscRe
  have hexp : Complex.exp (-Complex.I * ((x * z : ℝ) : ℂ)) =
      ↑(Real.cos (x * z)) - Complex.I * ↑(Real.sin (x * z)) := by
    rw [show -Complex.I * ((x * z : ℝ) : ℂ) = ↑(-(x * z)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
    zero_sub]
  ring

private lemma modeOscIm_eq (x : ℝ) (c : ℂ) (z : ℝ) :
    modeOscIm x c z = -c.re * Real.sin (x * z) + c.im * Real.cos (x * z) := by
  have h : modeOscIm x c z = modeOscRe x (c * (-Complex.I)) z := rfl
  rw [h, modeOscRe_eq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma contDiff_modeOscRe (c : ℂ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => modeOscRe p.1 c p.2) := by
  have heq : (fun p : ℝ × ℝ => modeOscRe p.1 c p.2) =
      fun p => c.re * Real.cos (p.1 * p.2) + c.im * Real.sin (p.1 * p.2) := by
    funext p; exact modeOscRe_eq p.1 c p.2
  rw [heq]
  exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_fst.mul contDiff_snd))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.mul contDiff_snd))))

private lemma contDiff_modeOscIm (c : ℂ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => modeOscIm p.1 c p.2) := by
  have heq : (fun p : ℝ × ℝ => modeOscIm p.1 c p.2) =
      fun p => -c.re * Real.sin (p.1 * p.2) + c.im * Real.cos (p.1 * p.2) := by
    funext p; exact modeOscIm_eq p.1 c p.2
  rw [heq]
  exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.mul contDiff_snd))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_fst.mul contDiff_snd))))

private lemma hasDerivAt_modeOscRe (x : ℝ) (c : ℂ) (z : ℝ) :
    HasDerivAt (modeOscRe x c) (x * modeOscIm x c z) z := by
  have heq : modeOscRe x c = fun t => c.re * Real.cos (x * t) + c.im * Real.sin (x * t) :=
    funext (modeOscRe_eq x c)
  rw [heq]
  have h1 := ((Real.hasDerivAt_cos (x * z)).comp z ((hasDerivAt_id z).const_mul x)).const_mul c.re
  have h2 := ((Real.hasDerivAt_sin (x * z)).comp z ((hasDerivAt_id z).const_mul x)).const_mul c.im
  refine (h1.add h2).congr_deriv ?_
  rw [modeOscIm_eq]
  simp only [mul_one]
  ring

private lemma hasDerivAt_modeOscIm (x : ℝ) (c : ℂ) (z : ℝ) :
    HasDerivAt (modeOscIm x c) (-x * modeOscRe x c z) z := by
  have heq : modeOscIm x c = fun t => -c.re * Real.sin (x * t) + c.im * Real.cos (x * t) :=
    funext (modeOscIm_eq x c)
  rw [heq]
  have h1 := ((Real.hasDerivAt_sin (x * z)).comp z ((hasDerivAt_id z).const_mul x)).const_mul (-c.re)
  have h2 := ((Real.hasDerivAt_cos (x * z)).comp z ((hasDerivAt_id z).const_mul x)).const_mul c.im
  refine (h1.add h2).congr_deriv ?_
  rw [modeOscRe_eq]
  simp only [mul_one]
  ring

private def modeVel (x : ℝ) (c : ℂ) (y : Cartesian) : Cartesian :=
  WithLp.toLp 2
    ![modeOscRe x c (y 2) * (y 0 * radialFactor x (rhoSq y)),
      modeOscRe x c (y 2) * (y 1 * radialFactor x (rhoSq y)),
      modeOscIm x c (y 2) * axialFactor x (rhoSq y)]

private def modePress (x : ℝ) (c : ℂ) (y : Cartesian) : ℝ :=
  modeOscRe x c (y 2) * pressFactor x (rhoSq y)

private def modeStress (x : ℝ) (c : ℂ) (y : Cartesian) : Tensor :=
  stress 1 (modePress x c y) (fderiv ℝ (modeVel x c) y)

private lemma contDiffOn_modeVel (c : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × Cartesian => modeVel p.1 c p.2) (Ioi 0 ×ˢ univ) := by
  have h0Proj : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have h1Proj : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have h2Proj : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hRho : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => rhoSq p.2) :=
    contDiff_rhoSq.comp contDiff_snd
  have hRad : ContDiffOn ℝ ⊤ (fun p : ℝ × Cartesian => radialFactor p.1 (rhoSq p.2))
      (Ioi 0 ×ˢ univ) :=
    contDiffOn_radialFactor.comp (contDiff_fst.prodMk hRho).contDiffOn fun _ hp => ⟨hp.1, trivial⟩
  have hAx : ContDiffOn ℝ ⊤ (fun p : ℝ × Cartesian => axialFactor p.1 (rhoSq p.2))
      (Ioi 0 ×ˢ univ) :=
    contDiffOn_axialFactor.comp (contDiff_fst.prodMk hRho).contDiffOn fun _ hp => ⟨hp.1, trivial⟩
  have hRe : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => modeOscRe p.1 c (p.2 2)) :=
    (contDiff_modeOscRe c).comp (contDiff_fst.prodMk h2Proj)
  have hIm : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => modeOscIm p.1 c (p.2 2)) :=
    (contDiff_modeOscIm c).comp (contDiff_fst.prodMk h2Proj)
  have hc0 : ContDiffOn ℝ ⊤
      (fun p : ℝ × Cartesian => modeOscRe p.1 c (p.2 2) * (p.2 0 * radialFactor p.1 (rhoSq p.2)))
      (Ioi 0 ×ˢ univ) :=
    hRe.contDiffOn.mul (h0Proj.contDiffOn.mul hRad)
  have hc1 : ContDiffOn ℝ ⊤
      (fun p : ℝ × Cartesian => modeOscRe p.1 c (p.2 2) * (p.2 1 * radialFactor p.1 (rhoSq p.2)))
      (Ioi 0 ×ˢ univ) :=
    hRe.contDiffOn.mul (h1Proj.contDiffOn.mul hRad)
  have hc2 : ContDiffOn ℝ ⊤
      (fun p : ℝ × Cartesian => modeOscIm p.1 c (p.2 2) * axialFactor p.1 (rhoSq p.2))
      (Ioi 0 ×ˢ univ) :=
    hIm.contDiffOn.mul hAx
  have heq : (fun p : ℝ × Cartesian => modeVel p.1 c p.2) = fun p =>
      (modeOscRe p.1 c (p.2 2) * (p.2 0 * radialFactor p.1 (rhoSq p.2))) • basisVec 0 +
      (modeOscRe p.1 c (p.2 2) * (p.2 1 * radialFactor p.1 (rhoSq p.2))) • basisVec 1 +
      (modeOscIm p.1 c (p.2 2) * axialFactor p.1 (rhoSq p.2)) • basisVec 2 := by
    funext p
    ext i; fin_cases i <;> simp [modeVel, basisVec]
  rw [heq]
  exact ((hc0.smul contDiff_const.contDiffOn).add (hc1.smul contDiff_const.contDiffOn)).add
    (hc2.smul contDiff_const.contDiffOn)

private lemma contDiffOn_modePress (c : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × Cartesian => modePress p.1 c p.2) (Ioi 0 ×ˢ univ) := by
  have h2Proj : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hRho : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => rhoSq p.2) :=
    contDiff_rhoSq.comp contDiff_snd
  have hPr : ContDiffOn ℝ ⊤ (fun p : ℝ × Cartesian => pressFactor p.1 (rhoSq p.2))
      (Ioi 0 ×ˢ univ) :=
    contDiffOn_pressFactor.comp (contDiff_fst.prodMk hRho).contDiffOn fun _ hp => ⟨hp.1, trivial⟩
  have hRe : ContDiff ℝ ⊤ (fun p : ℝ × Cartesian => modeOscRe p.1 c (p.2 2)) :=
    (contDiff_modeOscRe c).comp (contDiff_fst.prodMk h2Proj)
  exact hRe.contDiffOn.mul hPr

private lemma contDiff_modeVel {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContDiff ℝ ⊤ (modeVel x c) := by
  have h := (contDiffOn_modeVel c).comp
    (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
    fun _ _ => ⟨hx, trivial⟩
  exact contDiffOn_univ.mp h

private lemma contDiff_modePress {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContDiff ℝ ⊤ (modePress x c) := by
  have h := (contDiffOn_modePress c).comp
    (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
    fun _ _ => ⟨hx, trivial⟩
  exact contDiffOn_univ.mp h

private lemma rhoSq_rotateCartesian (φ : ℝ) (y : Cartesian) :
    rhoSq (rotateCartesian φ y) = rhoSq y := by
  unfold rhoSq rotateCartesian
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (Real.cos φ * y 0 - Real.sin φ * y 1) ^ 2 +
        (Real.sin φ * y 0 + Real.cos φ * y 1) ^ 2
        = (y 0 ^ 2 + y 1 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = y 0 ^ 2 + y 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq φ, mul_one]

private lemma modeVel_rotate (x : ℝ) (c : ℂ) (φ : ℝ) (y : Cartesian) :
    modeVel x c (rotateCartesian φ y) = rotateCartesian φ (modeVel x c y) := by
  have h2 : (rotateCartesian φ y) 2 = y 2 := rfl
  have hRho : rhoSq (rotateCartesian φ y) = rhoSq y := rhoSq_rotateCartesian φ y
  ext i
  fin_cases i
  · dsimp only [modeVel]; rw [h2, hRho]; simp [rotateCartesian]; ring
  · dsimp only [modeVel]; rw [h2, hRho]; simp [rotateCartesian]; ring
  · dsimp only [modeVel]; rw [h2, hRho]; simp [rotateCartesian]

private lemma modePress_rotate (x : ℝ) (c : ℂ) (φ : ℝ) (y : Cartesian) :
    modePress x c (rotateCartesian φ y) = modePress x c y := by
  have h2 : (rotateCartesian φ y) 2 = y 2 := rfl
  have hRho : rhoSq (rotateCartesian φ y) = rhoSq y := rhoSq_rotateCartesian φ y
  dsimp only [modePress]
  rw [h2, hRho]

private lemma radialVelocity_eq_mul_radialFactor (x r : ℝ) :
    Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r = r * radialFactor x (r ^ 2) := by
  unfold Lemma04Ansatz.radialVelocity radialFactor
  rw [besselI1_eq_odd (x * r), besselI0_eq_even (x * r), mul_pow]
  ring

private lemma axialVelocityAmplitude_eq_axialFactor {x r : ℝ} (hx : x ≠ 0) :
    Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r = axialFactor x (r ^ 2) := by
  unfold Lemma04Ansatz.axialVelocityAmplitude axialFactor
  rw [unitP₁_div_x hx, besselI0_eq_even (x * r), besselI1_eq_odd (x * r), mul_pow]
  ring

private lemma pressure_eq_pressFactor (x r : ℝ) :
    Lemma04Ansatz.pressure x (unitP₁ x) r = pressFactor x (r ^ 2) := by
  unfold Lemma04Ansatz.pressure pressFactor
  rw [besselI0_eq_even (x * r), mul_pow]

private lemma rhoSq_meridianPoint (r z : ℝ) :
    rhoSq (meridianPoint r z) = r ^ 2 := by
  simp [rhoSq, meridianPoint]

private lemma modeVel_meridian {x r : ℝ} (hx : x ≠ 0) (c : ℂ) (z : ℝ) :
    modeVel x c (meridianPoint r z) =
      WithLp.toLp 2
        ![modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r,
          0,
          modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r] := by
  have hRho := rhoSq_meridianPoint r z
  have h0 : (meridianPoint r z) 0 = r := rfl
  have h1 : (meridianPoint r z) 1 = 0 := rfl
  have h2 : (meridianPoint r z) 2 = z := rfl
  ext i
  fin_cases i
  · dsimp only [modeVel]; rw [h2, h0, hRho, radialVelocity_eq_mul_radialFactor]; rfl
  · dsimp only [modeVel]; rw [h2, h1, hRho]; simp
  · dsimp only [modeVel]; rw [h2, hRho, axialVelocityAmplitude_eq_axialFactor hx]; rfl

private lemma modePress_meridian (x : ℝ) (c : ℂ) (r z : ℝ) :
    modePress x c (meridianPoint r z) = modeOscRe x c z * Lemma04Ansatz.pressure x (unitP₁ x) r := by
  have hRho := rhoSq_meridianPoint r z
  have h2 : (meridianPoint r z) 2 = z := rfl
  dsimp only [modePress]
  rw [h2, hRho, pressure_eq_pressFactor]

private lemma radialFactor_eq_div {x r : ℝ} (hr : 0 < r) :
    radialFactor x (r ^ 2) = Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r := by
  rw [radialVelocity_eq_mul_radialFactor, mul_div_cancel_left₀ _ hr.ne']

private lemma hasDerivAt_rhoSq_radialFactor_meridian {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    HasDerivAt (fun s => radialFactor x (s ^ 2))
      ((deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r) / r -
        Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r ^ 2) r := by
  have heq : (fun s => radialFactor x (s ^ 2)) =ᶠ[𝓝 r]
      fun s => Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) s / s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact radialFactor_eq_div hs
  have hid : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id r
  have hD : HasDerivAt (fun s => Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) s / s)
      _ r := (radialVelocity_hasDerivAt hx hr (unitC₁ x) (unitP₁ x)).div hid hr.ne'
  refine (hD.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [(radialVelocity_hasDerivAt hx hr (unitC₁ x) (unitP₁ x)).deriv]
  simp only [mul_one]
  field_simp [hr.ne']

private lemma fderiv_modeVel_rotate {x : ℝ} (hx : 0 < x) (c : ℂ) (φ : ℝ) (y : Cartesian) :
    fderiv ℝ (modeVel x c) (rotateCartesian φ y) =
      (rotationCLM φ).comp ((fderiv ℝ (modeVel x c) y).comp (rotationCLM (-φ))) := by
  have hDiff0 : DifferentiableAt ℝ (modeVel x c) y :=
    (contDiff_modeVel hx c).differentiable (by simp) _
  have heq : modeVel x c = (rotationCLM φ) ∘ modeVel x c ∘ (rotationCLM (-φ)) := by
    funext z
    dsimp only [Function.comp_apply]
    rw [rotationCLM_apply, rotationCLM_apply, ← modeVel_rotate]
    simpa [neg_neg] using congrArg (modeVel x c) (rotateCartesian_neg_rotateCartesian (-φ) z).symm
  have hPt : rotationCLM (-φ) (rotateCartesian φ y) = y := by
    rw [rotationCLM_apply, rotateCartesian_neg_rotateCartesian]
  have hDiff0' : HasFDerivAt (modeVel x c) (fderiv ℝ (modeVel x c) y)
      (rotationCLM (-φ) (rotateCartesian φ y)) := by
    rw [hPt]; exact hDiff0.hasFDerivAt
  have hD := (rotationCLM φ).hasFDerivAt.comp (rotateCartesian φ y)
    (hDiff0'.comp (rotateCartesian φ y) (rotationCLM (-φ)).hasFDerivAt)
  rw [← heq] at hD
  exact hD.fderiv

private lemma divergenceOf_conj_rotation (T : Tensor) (φ : ℝ) :
    divergenceOf ((rotationCLM φ).comp (T.comp (rotationCLM (-φ)))) = divergenceOf T := by
  unfold divergenceOf
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, rotationCLM_apply]
  have hr0 : rotateCartesian (-φ) (basisVec 0) =
      Real.cos φ • basisVec 0 - Real.sin φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  have hr1 : rotateCartesian (-φ) (basisVec 1) =
      Real.sin φ • basisVec 0 + Real.cos φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  have hr2 : rotateCartesian (-φ) (basisVec 2) = basisVec 2 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec]
  change (rotateCartesian φ (T (rotateCartesian (-φ) (basisVec 0)))) 0 +
      (rotateCartesian φ (T (rotateCartesian (-φ) (basisVec 1)))) 1 +
      (rotateCartesian φ (T (rotateCartesian (-φ) (basisVec 2)))) 2 =
    (T (basisVec 0)) 0 + (T (basisVec 1)) 1 + (T (basisVec 2)) 2
  rw [hr0, hr1, hr2]
  simp only [map_sub, map_add, map_smul, rotateCartesian, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  calc
    (Real.cos φ * (Real.cos φ * (T (basisVec 0)) 0 - Real.sin φ * (T (basisVec 1)) 0) -
        Real.sin φ * (Real.cos φ * (T (basisVec 0)) 1 - Real.sin φ * (T (basisVec 1)) 1)) +
      (Real.sin φ * (Real.sin φ * (T (basisVec 0)) 0 + Real.cos φ * (T (basisVec 1)) 0) +
        Real.cos φ * (Real.sin φ * (T (basisVec 0)) 1 + Real.cos φ * (T (basisVec 1)) 1)) +
      (T (basisVec 2)) 2
        = ((T (basisVec 0)) 0 + (T (basisVec 1)) 1) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            (T (basisVec 2)) 2 := by ring
    _ = (T (basisVec 0)) 0 + (T (basisVec 1)) 1 + (T (basisVec 2)) 2 := by rw [hcs, mul_one]

private lemma divergenceOf_fderiv_modeVel_meridian {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (c : ℂ) (z : ℝ) :
    divergenceOf (fderiv ℝ (modeVel x c) (meridianPoint r z)) = 0 := by
  let y₀ := meridianPoint r z
  have hDiff : DifferentiableAt ℝ (modeVel x c) y₀ :=
    (contDiff_modeVel hx c).differentiable (by simp) y₀
  have hDer (i : Fin 3) :
      HasDerivAt (fun t : ℝ => modeVel x c (y₀ + t • basisVec i))
        (fderiv ℝ (modeVel x c) y₀ (basisVec i)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => y₀ + t • basisVec i) (basisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add y₀
    exact hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h0 : (fderiv ℝ (modeVel x c) y₀ (basisVec 0)) 0 =
      modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r := by
    have hp : HasDerivAt (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 0)) 0)
        ((fderiv ℝ (modeVel x c) y₀ (basisVec 0)) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 (hDer 0)
    have hLine : HasDerivAt
        (fun t : ℝ => modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) (r + t))
        (modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r) 0 := by
      have hRV := (hasDerivAt_comp_add_zero (radialVelocity_hasDerivAt hx hr (unitC₁ x) (unitP₁ x))).const_mul
        (modeOscRe x c z)
      simpa [(radialVelocity_hasDerivAt hx hr (unitC₁ x) (unitP₁ x)).deriv] using hRV
    have heq : (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 0)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t => modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) (r + t) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t (ht : -r < t)
      have hrt : 0 < r + t := by linarith
      have hpt : y₀ + t • basisVec 0 = meridianPoint (r + t) z := by
        ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
      rw [hpt, modeVel_meridian hx.ne' c z]
      simp
    exact (hp.congr_of_eventuallyEq heq.symm).unique hLine
  have h1 : (fderiv ℝ (modeVel x c) y₀ (basisVec 1)) 1 =
      modeOscRe x c z * (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r) := by
    have hp : HasDerivAt (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 1)) 1)
        ((fderiv ℝ (modeVel x c) y₀ (basisVec 1)) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 (hDer 1)
    have hCon : Continuous (fun t : ℝ => modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2)) :=
      continuous_const.mul (contDiffOn_radialFactor.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.add (continuous_pow 2)))
        fun _ => ⟨hx, trivial⟩)
    have hLine : HasDerivAt (fun t : ℝ => t * (modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2)))
        (modeOscRe x c z * radialFactor x (r ^ 2)) 0 := by
      simpa [zero_pow two_ne_zero, add_zero] using hasDerivAt_id_mul_continuousAt hCon.continuousAt
    have heq : (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 1)) 1) =
        fun t => t * (modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2)) := by
      funext t
      have hpt0 : (y₀ + t • basisVec 1) 0 = r := by simp [y₀, meridianPoint, basisVec]
      have hpt1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
      have hpt2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
      dsimp only [modeVel]
      rw [hpt2]
      have hRho : rhoSq (y₀ + t • basisVec 1) = r ^ 2 + t ^ 2 := by
        unfold rhoSq; rw [hpt0, hpt1]
      rw [hRho]
      simp [hpt1]
      ring
    rw [heq] at hp
    simpa [radialFactor_eq_div hr] using hp.unique hLine
  have h2 : (fderiv ℝ (modeVel x c) y₀ (basisVec 2)) 2 =
      -x * modeOscRe x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r := by
    have hp : HasDerivAt (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 2)) 2)
        ((fderiv ℝ (modeVel x c) y₀ (basisVec 2)) 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 (hDer 2)
    have hOsc := hasDerivAt_comp_add_zero (hasDerivAt_modeOscIm x c z)
    have hLine : HasDerivAt
        (fun t : ℝ => modeOscIm x c (z + t) * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r)
        (-x * modeOscRe x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r) 0 := by
      exact hOsc.mul_const (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r)
    have heq : (fun t : ℝ => (modeVel x c (y₀ + t • basisVec 2)) 2) =
        fun t => modeOscIm x c (z + t) * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r := by
      funext t
      have hpt : y₀ + t • basisVec 2 = meridianPoint r (z + t) := by
        ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
      rw [hpt, modeVel_meridian hx.ne' c (z + t)]
      simp
    rw [heq] at hp
    exact hp.unique hLine
  unfold divergenceOf
  rw [Fin.sum_univ_three]
  change (fderiv ℝ (modeVel x c) y₀ (basisVec 0)) 0 +
      (fderiv ℝ (modeVel x c) y₀ (basisVec 1)) 1 +
      (fderiv ℝ (modeVel x c) y₀ (basisVec 2)) 2 = 0
  rw [h0, h1, h2]
  have hDiv := cylinderAnsatz_divergence hx hr (unitC₁ x) (unitP₁ x)
  calc
    modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r +
        modeOscRe x c z * (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r) +
        -x * modeOscRe x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r
        = modeOscRe x c z *
            (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r +
              Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r -
              x * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r) := by ring
    _ = 0 := by rw [hDiv, mul_zero]

private lemma divergenceOf_fderiv_modeVel {x : ℝ} (hx : 0 < x) (c : ℂ) (y : Cartesian) :
    divergenceOf (fderiv ℝ (modeVel x c) y) = 0 := by
  have hNonzero : ∀ z : Cartesian, 0 < rhoSq z → divergenceOf (fderiv ℝ (modeVel x c) z) = 0 := by
    intro z hz
    let r := Real.sqrt (rhoSq z)
    have hr : 0 < r := Real.sqrt_pos.mpr hz
    let φ := Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)
    have hNorm : ‖(z 0 : ℂ) + (z 1 : ℂ) * Complex.I‖ = r := by
      rw [Complex.norm_add_mul_I]
      simp [r, rhoSq]
    have hPolar : (z 0 : ℂ) + (z 1 : ℂ) * Complex.I =
        (r : ℂ) * Complex.exp (φ * Complex.I) := by
      simpa [hNorm, φ] using (Complex.norm_mul_exp_arg_mul_I ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)).symm
    have hz0 : z 0 = Real.cos φ * r := by
      have hre := congrArg Complex.re hPolar
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
      linarith
    have hz1 : z 1 = Real.sin φ * r := by
      have him := congrArg Complex.im hPolar
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
      linarith
    have hRot : z = rotateCartesian φ (meridianPoint r (z 2)) := by
      ext i; fin_cases i <;> simp [rotateCartesian, meridianPoint, hz0, hz1]
    rw [hRot, fderiv_modeVel_rotate hx c φ, divergenceOf_conj_rotation]
    exact divergenceOf_fderiv_modeVel_meridian hx hr c (z 2)
  by_cases hz : 0 < rhoSq y
  · exact hNonzero y hz
  · have hrho0 : rhoSq y = 0 := le_antisymm (not_lt.mp hz) (by unfold rhoSq; positivity)
    have hy0 : y 0 = 0 := by
      have hsq : y 0 ^ 2 ≤ 0 := by unfold rhoSq at hrho0; linarith [sq_nonneg (y 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hy1 : y 1 = 0 := by
      have hsq : y 1 ^ 2 ≤ 0 := by unfold rhoSq at hrho0; linarith [sq_nonneg (y 0)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    let seq : ℕ → Cartesian := fun n => meridianPoint (1 / (n + 1 : ℝ)) (y 2)
    have hTend : Tendsto seq atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h0 : ‖seq n 0 - y 0‖ ^ 2 = (1 / (n + 1 : ℝ)) ^ 2 := by
        simp [seq, meridianPoint, hy0, Real.norm_eq_abs]
      have h1 : ‖seq n 1 - y 1‖ ^ 2 = 0 := by simp [seq, meridianPoint, hy1]
      have h2 : ‖seq n 2 - y 2‖ ^ 2 = 0 := by simp [seq, meridianPoint]
      change Real.sqrt (‖seq n 0 - y 0‖ ^ 2 + ‖seq n 1 - y 1‖ ^ 2 + ‖seq n 2 - y 2‖ ^ 2) < ε
      rw [h0, h1, h2, add_zero, add_zero, Real.sqrt_sq (by positivity)]
      have hlt : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact hlt.trans_lt hN
    have hContDiv : Continuous (fun z : Cartesian => divergenceOf (fderiv ℝ (modeVel x c) z)) := by
      have hFd : Continuous (fderiv ℝ (modeVel x c)) := (contDiff_modeVel hx c).continuous_fderiv (by simp)
      unfold divergenceOf
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec i)).continuous.comp hFd))
    have hZero : ∀ n : ℕ, divergenceOf (fderiv ℝ (modeVel x c) (seq n)) = 0 := fun n =>
      divergenceOf_fderiv_modeVel_meridian hx (by positivity) c (y 2)
    have hConst : Tendsto (fun n => divergenceOf (fderiv ℝ (modeVel x c) (seq n))) atTop (𝓝 0) := by
      simp only [hZero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hContDiv.continuousAt.tendsto.comp hTend) hConst

private def tensorDiv (S : Cartesian → Tensor) (y : Cartesian) : Cartesian :=
  ∑ j : Fin 3, fderiv ℝ (fun z => S z (basisVec j)) y (basisVec j)

private lemma contDiff_modeStress {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContDiff ℝ ⊤ (modeStress x c) := by
  have hP := contDiff_modePress hx c
  have hFd : ContDiff ℝ ⊤ (fderiv ℝ (modeVel x c)) :=
    (contDiff_modeVel hx c).fderiv_right le_top
  have hSt : ContDiff ℝ ⊤ (strainCLM : Tensor →L[ℝ] Tensor) := strainCLM.contDiff
  have heq : modeStress x c = fun y =>
      -(modePress x c y) • ContinuousLinearMap.id ℝ Cartesian +
        (2 * (1 : ℝ)) • strainCLM (fderiv ℝ (modeVel x c) y) := rfl
  rw [heq]
  exact ((hP.neg).smul contDiff_const).add ((hSt.comp hFd).const_smul (2 * (1 : ℝ)))

private lemma modeStress_rotate {x : ℝ} (hx : 0 < x) (c : ℂ) (φ : ℝ) (y : Cartesian) :
    modeStress x c (rotateCartesian φ y) =
      (rotationCLM φ).comp ((modeStress x c y).comp (rotationCLM (-φ))) := by
  have hAdj : ∀ ψ : ℝ, (rotationCLM ψ).adjoint = rotationCLM (-ψ) := by
    intro ψ
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, rotationCLM_apply, rotationCLM_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [rotateCartesian, Real.cos_neg, Real.sin_neg]
    ring
  have hAdjRot : (rotationCLM φ).adjoint = rotationCLM (-φ) := hAdj φ
  have hAdjNeg : (rotationCLM (-φ)).adjoint = rotationCLM φ := by
    simpa [neg_neg] using hAdj (-φ)
  have hRotId : (rotationCLM φ).comp (rotationCLM (-φ)) = ContinuousLinearMap.id ℝ Cartesian := by
    ext u j
    have hEq := congrArg (fun v : Cartesian => v j) (rotateCartesian_neg_rotateCartesian (-φ) u)
    simpa [rotationCLM_apply, neg_neg] using hEq
  ext v i
  unfold modeStress stress strain
  rw [modePress_rotate, fderiv_modeVel_rotate hx c φ y]
  have hcomp : rotationCLM φ (rotationCLM (-φ) v) = v := by
    simpa using congrArg (fun T : Tensor => T v) hRotId
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_comp, hAdjRot, hAdjNeg]
  have h2 : (rotationCLM φ) (-(modePress x c y) • (rotationCLM (-φ)) v) = -(modePress x c y) • v := by
    rw [map_smul, hcomp]
  have h3 : (rotationCLM φ) ((2 * (1 : ℝ)) • (1 / 2 : ℝ) •
        ((fderiv ℝ (modeVel x c) y) ((rotationCLM (-φ)) v) +
          (ContinuousLinearMap.adjoint (fderiv ℝ (modeVel x c) y)) ((rotationCLM (-φ)) v))) =
      (2 * (1 : ℝ)) • (1 / 2 : ℝ) •
        ((rotationCLM φ) ((fderiv ℝ (modeVel x c) y) ((rotationCLM (-φ)) v)) +
          (rotationCLM φ) ((ContinuousLinearMap.adjoint (fderiv ℝ (modeVel x c) y))
            ((rotationCLM (-φ)) v))) := by
    rw [map_smul, map_smul, map_add]
  rw [map_add (rotationCLM φ), h2, h3]

private lemma tensorDiv_modeStress_eq_laplacian_sub_grad {x : ℝ} (hx : 0 < x) (c : ℂ) (y : Cartesian) :
    tensorDiv (modeStress x c) y =
      WithLp.toLp 2 fun i : Fin 3 =>
        (∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w i) z (basisVec j)) y
          (basisVec j)) -
        fderiv ℝ (modePress x c) y (basisVec i) := by
  have hVel : ContDiff ℝ ⊤ (modeVel x c) := contDiff_modeVel hx c
  have hPress : ContDiff ℝ ⊤ (modePress x c) := contDiff_modePress hx c
  have hVelCoord (i : Fin 3) : ContDiff ℝ ⊤ (fun z => modeVel x c z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hVel
  have hVelFd (k : Fin 3) : ContDiff ℝ ⊤ (fderiv ℝ (fun w => modeVel x c w k)) :=
    (hVelCoord k).fderiv_right (m := ⊤) (by simp)
  have hFdVel (j : Fin 3) (z : Cartesian) (i : Fin 3) :
      (fderiv ℝ (modeVel x c) z (basisVec j)) i =
        fderiv ℝ (fun w => modeVel x c w i) z (basisVec j) := by
    have hC := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
      ((hVel.differentiable (by simp) z).hasFDerivAt)).fderiv
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (basisVec j)) hC.symm
  have hStressApply (j : Fin 3) (z : Cartesian) (i : Fin 3) :
      (modeStress x c z (basisVec j)) i =
        fderiv ℝ (fun w => modeVel x c w i) z (basisVec j) +
        fderiv ℝ (fun w => modeVel x c w j) z (basisVec i) -
        (if i = j then modePress x c z else 0) := by
    unfold modeStress stress strain
    have hInner (v : Cartesian) (k : Fin 3) : v k = ⟪v, basisVec k⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, basisVec, PiLp.single_apply]
      fin_cases k <;> simp
    have hAdj : ((fderiv ℝ (modeVel x c) z).adjoint (basisVec j)) i =
        (fderiv ℝ (modeVel x c) z (basisVec i)) j := by
      rw [hInner _ i, ContinuousLinearMap.adjoint_inner_left, real_inner_comm, ← hInner _ j]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hAdj, hFdVel j z i, hFdVel i z j]
    simp only [basisVec, PiLp.single_apply]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hSymm (i j : Fin 3) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec i)) y (basisVec j) =
      fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec j)) y (basisVec i) := by
    have h2 := (hVelCoord j).contDiffAt (x := y)
    have hs := h2.isSymmSndFDerivAt (n := ⊤) (by simp)
    have hFDeriv2 : ∀ u v,
        fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z u) y v =
        fderiv ℝ (fderiv ℝ (fun w => modeVel x c w j)) y v u := by
      intro u v
      have hD : DifferentiableAt ℝ (fderiv ℝ (fun w => modeVel x c w j)) y :=
        (hVelFd j).differentiable (by simp) y
      have hComp := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y hD.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ (fun w => modeVel x c w j)) y v = _
      rw [hComp]
      rfl
    rw [hFDeriv2, hFDeriv2]
    exact hs.eq (basisVec j) (basisVec i)
  have hDivZero (i : Fin 3) :
      (∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec j)) y
        (basisVec i)) = 0 := by
    have hSumEq : (fun z => ∑ j : Fin 3, fderiv ℝ (fun w => modeVel x c w j) z (basisVec j)) =
        fun _ => (0 : ℝ) := by
      funext z
      have hz := divergenceOf_fderiv_modeVel hx c z
      unfold divergenceOf at hz
      have hV (j : Fin 3) : (fderiv ℝ (modeVel x c) z (basisVec j)) j =
          fderiv ℝ (fun w => modeVel x c w j) z (basisVec j) := hFdVel j z j
      change (∑ j : Fin 3, (fderiv ℝ (modeVel x c) z (basisVec j)) j) = 0 at hz
      simp only [hV] at hz
      exact hz
    have hSum3 : HasFDerivAt
        (fun z : Cartesian =>
          fderiv ℝ (fun w => modeVel x c w 0) z (basisVec 0) +
          fderiv ℝ (fun w => modeVel x c w 1) z (basisVec 1) +
          fderiv ℝ (fun w => modeVel x c w 2) z (basisVec 2))
        (fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w 0) z (basisVec 0)) y +
          fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w 1) z (basisVec 1)) y +
          fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w 2) z (basisVec 2)) y) y := by
      have hTermD (j : Fin 3) : HasFDerivAt
          (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec j))
          (fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec j)) y) y :=
        ((hVelFd j).clm_apply (contDiff_const : ContDiff ℝ ⊤ fun _ : Cartesian => basisVec j)).differentiable
          (by simp) y |>.hasFDerivAt
      exact ((hTermD 0).fun_add (hTermD 1)).fun_add (hTermD 2)
    have hSumEq3 :
        (fun z : Cartesian =>
          fderiv ℝ (fun w => modeVel x c w 0) z (basisVec 0) +
          fderiv ℝ (fun w => modeVel x c w 1) z (basisVec 1) +
          fderiv ℝ (fun w => modeVel x c w 2) z (basisVec 2)) = fun _ => (0 : ℝ) := by
      funext z
      simpa only [Fin.sum_univ_three] using congrFun hSumEq z
    have h0 : HasFDerivAt
        (fun z : Cartesian =>
          fderiv ℝ (fun w => modeVel x c w 0) z (basisVec 0) +
          fderiv ℝ (fun w => modeVel x c w 1) z (basisVec 1) +
          fderiv ℝ (fun w => modeVel x c w 2) z (basisVec 2))
        (0 : Cartesian →L[ℝ] ℝ) y := by
      rw [hSumEq3]; exact hasFDerivAt_const (0 : ℝ) y
    have hEq := congrArg (fun L : Cartesian →L[ℝ] ℝ => L (basisVec i)) (hSum3.unique h0)
    simpa only [add_apply, zero_apply, Fin.sum_univ_three] using hEq
  ext i
  unfold tensorDiv
  change ((∑ j : Fin 3, fderiv ℝ (fun z => modeStress x c z (basisVec j)) y (basisVec j)) i) = _
  rw [Fin.sum_univ_three, PiLp.add_apply, PiLp.add_apply,
    ← Fin.sum_univ_three (f := fun j : Fin 3 =>
      (fderiv ℝ (fun z => modeStress x c z (basisVec j)) y (basisVec j)) i)]
  have hTerm (j : Fin 3) :
      (fderiv ℝ (fun z => modeStress x c z (basisVec j)) y (basisVec j)) i =
        fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w i) z (basisVec j)) y (basisVec j) +
        fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec i)) y (basisVec j) -
        (if i = j then fderiv ℝ (modePress x c) y (basisVec j) else 0) := by
    have hDiffS : DifferentiableAt ℝ (fun z => modeStress x c z (basisVec j)) y :=
      ((contDiff_modeStress hx c).clm_apply (contDiff_const : ContDiff ℝ ⊤ fun _ : Cartesian => basisVec j)).differentiable
        (by simp) y
    have hProj : fderiv ℝ (fun z => (modeStress x c z (basisVec j)) i) y (basisVec j) =
        (fderiv ℝ (fun z => modeStress x c z (basisVec j)) y (basisVec j)) i := by
      have hP2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hDiffS.hasFDerivAt).fderiv
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i ∘ fun z => modeStress x c z (basisVec j)) y
          (basisVec j) = _
      rw [hP2]
      rfl
    rw [← hProj]
    have hEqFun : (fun z => (modeStress x c z (basisVec j)) i) = fun z =>
        fderiv ℝ (fun w => modeVel x c w i) z (basisVec j) +
        fderiv ℝ (fun w => modeVel x c w j) z (basisVec i) -
        (if i = j then modePress x c z else 0) := funext fun z => hStressApply j z i
    have hD1 : DifferentiableAt ℝ (fun z => fderiv ℝ (fun w => modeVel x c w i) z (basisVec j)) y :=
      ((hVelFd i).clm_apply (contDiff_const : ContDiff ℝ ⊤ fun _ : Cartesian => basisVec j)).differentiable
        (by simp) y
    have hD2 : DifferentiableAt ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec i)) y :=
      ((hVelFd j).clm_apply (contDiff_const : ContDiff ℝ ⊤ fun _ : Cartesian => basisVec i)).differentiable
        (by simp) y
    have hD3 : DifferentiableAt ℝ (fun z => if i = j then modePress x c z else 0) y := by
      split_ifs
      · exact hPress.differentiable (by simp) y
      · exact differentiableAt_const 0
    have hCombined := (hD1.hasFDerivAt.fun_add hD2.hasFDerivAt).fun_sub hD3.hasFDerivAt
    rw [hEqFun, hCombined.fderiv]
    simp only [add_apply, sub_apply]
    split_ifs with hij <;> simp [hij]
  simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hSymmSum :
      (∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec i)) y (basisVec j)) =
      ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ (fun w => modeVel x c w j) z (basisVec j)) y (basisVec i) :=
    Finset.sum_congr rfl fun j _ => hSymm i j
  rw [hSymmSum, hDivZero i, add_zero]

private lemma second_deriv_along_axis {f : Cartesian → ℝ} (hf : ContDiff ℝ ⊤ f)
    (y : Cartesian) (j : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ f z (basisVec j)) y (basisVec j) =
      deriv (deriv (fun t : ℝ => f (y + t • basisVec j))) 0 := by
  have hFd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (m := ⊤) (by simp)
  have hDiff1 : DifferentiableAt ℝ (fun z => fderiv ℝ f z (basisVec j)) y :=
    (hFd.clm_apply (contDiff_const : ContDiff ℝ ⊤ fun _ : Cartesian => basisVec j)).differentiable
      (by simp) y
  have hLine : HasDerivAt (fun t : ℝ => y + t • basisVec j) (basisVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec j)).const_add y
  have hOuter := (hDiff1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)
  have heq : deriv (fun s : ℝ => f (y + s • basisVec j)) =
      fun t : ℝ => fderiv ℝ f (y + t • basisVec j) (basisVec j) := by
    funext t
    have hDiffT : DifferentiableAt ℝ f (y + t • basisVec j) := hf.differentiable (by simp) _
    have hLineT : HasDerivAt (fun s : ℝ => y + s • basisVec j) (basisVec j) t := by
      simpa using ((hasDerivAt_id t).smul_const (basisVec j)).const_add y
    exact ((hDiffT.hasFDerivAt.comp_hasDerivAt_of_eq t hLineT rfl).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).deriv
  rw [heq]
  exact hOuter.deriv.symm

private lemma deriv_along_axis {f : Cartesian → ℝ} (hf : ContDiff ℝ ⊤ f)
    (y : Cartesian) (i : Fin 3) :
    fderiv ℝ f y (basisVec i) = deriv (fun t : ℝ => f (y + t • basisVec i)) 0 := by
  have hDiff : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  have hLine : HasDerivAt (fun t : ℝ => y + t • basisVec i) (basisVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add y
  exact ((hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)).deriv.symm

private lemma deriv_of_even_compose {H : ℝ → ℝ} (hH : ContDiff ℝ ⊤ H) (r : ℝ) :
    HasDerivAt (fun t : ℝ => H (r ^ 2 + t ^ 2)) 0 0 := by
  have hOuter := (hH.differentiable (by simp) (r ^ 2 + 0 ^ 2)).hasDerivAt
  simpa using hasDerivAt_comp_sq_add hOuter

private lemma second_deriv_even_sq {H : ℝ → ℝ} (hH : ContDiff ℝ ⊤ H) (r : ℝ) :
    deriv (deriv (fun t : ℝ => H (r ^ 2 + t ^ 2))) 0 = 2 * deriv H (r ^ 2) := by
  have heq : deriv (fun t : ℝ => H (r ^ 2 + t ^ 2)) =
      fun t : ℝ => 2 * t * deriv H (r ^ 2 + t ^ 2) := by
    funext t
    have hO := (hH.differentiable (by simp) (r ^ 2 + t ^ 2)).hasDerivAt
    exact (hasDerivAt_comp_sq_add hO).deriv
  rw [heq]
  have hOuter : HasDerivAt (fun t : ℝ => 2 * t * deriv H (r ^ 2 + t ^ 2)) (2 * deriv H (r ^ 2)) 0 := by
    have hCon : Continuous (fun t : ℝ => 2 * deriv H (r ^ 2 + t ^ 2)) :=
      continuous_const.mul ((hH.continuous_deriv (by simp)).comp (continuous_const.add (continuous_pow 2)))
    have hD := hasDerivAt_id_mul_continuousAt hCon.continuousAt
    have hEq2 : (fun t : ℝ => 2 * t * deriv H (r ^ 2 + t ^ 2)) =
        fun t => t * (2 * deriv H (r ^ 2 + t ^ 2)) := funext fun t => by ring
    rw [hEq2]
    simpa [zero_pow two_ne_zero, add_zero] using hD
  exact hOuter.deriv

private lemma deriv_sq_compose_eq_div_r {H : ℝ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hH : ContDiff ℝ ⊤ H) (hf : ∀ s : ℝ, 0 < s → H (s ^ 2) = f s) :
    2 * deriv H (r ^ 2) = deriv f r / r := by
  have hIn : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    have hSq : HasDerivAt (fun s : ℝ => s * s) (1 * r + r * 1) r :=
      (hasDerivAt_id r).mul (hasDerivAt_id r)
    exact (hSq.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [sq])).congr_deriv
      (by ring)
  have hOut := (hH.differentiable (by simp) (r ^ 2)).hasDerivAt
  have hS : HasDerivAt (fun s : ℝ => H (s ^ 2)) (2 * r * deriv H (r ^ 2)) r :=
    ((hOut.comp_of_eq r hIn rfl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by ring)
  have heq : (fun s : ℝ => H (s ^ 2)) =ᶠ[𝓝 r] f := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hf s hs
  have hDeriv := (hS.congr_of_eventuallyEq heq.symm).deriv
  have hDerivEq : deriv f r = 2 * r * deriv H (r ^ 2) := hDeriv
  field_simp [hr.ne'] at hDerivEq ⊢
  linarith

private lemma tensorDiv_modeStress_meridian {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (c : ℂ) (z : ℝ) :
    tensorDiv (modeStress x c) (meridianPoint r z) = 0 := by
  let y₀ := meridianPoint r z
  have hVel : ContDiff ℝ ⊤ (modeVel x c) := contDiff_modeVel hx c
  have hPress : ContDiff ℝ ⊤ (modePress x c) := contDiff_modePress hx c
  have hVelCoord (i : Fin 3) : ContDiff ℝ ⊤ (fun z => modeVel x c z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hVel
  have hRadH : ContDiff ℝ ⊤ (fun u : ℝ => radialFactor x u) := by
    have h := contDiffOn_radialFactor.comp
      (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
      fun _ _ => ⟨hx, trivial⟩
    exact contDiffOn_univ.mp h
  have hAxH : ContDiff ℝ ⊤ (fun u : ℝ => axialFactor x u) := by
    have h := contDiffOn_axialFactor.comp
      (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
      fun _ _ => ⟨hx, trivial⟩
    exact contDiffOn_univ.mp h
  have hPrH : ContDiff ℝ ⊤ (fun u : ℝ => pressFactor x u) := by
    have h := contDiffOn_pressFactor.comp
      (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
      fun _ _ => ⟨hx, trivial⟩
    exact contDiffOn_univ.mp h
  rw [tensorDiv_modeStress_eq_laplacian_sub_grad hx c y₀]
  ext i
  change (∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ (fun u => modeVel x c u i) w (basisVec j)) y₀
      (basisVec j)) - fderiv ℝ (modePress x c) y₀ (basisVec i) = 0
  simp_rw [second_deriv_along_axis (hVelCoord i) y₀, deriv_along_axis hPress y₀ i]
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  · -- i = 0 (radial momentum)
    have ht0 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 0)) 0 =
        modeOscRe x c z * deriv (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x))) r := by
      have hLine : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 0) =ᶠ[𝓝 (0 : ℝ)]
          fun t => modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) (r + t) := by
        filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t (ht : -r < t)
        have hrt : 0 < r + t := by linarith
        have hpt : y₀ + t • basisVec 0 = meridianPoint (r + t) z := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modeVel_meridian hx.ne' c z]
        simp
      have hd1 : deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 0) =ᶠ[𝓝 (0 : ℝ)]
          fun t => modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) (r + t) := by
        filter_upwards [hLine.eventually_nhds,
          Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t ht1 (ht2 : -r < t)
        have hrt : 0 < r + t := by linarith
        have hRV := (hasDerivAt_comp_add (radialVelocity_hasDerivAt hx hrt (unitC₁ x) (unitP₁ x))).const_mul
          (modeOscRe x c z)
        have hdRV := (radialVelocity_hasDerivAt hx hrt (unitC₁ x) (unitP₁ x)).deriv
        have hEq : (fun s => modeVel x c (y₀ + s • basisVec 0) 0) =ᶠ[𝓝 t]
            fun s => modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) (r + s) := ht1
        have hD := (hRV.congr_of_eventuallyEq hEq).deriv
        rw [hD]
        simp [hdRV]
      rw [hd1.deriv_eq]
      have hShift : deriv (fun t : ℝ => modeOscRe x c z *
            deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) (r + t)) 0 =
          modeOscRe x c z * deriv (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x))) r := by
        rw [deriv_const_mul_field]
        change modeOscRe x c z *
            deriv (fun t : ℝ => deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) (r + t)) 0 = _
        rw [deriv_comp_const_add]
        simp
      exact hShift
    have ht1 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 0)) 0 =
        modeOscRe x c z * (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r / r -
          Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r ^ 2) := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 0) =
          fun t => (modeOscRe x c z * r) * radialFactor x (r ^ 2 + t ^ 2) := by
        funext t
        have h0 : (y₀ + t • basisVec 1) 0 = r := by simp [y₀, meridianPoint, basisVec]
        have h1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
        have h2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
        dsimp only [modeVel]
        rw [h2]
        have hRho : rhoSq (y₀ + t • basisVec 1) = r ^ 2 + t ^ 2 := by
          unfold rhoSq; rw [h0, h1]
        rw [hRho]
        simp [h0]
        ring
      rw [hEq]
      have hd1 : deriv (fun t : ℝ => (modeOscRe x c z * r) * radialFactor x (r ^ 2 + t ^ 2)) =
          fun t => (modeOscRe x c z * r) * deriv (fun s => radialFactor x (r ^ 2 + s ^ 2)) t := by
        funext t; exact deriv_const_mul_field _
      rw [hd1, deriv_const_mul_field, second_deriv_even_sq hRadH r]
      have hDiv : 2 * deriv (radialFactor x) (r ^ 2) =
          deriv (fun s => radialFactor x (s ^ 2)) r / r := by
        exact deriv_sq_compose_eq_div_r hr hRadH fun s _ => rfl
      rw [hDiv, (hasDerivAt_rhoSq_radialFactor_meridian hx hr).deriv]
      field_simp [hr.ne']
    have ht2 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 0)) 0 =
        -x ^ 2 * modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 0) =
          fun t => modeOscRe x c (z + t) * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r := by
        funext t
        have hpt : y₀ + t • basisVec 2 = meridianPoint r (z + t) := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modeVel_meridian hx.ne' c (z + t)]
        simp
      rw [hEq]
      have hd1 : deriv (fun t : ℝ => modeOscRe x c (z + t) *
            Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r) =
          fun t => (x * modeOscIm x c (z + t)) *
            Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r := by
        funext t
        have hD := hasDerivAt_comp_add (hasDerivAt_modeOscRe x c (z + t))
        exact (hD.mul_const (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r)).deriv
      rw [hd1]
      have hD2 : HasDerivAt
          (fun t => (x * modeOscIm x c (z + t)) *
            Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r)
          (-x ^ 2 * modeOscRe x c z *
            Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r) 0 := by
        have hIm := (hasDerivAt_comp_add_zero (hasDerivAt_modeOscIm x c z)).const_mul x
        have hFull := hIm.mul_const (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r)
        refine hFull.congr_deriv ?_
        ring
      exact hD2.deriv
    have hp0 : deriv (fun t : ℝ => modePress x c (y₀ + t • basisVec 0)) 0 =
        modeOscRe x c z * deriv (Lemma04Ansatz.pressure x (unitP₁ x)) r := by
      have hEq : (fun t : ℝ => modePress x c (y₀ + t • basisVec 0)) =
          fun t => modeOscRe x c z * Lemma04Ansatz.pressure x (unitP₁ x) (r + t) := by
        funext t
        have hpt : y₀ + t • basisVec 0 = meridianPoint (r + t) z := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modePress_meridian]
      rw [hEq]
      have hD := (hasDerivAt_comp_add_zero (pressure_hasDerivAt hx hr (unitP₁ x))).const_mul
        (modeOscRe x c z)
      simpa [(pressure_hasDerivAt hx hr (unitP₁ x)).deriv] using hD.deriv
    rw [ht0, ht1, ht2, hp0]
    have hMom := cylinderAnsatz_radial_momentum hx hr (unitC₁ x) (unitP₁ x)
    calc
      modeOscRe x c z * deriv (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x))) r +
          modeOscRe x c z *
            (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r / r -
              Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r ^ 2) +
          -x ^ 2 * modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r -
          modeOscRe x c z * deriv (Lemma04Ansatz.pressure x (unitP₁ x)) r
          = modeOscRe x c z *
              ((deriv (deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x))) r +
                deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) r / r -
                Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r / r ^ 2 -
                x ^ 2 * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) r) -
                deriv (Lemma04Ansatz.pressure x (unitP₁ x)) r) := by ring
      _ = 0 := by rw [hMom, sub_self, mul_zero]
  · -- i = 1 (swirl vanishes by symmetry)
    have ht0 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 1)) 0 = 0 := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 1) = fun _ => 0 := by
        funext t; simp [modeVel, y₀, meridianPoint, basisVec]
      simp [hEq]
    have ht1 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 1)) 0 = 0 := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 1) =
          fun t => t * (modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2)) := by
        funext t
        have h0 : (y₀ + t • basisVec 1) 0 = r := by simp [y₀, meridianPoint, basisVec]
        have h1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
        have h2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
        dsimp only [modeVel]
        rw [h2]
        have hRho : rhoSq (y₀ + t • basisVec 1) = r ^ 2 + t ^ 2 := by
          unfold rhoSq; rw [h0, h1]
        rw [hRho]
        simp [h1]
        ring
      rw [hEq]
      have hIn (t : ℝ) : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) (2 * t) t := by
        have := ((hasDerivAt_id t).pow 2).const_add (r ^ 2)
        simpa using this
      have hd1 : deriv (fun t : ℝ => t * (modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2))) =
          fun t => modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2) +
            t * (modeOscRe x c z * (2 * t * deriv (radialFactor x) (r ^ 2 + t ^ 2))) := by
        funext t
        have hR := hasDerivAt_comp_sq_add ((hRadH.differentiable (by simp) (r ^ 2 + t ^ 2)).hasDerivAt)
        have hD := (hasDerivAt_id t).mul (hR.const_mul (modeOscRe x c z))
        change HasDerivAt (fun t : ℝ => t * (modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2))) _ t at hD
        rw [hD.deriv]
        simp only [id_eq, one_mul]
      rw [hd1]
      have hPart1 : HasDerivAt (fun t : ℝ => modeOscRe x c z * radialFactor x (r ^ 2 + t ^ 2)) 0 0 := by
        simpa using (deriv_of_even_compose hRadH r).const_mul (modeOscRe x c z)
      have hPart2 : HasDerivAt
          (fun t : ℝ => t * (modeOscRe x c z * (2 * t * deriv (radialFactor x) (r ^ 2 + t ^ 2))))
          0 0 := by
        have hCon : Continuous (fun t : ℝ =>
            modeOscRe x c z * (2 * t * deriv (radialFactor x) (r ^ 2 + t ^ 2))) :=
          continuous_const.mul ((continuous_const.mul continuous_id).mul
            ((hRadH.continuous_deriv (by simp)).comp (continuous_const.add (continuous_pow 2))))
        simpa using hasDerivAt_id_mul_continuousAt hCon.continuousAt
      simpa using (hPart1.fun_add hPart2).deriv
    have ht2 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 1)) 0 = 0 := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 1) = fun _ => 0 := by
        funext t; simp [modeVel, y₀, meridianPoint, basisVec]
      simp [hEq]
    have hp1 : deriv (fun t : ℝ => modePress x c (y₀ + t • basisVec 1)) 0 = 0 := by
      have hEq : (fun t : ℝ => modePress x c (y₀ + t • basisVec 1)) =
          fun t => modeOscRe x c z * pressFactor x (r ^ 2 + t ^ 2) := by
        funext t
        have h0 : (y₀ + t • basisVec 1) 0 = r := by simp [y₀, meridianPoint, basisVec]
        have h1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
        have h2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
        dsimp only [modePress]
        rw [h2]
        have hRho : rhoSq (y₀ + t • basisVec 1) = r ^ 2 + t ^ 2 := by
          unfold rhoSq; rw [h0, h1]
        rw [hRho]
      rw [hEq]
      simpa using ((deriv_of_even_compose hPrH r).const_mul (modeOscRe x c z)).deriv
    rw [ht0, ht1, ht2, hp1]
    ring
  · -- i = 2 (axial momentum)
    have ht0 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 2)) 0 =
        modeOscIm x c z * deriv (deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x))) r := by
      have hLine : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 2) =ᶠ[𝓝 (0 : ℝ)]
          fun t => modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) (r + t) := by
        filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t (ht : -r < t)
        have hrt : 0 < r + t := by linarith
        have hpt : y₀ + t • basisVec 0 = meridianPoint (r + t) z := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modeVel_meridian hx.ne' c z]
        simp
      have hd1 : deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 2) =ᶠ[𝓝 (0 : ℝ)]
          fun t => modeOscIm x c z * deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) (r + t) := by
        filter_upwards [hLine.eventually_nhds,
          Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t ht1 (ht2 : -r < t)
        have hrt : 0 < r + t := by linarith
        have hAV := (hasDerivAt_comp_add (axialVelocityAmplitude_hasDerivAt hx hrt (unitC₁ x) (unitP₁ x))).const_mul
          (modeOscIm x c z)
        have hdAV := (axialVelocityAmplitude_hasDerivAt hx hrt (unitC₁ x) (unitP₁ x)).deriv
        have hEq : (fun s => modeVel x c (y₀ + s • basisVec 0) 2) =ᶠ[𝓝 t]
            fun s => modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) (r + s) := ht1
        have hD := (hAV.congr_of_eventuallyEq hEq).deriv
        rw [hD]
        simp [hdAV]
      rw [hd1.deriv_eq, deriv_const_mul_field]
      change modeOscIm x c z *
          deriv (fun t : ℝ => deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) (r + t)) 0 = _
      rw [deriv_comp_const_add]
      simp
    have ht1 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 2)) 0 =
        modeOscIm x c z * (deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) r / r) := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 2) =
          fun t => modeOscIm x c z * axialFactor x (r ^ 2 + t ^ 2) := by
        funext t
        have h0 : (y₀ + t • basisVec 1) 0 = r := by simp [y₀, meridianPoint, basisVec]
        have h1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
        have h2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
        dsimp only [modeVel]
        rw [h2]
        have hRho : rhoSq (y₀ + t • basisVec 1) = r ^ 2 + t ^ 2 := by
          unfold rhoSq; rw [h0, h1]
        rw [hRho]
        simp
      rw [hEq]
      have hd1 : deriv (fun t : ℝ => modeOscIm x c z * axialFactor x (r ^ 2 + t ^ 2)) =
          fun t => modeOscIm x c z * deriv (fun s => axialFactor x (r ^ 2 + s ^ 2)) t := by
        funext t; exact deriv_const_mul_field _
      rw [hd1, deriv_const_mul_field, second_deriv_even_sq hAxH r]
      have hDiv : 2 * deriv (axialFactor x) (r ^ 2) =
          deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) r / r := by
        refine deriv_sq_compose_eq_div_r hr hAxH fun s _ => ?_
        exact (axialVelocityAmplitude_eq_axialFactor hx.ne').symm
      rw [hDiv]
    have ht2 : deriv (deriv (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 2)) 0 =
        -x ^ 2 * modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r := by
      have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 2) =
          fun t => modeOscIm x c (z + t) * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r := by
        funext t
        have hpt : y₀ + t • basisVec 2 = meridianPoint r (z + t) := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modeVel_meridian hx.ne' c (z + t)]
        simp
      rw [hEq]
      have hd1 : deriv (fun t : ℝ => modeOscIm x c (z + t) *
            Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r) =
          fun t => (-x * modeOscRe x c (z + t)) *
            Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r := by
        funext t
        have hD := hasDerivAt_comp_add (hasDerivAt_modeOscIm x c (z + t))
        exact (hD.mul_const (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r)).deriv
      rw [hd1]
      have hD2 : HasDerivAt
          (fun t => (-x * modeOscRe x c (z + t)) *
            Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r)
          (-x ^ 2 * modeOscIm x c z *
            Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r) 0 := by
        have hRe := (hasDerivAt_comp_add_zero (hasDerivAt_modeOscRe x c z)).const_mul (-x)
        have hFull := hRe.mul_const (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r)
        refine hFull.congr_deriv ?_
        ring
      exact hD2.deriv
    have hp2 : deriv (fun t : ℝ => modePress x c (y₀ + t • basisVec 2)) 0 =
        x * modeOscIm x c z * Lemma04Ansatz.pressure x (unitP₁ x) r := by
      have hEq : (fun t : ℝ => modePress x c (y₀ + t • basisVec 2)) =
          fun t => modeOscRe x c (z + t) * Lemma04Ansatz.pressure x (unitP₁ x) r := by
        funext t
        have hpt : y₀ + t • basisVec 2 = meridianPoint r (z + t) := by
          ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
        rw [hpt, modePress_meridian]
      rw [hEq]
      have hD := (hasDerivAt_comp_add_zero (hasDerivAt_modeOscRe x c z)).mul_const
        (Lemma04Ansatz.pressure x (unitP₁ x) r)
      exact hD.deriv
    rw [ht0, ht1, ht2, hp2]
    have hMom := cylinderAnsatz_axial_momentum hx hr (unitC₁ x) (unitP₁ x)
    calc
      modeOscIm x c z * deriv (deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x))) r +
          modeOscIm x c z *
            (deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) r / r) +
          -x ^ 2 * modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r -
          x * modeOscIm x c z * Lemma04Ansatz.pressure x (unitP₁ x) r
          = modeOscIm x c z *
              ((deriv (deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x))) r +
                deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) r / r -
                x ^ 2 * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) r) -
                x * Lemma04Ansatz.pressure x (unitP₁ x) r) := by ring
      _ = 0 := by rw [hMom, sub_self, mul_zero]

private lemma tensorDiv_modeStress_rotate {x : ℝ} (hx : 0 < x) (c : ℂ) (φ : ℝ) (y : Cartesian) :
    tensorDiv (modeStress x c) (rotateCartesian φ y) =
      rotateCartesian φ (tensorDiv (modeStress x c) y) := by
  have hS : ContDiff ℝ ⊤ (modeStress x c) := contDiff_modeStress hx c
  have hSApply (v : Cartesian) : ContDiff ℝ ⊤ (fun z => modeStress x c z v) :=
    hS.clm_apply contDiff_const
  have hDiff (v : Cartesian) (z : Cartesian) :
      HasFDerivAt (fun w => modeStress x c w v) (fderiv ℝ (fun w => modeStress x c w v) z) z :=
    (hSApply v).differentiable (by simp) z |>.hasFDerivAt
  have hDeriv (v : Cartesian) :
      fderiv ℝ (fun z => modeStress x c z v) (rotateCartesian φ y) =
      (rotationCLM φ).comp (fderiv ℝ (fun z => modeStress x c z (rotationCLM (-φ) v)) y |>.comp
        (rotationCLM (-φ))) := by
    have heq' : (fun z => modeStress x c z v) =
        (rotationCLM φ) ∘ (fun z => modeStress x c z (rotationCLM (-φ) v)) ∘ (rotationCLM (-φ)) := by
      funext z
      dsimp only [Function.comp_apply]
      have hz : rotateCartesian φ (rotateCartesian (-φ) z) = z := by
        simpa [neg_neg] using rotateCartesian_neg_rotateCartesian (-φ) z
      conv_lhs => rw [← hz, modeStress_rotate hx c φ]
      simp [rotationCLM_apply]
    have hPt : rotationCLM (-φ) (rotateCartesian φ y) = y := by
      rw [rotationCLM_apply, rotateCartesian_neg_rotateCartesian]
    have hDiff' : HasFDerivAt (fun z => modeStress x c z (rotationCLM (-φ) v))
        (fderiv ℝ (fun z => modeStress x c z (rotationCLM (-φ) v)) y)
        (rotationCLM (-φ) (rotateCartesian φ y)) := by
      rw [hPt]; exact (hDiff (rotationCLM (-φ) v) y)
    have hD := (rotationCLM φ).hasFDerivAt.comp (rotateCartesian φ y)
      (hDiff'.comp (rotateCartesian φ y) (rotationCLM (-φ)).hasFDerivAt)
    rw [← heq'] at hD
    exact hD.fderiv
  have hLinear (u v : Cartesian) (a b : ℝ) :
      fderiv ℝ (fun z => modeStress x c z (a • u + b • v)) y =
      a • fderiv ℝ (fun z => modeStress x c z u) y +
      b • fderiv ℝ (fun z => modeStress x c z v) y := by
    have hFun : (fun z => modeStress x c z (a • u + b • v)) =
        fun z => a • modeStress x c z u + b • modeStress x c z v := by
      funext z; simp [map_add, map_smul]
    have hD := ((hDiff u y).const_smul a).add ((hDiff v y).const_smul b)
    change HasFDerivAt (fun z => a • modeStress x c z u + b • modeStress x c z v) _ y at hD
    rw [← hFun] at hD
    exact hD.fderiv
  have hr0 : rotateCartesian (-φ) (basisVec 0) =
      Real.cos φ • basisVec 0 - Real.sin φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  have hr1 : rotateCartesian (-φ) (basisVec 1) =
      Real.sin φ • basisVec 0 + Real.cos φ • basisVec 1 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec, Real.cos_neg, Real.sin_neg]
  have hr2 : rotateCartesian (-φ) (basisVec 2) = basisVec 2 := by
    ext i; fin_cases i <;> simp [rotateCartesian, basisVec]
  have hTerm0 := congrArg (fun T : Tensor => T (basisVec 0)) (hDeriv (basisVec 0))
  have hTerm1 := congrArg (fun T : Tensor => T (basisVec 1)) (hDeriv (basisVec 1))
  have hTerm2 := congrArg (fun T : Tensor => T (basisVec 2)) (hDeriv (basisVec 2))
  simp only [ContinuousLinearMap.comp_apply] at hTerm0 hTerm1 hTerm2
  unfold tensorDiv
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hTerm0, hTerm1, hTerm2,
    ← (rotationCLM φ).map_add, ← (rotationCLM φ).map_add, rotationCLM_apply]
  congr 1
  simp only [rotationCLM_apply]
  rw [hr0, hr1, hr2]
  have hLin0 := hLinear (basisVec 0) (basisVec 1) (Real.cos φ) (-Real.sin φ)
  have hLin1 := hLinear (basisVec 0) (basisVec 1) (Real.sin φ) (Real.cos φ)
  simp only [sub_eq_add_neg, neg_smul] at hLin0 ⊢
  rw [hLin0, hLin1]
  simp only [add_apply, smul_apply, map_add, map_neg, map_smul]
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  linear_combination ((fderiv ℝ (fun z => modeStress x c z (basisVec 0)) y (basisVec 0)) k +
      (fderiv ℝ (fun z => modeStress x c z (basisVec 1)) y (basisVec 1)) k) *
    Real.cos_sq_add_sin_sq φ

private lemma tensorDiv_modeStress {x : ℝ} (hx : 0 < x) (c : ℂ) (y : Cartesian) :
    tensorDiv (modeStress x c) y = 0 := by
  have hNonzero : ∀ z : Cartesian, 0 < rhoSq z → tensorDiv (modeStress x c) z = 0 := by
    intro z hz
    let r := Real.sqrt (rhoSq z)
    have hr : 0 < r := Real.sqrt_pos.mpr hz
    let φ := Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)
    have hNorm : ‖(z 0 : ℂ) + (z 1 : ℂ) * Complex.I‖ = r := by
      rw [Complex.norm_add_mul_I]
      simp [r, rhoSq]
    have hPolar : (z 0 : ℂ) + (z 1 : ℂ) * Complex.I =
        (r : ℂ) * Complex.exp (φ * Complex.I) := by
      simpa [hNorm, φ] using (Complex.norm_mul_exp_arg_mul_I ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)).symm
    have hz0 : z 0 = Real.cos φ * r := by
      have hre := congrArg Complex.re hPolar
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
      linarith
    have hz1 : z 1 = Real.sin φ * r := by
      have him := congrArg Complex.im hPolar
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
      linarith
    have hRot : z = rotateCartesian φ (meridianPoint r (z 2)) := by
      ext i; fin_cases i <;> simp [rotateCartesian, meridianPoint, hz0, hz1]
    rw [hRot, tensorDiv_modeStress_rotate hx c φ, tensorDiv_modeStress_meridian hx hr c (z 2)]
    ext i; fin_cases i <;> simp [rotateCartesian]
  by_cases hz : 0 < rhoSq y
  · exact hNonzero y hz
  · have hrho0 : rhoSq y = 0 := le_antisymm (not_lt.mp hz) (by unfold rhoSq; positivity)
    have hy0 : y 0 = 0 := by
      have hsq : y 0 ^ 2 ≤ 0 := by unfold rhoSq at hrho0; linarith [sq_nonneg (y 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hy1 : y 1 = 0 := by
      have hsq : y 1 ^ 2 ≤ 0 := by unfold rhoSq at hrho0; linarith [sq_nonneg (y 0)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    let seq : ℕ → Cartesian := fun n => meridianPoint (1 / (n + 1 : ℝ)) (y 2)
    have hTend : Tendsto seq atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h0 : ‖seq n 0 - y 0‖ ^ 2 = (1 / (n + 1 : ℝ)) ^ 2 := by
        simp [seq, meridianPoint, hy0, Real.norm_eq_abs]
      have h1 : ‖seq n 1 - y 1‖ ^ 2 = 0 := by simp [seq, meridianPoint, hy1]
      have h2 : ‖seq n 2 - y 2‖ ^ 2 = 0 := by simp [seq, meridianPoint]
      change Real.sqrt (‖seq n 0 - y 0‖ ^ 2 + ‖seq n 1 - y 1‖ ^ 2 + ‖seq n 2 - y 2‖ ^ 2) < ε
      rw [h0, h1, h2, add_zero, add_zero, Real.sqrt_sq (by positivity)]
      have hlt : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact hlt.trans_lt hN
    have hContDiv : Continuous (tensorDiv (modeStress x c)) := by
      unfold tensorDiv
      refine continuous_finsetSum Finset.univ fun j _ => ?_
      have hFd : Continuous (fderiv ℝ (fun z => modeStress x c z (basisVec j))) :=
        (((contDiff_modeStress hx c).clm_apply contDiff_const).continuous_fderiv (by simp))
      exact (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hFd
    have hZero : ∀ n : ℕ, tensorDiv (modeStress x c) (seq n) = 0 := fun n =>
      tensorDiv_modeStress_meridian hx (by positivity) c (y 2)
    have hConst : Tendsto (fun n => tensorDiv (modeStress x c) (seq n)) atTop (𝓝 0) := by
      simp only [hZero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hContDiv.continuousAt.tendsto.comp hTend) hConst

private lemma modeStress_meridian_normal {x : ℝ} (hx : 0 < x) (c : ℂ) (z : ℝ) :
    modeStress x c (meridianPoint 1 z) (basisVec 0) = modeOscRe x c z • basisVec 0 := by
  let y₀ := meridianPoint 1 z
  have hVel : ContDiff ℝ ⊤ (modeVel x c) := contDiff_modeVel hx c
  have hVelCoord (i : Fin 3) : ContDiff ℝ ⊤ (fun w => modeVel x c w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hVel
  have hDiff : DifferentiableAt ℝ (modeVel x c) y₀ := hVel.differentiable (by simp) y₀
  have hInner (v : Cartesian) (k : Fin 3) : v k = ⟪v, basisVec k⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, basisVec, PiLp.single_apply]
    fin_cases k <;> simp
  have hS_apply (i : Fin 3) :
      (modeStress x c y₀ (basisVec 0)) i =
        fderiv ℝ (fun w => modeVel x c w i) y₀ (basisVec 0) +
        fderiv ℝ (fun w => modeVel x c w 0) y₀ (basisVec i) -
        (if i = 0 then modePress x c y₀ else 0) := by
    unfold modeStress stress strain
    have hAdj : ((fderiv ℝ (modeVel x c) y₀).adjoint (basisVec 0)) i =
        (fderiv ℝ (modeVel x c) y₀ (basisVec i)) 0 := by
      rw [hInner _ i, ContinuousLinearMap.adjoint_inner_left, real_inner_comm, ← hInner _ 0]
    have hV1 : (fderiv ℝ (modeVel x c) y₀ (basisVec 0)) i =
        fderiv ℝ (fun w => modeVel x c w i) y₀ (basisVec 0) := by
      have hC := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y₀ hDiff.hasFDerivAt).fderiv
      exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (basisVec 0)) hC.symm
    have hV2 : (fderiv ℝ (modeVel x c) y₀ (basisVec i)) 0 =
        fderiv ℝ (fun w => modeVel x c w 0) y₀ (basisVec i) := by
      have hC := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp y₀ hDiff.hasFDerivAt).fderiv
      exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (basisVec i)) hC.symm
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hAdj, hV1, hV2]
    simp only [basisVec, PiLp.single_apply]
    split_ifs with hi
    · subst hi; ring
    · ring
  have hD00 : fderiv ℝ (fun w => modeVel x c w 0) y₀ (basisVec 0) =
      modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) 1 := by
    rw [deriv_along_axis (hVelCoord 0) y₀ 0]
    have heq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t => modeOscRe x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) (1 + t) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr one_pos)] with t (ht : -1 < t)
      have hrt : 0 < 1 + t := by linarith
      have hpt : y₀ + t • basisVec 0 = meridianPoint (1 + t) z := by
        ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
      rw [hpt, modeVel_meridian hx.ne' c z]
      simp
    have hRV := (hasDerivAt_comp_add_zero (radialVelocity_hasDerivAt hx one_pos (unitC₁ x) (unitP₁ x))).const_mul
      (modeOscRe x c z)
    simpa [(radialVelocity_hasDerivAt hx one_pos (unitC₁ x) (unitP₁ x)).deriv] using
      (hRV.congr_of_eventuallyEq heq).deriv
  have hD10 : fderiv ℝ (fun w => modeVel x c w 1) y₀ (basisVec 0) = 0 := by
    rw [deriv_along_axis (hVelCoord 1) y₀ 0]
    have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 1) = fun _ => 0 := by
      funext t; simp [modeVel, y₀, meridianPoint, basisVec]
    simp [hEq]
  have hD01 : fderiv ℝ (fun w => modeVel x c w 0) y₀ (basisVec 1) = 0 := by
    rw [deriv_along_axis (hVelCoord 0) y₀ 1]
    have hEq1 : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 1) 0) =
        fun t => (modeOscRe x c z * 1) * radialFactor x (1 ^ 2 + t ^ 2) := by
      funext t
      have h0 : (y₀ + t • basisVec 1) 0 = 1 := by simp [y₀, meridianPoint, basisVec]
      have h1 : (y₀ + t • basisVec 1) 1 = t := by simp [y₀, meridianPoint, basisVec]
      have h2 : (y₀ + t • basisVec 1) 2 = z := by simp [y₀, meridianPoint, basisVec]
      dsimp only [modeVel]
      rw [h2]
      have hRho : rhoSq (y₀ + t • basisVec 1) = 1 ^ 2 + t ^ 2 := by
        unfold rhoSq; rw [h0, h1]
      rw [hRho]
      simp [h0]
    have hRadH : ContDiff ℝ ⊤ (fun u : ℝ => radialFactor x u) := by
      have h := contDiffOn_radialFactor.comp
        (((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn (s := univ))
        fun _ _ => ⟨hx, trivial⟩
      exact contDiffOn_univ.mp h
    rw [hEq1]
    simpa using ((deriv_of_even_compose hRadH 1).const_mul (modeOscRe x c z * 1)).deriv
  have hD20 : fderiv ℝ (fun w => modeVel x c w 2) y₀ (basisVec 0) =
      modeOscIm x c z * deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) 1 := by
    rw [deriv_along_axis (hVelCoord 2) y₀ 0]
    have heq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 0) 2) =ᶠ[𝓝 (0 : ℝ)]
        fun t => modeOscIm x c z * Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) (1 + t) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr one_pos)] with t (ht : -1 < t)
      have hrt : 0 < 1 + t := by linarith
      have hpt : y₀ + t • basisVec 0 = meridianPoint (1 + t) z := by
        ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
      rw [hpt, modeVel_meridian hx.ne' c z]
      simp
    have hAV := (hasDerivAt_comp_add_zero (axialVelocityAmplitude_hasDerivAt hx one_pos (unitC₁ x) (unitP₁ x))).const_mul
      (modeOscIm x c z)
    simpa [(axialVelocityAmplitude_hasDerivAt hx one_pos (unitC₁ x) (unitP₁ x)).deriv] using
      (hAV.congr_of_eventuallyEq heq).deriv
  have hD02 : fderiv ℝ (fun w => modeVel x c w 0) y₀ (basisVec 2) =
      x * modeOscIm x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1 := by
    rw [deriv_along_axis (hVelCoord 0) y₀ 2]
    have hEq : (fun t : ℝ => modeVel x c (y₀ + t • basisVec 2) 0) =
        fun t => modeOscRe x c (z + t) * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1 := by
      funext t
      have hpt : y₀ + t • basisVec 2 = meridianPoint 1 (z + t) := by
        ext k; fin_cases k <;> simp [y₀, meridianPoint, basisVec]
      rw [hpt, modeVel_meridian hx.ne' c (z + t)]
      simp
    rw [hEq]
    have hD := (hasDerivAt_comp_add_zero (hasDerivAt_modeOscRe x c z)).mul_const
      (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1)
    exact hD.deriv
  ext i
  rw [hS_apply i]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  · rw [hD00, modePress_meridian]
    simp only [↓reduceIte, basisVec, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_one]
    have hNorm := unit_normal_traction hx
    calc
      modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) 1 +
          modeOscRe x c z * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) 1 -
          modeOscRe x c z * Lemma04Ansatz.pressure x (unitP₁ x) 1
          = modeOscRe x c z *
              (2 * deriv (Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x)) 1 -
                Lemma04Ansatz.pressure x (unitP₁ x) 1) := by ring
      _ = modeOscRe x c z := by rw [hNorm, mul_one]
  · rw [hD10, hD01]
    simp [basisVec]
  · rw [hD20, hD02]
    simp only [Fin.reduceEq, ↓reduceIte, sub_zero, basisVec, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_zero]
    have hSh := unit_shear_traction hx
    calc
      modeOscIm x c z * deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) 1 +
          x * modeOscIm x c z * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1
          = modeOscIm x c z *
              (x * Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1 +
                deriv (Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x)) 1) := by ring
      _ = 0 := by rw [hSh, mul_zero]

/-! ## Section 2B: Fourier mode synthesis, Betti reciprocity, and off-origin multiplier -/

section BettiAndZeroFreq

open scoped FourierTransform ComplexConjugate

/-! ### 2B.1 Smooth radial and axial cutoffs -/

private def rhoCutoff (n : ℕ) (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))))

private lemma contDiff_rhoCutoff (n : ℕ) : ContDiff ℝ ∞ (rhoCutoff n) := by
  unfold rhoCutoff
  refine contDiff_const.sub ?_
  refine (Real.smoothTransition.contDiff (n := ⊤)).comp ?_
  exact contDiff_const.mul (contDiff_id.sub (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => 1 - 2 / (n + 3 : ℝ))))

private lemma rhoCutoff_nonneg (n : ℕ) (u : ℝ) : 0 ≤ rhoCutoff n u := by
  unfold rhoCutoff
  linarith [Real.smoothTransition.le_one ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))))]

private lemma rhoCutoff_le_one (n : ℕ) (u : ℝ) : rhoCutoff n u ≤ 1 := by
  unfold rhoCutoff
  linarith [Real.smoothTransition.nonneg ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))))]

private lemma rhoCutoff_eq_one_of_le (n : ℕ) {u : ℝ} (hu : u ≤ 1 - 2 / (n + 3 : ℝ)) :
    rhoCutoff n u = 1 := by
  unfold rhoCutoff
  have hle : (n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

private lemma rhoCutoff_eq_zero_of_le (n : ℕ) {u : ℝ} (hu : 1 - 1 / (n + 3 : ℝ) ≤ u) :
    rhoCutoff n u = 0 := by
  unfold rhoCutoff
  have hn : (0 : ℝ) < n + 3 := by positivity
  have h1 : 1 ≤ (n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))) := by
    calc
      (1 : ℝ) = (n + 3 : ℝ) * ((1 - 1 / (n + 3 : ℝ)) - (1 - 2 / (n + 3 : ℝ))) := by
        field_simp [hn.ne']
        ring
      _ ≤ (n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))) := by
        gcongr
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

private lemma hasDerivAt_rhoCutoff (n : ℕ) (u : ℝ) :
    HasDerivAt (rhoCutoff n)
      (-(n + 3 : ℝ) * deriv Real.smoothTransition ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ))))) u := by
  have hLin : HasDerivAt (fun t : ℝ => (n + 3 : ℝ) * (t - (1 - 2 / (n + 3 : ℝ)))) (n + 3 : ℝ) u := by
    simpa using ((hasDerivAt_id u).sub_const (1 - 2 / (n + 3 : ℝ))).const_mul (n + 3 : ℝ)
  have hTr : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ)))))
      ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ)))) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hComp := (hTr.comp u hLin).const_sub (1 : ℝ)
  have hAlg : -(deriv Real.smoothTransition ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ)))) * (n + 3 : ℝ)) =
      -(n + 3 : ℝ) * deriv Real.smoothTransition ((n + 3 : ℝ) * (u - (1 - 2 / (n + 3 : ℝ)))) := by ring
  change HasDerivAt (fun x => 1 - Real.smoothTransition ((n + 3 : ℝ) * (x - (1 - 2 / (n + 3 : ℝ))))) _ u
  rw [← hAlg]
  exact hComp

private lemma integral_deriv_rhoCutoff (n : ℕ) :
    (∫ u in (0 : ℝ)..1, deriv (rhoCutoff n) u) = -1 := by
  have hDeriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (rhoCutoff n) (deriv (rhoCutoff n) u) u := fun u _ =>
    ((contDiff_rhoCutoff n).differentiable (by simp) u).hasDerivAt
  have hInt : IntervalIntegrable (deriv (rhoCutoff n)) volume 0 1 :=
    ((contDiff_rhoCutoff n).continuous_deriv (by simp)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  have h0 : rhoCutoff n 0 = 1 := rhoCutoff_eq_one_of_le n (by
    have hn : (3 : ℝ) ≤ n + 3 := by linarith
    have : 2 / (n + 3 : ℝ) ≤ 2 / 3 := by gcongr
    linarith)
  have h1 : rhoCutoff n 1 = 0 := rhoCutoff_eq_zero_of_le n (by
    have : 0 ≤ 1 / (n + 3 : ℝ) := by positivity
    linarith)
  rw [h1, h0]
  norm_num

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hCont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _)
  · have hZero : deriv Real.smoothTransition t = 0 := by
      by_cases ht0 : t < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds ht0] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      · have hgt : 1 < t := by
          have hge : 0 ≤ t := le_of_not_gt ht0
          by_contra hle
          exact ht ⟨hge, le_of_not_gt hle⟩
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hZero, abs_zero]
    exact le_max_right _ _

private lemma deriv_rhoCutoff_eq_zero_of_not_mem (n : ℕ) {u : ℝ}
    (hu : u ∉ Icc (1 - 2 / (n + 3 : ℝ)) (1 - 1 / (n + 3 : ℝ))) :
    deriv (rhoCutoff n) u = 0 := by
  by_cases hlt : u < 1 - 2 / (n + 3 : ℝ)
  · have hev : rhoCutoff n =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact rhoCutoff_eq_one_of_le n hs.le
    rw [hev.deriv_eq, deriv_const]
  · have hgt : 1 - 1 / (n + 3 : ℝ) < u := by
      have hge : 1 - 2 / (n + 3 : ℝ) ≤ u := le_of_not_gt hlt
      by_contra hle
      exact hu ⟨hge, le_of_not_gt hle⟩
    have hev : rhoCutoff n =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact rhoCutoff_eq_zero_of_le n hs.le
    rw [hev.deriv_eq, deriv_const]

private def axialCutoff (R z : ℝ) : ℝ :=
  Real.smoothTransition (z + R + 1) * (1 - Real.smoothTransition (z - R))

private lemma contDiff_axialCutoff (R : ℝ) : ContDiff ℝ ∞ (axialCutoff R) := by
  unfold axialCutoff
  refine ContDiff.mul ?_ ?_
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.add (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => R))).add contDiff_const)
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_id.sub (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => R))))

private lemma axialCutoff_nonneg (R z : ℝ) : 0 ≤ axialCutoff R z := by
  unfold axialCutoff
  exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (z - R)])

private lemma axialCutoff_le_one (R z : ℝ) : axialCutoff R z ≤ 1 := by
  unfold axialCutoff
  calc
    Real.smoothTransition (z + R + 1) * (1 - Real.smoothTransition (z - R))
        ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
          (by linarith [Real.smoothTransition.nonneg (z - R)])
          (by linarith [Real.smoothTransition.le_one (z - R)]) zero_le_one
    _ = 1 := one_mul 1

private lemma axialCutoff_eq_one {R z : ℝ} (hz : |z| ≤ R) : axialCutoff R z = 1 := by
  unfold axialCutoff
  have h1 : 1 ≤ z + R + 1 := by linarith [(abs_le.mp hz).1]
  have h2 : z - R ≤ 0 := by linarith [(abs_le.mp hz).2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
  norm_num

private lemma axialCutoff_eq_zero {R z : ℝ} (hz : R + 1 ≤ |z|) : axialCutoff R z = 0 := by
  unfold axialCutoff
  rcases le_abs.mp hz with hpos | hneg
  · have h2 : 1 ≤ z - R := by linarith
    rw [Real.smoothTransition.one_of_one_le h2, sub_self, mul_zero]
  · have h1 : z + R + 1 ≤ 0 := by linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma axialCutoff_tendsto (z : ℝ) :
    Tendsto (fun R : ℝ => axialCutoff R z) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |z|] with R hR
  exact (axialCutoff_eq_one hR).symm

private lemma deriv_axialCutoff_eq_zero_of_lt {R z : ℝ} (hz : |z| < R) :
    deriv (axialCutoff R) z = 0 := by
  have hev : axialCutoff R =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (by linarith [(abs_lt.mp hz).1] : -R < z)
      (by linarith [(abs_lt.mp hz).2] : z < R)] with s hs
    exact axialCutoff_eq_one (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [hev.deriv_eq, deriv_const]

private lemma abs_deriv_axialCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R z : ℝ, |deriv (axialCutoff R) z| ≤ C := by
  obtain ⟨M, hM, hBd⟩ := smoothTransition_deriv_bound
  refine ⟨2 * M, by positivity, fun R z => ?_⟩
  have h1 : HasDerivAt (fun t => Real.smoothTransition (t + R + 1))
      (deriv Real.smoothTransition (z + R + 1)) z := by
    have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (z + R + 1)) (z + R + 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hLin : HasDerivAt (fun t : ℝ => t + R + 1) 1 z := by
      simpa using ((hasDerivAt_id z).add_const R).add_const 1
    simpa [Function.comp_def] using ht.comp z hLin
  have h2 : HasDerivAt (fun t => 1 - Real.smoothTransition (t - R))
      (-deriv Real.smoothTransition (z - R)) z := by
    have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (z - R)) (z - R) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hLin : HasDerivAt (fun t : ℝ => t - R) 1 z := by
      simpa using (hasDerivAt_id z).sub_const R
    simpa [Function.comp_def] using (ht.comp z hLin).const_sub (1 : ℝ)
  have hProd := h1.mul h2
  change HasDerivAt (axialCutoff R) _ z at hProd
  rw [hProd.deriv]
  calc
    |deriv Real.smoothTransition (z + R + 1) * (1 - Real.smoothTransition (z - R)) +
        Real.smoothTransition (z + R + 1) * -deriv Real.smoothTransition (z - R)|
        ≤ |deriv Real.smoothTransition (z + R + 1)| * |1 - Real.smoothTransition (z - R)| +
            |Real.smoothTransition (z + R + 1)| * |deriv Real.smoothTransition (z - R)| := by
          simpa [abs_mul, abs_neg] using
            abs_add_le (deriv Real.smoothTransition (z + R + 1) * (1 - Real.smoothTransition (z - R)))
              (Real.smoothTransition (z + R + 1) * -deriv Real.smoothTransition (z - R))
    _ ≤ M * 1 + 1 * M := by
          have hA : |1 - Real.smoothTransition (z - R)| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [Real.smoothTransition.le_one (z - R)])]
            linarith [Real.smoothTransition.nonneg (z - R)]
          have hB : |Real.smoothTransition (z + R + 1)| ≤ 1 := by
            rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
            exact Real.smoothTransition.le_one _
          exact add_le_add
            (mul_le_mul (hBd _) hA (abs_nonneg _) hM)
            (mul_le_mul hB (hBd _) (abs_nonneg _) zero_le_one)
    _ = 2 * M := by ring

/-! ### 2B.2 Smoothness and rapid decay of synthesized Fourier modes -/

private lemma fderiv_slice_eq_comp_inr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Cartesian → E)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => fderiv ℝ (F p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) ∧
      (∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian),
        HasFDerivAt (fun z => F p.1 z) (fderiv ℝ (F p.1) p.2) p.2) := by
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := isOpen_Ioi.prod isOpen_univ
  have hWithin : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    hF.fderivWithin hOpen.uniqueDiffOn (by simp)
  have hFull : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry F))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    hWithin.congr fun p hp => (fderivWithin_of_isOpen hOpen hp).symm
  let post : (ℝ × Cartesian →L[ℝ] E) →L[ℝ] (Cartesian →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ Cartesian (ℝ × Cartesian) E).flip
      (ContinuousLinearMap.inr ℝ ℝ Cartesian)
  have hCompCD : ContDiffOn ℝ ∞
      (fun p : ℝ × Cartesian =>
        (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ Cartesian))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    post.contDiff.comp_contDiffOn hFull
  have hSlice : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian),
      HasFDerivAt (fun z : Cartesian => F p.1 z)
        ((fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ Cartesian)) p.2 := by
    intro p hp
    have hDiffAt : DifferentiableAt ℝ (Function.uncurry F) p :=
      (hF.differentiableOn (by simp) p hp).differentiableAt (hOpen.mem_nhds hp)
    have hAt : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) p) p :=
      hDiffAt.hasFDerivAt
    have hProd : HasFDerivAt (fun z : Cartesian => (p.1, z))
        (ContinuousLinearMap.inr ℝ ℝ Cartesian) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact hAt.comp p.2 hProd
  refine ⟨hCompCD.congr fun p hp => ?_, fun p hp => ?_⟩
  · exact (hSlice p hp).fderiv
  · have hs := hSlice p hp
    rw [hs.fderiv]
    exact hs

private lemma hasFDerivAt_intervalIntegral_of_contDiff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (F : ℝ → Cartesian → E)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)))
    (x₀ : Cartesian) :
    HasFDerivAt (fun y : Cartesian => ∫ ξ in a..b, F ξ y)
      (∫ ξ in a..b, fderiv ℝ (F ξ) x₀) x₀ := by
  have hG' := fderiv_slice_eq_comp_inr F hF
  have hSub : Icc a b ×ˢ Metric.closedBall x₀ 1 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian) :=
    fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, trivial⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
    (hG'.1.continuousOn.mono hSub)
  have hMeasF : ∀ᶠ y in 𝓝 x₀,
      AEStronglyMeasurable (fun ξ => F ξ y) (volume.restrict (Ioc a b)) :=
    Eventually.of_forall fun y =>
      ((hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ξ (hξ : ξ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hIntF0 : Integrable (fun ξ => F ξ x₀) (volume.restrict (Ioc a b)) :=
    ((hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun ξ (hξ : ξ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hMeasF' : AEStronglyMeasurable (fun ξ => fderiv ℝ (F ξ) x₀)
      (volume.restrict (Ioc a b)) :=
    ((hG'.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun ξ (hξ : ξ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hBound : ∀ᵐ ξ ∂(volume.restrict (Ioc a b)),
      ∀ y ∈ Metric.ball x₀ 1, ‖fderiv ℝ (F ξ) y‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ y hy
    exact (hC (ξ, y) ⟨Ioc_subset_Icc_self hξ, Metric.ball_subset_closedBall hy⟩).trans (le_max_left _ _)
  have hDeriv : ∀ᵐ ξ ∂(volume.restrict (Ioc a b)),
      ∀ y ∈ Metric.ball x₀ 1, HasFDerivAt (fun z => F ξ z) (fderiv ℝ (F ξ) y) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ (hξ : ξ ∈ Ioc a b) y _
    exact hG'.2 ((ξ, y) : ℝ × Cartesian) ⟨lt_trans ha hξ.1, trivial⟩
  have hMain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hMeasF hIntF0 hMeasF' hBound (integrable_const _) hDeriv
  simpa only [intervalIntegral.integral_of_le hab] using hMain

private lemma contDiff_intervalIntegral_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Cartesian → E),
      ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) →
        ContDiff ℝ (n : ℕ) (fun y : Cartesian => ∫ ξ in a..b, F ξ y) := by
  induction n with
  | zero =>
      intro E _ _ F hF
      simp only [Nat.cast_zero]
      rw [contDiff_zero]
      refine continuous_iff_continuousAt.2 fun x₀ => ?_
      have hSub : Icc a b ×ˢ Metric.closedBall x₀ 1 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian) :=
        fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, trivial⟩
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
        (hF.continuousOn.mono hSub)
      have hMeas : ∀ᶠ y in 𝓝 x₀,
          AEStronglyMeasurable (fun ξ => F ξ y) (volume.restrict (Ioc a b)) :=
        Eventually.of_forall fun y =>
          ((hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun ξ (hξ : ξ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)).mono
              Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hBound : ∀ᶠ y in 𝓝 x₀, ∀ᵐ ξ ∂(volume.restrict (Ioc a b)), ‖F ξ y‖ ≤ max C 0 := by
        filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
        exact (hC (ξ, y) ⟨Ioc_subset_Icc_self hξ, Metric.ball_subset_closedBall hy⟩).trans
          (le_max_left _ _)
      have hLim : ∀ᵐ ξ ∂(volume.restrict (Ioc a b)),
          Tendsto (fun y => F ξ y) (𝓝 x₀) (𝓝 (F ξ x₀)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
        have hξ' : ξ ∈ Ioc a b := hξ
        have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := isOpen_Ioi.prod isOpen_univ
        have hCAt := hF.continuousOn.continuousAt
          (hOpen.mem_nhds (show (ξ, x₀) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian) from ⟨lt_trans ha hξ'.1, trivial⟩))
        exact (hCAt.comp (continuous_const.prodMk continuous_id).continuousAt).tendsto
      have hTend := tendsto_integral_filter_of_dominated_convergence (fun _ => max C 0)
        hMeas hBound (integrable_const _) hLim
      simpa only [ContinuousAt, intervalIntegral.integral_of_le hab] using hTend
  | succ m ih =>
      intro E _ _ F hF
      have hG' := fderiv_slice_eq_comp_inr F hF
      have hDiffAt := hasFDerivAt_intervalIntegral_of_contDiff ha hab F hF
      have hSucc : ContDiff ℝ ((m : ℕ∞ω) + 1) (fun y : Cartesian => ∫ ξ in a..b, F ξ y) := by
        rw [contDiff_succ_iff_fderiv]
        refine ⟨fun x₀ => (hDiffAt x₀).differentiableAt, fun h => by simp at h, ?_⟩
        have hfEq : fderiv ℝ (fun y : Cartesian => ∫ ξ in a..b, F ξ y) =
            fun y : Cartesian => ∫ ξ in a..b, fderiv ℝ (F ξ) y := funext fun y => (hDiffAt y).fderiv
        rw [hfEq]
        exact ih (fun ξ y => fderiv ℝ (F ξ) y) hG'.1
      simpa only [Nat.cast_succ] using hSucc

private lemma contDiff_intervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (F : ℝ → Cartesian → E)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian))) :
    ContDiff ℝ ∞ (fun y : Cartesian => ∫ ξ in a..b, F ξ y) :=
  contDiff_infty.2 fun n => contDiff_intervalIntegral_aux ha hab n F hF

private lemma fderiv_intervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (F : ℝ → Cartesian → E)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)))
    (x₀ : Cartesian) :
    fderiv ℝ (fun y : Cartesian => ∫ ξ in a..b, F ξ y) x₀ =
      ∫ ξ in a..b, fderiv ℝ (F ξ) x₀ :=
  (hasFDerivAt_intervalIntegral_of_contDiff ha hab F hF x₀).fderiv

private lemma intervalIntegral_osc_ibp {a b z : ℝ} (hz : z ≠ 0) {H : ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (ha0 : H a = 0) (hb0 : H b = 0) :
    (∫ ξ in a..b, H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) =
      (1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
        ∫ ξ in a..b, deriv H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ) := by
  let freq : ℂ := -(↑(2 * Real.pi * z) * Complex.I)
  have hExpEq : ∀ ξ : ℝ,
      Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ) = Complex.exp (freq * ξ) := by
    intro ξ; dsimp [freq]; push_cast; ring_nf
  simp_rw [hExpEq]
  have hfreq : freq ≠ 0 := by
    dsimp [freq]
    exact neg_ne_zero.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hz))
      Complex.I_ne_zero)
  let v : ℝ → ℂ := fun ξ => freq⁻¹ * Complex.exp (freq * ξ)
  have hvDeriv : ∀ ξ ∈ Set.uIcc a b,
      HasDerivAt v (Complex.exp (freq * ξ)) ξ := by
    intro ξ _
    have hLin : HasDerivAt (fun t : ℝ => freq * t) freq ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul freq
    have hExp := (Complex.hasDerivAt_exp (freq * ξ)).comp ξ hLin
    have hMul := hExp.const_mul freq⁻¹
    have hEq : freq⁻¹ * (Complex.exp (freq * ↑ξ) * freq) = Complex.exp (freq * ↑ξ) := by
      rw [mul_comm (Complex.exp (freq * ↑ξ)) freq, ← mul_assoc, inv_mul_cancel₀ hfreq, one_mul]
    simpa [v, Function.comp_def, hEq] using hMul
  have huDeriv : ∀ ξ ∈ Set.uIcc a b, HasDerivAt H (deriv H ξ) ξ := fun ξ _ =>
    (hH.differentiable (by simp) ξ).hasDerivAt
  have huInt : IntervalIntegrable (deriv H) volume a b :=
    (hH.continuous_deriv (by simp)).intervalIntegrable a b
  have hvInt : IntervalIntegrable (fun ξ => Complex.exp (freq * ξ)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul huDeriv hvDeriv huInt hvInt
  have hbnd : H b * v b - H a * v a = 0 := by rw [hb0, ha0]; simp
  rw [hbnd, zero_sub] at hIBP
  have hEq : (∫ ξ in a..b, deriv H ξ * v ξ) =
      freq⁻¹ * ∫ ξ in a..b, deriv H ξ * Complex.exp (freq * ξ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    dsimp [v]
    ring
  rw [hIBP, hEq]
  have hNeg : -freq⁻¹ = 1 / ((2 * Real.pi * z : ℂ) * Complex.I) := by
    dsimp [freq]
    rw [inv_neg, neg_neg, one_div]
    push_cast
    ring
  rw [neg_mul_eq_neg_mul, hNeg]

private lemma decay_complex_osc {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℂ}
    (hH : ContDiff ℝ 3 H)
    (hVa : ∀ k ≤ 2, iteratedDeriv k H a = 0)
    (hVb : ∀ k ≤ 2, iteratedDeriv k H b = 0)
    (z : ℝ) :
    ‖∫ ξ in a..b, H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ ≤
      (8 * (b - a)) *
        max (⨆ ξ ∈ Icc a b, ‖H ξ‖)
          ((2 * Real.pi)⁻¹ ^ 3 * ⨆ ξ ∈ Icc a b, ‖iteratedDeriv 3 H ξ‖) /
        (1 + |z|) ^ 3 := by
  let C₀ : ℝ := ⨆ ξ ∈ Icc a b, ‖H ξ‖
  let C₃ : ℝ := ⨆ ξ ∈ Icc a b, ‖iteratedDeriv 3 H ξ‖
  let M : ℝ := max C₀ ((2 * Real.pi)⁻¹ ^ 3 * C₃)
  have hC₀_nonneg : 0 ≤ C₀ := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have hC₃_nonneg : 0 ≤ C₃ := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have hM_nonneg : 0 ≤ M := le_trans hC₀_nonneg (le_max_left _ _)
  have hBd₀ : ∀ ξ ∈ Icc a b, ‖H ξ‖ ≤ C₀ := by
    intro ξ hξ
    have hBdd : BddAbove (range fun t : ℝ => ⨆ (_ : t ∈ Icc a b), ‖H t‖) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hH.continuous.continuousOn
      refine ⟨max B 0, ?_⟩
      rintro _ ⟨t, rfl⟩
      by_cases ht : t ∈ Icc a b
      · dsimp only
        rw [ciSup_pos ht]
        exact (hB t ht).trans (le_max_left _ _)
      · simp [ht]
    exact le_ciSup_of_le hBdd ξ (by rw [ciSup_pos hξ])
  have hBd₃ : ∀ ξ ∈ Icc a b, ‖iteratedDeriv 3 H ξ‖ ≤ C₃ := by
    intro ξ hξ
    have hCont3 : Continuous (iteratedDeriv 3 H) := hH.continuous_iteratedDeriv 3 (by norm_num)
    have hBdd : BddAbove (range fun t : ℝ => ⨆ (_ : t ∈ Icc a b), ‖iteratedDeriv 3 H t‖) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont3.continuousOn
      refine ⟨max B 0, ?_⟩
      rintro _ ⟨t, rfl⟩
      by_cases ht : t ∈ Icc a b
      · dsimp only
        rw [ciSup_pos ht]
        exact (hB t ht).trans (le_max_left _ _)
      · simp [ht]
    exact le_ciSup_of_le hBdd ξ (by rw [ciSup_pos hξ])
  have hExpNorm (w : ℝ) : ‖Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * w)‖ = 1 := by
    have hArg : -(2 * Real.pi * z : ℂ) * Complex.I * w = ↑(-(2 * Real.pi * z * w)) * Complex.I := by
      push_cast; ring
    rw [hArg, Complex.norm_exp_ofReal_mul_I]
  have hZeroBd : ‖∫ ξ in a..b, H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ ≤
      C₀ * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ => ?_
    rw [Set.uIoc_of_le hab] at hξ
    rw [norm_mul, hExpNorm, mul_one]
    exact hBd₀ ξ (Ioc_subset_Icc_self hξ)
  have hAbs_eq : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  rw [hAbs_eq] at hZeroBd
  by_cases hz1 : |z| ≤ 1
  · have hDen : (1 + |z|) ^ 3 ≤ 8 := by
      calc
        (1 + |z|) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    refine (le_div_iff₀ (by positivity)).2 ?_
    calc
      ‖∫ ξ in a..b, H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ * (1 + |z|) ^ 3
          ≤ (C₀ * (b - a)) * 8 := mul_le_mul hZeroBd hDen (by positivity)
            (mul_nonneg hC₀_nonneg (sub_nonneg.mpr hab))
      _ = (8 * (b - a)) * C₀ := by ring
      _ ≤ (8 * (b - a)) * M := mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (by norm_num) (sub_nonneg.mpr hab))
  · have hzgt : 1 < |z| := lt_of_not_ge hz1
    have hzne : z ≠ 0 := fun h => by rw [h, abs_zero] at hzgt; linarith
    have h1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
    have h2 : ContDiff ℝ 1 (deriv H) :=
      ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hH).2.2.of_le (by norm_num)
    have h3 : ContDiff ℝ 1 (deriv (deriv H)) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp
        (((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hH).2.2)).2.2
    have ha0 : H a = 0 := by simpa using hVa 0 (by norm_num)
    have hb0 : H b = 0 := by simpa using hVb 0 (by norm_num)
    have ha1 : deriv H a = 0 := by simpa [iteratedDeriv_one] using hVa 1 (by norm_num)
    have hb1 : deriv H b = 0 := by simpa [iteratedDeriv_one] using hVb 1 (by norm_num)
    have ha2 : deriv (deriv H) a = 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hVa 2 (by norm_num)
    have hb2 : deriv (deriv H) b = 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hVb 2 (by norm_num)
    have hIBP1 := intervalIntegral_osc_ibp hzne h1 ha0 hb0
    have hIBP2 := intervalIntegral_osc_ibp hzne h2 ha1 hb1
    have hIBP3 := intervalIntegral_osc_ibp hzne h3 ha2 hb2
    rw [hIBP1, hIBP2, hIBP3]
    have hD3 : deriv (deriv (deriv H)) = iteratedDeriv 3 H := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hD3]
    have hNormFac : ‖1 / ((2 * Real.pi * z : ℂ) * Complex.I)‖ = (2 * Real.pi)⁻¹ / |z| := by
      have hEq : (2 * Real.pi * z : ℂ) = ↑(2 * Real.pi * z) := by push_cast; ring
      rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, hEq, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), one_div, mul_inv,
        div_eq_mul_inv]
    have hTail : ‖∫ ξ in a..b, iteratedDeriv 3 H ξ *
          Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ ≤ C₃ * (b - a) := by
      rw [← hAbs_eq]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ => ?_
      rw [Set.uIoc_of_le hab] at hξ
      rw [norm_mul, hExpNorm, mul_one]
      exact hBd₃ ξ (Ioc_subset_Icc_self hξ)
    have hFull : ‖(1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
          ((1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
            ((1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
              ∫ ξ in a..b, iteratedDeriv 3 H ξ *
                Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)))‖ ≤
        ((2 * Real.pi)⁻¹ ^ 3 * C₃ * (b - a)) / |z| ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, hNormFac]
      calc
        ((2 * Real.pi)⁻¹ / |z|) * (((2 * Real.pi)⁻¹ / |z|) * (((2 * Real.pi)⁻¹ / |z|) *
            ‖∫ ξ in a..b, iteratedDeriv 3 H ξ *
              Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖))
            ≤ ((2 * Real.pi)⁻¹ / |z|) * (((2 * Real.pi)⁻¹ / |z|) * (((2 * Real.pi)⁻¹ / |z|) *
                (C₃ * (b - a)))) := by
              gcongr
        _ = ((2 * Real.pi)⁻¹ ^ 3 * C₃ * (b - a)) / |z| ^ 3 := by ring
    have hDen : (1 + |z|) ^ 3 ≤ 8 * |z| ^ 3 := by
      have h1z : 1 + |z| ≤ 2 * |z| := by linarith
      calc
        (1 + |z|) ^ 3 ≤ (2 * |z|) ^ 3 := pow_le_pow_left₀ (by positivity) h1z 3
        _ = 8 * |z| ^ 3 := by ring
    refine (le_div_iff₀ (by positivity)).2 ?_
    calc
      ‖(1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
          ((1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
            ((1 / ((2 * Real.pi * z : ℂ) * Complex.I)) *
              ∫ ξ in a..b, iteratedDeriv 3 H ξ *
                Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)))‖ * (1 + |z|) ^ 3
          ≤ (((2 * Real.pi)⁻¹ ^ 3 * C₃ * (b - a)) / |z| ^ 3) * (8 * |z| ^ 3) :=
            mul_le_mul hFull hDen (by positivity) (by positivity)
      _ = (8 * (b - a)) * ((2 * Real.pi)⁻¹ ^ 3 * C₃) := by
          have hz3 : |z| ^ 3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr hzne)
          field_simp [hz3]
      _ ≤ (8 * (b - a)) * M :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hab))

/-! ### 2B.3 Mode synthesis (`synthVel`, `synthPress`, `synthStress`) -/

private lemma modeOscRe_decompose (x : ℝ) (c : ℂ) (z : ℝ) :
    modeOscRe x c z = c.re * modeOscRe x 1 z + c.im * modeOscRe x Complex.I z := by
  unfold modeOscRe
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hSplit : c * Complex.exp (-Complex.I * ↑(x * z)) =
      (c.re : ℂ) * (1 * Complex.exp (-Complex.I * ↑(x * z))) +
        (c.im : ℂ) * (Complex.I * Complex.exp (-Complex.I * ↑(x * z))) := by
    conv_lhs => rw [hc]
    ring
  rw [hSplit, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private lemma modeOscIm_decompose (x : ℝ) (c : ℂ) (z : ℝ) :
    modeOscIm x c z = c.re * modeOscIm x 1 z + c.im * modeOscIm x Complex.I z := by
  unfold modeOscIm
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hSplit : c * -Complex.I * Complex.exp (-Complex.I * ↑(x * z)) =
      (c.re : ℂ) * (1 * -Complex.I * Complex.exp (-Complex.I * ↑(x * z))) +
        (c.im : ℂ) * (Complex.I * -Complex.I * Complex.exp (-Complex.I * ↑(x * z))) := by
    conv_lhs => rw [hc]
    ring
  rw [hSplit, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private lemma modeVel_decompose (x : ℝ) (c : ℂ) (y : Cartesian) :
    modeVel x c y = c.re • modeVel x 1 y + c.im • modeVel x Complex.I y := by
  ext i
  fin_cases i
  · simp [modeVel, modeOscRe_decompose x c (y 2)]; ring
  · simp [modeVel, modeOscRe_decompose x c (y 2)]; ring
  · simp [modeVel, modeOscIm_decompose x c (y 2)]; ring

private lemma modePress_decompose (x : ℝ) (c : ℂ) (y : Cartesian) :
    modePress x c y = c.re * modePress x 1 y + c.im * modePress x Complex.I y := by
  unfold modePress
  rw [modeOscRe_decompose x c (y 2)]
  ring

private lemma fderiv_modeVel_decompose {x : ℝ} (hx : 0 < x) (c : ℂ) (y : Cartesian) :
    fderiv ℝ (modeVel x c) y =
      c.re • fderiv ℝ (modeVel x 1) y + c.im • fderiv ℝ (modeVel x Complex.I) y := by
  have h1 : HasFDerivAt (modeVel x 1) (fderiv ℝ (modeVel x 1) y) y :=
    ((contDiff_modeVel hx 1).differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (modeVel x Complex.I) (fderiv ℝ (modeVel x Complex.I) y) y :=
    ((contDiff_modeVel hx Complex.I).differentiable (by simp) y).hasFDerivAt
  have hEq : modeVel x c = fun z => c.re • modeVel x 1 z + c.im • modeVel x Complex.I z :=
    funext (modeVel_decompose x c)
  rw [hEq]
  exact ((h1.const_smul c.re).fun_add (h2.const_smul c.im)).fderiv

private lemma modeStress_decompose {x : ℝ} (hx : 0 < x) (c : ℂ) (y : Cartesian) :
    modeStress x c y = c.re • modeStress x 1 y + c.im • modeStress x Complex.I y := by
  unfold modeStress
  rw [modePress_decompose x c y, fderiv_modeVel_decompose hx c y]
  ext v i
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_smul]
  ring

private lemma contDiffOn_schwartz_smul_add (φ : SchwartzMap ℝ ℂ)
    (v1 v2 : ℝ × Cartesian → Cartesian)
    (hv1 : ContDiffOn ℝ ∞ v1 (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)))
    (hv2 : ContDiffOn ℝ ∞ v2 (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => (φ p.1).re • v1 p + (φ p.1).im • v2 p)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
  have hFst : ContDiff ℝ ∞ (Prod.fst : ℝ × Cartesian → ℝ) := contDiff_fst
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => φ p.1) := (φ.smooth ⊤).comp hFst
  have hRe : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => (φ p.1).re)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ((Complex.reCLM.contDiff : ContDiff ℝ ∞ _).comp hφ).contDiffOn
  have hIm : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => (φ p.1).im)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ((Complex.imCLM.contDiff : ContDiff ℝ ∞ _).comp hφ).contDiffOn
  exact (hRe.smul hv1).add (hIm.smul hv2)

private lemma contDiffOn_modeVel_scale (c : ℂ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => modeVel (2 * Real.pi * p.1) c p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
  have hScale : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2)) :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × Cartesian => 2 * Real.pi)).mul contDiff_fst).prodMk
      contDiff_snd
  have hMap : MapsTo (fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    fun _ hp => ⟨mul_pos (mul_pos two_pos Real.pi_pos) hp.1, trivial⟩
  exact ContDiffOn.comp (g := fun p : ℝ × Cartesian => modeVel p.1 c p.2)
    (f := fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2))
    ((contDiffOn_modeVel c).of_le le_top) hScale.contDiffOn hMap

private lemma continuousOn_slice_Icc {E : Type} [TopologicalSpace E] {a b : ℝ} (ha : 0 < a)
    (F : ℝ → Cartesian → E)
    (hF : ContinuousOn (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)))
    (y : Cartesian) :
    ContinuousOn (fun ξ => F ξ y) (Icc a b) :=
  ContinuousOn.comp (g := Function.uncurry F) (f := fun ξ : ℝ => (ξ, y)) hF
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ (hξ : _ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)

private lemma contDiffOn_modeVel_schwartz (φ : SchwartzMap ℝ ℂ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
  have hEq : Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y) =
      fun p : ℝ × Cartesian => (φ p.1).re • modeVel (2 * Real.pi * p.1) 1 p.2 +
        (φ p.1).im • modeVel (2 * Real.pi * p.1) Complex.I p.2 :=
    funext fun p => modeVel_decompose (2 * Real.pi * p.1) (φ p.1) p.2
  rw [hEq]
  exact contDiffOn_schwartz_smul_add φ
    (fun p => modeVel (2 * Real.pi * p.1) 1 p.2)
    (fun p => modeVel (2 * Real.pi * p.1) Complex.I p.2)
    (contDiffOn_modeVel_scale 1) (contDiffOn_modeVel_scale Complex.I)

private lemma contDiffOn_modePress_schwartz (φ : SchwartzMap ℝ ℂ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun ξ y => modePress (2 * Real.pi * ξ) (φ ξ) y))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
  have hEq : Function.uncurry (fun ξ y => modePress (2 * Real.pi * ξ) (φ ξ) y) =
      fun p : ℝ × Cartesian => (φ p.1).re * modePress (2 * Real.pi * p.1) 1 p.2 +
        (φ p.1).im * modePress (2 * Real.pi * p.1) Complex.I p.2 :=
    funext fun p => modePress_decompose (2 * Real.pi * p.1) (φ p.1) p.2
  rw [hEq]
  have hFst : ContDiff ℝ ∞ (Prod.fst : ℝ × Cartesian → ℝ) := contDiff_fst
  have hSnd : ContDiff ℝ ∞ (Prod.snd : ℝ × Cartesian → Cartesian) := contDiff_snd
  have hScale : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2)) :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × Cartesian => 2 * Real.pi)).mul hFst).prodMk hSnd
  have hMap : MapsTo (fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    fun _ hp => ⟨mul_pos (mul_pos two_pos Real.pi_pos) hp.1, trivial⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => modePress (2 * Real.pi * p.1) 1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ContDiffOn.comp (g := fun p : ℝ × Cartesian => modePress p.1 1 p.2)
      (f := fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2))
      ((contDiffOn_modePress 1).of_le le_top) hScale.contDiffOn hMap
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => modePress (2 * Real.pi * p.1) Complex.I p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ContDiffOn.comp (g := fun p : ℝ × Cartesian => modePress p.1 Complex.I p.2)
      (f := fun p : ℝ × Cartesian => (2 * Real.pi * p.1, p.2))
      ((contDiffOn_modePress Complex.I).of_le le_top) hScale.contDiffOn hMap
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => φ p.1) := (φ.smooth ⊤).comp hFst
  have hRe : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => (φ p.1).re)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ((Complex.reCLM.contDiff : ContDiff ℝ ∞ _).comp hφ).contDiffOn
  have hIm : ContDiffOn ℝ ∞ (fun p : ℝ × Cartesian => (φ p.1).im)
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    ((Complex.imCLM.contDiff : ContDiff ℝ ∞ _).comp hφ).contDiffOn
  exact (hRe.mul h1).add (hIm.mul h2)

private lemma contDiffOn_modeStress_schwartz (φ : SchwartzMap ℝ ℂ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun ξ y => modeStress (2 * Real.pi * ξ) (φ ξ) y))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
  have hVel := fderiv_slice_eq_comp_inr (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)
    (contDiffOn_modeVel_schwartz φ)
  have hPress := contDiffOn_modePress_schwartz φ
  have hEq : Function.uncurry (fun ξ y => modeStress (2 * Real.pi * ξ) (φ ξ) y) =
      fun p : ℝ × Cartesian => (-modePress (2 * Real.pi * p.1) (φ p.1) p.2) •
        ContinuousLinearMap.id ℝ Cartesian +
        (2 : ℝ) • strainCLM (fderiv ℝ (modeVel (2 * Real.pi * p.1) (φ p.1)) p.2) := by
    funext p
    change stress 1 (modePress (2 * Real.pi * p.1) (φ p.1) p.2)
        (fderiv ℝ (modeVel (2 * Real.pi * p.1) (φ p.1)) p.2) = _
    unfold stress
    rw [mul_one]
    rfl
  rw [hEq]
  have hTwo : ContDiffOn ℝ ∞ (fun _ : ℝ × Cartesian => (2 : ℝ))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := contDiffOn_const
  exact (hPress.neg.smul contDiffOn_const).add
    (hTwo.smul ((strainCLM.contDiff : ContDiff ℝ ∞ _).comp_contDiffOn hVel.1))

private def synthVel (φ : SchwartzMap ℝ ℂ) (a b : ℝ) (y : Cartesian) : Cartesian :=
  ∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y

private def synthPress (φ : SchwartzMap ℝ ℂ) (a b : ℝ) (y : Cartesian) : ℝ :=
  ∫ ξ in a..b, modePress (2 * Real.pi * ξ) (φ ξ) y

private def synthStress (φ : SchwartzMap ℝ ℂ) (a b : ℝ) (y : Cartesian) : Tensor :=
  stress 1 (synthPress φ a b y) (fderiv ℝ (synthVel φ a b) y)

private lemma contDiff_synthVel (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ ∞ (synthVel φ a b) :=
  contDiff_intervalIntegral ha hab (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)
    (contDiffOn_modeVel_schwartz φ)

private lemma contDiff_synthPress (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ ∞ (synthPress φ a b) :=
  contDiff_intervalIntegral ha hab (fun ξ y => modePress (2 * Real.pi * ξ) (φ ξ) y)
    (contDiffOn_modePress_schwartz φ)

private lemma fderiv_synthVel (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (y : Cartesian) :
    fderiv ℝ (synthVel φ a b) y = ∫ ξ in a..b, fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y :=
  fderiv_intervalIntegral ha hab (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
    (contDiffOn_modeVel_schwartz φ) y

private lemma synthStress_eq (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (y : Cartesian) :
    synthStress φ a b y = ∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) y := by
  have hPressCont : ContinuousOn (fun ξ => modePress (2 * Real.pi * ξ) (φ ξ) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => modePress (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modePress_schwartz φ).continuousOn y
  have hPressInt : IntervalIntegrable (fun ξ => modePress (2 * Real.pi * ξ) (φ ξ) y) volume a b :=
    hPressCont.intervalIntegrable_of_Icc hab
  have hVelCD := (fderiv_slice_eq_comp_inr (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
    (contDiffOn_modeVel_schwartz φ)).1
  have hVelCont : ContinuousOn (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) z)
      hVelCD.continuousOn y
  have hVelInt : IntervalIntegrable (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)
      volume a b := hVelCont.intervalIntegrable_of_Icc hab
  have h1 : (-(synthPress φ a b y)) • ContinuousLinearMap.id ℝ Cartesian =
      ∫ ξ in a..b, (-modePress (2 * Real.pi * ξ) (φ ξ) y) • ContinuousLinearMap.id ℝ Cartesian := by
    unfold synthPress
    rw [← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_smul_const
      (fun ξ => -modePress (2 * Real.pi * ξ) (φ ξ) y)
      (ContinuousLinearMap.id ℝ Cartesian)).symm
  have h2 : (2 : ℝ) • strain (fderiv ℝ (synthVel φ a b) y) =
      ∫ ξ in a..b, (2 : ℝ) • strain (fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) := by
    rw [fderiv_synthVel φ ha hab y]
    have hStrain : strain (∫ ξ in a..b, fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) =
        ∫ ξ in a..b, strain (fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) :=
      (strainCLM.intervalIntegral_comp_comm hVelInt).symm
    rw [hStrain, ← intervalIntegral.integral_smul]
  unfold synthStress stress
  rw [mul_one, h1, h2, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun ξ _ => ?_
    unfold modeStress stress
    rw [mul_one]
  · exact ((hPressCont.neg.smul continuousOn_const).intervalIntegrable_of_Icc hab)
  · exact ((strainCLM.continuous.comp_continuousOn hVelCont).intervalIntegrable_of_Icc hab).smul (2 : ℝ)

private lemma divergenceOf_fderiv_synthVel (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (y : Cartesian) :
    divergenceOf (fderiv ℝ (synthVel φ a b) y) = 0 := by
  let divCLM : Tensor →L[ℝ] ℝ :=
    ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ Cartesian (basisVec i))
  have hVelCD := (fderiv_slice_eq_comp_inr (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
    (contDiffOn_modeVel_schwartz φ)).1
  have hVelCont : ContinuousOn (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) z)
      hVelCD.continuousOn y
  have hVelInt : IntervalIntegrable (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)
      volume a b := hVelCont.intervalIntegrable_of_Icc hab
  have hDivEq (A : Tensor) : divergenceOf A = divCLM A := by
    simp [divergenceOf, divCLM, basisVec]
  rw [fderiv_synthVel φ ha hab y, hDivEq, ← divCLM.intervalIntegral_comp_comm hVelInt]
  have hZero : (∫ ξ in a..b, divCLM (fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)) =
      ∫ _ in a..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hx : 0 < 2 * Real.pi * ξ := mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le ha hξ.1)
    rw [← hDivEq, divergenceOf_fderiv_modeVel hx]
  rw [hZero, intervalIntegral.integral_zero]

private lemma tensorDiv_synthStress (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (y : Cartesian) :
    tensorDiv (synthStress φ a b) y = 0 := by
  have hStressEq : synthStress φ a b = fun z => ∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) z :=
    funext (synthStress_eq φ ha hab)
  have hStressCD := contDiffOn_modeStress_schwartz φ
  unfold tensorDiv
  have hTerm (j : Fin 3) :
      fderiv ℝ (fun z => synthStress φ a b z (basisVec j)) y (basisVec j) =
        ∫ ξ in a..b, fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) y
          (basisVec j) := by
    let evj : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec j)
    have hCompCD : ContDiffOn ℝ ∞
        (Function.uncurry (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)))
        (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
      evj.contDiff.comp_contDiffOn hStressCD
    have hFunEq : (fun z => synthStress φ a b z (basisVec j)) =
        fun z => ∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j) := by
      funext z
      rw [hStressEq]
      have hContξ : ContinuousOn (fun ξ => modeStress (2 * Real.pi * ξ) (φ ξ) z) (Icc a b) :=
        continuousOn_slice_Icc ha (fun ξ w => modeStress (2 * Real.pi * ξ) (φ ξ) w)
          hStressCD.continuousOn z
      exact (evj.intervalIntegral_comp_comm (hContξ.intervalIntegrable_of_Icc hab)).symm
    rw [hFunEq, fderiv_intervalIntegral ha hab
      (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) hCompCD y]
    have hDerivCD := (fderiv_slice_eq_comp_inr
      (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) hCompCD).1
    have hContD : ContinuousOn
        (fun ξ => fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) y)
        (Icc a b) :=
      continuousOn_slice_Icc ha
        (fun ξ w => fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) w)
        hDerivCD.continuousOn y
    let evvj : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec j)
    exact (evvj.intervalIntegral_comp_comm (hContD.intervalIntegrable_of_Icc hab)).symm
  simp_rw [hTerm]
  rw [← intervalIntegral.integral_finsetSum]
  · have hZero : (∫ ξ in a..b, ∑ j : Fin 3,
        fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) y (basisVec j)) =
        ∫ _ in a..b, (0 : Cartesian) := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [Set.uIcc_of_le hab] at hξ
      have hx : 0 < 2 * Real.pi * ξ := mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le ha hξ.1)
      exact tensorDiv_modeStress hx (φ ξ) y
    rw [hZero, intervalIntegral.integral_zero]
  · intro j _
    let evj : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec j)
    have hCompCD : ContDiffOn ℝ ∞
        (Function.uncurry (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)))
        (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
      evj.contDiff.comp_contDiffOn hStressCD
    have hDerivCD := (fderiv_slice_eq_comp_inr
      (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) hCompCD).1
    have hContD : ContinuousOn
        (fun ξ => fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) y)
        (Icc a b) :=
      continuousOn_slice_Icc ha
        (fun ξ w => fderiv ℝ (fun z => modeStress (2 * Real.pi * ξ) (φ ξ) z (basisVec j)) w)
        hDerivCD.continuousOn y
    let evvj : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec j)
    exact (evvj.continuous.comp_continuousOn hContD).intervalIntegrable_of_Icc hab

private lemma synthVel_rotate (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (θ : ℝ) (y : Cartesian) :
    synthVel φ a b (rotateCartesian θ y) = rotateCartesian θ (synthVel φ a b y) := by
  have hContξ : ContinuousOn (fun ξ => modeVel (2 * Real.pi * ξ) (φ ξ) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modeVel_schwartz φ).continuousOn y
  unfold synthVel
  change _ = (rotationCLM θ) (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y)
  rw [← (rotationCLM θ).intervalIntegral_comp_comm (hContξ.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  exact modeVel_rotate (2 * Real.pi * ξ) (φ ξ) θ y

private lemma synthStress_rotate (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (θ : ℝ) (y v : Cartesian) :
    synthStress φ a b (rotateCartesian θ y) (rotateCartesian θ v) =
      rotateCartesian θ (synthStress φ a b y v) := by
  have hContξ : ContinuousOn (fun ξ => modeStress (2 * Real.pi * ξ) (φ ξ) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modeStress_schwartz φ).continuousOn y
  have hContRot : ContinuousOn (fun ξ => modeStress (2 * Real.pi * ξ) (φ ξ) (rotateCartesian θ y))
      (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => modeStress (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modeStress_schwartz φ).continuousOn (rotateCartesian θ y)
  let evRot : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (rotateCartesian θ v)
  let evV : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian v
  rw [synthStress_eq φ ha hab (rotateCartesian θ y), synthStress_eq φ ha hab y]
  change evRot (∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) (rotateCartesian θ y)) =
    (rotationCLM θ) (evV (∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) y))
  rw [← evRot.intervalIntegral_comp_comm (hContRot.intervalIntegrable_of_Icc hab),
    ← evV.intervalIntegral_comp_comm (hContξ.intervalIntegrable_of_Icc hab)]
  have hRotInt : IntervalIntegrable (fun ξ => evV (modeStress (2 * Real.pi * ξ) (φ ξ) y)) volume a b :=
    (evV.continuous.comp_continuousOn hContξ).intervalIntegrable_of_Icc hab
  rw [← (rotationCLM θ).intervalIntegral_comp_comm hRotInt]
  refine intervalIntegral.integral_congr fun ξ hξ => ?_
  rw [Set.uIcc_of_le hab] at hξ
  have hx : 0 < 2 * Real.pi * ξ := mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le ha hξ.1)
  have hM := congrArg (fun T : Tensor => T (rotateCartesian θ v)) (modeStress_rotate hx (φ ξ) θ y)
  have hRotBack : (rotationCLM (-θ)) (rotateCartesian θ v) = v :=
    rotateCartesian_neg_rotateCartesian θ v
  simpa [evRot, evV, hRotBack] using hM

private lemma synthStress_meridian_normal (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) (z : ℝ) :
    synthStress φ a b (meridianPoint 1 z) (basisVec 0) =
      ((𝓕 (φ : ℝ → ℂ)) z).re • basisVec 0 := by
  have hContξ : ContinuousOn (fun ξ => modeStress (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z))
      (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ w => modeStress (2 * Real.pi * ξ) (φ ξ) w)
      (contDiffOn_modeStress_schwartz φ).continuousOn (meridianPoint 1 z)
  let ev0 : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec 0)
  rw [synthStress_eq φ ha hab (meridianPoint 1 z)]
  change ev0 (∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) = _
  rw [← ev0.intervalIntegral_comp_comm (hContξ.intervalIntegrable_of_Icc hab)]
  have hCon :
      (∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z) (basisVec 0)) =
        ∫ ξ in a..b, modeOscRe (2 * Real.pi * ξ) (φ ξ) z • basisVec 0 := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hx : 0 < 2 * Real.pi * ξ := mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le ha hξ.1)
    exact modeStress_meridian_normal hx (φ ξ) z
  change (∫ ξ in a..b, modeStress (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z) (basisVec 0)) = _
  rw [hCon, intervalIntegral.integral_smul_const]
  congr 1
  have hOscInt : IntervalIntegrable (fun ξ => φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))
      volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact φ.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hReEq : (fun ξ : ℝ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z) =
      fun ξ => (φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re := by
    funext ξ
    unfold modeOscRe
    congr 2
    push_cast; ring
  rw [hReEq]
  change (∫ ξ in a..b, Complex.reCLM (φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hOscInt]
  have hFullInt :
      (∫ ξ in a..b, φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) =
        (𝓕 (φ : ℝ → ℂ)) z := by
    rw [Real.fourier_eq', intervalIntegral.integral_of_le hab]
    have hFull : Integrable (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * (ξ * z)) * Complex.I) • φ ξ)
        volume := by
      refine (φ.integrable (μ := volume)).norm.mono ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.mul continuous_const))).mul
                continuous_const)).smul φ.continuous).aestronglyMeasurable
      · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.norm_eq_abs,
          abs_norm]
    have hSupport : ∀ ξ ∉ Ioc a b,
        Complex.exp (↑(-2 * Real.pi * (ξ * z)) * Complex.I) • φ ξ = 0 := by
      intro ξ hξ
      have hnot : ξ ∉ tsupport (φ : ℝ → ℂ) := fun hm => hξ (Ioo_subset_Ioc_self (hSupp hm))
      have h0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [h0]
    have hEqInt : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) • φ v) =
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (v * z)) * Complex.I) • φ v := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [inner, mul_comm]
    rw [hEqInt, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hSupport]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast; ring
  change (∫ ξ in a..b, φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re =
    ((𝓕 (φ : ℝ → ℂ)) z).re
  exact congrArg Complex.re hFullInt

/-! ### 2B.4 Uniform rapid axial decay on `cylinderClosure` -/

private lemma fderiv_slice_fst (c : ℝ → ℝ × ℝ → ℝ)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => c u p.2) p.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
  have hWithin : ContDiffOn ℝ ∞
      (fderivWithin ℝ (Function.uncurry c) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    hc.fderivWithin hOpen.uniqueDiffOn (by simp)
  have hFull : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry c))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    hWithin.congr fun p hp => (fderivWithin_of_isOpen hOpen hp).symm
  let ev1 : (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ × ℝ))
  refine (ev1.contDiff.comp_contDiffOn hFull).congr fun p hp => ?_
  have hDiffAt : DifferentiableAt ℝ (Function.uncurry c) p :=
    (hc.differentiableOn (by simp) p hp).differentiableAt (hOpen.mem_nhds hp)
  have hProd : HasDerivAt (fun u : ℝ => (u, p.2)) ((1 : ℝ), (0 : ℝ × ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hSlice : HasDerivAt (fun u => c u p.2) (fderiv ℝ (Function.uncurry c) p (1, 0)) p.1 := by
    change HasDerivAt (Function.uncurry c ∘ fun u : ℝ => (u, p.2))
      (fderiv ℝ (Function.uncurry c) p (1, 0)) p.1
    exact hDiffAt.hasFDerivAt.comp_hasDerivAt p.1 hProd
  exact hSlice.deriv

private lemma slice_iteratedDeriv_contDiffOn (k : ℕ) :
    ∀ (c : ℝ → ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ (Function.uncurry c) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) →
        ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => iteratedDeriv k (fun u => c u p.2) p.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  induction k with
  | zero =>
      intro c hc
      exact hc
  | succ m ih =>
      intro c hc
      have hDeriv := fderiv_slice_fst (fun u t => iteratedDeriv m (fun v => c v t) u) (ih c hc)
      simpa only [iteratedDeriv_succ] using hDeriv

private lemma realWeight_osc_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b)
    (c : ℝ → ℝ × ℝ → ℝ)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ × ℝ), t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → ∀ z : ℝ,
        ‖∫ ξ in a..b, (c ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ ≤
          C / (1 + |z|) ^ 3 := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hSub : Icc a b ×ˢ K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) :=
    fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, trivial⟩
  have hC_bound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ Icc a b ×ˢ K, ‖iteratedDeriv i (fun u => c u p.2) p.1‖ ≤ B := by
    intro i
    have hCDi := (slice_iteratedDeriv_contDiffOn i c hc).continuousOn.mono hSub
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hCDi
    exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p hp).trans (le_max_left _ _)⟩
  choose B hB0 hBBd using hC_bound
  have hφ_bound : ∀ j : ℕ, ∃ Mφ : ℝ, 0 ≤ Mφ ∧
      ∀ ξ ∈ Icc a b, ‖iteratedDeriv j (φ : ℝ → ℂ) ξ‖ ≤ Mφ := by
    intro j
    have hCont : Continuous (iteratedDeriv j (φ : ℝ → ℂ)) :=
      (φ.smooth ⊤).continuous_iteratedDeriv j (by simp)
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont.continuousOn
    exact ⟨max Mφ 0, le_max_right _ _, fun ξ hξ => (hMφ ξ hξ).trans (le_max_left _ _)⟩
  choose Mφ hMφ0 hMφBd using hφ_bound
  let C₀ : ℝ := B 0 * Mφ 0
  let C₃ : ℝ := ∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℝ) * B i * Mφ (3 - i)
  let C : ℝ := (8 * (b - a)) * max C₀ ((2 * Real.pi)⁻¹ ^ 3 * C₃)
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (hB0 0) (hMφ0 0)
  have hC₃_nonneg : 0 ≤ C₃ := Finset.sum_nonneg fun i _ => by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (hMφ0 (3 - i))
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    exact mul_nonneg (by positivity) (le_trans hC₀_nonneg (le_max_left _ _))
  refine ⟨C, hC_nonneg, fun t ht z => ?_⟩
  let H : ℝ → ℂ := fun ξ => if 0 < ξ then (c ξ t : ℝ) • φ ξ else 0
  have hH_eq_on_pos : ∀ ξ : ℝ, 0 < ξ → H =ᶠ[𝓝 ξ] fun u => (c u t : ℝ) • φ u := by
    intro ξ hξ
    filter_upwards [Ioi_mem_nhds hξ] with u (hu : 0 < u)
    simp only [H, hu, ↓reduceIte]
  have hH_zero_off : ∀ ξ ∉ tsupport (φ : ℝ → ℂ), H =ᶠ[𝓝 ξ] 0 := by
    intro ξ hξ
    have hEv : (φ : ℝ → ℂ) =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hξ
    filter_upwards [hEv] with u hu
    simp only [H, Pi.zero_apply, hu, smul_zero, ite_self]
  have hH_CD : ContDiff ℝ 3 H := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξa : ξ < a
    · have hNot : ξ ∉ tsupport (φ : ℝ → ℂ) := fun hm => by linarith [(hSupp hm).1]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hH_zero_off ξ hNot)
    · have hξpos : 0 < ξ := lt_of_lt_of_le ha (le_of_not_gt hξa)
      have hcSlice : ContDiffAt ℝ ∞ (fun u : ℝ => c u t) ξ := by
        have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
        have hcAt : ContDiffAt ℝ ∞ (Function.uncurry c) (ξ, t) :=
          hc.contDiffAt (hOpen.mem_nhds ⟨hξpos, trivial⟩)
        have hLine : ContDiffAt ℝ ∞ (fun u : ℝ => (u, t)) ξ :=
          contDiffAt_id.prodMk contDiffAt_const
        exact hcAt.comp ξ hLine
      have hSmul : ContDiffAt ℝ 3 (fun u : ℝ => (c u t : ℝ) • φ u) ξ :=
        (hcSlice.of_le (by simp)).smul ((φ.smooth ⊤).contDiffAt.of_le (by simp))
      exact hSmul.congr_of_eventuallyEq (hH_eq_on_pos ξ hξpos)
  have hVa : ∀ k ≤ 2, iteratedDeriv k H a = 0 := by
    intro k _
    have haNot : a ∉ tsupport (φ : ℝ → ℂ) := fun hm => lt_irrefl a (hSupp hm).1
    rw [(hH_zero_off a haNot).iteratedDeriv_eq k]
    simp
  have hVb : ∀ k ≤ 2, iteratedDeriv k H b = 0 := by
    intro k _
    have hbNot : b ∉ tsupport (φ : ℝ → ℂ) := fun hm => lt_irrefl b (hSupp hm).2
    rw [(hH_zero_off b hbNot).iteratedDeriv_eq k]
    simp
  have hDecay := decay_complex_osc hab hH_CD hVa hVb z
  have hIntEq :
      (∫ ξ in a..b, (c ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) =
        ∫ ξ in a..b, H ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hξpos : 0 < ξ := lt_of_lt_of_le ha hξ.1
    simp only [H, hξpos, ↓reduceIte, Complex.real_smul]
  rw [hIntEq]
  refine hDecay.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (sub_nonneg.mpr hab))
  apply max_le_max
  · apply ciSup_le fun ξ => ?_
    by_cases hξ : ξ ∈ Icc a b
    · rw [ciSup_pos hξ]
      have hξpos : 0 < ξ := lt_of_lt_of_le ha hξ.1
      change ‖if 0 < ξ then c ξ t • φ ξ else 0‖ ≤ C₀
      simp only [hξpos, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      have hB_t : |c ξ t| ≤ B 0 := by simpa [iteratedDeriv_zero] using hBBd 0 (ξ, t) ⟨hξ, ht⟩
      exact mul_le_mul hB_t (by simpa [iteratedDeriv_zero] using hMφBd 0 ξ hξ)
        (norm_nonneg _) (hB0 0)
    · rw [ciSup_neg hξ, Real.sSup_empty]
      exact hC₀_nonneg
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply ciSup_le fun ξ => ?_
    by_cases hξ : ξ ∈ Icc a b
    · rw [ciSup_pos hξ]
      have hξpos : 0 < ξ := lt_of_lt_of_le ha hξ.1
      let cCut : ℝ → ℝ := fun u =>
        if 0 < u then Real.smoothTransition (4 * u / a - 1) * c u t else 0
      have hcCut_eq_pos : ∀ u : ℝ, a / 2 < u → cCut u = c u t := by
        intro u hu
        have hu0 : 0 < u := lt_trans (by positivity) hu
        have h1 : 1 ≤ 4 * u / a - 1 := by
          have : 2 < 4 * u / a := by
            rw [lt_div_iff₀ ha]
            linarith
          linarith
        simp only [cCut, hu0, ↓reduceIte, Real.smoothTransition.one_of_one_le h1, one_mul]
      have hcCut_nhds : cCut =ᶠ[𝓝 ξ] fun u => c u t := by
        have hgt : a / 2 < ξ := lt_of_lt_of_le (by linarith) hξ.1
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        exact hcCut_eq_pos u hu
      have hcCut_CD : ContDiff ℝ 3 cCut := by
        rw [contDiff_iff_contDiffAt]
        intro u
        by_cases hu : u < a / 4
        · have hev : cCut =ᶠ[𝓝 u] 0 := by
            filter_upwards [Iio_mem_nhds hu] with w (hw : w < a / 4)
            by_cases hw0 : 0 < w
            · have hle : 4 * w / a - 1 ≤ 0 := by
                have : 4 * w / a ≤ 1 := (div_le_one ha).2 (by linarith)
                linarith
              simp only [cCut, hw0, ↓reduceIte, Real.smoothTransition.zero_of_nonpos hle, zero_mul,
                Pi.zero_apply]
            · simp only [cCut, hw0, ↓reduceIte, Pi.zero_apply]
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
        · have hu0 : 0 < u := lt_of_lt_of_le (by positivity) (le_of_not_gt hu)
          have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
          have hcAt : ContDiffAt ℝ ∞ (Function.uncurry c) (u, t) :=
            hc.contDiffAt (hOpen.mem_nhds ⟨hu0, trivial⟩)
          have hLine : ContDiffAt ℝ ∞ (fun w : ℝ => (w, t)) u :=
            contDiffAt_id.prodMk contDiffAt_const
          have hcSlice : ContDiffAt ℝ 3 (fun w : ℝ => c w t) u :=
            (hcAt.comp u hLine).of_le (by simp)
          have hEta : ContDiffAt ℝ 3 (fun w : ℝ => Real.smoothTransition (4 * w / a - 1)) u :=
            ((Real.smoothTransition.contDiff (n := 3)).comp
              (((contDiff_const.mul contDiff_id).div_const a).sub contDiff_const)).contDiffAt
          have hev : cCut =ᶠ[𝓝 u] fun w => Real.smoothTransition (4 * w / a - 1) * c w t := by
            filter_upwards [Ioi_mem_nhds hu0] with w (hw : 0 < w)
            simp only [cCut, hw, ↓reduceIte]
          exact (hEta.mul hcSlice).congr_of_eventuallyEq hev
      have hH_cCut : H =ᶠ[𝓝 ξ] fun u => cCut u • φ u := by
        filter_upwards [hH_eq_on_pos ξ hξpos, hcCut_nhds] with u hu1 hu2
        rw [hu1, hu2]
      rw [hH_cCut.iteratedDeriv_eq 3]
      have hφCD : ContDiff ℝ 3 (φ : ℝ → ℂ) := (φ.smooth ⊤).of_le (by simp)
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_smul_le hcCut_CD hφCD ξ le_rfl).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcCut_nhds.iteratedDeriv_eq i]
      have hBi := hBBd i (ξ, t) ⟨hξ, ht⟩
      have hMi := hMφBd (3 - i) ξ hξ
      exact mul_le_mul (mul_le_mul_of_nonneg_left hBi (Nat.cast_nonneg _)) hMi
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
    · rw [ciSup_neg hξ, Real.sSup_empty]
      exact hC₃_nonneg

private lemma realCoeff_osc_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b)
    (c₁ c₂ : ℝ → ℝ × ℝ → ℝ)
    (hc₁ : ContDiffOn ℝ ∞ (Function.uncurry c₁) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))))
    (hc₂ : ContDiffOn ℝ ∞ (Function.uncurry c₂) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ × ℝ), t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → ∀ z : ℝ,
        |∫ ξ in a..b,
          (modeOscRe (2 * Real.pi * ξ) (φ ξ) z * c₁ ξ t +
            modeOscIm (2 * Real.pi * ξ) (φ ξ) z * c₂ ξ t)| ≤
          C / (1 + |z|) ^ 3 := by
  obtain ⟨C₁, hC₁, hBd₁⟩ := realWeight_osc_decay φ ha hab hSupp c₁ hc₁
  let ψ : SchwartzMap ℝ ℂ := (-Complex.I) • φ
  have hSuppψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo a b := by
    have hEq : (ψ : ℝ → ℂ) = fun ξ => (-Complex.I) • φ ξ := rfl
    rw [hEq]
    exact (tsupport_smul_subset_right (fun _ : ℝ => -Complex.I) (φ : ℝ → ℂ)).trans hSupp
  obtain ⟨C₂, hC₂, hBd₂⟩ := realWeight_osc_decay ψ ha hab hSuppψ c₂ hc₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun t ht z => ?_⟩
  have hCont₁ : ContinuousOn
      (fun ξ => (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))
      (Icc a b) := by
    have hc1Cont : ContinuousOn (fun ξ => (c₁ ξ t : ℂ)) (Icc a b) := by
      have hcR : ContinuousOn (fun ξ => c₁ ξ t) (Icc a b) :=
        ContinuousOn.comp (g := Function.uncurry c₁) (f := fun ξ : ℝ => (ξ, t))
          hc₁.continuousOn (continuous_id.prodMk continuous_const).continuousOn
          (fun _ (hξ : _ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)
      exact Complex.continuous_ofReal.comp_continuousOn hcR
    exact (hc1Cont.mul φ.continuous.continuousOn).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hCont₂ : ContinuousOn
      (fun ξ => (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))
      (Icc a b) := by
    have hc2Cont : ContinuousOn (fun ξ => (c₂ ξ t : ℂ)) (Icc a b) := by
      have hcR : ContinuousOn (fun ξ => c₂ ξ t) (Icc a b) :=
        ContinuousOn.comp (g := Function.uncurry c₂) (f := fun ξ : ℝ => (ξ, t))
          hc₂.continuousOn (continuous_id.prodMk continuous_const).continuousOn
          (fun _ (hξ : _ ∈ Icc a b) => ⟨lt_of_lt_of_le ha hξ.1, trivial⟩)
      exact Complex.continuous_ofReal.comp_continuousOn hcR
    exact (hc2Cont.mul ψ.continuous.continuousOn).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hInt₁ : IntervalIntegrable
      (fun ξ => (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))
      volume a b := hCont₁.intervalIntegrable_of_Icc hab
  have hInt₂ : IntervalIntegrable
      (fun ξ => (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))
      volume a b := hCont₂.intervalIntegrable_of_Icc hab
  have hInt₁Re : IntervalIntegrable
      (fun ξ => ((c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re)
      volume a b := (Complex.reCLM.continuous.comp_continuousOn hCont₁).intervalIntegrable_of_Icc hab
  have hInt₂Re : IntervalIntegrable
      (fun ξ => ((c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re)
      volume a b := (Complex.reCLM.continuous.comp_continuousOn hCont₂).intervalIntegrable_of_Icc hab
  have hReEq :
      (∫ ξ in a..b,
        (modeOscRe (2 * Real.pi * ξ) (φ ξ) z * c₁ ξ t +
          modeOscIm (2 * Real.pi * ξ) (φ ξ) z * c₂ ξ t)) =
        (∫ ξ in a..b,
            (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re +
          (∫ ξ in a..b,
            (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re := by
    have hRe₁ :
        (∫ ξ in a..b, (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re =
          ∫ ξ in a..b,
            ((c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re :=
      by simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hInt₁).symm
    have hRe₂ :
        (∫ ξ in a..b, (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re =
          ∫ ξ in a..b,
            ((c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re :=
      by simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hInt₂).symm
    rw [hRe₁, hRe₂, ← intervalIntegral.integral_add hInt₁Re hInt₂Re]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have hψ : ψ ξ = -Complex.I * φ ξ := by simp [ψ]
    rw [hψ]
    unfold modeOscRe modeOscIm
    have hExp : Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ) =
        Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * z)) := by
      congr 1; push_cast; ring
    rw [hExp]
    have hE₁ : (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * z)) =
        (c₁ ξ t : ℝ) • (φ ξ * Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * z))) := by
      rw [Complex.real_smul]; ring
    have hE₂ : (c₂ ξ t : ℂ) * (-Complex.I * φ ξ) *
          Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * z)) =
        (c₂ ξ t : ℝ) • (φ ξ * -Complex.I * Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * z))) := by
      rw [Complex.real_smul]; ring
    rw [hE₁, hE₂, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
      mul_comm (c₁ ξ t), mul_comm (c₂ ξ t)]
  rw [hReEq]
  calc
    |((∫ ξ in a..b, (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re +
        (∫ ξ in a..b, (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re)|
        ≤ |(∫ ξ in a..b, (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re| +
          |(∫ ξ in a..b, (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)).re| :=
          abs_add_le _ _
    _ ≤ ‖∫ ξ in a..b, (c₁ ξ t : ℂ) * φ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ +
        ‖∫ ξ in a..b, (c₂ ξ t : ℂ) * ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)‖ :=
          add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    _ ≤ C₁ / (1 + |z|) ^ 3 + C₂ / (1 + |z|) ^ 3 := add_le_add (hBd₁ t ht z) (hBd₂ t ht z)
    _ = (C₁ + C₂) / (1 + |z|) ^ 3 := by ring

private lemma mem_box_of_mem_cylinderClosure {y : Cartesian} (hy : y ∈ cylinderClosure) :
    (y 0, y 1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rw [Prop01CylinderHolder.mem_cylinderClosure_iff] at hy
  have hSq : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    have hN : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ^ 2 ≤ 1 ^ 2 := by
      simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hy 2
    have hNormSq : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith [hNormSq, hN]
  have h0 : |y 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg (y 1)]
  have h1 : |y 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg (y 0)]
  exact ⟨abs_le.mp h0, abs_le.mp h1⟩

private lemma norm_cartesian_le_sum_abs (v : Cartesian) : ‖v‖ ≤ ∑ i : Fin 3, |v i| := by
  have hDecomp : v = ∑ i : Fin 3, v i • basisVec i := by
    ext j
    fin_cases j <;> simp [basisVec, Fin.sum_univ_three]
  conv_lhs => rw [hDecomp]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  have hBasis : ‖basisVec i‖ = 1 := by
    fin_cases i <;> simp [basisVec]
  rw [hBasis, mul_one]

private lemma norm_tensor_le_sum_abs (A : Tensor) :
    ‖A‖ ≤ ∑ j : Fin 3, ∑ i : Fin 3, |A (basisVec j) i| := by
  refine ContinuousLinearMap.opNorm_le_bound A
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hDecomp : v = ∑ j : Fin 3, v j • basisVec j := by
    ext k
    fin_cases k <;> simp [basisVec, Fin.sum_univ_three]
  have hMap : A v = ∑ j : Fin 3, v j • A (basisVec j) := by
    conv_lhs => rw [hDecomp]
    simp [map_sum, map_smul]
  rw [hMap]
  refine (norm_sum_le _ _).trans ?_
  have hCoord : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  calc
    ∑ j : Fin 3, ‖v j • A (basisVec j)‖
        = ∑ j : Fin 3, |v j| * ‖A (basisVec j)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, ‖v‖ * (∑ i : Fin 3, |A (basisVec j) i|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul (hCoord j) (norm_cartesian_le_sum_abs _) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ j : Fin 3, ∑ i : Fin 3, |A (basisVec j) i|) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]

private lemma contDiffOn_radialFactor_box :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun (ξ : ℝ) (t : ℝ × ℝ) => radialFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hMap : MapsTo (fun p : ℝ × (ℝ × ℝ) => (2 * Real.pi * p.1, p.2.1 ^ 2 + p.2.2 ^ 2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hp => ⟨mul_pos (mul_pos two_pos Real.pi_pos) hp.1, trivial⟩
  have hFst : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * Real.pi * p.1) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => 2 * Real.pi)).mul contDiff_fst
  have hSnd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) :=
    ((contDiff_fst.comp contDiff_snd).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)
  exact ((contDiffOn_radialFactor).of_le le_top).comp (hFst.prodMk hSnd).contDiffOn hMap

private lemma contDiffOn_axialFactor_box :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun (ξ : ℝ) (t : ℝ × ℝ) => axialFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hMap : MapsTo (fun p : ℝ × (ℝ × ℝ) => (2 * Real.pi * p.1, p.2.1 ^ 2 + p.2.2 ^ 2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hp => ⟨mul_pos (mul_pos two_pos Real.pi_pos) hp.1, trivial⟩
  have hFst : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * Real.pi * p.1) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => 2 * Real.pi)).mul contDiff_fst
  have hSnd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) :=
    ((contDiff_fst.comp contDiff_snd).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)
  exact ((contDiffOn_axialFactor).of_le le_top).comp (hFst.prodMk hSnd).contDiffOn hMap

private lemma contDiffOn_pressFactor_box :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun (ξ : ℝ) (t : ℝ × ℝ) => pressFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hMap : MapsTo (fun p : ℝ × (ℝ × ℝ) => (2 * Real.pi * p.1, p.2.1 ^ 2 + p.2.2 ^ 2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hp => ⟨mul_pos (mul_pos two_pos Real.pi_pos) hp.1, trivial⟩
  have hFst : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * Real.pi * p.1) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => 2 * Real.pi)).mul contDiff_fst
  have hSnd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) :=
    ((contDiff_fst.comp contDiff_snd).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)
  exact ((contDiffOn_pressFactor).of_le le_top).comp (hFst.prodMk hSnd).contDiffOn hMap

private lemma synthVel_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ cylinderClosure, ‖synthVel φ a b y‖ ≤ C / (1 + |y 2|) ^ 3 := by
  have hFstBox : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hSndBox : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  obtain ⟨C₀, hC₀, hBd₀⟩ := realCoeff_osc_decay φ ha hab hSupp
    (fun ξ t => t.1 * radialFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2))
    (fun _ _ => 0)
    (hFstBox.mul contDiffOn_radialFactor_box) contDiffOn_const
  obtain ⟨C₁, hC₁, hBd₁⟩ := realCoeff_osc_decay φ ha hab hSupp
    (fun ξ t => t.2 * radialFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2))
    (fun _ _ => 0)
    (hSndBox.mul contDiffOn_radialFactor_box) contDiffOn_const
  obtain ⟨C₂, hC₂, hBd₂⟩ := realCoeff_osc_decay φ ha hab hSupp
    (fun _ _ => 0)
    (fun ξ t => axialFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2))
    contDiffOn_const contDiffOn_axialFactor_box
  refine ⟨C₀ + C₁ + C₂, by positivity, fun y hy => ?_⟩
  have ht := mem_box_of_mem_cylinderClosure hy
  have hContξ : ContinuousOn (fun ξ => modeVel (2 * Real.pi * ξ) (φ ξ) y) (Icc a b) :=
    continuousOn_slice_Icc ha (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modeVel_schwartz φ).continuousOn y
  have hIntξ : IntervalIntegrable (fun ξ => modeVel (2 * Real.pi * ξ) (φ ξ) y) volume a b :=
    hContξ.intervalIntegrable_of_Icc hab
  have hCoord (i : Fin 3) :
      synthVel φ a b y i = ∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y i := by
    let p_i : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
    change p_i (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y) = _
    exact (p_i.intervalIntegral_comp_comm hIntξ).symm
  have h0 : |synthVel φ a b y 0| ≤ C₀ / (1 + |y 2|) ^ 3 := by
    rw [hCoord 0]
    have hEq : (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y 0) =
        ∫ ξ in a..b,
          (modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) *
              (y 0 * radialFactor (2 * Real.pi * ξ) (y 0 ^ 2 + y 1 ^ 2)) +
            modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) * 0) := by
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      simp [modeVel, rhoSq, mul_assoc]
    rw [hEq]
    exact hBd₀ (y 0, y 1) ht (y 2)
  have h1 : |synthVel φ a b y 1| ≤ C₁ / (1 + |y 2|) ^ 3 := by
    rw [hCoord 1]
    have hEq : (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y 1) =
        ∫ ξ in a..b,
          (modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) *
              (y 1 * radialFactor (2 * Real.pi * ξ) (y 0 ^ 2 + y 1 ^ 2)) +
            modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) * 0) := by
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      simp [modeVel, rhoSq]
    rw [hEq]
    exact hBd₁ (y 0, y 1) ht (y 2)
  have h2 : |synthVel φ a b y 2| ≤ C₂ / (1 + |y 2|) ^ 3 := by
    rw [hCoord 2]
    have hEq : (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) y 2) =
        ∫ ξ in a..b,
          (modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) * 0 +
            modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) *
              axialFactor (2 * Real.pi * ξ) (y 0 ^ 2 + y 1 ^ 2)) := by
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      simp [modeVel, rhoSq]
    rw [hEq]
    exact hBd₂ (y 0, y 1) ht (y 2)
  refine (norm_cartesian_le_sum_abs _).trans ?_
  rw [Fin.sum_univ_three]
  calc
    |synthVel φ a b y 0| + |synthVel φ a b y 1| + |synthVel φ a b y 2|
        ≤ C₀ / (1 + |y 2|) ^ 3 + C₁ / (1 + |y 2|) ^ 3 + C₂ / (1 + |y 2|) ^ 3 := by
          gcongr
    _ = (C₀ + C₁ + C₂) / (1 + |y 2|) ^ 3 := by ring

private lemma synthPress_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ cylinderClosure, |synthPress φ a b y| ≤ C / (1 + |y 2|) ^ 3 := by
  obtain ⟨C, hC, hBd⟩ := realCoeff_osc_decay φ ha hab hSupp
    (fun ξ t => pressFactor (2 * Real.pi * ξ) (t.1 ^ 2 + t.2 ^ 2))
    (fun _ _ => 0)
    contDiffOn_pressFactor_box contDiffOn_const
  refine ⟨C, hC, fun y hy => ?_⟩
  have hEq : synthPress φ a b y = ∫ ξ in a..b,
      (modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) *
          pressFactor (2 * Real.pi * ξ) (y 0 ^ 2 + y 1 ^ 2) +
        modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) * 0) := by
    unfold synthPress
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    simp [modePress, rhoSq]
  rw [hEq]
  exact hBd (y 0, y 1) (mem_box_of_mem_cylinderClosure hy) (y 2)

private lemma modeVel_transverse_split (x : ℝ) (c : ℂ) (w : Cartesian) :
    modeVel x c w =
      modeOscRe x c (w 2) • modeVel x 1 (WithLp.toLp 2 ![w 0, w 1, 0]) +
        modeOscIm x c (w 2) • modeVel x Complex.I (WithLp.toLp 2 ![w 0, w 1, 0]) := by
  ext i
  fin_cases i
  · simp [modeVel, rhoSq, modeOscRe, modeOscIm]
  · simp [modeVel, rhoSq, modeOscRe, modeOscIm]
  · simp [modeVel, rhoSq, modeOscRe, modeOscIm]

private lemma fderiv_synthVel_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ cylinderClosure,
      ‖fderiv ℝ (synthVel φ a b) y‖ ≤ C / (1 + |y 2|) ^ 3 := by
  let projXY : Cartesian →L[ℝ] Cartesian :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (basisVec 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (basisVec 1)
  have hProjXY (w : Cartesian) : projXY w = WithLp.toLp 2 ![w 0, w 1, 0] := by
    ext i; fin_cases i <;> simp [projXY, basisVec]
  let V₁ : ℝ → Cartesian → Cartesian := fun ξ w => modeVel (2 * Real.pi * ξ) 1 (projXY w)
  let V₂ : ℝ → Cartesian → Cartesian := fun ξ w => modeVel (2 * Real.pi * ξ) Complex.I (projXY w)
  have hV₁CD : ContDiffOn ℝ ∞ (Function.uncurry V₁) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
    have hMap : MapsTo (fun p : ℝ × Cartesian => (p.1, projXY p.2))
        (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
      fun _ hp => ⟨hp.1, trivial⟩
    have hLin : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => (p.1, projXY p.2)) :=
      contDiff_fst.prodMk (projXY.contDiff.comp contDiff_snd)
    exact ContDiffOn.comp (g := fun p : ℝ × Cartesian => modeVel (2 * Real.pi * p.1) 1 p.2)
      (f := fun p : ℝ × Cartesian => (p.1, projXY p.2)) (contDiffOn_modeVel_scale 1)
      hLin.contDiffOn hMap
  have hV₂CD : ContDiffOn ℝ ∞ (Function.uncurry V₂) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) := by
    have hMap : MapsTo (fun p : ℝ × Cartesian => (p.1, projXY p.2))
        (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
      fun _ hp => ⟨hp.1, trivial⟩
    have hLin : ContDiff ℝ ∞ (fun p : ℝ × Cartesian => (p.1, projXY p.2)) :=
      contDiff_fst.prodMk (projXY.contDiff.comp contDiff_snd)
    exact ContDiffOn.comp (g := fun p : ℝ × Cartesian => modeVel (2 * Real.pi * p.1) Complex.I p.2)
      (f := fun p : ℝ × Cartesian => (p.1, projXY p.2)) (contDiffOn_modeVel_scale Complex.I)
      hLin.contDiffOn hMap
  have hDV₁ := (fderiv_slice_eq_comp_inr V₁ hV₁CD).1
  have hDV₂ := (fderiv_slice_eq_comp_inr V₂ hV₂CD).1
  let emb : ℝ × ℝ → Cartesian := fun t => WithLp.toLp 2 ![t.1, t.2, 0]
  have hEmbCD : ContDiff ℝ ∞ emb := by
    let embCLM : ℝ × ℝ →L[ℝ] Cartesian :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (basisVec 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (basisVec 1)
    have hEq : emb = embCLM := by
      ext t i
      fin_cases i <;> simp [emb, embCLM, basisVec]
    rw [hEq]
    exact embCLM.contDiff
  have hPairCD : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2)) :=
    contDiff_fst.prodMk (hEmbCD.comp contDiff_snd)
  have hPairMap : MapsTo (fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) (Ioi (0 : ℝ) ×ˢ (univ : Set Cartesian)) :=
    fun _ hp => ⟨hp.1, trivial⟩
  let c₁ : Fin 3 → Fin 3 → ℝ → ℝ × ℝ → ℝ := fun j i ξ t =>
    (fderiv ℝ (V₁ ξ) (emb t) (basisVec j)) i -
      (if j = 2 then (2 * Real.pi * ξ) * (V₂ ξ (emb t)) i else 0)
  let c₂ : Fin 3 → Fin 3 → ℝ → ℝ × ℝ → ℝ := fun j i ξ t =>
    (fderiv ℝ (V₂ ξ) (emb t) (basisVec j)) i +
      (if j = 2 then (2 * Real.pi * ξ) * (V₁ ξ (emb t)) i else 0)
  have hc₁CD (j i : Fin 3) :
      ContDiffOn ℝ ∞ (Function.uncurry (c₁ j i)) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
    let evj : Tensor →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ Cartesian (basisVec j))
    have hA : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => (fderiv ℝ (V₁ p.1) (emb p.2) (basisVec j)) i)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
      ContDiffOn.comp (g := fun q : ℝ × Cartesian => evj (fderiv ℝ (V₁ q.1) q.2))
        (f := fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2))
        (evj.contDiff.comp_contDiffOn hDV₁) hPairCD.contDiffOn hPairMap
    have hB : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => if j = 2 then (2 * Real.pi * p.1) * (V₂ p.1 (emb p.2)) i else 0)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
      by_cases hj : j = 2
      · simp only [hj, ↓reduceIte]
        have hV₂e : ContDiffOn ℝ ∞
            (fun p : ℝ × (ℝ × ℝ) => (V₂ p.1 (emb p.2)) i)
            (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
          ContDiffOn.comp
            (g := fun q : ℝ × Cartesian => (EuclideanSpace.proj (𝕜 := ℝ) i) (V₂ q.1 q.2))
            (f := fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2))
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hV₂CD)
            hPairCD.contDiffOn hPairMap
        have hX : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * Real.pi * p.1)
            (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
          ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => 2 * Real.pi)).mul
            contDiff_fst).contDiffOn
        exact hX.mul hV₂e
      · simp only [hj, ↓reduceIte]
        exact contDiffOn_const
    exact hA.sub hB
  have hc₂CD (j i : Fin 3) :
      ContDiffOn ℝ ∞ (Function.uncurry (c₂ j i)) (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
    let evj : Tensor →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ Cartesian (basisVec j))
    have hA : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => (fderiv ℝ (V₂ p.1) (emb p.2) (basisVec j)) i)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
      ContDiffOn.comp (g := fun q : ℝ × Cartesian => evj (fderiv ℝ (V₂ q.1) q.2))
        (f := fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2))
        (evj.contDiff.comp_contDiffOn hDV₂) hPairCD.contDiffOn hPairMap
    have hB : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => if j = 2 then (2 * Real.pi * p.1) * (V₁ p.1 (emb p.2)) i else 0)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
      by_cases hj : j = 2
      · simp only [hj, ↓reduceIte]
        have hV₁e : ContDiffOn ℝ ∞
            (fun p : ℝ × (ℝ × ℝ) => (V₁ p.1 (emb p.2)) i)
            (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
          ContDiffOn.comp
            (g := fun q : ℝ × Cartesian => (EuclideanSpace.proj (𝕜 := ℝ) i) (V₁ q.1 q.2))
            (f := fun p : ℝ × (ℝ × ℝ) => (p.1, emb p.2))
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hV₁CD)
            hPairCD.contDiffOn hPairMap
        have hX : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * Real.pi * p.1)
            (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
          ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => 2 * Real.pi)).mul
            contDiff_fst).contDiffOn
        exact hX.mul hV₁e
      · simp only [hj, ↓reduceIte]
        exact contDiffOn_const
    exact hA.add hB
  have hEntry : ∀ j i : Fin 3, ∃ Cji : ℝ, 0 ≤ Cji ∧
      ∀ y ∈ cylinderClosure,
        |(fderiv ℝ (synthVel φ a b) y (basisVec j)) i| ≤ Cji / (1 + |y 2|) ^ 3 := by
    intro j i
    obtain ⟨Cji, hCji0, hCjiBd⟩ := realCoeff_osc_decay φ ha hab hSupp (c₁ j i) (c₂ j i)
      (hc₁CD j i) (hc₂CD j i)
    refine ⟨Cji, hCji0, fun y hy => ?_⟩
    have hVelCD := (fderiv_slice_eq_comp_inr (fun ξ z => modeVel (2 * Real.pi * ξ) (φ ξ) z)
      (contDiffOn_modeVel_schwartz φ)).1
    have hVelCont : ContinuousOn (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y) (Icc a b) :=
      continuousOn_slice_Icc ha (fun ξ z => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) z)
        hVelCD.continuousOn y
    have hVelInt : IntervalIntegrable (fun ξ => fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)
        volume a b := hVelCont.intervalIntegrable_of_Icc hab
    let evji : Tensor →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ Cartesian (basisVec j))
    rw [fderiv_synthVel φ ha hab y]
    change |evji (∫ ξ in a..b, fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)| ≤ _
    rw [← evji.intervalIntegral_comp_comm hVelInt]
    have hIntegrand :
        (∫ ξ in a..b, evji (fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y)) =
          ∫ ξ in a..b,
            (modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) * c₁ j i ξ (y 0, y 1) +
              modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) * c₂ j i ξ (y 0, y 1)) := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [Set.uIcc_of_le hab] at hξ
      have hξpos : 0 < ξ := lt_of_lt_of_le ha hξ.1
      have hSplitFn : modeVel (2 * Real.pi * ξ) (φ ξ) =
          fun w => modeOscRe (2 * Real.pi * ξ) (φ ξ) (w 2) • V₁ ξ w +
            modeOscIm (2 * Real.pi * ξ) (φ ξ) (w 2) • V₂ ξ w := by
        funext w
        simpa [V₁, V₂, hProjXY w] using modeVel_transverse_split (2 * Real.pi * ξ) (φ ξ) w
      have hV₁_slice := (fderiv_slice_eq_comp_inr V₁ hV₁CD).2
      have hV₂_slice := (fderiv_slice_eq_comp_inr V₂ hV₂CD).2
      have hV₁y := hV₁_slice (ξ, y) ⟨hξpos, trivial⟩
      have hV₂y := hV₂_slice (ξ, y) ⟨hξpos, trivial⟩
      have hOscReD : HasFDerivAt (fun w : Cartesian => modeOscRe (2 * Real.pi * ξ) (φ ξ) (w 2))
          (((2 * Real.pi * ξ) * modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2)) •
            EuclideanSpace.proj (𝕜 := ℝ) 2) y := by
        refine ((hasDerivAt_modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2)).comp_hasFDerivAt y
          (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp [smul_eq_mul, mul_comm]
      have hOscImD : HasFDerivAt (fun w : Cartesian => modeOscIm (2 * Real.pi * ξ) (φ ξ) (w 2))
          ((-(2 * Real.pi * ξ) * modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2)) •
            EuclideanSpace.proj (𝕜 := ℝ) 2) y := by
        refine ((hasDerivAt_modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2)).comp_hasFDerivAt y
          (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp [smul_eq_mul, mul_comm]
      have hFullD := (hOscReD.smul hV₁y).fun_add (hOscImD.smul hV₂y)
      have hFD :
          fderiv ℝ (modeVel (2 * Real.pi * ξ) (φ ξ)) y =
            modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2) • fderiv ℝ (V₁ ξ) y +
              ContinuousLinearMap.smulRight
                (((2 * Real.pi * ξ) * modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2)) •
                  EuclideanSpace.proj (𝕜 := ℝ) 2) (V₁ ξ y) +
            (modeOscIm (2 * Real.pi * ξ) (φ ξ) (y 2) • fderiv ℝ (V₂ ξ) y +
              ContinuousLinearMap.smulRight
                ((-(2 * Real.pi * ξ) * modeOscRe (2 * Real.pi * ξ) (φ ξ) (y 2)) •
                  EuclideanSpace.proj (𝕜 := ℝ) 2) (V₂ ξ y)) := by
        rw [hSplitFn]
        exact hFullD.fderiv
      rw [hFD]
      have hShift (V : Cartesian → Cartesian) (hEqProj : (fun w => V (projXY w)) = V)
          (hDy : HasFDerivAt V (fderiv ℝ V y) y)
          (hDe : HasFDerivAt V (fderiv ℝ V (emb (y 0, y 1))) (emb (y 0, y 1))) :
          fderiv ℝ V y = fderiv ℝ V (emb (y 0, y 1)) := by
        have hDe' : HasFDerivAt V (fderiv ℝ V (projXY y)) (projXY y) := by
          rw [hProjXY y]
          exact hDe
        have hD1 := hDe'.comp y projXY.hasFDerivAt
        rw [hProjXY y] at hD1
        have hD2 : HasFDerivAt V ((fderiv ℝ V (emb (y 0, y 1))).comp projXY) y := by
          simpa [Function.comp_def, hEqProj] using hD1
        have hPe2 : projXY (emb (y 0, y 1)) = emb (y 0, y 1) := by simp [hProjXY, emb]
        have hDe'' : HasFDerivAt V (fderiv ℝ V (projXY (emb (y 0, y 1)))) (projXY (emb (y 0, y 1))) := by
          rw [hPe2]
          exact hDe
        have hD3 : HasFDerivAt V ((fderiv ℝ V (emb (y 0, y 1))).comp projXY)
            (emb (y 0, y 1)) := by
          have hD := hDe''.comp (emb (y 0, y 1)) projXY.hasFDerivAt
          rw [hPe2] at hD
          simpa [Function.comp_def, hEqProj] using hD
        exact (hDy.unique hD2).trans (hDe.unique hD3).symm
      have hShiftV₁ : fderiv ℝ (V₁ ξ) y = fderiv ℝ (V₁ ξ) (emb (y 0, y 1)) :=
        hShift (V₁ ξ) (by funext w; simp [V₁, hProjXY, projXY])
          hV₁y (hV₁_slice (ξ, emb (y 0, y 1)) ⟨hξpos, trivial⟩)
      have hShiftV₂ : fderiv ℝ (V₂ ξ) y = fderiv ℝ (V₂ ξ) (emb (y 0, y 1)) :=
        hShift (V₂ ξ) (by funext w; simp [V₂, hProjXY, projXY])
          hV₂y (hV₂_slice (ξ, emb (y 0, y 1)) ⟨hξpos, trivial⟩)
      have hV₁_eq : V₁ ξ y = V₁ ξ (emb (y 0, y 1)) := by simp [V₁, hProjXY, emb]
      have hV₂_eq : V₂ ξ y = V₂ ξ (emb (y 0, y 1)) := by simp [V₂, hProjXY, emb]
      have hb2 : (basisVec j) 2 = if j = 2 then (1 : ℝ) else 0 := by
        fin_cases j <;> simp [basisVec]
      have hProjEval (k : Fin 3) (v : Cartesian) : (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := rfl
      simp only [evji, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        smul_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        hProjEval, smul_eq_mul, hShiftV₁, hShiftV₂, hV₁_eq, hV₂_eq, hb2, c₁, c₂]
      by_cases hj : j = 2
      · simp only [hj, ↓reduceIte]; ring
      · simp only [hj, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
    rw [hIntegrand]
    exact hCjiBd (y 0, y 1) (mem_box_of_mem_cylinderClosure hy) (y 2)
  choose Cji hCji0 hCjiBd using hEntry
  refine ⟨∑ j : Fin 3, ∑ i : Fin 3, Cji j i,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hCji0 j i, fun y hy => ?_⟩
  refine (norm_tensor_le_sum_abs _).trans ?_
  calc
    ∑ j : Fin 3, ∑ i : Fin 3, |(fderiv ℝ (synthVel φ a b) y (basisVec j)) i|
        ≤ ∑ j : Fin 3, ∑ i : Fin 3, Cji j i / (1 + |y 2|) ^ 3 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hCjiBd j i y hy
    _ = (∑ j : Fin 3, ∑ i : Fin 3, Cji j i) / (1 + |y 2|) ^ 3 := by
          simp_rw [← Finset.sum_div]

private lemma synthStress_decay (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ cylinderClosure, ‖synthStress φ a b y‖ ≤ C / (1 + |y 2|) ^ 3 := by
  obtain ⟨Cp, hCp, hBdP⟩ := synthPress_decay φ ha hab hSupp
  obtain ⟨Cd, hCd, hBdD⟩ := fderiv_synthVel_decay φ ha hab hSupp
  refine ⟨Cp + 2 * Cd, by positivity, fun y hy => ?_⟩
  have hStressNorm : ‖synthStress φ a b y‖ ≤ |synthPress φ a b y| + 2 * ‖fderiv ℝ (synthVel φ a b) y‖ := by
    unfold synthStress stress
    rw [mul_one]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖(-synthPress φ a b y) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ |synthPress φ a b y| := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    have hStr : ‖(2 : ℝ) • strain (fderiv ℝ (synthVel φ a b) y)‖ ≤
        2 * ‖fderiv ℝ (synthVel φ a b) y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      gcongr
      unfold strain
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc
        (1 / 2 : ℝ) * ‖fderiv ℝ (synthVel φ a b) y + ContinuousLinearMap.adjoint (fderiv ℝ (synthVel φ a b) y)‖
            ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (synthVel φ a b) y‖ + ‖ContinuousLinearMap.adjoint (fderiv ℝ (synthVel φ a b) y)‖) := by
              gcongr
              exact norm_add_le _ _
        _ = ‖fderiv ℝ (synthVel φ a b) y‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]; ring
    exact add_le_add hId hStr
  refine hStressNorm.trans ?_
  calc
    |synthPress φ a b y| + 2 * ‖fderiv ℝ (synthVel φ a b) y‖
        ≤ Cp / (1 + |y 2|) ^ 3 + 2 * (Cd / (1 + |y 2|) ^ 3) := by
          gcongr
          · exact hBdP y hy
          · exact hBdD y hy
    _ = (Cp + 2 * Cd) / (1 + |y 2|) ^ 3 := by ring

/-! ### Subsection 2B.5: Betti reciprocity and positive-frequency wall identity -/

private lemma inner_basisVec_right (v : Cartesian) (i : Fin 3) :
    ⟪v, basisVec i⟫ = v i := by
  simp [basisVec, PiLp.inner_apply]

private lemma inner_basisVec_left (v : Cartesian) (i : Fin 3) :
    ⟪basisVec i, v⟫ = v i := by
  rw [real_inner_comm, inner_basisVec_right]

private lemma frobeniusPairing_comm (S T : Tensor) :
    frobeniusPairing S T = frobeniusPairing T S := by
  unfold frobeniusPairing
  refine Finset.sum_congr rfl fun j _ => ?_
  exact real_inner_comm _ _

private lemma frobeniusPairing_adjoint_left (A B : Tensor) :
    frobeniusPairing (ContinuousLinearMap.adjoint A) B =
      frobeniusPairing A (ContinuousLinearMap.adjoint B) := by
  have hExpand (S T : Tensor) :
      frobeniusPairing S T = ∑ j : Fin 3, ∑ i : Fin 3,
        (S (EuclideanSpace.single j 1)) i * (T (EuclideanSpace.single j 1)) i := by
    change ∑ j : Fin 3, ⟪S (EuclideanSpace.single j 1), T (EuclideanSpace.single j 1)⟫ = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [PiLp.inner_apply, mul_comm]
  rw [hExpand, hExpand]
  calc
    ∑ j : Fin 3, ∑ i : Fin 3,
        (ContinuousLinearMap.adjoint A (EuclideanSpace.single j 1)) i *
          (B (EuclideanSpace.single j 1)) i
        = ∑ j : Fin 3, ∑ i : Fin 3,
            (A (EuclideanSpace.single i 1)) j *
              (ContinuousLinearMap.adjoint B (EuclideanSpace.single i 1)) j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hA : (ContinuousLinearMap.adjoint A (EuclideanSpace.single j 1)) i =
              (A (EuclideanSpace.single i 1)) j := by
            rw [← inner_basisVec_right _ i, basisVec, ContinuousLinearMap.adjoint_inner_left]
            exact inner_basisVec_left _ j
          have hB : (B (EuclideanSpace.single j 1)) i =
              (ContinuousLinearMap.adjoint B (EuclideanSpace.single i 1)) j := by
            rw [← inner_basisVec_right _ i, basisVec, ← ContinuousLinearMap.adjoint_inner_right]
            exact inner_basisVec_left _ j
          rw [hA, hB]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (A (EuclideanSpace.single i 1)) j *
            (ContinuousLinearMap.adjoint B (EuclideanSpace.single i 1)) j := Finset.sum_comm

private lemma frobeniusPairing_add_left' (S₁ S₂ T : Tensor) :
    frobeniusPairing (S₁ + S₂) T = frobeniusPairing S₁ T + frobeniusPairing S₂ T := by
  unfold frobeniusPairing
  simp only [add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma frobeniusPairing_sub_left' (S₁ S₂ T : Tensor) :
    frobeniusPairing (S₁ - S₂) T = frobeniusPairing S₁ T - frobeniusPairing S₂ T := by
  unfold frobeniusPairing
  simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma frobeniusPairing_smul_left' (c : ℝ) (S T : Tensor) :
    frobeniusPairing (c • S) T = c * frobeniusPairing S T := by
  unfold frobeniusPairing
  simp only [smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma frobeniusPairing_id_left' (T : Tensor) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) T = divergenceOf T := by
  change ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single j 1)⟫ =
    divergenceOf T
  unfold divergenceOf
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [basisVec] using inner_basisVec_left (T (EuclideanSpace.single j 1)) j

private lemma abs_frobeniusPairing_le' (S A : Tensor) :
    |frobeniusPairing S A| ≤ 3 * ‖S‖ * ‖A‖ := by
  change |∑ j : Fin 3, ⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hTerm (j : Fin 3) :
      |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫| ≤ ‖S‖ * ‖A‖ := by
    have hUnit : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by
      simp [PiLp.norm_single]
    calc
      |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫| ≤
          ‖S (EuclideanSpace.single j 1)‖ * ‖A (EuclideanSpace.single j 1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * 1) * (‖A‖ * 1) := by
          gcongr
          · exact (S.le_opNorm _).trans_eq (by rw [hUnit])
          · exact (A.le_opNorm _).trans_eq (by rw [hUnit])
      _ = ‖S‖ * ‖A‖ := by ring
  calc
    (∑ j : Fin 3, |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫|) ≤
        ∑ _j : Fin 3, ‖S‖ * ‖A‖ := Finset.sum_le_sum fun j _ => hTerm j
    _ = 3 * ‖S‖ * ‖A‖ := by simp [mul_assoc]

private lemma frobeniusPairing_stress_eq (η p : ℝ) (A B : Tensor) :
    frobeniusPairing (stress η p A) B =
      2 * η * frobeniusPairing (strain A) B - p * divergenceOf B := by
  rw [stress, frobeniusPairing_add_left', frobeniusPairing_smul_left',
    frobeniusPairing_smul_left', frobeniusPairing_id_left']
  ring

private lemma frobeniusPairing_strain_comm (A B : Tensor) :
    frobeniusPairing (strain A) B = frobeniusPairing (strain B) A := by
  unfold strain
  rw [frobeniusPairing_smul_left', frobeniusPairing_add_left', frobeniusPairing_adjoint_left,
    frobeniusPairing_smul_left', frobeniusPairing_add_left', frobeniusPairing_comm A B,
    frobeniusPairing_comm (ContinuousLinearMap.adjoint B) A, add_comm]

private lemma frobeniusPairing_stress_comm {p₁ p₂ : ℝ} {A₁ A₂ : Tensor}
    (h₁ : divergenceOf A₁ = 0) (h₂ : divergenceOf A₂ = 0) :
    frobeniusPairing (stress 1 p₁ A₁) A₂ = frobeniusPairing (stress 1 p₂ A₂) A₁ := by
  rw [frobeniusPairing_stress_eq, frobeniusPairing_stress_eq, h₁, h₂, mul_zero, mul_zero,
    sub_zero, sub_zero, frobeniusPairing_strain_comm]

private lemma mem_graphTube_unitCylH_iff (x : Cartesian) :
    x ∈ graphTube unitCylH ↔ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 := by
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2) ↔ _
  simp [unitCylH]

private lemma convex_graphTube_unitCylH : Convex ℝ (graphTube unitCylH) := by
  intro x hx y hy a b ha hb hab
  rw [mem_graphTube_unitCylH_iff] at hx hy ⊢
  have hEq : (WithLp.toLp 2 ![(a • x + b • y) 0, (a • x + b • y) 1] : Transverse) =
      a • (WithLp.toLp 2 ![x 0, x 1] : Transverse) +
        b • (WithLp.toLp 2 ![y 0, y 1] : Transverse) := by
    ext i
    fin_cases i <;> simp
  rw [hEq]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < a * 1 :=
      mul_lt_mul_of_pos_left hx haPos
    have h2 : b * ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ b * 1 :=
      mul_le_mul_of_nonneg_left hy.le hb
    linarith

private lemma zero_mem_graphTube_unitCylH : (0 : Cartesian) ∈ graphTube unitCylH := by
  rw [mem_graphTube_unitCylH_iff]
  have hZero : (WithLp.toLp 2 ![(0 : Cartesian) 0, (0 : Cartesian) 1] : Transverse) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hZero, norm_zero]
  exact zero_lt_one

private lemma norm_le_one_add_abs_of_mem_graphTube {x : Cartesian} (hx : x ∈ graphTube unitCylH) :
    ‖x‖ ≤ 1 + |x 2| := by
  rw [mem_graphTube_unitCylH_iff] at hx
  have hSq : ‖x‖ ^ 2 ≤ (1 + |x 2|) ^ 2 := by
    have hTrans : x 0 ^ 2 + x 1 ^ 2 < 1 := by
      have hN : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 < 1 ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]) hx
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hN
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (x 2), sq_abs (x 2)]
  have hAbs : |‖x‖| ≤ |1 + (|x 2|)| := sq_le_sq.mp hSq
  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (by positivity)] at hAbs

private lemma linVel_linear_growth {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ cylinderClosure, ‖L.linVel y x‖ ≤ C * (1 + |x 2|) := by
  let C : ℝ := ‖L.linVel y 0‖ + ‖L.linGrad y‖
  have hC : 0 ≤ C := by positivity
  have hTube : ∀ x ∈ graphTube unitCylH, ‖L.linVel y x‖ ≤ C * (1 + |x 2|) := by
    intro x hx
    have hDiff : ∀ w ∈ graphTube unitCylH, DifferentiableAt ℝ (L.linVel y) w := fun w hw =>
      (L.vel_hasFDerivAt y w hw).differentiableAt
    have hDerivBd : ∀ w ∈ graphTube unitCylH, ‖fderiv ℝ (L.linVel y) w‖ ≤ ‖L.linGrad y‖ := by
      intro w hw
      rw [(L.vel_hasFDerivAt y w hw).fderiv,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hw)]
      exact (L.linGrad y).norm_apply_le ⟨w, subset_cylinderClosure_of_mem_tube hw⟩
    have hMV := convex_graphTube_unitCylH.norm_image_sub_le_of_norm_fderiv_le hDiff hDerivBd
      zero_mem_graphTube_unitCylH hx
    rw [sub_zero] at hMV
    have hX := norm_le_one_add_abs_of_mem_graphTube hx
    calc
      ‖L.linVel y x‖ = ‖(L.linVel y x - L.linVel y 0) + L.linVel y 0‖ := by abel_nf
      _ ≤ ‖L.linVel y x - L.linVel y 0‖ + ‖L.linVel y 0‖ := norm_add_le _ _
      _ ≤ ‖L.linGrad y‖ * ‖x‖ + ‖L.linVel y 0‖ := by gcongr
      _ ≤ ‖L.linGrad y‖ * (1 + |x 2|) + ‖L.linVel y 0‖ * (1 + |x 2|) := by
          gcongr
          exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg (x 2)])
      _ = C * (1 + |x 2|) := by simp only [C]; ring
  refine ⟨C, hC, fun x hx => ?_⟩
  let seq : ℕ → Cartesian := fun k =>
    WithLp.toLp 2 ![(1 - 1 / ((k : ℝ) + 2)) * x 0, (1 - 1 / ((k : ℝ) + 2)) * x 1, x 2]
  have hMem (k : ℕ) : seq k ∈ graphTube unitCylH := by
    rw [mem_graphTube_unitCylH_iff]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      linarith [show 1 / ((k : ℝ) + 2) < 1 by rw [div_lt_one hk]; linarith]
    have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have ht : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
        (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
      ext i; fin_cases i <;> simp [seq]
    rw [ht, norm_smul, Real.norm_of_nonneg hc0.le]
    rw [Prop01CylinderHolder.mem_cylinderClosure_iff] at hx
    have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 := by
      simpa [unitCylH] using hx
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]
  have hTend : Tendsto seq atTop (𝓝 x) := by
    have hCoeff : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have hBase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hSub : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        refine (hBase.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
        dsimp [Function.comp_def]
        push_cast
        ring
      simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hSub
    have hPi : Tendsto (fun k : ℕ => ![(1 - 1 / ((k : ℝ) + 2)) * x 0,
        (1 - 1 / ((k : ℝ) + 2)) * x 1, x 2]) atTop (𝓝 ![x 0, x 1, x 2]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa using hCoeff.mul tendsto_const_nhds
      · simpa using hCoeff.mul tendsto_const_nhds
      · exact tendsto_const_nhds
    have hX : WithLp.toLp 2 ![x 0, x 1, x 2] = x := by
      ext i; fin_cases i <;> rfl
    have hComp := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp hPi)
    simpa only [Function.comp_def, seq, hX] using hComp
  have hTendWithin : Tendsto seq atTop (𝓝[cylinderClosure] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTend
      (Eventually.of_forall fun k => subset_cylinderClosure_of_mem_tube (hMem k))
  have hVelTend : Tendsto (fun k => ‖L.linVel y (seq k)‖) atTop (𝓝 ‖L.linVel y x‖) :=
    ((L.vel_continuousOn y x hx).tendsto.comp hTendWithin).norm
  exact le_of_tendsto hVelTend (Eventually.of_forall fun k => by
    simpa [seq] using hTube (seq k) (hMem k))

private lemma memLp_inv_cube_graphTube :
    MemLp (fun x : Cartesian => (1 + |x 2|)⁻¹ ^ 3) 2 (volume.restrict (graphTube unitCylH)) := by
  let g : Cartesian → ℝ := fun x => (1 + |x 2|)⁻¹ ^ 3
  have hgMeas : Measurable g := by
    refine Measurable.pow_const (Measurable.inv ?_) 3
    exact measurable_const.add
      (continuous_abs.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)
  refine ⟨hgMeas.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hcUnit : ContDiff ℝ 1 unitCylH := contDiff_const
  have hMP := Lemma03WallPolar.measurePreserving_radialLift hcUnit (fun _ => zero_lt_one)
    MeasurableSet.univ
  have hVolCut : Lemma03WallPolar.volumeCut unitCylH univ = graphTube unitCylH := by
    ext x
    simp only [Lemma03WallPolar.volumeCut, rampSlab, mem_univ, true_and]
    rfl
  have hMeasPow : Measurable (fun x => ‖g x‖ₑ ^ (2 : ℝ)) := by
    simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact hgMeas.enorm.pow_const 2
  rw [← hVolCut, ← hMP.map_eq, lintegral_map hMeasPow hMP.measurable]
  let νBase := Lemma03WallPolar.radialBaseMeasure unitCylH univ
  let ν := νBase.prod Lemma03WallPolar.unitRadialMeasure
  have hUnitFin : Lemma03WallPolar.unitRadialMeasure univ < ⊤ := by
    rw [Lemma03WallPolar.unitRadialMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr =>
      ENNReal.ofReal_le_one.mpr hr.2) ?_
    simp
  have hRadialEq (p : Lemma03WallPolar.WallParameter) (s : ℝ) :
      ‖g (Lemma03WallPolar.radialLift unitCylH (p, s))‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (((1 + |p.2|)⁻¹ ^ 3) ^ 2) := by
    have hCoord : (Lemma03WallPolar.radialLift unitCylH (p, s)) 2 = p.2 := by
      simp [Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam]
    dsimp only [g]
    rw [hCoord, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  have hBaseEq : νBase =
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod volume := by
    have hDens : (fun p : Lemma03WallPolar.WallParameter => ENNReal.ofReal (unitCylH p.2 ^ 2)) = 1 := by
      ext p; simp [unitCylH]
    rw [show νBase = Lemma03WallPolar.radialBaseMeasure unitCylH univ from rfl,
      Lemma03WallPolar.radialBaseMeasure, hDens, withDensity_one,
      Lemma03WallPolar.wallParameterMeasure]
    simp [Measure.restrict_univ]
  have hIntegrandMeas : Measurable (fun q : Lemma03WallPolar.WallParameter × ℝ =>
      ‖g (Lemma03WallPolar.radialLift unitCylH q)‖ₑ ^ (2 : ℝ)) := by
    simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact (hgMeas.comp hMP.measurable).enorm.pow_const 2
  have hDensMeas : Measurable (fun z : ℝ => ENNReal.ofReal (((1 + |z|)⁻¹ ^ 3) ^ 2)) :=
    Measurable.ennreal_ofReal
      (((measurable_const.add (continuous_abs.measurable)).inv.pow_const 3).pow_const 2)
  have hDensProdMeas : Measurable (fun p : Lemma03WallPolar.WallParameter =>
      ENNReal.ofReal (((1 + |p.2|)⁻¹ ^ 3) ^ 2)) :=
    hDensMeas.comp measurable_snd
  calc
    (∫⁻ q : Lemma03WallPolar.WallParameter × ℝ,
        ‖g (Lemma03WallPolar.radialLift unitCylH q)‖ₑ ^ (2 : ℝ) ∂ν)
        = ∫⁻ p : Lemma03WallPolar.WallParameter,
            ∫⁻ _s : ℝ, ENNReal.ofReal (((1 + |p.2|)⁻¹ ^ 3) ^ 2)
              ∂Lemma03WallPolar.unitRadialMeasure ∂νBase := by
          rw [lintegral_prod _ hIntegrandMeas.aemeasurable]
          refine lintegral_congr fun p => lintegral_congr fun s => hRadialEq p s
    _ = (∫⁻ p : Lemma03WallPolar.WallParameter,
            ENNReal.ofReal (((1 + |p.2|)⁻¹ ^ 3) ^ 2) ∂νBase) *
          Lemma03WallPolar.unitRadialMeasure univ := by
          simp_rw [lintegral_const]
          exact lintegral_mul_const _ hDensProdMeas
    _ = ((ENNReal.ofReal (2 * Real.pi)) *
            ∫⁻ z : ℝ, ENNReal.ofReal (((1 + |z|)⁻¹ ^ 3) ^ 2)) *
          Lemma03WallPolar.unitRadialMeasure univ := by
          rw [hBaseEq, lintegral_prod _ hDensProdMeas.aemeasurable]
          simp_rw [lintegral_const, Measure.restrict_apply' measurableSet_Ioc,
            univ_inter, Real.volume_Ioc, sub_zero]
          rw [mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
    _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) hUnitFin
          have hLe : ∀ z : ℝ, ENNReal.ofReal (((1 + |z|)⁻¹ ^ 3) ^ 2) ≤
              ENNReal.ofReal ((1 + z ^ 2)⁻¹) := fun z => by
            apply ENNReal.ofReal_le_ofReal
            have h1 : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by
              nlinarith [abs_nonneg z, sq_abs z]
            have h2 : (1 + |z|) ^ 2 ≤ ((1 + |z|) ^ 3) ^ 2 := by
              have ha : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
              calc
                (1 + |z|) ^ 2 = (1 + |z|) ^ 2 * 1 := by ring
                _ ≤ (1 + |z|) ^ 2 * (1 + |z|) ^ 4 := by
                    gcongr; exact one_le_pow₀ ha
                _ = ((1 + |z|) ^ 3) ^ 2 := by ring
            have h3 : ((1 + |z|)⁻¹ ^ 3) ^ 2 = (((1 + |z|) ^ 3) ^ 2)⁻¹ := by
              rw [inv_pow, inv_pow]
            rw [h3]
            exact inv_anti₀ (by positivity) (h1.trans h2)
          have hFin' : (∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2)⁻¹)) < ⊤ := by
            have h1 := integrable_inv_one_add_sq.hasFiniteIntegral
            change (∫⁻ z : ℝ, ‖(1 + z ^ 2)⁻¹‖ₑ) < ⊤ at h1
            have hEq : (∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2)⁻¹)) =
                ∫⁻ z : ℝ, ‖(1 + z ^ 2)⁻¹‖ₑ := lintegral_congr fun z => by
              rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity)]
            rwa [hEq]
          exact lt_of_le_of_lt (lintegral_mono hLe) hFin'

private lemma axialCutoff_synthVel_isTubeTest (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (R : ℝ) :
    WindowSetting.IsTubeTest (fun x : Cartesian => axialCutoff R (x 2) • synthVel φ a b x) := by
  refine ⟨?_, R + 1, fun z hz => ?_⟩
  · have hCut : ContDiff ℝ ∞ (fun x : Cartesian => axialCutoff R (x 2)) :=
      (contDiff_axialCutoff R).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact (hCut.smul (contDiff_synthVel φ ha hab)).of_le (by simp)
  · dsimp only
    rw [axialCutoff_eq_zero hz, zero_smul]

private lemma weak_tubeTest_synthVel_rhs {σ M : ℝ} (_L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {N : ℕ} (hN : M + 1 ≤ (N : ℝ)) :
    (∫ z : ℝ, 2 * Real.pi * ∫ θ : Real.Angle,
      ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
        axialCutoff (N : ℝ) ((wallPoint unitCylH θ z) 2) • synthVel φ a b (wallPoint unitCylH θ z)⟫
        ∂angleHaar) =
      2 * Real.pi * ∫ z : ℝ,
        (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) := by
  have hIn : (fun z : ℝ => 2 * Real.pi * ∫ θ : Real.Angle,
      ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
        axialCutoff (N : ℝ) ((wallPoint unitCylH θ z) 2) • synthVel φ a b (wallPoint unitCylH θ z)⟫
        ∂angleHaar) =
      fun z : ℝ => 2 * Real.pi *
        (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) := by
    funext z
    by_cases hz : z ∈ Icc (-(M + 1)) (M + 1)
    · have hAbs : |z| ≤ (N : ℝ) := (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans hN
      have hCut : axialCutoff (N : ℝ) z = 1 := axialCutoff_eq_one hAbs
      have hθ (θ : Real.Angle) :
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
            axialCutoff (N : ℝ) ((wallPoint unitCylH θ z) 2) • synthVel φ a b (wallPoint unitCylH θ z)⟫ =
          y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
            y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2 := by
        induction θ using Real.Angle.induction_on with
        | _ t =>
          have hWall : wallPoint unitCylH (t : Real.Angle) z =
              rotateCartesian t (meridianPoint 1 z) := by
            ext i
            fin_cases i <;>
              simp [wallPoint, rotation_apply, rotateCartesian, meridianPoint, unitCylH,
                Real.Angle.cos_coe, Real.Angle.sin_coe]
          have hCyl : cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
              (rotateCartesian t (meridianPoint 1 z)) =
              rotateCartesian t (WithLp.toLp 2 ![y.2.2.1.onReal z, 0, y.2.2.2.val.onReal z]) := by
            ext i
            fin_cases i <;> simp [cylinderWallVector, rotateCartesian, meridianPoint] <;> ring
          have hZ2 : (rotateCartesian t (meridianPoint 1 z)) 2 = z := by
            simp [rotateCartesian, meridianPoint]
          have hV : axialCutoff (N : ℝ) ((rotateCartesian t (meridianPoint 1 z)) 2) •
              synthVel φ a b (rotateCartesian t (meridianPoint 1 z)) =
              rotateCartesian t (synthVel φ a b (meridianPoint 1 z)) := by
            rw [hZ2, hCut, one_smul]
            exact synthVel_rotate φ ha hab t (meridianPoint 1 z)
          rw [hWall, hCyl, hV]
          change ⟪rotationCLM t (WithLp.toLp 2 ![y.2.2.1.onReal z, 0, y.2.2.2.val.onReal z]),
            rotationCLM t (synthVel φ a b (meridianPoint 1 z))⟫ = _
          have hIso : ∀ a b : Cartesian, ⟪rotationCLM t a, rotationCLM t b⟫ = ⟪a, b⟫ := fun a b => by
            change ∑ i : Fin 3, (rotationCLM t b) i * (rotationCLM t a) i =
              ∑ i : Fin 3, b i * a i
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [rotationCLM_apply, rotateCartesian, PiLp.toLp_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
            calc
              (Real.cos t * b 0 - Real.sin t * b 1) * (Real.cos t * a 0 - Real.sin t * a 1) +
                  (Real.sin t * b 0 + Real.cos t * b 1) * (Real.sin t * a 0 + Real.cos t * a 1) +
                  b 2 * a 2
                  = (b 0 * a 0 + b 1 * a 1) * (Real.cos t ^ 2 + Real.sin t ^ 2) + b 2 * a 2 := by ring
              _ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hIso]
          simp [PiLp.inner_apply, Fin.sum_univ_three]
          ring
      simp_rw [hθ, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul]
    · have hθ (θ : Real.Angle) :
          cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z) = 0 := by
        rw [cylinderWallVector_wallPoint]
        simp [y.2.2.1.zero_of_not_mem hz, y.2.2.2.val.zero_of_not_mem hz]
      simp_rw [hθ, inner_zero_left, integral_zero, mul_zero]
      simp [y.2.2.1.zero_of_not_mem hz, y.2.2.2.val.zero_of_not_mem hz]
  rw [hIn, integral_const_mul]

private lemma fderiv_axialCutoff_synthVel (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (R : ℝ) (x : Cartesian) :
    fderiv ℝ (fun w : Cartesian => axialCutoff R (w 2) • synthVel φ a b w) x =
      axialCutoff R (x 2) • fderiv ℝ (synthVel φ a b) x +
        (deriv (axialCutoff R) (x 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (synthVel φ a b x)) := by
  have hCut : HasFDerivAt (fun w : Cartesian => axialCutoff R (w 2))
      (deriv (axialCutoff R) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    change HasFDerivAt ((fun t => axialCutoff R t) ∘ fun w : Cartesian => w 2) _ x
    exact ((contDiff_axialCutoff R).differentiable (by simp) (x 2)).hasDerivAt.comp_hasFDerivAt
      x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hV : HasFDerivAt (synthVel φ a b) (fderiv ℝ (synthVel φ a b) x) x :=
    ((contDiff_synthVel φ ha hab).differentiable (by simp) x).hasFDerivAt
  have hF : fderiv ℝ (fun w : Cartesian => axialCutoff R (w 2) • synthVel φ a b w) x =
      axialCutoff R (x 2) • fderiv ℝ (synthVel φ a b) x +
        (deriv (axialCutoff R) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
          (synthVel φ a b x) := (hCut.smul hV).fderiv
  rw [hF]
  ext v
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private lemma weak_tubeTest_synthVel_lhs_tendsto {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (hy1 : y.1 = 0) (hy2 : y.2.1 = 0)
    (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    Tendsto (fun N : ℕ => ∫ x in graphTube unitCylH,
        frobeniusPairing
          (stress 1 ((L.linPress y).toCartesian x) ((L.linGrad y).toCartesian x) +
            (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x)
          (fderiv ℝ (fun w : Cartesian => axialCutoff (N : ℝ) (w 2) • synthVel φ a b w) x))
      atTop
      (𝓝 (∫ x in graphTube unitCylH,
        frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x))) := by
  let ψ : ℕ → Cartesian → Cartesian := fun N x =>
    axialCutoff (N : ℝ) (x 2) • synthVel φ a b x
  let G := (L.linGrad y).toCartesian
  let P := (L.linPress y).toCartesian
  let μ := (volume : Measure Cartesian).restrict (graphTube unitCylH)
  have hSimp (N : ℕ) : (fun x => frobeniusPairing
      (stress 1 ((L.linPress y).toCartesian x) ((L.linGrad y).toCartesian x) +
        (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x)
      (fderiv ℝ (fun w : Cartesian => axialCutoff (N : ℝ) (w 2) • synthVel φ a b w) x)) =
      fun x => frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x) := by
    funext x
    by_cases hx : x ∈ cylinderClosure
    · have h0 : (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x = 0 := by
        rw [hy1, CylinderHolder.toCartesian_apply_mem _ hx]
        rfl
      rw [h0, add_zero]
    · have h0 : (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x = 0 := by
        rw [CylinderHolder.toCartesian_apply_notMem _ hx]
      rw [h0, add_zero]
  simp_rw [hSimp]
  obtain ⟨Cv, hCv, hBdV⟩ := synthVel_decay φ ha hab hSupp
  obtain ⟨Cd, hCd, hBdD⟩ := fderiv_synthVel_decay φ ha hab hSupp
  obtain ⟨Mc, hMc, hBdMc⟩ := abs_deriv_axialCutoff_le
  let Cdom : ℝ := Cd + Mc * Cv
  have hCdom : 0 ≤ Cdom := by positivity
  let bound : Cartesian → ℝ := fun x =>
    (6 * ‖strain (G x)‖ + 3 * |P x|) * (Cdom * ((1 + |x 2|)⁻¹ ^ 3))
  have hBoundInt : Integrable bound μ := by
    have hLeft : MemLp (fun x => 6 * ‖strain (G x)‖ + 3 * |P x|) 2 μ :=
      ((L.grad_strainL2 y).norm.const_mul 6).add ((L.press_L2 y).abs.const_mul 3)
    have hRight : MemLp (fun x => Cdom * ((1 + |x 2|)⁻¹ ^ 3)) 2 μ :=
      memLp_inv_cube_graphTube.const_mul Cdom
    exact (hLeft.integrable_mul hRight).congr (Eventually.of_forall fun _ => rfl)
  have hMeas (N : ℕ) : AEStronglyMeasurable
      (fun x => frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x)) μ := by
    have hEq (x : Cartesian) : frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x) =
        2 * (∑ j : Fin 3, ⟪strain (G x) (basisVec j), fderiv ℝ (ψ N) x (basisVec j)⟫) -
          P x * divergenceOf (fderiv ℝ (ψ N) x) := by
      rw [frobeniusPairing_stress_eq, mul_one]
      rfl
    simp_rw [hEq]
    have hD : Continuous (fun x => fderiv ℝ (ψ N) x) :=
      ((axialCutoff_synthVel_isTubeTest φ ha hab (N : ℝ)).1.continuous_fderiv one_ne_zero)
    have hSum : AEStronglyMeasurable
        (fun x => ∑ j : Fin 3, ⟪strain (G x) (basisVec j), fderiv ℝ (ψ N) x (basisVec j)⟫) μ := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have h1 : AEStronglyMeasurable (fun x => strain (G x) (basisVec j)) μ :=
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp_aestronglyMeasurable
          (L.grad_strainL2 y).aestronglyMeasurable
      have h2 : Continuous (fun x => fderiv ℝ (ψ N) x (basisVec j)) :=
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hD
      exact h1.inner h2.aestronglyMeasurable
    have hDiv : Continuous (fun x => divergenceOf (fderiv ℝ (ψ N) x)) := by
      unfold divergenceOf
      exact continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp hD)
    exact (hSum.const_mul 2).sub ((L.press_L2 y).aestronglyMeasurable.mul hDiv.aestronglyMeasurable)
  have hDom (N : ℕ) : ∀ᵐ x ∂μ,
      ‖frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x)‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
    have hxC := subset_cylinderClosure_of_mem_tube hx
    have hDiffN : ‖fderiv ℝ (ψ N) x‖ ≤ Cdom * ((1 + |x 2|)⁻¹ ^ 3) := by
      rw [fderiv_axialCutoff_synthVel φ ha hab (N : ℝ) x]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖axialCutoff (N : ℝ) (x 2) • fderiv ℝ (synthVel φ a b) x‖ ≤
          Cd * ((1 + |x 2|)⁻¹ ^ 3) := by
        rw [norm_smul, Real.norm_of_nonneg (axialCutoff_nonneg _ _)]
        calc
          axialCutoff (N : ℝ) (x 2) * ‖fderiv ℝ (synthVel φ a b) x‖
              ≤ 1 * (Cd / (1 + |x 2|) ^ 3) := mul_le_mul (axialCutoff_le_one _ _)
                (hBdD x hxC) (norm_nonneg _) zero_le_one
          _ = Cd * ((1 + |x 2|)⁻¹ ^ 3) := by rw [one_mul, div_eq_mul_inv, inv_pow]
      have h2 : ‖(deriv (axialCutoff (N : ℝ)) (x 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (synthVel φ a b x))‖ ≤
          Mc * Cv * ((1 + |x 2|)⁻¹ ^ 3) := by
        rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
        have hP2 : ‖EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa [one_mul] using PiLp.norm_apply_le v (2 : Fin 3)
        calc
          |deriv (axialCutoff (N : ℝ)) (x 2)| *
              (‖EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)‖ * ‖synthVel φ a b x‖)
              ≤ Mc * (1 * (Cv / (1 + |x 2|) ^ 3)) := by
                gcongr
                · exact hBdMc (N : ℝ) (x 2)
                · exact hBdV x hxC
          _ = Mc * Cv * ((1 + |x 2|)⁻¹ ^ 3) := by rw [one_mul, div_eq_mul_inv, inv_pow]; ring
      calc
        ‖axialCutoff (N : ℝ) (x 2) • fderiv ℝ (synthVel φ a b) x‖ +
            ‖(deriv (axialCutoff (N : ℝ)) (x 2)) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (synthVel φ a b x))‖
            ≤ Cd * ((1 + |x 2|)⁻¹ ^ 3) + Mc * Cv * ((1 + |x 2|)⁻¹ ^ 3) := add_le_add h1 h2
        _ = Cdom * ((1 + |x 2|)⁻¹ ^ 3) := by simp only [Cdom]; ring
    have hPairBd : ‖frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x)‖ ≤
        (6 * ‖strain (G x)‖ + 3 * |P x|) * ‖fderiv ℝ (ψ N) x‖ := by
      rw [Real.norm_eq_abs, frobeniusPairing_stress_eq, mul_one]
      calc
        |2 * frobeniusPairing (strain (G x)) (fderiv ℝ (ψ N) x) -
            P x * divergenceOf (fderiv ℝ (ψ N) x)|
            ≤ |2 * frobeniusPairing (strain (G x)) (fderiv ℝ (ψ N) x)| +
                |P x * divergenceOf (fderiv ℝ (ψ N) x)| := abs_sub _ _
        _ ≤ 2 * (3 * ‖strain (G x)‖ * ‖fderiv ℝ (ψ N) x‖) +
              |P x| * (3 * ‖fderiv ℝ (ψ N) x‖) := by
            rw [abs_mul, abs_of_pos two_pos, abs_mul]
            gcongr
            · exact abs_frobeniusPairing_le' _ _
            · rw [← frobeniusPairing_id_left']
              simpa using abs_frobeniusPairing_le' (ContinuousLinearMap.id ℝ Cartesian)
                (fderiv ℝ (ψ N) x)
        _ = (6 * ‖strain (G x)‖ + 3 * |P x|) * ‖fderiv ℝ (ψ N) x‖ := by ring
    exact hPairBd.trans (mul_le_mul_of_nonneg_left hDiffN (by positivity))
  have hAE_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
      frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (ψ N) x)) atTop
      (𝓝 (frobeniusPairing (synthStress φ a b x) (G x))) := by
    filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
    have hLimEq : frobeniusPairing (stress 1 (P x) (G x)) (fderiv ℝ (synthVel φ a b) x) =
        frobeniusPairing (synthStress φ a b x) (G x) := by
      have hDivG : divergenceOf (G x) = 0 := by
        rw [L.grad_div y x hx, hy2]
        exact CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)
      exact frobeniusPairing_stress_comm hDivG (divergenceOf_fderiv_synthVel φ ha hab x)
    rw [← hLimEq]
    have hCutTend : Tendsto (fun N : ℕ => axialCutoff (N : ℝ) (x 2)) atTop (𝓝 1) :=
      (axialCutoff_tendsto (x 2)).comp tendsto_natCast_atTop_atTop
    have hDerivTend : Tendsto (fun N : ℕ => deriv (axialCutoff (N : ℝ)) (x 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil |x 2|)] with N hN
      have hLt : |x 2| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil |x 2|) (by exact_mod_cast hN)
      exact (deriv_axialCutoff_eq_zero_of_lt hLt).symm
    have hFD_tend : Tendsto (fun N : ℕ => fderiv ℝ (ψ N) x) atTop (𝓝 (fderiv ℝ (synthVel φ a b) x)) := by
      change Tendsto (fun N : ℕ =>
          fderiv ℝ (fun w : Cartesian => axialCutoff (N : ℝ) (w 2) • synthVel φ a b w) x)
        atTop (𝓝 (fderiv ℝ (synthVel φ a b) x))
      simp_rw [fderiv_axialCutoff_synthVel φ ha hab _ x]
      have hT1 : Tendsto (fun N : ℕ => axialCutoff (N : ℝ) (x 2) • fderiv ℝ (synthVel φ a b) x)
          atTop (𝓝 ((1 : ℝ) • fderiv ℝ (synthVel φ a b) x)) :=
        hCutTend.smul tendsto_const_nhds
      have hT2 : Tendsto (fun N : ℕ => (deriv (axialCutoff (N : ℝ)) (x 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (synthVel φ a b x))) atTop (𝓝 0) := by
        rw [← zero_smul ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (synthVel φ a b x))]
        exact hDerivTend.smul tendsto_const_nhds
      simpa using hT1.add hT2
    have hPairCont : Continuous (fun B : Tensor => frobeniusPairing (stress 1 (P x) (G x)) B) := by
      unfold frobeniusPairing
      exact continuous_finsetSum _ fun j _ => continuous_const.inner
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous)
    exact (hPairCont.tendsto _).comp hFD_tend
  exact tendsto_integral_of_dominated_convergence bound hMeas hBoundInt hDom hAE_lim

private lemma weak_tubeTest_synthVel_limit {σ M : ℝ} (_hM : 1 ≤ M) (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (hy1 : y.1 = 0) (hy2 : y.2.1 = 0)
    (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    (∫ x in graphTube unitCylH,
      frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x)) =
      2 * Real.pi * ∫ z : ℝ,
        (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) := by
  let ψ : ℕ → Cartesian → Cartesian := fun N x =>
    axialCutoff (N : ℝ) (x 2) • synthVel φ a b x
  have hLHS_tend := weak_tubeTest_synthVel_lhs_tendsto L y hy1 hy2 φ ha hab hSupp
  let N₀ : ℕ := Nat.ceil (M + 1)
  have hN₀ : M + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hConstTend : Tendsto (fun _ : ℕ => 2 * Real.pi * ∫ z : ℝ,
      (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
        y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2)) atTop
      (𝓝 (2 * Real.pi * ∫ z : ℝ,
        (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2))) := tendsto_const_nhds
  have hEqEv : (fun N : ℕ => ∫ x in graphTube unitCylH,
      frobeniusPairing (stress 1 ((L.linPress y).toCartesian x) ((L.linGrad y).toCartesian x) +
        (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x)
        (fderiv ℝ (ψ N) x)) =ᶠ[atTop]
      fun _ : ℕ => 2 * Real.pi * ∫ z : ℝ,
        (y.2.2.1.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          y.2.2.2.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hMN : M + 1 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
    rw [L.weak_tubeTest y (ψ N) (axialCutoff_synthVel_isTubeTest φ ha hab (N : ℝ)),
      weak_tubeTest_synthVel_rhs L y φ ha hab hMN]
  exact tendsto_nhds_unique (hLHS_tend.congr' hEqEv) hConstTend

private lemma integrable_inv_sq_graphTube :
    Integrable (fun x : Cartesian => (1 + |x 2|)⁻¹ ^ 2) (volume.restrict (graphTube unitCylH)) := by
  let g : Cartesian → ℝ := fun x => (1 + |x 2|)⁻¹ ^ 2
  have hgMeas : Measurable g :=
    (measurable_const.add
      (continuous_abs.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)).inv.pow_const 2
  refine ⟨hgMeas.aestronglyMeasurable, ?_⟩
  change (∫⁻ x : Cartesian, ‖g x‖ₑ ∂volume.restrict (graphTube unitCylH)) < ⊤
  have hcUnit : ContDiff ℝ 1 unitCylH := contDiff_const
  have hMP := Lemma03WallPolar.measurePreserving_radialLift hcUnit (fun _ => zero_lt_one)
    MeasurableSet.univ
  have hVolCut : Lemma03WallPolar.volumeCut unitCylH univ = graphTube unitCylH := by
    ext x
    simp only [Lemma03WallPolar.volumeCut, rampSlab, mem_univ, true_and]
    rfl
  rw [← hVolCut, ← hMP.map_eq, lintegral_map hgMeas.enorm hMP.measurable]
  let νBase := Lemma03WallPolar.radialBaseMeasure unitCylH univ
  let ν := νBase.prod Lemma03WallPolar.unitRadialMeasure
  have hUnitFin : Lemma03WallPolar.unitRadialMeasure univ < ⊤ := by
    rw [Lemma03WallPolar.unitRadialMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr =>
      ENNReal.ofReal_le_one.mpr hr.2) ?_
    simp
  have hRadialEq (p : Lemma03WallPolar.WallParameter) (s : ℝ) :
      ‖g (Lemma03WallPolar.radialLift unitCylH (p, s))‖ₑ =
        ENNReal.ofReal ((1 + |p.2|)⁻¹ ^ 2) := by
    have hCoord : (Lemma03WallPolar.radialLift unitCylH (p, s)) 2 = p.2 := by
      simp [Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam]
    dsimp only [g]
    rw [hCoord, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hBaseEq : νBase =
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod volume := by
    have hDens : (fun p : Lemma03WallPolar.WallParameter => ENNReal.ofReal (unitCylH p.2 ^ 2)) = 1 := by
      ext p; simp [unitCylH]
    rw [show νBase = Lemma03WallPolar.radialBaseMeasure unitCylH univ from rfl,
      Lemma03WallPolar.radialBaseMeasure, hDens, withDensity_one,
      Lemma03WallPolar.wallParameterMeasure]
    simp [Measure.restrict_univ]
  have hDensMeas : Measurable (fun z : ℝ => ENNReal.ofReal ((1 + |z|)⁻¹ ^ 2)) :=
    Measurable.ennreal_ofReal ((measurable_const.add continuous_abs.measurable).inv.pow_const 2)
  have hDensProdMeas : Measurable (fun p : Lemma03WallPolar.WallParameter =>
      ENNReal.ofReal ((1 + |p.2|)⁻¹ ^ 2)) :=
    hDensMeas.comp measurable_snd
  calc
    (∫⁻ q : Lemma03WallPolar.WallParameter × ℝ,
        ‖g (Lemma03WallPolar.radialLift unitCylH q)‖ₑ ∂ν)
        = ∫⁻ p : Lemma03WallPolar.WallParameter,
            ∫⁻ _s : ℝ, ENNReal.ofReal ((1 + |p.2|)⁻¹ ^ 2)
              ∂Lemma03WallPolar.unitRadialMeasure ∂νBase := by
          have hEqL : (∫⁻ q : Lemma03WallPolar.WallParameter × ℝ,
              ‖g (Lemma03WallPolar.radialLift unitCylH q)‖ₑ ∂ν) =
              ∫⁻ q : Lemma03WallPolar.WallParameter × ℝ,
                ‖(g ∘ Lemma03WallPolar.radialLift unitCylH) q‖ₑ
                  ∂(νBase.prod Lemma03WallPolar.unitRadialMeasure) := rfl
          rw [hEqL, lintegral_prod _ (hgMeas.comp hMP.measurable).enorm.aemeasurable]
          refine lintegral_congr fun p => lintegral_congr fun s => hRadialEq p s
    _ = (∫⁻ p : Lemma03WallPolar.WallParameter,
            ENNReal.ofReal ((1 + |p.2|)⁻¹ ^ 2) ∂νBase) *
          Lemma03WallPolar.unitRadialMeasure univ := by
          simp_rw [lintegral_const]
          exact lintegral_mul_const _ hDensProdMeas
    _ = ((ENNReal.ofReal (2 * Real.pi)) *
            ∫⁻ z : ℝ, ENNReal.ofReal ((1 + |z|)⁻¹ ^ 2)) *
          Lemma03WallPolar.unitRadialMeasure univ := by
          rw [hBaseEq, lintegral_prod _ hDensProdMeas.aemeasurable]
          simp_rw [lintegral_const, Measure.restrict_apply' measurableSet_Ioc,
            univ_inter, Real.volume_Ioc, sub_zero]
          rw [mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
    _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) hUnitFin
          have hLe : ∀ z : ℝ, ENNReal.ofReal ((1 + |z|)⁻¹ ^ 2) ≤
              ENNReal.ofReal ((1 + z ^ 2)⁻¹) := fun z => by
            apply ENNReal.ofReal_le_ofReal
            have h1 : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
            rw [inv_pow]
            exact inv_anti₀ (by positivity) h1
          have hFin := integrable_inv_one_add_sq.hasFiniteIntegral
          change (∫⁻ z : ℝ, ‖(1 + z ^ 2)⁻¹‖ₑ) < ⊤ at hFin
          have hEq : (∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2)⁻¹)) =
              ∫⁻ z : ℝ, ‖(1 + z ^ 2)⁻¹‖ₑ := lintegral_congr fun z => by
            rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity)]
          exact lt_of_le_of_lt (lintegral_mono hLe) (hEq ▸ hFin)

private def cutoffBox (R : ℝ) (n : ℕ) : Set Cartesian :=
  Metric.closedBall (0 : Cartesian) (R + 2) ∩
    {x : Cartesian | rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3)} ∩
    {x : Cartesian | |x 2| ≤ R + 1}

private lemma isCompact_cutoffBox (R : ℝ) (n : ℕ) : IsCompact (cutoffBox R n) := by
  have hC1 : IsClosed {x : Cartesian | rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3)} :=
    isClosed_le contDiff_rhoSq.continuous continuous_const
  have hC2 : IsClosed {x : Cartesian | |x 2| ≤ R + 1} :=
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      continuous_const
  exact ((isCompact_closedBall (0 : Cartesian) (R + 2)).inter_right hC1).inter_right hC2

private lemma cutoffBox_subset_graphTube (R : ℝ) (n : ℕ) :
    cutoffBox R n ⊆ graphTube unitCylH := by
  intro x hx
  rw [mem_graphTube_unitCylH_iff]
  have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 < 1 := by
    have hr : rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3) := hx.1.2
    have hlt : 1 - 1 / ((n : ℝ) + 3) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
    have hEq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = rhoSq x := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rhoSq]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]

private def axialRhoCutoff (R : ℝ) (n : ℕ) (x : Cartesian) : ℝ :=
  axialCutoff R (x 2) * rhoCutoff n (rhoSq x)

private lemma contDiff_axialRhoCutoff (R : ℝ) (n : ℕ) : ContDiff ℝ ∞ (axialRhoCutoff R n) := by
  unfold axialRhoCutoff
  exact ((contDiff_axialCutoff R).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).mul
    ((contDiff_rhoCutoff n).comp (contDiff_rhoSq.of_le (by simp)))

private lemma support_axialRhoCutoff_subset {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    Function.support (axialRhoCutoff R n) ⊆ cutoffBox R n := by
  intro x hx
  rw [Function.mem_support] at hx
  have hAx : axialCutoff R (x 2) ≠ 0 := fun h0 => hx (by simp [axialRhoCutoff, h0])
  have hRh : rhoCutoff n (rhoSq x) ≠ 0 := fun h0 => hx (by simp [axialRhoCutoff, h0])
  have hx2 : |x 2| ≤ R + 1 := by
    by_contra hgt
    exact hAx (axialCutoff_eq_zero (le_of_not_ge hgt))
  have hxRho : rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3) := by
    by_contra hgt
    exact hRh (rhoCutoff_eq_zero_of_le n (le_of_not_ge hgt))
  have hxRho1 : rhoSq x ≤ 1 := hxRho.trans (by
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) by positivity])
  have hxBall : x ∈ Metric.closedBall (0 : Cartesian) (R + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hSq : ‖x‖ ^ 2 ≤ (R + 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hz : x 2 ^ 2 ≤ (R + 1) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x 2), hx2]) hx2
      have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hxRho1
      nlinarith
    have hAbs : |‖x‖| ≤ |R + 2| := sq_le_sq.mp hSq
    rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (by linarith)] at hAbs
  exact ⟨⟨hxBall, hxRho⟩, hx2⟩

private lemma hasCompactSupport_axialRhoCutoff {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    HasCompactSupport (axialRhoCutoff R n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_cutoffBox R n)
    (support_axialRhoCutoff_subset hR n)

private lemma tsupport_axialRhoCutoff_subset {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    tsupport (axialRhoCutoff R n) ⊆ cutoffBox R n :=
  closure_minimal (support_axialRhoCutoff_subset hR n) (isCompact_cutoffBox R n).isClosed

private lemma fderiv_axialRhoCutoff (R : ℝ) (n : ℕ) (x : Cartesian) :
    (∑ j : Fin 3, fderiv ℝ (axialRhoCutoff R n) x (basisVec j) • basisVec j) =
      (rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2)) • basisVec 2 +
        (axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x))) •
          WithLp.toLp 2 ![x 0, x 1, 0] := by
  have hAx : HasFDerivAt (fun w : Cartesian => axialCutoff R (w 2))
      (deriv (axialCutoff R) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    change HasFDerivAt ((fun t => axialCutoff R t) ∘ fun w : Cartesian => w 2) _ x
    exact ((contDiff_axialCutoff R).differentiable (by simp) (x 2)).hasDerivAt.comp_hasFDerivAt
      x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hRhoSq : HasFDerivAt rhoSq
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    unfold rhoSq
    have h0 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2)
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).pow 2)
    refine (h0.add h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [smul_eq_mul]
  have hRho : HasFDerivAt (fun w : Cartesian => rhoCutoff n (rhoSq w))
      (deriv (rhoCutoff n) (rhoSq x) •
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x :=
    ((contDiff_rhoCutoff n).differentiable (by simp) (rhoSq x)).hasDerivAt.comp_hasFDerivAt
      x hRhoSq
  have hProd : fderiv ℝ (axialRhoCutoff R n) x =
      axialCutoff R (x 2) •
        (deriv (rhoCutoff n) (rhoSq x) •
          ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) +
      rhoCutoff n (rhoSq x) •
        (deriv (axialCutoff R) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) :=
    (hAx.mul hRho).fderiv
  rw [hProd, Fin.sum_univ_three]
  ext k
  have hb (j m : Fin 3) : (basisVec j) m = if j = m then (1 : ℝ) else 0 := by
    fin_cases j <;> fin_cases m <;> simp [basisVec]
  have hp (m j : Fin 3) : (EuclideanSpace.proj (𝕜 := ℝ) m) (basisVec j) =
      if j = m then (1 : ℝ) else 0 := hb j m
  fin_cases k <;>
    simp [add_apply, smul_apply, smul_eq_mul, hp, hb] <;> ring

private lemma integrable_of_compact_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} (hK : IsCompact K) (hKTube : K ⊆ graphTube unitCylH)
    {f : Cartesian → F} (hf : ContinuousOn f cylinderClosure)
    {g : Cartesian → ℝ} (hgCont : Continuous g) (hgSupp : tsupport g ⊆ K) :
    Integrable (fun x => g x • f x) (volume.restrict (graphTube unitCylH)) := by
  have hContOn : ContinuousOn (fun x => g x • f x) K :=
    hgCont.continuousOn.smul (hf.mono (hKTube.trans fun _ => subset_cylinderClosure_of_mem_tube))
  have hIntOn : IntegrableOn (fun x => g x • f x) K volume := hContOn.integrableOn_compact hK
  have hIntInd : Integrable (K.indicator (fun x => g x • f x)) volume :=
    hIntOn.integrable_indicator hK.measurableSet
  have hEq : (fun x => g x • f x) = K.indicator (fun x => g x • f x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hx0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (hgSupp hmem))
      simp [hx, hx0]
  rw [hEq]
  exact hIntInd.restrict

private lemma contDiff_synthStress (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ ∞ (synthStress φ a b) := by
  unfold synthStress stress
  have hP : ContDiff ℝ ∞ (synthPress φ a b) := contDiff_synthPress φ ha hab
  have hV : ContDiff ℝ ∞ (fderiv ℝ (synthVel φ a b)) :=
    (contDiff_synthVel φ ha hab).fderiv_right (by simp)
  have hAdj : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.adjoint (fderiv ℝ (synthVel φ a b) x)) :=
    (ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).toContinuousLinearMap.contDiff.comp hV
  have hSt : ContDiff ℝ ∞ (fun x => strain (fderiv ℝ (synthVel φ a b) x)) := by
    unfold strain
    exact (hV.add hAdj).const_smul (1 / 2 : ℝ)
  exact (hP.neg.smul contDiff_const).add (hSt.const_smul (2 * 1 : ℝ))

private lemma grad_weakDerivative_cutoff_term {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (j i : Fin 3) :
    (∫ x in graphTube unitCylH,
      (fderiv ℝ (axialRhoCutoff R n) x (basisVec j) * (synthStress φ a b x (basisVec j)) i) *
        (L.linVel y x) i) +
    (∫ x in graphTube unitCylH,
      (axialRhoCutoff R n x *
        (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
        (L.linVel y x) i) =
    -(∫ x in graphTube unitCylH,
      (axialRhoCutoff R n x * (synthStress φ a b x (basisVec j)) i) *
        ((L.linGrad y).toCartesian x (basisVec j)) i) := by
  let χ := axialRhoCutoff R n
  let K := cutoffBox R n
  have hK : IsCompact K := isCompact_cutoffBox R n
  have hKTube : K ⊆ graphTube unitCylH := cutoffBox_subset_graphTube R n
  have hChiCD : ContDiff ℝ ∞ χ := contDiff_axialRhoCutoff R n
  have hChiSupp : tsupport χ ⊆ K := tsupport_axialRhoCutoff_subset hR n
  have hS_CD : ContDiff ℝ ∞ (synthStress φ a b) := contDiff_synthStress φ ha hab
  let Sji : Cartesian → ℝ := fun w => (synthStress φ a b w (basisVec j)) i
  let η : Cartesian → ℝ := fun w => χ w * Sji w
  have hSjiCD : ContDiff ℝ ∞ Sji :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ Cartesian (basisVec j))).contDiff.comp hS_CD
  have hEtaCD : ContDiff ℝ ∞ η := hChiCD.mul hSjiCD
  have hEtaTSupp : tsupport η ⊆ K := (tsupport_mul_subset_left (f := χ) (g := Sji)).trans hChiSupp
  have hEtaSupp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport η).trans hEtaTSupp)
  have hWeak := L.grad_weakDerivative y (basisVec j) η (by simpa using hEtaCD) hEtaSupp
    (hEtaTSupp.trans hKTube)
  have hDerivEta (x : Cartesian) :
      fderiv ℝ η x (basisVec j) =
        fderiv ℝ χ x (basisVec j) * Sji x + χ x * fderiv ℝ Sji x (basisVec j) := by
    have h1 : HasFDerivAt χ (fderiv ℝ χ x) x := (hChiCD.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt Sji (fderiv ℝ Sji x) x := (hSjiCD.differentiable (by simp) x).hasFDerivAt
    have hProd := (h1.mul h2).fderiv
    change (fderiv ℝ (fun w => χ w * Sji w) x) (basisVec j) = _
    rw [show (fun w => χ w * Sji w) = χ * Sji from rfl, hProd]
    simp [smul_eq_mul, add_comm]
    ring
  have hFDerivSji (x : Cartesian) :
      fderiv ℝ Sji x (basisVec j) =
        (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i := by
    have hSv : HasFDerivAt (fun w => synthStress φ a b w (basisVec j))
        (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x) x :=
      ((((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).contDiff.comp hS_CD).differentiable
        (by simp) x)).hasFDerivAt
    have hProj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hSv
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘
      fun w => synthStress φ a b w (basisVec j)) x (basisVec j) = _
    rw [hProj.fderiv]
    rfl
  have hTSuppDeriv : tsupport (fun x => fderiv ℝ χ x (basisVec j)) ⊆ K := by
    refine (closure_mono (Function.support_subset_iff.mpr fun x hx => ?_)).trans
      ((tsupport_fderiv_subset ℝ).trans hChiSupp)
    intro h0
    exact hx (by simp [h0])
  have hInt1 : Integrable (fun x => (fderiv ℝ χ x (basisVec j) * Sji x) • L.linVel y x)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube (L.vel_continuousOn y) ?_ ?_
    · exact (((hChiCD.continuous_fderiv (by simp)).clm_apply continuous_const).mul hSjiCD.continuous)
    · exact (tsupport_mul_subset_left (f := fun x => fderiv ℝ χ x (basisVec j)) (g := Sji)).trans
        hTSuppDeriv
  have hInt2 : Integrable (fun x => (χ x * fderiv ℝ Sji x (basisVec j)) • L.linVel y x)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube (L.vel_continuousOn y) ?_ ?_
    · exact hChiCD.continuous.mul ((hSjiCD.continuous_fderiv (by simp)).clm_apply continuous_const)
    · exact (tsupport_mul_subset_left (f := χ) (g := fun x => fderiv ℝ Sji x (basisVec j))).trans
        hChiSupp
  have hInt3 : Integrable (fun x => η x • (L.linGrad y).toCartesian x (basisVec j))
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube ?_ hEtaCD.continuous hEtaTSupp
    exact ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp_continuousOn
      (CylinderHolder.continuousOn_toCartesian (L.linGrad y)))
  have hProjR := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hInt3
  have hLHS_eq : (∫ x in graphTube unitCylH, fderiv ℝ η x (basisVec j) • L.linVel y x) =
      (∫ x in graphTube unitCylH, (fderiv ℝ χ x (basisVec j) * Sji x) • L.linVel y x) +
      (∫ x in graphTube unitCylH, (χ x * fderiv ℝ Sji x (basisVec j)) • L.linVel y x) := by
    rw [← integral_add hInt1 hInt2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hDerivEta x, add_smul]
  dsimp only at hWeak
  rw [hLHS_eq] at hWeak
  have hEqFinal := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hWeak
  rw [map_neg] at hEqFinal
  have hProjSum : (EuclideanSpace.proj (𝕜 := ℝ) i)
      ((∫ x in graphTube unitCylH, (fderiv ℝ χ x (basisVec j) * Sji x) • L.linVel y x) +
       (∫ x in graphTube unitCylH, (χ x * fderiv ℝ Sji x (basisVec j)) • L.linVel y x)) =
      (∫ x in graphTube unitCylH,
        (fderiv ℝ χ x (basisVec j) * Sji x) * (L.linVel y x) i) +
      (∫ x in graphTube unitCylH,
        (χ x * fderiv ℝ Sji x (basisVec j)) * (L.linVel y x) i) := by
    rw [map_add]
    have hP1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hInt1
    have hP2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hInt2
    simp only [map_smul, smul_eq_mul] at hP1 hP2
    rw [← hP1, ← hP2]
    rfl
  simp only [map_smul, smul_eq_mul] at hProjR
  change (∫ x in graphTube unitCylH, η x * ((L.linGrad y).toCartesian x (basisVec j)) i) =
    (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ x in graphTube unitCylH, η x • ((L.linGrad y).toCartesian x (basisVec j))) at hProjR
  rw [hProjSum, ← hProjR] at hEqFinal
  simpa only [Sji, η, hFDerivSji] using hEqFinal

private lemma grad_weakDerivative_cutoff_eq {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (∫ x in graphTube unitCylH,
      axialRhoCutoff R n x * frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x)) =
      -(∫ x in graphTube unitCylH,
          rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) -
        ∫ x in graphTube unitCylH,
          axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
            ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫ := by
  let χ := axialRhoCutoff R n
  let K := cutoffBox R n
  have hK : IsCompact K := isCompact_cutoffBox R n
  have hKTube : K ⊆ graphTube unitCylH := cutoffBox_subset_graphTube R n
  have hChiCD : ContDiff ℝ ∞ χ := contDiff_axialRhoCutoff R n
  have hChiSupp : tsupport χ ⊆ K := tsupport_axialRhoCutoff_subset hR n
  have hS_CD : ContDiff ℝ ∞ (synthStress φ a b) := contDiff_synthStress φ ha hab
  have hTSuppDeriv (j : Fin 3) : tsupport (fun x => fderiv ℝ χ x (basisVec j)) ⊆ K := by
    refine (closure_mono (Function.support_subset_iff.mpr fun x hx => ?_)).trans
      ((tsupport_fderiv_subset ℝ).trans hChiSupp)
    intro h0
    exact hx (by simp [h0])
  have hIntA_i (j i : Fin 3) : Integrable (fun x =>
      (fderiv ℝ χ x (basisVec j) * (synthStress φ a b x (basisVec j)) i) * (L.linVel y x) i)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (L.vel_continuousOn y)))
      (((hChiCD.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hS_CD.continuous)))
      ((tsupport_mul_subset_left (f := fun x => fderiv ℝ χ x (basisVec j))
        (g := fun x => (synthStress φ a b x (basisVec j)) i)).trans (hTSuppDeriv j))
  have hIntB_ji (j i : Fin 3) : Integrable (fun x =>
      (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
        (L.linVel y x) i)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (L.vel_continuousOn y))
      (hChiCD.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).contDiff.comp hS_CD).continuous_fderiv
          (by simp)).clm_apply continuous_const)))
      ((tsupport_mul_subset_left (f := χ)
        (g := fun x => (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i)).trans
        hChiSupp)
  have hIntC_ji (j i : Fin 3) : Integrable (fun x =>
      (χ x * (synthStress φ a b x (basisVec j)) i) * ((L.linGrad y).toCartesian x (basisVec j)) i)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp_continuousOn
          (CylinderHolder.continuousOn_toCartesian (L.linGrad y))))
      (hChiCD.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hS_CD.continuous)))
      ((tsupport_mul_subset_left (f := χ)
        (g := fun x => (synthStress φ a b x (basisVec j)) i)).trans hChiSupp)
  have hSumAll :
      (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (fderiv ℝ χ x (basisVec j) * (synthStress φ a b x (basisVec j)) i) * (L.linVel y x) i) +
      (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
          (L.linVel y x) i) =
      -(∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (synthStress φ a b x (basisVec j)) i) *
          ((L.linGrad y).toCartesian x (basisVec j)) i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => grad_weakDerivative_cutoff_term L y φ ha hab hR n j i
  have hL1 : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (fderiv ℝ χ x (basisVec j) * (synthStress φ a b x (basisVec j)) i) * (L.linVel y x) i) =
      ∫ x in graphTube unitCylH,
        ⟪synthStress φ a b x (∑ j : Fin 3, fderiv ℝ χ x (basisVec j) • basisVec j),
          L.linVel y x⟫ := by
    have hSwap : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (fderiv ℝ χ x (basisVec j) * (synthStress φ a b x (basisVec j)) i) * (L.linVel y x) i) =
        ∫ x in graphTube unitCylH, ∑ j : Fin 3, ∑ i : Fin 3,
          (fderiv ℝ χ x (basisVec j) * (synthStress φ a b x (basisVec j)) i) * (L.linVel y x) i := by
      simp_rw [← integral_finsetSum Finset.univ fun i _ => hIntA_i _ i]
      rw [← integral_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun i _ => hIntA_i j i]
    rw [hSwap]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_sum]
    simp_rw [map_smul, sum_inner, real_inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three]
    ring
  have hL2 : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
          (L.linVel y x) i) = 0 := by
    have hSwap : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
          (L.linVel y x) i) =
        ∫ x in graphTube unitCylH, ∑ j : Fin 3, ∑ i : Fin 3,
          (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
            (L.linVel y x) i := by
      simp_rw [← integral_finsetSum Finset.univ fun i _ => hIntB_ji _ i]
      rw [← integral_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun i _ => hIntB_ji j i]
    rw [hSwap]
    have hZero : (fun x => ∑ j : Fin 3, ∑ i : Fin 3,
        (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
          (L.linVel y x) i) = 0 := by
      funext x
      rw [Finset.sum_comm]
      have hDiv0 := tensorDiv_synthStress φ ha hab x
      calc
        ∑ i : Fin 3, ∑ j : Fin 3,
            (χ x * (fderiv ℝ (fun w => synthStress φ a b w (basisVec j)) x (basisVec j)) i) *
              (L.linVel y x) i
            = ∑ i : Fin 3, χ x * (tensorDiv (synthStress φ a b) x i) * (L.linVel y x) i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold tensorDiv
              simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
              rfl
        _ = 0 := by simp [hDiv0]
    rw [hZero]
    simp
  have hR_eq : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (synthStress φ a b x (basisVec j)) i) *
          ((L.linGrad y).toCartesian x (basisVec j)) i) =
      ∫ x in graphTube unitCylH, χ x * frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x) := by
    have hSwap : (∑ j : Fin 3, ∑ i : Fin 3, ∫ x in graphTube unitCylH,
        (χ x * (synthStress φ a b x (basisVec j)) i) *
          ((L.linGrad y).toCartesian x (basisVec j)) i) =
        ∫ x in graphTube unitCylH, ∑ j : Fin 3, ∑ i : Fin 3,
          (χ x * (synthStress φ a b x (basisVec j)) i) *
            ((L.linGrad y).toCartesian x (basisVec j)) i := by
      simp_rw [← integral_finsetSum Finset.univ fun i _ => hIntC_ji _ i]
      rw [← integral_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun i _ => hIntC_ji j i]
    rw [hSwap]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = χ x * ∑ j : Fin 3, ⟪synthStress φ a b x (basisVec j), (L.linGrad y).toCartesian x (basisVec j)⟫
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL1, hL2, add_zero, hR_eq] at hSumAll
  have hNeg := congrArg Neg.neg hSumAll
  rw [neg_neg] at hNeg
  rw [← hNeg]
  have hSplit :
      (fun x => ⟪synthStress φ a b x (∑ j : Fin 3, fderiv ℝ χ x (basisVec j) • basisVec j),
        L.linVel y x⟫) =
      (fun x =>
        (rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
          ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) +
        (axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
          ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫)) := by
    funext x
    rw [fderiv_axialRhoCutoff R n x, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  have hIntTerm1 : Integrable (fun x => rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
      ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫)
      (volume.restrict (graphTube unitCylH)) := by
    refine integrable_of_compact_tsupport hK hKTube
      (((ContinuousLinearMap.apply ℝ Cartesian (basisVec 2)).continuous.comp hS_CD.continuous).continuousOn.inner
        (L.vel_continuousOn y))
      (((contDiff_rhoCutoff n).comp (contDiff_rhoSq.of_le (by simp))).continuous.mul
        (((contDiff_axialCutoff R).continuous_deriv (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)) ?_
    refine closure_minimal (fun x hx => ?_) (isCompact_cutoffBox R n).isClosed
    rw [Function.mem_support] at hx
    have hRh : rhoCutoff n (rhoSq x) ≠ 0 := fun h0 => hx (by simp [h0])
    have hAxD : deriv (axialCutoff R) (x 2) ≠ 0 := fun h0 => hx (by simp [h0])
    have hxRho : rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3) := by
      by_contra hgt
      exact hRh (rhoCutoff_eq_zero_of_le n (le_of_not_ge hgt))
    have hx2 : |x 2| ≤ R + 1 := by
      by_contra hgt
      have hgt' : R + 1 < |x 2| := lt_of_not_ge hgt
      have hev : axialCutoff R =ᶠ[𝓝 (x 2)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt'] with t ht
        exact axialCutoff_eq_zero ht.le
      exact hAxD (by rw [hev.deriv_eq, deriv_const])
    have hxBall : x ∈ Metric.closedBall (0 : Cartesian) (R + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hSq : ‖x‖ ^ 2 ≤ (R + 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hz : x 2 ^ 2 ≤ (R + 1) ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x 2), hx2]) hx2
        have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hxRho.trans (by
          linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) by positivity])
        nlinarith
      have hAbs : |‖x‖| ≤ |R + 2| := sq_le_sq.mp hSq
      rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (by linarith)] at hAbs
    exact ⟨⟨hxBall, hxRho⟩, hx2⟩
  have hIntTerm2 : Integrable (fun x => axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
      ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫)
      (volume.restrict (graphTube unitCylH)) := by
    have hVCont : Continuous (fun x : Cartesian => (WithLp.toLp 2 ![x 0, x 1, 0] : Cartesian)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun m => ?_
      fin_cases m
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      · exact continuous_const
    have hInnerCont : ContinuousOn (fun x : Cartesian =>
        ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫) cylinderClosure :=
      (hS_CD.continuous.clm_apply hVCont).continuousOn.inner (L.vel_continuousOn y)
    refine integrable_of_compact_tsupport hK hKTube hInnerCont
      (((contDiff_axialCutoff R).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
        (continuous_const.mul
          (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp
            contDiff_rhoSq.continuous)))
      ?_
    refine closure_minimal (fun x hx => ?_) (isCompact_cutoffBox R n).isClosed
    rw [Function.mem_support] at hx
    have hAx : axialCutoff R (x 2) ≠ 0 := fun h0 => hx (by simp [h0])
    have hRhD : deriv (rhoCutoff n) (rhoSq x) ≠ 0 := fun h0 => hx (by simp [h0])
    have hx2 : |x 2| ≤ R + 1 := by
      by_contra hgt
      exact hAx (axialCutoff_eq_zero (le_of_not_ge hgt))
    have hxRho : rhoSq x ≤ 1 - 1 / ((n : ℝ) + 3) := by
      by_contra hgt
      exact hRhD (deriv_rhoCutoff_eq_zero_of_not_mem n fun hmem => hgt hmem.2)
    have hxBall : x ∈ Metric.closedBall (0 : Cartesian) (R + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hSq : ‖x‖ ^ 2 ≤ (R + 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hz : x 2 ^ 2 ≤ (R + 1) ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x 2), hx2]) hx2
        have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hxRho.trans (by
          linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) by positivity])
        nlinarith
      have hAbs : |‖x‖| ≤ |R + 2| := sq_le_sq.mp hSq
      rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (by linarith)] at hAbs
    exact ⟨⟨hxBall, hxRho⟩, hx2⟩
  rw [hSplit, integral_add hIntTerm1 hIntTerm2, neg_add, sub_eq_add_neg]

private lemma rotateCartesian_inner (t : ℝ) (a b : Cartesian) :
    ⟪rotateCartesian t a, rotateCartesian t b⟫ = ⟪a, b⟫ := by
  change ∑ i : Fin 3, (rotateCartesian t b) i * (rotateCartesian t a) i = ∑ i : Fin 3, b i * a i
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [rotateCartesian, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  calc
    (Real.cos t * b 0 - Real.sin t * b 1) * (Real.cos t * a 0 - Real.sin t * a 1) +
        (Real.sin t * b 0 + Real.cos t * b 1) * (Real.sin t * a 0 + Real.cos t * a 1) +
        b 2 * a 2
        = (b 0 * a 0 + b 1 * a 1) * (Real.cos t ^ 2 + Real.sin t ^ 2) + b 2 * a 2 := by ring
    _ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma radial_boundary_layer_eq {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {R : ℝ} (_hR : 0 ≤ R) (n : ℕ) :
    -(∫ x in graphTube unitCylH,
        axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
          ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫) =
      2 * Real.pi * ∫ z in Icc (-(R + 1)) (R + 1), axialCutoff R z *
        ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) *
          (s * ⟪synthStress φ a b (meridianPoint s z) (basisVec 0),
            L.linVel y (meridianPoint s z)⟫) := by
  let J : Set ℝ := Icc (-(R + 1)) (R + 1)
  let F : Cartesian → ℝ := fun x =>
    -(axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
      ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫)
  have hS_CD : ContDiff ℝ ∞ (synthStress φ a b) := contDiff_synthStress φ ha hab
  have hCutEq : (∫ x in graphTube unitCylH, F x) =
      ∫ x in Lemma03WallPolar.volumeCut unitCylH J, F x := by
    have hVSub : Lemma03WallPolar.volumeCut unitCylH J ⊆ graphTube unitCylH := fun x hx => hx.2
    have hVm : MeasurableSet (Lemma03WallPolar.volumeCut unitCylH J) :=
      (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter
        (isOpen_graphTube continuous_const).measurableSet
    have hGm : MeasurableSet (graphTube unitCylH) :=
      (isOpen_graphTube continuous_const).measurableSet
    rw [← integral_indicator hGm, ← integral_indicator hVm]
    congr 1
    funext x
    by_cases hxV : x ∈ Lemma03WallPolar.volumeCut unitCylH J
    · simp [hxV, hVSub hxV]
    · by_cases hxG : x ∈ graphTube unitCylH
      · have hxNotJ : x 2 ∉ J := fun hmem => hxV ⟨hmem, hxG⟩
        have hAbs : R + 1 ≤ |x 2| := by
          by_contra hlt
          have hlt' : |x 2| < R + 1 := lt_of_not_ge hlt
          exact hxNotJ ⟨by linarith [(abs_lt.mp hlt').1], by linarith [(abs_lt.mp hlt').2]⟩
        simp [hxV, hxG, F, axialCutoff_eq_zero hAbs]
      · simp [hxV, hxG]
  have hNegInt : -(∫ x in graphTube unitCylH,
        axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
          ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫) =
      ∫ x in graphTube unitCylH, F x := by
    rw [← integral_neg]
  rw [hNegInt, hCutEq]
  have hcUnit : ContDiff ℝ 1 unitCylH := contDiff_const
  have hMP := Lemma03WallPolar.measurePreserving_radialLift hcUnit (fun _ => zero_lt_one)
    (measurableSet_Icc : MeasurableSet J)
  let νBase := Lemma03WallPolar.radialBaseMeasure unitCylH J
  let ν := νBase.prod Lemma03WallPolar.unitRadialMeasure
  have hBaseEq : νBase =
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J) := by
    have hDens : (fun p : Lemma03WallPolar.WallParameter => ENNReal.ofReal (unitCylH p.2 ^ 2)) = 1 := by
      ext p; simp [unitCylH]
    rw [show νBase = Lemma03WallPolar.radialBaseMeasure unitCylH J from rfl,
      Lemma03WallPolar.radialBaseMeasure, hDens, withDensity_one,
      Lemma03WallPolar.wallParameterMeasure]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure νBase := by
    rw [hBaseEq]
    infer_instance
  have : IsFiniteMeasure Lemma03WallPolar.unitRadialMeasure := by
    refine ⟨?_⟩
    rw [Lemma03WallPolar.unitRadialMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr =>
      ENNReal.ofReal_le_one.mpr hr.2) ?_
    simp
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Lemma03WallPolar.volumeCut unitCylH J)) := by
    have hVCont : Continuous (fun x : Cartesian => (WithLp.toLp 2 ![x 0, x 1, 0] : Cartesian)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun m => ?_
      fin_cases m
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      · exact continuous_const
    have hC1 : Continuous (fun x : Cartesian =>
        axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x))) :=
      ((contDiff_axialCutoff R).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
        (continuous_const.mul
          (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp contDiff_rhoSq.continuous))
    have hC2 : ContinuousOn (fun x : Cartesian =>
        ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫) cylinderClosure :=
      (hS_CD.continuous.clm_apply hVCont).continuousOn.inner (L.vel_continuousOn y)
    have hFOn : ContinuousOn F (Lemma03WallPolar.volumeCut unitCylH J) :=
      (hC1.continuousOn.mul
        (hC2.mono fun (x : Cartesian) (hx : x ∈ Lemma03WallPolar.volumeCut unitCylH J) =>
          subset_cylinderClosure_of_mem_tube hx.2)).neg
    have hVm : MeasurableSet (Lemma03WallPolar.volumeCut unitCylH J) :=
      (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter
        (isOpen_graphTube continuous_const).measurableSet
    exact hFOn.aestronglyMeasurable hVm
  rw [← hMP.map_eq, integral_map hMP.measurable.aemeasurable (hMP.map_eq ▸ hF_meas)]
  let innerMerid : ℝ → ℝ → ℝ := fun z s =>
    s * ⟪synthStress φ a b (meridianPoint s z) (basisVec 0), L.linVel y (meridianPoint s z)⟫
  have hSimp (q : Lemma03WallPolar.WallParameter × ℝ) (hs : q.2 ∈ Ioc (0 : ℝ) 1) :
      F (Lemma03WallPolar.radialLift unitCylH q) =
        axialCutoff R q.1.2 * (-(2 * deriv (rhoCutoff n) (q.2 ^ 2))) *
          innerMerid q.1.2 q.2 := by
    have hXEq : Lemma03WallPolar.radialLift unitCylH q =
        rotateCartesian q.1.1 (meridianPoint q.2 q.1.2) := by
      ext i
      fin_cases i <;>
        (simp [Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam, unitCylH,
          rotateCartesian, meridianPoint]; try exact mul_comm _ _)
    have hTransEq : (WithLp.toLp 2
        ![(Lemma03WallPolar.radialLift unitCylH q) 0,
          (Lemma03WallPolar.radialLift unitCylH q) 1, 0] : Cartesian) =
        q.2 • rotateCartesian q.1.1 (basisVec 0) := by
      ext i
      fin_cases i <;>
        (simp [Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam, unitCylH,
          rotateCartesian, basisVec]; try exact mul_comm _ _)
    have hZ2 : (Lemma03WallPolar.radialLift unitCylH q) 2 = q.1.2 := by
      simp [Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam]
    have hRho : rhoSq (Lemma03WallPolar.radialLift unitCylH q) = q.2 ^ 2 := by
      simp only [rhoSq, Lemma03WallPolar.radialLift, Prop01GraphBoundary.wallParam, unitCylH,
        PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      calc
        (q.2 * Real.cos q.1.1) ^ 2 + (q.2 * Real.sin q.1.1) ^ 2
            = q.2 ^ 2 * (Real.cos q.1.1 ^ 2 + Real.sin q.1.1 ^ 2) := by ring
        _ = q.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hMemC : meridianPoint q.2 q.1.2 ∈ cylinderClosure :=
      meridianPoint_mem_cylinderClosure_cyl hs.1.le hs.2 q.1.2
    have hVelRot : L.linVel y (rotateCartesian q.1.1 (meridianPoint q.2 q.1.2)) =
        rotateCartesian q.1.1 (L.linVel y (meridianPoint q.2 q.1.2)) :=
      L.vel_rotation y q.1.1 (meridianPoint q.2 q.1.2) hMemC
    have hStressRot : synthStress φ a b (rotateCartesian q.1.1 (meridianPoint q.2 q.1.2))
        (rotateCartesian q.1.1 (basisVec 0)) =
        rotateCartesian q.1.1 (synthStress φ a b (meridianPoint q.2 q.1.2) (basisVec 0)) :=
      synthStress_rotate φ ha hab q.1.1 (meridianPoint q.2 q.1.2) (basisVec 0)
    dsimp only [F, innerMerid]
    rw [hZ2, hRho, hTransEq, hXEq, hVelRot, map_smul, hStressRot, real_inner_smul_left,
      rotateCartesian_inner]
    ring
  let Gq : Lemma03WallPolar.WallParameter × ℝ → ℝ := fun q =>
    axialCutoff R q.1.2 * (-(2 * deriv (rhoCutoff n) (q.2 ^ 2))) * innerMerid q.1.2 q.2
  have hAeEq : (fun q => F (Lemma03WallPolar.radialLift unitCylH q)) =ᵐ[ν] Gq := by
    have hSet : ∀ᵐ q ∂ν, q.2 ∈ Ioc (0 : ℝ) 1 := by
      have hSnd : ∀ᵐ s ∂Lemma03WallPolar.unitRadialMeasure, s ∈ Ioc (0 : ℝ) 1 := by
        rw [Lemma03WallPolar.unitRadialMeasure, ae_iff,
          show {a : ℝ | a ∉ Ioc (0 : ℝ) 1} = (Ioc (0 : ℝ) 1)ᶜ from rfl,
          withDensity_apply _ (MeasurableSet.compl measurableSet_Ioc),
          Measure.restrict_restrict (MeasurableSet.compl measurableSet_Ioc),
          compl_inter_self, Measure.restrict_empty]
        simp
      exact Measure.quasiMeasurePreserving_snd.ae hSnd
    filter_upwards [hSet] with q hq
    exact hSimp q hq
  have hMerCont : Continuous (fun p : ℝ × ℝ => meridianPoint p.2 p.1) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_fst
  have hInnerMeridCont : ContinuousOn (fun p : ℝ × ℝ => innerMerid p.1 p.2) (J ×ˢ Icc 0 1) := by
    have hVelOn : ContinuousOn (fun p : ℝ × ℝ => L.linVel y (meridianPoint p.2 p.1)) (J ×ˢ Icc 0 1) :=
      (L.vel_continuousOn y).comp hMerCont.continuousOn fun p hp =>
        meridianPoint_mem_cylinderClosure_cyl hp.2.1 hp.2.2 p.1
    have hStOn : ContinuousOn (fun p : ℝ × ℝ => synthStress φ a b (meridianPoint p.2 p.1) (basisVec 0))
        (J ×ˢ Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ Cartesian (basisVec 0)).continuous.comp hS_CD.continuous |>.comp
        hMerCont).continuousOn
    exact continuousOn_snd.mul (hStOn.inner hVelOn)
  have hGqCont : ContinuousOn Gq ((univ ×ˢ J) ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ (hInnerMeridCont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      fun q hq => ⟨hq.1.2, hq.2⟩)
    exact ((contDiff_axialCutoff R).continuous.comp continuous_fst.snd).continuousOn.mul
      ((continuous_const.mul (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp
        (continuous_snd.pow 2))).neg.continuousOn)
  have hBoxMem : ∀ᵐ q ∂ν, q ∈ (Icc 0 (2 * Real.pi) ×ˢ J) ×ˢ Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
    have h2 : ∀ᵐ z ∂(volume.restrict J), z ∈ J := ae_restrict_mem measurableSet_Icc
    have hBaseMem : ∀ᵐ p ∂νBase, p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ J := by
      rw [hBaseEq]
      exact (Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae h2)
    have hSnd : ∀ᵐ s ∂Lemma03WallPolar.unitRadialMeasure, s ∈ Icc (0 : ℝ) 1 := by
      rw [Lemma03WallPolar.unitRadialMeasure, ae_iff,
        show {a : ℝ | a ∉ Icc (0 : ℝ) 1} = (Icc (0 : ℝ) 1)ᶜ from rfl,
        withDensity_apply _ (MeasurableSet.compl measurableSet_Icc)]
      have hSub : (Icc (0 : ℝ) 1)ᶜ ∩ Ioc 0 1 = ∅ := by
        ext s; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and, not_le]; exact fun hnot h0 => hnot h0.le
      rw [Measure.restrict_restrict (MeasurableSet.compl measurableSet_Icc), hSub]
      simp
    exact (Measure.quasiMeasurePreserving_fst.ae hBaseMem).and
      (Measure.quasiMeasurePreserving_snd.ae hSnd)
  have hBoxMeas : MeasurableSet ((Icc 0 (2 * Real.pi) ×ˢ J) ×ˢ Icc (0 : ℝ) 1) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hGqMeas : AEStronglyMeasurable Gq ν := by
    have hRes : ν.restrict ((Icc 0 (2 * Real.pi) ×ˢ J) ×ˢ Icc (0 : ℝ) 1) = ν :=
      Measure.restrict_eq_self_of_ae_mem hBoxMem
    rw [← hRes]
    exact (hGqCont.mono fun q hq => ⟨⟨trivial, hq.1.2⟩, hq.2⟩).aestronglyMeasurable hBoxMeas
  have hGqInt : Integrable Gq ν := by
    have hBoxComp : IsCompact ((Icc 0 (2 * Real.pi) ×ˢ J) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    obtain ⟨Mbd, hMbd⟩ := hBoxComp.exists_bound_of_continuousOn
      (hGqCont.mono fun q hq => ⟨⟨trivial, hq.1.2⟩, hq.2⟩)
    exact Integrable.of_bound hGqMeas Mbd (hBoxMem.mono fun q hq => hMbd q hq)
  rw [integral_congr_ae hAeEq]
  have hProd := integral_prod Gq hGqInt
  rw [hProd]
  have hIn (p : Lemma03WallPolar.WallParameter) :
      (∫ s : ℝ, Gq (p, s) ∂Lemma03WallPolar.unitRadialMeasure) =
        axialCutoff R p.2 * ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) *
          innerMerid p.2 s := by
    have hOfRealMeas : Measurable (ENNReal.ofReal : ℝ → ℝ≥0∞) := measurable_id.ennreal_ofReal
    rw [Lemma03WallPolar.unitRadialMeasure, integral_withDensity_eq_integral_toReal_smul
      hOfRealMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hCong : (∫ s : ℝ in Ioc (0 : ℝ) 1, (ENNReal.ofReal s).toReal • Gq (p, s)) =
        ∫ s : ℝ in Ioc (0 : ℝ) 1,
          axialCutoff R p.2 * (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid p.2 s := by
      refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun s hs => ?_)
      rw [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul]
      dsimp only [Gq]
      ring
    rw [hCong, ← intervalIntegral.integral_of_le zero_le_one]
    have hCong2 : (∫ s in (0 : ℝ)..1,
        axialCutoff R p.2 * (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid p.2 s) =
        ∫ s in (0 : ℝ)..1,
          axialCutoff R p.2 * ((-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid p.2 s) :=
      intervalIntegral.integral_congr fun s _ => by ring
    rw [hCong2, intervalIntegral.integral_const_mul]
  have hP2 : ∀ᵐ p ∂νBase, p.2 ∈ J := by
    rw [hBaseEq]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hOuter : (∫ p : Lemma03WallPolar.WallParameter,
      ∫ s : ℝ, Gq (p, s) ∂Lemma03WallPolar.unitRadialMeasure ∂νBase) =
      ∫ p : Lemma03WallPolar.WallParameter,
        (axialCutoff R p.2 * ∫ s in (0 : ℝ)..1,
          (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid p.2 s) ∂νBase :=
    integral_congr_ae (hP2.mono fun p _ => hIn p)
  have hOuterInt : Integrable (fun p : Lemma03WallPolar.WallParameter => axialCutoff R p.2 *
      ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid p.2 s)
      (((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J)) := by
    rw [← hBaseEq]
    exact hGqInt.integral_prod_left.congr (hP2.mono fun p _ => hIn p)
  rw [hOuter, hBaseEq, integral_prod_symm _ hOuterInt]
  simp_rw [integral_const, Measure.real_def, Measure.restrict_apply' measurableSet_Ioc,
    univ_inter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    smul_eq_mul]
  rw [integral_const_mul]

private lemma radial_kernel_eq_one (n : ℕ) :
    (∫ s in (0 : ℝ)..1, -(2 * s * deriv (rhoCutoff n) (s ^ 2))) = 1 := by
  have hDeriv (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => -(rhoCutoff n (t ^ 2)))
        (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) s := by
    let g : ℝ → ℝ := fun t => t ^ 2
    have hSq : HasDerivAt g (2 * s) s := by simpa [g, pow_one] using hasDerivAt_pow 2 s
    have hRh : HasDerivAt (rhoCutoff n) (deriv (rhoCutoff n) (g s)) (g s) :=
      ((contDiff_rhoCutoff n).differentiable (by simp) (g s)).hasDerivAt
    have hComp : HasDerivAt (fun t : ℝ => rhoCutoff n (g t))
        (deriv (rhoCutoff n) (g s) * (2 * s)) s := hRh.comp s hSq
    exact hComp.fun_neg.congr_deriv (by dsimp [g]; ring)
  have hCont : Continuous (fun s : ℝ => -(2 * s * deriv (rhoCutoff n) (s ^ 2))) :=
    ((continuous_const.mul continuous_id).mul
      (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp (continuous_pow 2))).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable 0 1)]
  have h0 : rhoCutoff n ((0 : ℝ) ^ 2) = 1 := by
    rw [zero_pow (by norm_num)]
    exact rhoCutoff_eq_one_of_le n (by
      have hn : (3 : ℝ) ≤ n + 3 := by linarith
      have : 2 / (n + 3 : ℝ) ≤ 2 / 3 := by gcongr
      linarith)
  have h1 : rhoCutoff n ((1 : ℝ) ^ 2) = 0 := by
    rw [one_pow]
    exact rhoCutoff_eq_zero_of_le n (by
      have : 0 ≤ 1 / (n + 3 : ℝ) := by positivity
      linarith)
  rw [h1, h0]
  norm_num

private lemma radial_kernel_l1_bound :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ n : ℕ,
      (∫ s in (0 : ℝ)..1, |-(2 * s * deriv (rhoCutoff n) (s ^ 2))|) ≤ K0 := by
  obtain ⟨M0, hM0, hBd⟩ := smoothTransition_deriv_bound
  refine ⟨M0, hM0, fun n => ?_⟩
  let a' : ℝ := Real.sqrt (1 - 2 / ((n : ℝ) + 3))
  let b' : ℝ := Real.sqrt (1 - 1 / ((n : ℝ) + 3))
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
  have ha0 : 0 ≤ 1 - 2 / ((n : ℝ) + 3) := by
    have : 2 / ((n : ℝ) + 3) ≤ 2 / 3 := by gcongr
    linarith
  have hab : 1 - 2 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
    have : 1 / ((n : ℝ) + 3) ≤ 2 / ((n : ℝ) + 3) := by gcongr; norm_num
    linarith
  have hb1 : 1 - 1 / ((n : ℝ) + 3) ≤ 1 := by
    have : 0 ≤ 1 / ((n : ℝ) + 3) := by positivity
    linarith
  have ha'0 : 0 ≤ a' := Real.sqrt_nonneg _
  have hab' : a' ≤ b' := Real.sqrt_le_sqrt hab
  have hb'1 : b' ≤ 1 := (Real.sqrt_le_sqrt hb1).trans_eq Real.sqrt_one
  have hKern (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| ≤
        (M0 * ((n : ℝ) + 3)) * ((Icc a' b').indicator (fun t => 2 * t) s) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hs.1]
    by_cases hMem : s ∈ Icc a' b'
    · rw [indicator_of_mem hMem]
      have hD := (hasDerivAt_rhoCutoff n (s ^ 2)).deriv
      rw [hD, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 3)]
      calc
        2 * s * (((n : ℝ) + 3) *
            |deriv Real.smoothTransition (((n : ℝ) + 3) * (s ^ 2 - (1 - 2 / ((n : ℝ) + 3))))|)
            ≤ 2 * s * (((n : ℝ) + 3) * M0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hBd _) (by positivity))
                (by linarith [hs.1])
        _ = M0 * ((n : ℝ) + 3) * (2 * s) := by ring
    · have hNotSq : s ^ 2 ∉ Icc (1 - 2 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
        rintro ⟨hl, hr⟩
        apply hMem
        refine ⟨?_, ?_⟩
        · simpa [a', Real.sqrt_sq hs.1] using Real.sqrt_le_sqrt hl
        · simpa [b', Real.sqrt_sq hs.1] using Real.sqrt_le_sqrt hr
      rw [deriv_rhoCutoff_eq_zero_of_not_mem n hNotSq, abs_zero, mul_zero,
        indicator_of_notMem hMem, mul_zero]
  have hIntL : IntervalIntegrable (fun s : ℝ => |-(2 * s * deriv (rhoCutoff n) (s ^ 2))|)
      volume 0 1 :=
    (((continuous_const.mul continuous_id).mul
      (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp (continuous_pow 2))).neg.abs).intervalIntegrable
      0 1
  let gR : ℝ → ℝ := fun s => (M0 * ((n : ℝ) + 3)) * ((Icc a' b').indicator (fun t => 2 * t) s)
  have hIntR : IntervalIntegrable gR volume 0 1 := by
    have hPieceInt : Integrable ((Icc a' b').indicator (fun t => 2 * t)) volume :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).integrable_indicator
        measurableSet_Icc
    exact (hPieceInt.intervalIntegrable (a := 0) (b := 1)).const_mul (M0 * ((n : ℝ) + 3))
  have hMono : (∫ s in (0 : ℝ)..1, |-(2 * s * deriv (rhoCutoff n) (s ^ 2))|) ≤ ∫ s in (0 : ℝ)..1, gR s :=
    intervalIntegral.integral_mono_on zero_le_one hIntL hIntR hKern
  have hEvalR : (∫ s in (0 : ℝ)..1, gR s) = M0 := by
    dsimp only [gR]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator measurableSet_Icc,
      show Ioc (0 : ℝ) 1 ∩ Icc a' b' = Icc a' b' from inter_eq_right.mpr fun s hs =>
        ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith [show 2 / ((n : ℝ) + 3) ≤ 2 / 3 by gcongr]))
          hs.1, hs.2.trans hb'1⟩,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab']
    have hSqInt : (∫ s in a'..b', 2 * s) = b' ^ 2 - a' ^ 2 := by
      have hD : ∀ s ∈ Set.uIcc a' b', HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := fun s _ => by
        simpa using hasDerivAt_pow 2 s
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD
        ((continuous_const.mul continuous_id).intervalIntegrable a' b')
    rw [hSqInt, show b' ^ 2 = 1 - 1 / ((n : ℝ) + 3) from Real.sq_sqrt (ha0.trans hab),
      show a' ^ 2 = 1 - 2 / ((n : ℝ) + 3) from Real.sq_sqrt ha0]
    have hne : (n : ℝ) + 3 ≠ 0 := by linarith
    field_simp [hne]
    ring
  exact hMono.trans_eq hEvalR

private lemma radial_boundary_layer_n_limit {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (φ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ =>
      -(∫ x in graphTube unitCylH,
        axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
          ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫))
      atTop
      (𝓝 (2 * Real.pi * ∫ z : ℝ,
        axialCutoff R z * (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z))) := by
  let J : Set ℝ := Icc (-(R + 1)) (R + 1)
  have hEqN (n : ℕ) := radial_boundary_layer_eq L y φ ha hab hR n
  simp_rw [hEqN]
  let innerMerid : ℝ → ℝ → ℝ := fun z s =>
    s * ⟪synthStress φ a b (meridianPoint s z) (basisVec 0), L.linVel y (meridianPoint s z)⟫
  have hS_CD : ContDiff ℝ ∞ (synthStress φ a b) := contDiff_synthStress φ ha hab
  have hMerCont : Continuous (fun p : ℝ × ℝ => meridianPoint p.2 p.1) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_fst
  have hInnerMeridCont : ContinuousOn (fun p : ℝ × ℝ => innerMerid p.1 p.2) (J ×ˢ Icc 0 1) := by
    have hVelOn : ContinuousOn (fun p : ℝ × ℝ => L.linVel y (meridianPoint p.2 p.1)) (J ×ˢ Icc 0 1) :=
      (L.vel_continuousOn y).comp hMerCont.continuousOn fun p hp =>
        meridianPoint_mem_cylinderClosure_cyl hp.2.1 hp.2.2 p.1
    have hStOn : ContinuousOn (fun p : ℝ × ℝ => synthStress φ a b (meridianPoint p.2 p.1) (basisVec 0))
        (J ×ˢ Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ Cartesian (basisVec 0)).continuous.comp hS_CD.continuous |>.comp
        hMerCont).continuousOn
    exact continuousOn_snd.mul (hStOn.inner hVelOn)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (J ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hInnerMeridCont
  obtain ⟨K0, hK0, hL1⟩ := radial_kernel_l1_bound
  have hPt (z : ℝ) (hz : z ∈ J) :
      Tendsto (fun n : ℕ => axialCutoff R z *
        ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s)
        atTop (𝓝 (axialCutoff R z * innerMerid z 1)) := by
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hContZ : ContinuousOn (innerMerid z) (Icc 0 1) :=
      hInnerMeridCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨hz, hs⟩
    have hCont1 : ContinuousWithinAt (innerMerid z) (Icc 0 1) 1 := hContZ 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hCont1
    let ε' : ℝ := ε / (2 * (K0 + 1))
    obtain ⟨δ, hδpos, hδ⟩ := hCont1 ε' (by positivity)
    let N0 : ℕ := Nat.ceil (2 / (1 - (max (1 - δ) 0) ^ 2))
    refine ⟨N0, fun n hn => ?_⟩
    have hK1 : (∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s) -
        innerMerid z 1 =
        ∫ s in (0 : ℝ)..1,
          (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * (innerMerid z s - innerMerid z 1) := by
      have hKCont : Continuous (fun s => -(2 * s * deriv (rhoCutoff n) (s ^ 2))) :=
        ((continuous_const.mul continuous_id).mul
          (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp (continuous_pow 2))).neg
      have hK_int : IntervalIntegrable (fun s => -(2 * s * deriv (rhoCutoff n) (s ^ 2))) volume 0 1 :=
        hKCont.intervalIntegrable 0 1
      have hKF_int : IntervalIntegrable
          (fun s => (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s) volume 0 1 :=
        (hKCont.continuousOn.mul hContZ).intervalIntegrable_of_Icc zero_le_one
      have hK1_int : IntervalIntegrable
          (fun s => (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z 1) volume 0 1 :=
        hK_int.mul_const _
      have hEq : (∫ s in (0 : ℝ)..1,
          (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z 1) = innerMerid z 1 := by
        simp_rw [mul_comm _ (innerMerid z 1)]
        rw [intervalIntegral.integral_const_mul, radial_kernel_eq_one n, mul_one]
      conv_lhs => rhs; rw [← hEq]
      rw [← intervalIntegral.integral_sub hKF_int hK1_int]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [Real.dist_eq, hK1]
    have hSuppDelta : ∀ s ∈ Icc (0 : ℝ) 1,
        1 - 2 / ((n : ℝ) + 3) ≤ s ^ 2 → dist s 1 < δ := by
      intro s hs hsq
      have hN0_le : 2 / (1 - (max (1 - δ) 0) ^ 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hm0 : 0 ≤ max (1 - δ) 0 := le_max_right _ _
      have hm_lt1 : max (1 - δ) 0 < 1 := max_lt (by linarith) zero_lt_one
      have hm2_lt1 : (max (1 - δ) 0) ^ 2 < 1 := by nlinarith
      have hdiv : 2 / ((n : ℝ) + 3) < 1 - (max (1 - δ) 0) ^ 2 := by
        have hpos : 0 < 1 - (max (1 - δ) 0) ^ 2 := by linarith
        have hn3_gt : 2 / (1 - (max (1 - δ) 0) ^ 2) < (n : ℝ) + 3 := by linarith
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mpr
          ((div_lt_iff₀ hpos).mp hn3_gt |>.trans_eq (mul_comm _ _))
      have hs2_gt : (max (1 - δ) 0) ^ 2 < s ^ 2 := by linarith
      have hs_gt : max (1 - δ) 0 < s := by nlinarith [hs.1]
      have h1d : 1 - δ < s := lt_of_le_of_lt (le_max_left _ _) hs_gt
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hs.2]⟩
    have hBoundInt : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * (innerMerid z s - innerMerid z 1)‖ ≤
          ε' * |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hsq : 1 - 2 / ((n : ℝ) + 3) ≤ s ^ 2
      · have hClose : |innerMerid z s - innerMerid z 1| < ε' := by
          simpa [Real.dist_eq] using hδ hs (hSuppDelta s hs hsq)
        calc
          |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| * |innerMerid z s - innerMerid z 1|
              ≤ |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| * ε' :=
                mul_le_mul_of_nonneg_left hClose.le (abs_nonneg _)
          _ = ε' * _ := mul_comm _ _
      · have hNot : s ^ 2 ∉ Icc (1 - 2 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := fun hm =>
          hsq hm.1
        rw [deriv_rhoCutoff_eq_zero_of_not_mem n hNot]
        simp
    have hIntAbs : IntervalIntegrable
        (fun s => ε' * |-(2 * s * deriv (rhoCutoff n) (s ^ 2))|) volume 0 1 :=
      (((continuous_const.mul continuous_id).mul
        (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp
          (continuous_pow 2))).neg.abs.const_mul ε').intervalIntegrable 0 1
    calc
      |∫ s in (0 : ℝ)..1,
          (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * (innerMerid z s - innerMerid z 1)|
          ≤ ∫ s in (0 : ℝ)..1, ε' * |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hIntAbs
            filter_upwards with s hs
            exact hBoundInt s ⟨hs.1.le, hs.2⟩
      _ = ε' * ∫ s in (0 : ℝ)..1, |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ ε' * K0 := mul_le_mul_of_nonneg_left (hL1 n) (by positivity)
      _ < ε := by
            have hK1pos : 0 < K0 + 1 := by linarith
            calc
              ε / (2 * (K0 + 1)) * K0 < ε / (2 * (K0 + 1)) * (2 * (K0 + 1)) := by
                gcongr; linarith
              _ = ε := div_mul_cancel₀ ε (by positivity)
  have hIntTend : Tendsto (fun n : ℕ => ∫ z in J, axialCutoff R z *
      ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s)
      atTop (𝓝 (∫ z in J, axialCutoff R z * innerMerid z 1)) := by
    have : IsFiniteMeasure (volume.restrict J) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have hMeas (n : ℕ) : AEStronglyMeasurable (fun z : ℝ => axialCutoff R z *
        ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s)
        (volume.restrict J) := by
      let Fn : ℝ × ℝ → ℝ := fun p =>
        (-(2 * p.2 * deriv (rhoCutoff n) (p.2 ^ 2))) * innerMerid p.1 p.2
      have hFnCont : ContinuousOn Fn (J ×ˢ Icc (0 : ℝ) 1) := by
        refine ContinuousOn.mul ?_ hInnerMeridCont
        exact ((continuous_const.mul continuous_snd).mul
          (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp
            (continuous_snd.pow 2))).neg.continuousOn
      have hFnInt : Integrable Fn ((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
          isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
        have hBoxMem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))),
            p ∈ J ×ˢ Icc (0 : ℝ) 1 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae
              ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h))
        obtain ⟨Mfn, hMfn⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFnCont
        have hRes : ((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))).restrict
            (J ×ˢ Icc (0 : ℝ) 1) = (volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1)) :=
          Measure.restrict_eq_self_of_ae_mem hBoxMem
        have hFnMeas : AEStronglyMeasurable Fn
            ((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [← hRes]
          exact hFnCont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
        exact Integrable.of_bound hFnMeas Mfn (hBoxMem.mono fun p hp => hMfn p hp)
      have hIntMeas : AEStronglyMeasurable
          (fun z : ℝ => ∫ s in (0 : ℝ)..1, Fn (z, s)) (volume.restrict J) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact hFnInt.integral_prod_left.aestronglyMeasurable
      exact ((contDiff_axialCutoff R).continuous.continuousOn.aestronglyMeasurable
        measurableSet_Icc).mul hIntMeas
    have hDom (n : ℕ) : ∀ᵐ z ∂(volume.restrict J),
        ‖axialCutoff R z *
          ∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s‖ ≤
          K0 * B := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      have hAx1 : |axialCutoff R z| ≤ 1 := by
        rw [abs_of_nonneg (axialCutoff_nonneg R z)]; exact axialCutoff_le_one R z
      have hIntB : |∫ s in (0 : ℝ)..1,
          (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s| ≤ K0 * B := by
        have hAbsInt : IntervalIntegrable (fun s => B * |-(2 * s * deriv (rhoCutoff n) (s ^ 2))|)
            volume 0 1 :=
          (((continuous_const.mul continuous_id).mul
            (((contDiff_rhoCutoff n).continuous_deriv (by simp)).comp
              (continuous_pow 2))).neg.abs.const_mul B).intervalIntegrable 0 1
        have hB_nn : 0 ≤ B :=
          (norm_nonneg (innerMerid z 0)).trans (hB (z, 0) ⟨hz, ⟨le_rfl, zero_le_one⟩⟩)
        calc
          |∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s|
              ≤ ∫ s in (0 : ℝ)..1, B * |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| := by
                rw [← Real.norm_eq_abs]
                refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hAbsInt
                filter_upwards with s hs
                rw [Real.norm_eq_abs, abs_mul, mul_comm B _]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using hB (z, s) ⟨hz, ⟨hs.1.le, hs.2⟩⟩)
                  (abs_nonneg _)
          _ = B * ∫ s in (0 : ℝ)..1, |-(2 * s * deriv (rhoCutoff n) (s ^ 2))| :=
                intervalIntegral.integral_const_mul _ _
          _ ≤ B * K0 := mul_le_mul_of_nonneg_left (hL1 n) hB_nn
          _ = K0 * B := mul_comm _ _
      calc
        |axialCutoff R z| *
            |∫ s in (0 : ℝ)..1, (-(2 * s * deriv (rhoCutoff n) (s ^ 2))) * innerMerid z s|
            ≤ 1 * (K0 * B) := mul_le_mul hAx1 hIntB (abs_nonneg _) zero_le_one
        _ = K0 * B := one_mul _
    refine tendsto_integral_of_dominated_convergence (fun _ => K0 * B) hMeas (integrable_const _)
      hDom ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact hPt z hz
  have hLimitEq : (∫ z in J, axialCutoff R z * innerMerid z 1) =
      ∫ z : ℝ, axialCutoff R z * (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z) := by
    have hInEq : (fun z : ℝ => axialCutoff R z * innerMerid z 1) =
        fun z : ℝ => axialCutoff R z * (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z) := by
      funext z
      dsimp only [innerMerid]
      rw [one_mul, synthStress_meridian_normal φ ha hab hSupp z, real_inner_smul_left,
        inner_basisVec_left, L.wallTrace_onReal y z]
    rw [hInEq, ← integral_indicator measurableSet_Icc]
    congr 1
    funext z
    by_cases hz : z ∈ J
    · rw [indicator_of_mem hz]
    · have hAbs : R + 1 ≤ |z| := by
        by_contra hlt
        have hlt' : |z| < R + 1 := lt_of_not_ge hlt
        exact hz ⟨by linarith [(abs_lt.mp hlt').1], by linarith [(abs_lt.mp hlt').2]⟩
      rw [indicator_of_notMem hz, axialCutoff_eq_zero hAbs, zero_mul]
  rw [hLimitEq] at hIntTend
  exact tendsto_const_nhds.mul hIntTend

private lemma integrable_synthStress_linGrad {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (hy2 : y.2.1 = 0)
    (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    Integrable (fun x => frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x))
      (volume.restrict (graphTube unitCylH)) := by
  let μ := (volume : Measure Cartesian).restrict (graphTube unitCylH)
  let G := (L.linGrad y).toCartesian
  let V := synthVel φ a b
  obtain ⟨Cd, hCd, hBdD⟩ := fderiv_synthVel_decay φ ha hab hSupp
  have hBoundInt : Integrable (fun x => (6 * ‖strain (G x)‖) * (Cd * ((1 + |x 2|)⁻¹ ^ 3))) μ := by
    have hLeft : MemLp (fun x => 6 * ‖strain (G x)‖) 2 μ :=
      (L.grad_strainL2 y).norm.const_mul 6
    have hRight : MemLp (fun x => Cd * ((1 + |x 2|)⁻¹ ^ 3)) 2 μ :=
      memLp_inv_cube_graphTube.const_mul Cd
    exact (hLeft.integrable_mul hRight).congr (Eventually.of_forall fun _ => rfl)
  have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (synthStress φ a b x) (G x)) μ := by
    have hD : Continuous (fun x => fderiv ℝ V x) := (contDiff_synthVel φ ha hab).continuous_fderiv (by simp)
    have hP : Continuous (synthPress φ a b) := (contDiff_synthPress φ ha hab).continuous
    have hEq (x : Cartesian) : frobeniusPairing (synthStress φ a b x) (G x) =
        2 * (∑ j : Fin 3, ⟪strain (G x) (basisVec j), fderiv ℝ V x (basisVec j)⟫) -
          synthPress φ a b x * divergenceOf (G x) := by
      unfold synthStress
      rw [frobeniusPairing_stress_eq, mul_one, frobeniusPairing_strain_comm]
      rfl
    simp_rw [hEq]
    have hSum : AEStronglyMeasurable
        (fun x => ∑ j : Fin 3, ⟪strain (G x) (basisVec j), fderiv ℝ V x (basisVec j)⟫) μ := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have h1 : AEStronglyMeasurable (fun x => strain (G x) (basisVec j)) μ :=
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp_aestronglyMeasurable
          (L.grad_strainL2 y).aestronglyMeasurable
      have h2 : Continuous (fun x => fderiv ℝ V x (basisVec j)) :=
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hD
      exact h1.inner h2.aestronglyMeasurable
    have hDivG : AEStronglyMeasurable (fun x => divergenceOf (G x)) μ := by
      have hGOn : ContinuousOn G cylinderClosure := CylinderHolder.continuousOn_toCartesian (L.linGrad y)
      have hDivOn : ContinuousOn (fun x => divergenceOf (G x)) cylinderClosure := by
        unfold divergenceOf
        exact continuousOn_finsetSum Finset.univ fun i _ =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
              hGOn)
      exact (hDivOn.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx).aestronglyMeasurable
        (isOpen_graphTube continuous_const).measurableSet
    exact (hSum.const_mul 2).sub (hP.aestronglyMeasurable.mul hDivG)
  refine hBoundInt.mono hMeas ?_
  filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
  have hxC := subset_cylinderClosure_of_mem_tube hx
  have hDivG : divergenceOf (G x) = 0 := by
    rw [L.grad_div y x hx, hy2, CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
  have hEq0 : frobeniusPairing (synthStress φ a b x) (G x) =
      2 * frobeniusPairing (strain (G x)) (fderiv ℝ V x) := by
    unfold synthStress
    rw [frobeniusPairing_stress_eq, hDivG, mul_zero, sub_zero, mul_one,
      frobeniusPairing_strain_comm]
  rw [Real.norm_eq_abs, hEq0, abs_mul, abs_of_pos two_pos,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  calc
    2 * |frobeniusPairing (strain (G x)) (fderiv ℝ V x)|
        ≤ 2 * (3 * ‖strain (G x)‖ * ‖fderiv ℝ V x‖) := by
          gcongr; exact abs_frobeniusPairing_le' _ _
    _ ≤ 2 * (3 * ‖strain (G x)‖ * (Cd / (1 + |x 2|) ^ 3)) := by
          gcongr; exact hBdD x hxC
    _ = 6 * ‖strain (G x)‖ * (Cd * (1 + |x 2|)⁻¹ ^ 3) := by
          rw [div_eq_mul_inv, inv_pow]; ring

private lemma grad_weakDerivative_R_limit {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (hy2 : y.2.1 = 0)
    (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    (∫ x in graphTube unitCylH,
      frobeniusPairing (synthStress φ a b x) ((L.linGrad y).toCartesian x)) =
      2 * Real.pi * ∫ z : ℝ, ((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z := by
  let μ := (volume : Measure Cartesian).restrict (graphTube unitCylH)
  let G := (L.linGrad y).toCartesian
  obtain ⟨Cs, hCs, hBdS⟩ := synthStress_decay φ ha hab hSupp
  obtain ⟨Cu, hCu, hBdU⟩ := linVel_linear_growth L y
  obtain ⟨Mc, hMc, hBdMc⟩ := abs_deriv_axialCutoff_le
  have hS_CD : ContDiff ℝ ∞ (synthStress φ a b) := contDiff_synthStress φ ha hab
  have hIntSG : Integrable (fun x => frobeniusPairing (synthStress φ a b x) (G x)) μ :=
    integrable_synthStress_linGrad L y hy2 φ ha hab hSupp
  have hStepR {R : ℝ} (hR : 0 ≤ R) :
      (∫ x in graphTube unitCylH, axialCutoff R (x 2) * frobeniusPairing (synthStress φ a b x) (G x)) =
        -(∫ x in graphTube unitCylH, deriv (axialCutoff R) (x 2) *
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) +
          2 * Real.pi * ∫ z : ℝ, axialCutoff R z * (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z) := by
    have hEqN (n : ℕ) := grad_weakDerivative_cutoff_eq L y φ ha hab hR n
    have hLHS : Tendsto (fun n : ℕ => ∫ x in graphTube unitCylH,
        axialRhoCutoff R n x * frobeniusPairing (synthStress φ a b x) (G x))
        atTop (𝓝 (∫ x in graphTube unitCylH,
          axialCutoff R (x 2) * frobeniusPairing (synthStress φ a b x) (G x))) := by
      have hMeas (n : ℕ) : AEStronglyMeasurable
          (fun x => axialRhoCutoff R n x * frobeniusPairing (synthStress φ a b x) (G x)) μ :=
        (contDiff_axialRhoCutoff R n).continuous.aestronglyMeasurable.mul hIntSG.aestronglyMeasurable
      have hDom (n : ℕ) : ∀ᵐ x ∂μ,
          ‖axialRhoCutoff R n x * frobeniusPairing (synthStress φ a b x) (G x)‖ ≤
            ‖frobeniusPairing (synthStress φ a b x) (G x)‖ := by
        filter_upwards with x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hCut1 : |axialRhoCutoff R n x| ≤ 1 := by
          unfold axialRhoCutoff
          rw [abs_mul, abs_of_nonneg (axialCutoff_nonneg R (x 2)),
            abs_of_nonneg (rhoCutoff_nonneg n (rhoSq x))]
          exact mul_le_one₀ (axialCutoff_le_one R (x 2)) (rhoCutoff_nonneg n (rhoSq x))
            (rhoCutoff_le_one n (rhoSq x))
        exact mul_le_of_le_one_left (abs_nonneg _) hCut1
      refine tendsto_integral_of_dominated_convergence _ hMeas hIntSG.norm hDom ?_
      filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
      have hRhoLt : rhoSq x < 1 := by
        rw [mem_graphTube_unitCylH_iff] at hx
        have hN : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 < 1 ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]) hx
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rhoSq] using hN
      have hRhoTend : Tendsto (fun n : ℕ => rhoCutoff n (rhoSq x)) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        let N1 : ℕ := Nat.ceil (2 / (1 - rhoSq x))
        filter_upwards [eventually_ge_atTop N1] with n hn
        have hn2 : 2 / (1 - rhoSq x) ≤ (n : ℝ) + 3 :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans hn (Nat.le_add_right n 3))
        have hle : rhoSq x ≤ 1 - 2 / ((n : ℝ) + 3) := by
          have hpos : 0 < 1 - rhoSq x := by linarith
          have hdiv : 2 / ((n : ℝ) + 3) ≤ 1 - rhoSq x :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mpr
              ((div_le_iff₀ hpos).mp hn2 |>.trans_eq (mul_comm _ _))
          linarith
        exact (rhoCutoff_eq_one_of_le n hle).symm
      simpa only [axialRhoCutoff, mul_one] using (tendsto_const_nhds.mul hRhoTend).mul tendsto_const_nhds
    have hAxTerm : Tendsto (fun n : ℕ =>
        -(∫ x in graphTube unitCylH, rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
          ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫))
        atTop
        (𝓝 (-(∫ x in graphTube unitCylH, deriv (axialCutoff R) (x 2) *
          ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫))) := by
      refine Tendsto.neg ?_
      let bound : Cartesian → ℝ := fun x => Mc * Cs * Cu * ((1 + |x 2|)⁻¹ ^ 2)
      have hBInt : Integrable bound μ := integrable_inv_sq_graphTube.const_mul (Mc * Cs * Cu)
      have hMeas (n : ℕ) : AEStronglyMeasurable (fun x =>
          rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) μ := by
        have hC1 : Continuous (fun x : Cartesian =>
            rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2)) :=
          ((contDiff_rhoCutoff n).continuous.comp contDiff_rhoSq.continuous).mul
            (((contDiff_axialCutoff R).continuous_deriv (by simp)).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        have hC2 : ContinuousOn (fun x : Cartesian =>
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) cylinderClosure :=
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec 2)).continuous.comp
            hS_CD.continuous).continuousOn.inner (L.vel_continuousOn y)
        exact hC1.aestronglyMeasurable.mul
          ((hC2.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx).aestronglyMeasurable
            (isOpen_graphTube continuous_const).measurableSet)
      have hDom (n : ℕ) : ∀ᵐ x ∂μ,
          ‖rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫‖ ≤ bound x := by
        filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
        have hxC := subset_cylinderClosure_of_mem_tube hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hRh1 : |rhoCutoff n (rhoSq x)| ≤ 1 := by
          rw [abs_of_nonneg (rhoCutoff_nonneg n (rhoSq x))]; exact rhoCutoff_le_one n (rhoSq x)
        have hUnit2 : ‖basisVec 2‖ = 1 := by simp [basisVec, PiLp.norm_single]
        have hInn : |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫| ≤
            (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) := by
          calc
            |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫|
                ≤ ‖synthStress φ a b x (basisVec 2)‖ * ‖L.linVel y x‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖synthStress φ a b x‖ * 1) * ‖L.linVel y x‖ := by
                  gcongr
                  exact ((synthStress φ a b x).le_opNorm (basisVec 2)).trans_eq (by rw [hUnit2])
            _ ≤ (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) := by
                  rw [mul_one]
                  exact mul_le_mul (hBdS x hxC) (hBdU x hxC) (norm_nonneg _) (by positivity)
        have hInvEq : (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) =
            Cs * Cu * ((1 + |x 2|)⁻¹ ^ 2) := by
          have hpos : (1 + |x 2|) ≠ 0 := by positivity
          field_simp [hpos]
        calc
          |rhoCutoff n (rhoSq x)| * |deriv (axialCutoff R) (x 2)| *
              |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫|
              ≤ (1 * Mc) * ((Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|))) := by
                gcongr
                exact hBdMc R (x 2)
          _ = bound x := by rw [one_mul, hInvEq]; dsimp only [bound]; ring
      refine tendsto_integral_of_dominated_convergence bound hMeas hBInt hDom ?_
      filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
      have hRhoLt : rhoSq x < 1 := by
        rw [mem_graphTube_unitCylH_iff] at hx
        have hN : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 < 1 ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]) hx
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rhoSq] using hN
      have hRhoTend : Tendsto (fun n : ℕ => rhoCutoff n (rhoSq x)) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        let N1 : ℕ := Nat.ceil (2 / (1 - rhoSq x))
        filter_upwards [eventually_ge_atTop N1] with n hn
        have hn2 : 2 / (1 - rhoSq x) ≤ (n : ℝ) + 3 :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans hn (Nat.le_add_right n 3))
        have hle : rhoSq x ≤ 1 - 2 / ((n : ℝ) + 3) := by
          have hpos : 0 < 1 - rhoSq x := by linarith
          have hdiv : 2 / ((n : ℝ) + 3) ≤ 1 - rhoSq x :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mpr
              ((div_le_iff₀ hpos).mp hn2 |>.trans_eq (mul_comm _ _))
          linarith
        exact (rhoCutoff_eq_one_of_le n hle).symm
      simpa only [one_mul] using (hRhoTend.mul tendsto_const_nhds).mul tendsto_const_nhds
    have hRHS_lim := hAxTerm.add (radial_boundary_layer_n_limit L y φ ha hab hSupp hR)
    have hRHS_eq : (fun n : ℕ => ∫ x in graphTube unitCylH,
        axialRhoCutoff R n x * frobeniusPairing (synthStress φ a b x) (G x)) =
        fun n : ℕ =>
          -(∫ x in graphTube unitCylH, rhoCutoff n (rhoSq x) * deriv (axialCutoff R) (x 2) *
            ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) +
          -(∫ x in graphTube unitCylH, axialCutoff R (x 2) * (2 * deriv (rhoCutoff n) (rhoSq x)) *
            ⟪synthStress φ a b x (WithLp.toLp 2 ![x 0, x 1, 0]), L.linVel y x⟫) := by
      funext n
      rw [hEqN n, sub_eq_add_neg]
    exact tendsto_nhds_unique (hRHS_eq ▸ hLHS) hRHS_lim
  have hLHS_N : Tendsto (fun N : ℕ => ∫ x in graphTube unitCylH,
      axialCutoff (N : ℝ) (x 2) * frobeniusPairing (synthStress φ a b x) (G x))
      atTop (𝓝 (∫ x in graphTube unitCylH, frobeniusPairing (synthStress φ a b x) (G x))) := by
    have hMeas (N : ℕ) : AEStronglyMeasurable
        (fun x => axialCutoff (N : ℝ) (x 2) * frobeniusPairing (synthStress φ a b x) (G x)) μ :=
      ((contDiff_axialCutoff (N : ℝ)).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).aestronglyMeasurable.mul
        hIntSG.aestronglyMeasurable
    have hDom (N : ℕ) : ∀ᵐ x ∂μ,
        ‖axialCutoff (N : ℝ) (x 2) * frobeniusPairing (synthStress φ a b x) (G x)‖ ≤
          ‖frobeniusPairing (synthStress φ a b x) (G x)‖ := by
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg (axialCutoff_nonneg _ _)]; exact axialCutoff_le_one _ _)
    refine tendsto_integral_of_dominated_convergence _ hMeas hIntSG.norm hDom ?_
    filter_upwards with x
    simpa only [Function.comp_def, one_mul] using
      ((axialCutoff_tendsto (x 2)).comp tendsto_natCast_atTop_atTop).mul tendsto_const_nhds
  have hAx_N : Tendsto (fun N : ℕ => -(∫ x in graphTube unitCylH,
      deriv (axialCutoff (N : ℝ)) (x 2) * ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫))
      atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    let bound : Cartesian → ℝ := fun x => Mc * Cs * Cu * ((1 + |x 2|)⁻¹ ^ 2)
    have hBInt : Integrable bound μ := integrable_inv_sq_graphTube.const_mul (Mc * Cs * Cu)
    have hMeas (N : ℕ) : AEStronglyMeasurable (fun x =>
        deriv (axialCutoff (N : ℝ)) (x 2) * ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) μ := by
      have hC1 : Continuous (fun x : Cartesian => deriv (axialCutoff (N : ℝ)) (x 2)) :=
        ((contDiff_axialCutoff (N : ℝ)).continuous_deriv (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hC2 : ContinuousOn (fun x : Cartesian =>
          ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) cylinderClosure :=
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec 2)).continuous.comp
          hS_CD.continuous).continuousOn.inner (L.vel_continuousOn y)
      exact hC1.aestronglyMeasurable.mul
        ((hC2.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx).aestronglyMeasurable
          (isOpen_graphTube continuous_const).measurableSet)
    have hDom (N : ℕ) : ∀ᵐ x ∂μ,
        ‖deriv (axialCutoff (N : ℝ)) (x 2) * ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫‖ ≤
          bound x := by
      filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet] with x hx
      have hxC := subset_cylinderClosure_of_mem_tube hx
      rw [Real.norm_eq_abs, abs_mul]
      have hUnit2 : ‖basisVec 2‖ = 1 := by simp [basisVec, PiLp.norm_single]
      have hInn : |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫| ≤
          (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) := by
        calc
          |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫|
              ≤ ‖synthStress φ a b x (basisVec 2)‖ * ‖L.linVel y x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖synthStress φ a b x‖ * 1) * ‖L.linVel y x‖ := by
                gcongr
                exact ((synthStress φ a b x).le_opNorm (basisVec 2)).trans_eq (by rw [hUnit2])
          _ ≤ (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) := by
                rw [mul_one]
                exact mul_le_mul (hBdS x hxC) (hBdU x hxC) (norm_nonneg _) (by positivity)
      have hInvEq : (Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|)) =
          Cs * Cu * ((1 + |x 2|)⁻¹ ^ 2) := by
        have hpos : (1 + |x 2|) ≠ 0 := by positivity
        field_simp [hpos]
      calc
        |deriv (axialCutoff (N : ℝ)) (x 2)| *
            |⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫|
            ≤ Mc * ((Cs / (1 + |x 2|) ^ 3) * (Cu * (1 + |x 2|))) := by
              gcongr; exact hBdMc (N : ℝ) (x 2)
        _ = bound x := by rw [hInvEq]; dsimp only [bound]; ring
    have hZ : (0 : ℝ) = ∫ _x in graphTube unitCylH, (0 : ℝ) := by simp
    rw [hZ]
    refine tendsto_integral_of_dominated_convergence bound hMeas hBInt hDom ?_
    filter_upwards with x
    have hDT : Tendsto (fun N : ℕ => deriv (axialCutoff (N : ℝ)) (x 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil |x 2|)] with N hN
      have hLt : |x 2| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil |x 2|) (by exact_mod_cast hN)
      exact (deriv_axialCutoff_eq_zero_of_lt hLt).symm
    simpa only [zero_mul] using hDT.mul tendsto_const_nhds
  have hWall_N : Tendsto (fun N : ℕ => 2 * Real.pi * ∫ z : ℝ,
      axialCutoff (N : ℝ) z * (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z))
      atTop
      (𝓝 (2 * Real.pi * ∫ z : ℝ, ((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z)) := by
    refine tendsto_const_nhds.mul ?_
    let fz : ℝ → ℝ := fun z => ((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z
    let bnd : ℝ → ℝ := fun z => Cu * ((1 + |z|) * ‖(𝓕 (φ : ℝ → ℂ)) z‖)
    have hFφ_pow : Integrable (fun z : ℝ => |z| * ‖(𝓕 (φ : ℝ → ℂ)) z‖) volume := by
      convert (𝓕 φ).integrable_pow_mul volume 1 using 2 with z
      rw [pow_one, Real.norm_eq_abs, SchwartzMap.fourier_coe]
    have hBndInt : Integrable bnd volume := by
      have hFφ_int : Integrable (fun z : ℝ => ‖(𝓕 (φ : ℝ → ℂ)) z‖) volume := by
        simpa only [SchwartzMap.fourier_coe] using (𝓕 φ).integrable.norm
      have hAdd : Integrable (fun z : ℝ => (1 + |z|) * ‖(𝓕 (φ : ℝ → ℂ)) z‖) volume :=
        (hFφ_int.add hFφ_pow).congr (Eventually.of_forall fun z => by dsimp; ring)
      exact hAdd.const_mul Cu
    have hMeas (N : ℕ) : AEStronglyMeasurable (fun z : ℝ => axialCutoff (N : ℝ) z * fz z) volume := by
      have hCont : Continuous (fun z : ℝ => axialCutoff (N : ℝ) z * fz z) :=
        (contDiff_axialCutoff (N : ℝ)).continuous.mul
          ((Complex.continuous_re.comp (𝓕 φ).continuous).mul (L.linWallTrace y).contDiff.continuous)
      exact hCont.aestronglyMeasurable
    have hDom (N : ℕ) : ∀ᵐ z ∂volume, ‖axialCutoff (N : ℝ) z * fz z‖ ≤ bnd z := by
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hAx1 : |axialCutoff (N : ℝ) z| ≤ 1 := by
        rw [abs_of_nonneg (axialCutoff_nonneg _ _)]; exact axialCutoff_le_one _ _
      have hW : |(L.linWallTrace y).onReal z| ≤ Cu * (1 + |z|) := by
        rw [L.wallTrace_onReal y z]
        have hM1 : meridianPoint 1 z ∈ cylinderClosure :=
          meridianPoint_mem_cylinderClosure_cyl zero_le_one le_rfl z
        calc
          |(L.linVel y (meridianPoint 1 z)) 0| ≤ ‖L.linVel y (meridianPoint 1 z)‖ :=
            (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ (0 : Fin 3))
          _ ≤ Cu * (1 + |(meridianPoint 1 z) 2|) := hBdU _ hM1
          _ = Cu * (1 + |z|) := by simp [meridianPoint]
      have hRe : |((𝓕 (φ : ℝ → ℂ)) z).re| ≤ ‖(𝓕 (φ : ℝ → ℂ)) z‖ := Complex.abs_re_le_norm _
      calc
        |axialCutoff (N : ℝ) z| * |fz z|
            ≤ 1 * (‖(𝓕 (φ : ℝ → ℂ)) z‖ * (Cu * (1 + |z|))) := by
              refine mul_le_mul hAx1 ?_ (abs_nonneg _) zero_le_one
              dsimp only [fz]; rw [abs_mul]
              exact mul_le_mul hRe hW (abs_nonneg _) (norm_nonneg _)
        _ = bnd z := by dsimp only [bnd]; ring
    refine tendsto_integral_of_dominated_convergence bnd hMeas hBndInt hDom ?_
    refine ae_of_all _ fun z => ?_
    simpa only [Function.comp_def, one_mul] using
      ((axialCutoff_tendsto z).comp tendsto_natCast_atTop_atTop).mul tendsto_const_nhds
  have hRHS_N := hAx_N.add hWall_N
  rw [zero_add] at hRHS_N
  have hEqN : (fun N : ℕ => ∫ x in graphTube unitCylH,
      axialCutoff (N : ℝ) (x 2) * frobeniusPairing (synthStress φ a b x) (G x)) =
      fun N : ℕ =>
        -(∫ x in graphTube unitCylH, deriv (axialCutoff (N : ℝ)) (x 2) *
          ⟪synthStress φ a b x (basisVec 2), L.linVel y x⟫) +
        2 * Real.pi * ∫ z : ℝ, axialCutoff (N : ℝ) z *
          (((𝓕 (φ : ℝ → ℂ)) z).re * (L.linWallTrace y).onReal z) :=
    funext fun N => hStepR (Nat.cast_nonneg N)
  exact tendsto_nhds_unique (hEqN ▸ hLHS_N) hRHS_N

private lemma intervalIntegral_modeOscRe_eq_re_fourier (ψ : SchwartzMap ℝ ℂ) {a b : ℝ}
    (hab : a ≤ b) (hSupp : tsupport (ψ : ℝ → ℂ) ⊆ Ioo a b) (z : ℝ) :
    (∫ ξ in a..b, modeOscRe (2 * Real.pi * ξ) (ψ ξ) z) = ((𝓕 (ψ : ℝ → ℂ)) z).re := by
  have hOscCont : Continuous (fun ξ : ℝ => ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) :=
    ψ.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hOscInt : IntervalIntegrable
      (fun ξ : ℝ => ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) volume a b :=
    hOscCont.intervalIntegrable a b
  have hReEq : (fun ξ : ℝ => modeOscRe (2 * Real.pi * ξ) (ψ ξ) z) =
      fun ξ : ℝ => Complex.reCLM (ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) := by
    funext ξ
    unfold modeOscRe
    congr 2
    push_cast
    ring
  rw [hReEq]
  change (∫ ξ in a..b, Complex.reCLM (ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hOscInt]
  have hFullInt :
      (∫ ξ in a..b, ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) =
        (𝓕 (ψ : ℝ → ℂ)) z := by
    rw [Real.fourier_eq', intervalIntegral.integral_of_le hab]
    have hInd : (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * (ξ * z)) * Complex.I) • ψ ξ) =
        (Ioc a b).indicator (fun ξ : ℝ => ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) := by
      funext ξ
      by_cases hmem : ξ ∈ Ioc a b
      · rw [indicator_of_mem hmem, smul_eq_mul, mul_comm]
        congr 2
        push_cast
        ring
      · have hnot : ξ ∉ tsupport (ψ : ℝ → ℂ) := fun hm => hmem ⟨(hSupp hm).1, (hSupp hm).2.le⟩
        rw [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    rw [show (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • ψ ξ) =
        ∫ ξ : ℝ, (Ioc a b).indicator (fun ξ => ψ ξ * Complex.exp (-(2 * Real.pi * z : ℂ) * Complex.I * ξ)) ξ from by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm z ξ] using congrFun hInd ξ]
    rw [integral_indicator measurableSet_Ioc]
  rw [hFullInt]
  rfl

private lemma windowPerturbation_deriv_zero_off {σ M : ℝ}
    (g : WindowPerturbation σ M) {z : ℝ} (hz : z ∉ Icc (-(M + 1)) (M + 1)) :
    g.onReal z = 0 ∧ deriv g.onReal z = 0 ∧ deriv (deriv g.onReal) z = 0 := by
  have hOpen : IsOpen (Icc (-(M + 1)) (M + 1))ᶜ := isClosed_Icc.isOpen_compl
  have hEv : g.onReal =ᶠ[𝓝 z] 0 :=
    Eventually.mono (hOpen.mem_nhds hz) fun t ht => g.zero_of_not_mem ht
  have hEvD : deriv g.onReal =ᶠ[𝓝 z] 0 := by
    filter_upwards [hOpen.mem_nhds hz] with t ht
    have htEv : g.onReal =ᶠ[𝓝 t] 0 :=
      Eventually.mono (hOpen.mem_nhds ht) fun s hs => g.zero_of_not_mem hs
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq htEv).deriv
  refine ⟨g.zero_of_not_mem hz, ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hEv).deriv,
    ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hEvD).deriv⟩

private lemma mode_ibp_meridian {σ M : ℝ} (_hM : 1 ≤ M) (g : WindowPerturbation σ M)
    (e : ℝ) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (hg_r : ∀ z : ℝ, g_r.onReal z = g.onReal z + deriv (deriv g.onReal) z)
    (g_z : ZeroMeanLineSupportedHolder σ M)
    (hg_z : ∀ z : ℝ, g_z.val.onReal z = (3 * e) * deriv g.onReal z)
    {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (∫ z in (-(M + 2))..(M + 2),
      (g_r.onReal z * (modeOscRe x c z *
          Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1) +
        g_z.val.onReal z * (modeOscIm x c z *
          Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) 1))) -
      (e / 2) * ∫ z in (-(M + 2))..(M + 2), g.onReal z * modeOscRe x c z =
      (cylinderOmega x (besselI0 x) (besselI1 x) +
        e * (cylinderBe x (besselI0 x) (besselI1 x) - 1 / 2)) *
        ∫ z in (-(M + 2))..(M + 2), g.onReal z * modeOscRe x c z := by
  let R₀ : ℝ := M + 2
  have hBoundL := windowPerturbation_deriv_zero_off g (z := -R₀)
    (by dsimp [R₀]; rintro ⟨hl, _⟩; linarith)
  have hBoundR := windowPerturbation_deriv_zero_off g (z := R₀)
    (by dsimp [R₀]; rintro ⟨_, hr⟩; linarith)
  have hDiff1 : Differentiable ℝ g.onReal := g.val.contDiff.differentiable (by simp)
  have hCD2 : ContDiff ℝ ((1 : ℕ∞) + 1) g.onReal :=
    g.val.contDiff.of_le (show ((1 : ℕ∞) + 1) ≤ ((2 : ℕ) : WithTop ℕ∞) by norm_num)
  have hCD1 : ContDiff ℝ 1 (deriv g.onReal) := (contDiff_succ_iff_deriv.mp hCD2).2.2
  have hDiff2 : Differentiable ℝ (deriv g.onReal) := hCD1.differentiable (by simp)
  have hCont0 : Continuous g.onReal := g.val.contDiff.continuous
  have hCont1 : Continuous (deriv g.onReal) := hCD1.continuous
  have hCont2 : Continuous (deriv (deriv g.onReal)) := hCD1.continuous_deriv (by simp)
  have hContRe : Continuous (modeOscRe x c) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_modeOscRe x c z).continuousAt
  have hContIm : Continuous (modeOscIm x c) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_modeOscIm x c z).continuousAt
  have hIBP1 : (∫ z in (-R₀)..R₀, deriv g.onReal z * modeOscIm x c z) =
      x * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z := by
    have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R₀) (b := R₀)
      (fun z _ => hasDerivAt_modeOscIm x c z)
      (fun z _ => (hDiff1 z).hasDerivAt)
      ((continuous_const.mul hContRe).intervalIntegrable _ _)
      (hCont1.intervalIntegrable _ _)
    rw [hBoundR.1, hBoundL.1, mul_zero, mul_zero, sub_self, zero_sub] at hEq
    have hEq' : (∫ z in (-R₀)..R₀, deriv g.onReal z * modeOscIm x c z) =
        ∫ z in (-R₀)..R₀, x * (g.onReal z * modeOscRe x c z) := by
      calc
        (∫ z in (-R₀)..R₀, deriv g.onReal z * modeOscIm x c z)
            = ∫ z in (-R₀)..R₀, modeOscIm x c z * deriv g.onReal z :=
              intervalIntegral.integral_congr fun z _ => mul_comm _ _
        _ = -(∫ z in (-R₀)..R₀, (-x * modeOscRe x c z) * g.onReal z) := hEq
        _ = ∫ z in (-R₀)..R₀, -((-x * modeOscRe x c z) * g.onReal z) :=
              (intervalIntegral.integral_neg).symm
        _ = ∫ z in (-R₀)..R₀, x * (g.onReal z * modeOscRe x c z) :=
              intervalIntegral.integral_congr fun z _ => by ring
    rw [hEq', intervalIntegral.integral_const_mul]
  have hIBP2 : (∫ z in (-R₀)..R₀, deriv (deriv g.onReal) z * modeOscRe x c z) =
      -(x ^ 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z := by
    have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R₀) (b := R₀)
      (fun z _ => hasDerivAt_modeOscRe x c z)
      (fun z _ => (hDiff2 z).hasDerivAt)
      ((continuous_const.mul hContIm).intervalIntegrable _ _)
      (hCont2.intervalIntegrable _ _)
    rw [hBoundR.2.1, hBoundL.2.1, mul_zero, mul_zero, sub_self, zero_sub] at hEq
    have hEq' : (∫ z in (-R₀)..R₀, deriv (deriv g.onReal) z * modeOscRe x c z) =
        -(x * ∫ z in (-R₀)..R₀, deriv g.onReal z * modeOscIm x c z) := by
      calc
        (∫ z in (-R₀)..R₀, deriv (deriv g.onReal) z * modeOscRe x c z)
            = ∫ z in (-R₀)..R₀, modeOscRe x c z * deriv (deriv g.onReal) z :=
              intervalIntegral.integral_congr fun z _ => mul_comm _ _
        _ = -(∫ z in (-R₀)..R₀, (x * modeOscIm x c z) * deriv g.onReal z) := hEq
        _ = -(∫ z in (-R₀)..R₀, x * (deriv g.onReal z * modeOscIm x c z)) := by
              congr 1; exact intervalIntegral.integral_congr fun z _ => by ring
        _ = -(x * ∫ z in (-R₀)..R₀, deriv g.onReal z * modeOscIm x c z) := by
              rw [intervalIntegral.integral_const_mul]
    rw [hEq', hIBP1]
    ring
  let rad := Lemma04Ansatz.radialVelocity x (unitC₁ x) (unitP₁ x) 1
  let ax := Lemma04Ansatz.axialVelocityAmplitude x (unitC₁ x) (unitP₁ x) 1
  have hInt0 : IntervalIntegrable (fun z => g.onReal z * modeOscRe x c z * rad) volume (-R₀) R₀ :=
    ((hCont0.mul hContRe).mul continuous_const).intervalIntegrable _ _
  have hInt2 : IntervalIntegrable
      (fun z => deriv (deriv g.onReal) z * modeOscRe x c z * rad) volume (-R₀) R₀ :=
    ((hCont2.mul hContRe).mul continuous_const).intervalIntegrable _ _
  have hIntAx : IntervalIntegrable
      (fun z => (3 * e) * deriv g.onReal z * (modeOscIm x c z * ax)) volume (-R₀) R₀ :=
    (((continuous_const.mul hCont1).mul (hContIm.mul continuous_const))).intervalIntegrable _ _
  have hSplit :
      (∫ z in (-R₀)..R₀,
        (g_r.onReal z * (modeOscRe x c z * rad) + g_z.val.onReal z * (modeOscIm x c z * ax))) =
        (∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z * rad) +
          (∫ z in (-R₀)..R₀, deriv (deriv g.onReal) z * modeOscRe x c z * rad) +
          (∫ z in (-R₀)..R₀, (3 * e) * deriv g.onReal z * (modeOscIm x c z * ax)) := by
    have hCong :
        (∫ z in (-R₀)..R₀,
          (g_r.onReal z * (modeOscRe x c z * rad) + g_z.val.onReal z * (modeOscIm x c z * ax))) =
          ∫ z in (-R₀)..R₀,
            ((g.onReal z * modeOscRe x c z * rad + deriv (deriv g.onReal) z * modeOscRe x c z * rad) +
              (3 * e) * deriv g.onReal z * (modeOscIm x c z * ax)) := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [hg_r z, hg_z z]
      ring
    rw [hCong, intervalIntegral.integral_add (hInt0.add hInt2) hIntAx,
      intervalIntegral.integral_add hInt0 hInt2]
  have hT0 : (∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z * rad) =
      rad * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z :=
    (intervalIntegral.integral_mul_const rad (fun z => g.onReal z * modeOscRe x c z)).trans
      (mul_comm _ _)
  have hT2 : (∫ z in (-R₀)..R₀, deriv (deriv g.onReal) z * modeOscRe x c z * rad) =
      rad * (-(x ^ 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z) := by
    rw [intervalIntegral.integral_mul_const rad
      (fun z => deriv (deriv g.onReal) z * modeOscRe x c z), mul_comm _ rad, hIBP2]
  have hTAx : (∫ z in (-R₀)..R₀, (3 * e) * deriv g.onReal z * (modeOscIm x c z * ax)) =
      (3 * e * ax) * (x * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z) := by
    have hEqAx : (fun z => (3 * e) * deriv g.onReal z * (modeOscIm x c z * ax)) =
        fun z => (3 * e * ax) * (deriv g.onReal z * modeOscIm x c z) := by
      funext z; ring
    rw [hEqAx, intervalIntegral.integral_const_mul, hIBP1]
  have hRadTr := unit_radial_trace hx
  have hAxTr := unit_axial_trace hx e
  change (∫ z in (-R₀)..R₀,
      (g_r.onReal z * (modeOscRe x c z * rad) + g_z.val.onReal z * (modeOscIm x c z * ax))) -
      (e / 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z =
      (cylinderOmega x (besselI0 x) (besselI1 x) +
        e * (cylinderBe x (besselI0 x) (besselI1 x) - 1 / 2)) *
        ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z
  rw [hSplit, hT0, hT2, hTAx]
  calc
    rad * (∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z) +
        rad * (-(x ^ 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z) +
        (3 * e * ax) * (x * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z) -
        (e / 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z
        = ((1 - x ^ 2) * rad + (3 * e * x * ax - e / 2)) *
            ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z := by ring
    _ = (cylinderOmega x (besselI0 x) (besselI1 x) +
          e * (cylinderBe x (besselI0 x) (besselI1 x) - 1 / 2)) *
          ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe x c z := by
          rw [hRadTr, hAxTr]; ring

private lemma continuousOn_modeVel_meridian (φ : SchwartzMap ℝ ℂ) {a : ℝ} (b : ℝ) (ha : 0 < a)
    (R₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => modeVel (2 * Real.pi * p.2) (φ p.2) (meridianPoint 1 p.1))
      (Icc (-R₀) R₀ ×ˢ Icc a b) := by
  have hMer1Cont : Continuous (fun z : ℝ => meridianPoint 1 z) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  change ContinuousOn
    ((Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)) ∘
      (fun p : ℝ × ℝ => (p.2, meridianPoint 1 p.1))) (Icc (-R₀) R₀ ×ˢ Icc a b)
  refine (contDiffOn_modeVel_schwartz φ).continuousOn.comp
    (continuous_snd.prodMk (hMer1Cont.comp continuous_fst)).continuousOn ?_
  intro p hp
  exact ⟨lt_of_lt_of_le ha hp.2.1, trivial⟩

private lemma wall_ibp_identity {σ M : ℝ} (hM : 1 ≤ M) (g : WindowPerturbation σ M)
    (e : ℝ) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (hg_r : ∀ z : ℝ, g_r.onReal z = g.onReal z + deriv (deriv g.onReal) z)
    (g_z : ZeroMeanLineSupportedHolder σ M)
    (hg_z : ∀ z : ℝ, g_z.val.onReal z = (3 * e) * deriv g.onReal z)
    (φ : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    (∫ z : ℝ, (g_r.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
        g_z.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2)) -
      ∫ z : ℝ, ((𝓕 (φ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z) =
      ∫ z : ℝ, g.onReal z * ((𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z).re := by
  let R₀ : ℝ := M + 2
  have hR₀_le : -R₀ ≤ R₀ := by dsimp [R₀]; linarith
  have hOut_gr {z : ℝ} (hz : z ∉ Ioc (-R₀) R₀) : g_r.onReal z = 0 := by
    apply g_r.zero_of_not_mem
    rintro ⟨hl, hr⟩
    apply hz
    exact ⟨by dsimp [R₀]; linarith, by dsimp [R₀]; linarith⟩
  have hOut_gz {z : ℝ} (hz : z ∉ Ioc (-R₀) R₀) : g_z.val.onReal z = 0 := by
    apply g_z.val.zero_of_not_mem
    rintro ⟨hl, hr⟩
    apply hz
    exact ⟨by dsimp [R₀]; linarith, by dsimp [R₀]; linarith⟩
  have hOut_g {z : ℝ} (hz : z ∉ Ioc (-R₀) R₀) : g.onReal z = 0 := by
    apply g.zero_of_not_mem
    rintro ⟨hl, hr⟩
    apply hz
    exact ⟨by dsimp [R₀]; linarith, by dsimp [R₀]; linarith⟩
  have hMer1Cont : Continuous (fun z : ℝ => meridianPoint 1 z) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have hModeVelCont := continuousOn_modeVel_meridian φ b ha R₀
  have hSV0 (z : ℝ) : (synthVel φ a b (meridianPoint 1 z)) 0 =
      ∫ ξ in a..b, modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
        Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
          (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1 := by
    unfold synthVel
    have hCont : ContinuousOn
        (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) (Icc a b) := by
      change ContinuousOn
        ((Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)) ∘
          (fun ξ : ℝ => (ξ, meridianPoint 1 z))) (Icc a b)
      refine (contDiffOn_modeVel_schwartz φ).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn ?_
      intro ξ hξ
      exact ⟨lt_of_lt_of_le ha hξ.1, trivial⟩
    have hInt : IntervalIntegrable
        (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) volume a b :=
      hCont.intervalIntegrable_of_Icc hab
    change (EuclideanSpace.proj (𝕜 := ℝ) 0)
        (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) = _
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) 0).intervalIntegral_comp_comm hInt]
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hx : 2 * Real.pi * ξ ≠ 0 := by
      have : 0 < ξ := lt_of_lt_of_le ha hξ.1
      positivity
    simp [modeVel_meridian hx (φ ξ) z]
  have hSV2 (z : ℝ) : (synthVel φ a b (meridianPoint 1 z)) 2 =
      ∫ ξ in a..b, modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
        Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
          (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1 := by
    unfold synthVel
    have hCont : ContinuousOn
        (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) (Icc a b) := by
      change ContinuousOn
        ((Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)) ∘
          (fun ξ : ℝ => (ξ, meridianPoint 1 z))) (Icc a b)
      refine (contDiffOn_modeVel_schwartz φ).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn ?_
      intro ξ hξ
      exact ⟨lt_of_lt_of_le ha hξ.1, trivial⟩
    have hInt : IntervalIntegrable
        (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) volume a b :=
      hCont.intervalIntegrable_of_Icc hab
    change (EuclideanSpace.proj (𝕜 := ℝ) 2)
        (∫ ξ in a..b, modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) = _
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) 2).intervalIntegral_comp_comm hInt]
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hx : 2 * Real.pi * ξ ≠ 0 := by
      have : 0 < ξ := lt_of_lt_of_le ha hξ.1
      positivity
    simp [modeVel_meridian hx (φ ξ) z]
  let K : ℝ → ℝ → ℝ := fun z ξ =>
    (g_r.onReal z * (modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
        Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
          (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1) +
      g_z.val.onReal z * (modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
        Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
          (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1)) -
      (e / 2) * (g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z)
  have hKCont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc (-R₀) R₀ ×ˢ Icc a b) := by
    have h0Cont : ContinuousOn (fun p : ℝ × ℝ =>
        modeOscRe (2 * Real.pi * p.2) (φ p.2) p.1 *
          Lemma04Ansatz.radialVelocity (2 * Real.pi * p.2)
            (unitC₁ (2 * Real.pi * p.2)) (unitP₁ (2 * Real.pi * p.2)) 1)
        (Icc (-R₀) R₀ ×ˢ Icc a b) := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hModeVelCont).congr
        fun p hp => ?_
      have hx : 2 * Real.pi * p.2 ≠ 0 := by
        have : 0 < p.2 := lt_of_lt_of_le ha hp.2.1
        positivity
      simp [modeVel_meridian hx (φ p.2) p.1]
    have h2Cont : ContinuousOn (fun p : ℝ × ℝ =>
        modeOscIm (2 * Real.pi * p.2) (φ p.2) p.1 *
          Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * p.2)
            (unitC₁ (2 * Real.pi * p.2)) (unitP₁ (2 * Real.pi * p.2)) 1)
        (Icc (-R₀) R₀ ×ˢ Icc a b) := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hModeVelCont).congr
        fun p hp => ?_
      have hx : 2 * Real.pi * p.2 ≠ 0 := by
        have : 0 < p.2 := lt_of_lt_of_le ha hp.2.1
        positivity
      simp [modeVel_meridian hx (φ p.2) p.1]
    have hOscReCont : Continuous (fun p : ℝ × ℝ => modeOscRe (2 * Real.pi * p.2) (φ p.2) p.1) := by
      have hEq : (fun p : ℝ × ℝ => modeOscRe (2 * Real.pi * p.2) (φ p.2) p.1) =
          fun p => (φ p.2).re * Real.cos (2 * Real.pi * p.2 * p.1) +
            (φ p.2).im * Real.sin (2 * Real.pi * p.2 * p.1) := by
        funext p; exact modeOscRe_eq _ _ _
      rw [hEq]
      exact ((Complex.continuous_re.comp (φ.continuous.comp continuous_snd)).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst))).add
        ((Complex.continuous_im.comp (φ.continuous.comp continuous_snd)).mul
          (Real.continuous_sin.comp ((continuous_const.mul continuous_snd).mul continuous_fst)))
    have hgrC : Continuous (fun p : ℝ × ℝ => g_r.onReal p.1) :=
      g_r.val.contDiff.continuous.comp continuous_fst
    have hgzC : Continuous (fun p : ℝ × ℝ => g_z.val.onReal p.1) :=
      g_z.val.val.contDiff.continuous.comp continuous_fst
    have hgC : Continuous (fun p : ℝ × ℝ => g.onReal p.1) :=
      g.val.contDiff.continuous.comp continuous_fst
    exact ((hgrC.continuousOn.mul h0Cont).add (hgzC.continuousOn.mul h2Cont)).sub
      ((continuous_const.mul (hgC.mul hOscReCont)).continuousOn)
  have hLHS_box1 :
      (∫ z : ℝ, (g_r.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          g_z.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2)) =
        ∫ z in (-R₀)..R₀, (g_r.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          g_z.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) := by
    rw [intervalIntegral.integral_of_le hR₀_le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [hOut_gr hz, hOut_gz hz, zero_mul, zero_mul, add_zero]
  have hLHS_box2 :
      (∫ z : ℝ, ((𝓕 (φ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z)) =
        ∫ z in (-R₀)..R₀, ((𝓕 (φ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z) := by
    rw [intervalIntegral.integral_of_le hR₀_le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [hOut_g hz, mul_zero, mul_zero]
  have hLHS_sub :
      (∫ z : ℝ, (g_r.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          g_z.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2)) -
        ∫ z : ℝ, ((𝓕 (φ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z) =
        ∫ z in (-R₀)..R₀, ∫ ξ in a..b, K z ξ := by
    rw [hLHS_box1, hLHS_box2]
    have h0Int (z : ℝ) : IntervalIntegrable
        (fun ξ => g_r.onReal z * (modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
          Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
            (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1))
        volume a b := by
      have hCont0z : ContinuousOn
          (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) (Icc a b) := by
        change ContinuousOn
          ((Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)) ∘
            (fun ξ : ℝ => (ξ, meridianPoint 1 z))) (Icc a b)
        refine (contDiffOn_modeVel_schwartz φ).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn ?_
        intro ξ hξ; exact ⟨lt_of_lt_of_le ha hξ.1, trivial⟩
      have hC0 : ContinuousOn (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
          Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
            (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1) (Icc a b) := by
        refine ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hCont0z).congr
          fun ξ hξ => ?_
        have hx : 2 * Real.pi * ξ ≠ 0 := by
          have : 0 < ξ := lt_of_lt_of_le ha hξ.1
          positivity
        simp [modeVel_meridian hx (φ ξ) z]
      exact (continuousOn_const.mul hC0).intervalIntegrable_of_Icc hab
    have h2Int (z : ℝ) : IntervalIntegrable
        (fun ξ => g_z.val.onReal z * (modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
          Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
            (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1))
        volume a b := by
      have hCont2z : ContinuousOn
          (fun ξ : ℝ => modeVel (2 * Real.pi * ξ) (φ ξ) (meridianPoint 1 z)) (Icc a b) := by
        change ContinuousOn
          ((Function.uncurry (fun ξ y => modeVel (2 * Real.pi * ξ) (φ ξ) y)) ∘
            (fun ξ : ℝ => (ξ, meridianPoint 1 z))) (Icc a b)
        refine (contDiffOn_modeVel_schwartz φ).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn ?_
        intro ξ hξ; exact ⟨lt_of_lt_of_le ha hξ.1, trivial⟩
      have hC2 : ContinuousOn (fun ξ => modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
          Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
            (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1) (Icc a b) := by
        refine ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hCont2z).congr
          fun ξ hξ => ?_
        have hx : 2 * Real.pi * ξ ≠ 0 := by
          have : 0 < ξ := lt_of_lt_of_le ha hξ.1
          positivity
        simp [modeVel_meridian hx (φ ξ) z]
      exact (continuousOn_const.mul hC2).intervalIntegrable_of_Icc hab
    have hReInt (z : ℝ) : IntervalIntegrable
        (fun ξ => (e / 2) * (g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z)) volume a b := by
      have hOsc : Continuous (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z) := by
        have hEq : (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z) =
            fun ξ => (φ ξ).re * Real.cos (2 * Real.pi * ξ * z) +
              (φ ξ).im * Real.sin (2 * Real.pi * ξ * z) := funext fun ξ => modeOscRe_eq _ _ _
        rw [hEq]
        exact ((Complex.continuous_re.comp φ.continuous).mul
            (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const))).add
          ((Complex.continuous_im.comp φ.continuous).mul
            (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)))
      exact (continuous_const.mul (continuous_const.mul hOsc)).intervalIntegrable a b
    have hSVCont : Continuous (fun z : ℝ => synthVel φ a b (meridianPoint 1 z)) :=
      (contDiff_synthVel φ ha hab).continuous.comp hMer1Cont
    have hIn1 : IntervalIntegrable
        (fun z : ℝ => g_r.onReal z * (synthVel φ a b (meridianPoint 1 z)) 0 +
          g_z.val.onReal z * (synthVel φ a b (meridianPoint 1 z)) 2) volume (-R₀) R₀ :=
      ((g_r.val.contDiff.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hSVCont)).add
        (g_z.val.val.contDiff.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hSVCont))).intervalIntegrable
        (-R₀) R₀
    have hIn2 : IntervalIntegrable
        (fun z : ℝ => ((𝓕 (φ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z)) volume (-R₀) R₀ :=
      ((Complex.continuous_re.comp (𝓕 φ).continuous).mul
        (continuous_const.mul g.val.contDiff.continuous)).intervalIntegrable (-R₀) R₀
    rw [← intervalIntegral.integral_sub hIn1 hIn2]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [hSV0 z, hSV2 z, ← intervalIntegral_modeOscRe_eq_re_fourier φ hab hSupp z,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    have hSub02 :
        (∫ ξ in a..b, g_r.onReal z * (modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
            Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
              (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1)) +
          (∫ ξ in a..b, g_z.val.onReal z * (modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
            Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
              (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1)) -
          (∫ ξ in a..b, modeOscRe (2 * Real.pi * ξ) (φ ξ) z * ((e / 2) * g.onReal z)) =
          ∫ ξ in a..b, K z ξ := by
      rw [← intervalIntegral.integral_add (h0Int z) (h2Int z),
        ← intervalIntegral.integral_sub ((h0Int z).add (h2Int z)) (hReInt' z)]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      dsimp only [K]
      ring
    exact hSub02
  let μz : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (-R₀) R₀)
  let μξ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc a b)
  have hFinZ : IsFiniteMeasure μz :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hFinΞ : IsFiniteMeasure μξ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hBoxMeas : MeasurableSet (Icc (-R₀) R₀ ×ˢ Icc a b) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hBoxMem : ∀ᵐ p ∂(μz.prod μξ), p ∈ Icc (-R₀) R₀ ×ˢ Icc a b :=
    (Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)).and
      (Measure.quasiMeasurePreserving_snd.ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h))
  have hKInt : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (μz.prod μξ) := by
    have hRes : (μz.prod μξ).restrict (Icc (-R₀) R₀ ×ˢ Icc a b) = μz.prod μξ :=
      Measure.restrict_eq_self_of_ae_mem hBoxMem
    have hMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2) (μz.prod μξ) := by
      rw [← hRes]
      exact hKCont.aestronglyMeasurable hBoxMeas
    obtain ⟨Mbd, hMbd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKCont
    exact Integrable.of_bound hMeas Mbd (hBoxMem.mono fun p hp => hMbd p hp)
  have hSwap1 : (∫ z in (-R₀)..R₀, ∫ ξ in a..b, K z ξ) =
      ∫ ξ in a..b, ∫ z in (-R₀)..R₀, K z ξ := by
    simp_rw [intervalIntegral.integral_of_le hR₀_le, intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_integral_swap hKInt
  have hm : (cylinderAngularSymbol 1 e).HasTemperateGrowth :=
    cylinderAngularSymbol_temperate (abs_nonneg e) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) le_rfl
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ
  have hψCoe : (ψ : ℝ → ℂ) = fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ := by
    funext ξ
    simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hSuppψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo a b := by
    have hSub : Function.support (ψ : ℝ → ℂ) ⊆ Function.support (φ : ℝ → ℂ) := by
      intro ξ hξ hφ0
      apply hξ
      rw [congrFun hψCoe ξ, hφ0, mul_zero]
    exact (closure_mono hSub).trans hSupp
  have hModEq : (∫ ξ in a..b, ∫ z in (-R₀)..R₀, K z ξ) =
      ∫ ξ in a..b, ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe (2 * Real.pi * ξ) (ψ ξ) z := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le hab] at hξ
    have hxPos : 0 < 2 * Real.pi * ξ := by
      have : 0 < ξ := lt_of_lt_of_le ha hξ.1
      positivity
    have hK_split : (∫ z in (-R₀)..R₀, K z ξ) =
        (∫ z in (-R₀)..R₀,
          (g_r.onReal z * (modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
              Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
                (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1) +
            g_z.val.onReal z * (modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
              Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
                (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1))) -
          (e / 2) * ∫ z in (-R₀)..R₀, g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z := by
      have hCont1 : Continuous (fun z =>
          g_r.onReal z * (modeOscRe (2 * Real.pi * ξ) (φ ξ) z *
              Lemma04Ansatz.radialVelocity (2 * Real.pi * ξ)
                (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1) +
            g_z.val.onReal z * (modeOscIm (2 * Real.pi * ξ) (φ ξ) z *
              Lemma04Ansatz.axialVelocityAmplitude (2 * Real.pi * ξ)
                (unitC₁ (2 * Real.pi * ξ)) (unitP₁ (2 * Real.pi * ξ)) 1)) := by
        have hCRe : Continuous (modeOscRe (2 * Real.pi * ξ) (φ ξ)) :=
          continuous_iff_continuousAt.mpr fun z => (hasDerivAt_modeOscRe _ _ z).continuousAt
        have hCIm : Continuous (modeOscIm (2 * Real.pi * ξ) (φ ξ)) :=
          continuous_iff_continuousAt.mpr fun z => (hasDerivAt_modeOscIm _ _ z).continuousAt
        exact ((g_r.val.contDiff.continuous.mul (hCRe.mul continuous_const)).add
          (g_z.val.val.contDiff.continuous.mul (hCIm.mul continuous_const)))
      have hCont2 : Continuous (fun z => g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z) :=
        g.val.contDiff.continuous.mul
          (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_modeOscRe _ _ z).continuousAt)
      have hCont2' : Continuous
          (fun z => (e / 2) * (g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z)) :=
        continuous_const.mul hCont2
      have hSub := intervalIntegral.integral_sub (hCont1.intervalIntegrable (μ := volume) (-R₀) R₀)
        (hCont2'.intervalIntegrable (μ := volume) (-R₀) R₀)
      rw [intervalIntegral.integral_const_mul] at hSub
      exact hSub
    rw [hK_split, mode_ibp_meridian hM g e g_r hg_r g_z hg_z hxPos (φ ξ),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    let mξ : ℝ := cylinderOmega (2 * Real.pi * ξ) (besselI0 (2 * Real.pi * ξ))
        (besselI1 (2 * Real.pi * ξ)) +
      e * (cylinderBe (2 * Real.pi * ξ) (besselI0 (2 * Real.pi * ξ))
        (besselI1 (2 * Real.pi * ξ)) - 1 / 2)
    have hSymEq : cylinderAngularSymbol 1 e ξ = (mξ : ℂ) := by
      rw [cylinderAngularSymbol,
        DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted,
        pow_zero, one_mul,
        Lemma04Strip.cylinderMultiplier_ofReal (by norm_num : (1 : ℝ) ≠ 0) hxPos.ne' e]
      simp only [inv_one, one_mul, mξ]
    have hOscMul : mξ * modeOscRe (2 * Real.pi * ξ) (φ ξ) z =
        modeOscRe (2 * Real.pi * ξ) (ψ ξ) z := by
      have hψx : ψ ξ = (mξ : ℂ) * φ ξ := by rw [← hSymEq, ← congrFun hψCoe ξ]
      rw [hψx, modeOscRe_eq, modeOscRe_eq, Complex.mul_re, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [← hOscMul]
    change mξ * (g.onReal z * modeOscRe (2 * Real.pi * ξ) (φ ξ) z) =
      g.onReal z * (mξ * modeOscRe (2 * Real.pi * ξ) (φ ξ) z)
    ring
  let K₂ : ℝ → ℝ → ℝ := fun z ξ => g.onReal z * modeOscRe (2 * Real.pi * ξ) (ψ ξ) z
  have hK₂Cont : Continuous (fun p : ℝ × ℝ => K₂ p.1 p.2) := by
    have hOsc : Continuous (fun p : ℝ × ℝ => modeOscRe (2 * Real.pi * p.2) (ψ p.2) p.1) := by
      have hEq : (fun p : ℝ × ℝ => modeOscRe (2 * Real.pi * p.2) (ψ p.2) p.1) =
          fun p => (ψ p.2).re * Real.cos (2 * Real.pi * p.2 * p.1) +
            (ψ p.2).im * Real.sin (2 * Real.pi * p.2 * p.1) := funext fun p => modeOscRe_eq _ _ _
      rw [hEq]
      exact ((Complex.continuous_re.comp (ψ.continuous.comp continuous_snd)).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst))).add
        ((Complex.continuous_im.comp (ψ.continuous.comp continuous_snd)).mul
          (Real.continuous_sin.comp ((continuous_const.mul continuous_snd).mul continuous_fst)))
    exact (g.val.contDiff.continuous.comp continuous_fst).mul hOsc
  have hK₂Int : Integrable (fun p : ℝ × ℝ => K₂ p.1 p.2) (μz.prod μξ) := by
    have hRes : (μz.prod μξ).restrict (Icc (-R₀) R₀ ×ˢ Icc a b) = μz.prod μξ :=
      Measure.restrict_eq_self_of_ae_mem hBoxMem
    have hMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K₂ p.1 p.2) (μz.prod μξ) := by
      rw [← hRes]
      exact (hK₂Cont.continuousOn).aestronglyMeasurable hBoxMeas
    obtain ⟨Mbd, hMbd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hK₂Cont.continuousOn
    exact Integrable.of_bound hMeas Mbd (hBoxMem.mono fun p hp => hMbd p hp)
  have hSwap2 : (∫ ξ in a..b, ∫ z in (-R₀)..R₀, K₂ z ξ) =
      ∫ z in (-R₀)..R₀, ∫ ξ in a..b, K₂ z ξ := by
    simp_rw [intervalIntegral.integral_of_le hR₀_le, intervalIntegral.integral_of_le hab]
    exact (MeasureTheory.integral_integral_swap hK₂Int).symm
  have hRHS_box : (∫ z in (-R₀)..R₀, ∫ ξ in a..b, K₂ z ξ) =
      ∫ z : ℝ, g.onReal z * ((𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z).re := by
    have hInEq : (∫ z in (-R₀)..R₀, ∫ ξ in a..b, K₂ z ξ) =
        ∫ z in (-R₀)..R₀, g.onReal z * ((𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z).re := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp only [K₂]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_modeOscRe_eq_re_fourier ψ hab hSuppψ z, hψCoe]
    rw [hInEq, intervalIntegral.integral_of_le hR₀_le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [hOut_g hz, zero_mul]
  exact hLHS_sub.trans (hSwap1.trans (hModEq.trans (hSwap2.trans hRHS_box)))
  where
    hReInt' (z : ℝ) : IntervalIntegrable
        (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z * ((e / 2) * g.onReal z)) volume a b := by
      have hOsc : Continuous (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z) := by
        have hEq : (fun ξ => modeOscRe (2 * Real.pi * ξ) (φ ξ) z) =
            fun ξ => (φ ξ).re * Real.cos (2 * Real.pi * ξ * z) +
              (φ ξ).im * Real.sin (2 * Real.pi * ξ * z) := funext fun ξ => modeOscRe_eq _ _ _
        rw [hEq]
        exact ((Complex.continuous_re.comp φ.continuous).mul
            (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const))).add
          ((Complex.continuous_im.comp φ.continuous).mul
            (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)))
      exact (hOsc.mul continuous_const).intervalIntegrable a b

private lemma posFreq_cylinderMultiplier_identity {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) (g : WindowPerturbation σ M)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (φ : SchwartzMap ℝ ℂ)
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b) :
    let dVg := fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 g
    (∫ z : ℝ, (dVg.onReal z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
      ∫ z : ℝ, (g.onReal z : ℂ) *
        (𝓕 (fun ξ => cylinderAngularSymbol 1 (backgroundStrain 1 T) ξ * φ ξ)) z := by
  intro dVg
  let e := backgroundStrain 1 T
  obtain ⟨g_r, g_z, hg_r, hg_z, hdVg⟩ := fderiv_unitVelocityOp_zero_formula hσ₀ hσ₁ hM L T g
  change dVg = L.linWallTrace (0, 0, g_r, g_z) - (e / 2) • wpToVel hσ₀.le hσ₁.le g at hdVg
  have hdVgOnReal (z : ℝ) :
      dVg.onReal z = (L.linWallTrace (0, 0, g_r, g_z)).onReal z - (e / 2) * g.onReal z := by
    rw [hdVg]
    change (L.linWallTrace (0, 0, g_r, g_z)).onReal z -
      (e / 2) * (wpToVel hσ₀.le hσ₁.le g).onReal z = _
    congr 1
  let y₀ : Prop01O2DataSpace σ M := (0, 0, g_r, g_z)
  obtain ⟨Cu, hCu, hBdU⟩ := linVel_linear_growth L y₀
  have hWallBdd (z : ℝ) : |(L.linWallTrace y₀).onReal z| ≤ Cu * (1 + |z|) := by
    rw [L.wallTrace_onReal y₀ z]
    have hM1 : meridianPoint 1 z ∈ cylinderClosure :=
      meridianPoint_mem_cylinderClosure_cyl zero_le_one le_rfl z
    calc
      |(L.linVel y₀ (meridianPoint 1 z)) 0| ≤ ‖L.linVel y₀ (meridianPoint 1 z)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ (0 : Fin 3))
      _ ≤ Cu * (1 + |(meridianPoint 1 z) 2|) := hBdU _ hM1
      _ = Cu * (1 + |z|) := by simp [meridianPoint]
  have hRealPair (χ : SchwartzMap ℝ ℂ) (hSuppχ : tsupport (χ : ℝ → ℂ) ⊆ Ioo a b) :
      (∫ z : ℝ, dVg.onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re) =
        ∫ z : ℝ, g.onReal z * ((𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * χ ξ)) z).re := by
    have hEq1 : (∫ z : ℝ, (L.linWallTrace y₀).onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re) =
        ∫ z : ℝ, (g_r.onReal z * (synthVel χ a b (meridianPoint 1 z)) 0 +
          g_z.val.onReal z * (synthVel χ a b (meridianPoint 1 z)) 2) := by
      have h1 := weak_tubeTest_synthVel_limit (by linarith : 1 ≤ M) L y₀ rfl rfl χ ha hab hSuppχ
      have h2 := grad_weakDerivative_R_limit L y₀ rfl χ ha hab hSuppχ
      have hEq2Pi :
          (2 * Real.pi * ∫ z : ℝ, ((𝓕 (χ : ℝ → ℂ)) z).re * (L.linWallTrace y₀).onReal z) =
            2 * Real.pi * ∫ z : ℝ, (g_r.onReal z * (synthVel χ a b (meridianPoint 1 z)) 0 +
              g_z.val.onReal z * (synthVel χ a b (meridianPoint 1 z)) 2) :=
        h2.symm.trans h1
      have hEqSwap := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hEq2Pi
      calc
        (∫ z : ℝ, (L.linWallTrace y₀).onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re)
            = ∫ z : ℝ, ((𝓕 (χ : ℝ → ℂ)) z).re * (L.linWallTrace y₀).onReal z :=
              integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
        _ = _ := hEqSwap
    have hFχ_pow : Integrable (fun z : ℝ => |z| * ‖(𝓕 (χ : ℝ → ℂ)) z‖) volume := by
      convert (𝓕 χ).integrable_pow_mul volume 1 using 2 with z
      rw [pow_one, Real.norm_eq_abs, SchwartzMap.fourier_coe]
    have hFχ_int : Integrable (fun z : ℝ => ‖(𝓕 (χ : ℝ → ℂ)) z‖) volume := by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 χ).integrable.norm
    have hBndInt : Integrable (fun z : ℝ => Cu * ((1 + |z|) * ‖(𝓕 (χ : ℝ → ℂ)) z‖)) volume :=
      ((hFχ_int.add hFχ_pow).congr (Eventually.of_forall fun z => by dsimp; ring)).const_mul Cu
    have hIntWall :
        Integrable (fun z : ℝ => (L.linWallTrace y₀).onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re) volume := by
      refine hBndInt.mono
        (((L.linWallTrace y₀).contDiff.continuous.mul
          (Complex.continuous_re.comp (𝓕 χ).continuous)).aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg
        (mul_nonneg hCu (mul_nonneg (by positivity) (norm_nonneg _))), ← mul_assoc]
      exact mul_le_mul (hWallBdd z) (Complex.abs_re_le_norm _) (abs_nonneg _)
        (mul_nonneg hCu (by positivity))
    have hIntG :
        Integrable (fun z : ℝ => ((e / 2) * g.onReal z) * ((𝓕 (χ : ℝ → ℂ)) z).re) volume := by
      refine (hFχ_int.const_mul (|e / 2| * ‖g‖)).mono
        (((continuous_const.mul g.val.contDiff.continuous).mul
          (Complex.continuous_re.comp (𝓕 χ).continuous)).aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (g.val.abs_apply_le z) (abs_nonneg _))
        (Complex.abs_re_le_norm _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    calc
      (∫ z : ℝ, dVg.onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re)
          = ∫ z : ℝ, ((L.linWallTrace y₀).onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re -
              ((e / 2) * g.onReal z) * ((𝓕 (χ : ℝ → ℂ)) z).re) := by
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              dsimp only
              rw [hdVgOnReal z]
              ring
      _ = (∫ z : ℝ, (L.linWallTrace y₀).onReal z * ((𝓕 (χ : ℝ → ℂ)) z).re) -
            ∫ z : ℝ, ((e / 2) * g.onReal z) * ((𝓕 (χ : ℝ → ℂ)) z).re :=
            integral_sub hIntWall hIntG
      _ = (∫ z : ℝ, (g_r.onReal z * (synthVel χ a b (meridianPoint 1 z)) 0 +
              g_z.val.onReal z * (synthVel χ a b (meridianPoint 1 z)) 2)) -
            ∫ z : ℝ, ((𝓕 (χ : ℝ → ℂ)) z).re * ((e / 2) * g.onReal z) := by
              rw [hEq1]
              congr 1
              exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      _ = ∫ z : ℝ, g.onReal z * ((𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * χ ξ)) z).re :=
            wall_ibp_identity hM g e g_r hg_r g_z hg_z χ ha hab hSuppχ
  have hm : (cylinderAngularSymbol 1 e).HasTemperateGrowth :=
    cylinderAngularSymbol_temperate (abs_nonneg e) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) le_rfl
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ
  have hψCoe : (ψ : ℝ → ℂ) = fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ := by
    funext ξ; simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  let χI : SchwartzMap ℝ ℂ := (-Complex.I) • φ
  have hSuppI : tsupport (χI : ℝ → ℂ) ⊆ Ioo a b := by
    have hSub : Function.support (χI : ℝ → ℂ) ⊆ Function.support (φ : ℝ → ℂ) := by
      intro ξ hξ h0
      apply hξ
      change (-Complex.I) • φ ξ = 0
      rw [h0, smul_zero]
    exact (closure_mono hSub).trans hSupp
  have hFourierI (z : ℝ) : (𝓕 (χI : ℝ → ℂ)) z = (-Complex.I) * (𝓕 (φ : ℝ → ℂ)) z := by
    rw [Real.fourier_eq', Real.fourier_eq']
    have hEq : (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • χI ξ) =
        fun ξ => (-Complex.I) * (Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • φ ξ) := by
      funext ξ
      change Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • ((-Complex.I) * φ ξ) = _
      rw [smul_eq_mul, smul_eq_mul]
      ring
    rw [hEq, integral_const_mul]
  have hFourierMulI (z : ℝ) :
      (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * χI ξ)) z =
        (-Complex.I) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z := by
    rw [Real.fourier_eq', Real.fourier_eq']
    have hEq : (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) •
          (cylinderAngularSymbol 1 e ξ * χI ξ)) =
        fun ξ => (-Complex.I) * (Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) •
          (cylinderAngularSymbol 1 e ξ * φ ξ)) := by
      funext ξ
      change Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) •
          (cylinderAngularSymbol 1 e ξ * ((-Complex.I) * φ ξ)) = _
      rw [smul_eq_mul, smul_eq_mul]
      ring
    rw [hEq, integral_const_mul]
  have hIntL : Integrable (fun z : ℝ => (dVg.onReal z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) volume := by
    have hFφ_int : Integrable (fun z : ℝ => ‖(𝓕 (φ : ℝ → ℂ)) z‖) volume := by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 φ).integrable.norm
    refine (hFφ_int.const_mul ‖dVg‖).mono
      (((Complex.continuous_ofReal.comp dVg.contDiff.continuous).mul (𝓕 φ).continuous).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (dVg.abs_apply_le z) (norm_nonneg _)
  have hIntR : Integrable (fun z : ℝ => (g.onReal z : ℂ) *
      (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) volume := by
    have hFψ_int : Integrable (fun z : ℝ => ‖(𝓕 (ψ : ℝ → ℂ)) z‖) volume := by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 ψ).integrable.norm
    rw [← hψCoe]
    refine (hFψ_int.const_mul ‖g.val‖).mono
      (((Complex.continuous_ofReal.comp g.val.contDiff.continuous).mul
        (𝓕 ψ).continuous).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (g.val.abs_apply_le z) (norm_nonneg _)
  have hRePart :
      Complex.reCLM (∫ z : ℝ, (dVg.onReal z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
        Complex.reCLM (∫ z : ℝ, (g.onReal z : ℂ) *
          (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) := by
    rw [← Complex.reCLM.integral_comp_comm hIntL, ← Complex.reCLM.integral_comp_comm hIntR]
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hRealPair φ hSupp
  have hImPart :
      Complex.imCLM (∫ z : ℝ, (dVg.onReal z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
        Complex.imCLM (∫ z : ℝ, (g.onReal z : ℂ) *
          (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) := by
    rw [← Complex.imCLM.integral_comp_comm hIntL, ← Complex.imCLM.integral_comp_comm hIntR]
    have hI := hRealPair χI hSuppI
    simp_rw [hFourierI, hFourierMulI] at hI
    simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
      Complex.I_im, Complex.mul_re, neg_mul, zero_sub, neg_neg, one_mul] using hI
  exact Complex.ext hRePart hImPart

end BettiAndZeroFreq

section PublicTheorem

/-- Exact identification of the Fréchet derivative of `unitVelocityOp` at `0` with the
cylindrical Stokes Fourier multiplier `cylinderAngularSymbol 1 (backgroundStrain 1 T)`. -/
theorem fderiv_unitVelocityOp_zero_eq_cylinderMultiplier {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) (g : WindowPerturbation σ M) :
    let dVg := fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 g
    Lp.toTemperedDistribution (realProfileLInf dVg.contDiff.continuous dVg.abs_apply_le) =
      lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))
        (Lp.toTemperedDistribution (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le)) := by
  intro dVg
  let e := backgroundStrain 1 T
  obtain ⟨g_r, g_z, _, _, hdVg⟩ := fderiv_unitVelocityOp_zero_formula hσ₀ hσ₁ hM L T g
  have hgSupp : HasCompactSupport g.onReal :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(M + 1)) (b := M + 1))
      fun z hz => by
        by_contra hnot
        exact hz (g.zero_of_not_mem hnot)
  have hgL2 : MemLp g.onReal 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm g.val.contDiff.continuous.aestronglyMeasurable).mpr ?_
    have hgSqSupp : HasCompactSupport (fun z : ℝ => ‖g.onReal z‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(M + 1)) (b := M + 1))
        fun z hz => by
          by_contra hnot
          apply hz
          simp [g.zero_of_not_mem hnot]
    exact (g.val.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport hgSqSupp
  have hWallL2 : MemLp (L.linWallTrace (0, 0, g_r, g_z)).onReal 2 volume := by
    have hC := memLp_linWallTrace_L2 L (0, 0, g_r, g_z)
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.comp_memLp' hC
  have hdVgEq : dVg.onReal = (L.linWallTrace (0, 0, g_r, g_z)).onReal - (e / 2) • g.onReal := by
    funext z
    dsimp only [dVg]
    rw [hdVg]
    change (L.linWallTrace (0, 0, g_r, g_z)).onReal z -
      (e / 2) * (wpToVel hσ₀.le hσ₁.le g).onReal z = _
    congr 1
  have hdVgL2 : MemLp dVg.onReal 2 volume := by
    rw [hdVgEq]
    exact hWallL2.sub (hgL2.const_smul (e / 2))
  exact Prop01CylinderZeroFreq.eq_cylinderMultiplier_of_posFreq_tests e
    dVg.contDiff.continuous dVg.abs_apply_le hdVgL2
    g.val.contDiff.continuous g.val.abs_apply_le hgSupp
    (fun a b ha hab φ hSupp =>
      posFreq_cylinderMultiplier_identity hσ₀ hσ₁ hM L T g a b ha hab φ hSupp)

end PublicTheorem

end

end DropFormation.Manuscript.AppC.Prop01CylinderDerivative