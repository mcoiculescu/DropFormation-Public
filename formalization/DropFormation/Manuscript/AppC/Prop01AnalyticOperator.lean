import DropFormation.Manuscript.AppC.Prop01LinearInverse
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import DropFormation.Manuscript.AppC.Prop01GraphStress
import DropFormation.Manuscript.AppC.Prop01GraphWeakStress
import DropFormation.Manuscript.AppC.Prop01GraphWeakPullback
import DropFormation.Manuscript.AppC.Prop01GraphWallTransport
import DropFormation.Manuscript.AppC.Prop01LinearizedTraction
import DropFormation.Manuscript.AppC.Prop01Perturbation
import DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppD.Lemma02LineProducts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Analytic fixed-point perturbation and graph-operator realization (Prop C.1(a))

For small perturbations `w : WindowPerturbation σ M` on the ball
`‖w‖ < r₀ * (1 + M)^(-(3/2))`, the pulled-back fixed-cylinder Stokes
system `(I + K(w)) y = Load(w)` is solved by Neumann series in the O(2)-equivariant
Banach space `O2Data σ M`. This gives the analytic velocity operator `unitVelocityOp`
with polynomial-in-`(1 + M)` Fréchet derivative bounds of all orders, and realizes the
regular fixed-force capillary solution and `WindowSetting.graphOperator 1 T (1 + w)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01AnalyticOperator

open ContinuousLinearMap Filter MeasureTheory Set Lemma02RadiusSlab
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.Lemma01OrthogonalAction (reflection rotation rotation_real)
open AppB.Lemma01TensorAverage (tensorConjugation tensorConjugation_apply)
open AppD.Lemma02LineProducts (oneProfile toVelocityCLM toVelocityCLM_onReal
  norm_toVelocityCLM_le)
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02RampCancellation (measurableSet_rampSlab rampSlab)
open Lemma02Stress (frobeniusPairing)
open Lemma06Kinematics (sectionAxialMean)
open Lemma03WindowBridge (integral_stretchStress_tubeTest stretchingGradient_eq_stretchGradient
  stretchingVelocity_eq_stretchGradient)
open Prop01CylinderHolder
open Prop01GraphBoundary (axialDensity axialPrimitive axialVector hasDerivAt_axialPrimitive
  normalFactor stretchGradient stretchStress stretchStress_eq_stress
  wallLoad wallNormal wallParam)
open Prop01GraphChange (differential_comp_inverse graphChart graphChart_contDiff
  graphChart_symm_contDiff graphTube inverseDifferential isOpen_graphTube radialDifferential
  radialDifferential_zero radialDifferential_one radialDifferential_two)
open Prop01GraphStress (pulledWeakStress)
open Prop01GraphWallTransport (graphChart_wallParam integral_wallPairing_pullback
  wallPairing_pullback)
open Prop01GraphWeakPullback (pulledWeakDerivative weakDerivative_graphPullback)
open Prop01GraphWeakStress (integral_weakStress_pullback stressOfWeakGradient)
open Prop01LinearInverse
open Prop01LinearizedTraction (radialUnit)
open Prop01Perturbation (perturbationRadius)
open Prop01RadialTrace (radialMean)
open Prop01RemoteGraphVelocity (WindowPerturbation)
open S02.Prop01Balance (sectionPoint)
open WindowSetting

noncomputable section

local notation "Tensor" => (Cartesian →L[ℝ] Cartesian)

private instance {σ M : ℝ} : SeminormedAddCommGroup (LineSupportedHolderProfile 0 σ (M + 1)) :=
  (lineSupportedHolderSubmodule 0 σ (M + 1)).seminormedAddCommGroup

private instance {σ M : ℝ} : NormedSpace ℝ (LineSupportedHolderProfile 0 σ (M + 1)) :=
  (lineSupportedHolderSubmodule 0 σ (M + 1)).normedSpace

private instance {σ M : ℝ} : NormedAddCommGroup (ZeroMeanLineSupportedHolder σ M) :=
  (zeroMeanLineSupportedSubmodule σ M).normedAddCommGroup

private instance {σ M : ℝ} : NormedSpace ℝ (ZeroMeanLineSupportedHolder σ M) :=
  (zeroMeanLineSupportedSubmodule σ M).normedSpace

/-! ## Section 1: Wrapper Banach space `O2Data` and linear operators -/

/-- Wrapper around `Prop01O2DataSpace σ M` avoiding nested-submodule `NormedSpace` diamonds
on continuous endomorphisms `O2Data σ M →L[ℝ] O2Data σ M`. -/
@[ext]
structure O2Data (σ M : ℝ) where
  toProd : Prop01O2DataSpace σ M

section O2DataInstances

variable (σ M : ℝ)

instance : AddCommGroup (O2Data σ M) where
  add x y := ⟨x.toProd + y.toProd⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toProd⟩
  sub x y := ⟨x.toProd - y.toProd⟩
  nsmul n x := ⟨n • x.toProd⟩
  zsmul n x := ⟨n • x.toProd⟩
  add_assoc a b c := by apply O2Data.ext; exact add_assoc _ _ _
  zero_add a := by apply O2Data.ext; exact zero_add _
  add_zero a := by apply O2Data.ext; exact add_zero _
  neg_add_cancel a := by apply O2Data.ext; exact neg_add_cancel _
  add_comm a b := by apply O2Data.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply O2Data.ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by apply O2Data.ext; exact zero_nsmul _
  nsmul_succ n a := by apply O2Data.ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply O2Data.ext; exact zero_zsmul _
  zsmul_succ' n a := by apply O2Data.ext; exact SubNegMonoid.zsmul_succ' n a.toProd
  zsmul_neg' n a := by apply O2Data.ext; exact SubNegMonoid.zsmul_neg' n a.toProd

instance : NormedAddCommGroup (O2Data σ M) :=
  NormedAddCommGroup.induced (O2Data σ M) (Prop01O2DataSpace σ M)
    ({ toFun := O2Data.toProd, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      O2Data σ M →+ Prop01O2DataSpace σ M)
    (fun _ _ h => O2Data.ext h)

instance : Module ℝ (O2Data σ M) where
  smul r x := ⟨r • x.toProd⟩
  one_smul a := by
    apply O2Data.ext
    exact Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) (one_smul _ _)))
  mul_smul r s a := by
    apply O2Data.ext
    exact Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))
  smul_zero r := by
    apply O2Data.ext
    exact Prod.ext (Subtype.ext (smul_zero r))
      (Prod.ext (Subtype.ext (smul_zero r))
        (Prod.ext (Subtype.ext (smul_zero r)) (Subtype.ext (smul_zero r))))
  smul_add r a b := by
    apply O2Data.ext
    exact Prod.ext (smul_add _ _ _) (Prod.ext (smul_add _ _ _) (Prod.ext (smul_add _ _ _) (smul_add _ _ _)))
  add_smul r s a := by
    apply O2Data.ext
    exact Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) (add_smul _ _ _)))
  zero_smul a := by
    apply O2Data.ext
    exact Prod.ext (zero_smul ℝ _) (Prod.ext (zero_smul ℝ _) (Prod.ext (zero_smul ℝ _) (zero_smul ℝ _)))

instance : NormedSpace ℝ (O2Data σ M) where
  norm_smul_le r x := by
    change ‖r • x.toProd‖ ≤ ‖r‖ * ‖x.toProd‖
    simp only [Prod.norm_def, Prod.smul_fst, Prod.smul_snd]
    exact max_le
      (le_trans (norm_smul r x.toProd.1.val).le
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg r)))
      (max_le
        (le_trans (norm_smul r x.toProd.2.1.val).le
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg r)))
        (max_le
          (le_trans (norm_smul r x.toProd.2.2.1.val).le
            (mul_le_mul_of_nonneg_left
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (norm_nonneg r)))
          (le_trans (norm_smul r x.toProd.2.2.2.val.val).le
            (mul_le_mul_of_nonneg_left
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (norm_nonneg r)))))

instance : CompleteSpace (O2Data σ M) := by
  have : CompleteSpace (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (isClosed_lineSupportedHolderSubmodule 0 σ (M + 1)).completeSpace_coe
  let e : O2Data σ M ≃ᵢ Prop01O2DataSpace σ M :=
    { toFun := O2Data.toProd
      invFun := O2Data.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl }
  exact e.completeSpace_iff.mpr inferInstance

theorem nontrivial_o2Data {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) :
    Nontrivial (O2Data σ M) := by
  obtain ⟨a, b, hab⟩ := nontrivial_prop01O2DataSpace hσ₀ hσ₁ hM
  exact ⟨⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg O2Data.toProd h)⟩⟩

end O2DataInstances

@[ext]
private structure O2Tensor (σ M : ℝ) where
  toTensor : CylinderO2Tensor σ M

section O2TensorInstances

private instance {σ M : ℝ} : NormedAddCommGroup (O2Tensor σ M) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul n x := ⟨n • x.toTensor⟩
  add_assoc _ _ _ := O2Tensor.ext (add_assoc _ _ _)
  zero_add _ := O2Tensor.ext (zero_add _)
  add_zero _ := O2Tensor.ext (add_zero _)
  neg_add_cancel _ := O2Tensor.ext (neg_add_cancel _)
  add_comm _ _ := O2Tensor.ext (add_comm _ _)
  sub_eq_add_neg _ _ := O2Tensor.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := O2Tensor.ext (zero_nsmul _)
  nsmul_succ _ _ := O2Tensor.ext (succ_nsmul _ _)
  zsmul_zero' _ := O2Tensor.ext (zero_zsmul _)
  zsmul_succ' n a := O2Tensor.ext (SubNegMonoid.zsmul_succ' n a.toTensor)
  zsmul_neg' n a := O2Tensor.ext (SubNegMonoid.zsmul_neg' n a.toTensor)
  norm x := ‖x.toTensor‖
  dist x y := dist x.toTensor y.toTensor
  dist_self x := dist_self x.toTensor
  dist_comm x y := dist_comm x.toTensor y.toTensor
  dist_triangle x y z := dist_triangle x.toTensor y.toTensor z.toTensor
  eq_of_dist_eq_zero h := O2Tensor.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.toTensor y.toTensor = ‖-x.toTensor + y.toTensor‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
    rfl

private instance {σ M : ℝ} : NormedSpace ℝ (O2Tensor σ M) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul _ := O2Tensor.ext (one_smul _ _)
  mul_smul _ _ _ := O2Tensor.ext (mul_smul _ _ _)
  smul_zero _ := O2Tensor.ext (Subtype.ext (smul_zero _))
  smul_add _ _ _ := O2Tensor.ext (smul_add _ _ _)
  add_smul _ _ _ := O2Tensor.ext (add_smul _ _ _)
  zero_smul a := O2Tensor.ext (Subtype.ext (zero_smul ℝ a.toTensor.val))
  norm_smul_le r x := (norm_smul r x.toTensor.val).le

private def toO2TensorCLM (σ M : ℝ) : CylinderO2Tensor σ M →L[ℝ] O2Tensor σ M :=
  LinearMap.mkContinuous
    { toFun := O2Tensor.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun J => by rw [one_mul]; rfl)

private theorem toO2TensorCLM_norm_eq {σ M : ℝ} (J : CylinderO2Tensor σ M) :
    ‖toO2TensorCLM σ M J‖ = ‖J‖ := rfl

end O2TensorInstances

/-- Single-inheritance normed wrapper around `CylinderO2Scalar σ M` avoiding nested-submodule
`isDefEq` / `whnf` blowups in Fréchet derivative bounds. -/
@[ext]
private structure O2Scalar (σ M : ℝ) where
  toScalar : CylinderO2Scalar σ M

section O2ScalarInstances

private instance {σ M : ℝ} : NormedAddCommGroup (O2Scalar σ M) where
  add x y := ⟨x.toScalar + y.toScalar⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toScalar⟩
  sub x y := ⟨x.toScalar - y.toScalar⟩
  nsmul n x := ⟨n • x.toScalar⟩
  zsmul n x := ⟨n • x.toScalar⟩
  add_assoc a b c := O2Scalar.ext (add_assoc _ _ _)
  zero_add a := O2Scalar.ext (zero_add _)
  add_zero a := O2Scalar.ext (add_zero _)
  neg_add_cancel a := O2Scalar.ext (neg_add_cancel _)
  add_comm a b := O2Scalar.ext (add_comm _ _)
  sub_eq_add_neg a b := O2Scalar.ext (sub_eq_add_neg _ _)
  nsmul_zero a := O2Scalar.ext (zero_nsmul _)
  nsmul_succ n a := O2Scalar.ext (succ_nsmul _ _)
  zsmul_zero' a := O2Scalar.ext (zero_zsmul _)
  zsmul_succ' n a := O2Scalar.ext (SubNegMonoid.zsmul_succ' n a.toScalar)
  zsmul_neg' n a := O2Scalar.ext (SubNegMonoid.zsmul_neg' n a.toScalar)
  norm x := ‖x.toScalar‖
  dist x y := dist x.toScalar y.toScalar
  dist_self x := dist_self x.toScalar
  dist_comm x y := dist_comm x.toScalar y.toScalar
  dist_triangle x y z := dist_triangle x.toScalar y.toScalar z.toScalar
  eq_of_dist_eq_zero h := O2Scalar.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.toScalar y.toScalar = ‖-x.toScalar + y.toScalar‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
    rfl

private instance {σ M : ℝ} : NormedSpace ℝ (O2Scalar σ M) where
  smul r x := ⟨r • x.toScalar⟩
  one_smul _ := O2Scalar.ext (one_smul _ _)
  mul_smul _ _ _ := O2Scalar.ext (mul_smul _ _ _)
  smul_zero _ := O2Scalar.ext (Subtype.ext (smul_zero _))
  smul_add _ _ _ := O2Scalar.ext (smul_add _ _ _)
  add_smul _ _ _ := O2Scalar.ext (add_smul _ _ _)
  zero_smul a := O2Scalar.ext (Subtype.ext (zero_smul ℝ a.toScalar.val))
  norm_smul_le r x := (norm_smul r x.toScalar.val.val).le

private def toO2ScalarCLM (σ M : ℝ) : CylinderO2Scalar σ M →L[ℝ] O2Scalar σ M :=
  LinearMap.mkContinuous
    { toFun := O2Scalar.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun h => by rw [one_mul]; rfl)

private theorem toO2ScalarCLM_norm_eq {σ M : ℝ} (h : CylinderO2Scalar σ M) :
    ‖toO2ScalarCLM σ M h‖ = ‖h‖ := rfl

end O2ScalarInstances

private theorem lineHolder_eq_of_onReal {k : ℕ} {α : ℝ} {f g : LineHolderProfile k α}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  ext θ
  induction θ using QuotientAddGroup.induction_on with
  | H x => exact congrFun h x

private def injPhiCLM (σ M : ℝ) : CylinderO2Tensor σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun Φ => ⟨(Φ, 0, 0, 0)⟩
      map_add' := fun _ _ => by
        apply O2Data.ext
        exact Prod.ext rfl
          (Prod.ext (Subtype.ext (zero_add 0).symm)
            (Prod.ext (Subtype.ext (zero_add 0).symm) (Subtype.ext (Subtype.ext (zero_add 0).symm))))
      map_smul' := fun r _ => by
        apply O2Data.ext
        exact Prod.ext rfl
          (Prod.ext (Subtype.ext (smul_zero r).symm)
            (Prod.ext (Subtype.ext (smul_zero r).symm) (Subtype.ext (Subtype.ext (smul_zero r).symm)))) }
    1 (fun Φ => by
      change max ‖Φ‖ (max ‖(0 : CylinderO2Scalar σ M)‖
        (max ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ ‖(0 : ZeroMeanLineSupportedHolder σ M)‖)) ≤ 1 * ‖Φ‖
      rw [one_mul]
      exact max_le le_rfl (max_le (norm_zero.trans_le (norm_nonneg _))
        (max_le (norm_zero.trans_le (norm_nonneg _)) (norm_zero.trans_le (norm_nonneg _)))))

private theorem norm_injPhiCLM_apply_le {σ M : ℝ} (Φ : CylinderO2Tensor σ M) :
    ‖injPhiCLM σ M Φ‖ ≤ ‖Φ‖ := by
  change max ‖Φ‖ (max ‖(0 : CylinderO2Scalar σ M)‖
    (max ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ ‖(0 : ZeroMeanLineSupportedHolder σ M)‖)) ≤ ‖Φ‖
  have h01 : ‖(0 : CylinderO2Scalar σ M)‖ = 0 := norm_zero
  have h02 : ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ = 0 := norm_zero
  have h03 : ‖(0 : ZeroMeanLineSupportedHolder σ M)‖ = 0 := norm_zero
  rw [h01, h02, h03]
  exact max_le le_rfl (max_le (norm_nonneg Φ) (max_le (norm_nonneg Φ) (norm_nonneg Φ)))

private def injQCLM (σ M : ℝ) : CylinderO2Scalar σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨(0, q, 0, 0)⟩
      map_add' := fun _ _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (zero_add 0).symm)
          (Prod.ext rfl (Prod.ext (Subtype.ext (zero_add 0).symm) (Subtype.ext (Subtype.ext (zero_add 0).symm))))
      map_smul' := fun r _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (smul_zero r).symm)
          (Prod.ext rfl (Prod.ext (Subtype.ext (smul_zero r).symm) (Subtype.ext (Subtype.ext (smul_zero r).symm)))) }
    1 (fun q => by
      change max ‖(0 : CylinderO2Tensor σ M)‖ (max ‖q‖
        (max ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ ‖(0 : ZeroMeanLineSupportedHolder σ M)‖)) ≤ 1 * ‖q‖
      rw [one_mul]
      exact max_le (norm_zero.trans_le (norm_nonneg _)) (max_le le_rfl
        (max_le (norm_zero.trans_le (norm_nonneg _)) (norm_zero.trans_le (norm_nonneg _)))))

private def injGrCLM (σ M : ℝ) : LineSupportedHolderProfile 0 σ (M + 1) →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun g_r => ⟨(0, 0, g_r, 0)⟩
      map_add' := fun _ _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (zero_add 0).symm)
          (Prod.ext (Subtype.ext (zero_add 0).symm) (Prod.ext rfl (Subtype.ext (Subtype.ext (zero_add 0).symm))))
      map_smul' := fun r _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (smul_zero r).symm)
          (Prod.ext (Subtype.ext (smul_zero r).symm) (Prod.ext rfl (Subtype.ext (Subtype.ext (smul_zero r).symm)))) }
    1 (fun g_r => by
      change max ‖(0 : CylinderO2Tensor σ M)‖ (max ‖(0 : CylinderO2Scalar σ M)‖
        (max ‖g_r‖ ‖(0 : ZeroMeanLineSupportedHolder σ M)‖)) ≤ 1 * ‖g_r‖
      rw [one_mul]
      exact max_le (norm_zero.trans_le (norm_nonneg _)) (max_le (norm_zero.trans_le (norm_nonneg _))
        (max_le le_rfl (norm_zero.trans_le (norm_nonneg _)))))

private def injGzCLM (σ M : ℝ) : ZeroMeanLineSupportedHolder σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun g_z => ⟨(0, 0, 0, g_z)⟩
      map_add' := fun _ _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (zero_add 0).symm)
          (Prod.ext (Subtype.ext (zero_add 0).symm) (Prod.ext (Subtype.ext (zero_add 0).symm) rfl))
      map_smul' := fun r _ => by
        apply O2Data.ext
        exact Prod.ext (Subtype.ext (smul_zero r).symm)
          (Prod.ext (Subtype.ext (smul_zero r).symm) (Prod.ext (Subtype.ext (smul_zero r).symm) rfl)) }
    1 (fun g_z => by
      change max ‖(0 : CylinderO2Tensor σ M)‖ (max ‖(0 : CylinderO2Scalar σ M)‖
        (max ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ ‖g_z‖)) ≤ 1 * ‖g_z‖
      rw [one_mul]
      exact max_le (norm_zero.trans_le (norm_nonneg _)) (max_le (norm_zero.trans_le (norm_nonneg _))
        (max_le (norm_zero.trans_le (norm_nonneg _)) le_rfl)))

private theorem prop01CLM_le_opNorm {σ M : ℝ} {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Prop01O2DataSpace σ M →L[ℝ] F) (y : Prop01O2DataSpace σ M) :
    ‖f y‖ ≤ ‖f‖ * ‖y‖ := by
  have hNS_smul : ∀ (r : ℝ) (x : Prop01O2DataSpace σ M), ‖r • x‖ ≤ ‖r‖ * ‖x‖ := fun r x => by
    change ‖(r • x.1, r • x.2.1, r • x.2.2.1, r • x.2.2.2)‖ ≤ ‖r‖ * ‖x‖
    simp only [Prod.norm_def]
    exact max_le
      (le_trans (norm_smul r x.1.val).le
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg r)))
      (max_le
        (le_trans (norm_smul r x.2.1.val).le
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg r)))
        (max_le
          (le_trans (norm_smul r x.2.2.1.val).le
            (mul_le_mul_of_nonneg_left
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (norm_nonneg r)))
          (le_trans (norm_smul r x.2.2.2.val.val).le
            (mul_le_mul_of_nonneg_left
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (norm_nonneg r)))))
  have hBound : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Prop01O2DataSpace σ M, ‖f x‖ ≤ c * ‖x‖ := by
    have hCont0 := Metric.continuousAt_iff.mp
      (f.continuous.continuousAt (x := (0 : Prop01O2DataSpace σ M))) (1 : ℝ) zero_lt_one
    obtain ⟨δ, hδpos, hδ⟩ := hCont0
    refine ⟨2 / δ, by positivity, fun x => ?_⟩
    by_cases hx0 : ‖x‖ = 0
    · by_contra hgt
      push Not at hgt
      rw [hx0, mul_zero] at hgt
      let t : ℝ := 2 / ‖f x‖
      have ht_pos : 0 < t := by positivity
      have htx_lt : dist (t • x) 0 < δ := by
        rw [dist_zero_right]
        have hle := hNS_smul t x
        rw [hx0, mul_zero] at hle
        exact lt_of_le_of_lt hle hδpos
      have hfx : ‖f (t • x)‖ < 1 := by
        have := hδ htx_lt
        rw [map_zero, dist_zero_right] at this
        exact this
      rw [f.map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfx
      have h2 : t * ‖f x‖ = 2 := by
        dsimp [t]
        field_simp [hgt.ne']
      linarith
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      let t : ℝ := (δ / 2) / ‖x‖
      have ht_pos : 0 < t := by positivity
      have htx_lt : dist (t • x) 0 < δ := by
        rw [dist_zero_right]
        have hle := hNS_smul t x
        rw [Real.norm_of_nonneg ht_pos.le] at hle
        have hEq : t * ‖x‖ = δ / 2 := by dsimp [t]; field_simp [hx_pos.ne']
        rw [hEq] at hle
        exact lt_of_le_of_lt hle (by linarith)
      have hfx : ‖f (t • x)‖ < 1 := by
        have := hδ htx_lt
        rw [map_zero, dist_zero_right] at this
        exact this
      rw [f.map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfx
      calc
        ‖f x‖ = (‖x‖ / (δ / 2)) * (t * ‖f x‖) := by
          dsimp [t]; field_simp [hx_pos.ne', hδpos.ne']
        _ ≤ (‖x‖ / (δ / 2)) * 1 := mul_le_mul_of_nonneg_left hfx.le (by positivity)
        _ = (2 / δ) * ‖x‖ := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, ⟨_, hc⟩, hclt⟩ :=
    exists_lt_of_csInf_lt hBound
      (lt_add_of_pos_right ‖f‖ (div_pos hε (by positivity : 0 < ‖y‖ + 1)))
  calc
    ‖f y‖ ≤ c * ‖y‖ := hc y
    _ ≤ (‖f‖ + ε / (‖y‖ + 1)) * ‖y‖ := mul_le_mul_of_nonneg_right hclt.le (norm_nonneg y)
    _ ≤ ‖f‖ * ‖y‖ + ε := by
        rw [add_mul]
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg y]

def gradOfO2 {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Data σ M →L[ℝ] CylinderHolder σ Tensor :=
  LinearMap.mkContinuous
    { toFun := fun y => L.linGrad y.toProd
      map_add' := fun y₁ y₂ => L.linGrad.map_add y₁.toProd y₂.toProd
      map_smul' := fun r y => L.linGrad.map_smul r y.toProd }
    ‖L.linGrad‖ (fun y => prop01CLM_le_opNorm L.linGrad y.toProd)

def pressOfO2 {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Data σ M →L[ℝ] CylinderHolder σ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => L.linPress y.toProd
      map_add' := fun y₁ y₂ => L.linPress.map_add y₁.toProd y₂.toProd
      map_smul' := fun r y => L.linPress.map_smul r y.toProd }
    ‖L.linPress‖ (fun y => prop01CLM_le_opNorm L.linPress y.toProd)

def wallOfO2 {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Data σ M →L[ℝ] LineHolderProfile 1 σ :=
  LinearMap.mkContinuous
    { toFun := fun y => L.linWallTrace y.toProd
      map_add' := fun y₁ y₂ => L.linWallTrace.map_add y₁.toProd y₂.toProd
      map_smul' := fun r y => L.linWallTrace.map_smul r y.toProd }
    ‖L.linWallTrace‖ (fun y => prop01CLM_le_opNorm L.linWallTrace y.toProd)

def axialOfO2 {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Data σ M →L[ℝ] LineHolderProfile 1 σ :=
  LinearMap.mkContinuous
    { toFun := fun y => L.linAxialWallDefect y.toProd
      map_add' := fun y₁ y₂ => L.linAxialWallDefect.map_add y₁.toProd y₂.toProd
      map_smul' := fun r y => L.linAxialWallDefect.map_smul r y.toProd }
    ‖L.linAxialWallDefect‖ (fun y => prop01CLM_le_opNorm L.linAxialWallDefect y.toProd)

private theorem norm_gradOfO2_le {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    ‖gradOfO2 L‖ ≤ ‖L.linGrad‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.linGrad)
    (fun y => prop01CLM_le_opNorm L.linGrad y.toProd)

private theorem norm_pressOfO2_le {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    ‖pressOfO2 L‖ ≤ ‖L.linPress‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.linPress)
    (fun y => prop01CLM_le_opNorm L.linPress y.toProd)

private theorem norm_wallOfO2_le {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    ‖wallOfO2 L‖ ≤ ‖L.linWallTrace‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.linWallTrace)
    (fun y => prop01CLM_le_opNorm L.linWallTrace y.toProd)

private theorem norm_axialOfO2_le {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    ‖axialOfO2 L‖ ≤ ‖L.linAxialWallDefect‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.linAxialWallDefect)
    (fun y => prop01CLM_le_opNorm L.linAxialWallDefect y.toProd)

/-! ### Line derivative, restriction, and multiplication CLMs -/

private theorem line_zero_holder_of_one {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ x, |g x| ≤ B) (h1 : ∀ x, |deriv g x| ≤ B) (x y : ℝ) :
    |g x - g y| ≤ (2 * B) * |x - y| ^ σ := by
  by_cases hxy : x = y
  · subst y; simp only [sub_self, abs_zero]; positivity
  by_cases hs : |x - y| ≤ 1
  · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hpow : |x - y| ≤ |x - y| ^ σ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hs hσ₁
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := g)
      (fun z _ => hg.differentiable (by simp) z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using h1 z)
      convex_univ (mem_univ y) (mem_univ x)
    calc
      |g x - g y| ≤ B * |x - y| := by simpa only [Real.norm_eq_abs] using hmv
      _ ≤ B * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ (2 * B) * |x - y| ^ σ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  · have h1le : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (not_le.mp hs).le hσ₀
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ B + B := add_le_add (h0 x) (h0 y)
      _ = (2 * B) * 1 := by ring
      _ ≤ (2 * B) * |x - y| ^ σ := mul_le_mul_of_nonneg_left h1le (by positivity)

private theorem windowPerturbation_deriv_zero_off {σ M : ℝ} (w : WindowPerturbation σ M)
    {x : ℝ} (hx : x ∉ Icc (-(M + 1)) (M + 1)) :
    deriv w.onReal x = 0 ∧ deriv (deriv w.onReal) x = 0 := by
  have hEv : w.onReal =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact w.zero_of_not_mem hy
  have h1 : deriv w.onReal =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    have hyEv : w.onReal =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz
      exact w.zero_of_not_mem hz
    rw [hyEv.deriv_eq]; simp
  exact ⟨by rw [hEv.deriv_eq]; simp, by rw [h1.deriv_eq]; simp⟩

private def wpToSupp0Prof {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : LineHolderProfile 0 σ :=
  let hf : ContDiff ℝ (0 : ℕ) w.val.onReal := w.val.contDiff.of_le (by simp)
  LineHolderProfile.ofBounds (k := 0) (α := σ)
    (B := fun _ => ‖w.val‖) (H := 2 * ‖w.val‖) hf (by positivity)
    (fun j hj x => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa only [iteratedDeriv_zero] using w.val.abs_apply_le x)
    (fun x y => by
      simpa only [iteratedDeriv_zero] using
        line_zero_holder_of_one hσ₀ hσ₁ (w.val.contDiff.of_le (by norm_num))
          (norm_nonneg w.val) (fun z => w.val.abs_apply_le z)
          (fun z => by simpa only [iteratedDeriv_one] using w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z) x y)

private theorem norm_wpToSupp0Prof_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : ‖wpToSupp0Prof hσ₀ hσ₁ w‖ ≤ 3 * ‖w‖ := by
  unfold wpToSupp0Prof
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change ‖w.val‖ + 2 * ‖w.val‖ = 3 * ‖w.val‖
    ring)

private def wpToSupp0 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  let _ : SeminormedAddCommGroup (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).seminormedAddCommGroup
  let _ : NormedSpace ℝ (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).normedSpace
  LinearMap.mkContinuous
    { toFun := fun w => ⟨wpToSupp0Prof hσ₀ hσ₁ w, fun z hz => w.zero_of_not_mem hz⟩
      map_add' := fun _ _ => Subtype.ext (lineHolder_eq_of_onReal rfl)
      map_smul' := fun _ _ => Subtype.ext (lineHolder_eq_of_onReal rfl) }
    3 (fun w => by
      change ‖wpToSupp0Prof hσ₀ hσ₁ w‖ ≤ 3 * ‖w‖
      exact norm_wpToSupp0Prof_le hσ₀ hσ₁ w)

@[simp] private theorem wpToSupp0_onReal {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ℝ) : (wpToSupp0 hσ₀ hσ₁ w).onReal x = w.onReal x := rfl

private theorem norm_wpToSupp0_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖wpToSupp0 (M := M) hσ₀ hσ₁‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_wpToSupp0Prof_le hσ₀ hσ₁)

private def wpDerivToSupp0Prof {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : LineHolderProfile 0 σ :=
  let hCD1 : ContDiff ℝ (1 : ℕ) (deriv w.val.onReal) :=
    (contDiff_succ_iff_deriv (n := 1)).mp w.val.contDiff |>.2.2
  LineHolderProfile.ofBounds (k := 0) (α := σ)
    (B := fun _ => ‖w.val‖) (H := 2 * ‖w.val‖) (hCD1.of_le (by simp)) (by positivity)
    (fun j hj x => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa only [iteratedDeriv_zero, iteratedDeriv_one] using
        w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) x)
    (fun x y => by
      simpa only [iteratedDeriv_zero] using
        line_zero_holder_of_one hσ₀ hσ₁ hCD1 (norm_nonneg w.val)
          (fun z => by simpa only [iteratedDeriv_one] using w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z)
          (fun z => by
            have h2 := w.val.abs_iteratedDeriv_le (j := 2) le_rfl z
            simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2) x y)

private theorem norm_wpDerivToSupp0Prof_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : ‖wpDerivToSupp0Prof hσ₀ hσ₁ w‖ ≤ 3 * ‖w‖ := by
  unfold wpDerivToSupp0Prof
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change ‖w.val‖ + 2 * ‖w.val‖ = 3 * ‖w.val‖
    ring)

private def wpDerivToSupp0 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  let _ : SeminormedAddCommGroup (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).seminormedAddCommGroup
  let _ : NormedSpace ℝ (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).normedSpace
  LinearMap.mkContinuous
    { toFun := fun w => ⟨wpDerivToSupp0Prof hσ₀ hσ₁ w, fun z hz => (windowPerturbation_deriv_zero_off w hz).1⟩
      map_add' := fun w₁ w₂ => Subtype.ext (lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => w₁.onReal z + w₂.onReal z) x = deriv w₁.onReal x + deriv w₂.onReal x
        exact deriv_add (w₁.val.contDiff.differentiable (by simp) x)
          (w₂.val.contDiff.differentiable (by simp) x)))
      map_smul' := fun r w => Subtype.ext (lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => r * w.onReal z) x = r * deriv w.onReal x
        exact deriv_const_mul r (w.val.contDiff.differentiable (by simp) x))) }
    3 (fun w => by
      change ‖wpDerivToSupp0Prof hσ₀ hσ₁ w‖ ≤ 3 * ‖w‖
      exact norm_wpDerivToSupp0Prof_le hσ₀ hσ₁ w)

@[simp] private theorem wpDerivToSupp0_onReal {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ℝ) : (wpDerivToSupp0 hσ₀ hσ₁ w).onReal x = deriv w.onReal x := rfl

private theorem norm_wpDerivToSupp0_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖wpDerivToSupp0 (M := M) hσ₀ hσ₁‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_wpDerivToSupp0Prof_le hσ₀ hσ₁)

private def wpDeriv2ToSupp0Prof {σ M : ℝ} (w : WindowPerturbation σ M) : LineHolderProfile 0 σ :=
  let hCD2 : ContDiff ℝ (0 : ℕ) (deriv (deriv w.val.onReal)) := by
    have h1 : ContDiff ℝ (1 : ℕ) (deriv w.val.onReal) :=
      (contDiff_succ_iff_deriv (n := 1)).mp w.val.contDiff |>.2.2
    exact (contDiff_succ_iff_deriv (n := 0)).mp h1 |>.2.2
  LineHolderProfile.ofBounds (k := 0) (α := σ)
    (B := fun _ => ‖w.val‖) (H := ‖w.val‖) hCD2 (norm_nonneg w.val)
    (fun j hj x => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa only [iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one] using
        w.val.abs_iteratedDeriv_le (j := 2) le_rfl x)
    (fun x y => by
      have hInc := w.val.abs_topJet_sub_le x y
      simpa only [iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one] using hInc)

private theorem norm_wpDeriv2ToSupp0Prof_le {σ M : ℝ} (w : WindowPerturbation σ M) :
    ‖wpDeriv2ToSupp0Prof w‖ ≤ 2 * ‖w‖ := by
  unfold wpDeriv2ToSupp0Prof
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change ‖w.val‖ + ‖w.val‖ = 2 * ‖w.val‖
    ring)

private def wpDeriv2ToSupp0 {σ M : ℝ} :
    WindowPerturbation σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  let _ : SeminormedAddCommGroup (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).seminormedAddCommGroup
  let _ : NormedSpace ℝ (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).normedSpace
  LinearMap.mkContinuous
    { toFun := fun w => ⟨wpDeriv2ToSupp0Prof w, fun z hz => (windowPerturbation_deriv_zero_off w hz).2⟩
      map_add' := fun w₁ w₂ => Subtype.ext (lineHolder_eq_of_onReal (funext fun x => by
        have h1 : ContDiff ℝ (1 : ℕ) (deriv w₁.onReal) :=
          (contDiff_succ_iff_deriv (n := 1)).mp w₁.val.contDiff |>.2.2
        have h2 : ContDiff ℝ (1 : ℕ) (deriv w₂.onReal) :=
          (contDiff_succ_iff_deriv (n := 1)).mp w₂.val.contDiff |>.2.2
        have heq : deriv (fun z => w₁.onReal z + w₂.onReal z) =
            fun z => deriv w₁.onReal z + deriv w₂.onReal z := funext fun z =>
          deriv_add (w₁.val.contDiff.differentiable (by simp) z)
            (w₂.val.contDiff.differentiable (by simp) z)
        change deriv (deriv (fun z => w₁.onReal z + w₂.onReal z)) x =
          deriv (deriv w₁.onReal) x + deriv (deriv w₂.onReal) x
        rw [heq]
        exact deriv_add (h1.differentiable one_ne_zero x) (h2.differentiable one_ne_zero x)))
      map_smul' := fun r w => Subtype.ext (lineHolder_eq_of_onReal (funext fun x => by
        have h1 : ContDiff ℝ (1 : ℕ) (deriv w.onReal) :=
          (contDiff_succ_iff_deriv (n := 1)).mp w.val.contDiff |>.2.2
        have heq : deriv (fun z => r * w.onReal z) = fun z => r * deriv w.onReal z :=
          funext fun z => deriv_const_mul r (w.val.contDiff.differentiable (by simp) z)
        change deriv (deriv (fun z => r * w.onReal z)) x = r * deriv (deriv w.onReal) x
        rw [heq]
        exact deriv_const_mul r (h1.differentiable one_ne_zero x))) }
    2 (fun w => by
      change ‖wpDeriv2ToSupp0Prof w‖ ≤ 2 * ‖w‖
      exact norm_wpDeriv2ToSupp0Prof_le w)

@[simp] private theorem wpDeriv2ToSupp0_onReal {σ M : ℝ} (w : WindowPerturbation σ M) (x : ℝ) :
    (wpDeriv2ToSupp0 w).onReal x = deriv (deriv w.onReal) x := rfl

private theorem norm_wpDeriv2ToSupp0_le {σ M : ℝ} :
    ‖wpDeriv2ToSupp0 (σ := σ) (M := M)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_wpDeriv2ToSupp0Prof_le)

private def wpDerivToVelProf {σ M : ℝ} (w : WindowPerturbation σ M) : LineHolderProfile 1 σ :=
  let hCD1 : ContDiff ℝ (1 : ℕ) (deriv w.val.onReal) :=
    (contDiff_succ_iff_deriv (n := 1)).mp w.val.contDiff |>.2.2
  LineHolderProfile.ofBounds (k := 1) (α := σ) (B := fun _ => ‖w.val‖) (H := ‖w.val‖)
    hCD1 (norm_nonneg w.val)
    (fun j hj x => by
      rcases Nat.le_succ_iff.mp hj with hj0 | rfl
      · obtain rfl : j = 0 := Nat.le_zero.mp hj0
        simpa only [iteratedDeriv_zero, iteratedDeriv_one] using
          w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) x
      · have h2 := w.val.abs_iteratedDeriv_le (j := 2) le_rfl x
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2)
    (fun x y => by
      have hTop := w.val.abs_topJet_sub_le x y
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hTop)

private theorem norm_wpDerivToVelProf_le {σ M : ℝ} (w : WindowPerturbation σ M) :
    ‖wpDerivToVelProf w‖ ≤ 3 * ‖w‖ := by
  unfold wpDerivToVelProf
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change (‖w.val‖ + ‖w.val‖) + ‖w.val‖ = 3 * ‖w.val‖
    ring)

def wpDerivToVel {σ M : ℝ} :
    WindowPerturbation σ M →L[ℝ] LineHolderProfile 1 σ :=
  LinearMap.mkContinuous
    { toFun := wpDerivToVelProf
      map_add' := fun w₁ w₂ => lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => w₁.onReal z + w₂.onReal z) x = deriv w₁.onReal x + deriv w₂.onReal x
        exact deriv_add (w₁.val.contDiff.differentiable (by simp) x)
          (w₂.val.contDiff.differentiable (by simp) x))
      map_smul' := fun r w => lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => r * w.onReal z) x = r * deriv w.onReal x
        exact deriv_const_mul r (w.val.contDiff.differentiable (by simp) x)) }
    3 norm_wpDerivToVelProf_le

@[simp] theorem wpDerivToVel_onReal {σ M : ℝ} (w : WindowPerturbation σ M) (x : ℝ) :
    (wpDerivToVel w).onReal x = deriv w.onReal x := rfl

private theorem norm_wpDerivToVel_le {σ M : ℝ} :
    ‖wpDerivToVel (σ := σ) (M := M)‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_wpDerivToVelProf_le

private def lineMul1Apply {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f g : LineHolderProfile 1 σ) : LineHolderProfile 1 σ :=
  have hCD : ContDiff ℝ (1 : ℕ) (fun x => f.onReal x * g.onReal x) :=
    f.contDiff.mul g.contDiff
  have hf0 (x : ℝ) : |f.onReal x| ≤ ‖f‖ := f.abs_apply_le x
  have hg0 (x : ℝ) : |g.onReal x| ≤ ‖g‖ := g.abs_apply_le x
  have hf1 (x : ℝ) : |deriv f.onReal x| ≤ ‖f‖ := by
    simpa only [iteratedDeriv_one] using f.abs_iteratedDeriv_le (j := 1) le_rfl x
  have hg1 (x : ℝ) : |deriv g.onReal x| ≤ ‖g‖ := by
    simpa only [iteratedDeriv_one] using g.abs_iteratedDeriv_le (j := 1) le_rfl x
  have hDF (x : ℝ) :
      deriv (fun z => f.onReal z * g.onReal z) x =
        deriv f.onReal x * g.onReal x + f.onReal x * deriv g.onReal x :=
    deriv_mul (f.contDiff.differentiable one_ne_zero x) (g.contDiff.differentiable one_ne_zero x)
  LineHolderProfile.ofBounds (k := 1) (α := σ)
    (B := fun j => if j = 0 then ‖f‖ * ‖g‖ else 2 * (‖f‖ * ‖g‖)) (H := 6 * (‖f‖ * ‖g‖))
    hCD (by positivity)
    (fun j hj x => by
      rcases Nat.le_succ_iff.mp hj with hj0 | rfl
      · obtain rfl : j = 0 := Nat.le_zero.mp hj0
        simp only [ite_true, iteratedDeriv_zero, abs_mul]
        exact mul_le_mul (hf0 x) (hg0 x) (abs_nonneg _) (norm_nonneg _)
      · simp only [Nat.succ_ne_zero, ite_false, iteratedDeriv_one, hDF]
        calc
          |deriv f.onReal x * g.onReal x + f.onReal x * deriv g.onReal x|
              ≤ |deriv f.onReal x| * |g.onReal x| + |f.onReal x| * |deriv g.onReal x| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖f‖ * ‖g‖ + ‖f‖ * ‖g‖ :=
                add_le_add (mul_le_mul (hf1 x) (hg0 x) (abs_nonneg _) (norm_nonneg _))
                  (mul_le_mul (hf0 x) (hg1 x) (abs_nonneg _) (norm_nonneg _))
          _ = 2 * (‖f‖ * ‖g‖) := by ring)
    (fun x y => by
      simp only [iteratedDeriv_one, hDF]
      have hfInc : |f.onReal x - f.onReal y| ≤ (2 * ‖f‖) * |x - y| ^ σ :=
        line_zero_holder_of_one hσ₀ hσ₁ f.contDiff (norm_nonneg f) hf0 hf1 x y
      have hgInc : |g.onReal x - g.onReal y| ≤ (2 * ‖g‖) * |x - y| ^ σ :=
        line_zero_holder_of_one hσ₀ hσ₁ g.contDiff (norm_nonneg g) hg0 hg1 x y
      have hf1Inc : |deriv f.onReal x - deriv f.onReal y| ≤ ‖f‖ * |x - y| ^ σ := by
        simpa only [iteratedDeriv_one] using f.abs_topJet_sub_le x y
      have hg1Inc : |deriv g.onReal x - deriv g.onReal y| ≤ ‖g‖ * |x - y| ^ σ := by
        simpa only [iteratedDeriv_one] using g.abs_topJet_sub_le x y
      have hMul {u v u' v' : ℝ} {Bu Bv Hu Hv : ℝ}
          (hBu : 0 ≤ Bu) (hHu : 0 ≤ Hu)
          (hu : |u| ≤ Bu) (hv : |v'| ≤ Bv)
          (hdu : |u - u'| ≤ Hu * |x - y| ^ σ) (hdv : |v - v'| ≤ Hv * |x - y| ^ σ) :
          |u * v - u' * v'| ≤ (Bu * Hv + Hu * Bv) * |x - y| ^ σ := by
        have hEq : u * v - u' * v' = u * (v - v') + (u - u') * v' := by ring
        rw [hEq]
        calc
          |u * (v - v') + (u - u') * v'|
              ≤ |u| * |v - v'| + |u - u'| * |v'| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ Bu * (Hv * |x - y| ^ σ) + (Hu * |x - y| ^ σ) * Bv :=
              add_le_add (mul_le_mul hu hdv (abs_nonneg _) hBu)
                (mul_le_mul hdu hv (abs_nonneg _) (mul_nonneg hHu (Real.rpow_nonneg (abs_nonneg _) _)))
          _ = (Bu * Hv + Hu * Bv) * |x - y| ^ σ := by ring
      have hT1 : |deriv f.onReal x * g.onReal x - deriv f.onReal y * g.onReal y| ≤
          (‖f‖ * (2 * ‖g‖) + ‖f‖ * ‖g‖) * |x - y| ^ σ :=
        hMul (norm_nonneg f) (norm_nonneg f) (hf1 x) (hg0 y) hf1Inc hgInc
      have hT2 : |f.onReal x * deriv g.onReal x - f.onReal y * deriv g.onReal y| ≤
          (‖f‖ * ‖g‖ + 2 * ‖f‖ * ‖g‖) * |x - y| ^ σ :=
        hMul (norm_nonneg f) (by positivity) (hf0 x) (hg1 y) hfInc hg1Inc
      have hAddEq : (deriv f.onReal x * g.onReal x + f.onReal x * deriv g.onReal x) -
          (deriv f.onReal y * g.onReal y + f.onReal y * deriv g.onReal y) =
          (deriv f.onReal x * g.onReal x - deriv f.onReal y * g.onReal y) +
            (f.onReal x * deriv g.onReal x - f.onReal y * deriv g.onReal y) := by ring
      rw [hAddEq]
      calc
        |deriv f.onReal x * g.onReal x - deriv f.onReal y * g.onReal y +
            (f.onReal x * deriv g.onReal x - f.onReal y * deriv g.onReal y)|
            ≤ |deriv f.onReal x * g.onReal x - deriv f.onReal y * g.onReal y| +
              |f.onReal x * deriv g.onReal x - f.onReal y * deriv g.onReal y| := abs_add_le _ _
        _ ≤ (‖f‖ * (2 * ‖g‖) + ‖f‖ * ‖g‖) * |x - y| ^ σ +
              (‖f‖ * ‖g‖ + 2 * ‖f‖ * ‖g‖) * |x - y| ^ σ := add_le_add hT1 hT2
        _ = (6 * (‖f‖ * ‖g‖)) * |x - y| ^ σ := by ring)

private theorem norm_lineMul1Apply_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f g : LineHolderProfile 1 σ) : ‖lineMul1Apply hσ₀ hσ₁ f g‖ ≤ 9 * ‖f‖ * ‖g‖ := by
  unfold lineMul1Apply
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp [Finset.sum_range_succ]; ring)

def lineMul1CLM {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 1 σ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (lineMul1Apply hσ₀ hσ₁)
      (fun _ _ _ => lineHolder_eq_of_onReal (funext fun _ => add_mul _ _ _))
      (fun _ _ _ => lineHolder_eq_of_onReal (funext fun _ => by simp [lineMul1Apply, smul_eq_mul, mul_assoc]))
      (fun _ _ _ => lineHolder_eq_of_onReal (funext fun _ => mul_add _ _ _))
      (fun _ _ _ => lineHolder_eq_of_onReal (funext fun _ => by simp [lineMul1Apply, smul_eq_mul, mul_left_comm])))
    9 (norm_lineMul1Apply_le hσ₀ hσ₁)

@[simp] theorem lineMul1CLM_onReal {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f g : LineHolderProfile 1 σ) (x : ℝ) :
    (lineMul1CLM hσ₀ hσ₁ f g).onReal x = f.onReal x * g.onReal x := rfl

private theorem norm_lineMul1CLM_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖lineMul1CLM hσ₀ hσ₁‖ ≤ 9 :=
  LinearMap.mkContinuous₂_norm_le _ (by norm_num) (norm_lineMul1Apply_le hσ₀ hσ₁)

private theorem continuous_axialShift : Continuous (axialShift : ℝ → Cartesian) := by
  have hEq : (axialShift : ℝ → Cartesian) = fun z => z • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ) := by
    ext z i
    fin_cases i <;> simp [axialShift]
  rw [hEq]
  exact continuous_id.smul continuous_const

private theorem axialShift_mem_cylinderClosure (z : ℝ) : axialShift z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have h0 : (WithLp.toLp 2 ![(axialShift z) 0, (axialShift z) 1] : Transverse) = 0 := by
    ext i; fin_cases i <;> simp [axialShift]
  rw [h0, norm_zero]
  exact zero_le_one

private def cylToSupp0Prof {σ M : ℝ} (f : CylinderSupportedHolder σ M ℝ) : LineHolderProfile 0 σ :=
  let g : ℝ → ℝ := fun z => f.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩
  have hgCont : Continuous g :=
    f.val.continuous_toFun.comp (Continuous.subtype_mk continuous_axialShift axialShift_mem_cylinderClosure)
  LineHolderProfile.ofBounds (k := 0) (α := σ)
    (B := fun _ => ‖f.val‖) (H := ‖f.val‖) (contDiff_zero.mpr hgCont) (norm_nonneg f.val)
    (fun j hj z => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        f.val.norm_apply_le ⟨axialShift z, axialShift_mem_cylinderClosure z⟩)
    (fun z₁ z₂ => by
      have hInc := f.val.norm_sub_le_holder ⟨axialShift z₁, axialShift_mem_cylinderClosure z₁⟩
        ⟨axialShift z₂, axialShift_mem_cylinderClosure z₂⟩
      have hDist : dist (axialShift z₁) (axialShift z₂) = |z₁ - z₂| := by
        rw [dist_eq_norm, ← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [axialShift]
      simpa only [iteratedDeriv_zero, Real.norm_eq_abs, hDist] using hInc)

private theorem norm_cylToSupp0Prof_le {σ M : ℝ} (f : CylinderSupportedHolder σ M ℝ) :
    ‖cylToSupp0Prof f‖ ≤ 2 * ‖f‖ := by
  unfold cylToSupp0Prof
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change ‖f.val‖ + ‖f.val‖ = 2 * ‖f.val‖
    ring)

private def cylToSupp0 {σ M : ℝ} (_hσ₀ : 0 ≤ σ) :
    CylinderSupportedHolder σ M ℝ →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  let _ : SeminormedAddCommGroup (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).seminormedAddCommGroup
  let _ : NormedSpace ℝ (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (lineSupportedHolderSubmodule 0 σ (M + 1)).normedSpace
  LinearMap.mkContinuous
    { toFun := fun f => ⟨cylToSupp0Prof f, fun z hz => by
        change f.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = 0
        exact f.property ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ (by simpa [axialShift] using hz)⟩
      map_add' := fun _ _ => Subtype.ext (lineHolder_eq_of_onReal rfl)
      map_smul' := fun _ _ => Subtype.ext (lineHolder_eq_of_onReal rfl) }
    2 (fun f => by
      change ‖cylToSupp0Prof f‖ ≤ 2 * ‖f‖
      exact norm_cylToSupp0Prof_le f)

@[simp] private theorem cylToSupp0_onReal {σ M : ℝ} (hσ₀ : 0 ≤ σ)
    (f : CylinderSupportedHolder σ M ℝ) (z : ℝ) :
    (cylToSupp0 hσ₀ f).onReal z = f.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ := rfl

private theorem norm_cylToSupp0_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    ‖cylToSupp0 (M := M) hσ₀‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_cylToSupp0Prof_le)

private def cylAdjointFun {σ : ℝ} (A : CylinderHolder σ Tensor) : CylinderHolder σ Tensor :=
  CylinderHolder.ofBounds
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).continuous.comp
      A.continuous_toFun)
    ‖A‖ ‖A‖ (norm_nonneg A) (norm_nonneg A)
    (fun x => by
      change ‖(A x).adjoint‖ ≤ ‖A‖
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact A.norm_apply_le x)
    (fun x y => by
      change ‖(A x).adjoint - (A y).adjoint‖ ≤ ‖A‖ * dist x.1 y.1 ^ σ
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact A.norm_sub_le_holder x y)

private theorem norm_cylAdjointFun_le {σ : ℝ} (A : CylinderHolder σ Tensor) :
    ‖cylAdjointFun A‖ ≤ 2 * ‖A‖ := by
  unfold cylAdjointFun
  exact (CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _).trans_eq (by ring)

private def cylAdjointCLM {σ : ℝ} : CylinderHolder σ Tensor →L[ℝ] CylinderHolder σ Tensor :=
  LinearMap.mkContinuous
    { toFun := cylAdjointFun
      map_add' := fun A B => by
        apply CylinderHolder.ext
        intro x
        change ContinuousLinearMap.adjoint (A x + B x) =
          ContinuousLinearMap.adjoint (A x) + ContinuousLinearMap.adjoint (B x)
        exact map_add _ (A x) (B x)
      map_smul' := fun r A => by
        apply CylinderHolder.ext
        intro x
        change ContinuousLinearMap.adjoint (r • A x) =
          r • ContinuousLinearMap.adjoint (A x)
        exact map_smul _ r (A x) }
    2 norm_cylAdjointFun_le

@[simp] private theorem cylAdjointCLM_apply {σ : ℝ} (A : CylinderHolder σ Tensor)
    (x : ↥cylinderClosure) : cylAdjointCLM A x = (A x).adjoint := rfl

private theorem norm_cylAdjointCLM_le {σ : ℝ} : ‖cylAdjointCLM (σ := σ)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_cylAdjointFun_le

private def cylIdTensor {σ : ℝ} : CylinderHolder σ Tensor :=
  CylinderHolder.ofBounds continuous_const 1 0 zero_le_one le_rfl
    (fun _ => ContinuousLinearMap.norm_id_le)
    (fun _ _ => by simp)

@[simp] private theorem cylIdTensor_apply {σ : ℝ} (x : ↥cylinderClosure) :
    (cylIdTensor (σ := σ)) x = ContinuousLinearMap.id ℝ Cartesian := rfl

private def cylStressGradCLM {σ : ℝ} : CylinderHolder σ Tensor →L[ℝ] CylinderHolder σ Tensor :=
  ContinuousLinearMap.id ℝ (CylinderHolder σ Tensor) + cylAdjointCLM

private theorem norm_cylStressGradCLM_le {σ : ℝ} : ‖cylStressGradCLM (σ := σ)‖ ≤ 3 :=
  ((norm_add_le (ContinuousLinearMap.id ℝ (CylinderHolder σ Tensor)) cylAdjointCLM).trans
    (add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := CylinderHolder σ Tensor))
      norm_cylAdjointCLM_le)).trans_eq (by norm_num)

private def cylStressPressFun {σ : ℝ} (p : CylinderHolder σ ℝ) : CylinderHolder σ Tensor :=
  CylinderHolder.ofBounds
    ((Continuous.neg ((continuous_id.smul continuous_const :
      Continuous fun r : ℝ => r • ContinuousLinearMap.id ℝ Cartesian))).comp p.continuous_toFun)
    (cylSupENorm p).toReal (cylIncENorm σ p).toReal
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (fun x => by
      change ‖-(p x • ContinuousLinearMap.id ℝ Cartesian)‖ ≤ (cylSupENorm p).toReal
      rw [norm_neg, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (p.norm_apply_le_supNorm x))
    (fun x y => by
      change ‖-(p x • ContinuousLinearMap.id ℝ Cartesian) -
          (-(p y • ContinuousLinearMap.id ℝ Cartesian))‖ ≤
        (cylIncENorm σ p).toReal * dist x.1 y.1 ^ σ
      rw [neg_sub_neg,
        show p y • ContinuousLinearMap.id ℝ Cartesian - p x • ContinuousLinearMap.id ℝ Cartesian =
          (p y - p x) • ContinuousLinearMap.id ℝ Cartesian from (sub_smul _ _ _).symm, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (by simpa only [dist_comm] using p.norm_sub_le_incNorm y x))

private theorem norm_cylStressPressFun_le {σ : ℝ} (p : CylinderHolder σ ℝ) :
    ‖cylStressPressFun p‖ ≤ 1 * ‖p‖ := by
  unfold cylStressPressFun
  exact (CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _).trans_eq
    (p.norm_eq_sup_add_inc.symm.trans (one_mul _).symm)

private def cylStressPressCLM {σ : ℝ} : CylinderHolder σ ℝ →L[ℝ] CylinderHolder σ Tensor :=
  LinearMap.mkContinuous
    { toFun := cylStressPressFun
      map_add' := fun p₁ p₂ => by
        apply CylinderHolder.ext
        intro x
        apply ContinuousLinearMap.ext
        intro v
        change -(((p₁ x + p₂ x) • v)) = -(p₁ x • v) + -(p₂ x • v)
        rw [add_smul, neg_add]
      map_smul' := fun r p => by
        apply CylinderHolder.ext
        intro x
        change -((r * p x) • ContinuousLinearMap.id ℝ Cartesian) =
          r • (-(p x • ContinuousLinearMap.id ℝ Cartesian))
        rw [mul_smul, smul_neg] }
    1 norm_cylStressPressFun_le

@[simp] private theorem cylStressPressCLM_apply {σ : ℝ} (p : CylinderHolder σ ℝ)
    (x : ↥cylinderClosure) :
    cylStressPressCLM p x = -(p x • ContinuousLinearMap.id ℝ Cartesian) := rfl

private theorem norm_cylStressPressCLM_le {σ : ℝ} : ‖cylStressPressCLM (σ := σ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one norm_cylStressPressFun_le

@[simp] private theorem cylStress_apply {σ : ℝ} (p : CylinderHolder σ ℝ)
    (A : CylinderHolder σ Tensor) (x : ↥cylinderClosure) :
    (cylStressPressCLM p + cylStressGradCLM A) x = stress 1 (p x) (A x) := by
  ext v i
  change ((cylStressPressCLM p x) v + ((A x) v + (cylAdjointCLM A x) v)) i =
    (stress 1 (p x) (A x) v) i
  simp only [cylStressPressCLM_apply, cylAdjointCLM_apply, stress, strain, mul_one,
    PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, neg_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

private def cylDivFun {σ : ℝ} (A : CylinderHolder σ Tensor) : CylinderHolder σ ℝ :=
  have hCont : Continuous (fun x : ↥cylinderClosure => divergenceOf (A x)) := by
    unfold divergenceOf
    exact continuous_finsetSum _ fun j _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)).continuous).comp
          A.continuous_toFun)
  CylinderHolder.ofBounds hCont (3 * ‖A‖) (3 * ‖A‖) (by positivity) (by positivity)
    (fun x => by
      rw [Real.norm_eq_abs]; unfold divergenceOf
      calc
        |∑ j : Fin 3, (A x (EuclideanSpace.single j 1)) j|
            ≤ ∑ j : Fin 3, |(A x (EuclideanSpace.single j 1)) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 3, ‖A x (EuclideanSpace.single j 1)‖ := Finset.sum_le_sum fun j _ => by
              rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
        _ ≤ ∑ _j : Fin 3, ‖A x‖ := Finset.sum_le_sum fun j _ =>
              (A x).le_opNorm _ |>.trans (by simp)
        _ ≤ ∑ _j : Fin 3, ‖A‖ := Finset.sum_le_sum fun _ _ => A.norm_apply_le x
        _ = 3 * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul])
    (fun x y => by
      rw [Real.norm_eq_abs]; unfold divergenceOf
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j : Fin 3, ((A x (EuclideanSpace.single j 1)) j - (A y (EuclideanSpace.single j 1)) j)|
            ≤ ∑ j : Fin 3, |((A x - A y) (EuclideanSpace.single j 1)) j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp)
        _ ≤ ∑ j : Fin 3, ‖(A x - A y) (EuclideanSpace.single j 1)‖ :=
              Finset.sum_le_sum fun j _ => by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
        _ ≤ ∑ _j : Fin 3, ‖A x - A y‖ := Finset.sum_le_sum fun j _ =>
              (A x - A y).le_opNorm _ |>.trans (by simp)
        _ ≤ ∑ _j : Fin 3, ‖A‖ * dist x.1 y.1 ^ σ := Finset.sum_le_sum fun _ _ => A.norm_sub_le_holder x y
        _ = (3 * ‖A‖) * dist x.1 y.1 ^ σ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private theorem norm_cylDivFun_le {σ : ℝ} (A : CylinderHolder σ Tensor) :
    ‖cylDivFun A‖ ≤ 6 * ‖A‖ := by
  unfold cylDivFun
  exact (CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _).trans_eq (by ring)

private def cylDivCLM {σ : ℝ} : CylinderHolder σ Tensor →L[ℝ] CylinderHolder σ ℝ :=
  LinearMap.mkContinuous
    { toFun := cylDivFun
      map_add' := fun _ _ => by ext x; simp [cylDivFun, divergenceOf, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext x; simp [cylDivFun, divergenceOf, Finset.mul_sum] }
    6 norm_cylDivFun_le

@[simp] private theorem cylDivCLM_apply {σ : ℝ} (A : CylinderHolder σ Tensor) (x : ↥cylinderClosure) :
    cylDivCLM A x = divergenceOf (A x) := rfl

private theorem norm_cylDivCLM_le {σ : ℝ} : ‖cylDivCLM (σ := σ)‖ ≤ 6 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_cylDivFun_le

/-! ## Section 2: Majorant bounds, analytic geometric factors, `K`, and `Load` -/

private def majorantSeriesBound (q : FormalMultilinearSeries ℝ ℝ ℝ) (m : ℕ) : ℝ :=
  (Nat.factorial m : ℝ) *
    ∑' s : (Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }),
      (‖q (m + s.1)‖₊ : ℝ) * (1 / 2 : ℝ) ^ s.1

private theorem majorantSeriesBound_nonneg (q : FormalMultilinearSeries ℝ ℝ ℝ) (m : ℕ) :
    0 ≤ majorantSeriesBound q m := by
  unfold majorantSeriesBound
  exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => by positivity)

private theorem norm_iteratedFDeriv_le_majorantSeriesBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    (hp : HasFPowerSeriesOnBall f p 0 1) (q : FormalMultilinearSeries ℝ ℝ ℝ) (hq : 1 ≤ q.radius)
    (hpq : ∀ n : ℕ, ‖p n‖ ≤ ‖q n‖) (m : ℕ) :
    ∀ u ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖iteratedFDeriv ℝ m f u‖ ≤ majorantSeriesBound q m := by
  let S_idx := Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }
  have hlt : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < q.radius :=
    (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1).trans_le hq
  have hSummNN : Summable fun s : S_idx => ‖q (m + s.1)‖₊ * (1 / 2 : ℝ≥0) ^ s.1 :=
    q.changeOriginSeries_summable_aux₂ hlt m
  have hSumm : Summable fun s : S_idx => (‖q (m + s.1)‖₊ : ℝ) * (1 / 2 : ℝ) ^ s.1 :=
    (NNReal.summable_coe.mpr hSummNN).congr fun s => by push_cast; rfl
  let M_ser : ℝ := ∑' s : S_idx, (‖q (m + s.1)‖₊ : ℝ) * (1 / 2 : ℝ) ^ s.1
  have hM_ser : 0 ≤ M_ser := tsum_nonneg fun _ => by positivity
  intro u hu
  have hu_le : ‖u‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hu_lt : (‖u‖₊ : ℝ≥0∞) < 1 := by
    calc
      (‖u‖₊ : ℝ≥0∞) = ‖u‖ₑ := rfl
      _ = ENNReal.ofReal ‖u‖ := (ofReal_norm u).symm
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  have hu_nn : ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    calc
      ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖u‖ := (ofReal_norm u).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hu_le
      _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simp
  have hHalf_le : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ 1 - ((‖u - 0‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [sub_zero]
    have hAdd : ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
      calc
        ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞)
            ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) := add_le_add hu_nn le_rfl
        _ = 1 := by rw [← ENNReal.coe_add, add_halves]; rfl
    exact ENNReal.le_sub_of_add_le_left (by norm_num) hAdd
  have hChange0 : HasFPowerSeriesOnBall f (p.changeOrigin u) u (1 - ((‖u - 0‖₊ : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [sub_zero, zero_add] using hp.changeOrigin hu_lt
  have hChange : HasFPowerSeriesOnBall f (p.changeOrigin u) u ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
    hChange0.mono (by norm_num) hHalf_le
  have hFDeriv : ∀ v : Fin m → E,
      iteratedFDeriv ℝ m f u v = ∑ σ : Equiv.Perm (Fin m), (p.changeOrigin u m) fun i => v (σ i) :=
    fun v => hChange.iteratedFDeriv_eq_sum_of_completeSpace v
  have hTermBound : ‖p.changeOrigin u m‖ ≤ M_ser := by
    have hRad_u : ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) < p.radius :=
      (hu_nn.trans_lt (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)).trans_le hp.r_le
    have hnn := p.nnnorm_changeOrigin_le m hRad_u
    rw [← NNReal.coe_le_coe] at hnn
    have hSumm_p : Summable fun s : S_idx => (‖p (m + s.1)‖₊ : ℝ) * (‖u‖₊ : ℝ) ^ s.1 :=
      (NNReal.summable_coe.mpr (p.changeOriginSeries_summable_aux₂ hRad_u m)).congr fun s => by
        push_cast; rfl
    calc
      ‖p.changeOrigin u m‖ ≤ ∑' s : S_idx, (‖p (m + s.1)‖₊ : ℝ) * (‖u‖₊ : ℝ) ^ s.1 := by
        simpa [NNReal.coe_tsum, coe_nnnorm] using hnn
      _ ≤ M_ser := hSumm_p.tsum_le_tsum (fun s => by
        have hpn : (‖p (m + s.1)‖₊ : ℝ) ≤ (‖q (m + s.1)‖₊ : ℝ) := hpq (m + s.1)
        have hun : (‖u‖₊ : ℝ) ≤ 1 / 2 := hu_le
        exact mul_le_mul hpn (pow_le_pow_left₀ (NNReal.coe_nonneg _) hun s.1)
          (pow_nonneg (NNReal.coe_nonneg _) s.1) (NNReal.coe_nonneg _)) hSumm
  refine (ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM_ser) fun v => ?_).trans_eq rfl
  rw [hFDeriv v]
  calc
    ‖∑ σ : Equiv.Perm (Fin m), (p.changeOrigin u m) fun i => v (σ i)‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖(p.changeOrigin u m) fun i => v (σ i)‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ‖p.changeOrigin u m‖ * ∏ i, ‖v (σ i)‖ :=
        Finset.sum_le_sum fun σ _ => (p.changeOrigin u m).le_opNorm _
    _ = ∑ _σ : Equiv.Perm (Fin m), ‖p.changeOrigin u m‖ * ∏ i, ‖v i‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Equiv.prod_comp σ fun i => ‖v i‖]
    _ = (Nat.factorial m : ℝ) * (‖p.changeOrigin u m‖ * ∏ i, ‖v i‖) := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (Nat.factorial m : ℝ) * (M_ser * ∏ i, ‖v i‖) := by gcongr
    _ = (Nat.factorial m : ℝ) * M_ser * ∏ i, ‖v i‖ := by ring

private def oneAddRpowBound (a : ℝ) (m : ℕ) : ℝ :=
  majorantSeriesBound (binomialSeries ℝ a) m

private theorem oneAddRpowBound_nonneg (a : ℝ) (m : ℕ) : 0 ≤ oneAddRpowBound a m :=
  majorantSeriesBound_nonneg _ m

private theorem norm_iteratedFDeriv_oneAddRpow_le_bound {σ : ℝ} (a : ℝ) (m : ℕ)
    {u : CylinderHolder σ ℝ} (hu : u ∈ Metric.closedBall (0 : CylinderHolder σ ℝ) (1 / 2)) :
    ‖iteratedFDeriv ℝ m (oneAddRpow (σ := σ) a) u‖ ≤ oneAddRpowBound a m :=
  norm_iteratedFDeriv_le_majorantSeriesBound (oneAddRpow_hasFPowerSeriesOnBall a)
    (binomialSeries ℝ a) binomialSeries_radius_ge_one (fun n => by
      have h := norm_algebraBinomialSeries_le (A := CylinderHolder σ ℝ) a n
      have hq : |Ring.choose a n| ≤ ‖binomialSeries ℝ a n‖ := by
        have h1 := (binomialSeries ℝ a n).le_opNorm (fun _ => (1 : ℝ))
        rw [binomialSeries_apply] at h1
        simpa using h1
      exact h.trans hq) m u hu

private def ringInverseBound (m : ℕ) : ℝ :=
  majorantSeriesBound (formalMultilinearSeries_geometric ℝ ℝ) m

private theorem ringInverseBound_nonneg (m : ℕ) : 0 ≤ ringInverseBound m :=
  majorantSeriesBound_nonneg _ m

private theorem norm_iteratedFDeriv_ringInverse_one_add_le_bound
    (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
    [Nontrivial A] (m : ℕ) {T : A} (hT : T ∈ Metric.closedBall (0 : A) (1 / 2)) :
    ‖iteratedFDeriv ℝ m (fun x : A => Ring.inverse (1 + x)) T‖ ≤ ringInverseBound m :=
  norm_iteratedFDeriv_le_majorantSeriesBound (hasFPowerSeriesOnBall_inverse_one_add ℝ A)
    (formalMultilinearSeries_geometric ℝ ℝ)
    (one_le_formalMultilinearSeries_geometric_radius ℝ ℝ)
    (fun n => by
      rw [alternatingGeometricSeries_apply_norm]
      simp [formalMultilinearSeries_geometric_eq_ofScalars]) m T hT

private theorem analyticOnNhd_bilin {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f : E → F₁} {g : E → F₂} {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => B (f x) (g x)) s :=
  fun x hx => (B.analyticAt_bilinear (f x, g x)).comp₂ (hf x hx) (hg x hx)

private theorem norm_iteratedFDeriv_bilin_le {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f : E → F₁} {g : E → F₂} {s : Set E}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s)
    {n : ℕ} {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖B‖ * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have hfCD : ContDiffOn ℝ (⊤ : ℕ∞) f s := hf.contDiffOn hs.uniqueDiffOn
  have hgCD : ContDiffOn ℝ (⊤ : ℕ∞) g s := hg.contDiffOn hs.uniqueDiffOn
  have hB_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B (f y)) s := B.contDiff.comp_contDiffOn hfCD
  have hle := norm_iteratedFDerivWithin_clm_apply hB_f hgCD hs.uniqueDiffOn hx
    (n := n) (N := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at hle
  refine hle.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hi_le : (i : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hBf_i := B.norm_iteratedFDerivWithin_comp_left
    (hfCD x hx) hs.uniqueDiffOn hx hi_le
  rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen i hs hx] at hBf_i
  have hgi := norm_nonneg (iteratedFDeriv ℝ (n - i) g x)
  calc
    (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => B (f y)) s x‖ *
        ‖iteratedFDerivWithin ℝ (n - i) g s x‖
        = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => B (f y)) x‖ *
            ‖iteratedFDeriv ℝ (n - i) g x‖ := by
          rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (n - i) hs hx]
    _ ≤ (n.choose i : ℝ) * (‖B‖ * ‖iteratedFDeriv ℝ i f x‖) *
            ‖iteratedFDeriv ℝ (n - i) g x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBf_i (Nat.cast_nonneg _)) hgi
    _ = (n.choose i : ℝ) * ‖B‖ * ‖iteratedFDeriv ℝ i f x‖ *
            ‖iteratedFDeriv ℝ (n - i) g x‖ := by ring

private theorem norm_iteratedFDeriv_clm_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ⊤ f s) {n : ℕ} {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := L.norm_iteratedFDerivWithin_comp_left (hf x hx) hs.uniqueDiffOn hx (n := n) (N := ⊤) le_top
  simpa only [Function.comp_def, iteratedFDerivWithin_of_isOpen n hs hx] using h

private theorem norm_iteratedFDeriv_clm_comp_of_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖)
    {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) {n : ℕ} {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ C * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := L.iteratedFDeriv_comp_left
    (((hf x hx).contDiffAt (hs.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)))
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [show (fun y => L (f y)) = L ∘ f from rfl, h]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun v => ?_
  calc
    ‖L ((iteratedFDeriv ℝ n f x) v)‖ ≤ C * ‖(iteratedFDeriv ℝ n f x) v‖ := hL _
    _ ≤ C * (‖iteratedFDeriv ℝ n f x‖ * ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ n f x).le_opNorm v) hC
    _ = C * ‖iteratedFDeriv ℝ n f x‖ * ∏ i, ‖v i‖ := by ring

private theorem norm_iteratedFDeriv_bilin_of_bound_le {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (hB_le : ∀ v₁ v₂, ‖B v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖)
    {f : E → F₁} {g : E → F₂} {s : Set E}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s)
    {n : ℕ} {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * C * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have hfCD : ContDiffOn ℝ (⊤ : ℕ∞) f s := hf.contDiffOn hs.uniqueDiffOn
  have hgCD : ContDiffOn ℝ (⊤ : ℕ∞) g s := hg.contDiffOn hs.uniqueDiffOn
  have hB_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B (f y)) s := B.contDiff.comp_contDiffOn hfCD
  have hle := norm_iteratedFDerivWithin_clm_apply hB_f hgCD hs.uniqueDiffOn hx
    (n := n) (N := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at hle
  refine hle.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hBf_i : ‖iteratedFDeriv ℝ i (fun y => B (f y)) x‖ ≤ C * ‖iteratedFDeriv ℝ i f x‖ :=
    norm_iteratedFDeriv_clm_comp_of_le B hC
      (fun v₁ => ContinuousLinearMap.opNorm_le_bound (B v₁) (mul_nonneg hC (norm_nonneg v₁))
        (fun v₂ => (hB_le v₁ v₂).trans_eq (by ring)))
      hs hfCD hx
  have hgi := norm_nonneg (iteratedFDeriv ℝ (n - i) g x)
  calc
    (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => B (f y)) s x‖ *
        ‖iteratedFDerivWithin ℝ (n - i) g s x‖
        = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => B (f y)) x‖ *
            ‖iteratedFDeriv ℝ (n - i) g x‖ := by
          rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (n - i) hs hx]
    _ ≤ (n.choose i : ℝ) * (C * ‖iteratedFDeriv ℝ i f x‖) *
            ‖iteratedFDeriv ℝ (n - i) g x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBf_i (Nat.cast_nonneg _)) hgi
    _ = (n.choose i : ℝ) * C * ‖iteratedFDeriv ℝ i f x‖ *
            ‖iteratedFDeriv ℝ (n - i) g x‖ := by ring

private theorem norm_iteratedFDeriv_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    {m : ℕ} (hm : (m : ℕ∞ω) ≤ n) :
    ‖iteratedFDeriv ℝ m (f + g) x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  rw [iteratedFDeriv_add_apply (hf.of_le hm) (hg.of_le hm)]
  exact norm_add_le _ _

private theorem norm_iteratedFDeriv_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    {m : ℕ} (hm : (m : ℕ∞ω) ≤ n) :
    ‖iteratedFDeriv ℝ m (f - g) x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  rw [iteratedFDeriv_sub_apply (hf.of_le hm) (hg.of_le hm)]
  exact norm_sub_le _ _

private theorem clm_iteratedFDeriv_succ_succ {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ (k + 2) L x = 0 := by
  rw [← norm_le_zero_iff]
  have hf : fderiv ℝ (⇑L) = fun _ => L := funext fun y => L.fderiv
  rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

private theorem norm_clm_iteratedFDeriv_succ_succ {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 2) L x‖ = 0 := by
  rw [clm_iteratedFDeriv_succ_succ L k x, norm_zero]

private theorem norm_iteratedFDeriv_oneAddRpow_comp_le {σ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {f : E → CylinderHolder σ ℝ}
    {s : Set E} (hs : IsOpen s) (hf : AnalyticOnNhd ℝ f s)
    (hMap : ∀ x ∈ s, f x ∈ Metric.closedBall (0 : CylinderHolder σ ℝ) (1 / 2))
    {D : ℝ} (hD : ∀ i : ℕ, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ D)
    {n : ℕ} {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => oneAddRpow a (f y)) x‖ ≤
      (Nat.factorial n : ℝ) *
        (Finset.sum (Finset.range (n + 1)) fun i => oneAddRpowBound a i) *
        (max 1 D) ^ n := by
  let Ctot : ℝ := Finset.sum (Finset.range (n + 1)) fun i => oneAddRpowBound a i
  have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun i _ => oneAddRpowBound_nonneg a i
  have hBallSub : Metric.closedBall (0 : CylinderHolder σ ℝ) (1 / 2) ⊆ Metric.ball 0 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hgCD : ContDiffOn ℝ ⊤ (oneAddRpow (σ := σ) a) (Metric.ball 0 1) :=
    (oneAddRpow_analyticOnNhd a).contDiffOn Metric.isOpen_ball.uniqueDiffOn
  have hComp := norm_iteratedFDerivWithin_comp_le hgCD (hf.contDiffOn hs.uniqueDiffOn)
    (n := n) (N := ⊤) le_top
    Metric.isOpen_ball.uniqueDiffOn hs.uniqueDiffOn (fun y hy => hBallSub (hMap y hy)) hx
    (C := Ctot) (D := max 1 D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (hBallSub (hMap x hx))]
      have hi_mem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have h1 := norm_iteratedFDeriv_oneAddRpow_le_bound a i (hMap x hx)
      exact h1.trans (Finset.single_le_sum (fun j _ => oneAddRpowBound_nonneg a j) hi_mem))
    (fun i hi₁ _ => by
      rw [iteratedFDerivWithin_of_isOpen i hs hx]
      have hDx : ‖iteratedFDeriv ℝ i f x‖ ≤ max 1 D := (hD i x hx).trans (le_max_right _ _)
      have hPow : max 1 D ≤ (max 1 D) ^ i := le_self_pow₀ (le_max_left 1 D) (by omega)
      exact hDx.trans hPow)
  simpa only [Function.comp_def, iteratedFDerivWithin_of_isOpen n hs hx] using hComp

private def suppValCLM (σ M : ℝ) :
    CylinderSupportedHolder σ M ℝ →L[ℝ] CylinderHolder σ ℝ :=
  LinearMap.mkContinuous
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by rw [one_mul]; rfl)

private def uCyl {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] CylinderSupportedHolder σ M ℝ :=
  (lineSupportedToCylinder hσ₀).comp (wpToSupp0 hσ₀ hσ₁)

private def vCyl {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] CylinderSupportedHolder σ M ℝ :=
  (lineSupportedToCylinder hσ₀).comp (wpDerivToSupp0 hσ₀ hσ₁)

private def w2Cyl {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    WindowPerturbation σ M →L[ℝ] CylinderSupportedHolder σ M ℝ :=
  (lineSupportedToCylinder hσ₀).comp wpDeriv2ToSupp0

@[simp] private theorem uCyl_apply {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ↥cylinderClosure) :
    (uCyl hσ₀ hσ₁ w).val x = w.onReal (x.1 2) := rfl

@[simp] private theorem vCyl_apply {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ↥cylinderClosure) :
    (vCyl hσ₀ hσ₁ w).val x = deriv w.onReal (x.1 2) := rfl

@[simp] private theorem w2Cyl_apply {σ M : ℝ} (hσ₀ : 0 ≤ σ)
    (w : WindowPerturbation σ M) (x : ↥cylinderClosure) :
    (w2Cyl hσ₀ w).val x = deriv (deriv w.onReal) (x.1 2) := rfl

private theorem norm_lineSupportedToCylinder_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    ‖lineSupportedToCylinder (M := M) hσ₀‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private theorem norm_uCyl_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖uCyl (M := M) hσ₀ hσ₁‖ ≤ 6 :=
  (opNorm_comp_le _ _).trans ((mul_le_mul (norm_lineSupportedToCylinder_le hσ₀)
    (norm_wpToSupp0_le hσ₀ hσ₁) (norm_nonneg (wpToSupp0 hσ₀ hσ₁)) (by norm_num)).trans_eq (by norm_num))

private theorem norm_vCyl_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖vCyl (M := M) hσ₀ hσ₁‖ ≤ 6 :=
  (opNorm_comp_le _ _).trans ((mul_le_mul (norm_lineSupportedToCylinder_le hσ₀)
    (norm_wpDerivToSupp0_le hσ₀ hσ₁) (norm_nonneg (wpDerivToSupp0 hσ₀ hσ₁)) (by norm_num)).trans_eq (by norm_num))

private theorem norm_w2Cyl_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    ‖w2Cyl (M := M) hσ₀‖ ≤ 4 :=
  (opNorm_comp_le _ _).trans ((mul_le_mul (norm_lineSupportedToCylinder_le hσ₀)
    norm_wpDeriv2ToSupp0_le (norm_nonneg (wpDeriv2ToSupp0 (σ := σ) (M := M))) (by norm_num)).trans_eq (by norm_num))

private def invH {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ ℝ :=
  oneAddRpow (-1) (uCyl hσ₀ hσ₁ w).val

private def vSqCyl {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ ℝ :=
  (vCyl hσ₀ hσ₁ w).val * (vCyl hσ₀ hσ₁ w).val

private def invN {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ ℝ :=
  oneAddRpow (-1 / 2) (vSqCyl hσ₀ hσ₁ w)

private def invN3 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ ℝ :=
  oneAddRpow (-3 / 2) (vSqCyl hσ₀ hσ₁ w)

private def hSqMinusOne {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ ℝ :=
  (2 : ℝ) • (uCyl hσ₀ hσ₁ w).val + (uCyl hσ₀ hσ₁ w).val * (uCyl hσ₀ hσ₁ w).val

private def cylT_rad {σ : ℝ} : CylinderHolder σ Tensor :=
  let T0 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) (1 : ℝ))
  CylinderHolder.ofBounds continuous_const ‖T0‖ 0 (norm_nonneg T0) le_rfl
    (fun _ => le_rfl) (fun _ _ => by simp)

@[simp] private theorem cylT_rad_apply {σ : ℝ} (x : ↥cylinderClosure) (v : Cartesian) :
    cylT_rad (σ := σ) x v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  ext i
  fin_cases i <;> simp [cylT_rad, EuclideanSpace.proj]

private def cylT_ax {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) : CylinderHolder σ Tensor :=
  let e0 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) (1 : ℝ))
  let e1 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) (1 : ℝ))
  let c0 : CylinderHolder σ Tensor :=
    CylinderHolder.ofBounds continuous_const ‖e0‖ 0 (norm_nonneg e0) le_rfl
      (fun _ => le_rfl) (fun _ _ => by simp)
  let c1 : CylinderHolder σ Tensor :=
    CylinderHolder.ofBounds continuous_const ‖e1‖ 0 (norm_nonneg e1) le_rfl
      (fun _ => le_rfl) (fun _ _ => by simp)
  CylinderHolder.cylSMulCLM (transverseCoord 0 hσ₀ hσ₁) c0 +
    CylinderHolder.cylSMulCLM (transverseCoord 1 hσ₀ hσ₁) c1

@[simp] private theorem cylT_ax_apply {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (x : ↥cylinderClosure) (v : Cartesian) :
    cylT_ax hσ₀ hσ₁ x v = WithLp.toLp 2 ![x.1 0 * v 2, x.1 1 * v 2, 0] := by
  ext i
  fin_cases i <;> simp [cylT_ax, transverseCoord, EuclideanSpace.proj]

private def JMinusI {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderHolder σ Tensor :=
  CylinderHolder.cylSMulCLM (-((uCyl hσ₀ hσ₁ w).val * invH hσ₀ hσ₁ w)) cylT_rad -
    CylinderHolder.cylSMulCLM ((vCyl hσ₀ hσ₁ w).val * invH hσ₀ hσ₁ w) (cylT_ax hσ₀ hσ₁)

private theorem norm_uCyl_lt_half {σ M : ℝ} {hσ₀ : 0 ≤ σ} {hσ₁ : σ ≤ 1}
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) :
    ‖(uCyl hσ₀ hσ₁ w).val‖ < 1 / 2 := by
  have h1 := ((suppValCLM σ M).comp (uCyl hσ₀ hσ₁)).le_opNorm w
  have hOp : ‖(suppValCLM σ M).comp (uCyl hσ₀ hσ₁)‖ ≤ 6 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_uCyl_le hσ₀ hσ₁) (norm_nonneg (uCyl hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))
  change ‖(uCyl hσ₀ hσ₁ w).val‖ ≤ ‖(suppValCLM σ M).comp (uCyl hσ₀ hσ₁)‖ * ‖w‖ at h1
  nlinarith [norm_nonneg w]

private theorem norm_vCyl_lt_half {σ M : ℝ} {hσ₀ : 0 ≤ σ} {hσ₁ : σ ≤ 1}
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) :
    ‖(vCyl hσ₀ hσ₁ w).val‖ < 1 / 2 := by
  have h1 := ((suppValCLM σ M).comp (vCyl hσ₀ hσ₁)).le_opNorm w
  have hOp : ‖(suppValCLM σ M).comp (vCyl hσ₀ hσ₁)‖ ≤ 6 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_vCyl_le hσ₀ hσ₁) (norm_nonneg (vCyl hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))
  change ‖(vCyl hσ₀ hσ₁ w).val‖ ≤ ‖(suppValCLM σ M).comp (vCyl hσ₀ hσ₁)‖ * ‖w‖ at h1
  nlinarith [norm_nonneg w]

private theorem norm_vSqCyl_lt_half {σ M : ℝ} {hσ₀ : 0 ≤ σ} {hσ₁ : σ ≤ 1}
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) :
    ‖vSqCyl hσ₀ hσ₁ w‖ < 1 / 2 := by
  have hv := norm_vCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw
  have hMul : ‖vSqCyl hσ₀ hσ₁ w‖ ≤ ‖(vCyl hσ₀ hσ₁ w).val‖ * ‖(vCyl hσ₀ hσ₁ w).val‖ :=
    norm_mul_le _ _
  nlinarith [norm_nonneg (vCyl hσ₀ hσ₁ w).val]

private theorem JMinusI_apply_of_lt {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) (x : ↥cylinderClosure) :
    JMinusI hσ₀ hσ₁ w x =
      inverseDifferential 1 (fun z => 1 + w.onReal z) x.1 - ContinuousLinearMap.id ℝ Cartesian := by
  have hu : ‖(uCyl hσ₀ hσ₁ w).val‖ < 1 := (norm_uCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw).trans (by norm_num)
  have hpos : 0 < 1 + w.onReal (x.1 2) := by
    have habs : |w.onReal (x.1 2)| ≤ ‖w‖ := w.val.abs_apply_le (x.1 2)
    linarith [abs_le.mp habs]
  ext v i
  change (-((uCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_rad (σ := σ) x v -
      ((vCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_ax hσ₀ hσ₁ x v) i =
    (inverseDifferential 1 (fun z => 1 + w.onReal z) x.1 v - v) i
  have hInv : invH hσ₀ hσ₁ w x = (1 + w.onReal (x.1 2))⁻¹ := by
    rw [invH, oneAddRpow_apply (-1) hu x, uCyl_apply, Real.rpow_neg_one]
  have hDeriv : deriv (fun z => 1 + w.onReal z) (x.1 2) = deriv w.onReal (x.1 2) :=
    congrFun (deriv_const_add' (1 : ℝ)) (x.1 2)
  have hFrac : -(w.onReal (x.1 2) * (1 + w.onReal (x.1 2))⁻¹) =
      (1 + w.onReal (x.1 2))⁻¹ - 1 := by
    field_simp [hpos.ne']
    ring
  rw [hInv, cylT_rad_apply, cylT_ax_apply, uCyl_apply, vCyl_apply, inverseDifferential]
  fin_cases i
  · simp [radialDifferential_zero, hDeriv, div_eq_mul_inv, hFrac]; ring
  · simp [radialDifferential_one, hDeriv, div_eq_mul_inv, hFrac]; ring
  · simp [radialDifferential_two]

private theorem uCyl_zero_off {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) {x : ↥cylinderClosure} (hx : x.1 2 ∉ Icc (-(M + 1)) (M + 1)) :
    (uCyl hσ₀ hσ₁ w).val x = 0 :=
  (uCyl hσ₀ hσ₁ w).property x hx

private theorem vCyl_zero_off {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) {x : ↥cylinderClosure} (hx : x.1 2 ∉ Icc (-(M + 1)) (M + 1)) :
    (vCyl hσ₀ hσ₁ w).val x = 0 :=
  (vCyl hσ₀ hσ₁ w).property x hx

private theorem w2Cyl_zero_off {σ M : ℝ} (hσ₀ : 0 ≤ σ)
    (w : WindowPerturbation σ M) {x : ↥cylinderClosure} (hx : x.1 2 ∉ Icc (-(M + 1)) (M + 1)) :
    (w2Cyl hσ₀ w).val x = 0 :=
  (w2Cyl hσ₀ w).property x hx

private theorem JMinusI_zero_off {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) {x : ↥cylinderClosure}
    (hx : x.1 2 ∉ Icc (-(M + 1)) (M + 1)) :
    JMinusI hσ₀ hσ₁ w x = 0 := by
  change (-((uCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x)) • cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_ax hσ₀ hσ₁ x = 0
  rw [uCyl_zero_off hσ₀ hσ₁ w hx, vCyl_zero_off hσ₀ hσ₁ w hx, zero_mul, neg_zero]
  rw [zero_smul ℝ (cylT_rad (σ := σ) x), zero_smul ℝ (cylT_ax hσ₀ hσ₁ x), sub_zero]

private theorem hSqMinusOne_zero_off {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) {x : ↥cylinderClosure}
    (hx : x.1 2 ∉ Icc (-(M + 1)) (M + 1)) :
    hSqMinusOne hσ₀ hσ₁ w x = 0 := by
  change (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val x + (uCyl hσ₀ hσ₁ w).val x * (uCyl hσ₀ hσ₁ w).val x = 0
  rw [uCyl_zero_off hσ₀ hσ₁ w hx]
  ring

private theorem oneAddRpow_eval_eq {σ : ℝ} (a : ℝ) (u : CylinderHolder σ ℝ)
    {x₁ x₂ : ↥cylinderClosure} (hx : u x₁ = u x₂) :
    oneAddRpow a u x₁ = oneAddRpow a u x₂ := by
  let ev : CylinderHolder σ ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f x₁ - f x₂
        map_add' := fun f g => by change (f x₁ + g x₁) - (f x₂ + g x₂) = (f x₁ - f x₂) + (g x₁ - g x₂); ring
        map_smul' := fun r f => by change (r * f x₁) - (r * f x₂) = r * (f x₁ - f x₂); ring }
      2 (fun f => by
        change |f x₁ - f x₂| ≤ 2 * ‖f‖
        exact (abs_sub _ _).trans (by
          linarith [Real.norm_eq_abs (f x₁) ▸ f.norm_apply_le x₁,
            Real.norm_eq_abs (f x₂) ▸ f.norm_apply_le x₂]))
  have hZero : ∀ n : ℕ, ev (algebraBinomialSeries (CylinderHolder σ ℝ) a n (fun _ => u)) = 0 := by
    intro n
    simp only [algebraBinomialSeries, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
    rw [map_smul, smul_eq_mul]
    change Ring.choose a n * ((u ^ n) x₁ - (u ^ n) x₂) = 0
    have hpow : ∀ k : ℕ, (u ^ k) x₁ = (u x₁) ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k hk =>
          change (u ^ k * u) x₁ = _
          rw [show (u ^ k * u) x₁ = (u ^ k) x₁ * u x₁ from rfl, hk, pow_succ]
    have hpow2 : ∀ k : ℕ, (u ^ k) x₂ = (u x₂) ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k hk =>
          change (u ^ k * u) x₂ = _
          rw [show (u ^ k * u) x₂ = (u ^ k) x₂ * u x₂ from rfl, hk, pow_succ]
    rw [hpow n, hpow2 n, hx, sub_self, mul_zero]
  have hEv : ev (oneAddRpow a u) = 0 := by
    rw [oneAddRpow, FormalMultilinearSeries.sum]
    by_cases hSum : Summable fun n => algebraBinomialSeries (CylinderHolder σ ℝ) a n (fun _ => u)
    · rw [ev.map_tsum hSum]
      simp [hZero]
    · rw [tsum_eq_zero_of_not_summable hSum, map_zero]
  exact sub_eq_zero.mp hEv

private theorem cylT_rad_rotation {σ : ℝ} (φ : ℝ) (x : ↥cylinderClosure) :
    tensorConjugation (rotation (φ : Real.Angle))
        (cylT_rad (σ := σ) ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) =
      cylT_rad (σ := σ) x := by
  ext v i
  rw [tensorConjugation_apply, cylT_rad_apply, cylT_rad_apply]
  have hL : (rotation (φ : Real.Angle)).symm = rotation ((-φ : ℝ) : Real.Angle) := by
    ext y j
    rfl
  rw [hL, rotation_real, rotation_real]
  have hcs := Real.sin_sq_add_cos_sq φ
  fin_cases i
  · simp [rotateCartesian]; linear_combination v 0 * hcs
  · simp [rotateCartesian]; linear_combination v 1 * hcs
  · simp [rotateCartesian]

private theorem cylT_rad_reflection {σ : ℝ} (x : ↥cylinderClosure) :
    tensorConjugation reflection
        (cylT_rad (σ := σ) ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
      cylT_rad (σ := σ) x := by
  ext v i
  rw [tensorConjugation_apply, cylT_rad_apply, cylT_rad_apply]
  fin_cases i <;>
    simp [AppB.Lemma01OrthogonalAction.reflection_symm, AppB.Lemma01OrthogonalAction.reflection_apply]

private theorem cylT_ax_rotation {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (φ : ℝ) (x : ↥cylinderClosure) :
    tensorConjugation (rotation (φ : Real.Angle))
        (cylT_ax hσ₀ hσ₁ ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) =
      cylT_ax hσ₀ hσ₁ x := by
  ext v i
  rw [tensorConjugation_apply, cylT_ax_apply, cylT_ax_apply]
  have hL : (rotation (φ : Real.Angle)).symm = rotation ((-φ : ℝ) : Real.Angle) := by
    ext y j
    rfl
  rw [hL, rotation_real, rotation_real]
  have hcs := Real.sin_sq_add_cos_sq φ
  fin_cases i
  · simp [rotateCartesian]; linear_combination (x.1 0 * v 2) * hcs
  · simp [rotateCartesian]; linear_combination (x.1 1 * v 2) * hcs
  · simp [rotateCartesian]

private theorem cylT_ax_reflection {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (x : ↥cylinderClosure) :
    tensorConjugation reflection
        (cylT_ax hσ₀ hσ₁ ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
      cylT_ax hσ₀ hσ₁ x := by
  ext v i
  rw [tensorConjugation_apply, cylT_ax_apply, cylT_ax_apply]
  fin_cases i <;>
    simp [AppB.Lemma01OrthogonalAction.reflection_symm, AppB.Lemma01OrthogonalAction.reflection_apply]

private theorem JMinusI_rotation {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (φ : ℝ) (x : ↥cylinderClosure) :
    tensorConjugation (rotation (φ : Real.Angle))
        (JMinusI hσ₀ hσ₁ w ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) =
      JMinusI hσ₀ hσ₁ w x := by
  let x' : ↥cylinderClosure := ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩
  have hx2 : x'.1 2 = x.1 2 := by simp [x', rotateCartesian]
  have hu : (uCyl hσ₀ hσ₁ w).val x' = (uCyl hσ₀ hσ₁ w).val x := by simp [hx2]
  have hv : (vCyl hσ₀ hσ₁ w).val x' = (vCyl hσ₀ hσ₁ w).val x := by simp [hx2]
  have hInvH : invH hσ₀ hσ₁ w x' = invH hσ₀ hσ₁ w x := oneAddRpow_eval_eq (-1) _ hu
  change tensorConjugation (rotation (φ : Real.Angle))
      (-((uCyl hσ₀ hσ₁ w).val x' * invH hσ₀ hσ₁ w x') • cylT_rad (σ := σ) x' -
        ((vCyl hσ₀ hσ₁ w).val x' * invH hσ₀ hσ₁ w x') • cylT_ax hσ₀ hσ₁ x') =
    -((uCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_ax hσ₀ hσ₁ x
  rw [map_sub, map_smul, map_smul, hu, hv, hInvH, cylT_rad_rotation, cylT_ax_rotation]

private theorem JMinusI_reflection {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ↥cylinderClosure) :
    tensorConjugation reflection
        (JMinusI hσ₀ hσ₁ w ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
      JMinusI hσ₀ hσ₁ w x := by
  let x' : ↥cylinderClosure := ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩
  have hx2 : x'.1 2 = x.1 2 := rfl
  have hu : (uCyl hσ₀ hσ₁ w).val x' = (uCyl hσ₀ hσ₁ w).val x := by simp [hx2]
  have hv : (vCyl hσ₀ hσ₁ w).val x' = (vCyl hσ₀ hσ₁ w).val x := by simp [hx2]
  have hInvH : invH hσ₀ hσ₁ w x' = invH hσ₀ hσ₁ w x := oneAddRpow_eval_eq (-1) _ hu
  change tensorConjugation reflection
      (-((uCyl hσ₀ hσ₁ w).val x' * invH hσ₀ hσ₁ w x') • cylT_rad (σ := σ) x' -
        ((vCyl hσ₀ hσ₁ w).val x' * invH hσ₀ hσ₁ w x') • cylT_ax hσ₀ hσ₁ x') =
    -((uCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_ax hσ₀ hσ₁ x
  rw [map_sub, map_smul, map_smul, hu, hv, hInvH, cylT_rad_reflection, cylT_ax_reflection]

private theorem rotate_cyl_scalar_invariant {σ : ℝ} (f : CylinderHolder σ ℝ)
    (hax : ∀ z : ↥cylinderClosure, f z = f ⟨axialShift (z.1 2), axialShift_mem_cylinderClosure (z.1 2)⟩)
    (φ : ℝ) (x : ↥cylinderClosure) :
    f ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ = f x := by
  rw [hax _, hax x]
  simp [rotateCartesian]

private theorem reflect_cyl_scalar_invariant {σ : ℝ} (f : CylinderHolder σ ℝ)
    (hax : ∀ z : ↥cylinderClosure, f z = f ⟨axialShift (z.1 2), axialShift_mem_cylinderClosure (z.1 2)⟩)
    (x : ↥cylinderClosure) :
    f ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ = f x := by
  rw [hax _, hax x]
  rfl

private theorem hSqMinusOne_rotation {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (φ : ℝ) (x : ↥cylinderClosure) :
    hSqMinusOne hσ₀ hσ₁ w ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ =
      hSqMinusOne hσ₀ hσ₁ w x := by
  refine rotate_cyl_scalar_invariant (hSqMinusOne hσ₀ hσ₁ w) (fun z => ?_) φ x
  change (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val z + (uCyl hσ₀ hσ₁ w).val z * (uCyl hσ₀ hσ₁ w).val z =
    (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩ +
      (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩ * (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩
  simp [axialShift]

private theorem hSqMinusOne_reflection {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (x : ↥cylinderClosure) :
    hSqMinusOne hσ₀ hσ₁ w ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ =
      hSqMinusOne hσ₀ hσ₁ w x := by
  refine reflect_cyl_scalar_invariant (hSqMinusOne hσ₀ hσ₁ w) (fun z => ?_) x
  change (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val z + (uCyl hσ₀ hσ₁ w).val z * (uCyl hσ₀ hσ₁ w).val z =
    (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩ +
      (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩ * (uCyl hσ₀ hσ₁ w).val ⟨axialShift (z.1 2), _⟩
  simp [axialShift]

private def JMinusIO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderO2Tensor σ M :=
  ⟨⟨JMinusI hσ₀ hσ₁ w, fun _ hx => JMinusI_zero_off hσ₀ hσ₁ w hx⟩,
    ⟨fun φ x => JMinusI_rotation hσ₀ hσ₁ w φ x, fun x => JMinusI_reflection hσ₀ hσ₁ w x⟩⟩

private def hSqMinusOneO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    CylinderO2Scalar σ M :=
  ⟨⟨hSqMinusOne hσ₀ hσ₁ w, fun _ hx => hSqMinusOne_zero_off hσ₀ hσ₁ w hx⟩,
    ⟨fun φ x => hSqMinusOne_rotation hσ₀ hσ₁ w φ x, fun x => hSqMinusOne_reflection hσ₀ hσ₁ w x⟩⟩

private instance (priority := high) instSACG_CylinderO2Scalar {σ M : ℝ} :
    SeminormedAddCommGroup (CylinderO2Scalar σ M) :=
  (cylinderO2Submodule σ M).seminormedAddCommGroup

private instance (priority := high) instNACG_CylinderO2Scalar {σ M : ℝ} :
    NormedAddCommGroup (CylinderO2Scalar σ M) :=
  (cylinderO2Submodule σ M).normedAddCommGroup

private instance (priority := high) instNS_CylinderO2Scalar {σ M : ℝ} :
    NormedSpace ℝ (CylinderO2Scalar σ M) :=
  (cylinderO2Submodule σ M).normedSpace

private instance (priority := high) instSACG_CylinderO2Tensor {σ M : ℝ} :
    SeminormedAddCommGroup (CylinderO2Tensor σ M) :=
  (cylinderO2TensorSubmodule σ M).seminormedAddCommGroup

private instance (priority := high) instNACG_CylinderO2Tensor {σ M : ℝ} :
    NormedAddCommGroup (CylinderO2Tensor σ M) :=
  (cylinderO2TensorSubmodule σ M).normedAddCommGroup

private instance (priority := high) instNS_CylinderO2Tensor {σ M : ℝ} :
    NormedSpace ℝ (CylinderO2Tensor σ M) :=
  (cylinderO2TensorSubmodule σ M).normedSpace

private def cylSupReal {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) : ℝ :=
  (⨆ x : ↥cylinderClosure, ‖f x‖ₑ).toReal

private def cylIncReal {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) : ℝ :=
  (⨆ x : ↥cylinderClosure, ⨆ y : ↥cylinderClosure,
    if x = y then (0 : ℝ≥0∞) else ‖f x - f y‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ)).toReal

private theorem cylSupReal_nonneg {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) : 0 ≤ cylSupReal f := ENNReal.toReal_nonneg

private theorem cylIncReal_nonneg {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) : 0 ≤ cylIncReal f := ENNReal.toReal_nonneg

private theorem cyl_norm_eq_sup_add_inc {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) : ‖f‖ = cylSupReal f + cylIncReal f := by
  rw [CylinderHolder.norm_def]
  have hTop : cylHolderENorm σ f ≠ ⊤ := f.enorm_ne_top
  change (cylSupENorm f + cylIncENorm σ f).toReal = _
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hTop le_self_add) (ne_top_of_le_ne_top hTop le_add_self)]
  rfl

private theorem norm_apply_le_cylSupReal {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) (x : ↥cylinderClosure) : ‖f x‖ ≤ cylSupReal f := by
  have hle : ‖f x‖ₑ ≤ ⨆ y : ↥cylinderClosure, ‖f y‖ₑ := le_iSup (fun y => ‖f y‖ₑ) x
  have hTop : (⨆ y : ↥cylinderClosure, ‖f y‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top f.enorm_ne_top le_self_add
  simpa [cylSupReal, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hTop hle

private theorem norm_sub_le_cylIncReal {σ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (f : CylinderHolder σ F) (x y : ↥cylinderClosure) :
    ‖f x - f y‖ ≤ cylIncReal f * dist x.1 y.1 ^ σ := by
  classical
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg (cylIncReal_nonneg f) (Real.rpow_nonneg le_rfl _)
  · have hpow : 0 < dist x.1 y.1 ^ σ := Real.rpow_pos_of_pos (dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy)) _
    have hle : ‖f x - f y‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ) ≤
        ⨆ a : ↥cylinderClosure, ⨆ b : ↥cylinderClosure,
          if a = b then (0 : ℝ≥0∞) else ‖f a - f b‖ₑ / ENNReal.ofReal (dist a.1 b.1 ^ σ) :=
      le_iSup₂_of_le x y (by simp [hxy])
    have hTop : (⨆ a : ↥cylinderClosure, ⨆ b : ↥cylinderClosure,
        if a = b then (0 : ℝ≥0∞) else ‖f a - f b‖ₑ / ENNReal.ofReal (dist a.1 b.1 ^ σ)) ≠ ⊤ :=
      ne_top_of_le_ne_top f.enorm_ne_top le_add_self
    have hdiv : ENNReal.ofReal (‖f x - f y‖ / dist x.1 y.1 ^ σ) ≤ ENNReal.ofReal (cylIncReal f) := by
      rw [ENNReal.ofReal_div_of_pos hpow, ofReal_norm]
      rw [← ENNReal.ofReal_toReal hTop] at hle
      exact hle
    exact (div_le_iff₀ hpow).mp ((ENNReal.ofReal_le_ofReal_iff (cylIncReal_nonneg f)).mp hdiv)

private theorem norm_cylBilin_le {σ : ℝ} {A B C : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
    (m : A → B → C) (hm : ∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖)
    (hm_sub₁ : ∀ a₁ a₂ b, m (a₁ - a₂) b = m a₁ b - m a₂ b)
    (hm_sub₂ : ∀ a b₁ b₂, m a (b₁ - b₂) = m a b₁ - m a b₂)
    (f : CylinderHolder σ A) (g : CylinderHolder σ B) (fg : CylinderHolder σ C)
    (hfg : ∀ x, fg x = m (f x) (g x)) :
    ‖fg‖ ≤ ‖f‖ * ‖g‖ := by
  let B₀ := cylSupReal f * cylSupReal g
  let H₀ := cylSupReal f * cylIncReal g + cylIncReal f * cylSupReal g
  have hB₀ : 0 ≤ B₀ := mul_nonneg (cylSupReal_nonneg f) (cylSupReal_nonneg g)
  have hH₀ : 0 ≤ H₀ := add_nonneg (mul_nonneg (cylSupReal_nonneg f) (cylIncReal_nonneg g))
    (mul_nonneg (cylIncReal_nonneg f) (cylSupReal_nonneg g))
  have hSup : ∀ x, ‖fg x‖ ≤ B₀ := fun x => by
    rw [hfg x]
    exact (hm _ _).trans (mul_le_mul (norm_apply_le_cylSupReal f x) (norm_apply_le_cylSupReal g x)
      (norm_nonneg _) (cylSupReal_nonneg f))
  have hInc : ∀ x y, ‖fg x - fg y‖ ≤ H₀ * dist x.1 y.1 ^ σ := fun x y => by
    rw [hfg x, hfg y]
    have hEq : m (f x) (g x) - m (f y) (g y) = m (f x) (g x - g y) + m (f x - f y) (g y) := by
      rw [hm_sub₂, hm_sub₁]; abel
    rw [hEq]
    calc
      ‖m (f x) (g x - g y) + m (f x - f y) (g y)‖
          ≤ ‖m (f x) (g x - g y)‖ + ‖m (f x - f y) (g y)‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := add_le_add (hm _ _) (hm _ _)
      _ ≤ cylSupReal f * (cylIncReal g * dist x.1 y.1 ^ σ) +
            (cylIncReal f * dist x.1 y.1 ^ σ) * cylSupReal g :=
          add_le_add
            (mul_le_mul (norm_apply_le_cylSupReal f x) (norm_sub_le_cylIncReal g x y)
              (norm_nonneg _) (cylSupReal_nonneg f))
            (mul_le_mul (norm_sub_le_cylIncReal f x y) (norm_apply_le_cylSupReal g y)
              (norm_nonneg _) (mul_nonneg (cylIncReal_nonneg f) (Real.rpow_nonneg dist_nonneg _)))
      _ = H₀ * dist x.1 y.1 ^ σ := by dsimp [H₀]; ring
  rw [CylinderHolder.norm_def]
  have hE := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (CylinderHolder.cylHolderENorm_le_of_bounds hB₀ hH₀ hSup hInc)).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hB₀ hH₀))
  refine hE.trans ?_
  rw [cyl_norm_eq_sup_add_inc f, cyl_norm_eq_sup_add_inc g]
  dsimp [B₀, H₀]
  nlinarith [mul_nonneg (cylIncReal_nonneg f) (cylIncReal_nonneg g)]

private theorem norm_cylSMul_apply_le {σ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : CylinderHolder σ ℝ) (f : CylinderHolder σ F) :
    ‖CylinderHolder.cylSMulCLM c f‖ ≤ ‖c‖ * ‖f‖ :=
  norm_cylBilin_le (· • ·) (fun a v => by rw [norm_smul, Real.norm_eq_abs])
    (fun a₁ a₂ v => sub_smul a₁ a₂ v) (fun a v₁ v₂ => smul_sub a v₁ v₂)
    c f (CylinderHolder.cylSMulCLM c f) (fun _ => rfl)

private theorem norm_cylTensorComp_apply_le {σ : ℝ} {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : CylinderHolder σ (G →L[ℝ] H)) (B : CylinderHolder σ (E →L[ℝ] G)) :
    ‖CylinderHolder.cylTensorCompCLM A B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_cylBilin_le ContinuousLinearMap.comp ContinuousLinearMap.opNorm_comp_le
    ContinuousLinearMap.sub_comp ContinuousLinearMap.comp_sub
    A B (CylinderHolder.cylTensorCompCLM A B) (fun _ => rfl)

private theorem tensorConjugation_comp (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (S T : Tensor) :
    tensorConjugation A (S.comp T) = (tensorConjugation A S).comp (tensorConjugation A T) := by
  ext v i
  simp [tensorConjugation_apply]

private theorem tensorConjugation_adjoint (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T : Tensor) :
    tensorConjugation A T.adjoint = (tensorConjugation A T).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, tensorConjugation_apply,
    LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_left,
    tensorConjugation_apply, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]

private theorem tensorConjugation_stress (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (q : ℝ) (T : Tensor) :
    tensorConjugation A (stress 1 q T) = stress 1 q (tensorConjugation A T) := by
  ext v i
  rw [tensorConjugation_apply, stress, stress, strain, strain, mul_one]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, ← tensorConjugation_adjoint, tensorConjugation_apply, smul_add]
  simp [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply]

private theorem divergenceOf_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T : Tensor) :
    divergenceOf (tensorConjugation A T) = divergenceOf T := by
  rw [Prop01GraphStress.divergenceOf_eq_trace, Prop01GraphStress.divergenceOf_eq_trace]
  change LinearMap.trace ℝ Cartesian (A.symm.toLinearEquiv.conj T.toLinearMap) =
    LinearMap.trace ℝ Cartesian T.toLinearMap
  exact LinearMap.trace_conj' T.toLinearMap A.symm.toLinearEquiv

private def o2ScalarSMulTensorCLM (σ M : ℝ) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Tensor σ M →L[ℝ] CylinderO2Tensor σ M :=
  LinearMap.mkContinuous₂
    { toFun := fun c =>
        { toFun := fun T =>
            ⟨⟨CylinderHolder.cylSMulCLM c.val.val T.val.val, fun x hx => by
                change c.val.val x • T.val.val x = 0
                rw [c.val.property x hx]
                exact zero_smul ℝ (T.val.val x)⟩,
              ⟨fun φ x => by
                  change tensorConjugation (rotation (φ : Real.Angle))
                      (c.val.val _ • T.val.val _) = c.val.val x • T.val.val x
                  rw [map_smul, c.property.1 φ x, T.property.1 φ x],
                fun x => by
                  change tensorConjugation reflection (c.val.val _ • T.val.val _) =
                    c.val.val x • T.val.val x
                  rw [map_smul, c.property.2 x, T.property.2 x]⟩⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp))
          map_smul' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp [smul_smul, mul_comm])) }
      map_add' := fun _ _ => by
        apply LinearMap.ext; intro T
        apply Subtype.ext; apply Subtype.ext; ext x
        simp
      map_smul' := fun _ _ => by
        apply LinearMap.ext; intro T
        apply Subtype.ext; apply Subtype.ext; ext x
        simp }
    1 (fun c T =>
      (norm_cylSMul_apply_le c.val.val T.val.val).trans_eq (by
        change ‖c‖ * ‖T‖ = 1 * ‖c‖ * ‖T‖
        ring))

private theorem norm_o2Data_mk_eq {σ M : ℝ}
    (a : CylinderO2Tensor σ M) (b : CylinderO2Scalar σ M)
    (c : LineSupportedHolderProfile 0 σ (M + 1)) (d : ZeroMeanLineSupportedHolder σ M) :
    ‖(⟨(a, b, c, d)⟩ : O2Data σ M)‖ = max ‖a‖ (max ‖b‖ (max ‖c‖ ‖d‖)) := rfl

private theorem norm_o2ScalarSMulTensorCLM_le (σ M : ℝ) :
    ‖o2ScalarSMulTensorCLM σ M‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private theorem gradOfO2_rotation {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : O2Data σ M) (φ : ℝ) (x : ↥cylinderClosure) :
    tensorConjugation (rotation (φ : Real.Angle))
        (gradOfO2 L y ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) =
      gradOfO2 L y x := by
  have h1 := L.grad_rotation y.toProd φ x.1 x.2
  dsimp [gradOfO2]
  simpa only [gradOfO2, CylinderHolder.toCartesian_apply_mem _ x.2,
    CylinderHolder.toCartesian_apply_mem _ (rotateCartesian_mem_cylinderClosure φ x.2)] using h1

private theorem gradOfO2_reflection {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : O2Data σ M) (x : ↥cylinderClosure) :
    tensorConjugation reflection
        (gradOfO2 L y ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
      gradOfO2 L y x := by
  have h1 := L.grad_reflection y.toProd x.1 x.2
  dsimp [gradOfO2]
  simpa only [gradOfO2, CylinderHolder.toCartesian_apply_mem _ x.2,
    CylinderHolder.toCartesian_apply_mem _ (reflect_mem_cylinderClosure x.2)] using h1

private theorem pressOfO2_rotation {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : O2Data σ M) (φ : ℝ) (x : ↥cylinderClosure) :
    pressOfO2 L y ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ =
      pressOfO2 L y x := by
  have h1 := L.press_rotation y.toProd φ x.1 x.2
  dsimp [pressOfO2]
  simpa only [pressOfO2, CylinderHolder.toCartesian_apply_mem _ x.2,
    CylinderHolder.toCartesian_apply_mem _ (rotateCartesian_mem_cylinderClosure φ x.2)] using h1

private theorem pressOfO2_reflection {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : O2Data σ M) (x : ↥cylinderClosure) :
    pressOfO2 L y ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ =
      pressOfO2 L y x := by
  have h1 := L.press_reflection y.toProd x.1 x.2
  dsimp [pressOfO2]
  simpa only [pressOfO2, CylinderHolder.toCartesian_apply_mem _ x.2,
    CylinderHolder.toCartesian_apply_mem _ (reflect_mem_cylinderClosure x.2)] using h1

private theorem cylStress_rotation {σ : ℝ} (π : CylinderHolder σ ℝ) (A : CylinderHolder σ Tensor)
    (φ : ℝ) (x : ↥cylinderClosure)
    (hπ : π ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ = π x)
    (hA : tensorConjugation (rotation (φ : Real.Angle))
      (A ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) = A x) :
    tensorConjugation (rotation (φ : Real.Angle))
        ((cylStressPressCLM π + cylStressGradCLM A)
          ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) =
      (cylStressPressCLM π + cylStressGradCLM A) x := by
  rw [cylStress_apply, cylStress_apply, tensorConjugation_stress, hπ, hA]

private theorem cylStress_reflection {σ : ℝ} (π : CylinderHolder σ ℝ) (A : CylinderHolder σ Tensor)
    (x : ↥cylinderClosure)
    (hπ : π ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ = π x)
    (hA : tensorConjugation reflection
      (A ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) = A x) :
    tensorConjugation reflection
        ((cylStressPressCLM π + cylStressGradCLM A)
          ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
      (cylStressPressCLM π + cylStressGradCLM A) x := by
  rw [cylStress_apply, cylStress_apply, tensorConjugation_stress, hπ, hA]

private def mkO2PhiQ {σ M : ℝ} (a : CylinderO2Tensor σ M) (b : CylinderO2Scalar σ M) :
    O2Data σ M :=
  ⟨(a, b, 0, 0)⟩

private theorem mkO2PhiQ_norm_eq {σ M : ℝ} (a : CylinderO2Tensor σ M) (b : CylinderO2Scalar σ M) :
    ‖mkO2PhiQ a b‖ = max ‖a‖ ‖b‖ := by
  rw [mkO2PhiQ, norm_o2Data_mk_eq]
  have h02 : ‖(0 : LineSupportedHolderProfile 0 σ (M + 1))‖ = 0 := norm_zero
  have h03 : ‖(0 : ZeroMeanLineSupportedHolder σ M)‖ = 0 := norm_zero
  rw [h02, h03, max_self, max_comm ‖b‖ 0, max_eq_right (norm_nonneg b)]

private theorem o2Data_phiQ_add {σ M : ℝ} (a₁ a₂ : CylinderO2Tensor σ M) (b₁ b₂ : CylinderO2Scalar σ M) :
    mkO2PhiQ (a₁ + a₂) (b₁ + b₂) = mkO2PhiQ a₁ b₁ + mkO2PhiQ a₂ b₂ := by
  apply O2Data.ext; apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Prod.ext (add_zero _).symm (add_zero _).symm

private theorem o2Data_phiQ_smul {σ M : ℝ} (r : ℝ) (a : CylinderO2Tensor σ M) (b : CylinderO2Scalar σ M) :
    mkO2PhiQ (r • a) (r • b) = r • mkO2PhiQ a b := by
  apply O2Data.ext; apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Prod.ext (smul_zero _).symm (smul_zero _).symm

private theorem mkO2PhiQ_add_eq {σ M : ℝ} {a a₁ a₂ : CylinderO2Tensor σ M}
    {b b₁ b₂ : CylinderO2Scalar σ M}
    (ha : a.val.val = a₁.val.val + a₂.val.val) (hb : b.val.val = b₁.val.val + b₂.val.val) :
    mkO2PhiQ a b = mkO2PhiQ a₁ b₁ + mkO2PhiQ a₂ b₂ := by
  rw [← o2Data_phiQ_add]
  exact O2Data.ext (Prod.ext (Subtype.ext (Subtype.ext ha))
    (Prod.ext (Subtype.ext (Subtype.ext hb)) rfl))

private theorem mkO2PhiQ_smul_eq {σ M : ℝ} {r : ℝ} {a a₁ : CylinderO2Tensor σ M}
    {b b₁ : CylinderO2Scalar σ M}
    (ha : a.val.val = r • a₁.val.val) (hb : b.val.val = r • b₁.val.val) :
    mkO2PhiQ a b = r • mkO2PhiQ a₁ b₁ := by
  rw [← o2Data_phiQ_smul]
  exact O2Data.ext (Prod.ext (Subtype.ext (Subtype.ext ha))
    (Prod.ext (Subtype.ext (Subtype.ext hb)) rfl))

private theorem injPhiCLM_add_eq {σ M : ℝ} {a a₁ a₂ : CylinderO2Tensor σ M}
    (ha : a.val.val = a₁.val.val + a₂.val.val) :
    injPhiCLM σ M a = injPhiCLM σ M a₁ + injPhiCLM σ M a₂ := by
  rw [← map_add (injPhiCLM σ M)]
  exact congrArg (injPhiCLM σ M) (Subtype.ext (Subtype.ext ha))

private theorem injPhiCLM_smul_eq {σ M : ℝ} {r : ℝ} {a a₁ : CylinderO2Tensor σ M}
    (ha : a.val.val = r • a₁.val.val) :
    injPhiCLM σ M a = r • injPhiCLM σ M a₁ := by
  rw [← map_smul (injPhiCLM σ M)]
  exact congrArg (injPhiCLM σ M) (Subtype.ext (Subtype.ext ha))

private def K_linJ_q {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) : CylinderO2Scalar σ M :=
  let A := gradOfO2 L y
  let AJ := CylinderHolder.cylTensorCompCLM A J.val.val
  ⟨⟨cylDivCLM AJ, fun x hx => by
      change divergenceOf ((A x).comp (J.val.val x)) = 0
      rw [J.val.property x hx, ContinuousLinearMap.comp_zero, divergenceOf, Finset.sum_eq_zero]
      intro _ _; simp⟩,
    ⟨fun φ x => by
        change divergenceOf ((A _).comp (J.val.val _)) = divergenceOf ((A x).comp (J.val.val x))
        rw [← divergenceOf_tensorConjugation (rotation (φ : Real.Angle)),
          tensorConjugation_comp, gradOfO2_rotation, J.property.1 φ x],
      fun x => by
        change divergenceOf ((A _).comp (J.val.val _)) = divergenceOf ((A x).comp (J.val.val x))
        rw [← divergenceOf_tensorConjugation reflection,
          tensorConjugation_comp, gradOfO2_reflection, J.property.2 x]⟩⟩

private theorem K_linJ_q_val {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) :
    (K_linJ_q L J y).val.val = cylDivCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) :=
  rfl

private def K_linJ_phi {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) : CylinderO2Tensor σ M :=
  let A := gradOfO2 L y
  let π := pressOfO2 L y
  let AJ := CylinderHolder.cylTensorCompCLM A J.val.val
  let S₀ : CylinderHolder σ Tensor := cylStressPressCLM π + cylStressGradCLM A
  let S₀J := CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val)
  ⟨⟨-(cylStressGradCLM AJ + S₀J), fun x hx => by
      change -(AJ x + (AJ x).adjoint + (S₀ x).comp (J.val.val x).adjoint) = 0
      simp [AJ, J.val.property x hx]⟩,
    ⟨fun φ x => by
        let rx : ↥cylinderClosure :=
          ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩
        change tensorConjugation (rotation (φ : Real.Angle))
            (-(AJ rx + (AJ rx).adjoint + (S₀ rx).comp (J.val.val rx).adjoint)) =
          -(AJ x + (AJ x).adjoint + (S₀ x).comp (J.val.val x).adjoint)
        have hAJ : tensorConjugation (rotation (φ : Real.Angle)) (AJ rx) = AJ x := by
          change tensorConjugation (rotation (φ : Real.Angle)) ((A rx).comp (J.val.val rx)) =
            (A x).comp (J.val.val x)
          rw [tensorConjugation_comp, gradOfO2_rotation, J.property.1 φ x]
        have hS0 : tensorConjugation (rotation (φ : Real.Angle)) (S₀ rx) = S₀ x :=
          cylStress_rotation π A φ x (pressOfO2_rotation L y φ x) (gradOfO2_rotation L y φ x)
        rw [map_neg, map_add, map_add, tensorConjugation_adjoint, hAJ,
          tensorConjugation_comp, tensorConjugation_adjoint, hS0, J.property.1 φ x],
      fun x => by
        let fx : ↥cylinderClosure :=
          ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩
        change tensorConjugation reflection
            (-(AJ fx + (AJ fx).adjoint + (S₀ fx).comp (J.val.val fx).adjoint)) =
          -(AJ x + (AJ x).adjoint + (S₀ x).comp (J.val.val x).adjoint)
        have hAJ : tensorConjugation reflection (AJ fx) = AJ x := by
          change tensorConjugation reflection ((A fx).comp (J.val.val fx)) =
            (A x).comp (J.val.val x)
          rw [tensorConjugation_comp, gradOfO2_reflection, J.property.2 x]
        have hS0 : tensorConjugation reflection (S₀ fx) = S₀ x :=
          cylStress_reflection π A x (pressOfO2_reflection L y x) (gradOfO2_reflection L y x)
        rw [map_neg, map_add, map_add, tensorConjugation_adjoint, hAJ,
          tensorConjugation_comp, tensorConjugation_adjoint, hS0, J.property.2 x]⟩⟩

private theorem K_linJ_phi_val {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) :
    (K_linJ_phi L J y).val.val =
      -(cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
        CylinderHolder.cylTensorCompCLM (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
          (cylAdjointCLM J.val.val)) :=
  rfl

private theorem K_linJ_phi_apply {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) (x : ↥cylinderClosure) :
    (K_linJ_phi L J y).val.val x =
      -(((gradOfO2 L y x).comp (J.val.val x) + ((gradOfO2 L y x).comp (J.val.val x)).adjoint) +
        (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
          (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp (J.val.val x).adjoint) :=
  rfl

private theorem K_linJ_q_apply {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) (y : O2Data σ M) (x : ↥cylinderClosure) :
    (K_linJ_q L J y).val.val x = divergenceOf ((gradOfO2 L y x).comp (J.val.val x)) :=
  rfl

private def K_linJ_inner {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun y => mkO2PhiQ (K_linJ_phi L J y) (K_linJ_q L J y)
      map_add' := fun y₁ y₂ => by
        refine mkO2PhiQ_add_eq ?_ ?_
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_linJ_phi_apply, K_linJ_phi_apply]
          have hG : gradOfO2 L (y₁ + y₂) x = gradOfO2 L y₁ x + gradOfO2 L y₂ x := by rw [map_add]; rfl
          have hP : pressOfO2 L (y₁ + y₂) x = pressOfO2 L y₁ x + pressOfO2 L y₂ x := by rw [map_add]; rfl
          rw [hG, hP]
          apply ContinuousLinearMap.ext; intro v
          simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.add_comp, map_add, add_smul, neg_add]
          abel
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_q_apply, CylinderHolder.coe_add, Pi.add_apply, K_linJ_q_apply, K_linJ_q_apply]
          have hG : gradOfO2 L (y₁ + y₂) x = gradOfO2 L y₁ x + gradOfO2 L y₂ x := by rw [map_add]; rfl
          rw [hG, ContinuousLinearMap.add_comp, Prop01GraphStress.divergenceOf_eq_trace,
            Prop01GraphStress.divergenceOf_eq_trace, Prop01GraphStress.divergenceOf_eq_trace,
            ← map_add]
          rfl
      map_smul' := fun r y => by
        refine mkO2PhiQ_smul_eq ?_ ?_
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_linJ_phi_apply]
          have hG : gradOfO2 L (r • y) x = r • gradOfO2 L y x := by rw [map_smul]; rfl
          have hP : pressOfO2 L (r • y) x = r • pressOfO2 L y x := by rw [map_smul]; rfl
          rw [hG, hP]
          apply ContinuousLinearMap.ext; intro v
          simp only [RingHom.id_apply, add_apply, neg_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_comp,
            map_smul, smul_add, smul_neg, smul_smul, smul_eq_mul]
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_q_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_linJ_q_apply]
          have hG : gradOfO2 L (r • y) x = r • gradOfO2 L y x := by rw [map_smul]; rfl
          rw [hG, ContinuousLinearMap.smul_comp, Prop01GraphStress.divergenceOf_eq_trace,
            Prop01GraphStress.divergenceOf_eq_trace, ← map_smul]
          rfl }
    (11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J‖)
    (fun y => by
      have hAJ : ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val‖ ≤ ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by
        have hJn : ‖J.val.val‖ = ‖J‖ := rfl
        calc
          ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val‖
              ≤ ‖gradOfO2 L y‖ * ‖J.val.val‖ := norm_cylTensorComp_apply_le _ _
          _ = ‖gradOfO2 L y‖ * ‖J‖ := by rw [hJn]
          _ ≤ (‖gradOfO2 L‖ * ‖y‖) * ‖J‖ := by gcongr; exact (gradOfO2 L).le_opNorm y
          _ = ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by ring
      have hQ : ‖K_linJ_q L J y‖ ≤ 6 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by
        change ‖cylDivCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val)‖ ≤ _
        calc
          ‖cylDivCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val)‖
              ≤ ‖cylDivCLM (σ := σ)‖ * ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val‖ :=
                cylDivCLM.le_opNorm _
          _ ≤ 6 * (‖gradOfO2 L‖ * ‖y‖ * ‖J‖) := by gcongr; exact norm_cylDivCLM_le
          _ = 6 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by ring
      have hS₀ : ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ ≤
          (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by
        calc
          ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖
              ≤ ‖cylStressPressCLM (pressOfO2 L y)‖ + ‖cylStressGradCLM (gradOfO2 L y)‖ := norm_add_le _ _
          _ ≤ ‖cylStressPressCLM (σ := σ)‖ * ‖pressOfO2 L y‖ + ‖cylStressGradCLM (σ := σ)‖ * ‖gradOfO2 L y‖ :=
                add_le_add (cylStressPressCLM.le_opNorm _) (cylStressGradCLM.le_opNorm _)
          _ ≤ 1 * (‖pressOfO2 L‖ * ‖y‖) + 3 * (‖gradOfO2 L‖ * ‖y‖) := by
                gcongr
                · exact norm_cylStressPressCLM_le
                · exact (pressOfO2 L).le_opNorm y
                · exact norm_cylStressGradCLM_le
                · exact (gradOfO2 L).le_opNorm y
          _ = (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by ring
      have hS₀J : ‖CylinderHolder.cylTensorCompCLM
          (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
          (cylAdjointCLM J.val.val)‖ ≤
          2 * (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ * ‖J‖ := by
        have hAdj : ‖cylAdjointCLM J.val.val‖ ≤ 2 * ‖J‖ :=
          (cylAdjointCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right norm_cylAdjointCLM_le (norm_nonneg _))
        calc
          _ ≤ ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ *
                ‖cylAdjointCLM J.val.val‖ := norm_cylTensorComp_apply_le _ _
          _ ≤ ((3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖) * (2 * ‖J‖) := by gcongr
          _ = 2 * (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ * ‖J‖ := by ring
      have hSG : ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val)‖ ≤
          3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by
        calc
          _ ≤ ‖cylStressGradCLM (σ := σ)‖ * ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val‖ :=
                cylStressGradCLM.le_opNorm _
          _ ≤ 3 * (‖gradOfO2 L‖ * ‖y‖ * ‖J‖) := by gcongr; exact norm_cylStressGradCLM_le
          _ = 3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by ring
      have hPhi : ‖K_linJ_phi L J y‖ ≤ (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖y‖ * ‖J‖ := by
        change ‖-(cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
            CylinderHolder.cylTensorCompCLM (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
              (cylAdjointCLM J.val.val))‖ ≤ _
        rw [norm_neg]
        exact (norm_add_le _ _).trans (by linarith)
      change ‖mkO2PhiQ (K_linJ_phi L J y) (K_linJ_q L J y)‖ ≤ _
      rw [mkO2PhiQ_norm_eq]
      refine max_le (hPhi.trans ?_) (hQ.trans ?_)
      · have hCoeff : 9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖ ≤ 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
          linarith [norm_nonneg (gradOfO2 L), norm_nonneg (pressOfO2 L)]
        calc
          (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖y‖ * ‖J‖
              ≤ (11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * ‖y‖ * ‖J‖ := by gcongr
          _ = 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J‖ * ‖y‖ := by ring
      · have hCoeff : 6 * ‖gradOfO2 L‖ ≤ 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
          linarith [norm_nonneg (gradOfO2 L), norm_nonneg (pressOfO2 L)]
        calc
          6 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖
              ≤ (11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * ‖y‖ * ‖J‖ := by gcongr
          _ = 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J‖ * ‖y‖ := by ring)

private theorem norm_K_linJ_inner_le {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J : CylinderO2Tensor σ M) :
    ‖K_linJ_inner L J‖ ≤ 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J‖ := by
  unfold K_linJ_inner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private def K_linJ {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    CylinderO2Tensor σ M →L[ℝ] (O2Data σ M →L[ℝ] O2Data σ M) :=
  LinearMap.mkContinuous
    { toFun := K_linJ_inner L
      map_add' := fun J₁ J₂ => by
        apply ContinuousLinearMap.ext; intro y
        refine mkO2PhiQ_add_eq ?_ ?_
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_linJ_phi_apply, K_linJ_phi_apply]
          change -(((gradOfO2 L y x).comp (J₁.val.val x + J₂.val.val x) +
              ((gradOfO2 L y x).comp (J₁.val.val x + J₂.val.val x)).adjoint) +
              (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
                (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp (J₁.val.val x + J₂.val.val x).adjoint) = _
          apply ContinuousLinearMap.ext; intro v
          simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_add, map_add, neg_add]
          abel
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_q_apply, CylinderHolder.coe_add, Pi.add_apply, K_linJ_q_apply, K_linJ_q_apply]
          change divergenceOf ((gradOfO2 L y x).comp (J₁.val.val x + J₂.val.val x)) = _
          rw [ContinuousLinearMap.comp_add, Prop01GraphStress.divergenceOf_eq_trace,
            Prop01GraphStress.divergenceOf_eq_trace, Prop01GraphStress.divergenceOf_eq_trace,
            ← map_add]
          rfl
      map_smul' := fun r J => by
        apply ContinuousLinearMap.ext; intro y
        refine mkO2PhiQ_smul_eq ?_ ?_
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_linJ_phi_apply]
          change -(((gradOfO2 L y x).comp (r • J.val.val x) +
              ((gradOfO2 L y x).comp (r • J.val.val x)).adjoint) +
              (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
                (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp (r • J.val.val x).adjoint) = _
          apply ContinuousLinearMap.ext; intro v
          simp only [RingHom.id_apply, add_apply, neg_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_smul,
            map_smul, smul_add, smul_neg]
        · apply CylinderHolder.ext; intro x
          rw [K_linJ_q_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_linJ_q_apply]
          change divergenceOf ((gradOfO2 L y x).comp (r • J.val.val x)) = _
          rw [ContinuousLinearMap.comp_smul, Prop01GraphStress.divergenceOf_eq_trace,
            Prop01GraphStress.divergenceOf_eq_trace, ← map_smul]
          rfl }
    (11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖))
    (fun J => (norm_K_linJ_inner_le L J).trans_eq (by ring))

private def K_linH_phi {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (y : O2Data σ M) : CylinderO2Tensor σ M :=
  let A := gradOfO2 L y
  let π := pressOfO2 L y
  let S₀ : CylinderHolder σ Tensor := cylStressPressCLM π + cylStressGradCLM A
  ⟨⟨-(CylinderHolder.cylSMulCLM h2.val.val S₀), fun x hx => by
      change -(h2.val.val x • S₀ x) = 0
      rw [h2.val.property x hx]
      exact neg_eq_zero.mpr (zero_smul ℝ (S₀ x))⟩,
    ⟨fun φ x => by
        let rx : ↥cylinderClosure :=
          ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩
        change tensorConjugation (rotation (φ : Real.Angle)) (-(h2.val.val rx • S₀ rx)) =
          -(h2.val.val x • S₀ x)
        have hS0 : tensorConjugation (rotation (φ : Real.Angle)) (S₀ rx) = S₀ x :=
          cylStress_rotation π A φ x (pressOfO2_rotation L y φ x) (gradOfO2_rotation L y φ x)
        rw [map_neg, map_smul, h2.property.1 φ x, hS0],
      fun x => by
        let fx : ↥cylinderClosure :=
          ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩
        change tensorConjugation reflection (-(h2.val.val fx • S₀ fx)) =
          -(h2.val.val x • S₀ x)
        have hS0 : tensorConjugation reflection (S₀ fx) = S₀ x :=
          cylStress_reflection π A x (pressOfO2_reflection L y x) (gradOfO2_reflection L y x)
        rw [map_neg, map_smul, h2.property.2 x, hS0]⟩⟩

private theorem K_linH_phi_val {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (y : O2Data σ M) :
    (K_linH_phi L h2 y).val.val =
      -(CylinderHolder.cylSMulCLM h2.val.val (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))) :=
  rfl

private def K_linH_inner {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun y => injPhiCLM σ M (K_linH_phi L h2 y)
      map_add' := fun y₁ y₂ => by
        refine injPhiCLM_add_eq ?_
        rw [K_linH_phi_val, K_linH_phi_val, K_linH_phi_val,
          map_add (pressOfO2 L), map_add (gradOfO2 L), map_add cylStressPressCLM,
          map_add cylStressGradCLM, add_add_add_comm,
          map_add (CylinderHolder.cylSMulCLM h2.val.val)]
        exact neg_add _ _
      map_smul' := fun r y => by
        refine injPhiCLM_smul_eq ?_
        rw [K_linH_phi_val, K_linH_phi_val,
          map_smul (pressOfO2 L), map_smul (gradOfO2 L), map_smul cylStressPressCLM,
          map_smul cylStressGradCLM, ← smul_add,
          map_smul (CylinderHolder.cylSMulCLM h2.val.val)]
        exact (smul_neg _ _).symm }
    ((3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖)
    (fun y => by
      have hS₀ : ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ ≤
          (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by
        calc
          _ ≤ 1 * (‖pressOfO2 L‖ * ‖y‖) + 3 * (‖gradOfO2 L‖ * ‖y‖) := by
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · exact (cylStressPressCLM.le_opNorm _).trans (mul_le_mul norm_cylStressPressCLM_le
                    ((pressOfO2 L).le_opNorm y) (norm_nonneg _) zero_le_one)
                · exact (cylStressGradCLM.le_opNorm _).trans (mul_le_mul norm_cylStressGradCLM_le
                    ((gradOfO2 L).le_opNorm y) (norm_nonneg _) (by norm_num))
          _ = (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by ring
      have hPhi : ‖K_linH_phi L h2 y‖ ≤ (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖ * ‖y‖ := by
        change ‖-(CylinderHolder.cylSMulCLM h2.val.val
            (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)))‖ ≤ _
        rw [norm_neg]
        have hh2 : ‖h2.val.val‖ = ‖h2‖ := rfl
        calc
          _ ≤ ‖h2.val.val‖ * ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ :=
              norm_cylSMul_apply_le _ _
          _ = ‖h2‖ * ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ := by rw [hh2]
          _ ≤ ‖h2‖ * ((3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖) := by gcongr
          _ = (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖ * ‖y‖ := by ring
      change ‖injPhiCLM σ M (K_linH_phi L h2 y)‖ ≤ _
      exact (norm_injPhiCLM_apply_le _).trans hPhi)

private theorem norm_K_linH_inner_le {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) :
    ‖K_linH_inner L h2‖ ≤ (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖ := by
  unfold K_linH_inner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private def K_linH {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Scalar σ M →L[ℝ] (O2Data σ M →L[ℝ] O2Data σ M) :=
  LinearMap.mkContinuous
    { toFun := fun h2 => K_linH_inner L h2.toScalar
      map_add' := fun h₁ h₂ => by
        apply ContinuousLinearMap.ext; intro y
        refine injPhiCLM_add_eq ?_
        rw [K_linH_phi_val, K_linH_phi_val, K_linH_phi_val]
        change -(CylinderHolder.cylSMulCLM (h₁.toScalar.val.val + h₂.toScalar.val.val) _) =
          -(CylinderHolder.cylSMulCLM h₁.toScalar.val.val _) +
            -(CylinderHolder.cylSMulCLM h₂.toScalar.val.val _)
        rw [map_add (CylinderHolder.cylSMulCLM (σ := σ) (F := Tensor)), add_apply]
        exact neg_add _ _
      map_smul' := fun r h₂ => by
        apply ContinuousLinearMap.ext; intro y
        refine injPhiCLM_smul_eq ?_
        rw [K_linH_phi_val, K_linH_phi_val]
        change -(CylinderHolder.cylSMulCLM (r • h₂.toScalar.val.val) _) =
          r • -(CylinderHolder.cylSMulCLM h₂.toScalar.val.val _)
        rw [map_smul (CylinderHolder.cylSMulCLM (σ := σ) (F := Tensor)), smul_apply]
        exact (smul_neg _ _).symm }
    (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖)
    (fun h2 => by
      have hh : ‖h2.toScalar‖ = ‖h2‖ := rfl
      exact (norm_K_linH_inner_le L h2.toScalar).trans_eq (by rw [hh]))

private def K_bilinJJ_phi {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J₁ J₂ : CylinderO2Tensor σ M) (y : O2Data σ M) : CylinderO2Tensor σ M :=
  let A := gradOfO2 L y
  let AJ₁ := CylinderHolder.cylTensorCompCLM A J₁.val.val
  let SG := cylStressGradCLM AJ₁
  let T := CylinderHolder.cylTensorCompCLM SG (cylAdjointCLM J₂.val.val)
  ⟨⟨-T, fun x hx => by
      change -((SG x).comp (J₂.val.val x).adjoint) = 0
      rw [J₂.val.property x hx, map_zero, ContinuousLinearMap.comp_zero, neg_zero]⟩,
    ⟨fun φ x => by
        let rx : ↥cylinderClosure :=
          ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩
        change tensorConjugation (rotation (φ : Real.Angle))
            (-((SG rx).comp (J₂.val.val rx).adjoint)) =
          -((SG x).comp (J₂.val.val x).adjoint)
        have hAJ₁ : tensorConjugation (rotation (φ : Real.Angle)) (AJ₁ rx) = AJ₁ x := by
          change tensorConjugation (rotation (φ : Real.Angle)) ((A rx).comp (J₁.val.val rx)) =
            (A x).comp (J₁.val.val x)
          rw [tensorConjugation_comp, gradOfO2_rotation, J₁.property.1 φ x]
        have hSG : tensorConjugation (rotation (φ : Real.Angle)) (SG rx) = SG x := by
          change tensorConjugation (rotation (φ : Real.Angle)) (AJ₁ rx + (AJ₁ rx).adjoint) =
            AJ₁ x + (AJ₁ x).adjoint
          rw [map_add, tensorConjugation_adjoint, hAJ₁]
        rw [map_neg, tensorConjugation_comp, tensorConjugation_adjoint, J₂.property.1 φ x, hSG],
      fun x => by
        let fx : ↥cylinderClosure :=
          ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩
        change tensorConjugation reflection
            (-((SG fx).comp (J₂.val.val fx).adjoint)) =
          -((SG x).comp (J₂.val.val x).adjoint)
        have hAJ₁ : tensorConjugation reflection (AJ₁ fx) = AJ₁ x := by
          change tensorConjugation reflection ((A fx).comp (J₁.val.val fx)) =
            (A x).comp (J₁.val.val x)
          rw [tensorConjugation_comp, gradOfO2_reflection, J₁.property.2 x]
        have hSG : tensorConjugation reflection (SG fx) = SG x := by
          change tensorConjugation reflection (AJ₁ fx + (AJ₁ fx).adjoint) =
            AJ₁ x + (AJ₁ x).adjoint
          rw [map_add, tensorConjugation_adjoint, hAJ₁]
        rw [map_neg, tensorConjugation_comp, tensorConjugation_adjoint, J₂.property.2 x, hSG]⟩⟩

private theorem K_bilinJJ_phi_val {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J₁ J₂ : CylinderO2Tensor σ M) (y : O2Data σ M) :
    (K_bilinJJ_phi L J₁ J₂ y).val.val =
      -(CylinderHolder.cylTensorCompCLM (cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J₁.val.val))
        (cylAdjointCLM J₂.val.val)) :=
  rfl

private theorem K_bilinJJ_phi_apply {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J₁ J₂ : CylinderO2Tensor σ M) (y : O2Data σ M) (x : ↥cylinderClosure) :
    (K_bilinJJ_phi L J₁ J₂ y).val.val x =
      -((gradOfO2 L y x).comp (J₁.val.val x) + ((gradOfO2 L y x).comp (J₁.val.val x)).adjoint).comp
        (J₂.val.val x).adjoint :=
  rfl

private def K_bilinJJ_inner {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J₁ J₂ : CylinderO2Tensor σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun y => injPhiCLM σ M (K_bilinJJ_phi L J₁ J₂ y)
      map_add' := fun y₁ y₂ => by
        refine injPhiCLM_add_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinJJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_bilinJJ_phi_apply, K_bilinJJ_phi_apply]
        have hG : gradOfO2 L (y₁ + y₂) x = gradOfO2 L y₁ x + gradOfO2 L y₂ x := by rw [map_add]; rfl
        rw [hG]
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_comp, map_add, neg_add]
        abel
      map_smul' := fun r y => by
        refine injPhiCLM_smul_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinJJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_bilinJJ_phi_apply]
        have hG : gradOfO2 L (r • y) x = r • gradOfO2 L y x := by rw [map_smul]; rfl
        rw [hG]
        apply ContinuousLinearMap.ext; intro v
        simp only [RingHom.id_apply, add_apply, neg_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_comp,
          map_smul, smul_add, smul_neg] }
    (6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖)
    (fun y => by
      have hAJ : ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J₁.val.val‖ ≤ ‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖ := by
        have hJ1n : ‖J₁.val.val‖ = ‖J₁‖ := rfl
        calc
          _ ≤ ‖gradOfO2 L y‖ * ‖J₁.val.val‖ := norm_cylTensorComp_apply_le _ _
          _ = ‖gradOfO2 L y‖ * ‖J₁‖ := by rw [hJ1n]
          _ ≤ (‖gradOfO2 L‖ * ‖y‖) * ‖J₁‖ := by
                gcongr; exact (gradOfO2 L).le_opNorm y
          _ = ‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖ := by ring
      have hSG : ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J₁.val.val)‖ ≤
          3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖ := by
        calc
          _ ≤ 3 * (‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖) :=
                (cylStressGradCLM.le_opNorm _).trans (mul_le_mul norm_cylStressGradCLM_le hAJ (norm_nonneg _) (by norm_num))
          _ = 3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖ := by ring
      have hAdj : ‖cylAdjointCLM J₂.val.val‖ ≤ 2 * ‖J₂‖ :=
        (cylAdjointCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right norm_cylAdjointCLM_le (norm_nonneg _))
      have hT : ‖K_bilinJJ_phi L J₁ J₂ y‖ ≤ 6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖ * ‖y‖ := by
        change ‖-CylinderHolder.cylTensorCompCLM
            (cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J₁.val.val))
            (cylAdjointCLM J₂.val.val)‖ ≤ _
        rw [norm_neg]
        calc
          _ ≤ ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J₁.val.val)‖ *
                ‖cylAdjointCLM J₂.val.val‖ := norm_cylTensorComp_apply_le _ _
          _ ≤ (3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J₁‖) * (2 * ‖J₂‖) := by gcongr
          _ = 6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖ * ‖y‖ := by ring
      change ‖injPhiCLM σ M (K_bilinJJ_phi L J₁ J₂ y)‖ ≤ _
      exact (norm_injPhiCLM_apply_le _).trans hT)

private theorem norm_K_bilinJJ_inner_le {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (J₁ J₂ : CylinderO2Tensor σ M) :
    ‖K_bilinJJ_inner L J₁ J₂‖ ≤ 6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖ := by
  unfold K_bilinJJ_inner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private def K_bilinJJ {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Tensor σ M →L[ℝ] O2Tensor σ M →L[ℝ] (O2Data σ M →L[ℝ] O2Data σ M) :=
  LinearMap.mkContinuous₂
    { toFun := fun J₁ =>
        (LinearMap.mkContinuous
          { toFun := fun J₂ => K_bilinJJ_inner L J₁.toTensor J₂.toTensor
            map_add' := fun J₂a J₂b => by
              apply ContinuousLinearMap.ext; intro y
              change injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor (J₂a.toTensor + J₂b.toTensor) y) =
                injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor J₂a.toTensor y) +
                  injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor J₂b.toTensor y)
              refine injPhiCLM_add_eq ?_
              rw [K_bilinJJ_phi_val, K_bilinJJ_phi_val, K_bilinJJ_phi_val]
              change -(CylinderHolder.cylTensorCompCLM _ (cylAdjointCLM (J₂a.toTensor.val.val + J₂b.toTensor.val.val))) =
                -(CylinderHolder.cylTensorCompCLM _ (cylAdjointCLM J₂a.toTensor.val.val)) +
                -(CylinderHolder.cylTensorCompCLM _ (cylAdjointCLM J₂b.toTensor.val.val))
              rw [map_add cylAdjointCLM, map_add (CylinderHolder.cylTensorCompCLM _)]
              exact neg_add _ _
            map_smul' := fun r J₂ => by
              apply ContinuousLinearMap.ext; intro y
              change injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor (r • J₂.toTensor) y) =
                r • injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor J₂.toTensor y)
              refine injPhiCLM_smul_eq ?_
              rw [K_bilinJJ_phi_val, K_bilinJJ_phi_val]
              change -(CylinderHolder.cylTensorCompCLM _ (cylAdjointCLM (r • J₂.toTensor.val.val))) =
                r • -(CylinderHolder.cylTensorCompCLM _ (cylAdjointCLM J₂.toTensor.val.val))
              rw [map_smul cylAdjointCLM, map_smul (CylinderHolder.cylTensorCompCLM _)]
              exact (smul_neg _ _).symm }
          (6 * ‖gradOfO2 L‖ * ‖J₁‖)
          (fun J₂ => by
            have h1 : ‖J₁.toTensor‖ = ‖J₁‖ := rfl
            have h2 : ‖J₂.toTensor‖ = ‖J₂‖ := rfl
            exact (norm_K_bilinJJ_inner_le L J₁.toTensor J₂.toTensor).trans_eq (by rw [h1, h2]))).toLinearMap
      map_add' := fun J₁a J₁b => by
        apply LinearMap.ext; intro J₂
        apply ContinuousLinearMap.ext; intro y
        change injPhiCLM σ M (K_bilinJJ_phi L (J₁a.toTensor + J₁b.toTensor) J₂.toTensor y) =
          injPhiCLM σ M (K_bilinJJ_phi L J₁a.toTensor J₂.toTensor y) +
            injPhiCLM σ M (K_bilinJJ_phi L J₁b.toTensor J₂.toTensor y)
        refine injPhiCLM_add_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinJJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_bilinJJ_phi_apply, K_bilinJJ_phi_apply]
        change -((gradOfO2 L y x).comp (J₁a.toTensor.val.val x + J₁b.toTensor.val.val x) +
            ((gradOfO2 L y x).comp (J₁a.toTensor.val.val x + J₁b.toTensor.val.val x)).adjoint).comp
              (J₂.toTensor.val.val x).adjoint = _
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_add, map_add, neg_add]
        abel
      map_smul' := fun r J₁ => by
        apply LinearMap.ext; intro J₂
        apply ContinuousLinearMap.ext; intro y
        change injPhiCLM σ M (K_bilinJJ_phi L (r • J₁.toTensor) J₂.toTensor y) =
          r • injPhiCLM σ M (K_bilinJJ_phi L J₁.toTensor J₂.toTensor y)
        refine injPhiCLM_smul_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinJJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_bilinJJ_phi_apply]
        change -((gradOfO2 L y x).comp (r • J₁.toTensor.val.val x) +
            ((gradOfO2 L y x).comp (r • J₁.toTensor.val.val x)).adjoint).comp
              (J₂.toTensor.val.val x).adjoint = _
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, neg_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_smul,
          map_smul, smul_add, smul_neg] }
    (6 * ‖gradOfO2 L‖)
    (fun J₁ J₂ => by
      have h1 : ‖J₁.toTensor‖ = ‖J₁‖ := rfl
      have h2 : ‖J₂.toTensor‖ = ‖J₂‖ := rfl
      exact (norm_K_bilinJJ_inner_le L J₁.toTensor J₂.toTensor).trans_eq (by rw [h1, h2]))

private def K_bilinHJ_phi {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (J : CylinderO2Tensor σ M) (y : O2Data σ M) : CylinderO2Tensor σ M :=
  let A := gradOfO2 L y
  let π := pressOfO2 L y
  let S₀ : CylinderHolder σ Tensor := cylStressPressCLM π + cylStressGradCLM A
  let AJ := CylinderHolder.cylTensorCompCLM A J.val.val
  let T := CylinderHolder.cylSMulCLM h2.val.val
    (cylStressGradCLM AJ + CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val))
  ⟨⟨-T, fun x hx => by
      change -(h2.val.val x • (cylStressGradCLM AJ +
        CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val)) x) = 0
      rw [h2.val.property x hx]
      exact neg_eq_zero.mpr (zero_smul ℝ ((cylStressGradCLM AJ +
        CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val)) x))⟩,
    ⟨fun φ x => by
        let rx : ↥cylinderClosure :=
          ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩
        let inner := cylStressGradCLM AJ + CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val)
        change tensorConjugation (rotation (φ : Real.Angle)) (-(h2.val.val rx • inner rx)) =
          -(h2.val.val x • inner x)
        have hAJ : tensorConjugation (rotation (φ : Real.Angle)) (AJ rx) = AJ x := by
          change tensorConjugation (rotation (φ : Real.Angle)) ((A rx).comp (J.val.val rx)) =
            (A x).comp (J.val.val x)
          rw [tensorConjugation_comp, gradOfO2_rotation, J.property.1 φ x]
        have hS0 : tensorConjugation (rotation (φ : Real.Angle)) (S₀ rx) = S₀ x :=
          cylStress_rotation π A φ x (pressOfO2_rotation L y φ x) (gradOfO2_rotation L y φ x)
        have hInner : tensorConjugation (rotation (φ : Real.Angle)) (inner rx) = inner x := by
          change tensorConjugation (rotation (φ : Real.Angle))
              ((AJ rx + (AJ rx).adjoint) + (S₀ rx).comp (J.val.val rx).adjoint) =
            (AJ x + (AJ x).adjoint) + (S₀ x).comp (J.val.val x).adjoint
          rw [map_add, map_add, tensorConjugation_adjoint, tensorConjugation_comp,
            tensorConjugation_adjoint, hAJ, hS0, J.property.1 φ x]
        rw [map_neg, map_smul, h2.property.1 φ x, hInner],
      fun x => by
        let fx : ↥cylinderClosure :=
          ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩
        let inner := cylStressGradCLM AJ + CylinderHolder.cylTensorCompCLM S₀ (cylAdjointCLM J.val.val)
        change tensorConjugation reflection (-(h2.val.val fx • inner fx)) =
          -(h2.val.val x • inner x)
        have hAJ : tensorConjugation reflection (AJ fx) = AJ x := by
          change tensorConjugation reflection ((A fx).comp (J.val.val fx)) =
            (A x).comp (J.val.val x)
          rw [tensorConjugation_comp, gradOfO2_reflection, J.property.2 x]
        have hS0 : tensorConjugation reflection (S₀ fx) = S₀ x :=
          cylStress_reflection π A x (pressOfO2_reflection L y x) (gradOfO2_reflection L y x)
        have hInner : tensorConjugation reflection (inner fx) = inner x := by
          change tensorConjugation reflection
              ((AJ fx + (AJ fx).adjoint) + (S₀ fx).comp (J.val.val fx).adjoint) =
            (AJ x + (AJ x).adjoint) + (S₀ x).comp (J.val.val x).adjoint
          rw [map_add, map_add, tensorConjugation_adjoint, tensorConjugation_comp,
            tensorConjugation_adjoint, hAJ, hS0, J.property.2 x]
        rw [map_neg, map_smul, h2.property.2 x, hInner]⟩⟩

private theorem K_bilinHJ_phi_val {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (J : CylinderO2Tensor σ M) (y : O2Data σ M) :
    (K_bilinHJ_phi L h2 J y).val.val =
      -(CylinderHolder.cylSMulCLM h2.val.val
        (cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
          CylinderHolder.cylTensorCompCLM (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
            (cylAdjointCLM J.val.val))) :=
  rfl

private theorem K_bilinHJ_phi_apply {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (J : CylinderO2Tensor σ M) (y : O2Data σ M) (x : ↥cylinderClosure) :
    (K_bilinHJ_phi L h2 J y).val.val x =
      -(h2.val.val x •
        (((gradOfO2 L y x).comp (J.val.val x) + ((gradOfO2 L y x).comp (J.val.val x)).adjoint) +
          (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
            (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp (J.val.val x).adjoint)) :=
  rfl

private def K_bilinHJ_inner {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (J : CylinderO2Tensor σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  LinearMap.mkContinuous
    { toFun := fun y => injPhiCLM σ M (K_bilinHJ_phi L h2 J y)
      map_add' := fun y₁ y₂ => by
        refine injPhiCLM_add_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinHJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_bilinHJ_phi_apply, K_bilinHJ_phi_apply]
        have hG : gradOfO2 L (y₁ + y₂) x = gradOfO2 L y₁ x + gradOfO2 L y₂ x := by rw [map_add]; rfl
        have hP : pressOfO2 L (y₁ + y₂) x = pressOfO2 L y₁ x + pressOfO2 L y₂ x := by rw [map_add]; rfl
        rw [hG, hP]
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.add_comp, map_add, add_smul, smul_add, neg_add]
        abel
      map_smul' := fun r y => by
        refine injPhiCLM_smul_eq ?_
        apply CylinderHolder.ext; intro x
        rw [K_bilinHJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_bilinHJ_phi_apply]
        have hG : gradOfO2 L (r • y) x = r • gradOfO2 L y x := by rw [map_smul]; rfl
        have hP : pressOfO2 L (r • y) x = r • pressOfO2 L y x := by rw [map_smul]; rfl
        rw [hG, hP]
        apply ContinuousLinearMap.ext; intro v
        simp only [RingHom.id_apply, add_apply, neg_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_comp,
          map_smul, smul_add, smul_neg, smul_smul, smul_eq_mul]
        simp only [mul_left_comm (h2.val.val x) r, mul_assoc]
        simp only [mul_comm (h2.val.val x) r] }
    ((9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖)
    (fun y => by
      have hAJ : ‖CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val‖ ≤ ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by
        have hJn : ‖J.val.val‖ = ‖J‖ := rfl
        calc
          _ ≤ ‖gradOfO2 L y‖ * ‖J.val.val‖ := norm_cylTensorComp_apply_le _ _
          _ = ‖gradOfO2 L y‖ * ‖J‖ := by rw [hJn]
          _ ≤ (‖gradOfO2 L‖ * ‖y‖) * ‖J‖ := by
                gcongr; exact (gradOfO2 L).le_opNorm y
          _ = ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by ring
      have hS₀ : ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ ≤
          (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by
        calc
          _ ≤ 1 * (‖pressOfO2 L‖ * ‖y‖) + 3 * (‖gradOfO2 L‖ * ‖y‖) := by
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · exact (cylStressPressCLM.le_opNorm _).trans (mul_le_mul norm_cylStressPressCLM_le
                    ((pressOfO2 L).le_opNorm y) (norm_nonneg _) zero_le_one)
                · exact (cylStressGradCLM.le_opNorm _).trans (mul_le_mul norm_cylStressGradCLM_le
                    ((gradOfO2 L).le_opNorm y) (norm_nonneg _) (by norm_num))
          _ = (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ := by ring
      have hAdj : ‖cylAdjointCLM J.val.val‖ ≤ 2 * ‖J‖ :=
        (cylAdjointCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right norm_cylAdjointCLM_le (norm_nonneg _))
      have hInner : ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
          CylinderHolder.cylTensorCompCLM
            (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
            (cylAdjointCLM J.val.val)‖ ≤ (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖J‖ * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        have hSG : ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val)‖ ≤
            3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by
          calc
            _ ≤ 3 * (‖gradOfO2 L‖ * ‖y‖ * ‖J‖) :=
                  (cylStressGradCLM.le_opNorm _).trans (mul_le_mul norm_cylStressGradCLM_le hAJ (norm_nonneg _) (by norm_num))
            _ = 3 * ‖gradOfO2 L‖ * ‖y‖ * ‖J‖ := by ring
        have hSJ : ‖CylinderHolder.cylTensorCompCLM
            (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
            (cylAdjointCLM J.val.val)‖ ≤ 2 * (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ * ‖J‖ := by
          calc
            _ ≤ ‖cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y)‖ *
                  ‖cylAdjointCLM J.val.val‖ := norm_cylTensorComp_apply_le _ _
            _ ≤ ((3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖) * (2 * ‖J‖) := by gcongr
            _ = 2 * (3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖y‖ * ‖J‖ := by ring
        linarith
      have hT : ‖K_bilinHJ_phi L h2 J y‖ ≤
          (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ * ‖y‖ := by
        change ‖-CylinderHolder.cylSMulCLM h2.val.val
            (cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
              CylinderHolder.cylTensorCompCLM
                (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
                (cylAdjointCLM J.val.val))‖ ≤ _
        rw [norm_neg]
        have hh2 : ‖h2.val.val‖ = ‖h2‖ := rfl
        calc
          ‖CylinderHolder.cylSMulCLM h2.val.val
              (cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
                CylinderHolder.cylTensorCompCLM
                  (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
                  (cylAdjointCLM J.val.val))‖
              ≤ ‖h2.val.val‖ *
                ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
                  CylinderHolder.cylTensorCompCLM
                    (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
                    (cylAdjointCLM J.val.val)‖ := norm_cylSMul_apply_le _ _
          _ = ‖h2‖ *
                ‖cylStressGradCLM (CylinderHolder.cylTensorCompCLM (gradOfO2 L y) J.val.val) +
                  CylinderHolder.cylTensorCompCLM
                    (cylStressPressCLM (pressOfO2 L y) + cylStressGradCLM (gradOfO2 L y))
                    (cylAdjointCLM J.val.val)‖ := by rw [hh2]
          _ ≤ ‖h2‖ * ((9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖J‖ * ‖y‖) := by gcongr
          _ = (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ * ‖y‖ := by ring
      change ‖injPhiCLM σ M (K_bilinHJ_phi L h2 J y)‖ ≤ _
      exact (norm_injPhiCLM_apply_le _).trans hT)

private theorem norm_K_bilinHJ_inner_le {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (J : CylinderO2Tensor σ M) :
    ‖K_bilinHJ_inner L h2 J‖ ≤ (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ := by
  unfold K_bilinHJ_inner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private def K_bilinHJ {σ M : ℝ} (L : LinearCylinderInverse σ M) :
    O2Scalar σ M →L[ℝ] O2Tensor σ M →L[ℝ] (O2Data σ M →L[ℝ] O2Data σ M) :=
  LinearMap.mkContinuous₂
    { toFun := fun h2 =>
        (LinearMap.mkContinuous
          { toFun := fun J => K_bilinHJ_inner L h2.toScalar J.toTensor
            map_add' := fun J₁ J₂ => by
              apply ContinuousLinearMap.ext; intro y
              change injPhiCLM σ M (K_bilinHJ_phi L h2.toScalar (J₁.toTensor + J₂.toTensor) y) =
                injPhiCLM σ M (K_bilinHJ_phi L h2.toScalar J₁.toTensor y) +
                  injPhiCLM σ M (K_bilinHJ_phi L h2.toScalar J₂.toTensor y)
              refine injPhiCLM_add_eq ?_
              apply CylinderHolder.ext; intro x
              rw [K_bilinHJ_phi_apply, CylinderHolder.coe_add, Pi.add_apply, K_bilinHJ_phi_apply, K_bilinHJ_phi_apply]
              change -(h2.toScalar.val.val x • (((gradOfO2 L y x).comp (J₁.toTensor.val.val x + J₂.toTensor.val.val x) +
                  ((gradOfO2 L y x).comp (J₁.toTensor.val.val x + J₂.toTensor.val.val x)).adjoint) +
                  (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
                    (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp
                      (J₁.toTensor.val.val x + J₂.toTensor.val.val x).adjoint)) = _
              apply ContinuousLinearMap.ext; intro v
              simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.comp_add, map_add, smul_add, neg_add]
              abel
            map_smul' := fun r J => by
              apply ContinuousLinearMap.ext; intro y
              change injPhiCLM σ M (K_bilinHJ_phi L h2.toScalar (r • J.toTensor) y) =
                r • injPhiCLM σ M (K_bilinHJ_phi L h2.toScalar J.toTensor y)
              refine injPhiCLM_smul_eq ?_
              apply CylinderHolder.ext; intro x
              rw [K_bilinHJ_phi_apply, CylinderHolder.coe_smul, Pi.smul_apply, K_bilinHJ_phi_apply]
              change -(h2.toScalar.val.val x • (((gradOfO2 L y x).comp (r • J.toTensor.val.val x) +
                  ((gradOfO2 L y x).comp (r • J.toTensor.val.val x)).adjoint) +
                  (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
                    (gradOfO2 L y x + (gradOfO2 L y x).adjoint)).comp
                      (r • J.toTensor.val.val x).adjoint)) = _
              apply ContinuousLinearMap.ext; intro v
              simp only [add_apply, neg_apply, smul_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_smul,
                map_smul, smul_add, smul_neg, smul_smul]
              simp only [mul_comm (h2.toScalar.val.val x) r] }
          ((9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖)
          (fun J => by
            have hJ : ‖J.toTensor‖ = ‖J‖ := rfl
            have hh : ‖h2.toScalar‖ = ‖h2‖ := rfl
            exact (norm_K_bilinHJ_inner_le L h2.toScalar J.toTensor).trans_eq (by rw [hh, hJ]))).toLinearMap
      map_add' := fun h₁ h₂ => by
        apply LinearMap.ext; intro J
        apply ContinuousLinearMap.ext; intro y
        change injPhiCLM σ M (K_bilinHJ_phi L (h₁.toScalar + h₂.toScalar) J.toTensor y) =
          injPhiCLM σ M (K_bilinHJ_phi L h₁.toScalar J.toTensor y) +
            injPhiCLM σ M (K_bilinHJ_phi L h₂.toScalar J.toTensor y)
        refine injPhiCLM_add_eq ?_
        rw [K_bilinHJ_phi_val, K_bilinHJ_phi_val, K_bilinHJ_phi_val]
        change -(CylinderHolder.cylSMulCLM (h₁.toScalar.val.val + h₂.toScalar.val.val) _) =
          -(CylinderHolder.cylSMulCLM h₁.toScalar.val.val _) +
            -(CylinderHolder.cylSMulCLM h₂.toScalar.val.val _)
        rw [map_add (CylinderHolder.cylSMulCLM (σ := σ) (F := Tensor)), add_apply]
        exact neg_add _ _
      map_smul' := fun r h₂ => by
        apply LinearMap.ext; intro J
        apply ContinuousLinearMap.ext; intro y
        change injPhiCLM σ M (K_bilinHJ_phi L (r • h₂.toScalar) J.toTensor y) =
          r • injPhiCLM σ M (K_bilinHJ_phi L h₂.toScalar J.toTensor y)
        refine injPhiCLM_smul_eq ?_
        rw [K_bilinHJ_phi_val, K_bilinHJ_phi_val]
        change -(CylinderHolder.cylSMulCLM (r • h₂.toScalar.val.val) _) =
          r • -(CylinderHolder.cylSMulCLM h₂.toScalar.val.val _)
        rw [map_smul (CylinderHolder.cylSMulCLM (σ := σ) (F := Tensor)), smul_apply]
        exact (smul_neg _ _).symm }
    (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖)
    (fun h2 J => by
      have hh : ‖h2.toScalar‖ = ‖h2‖ := rfl
      have hJ : ‖J.toTensor‖ = ‖J‖ := rfl
      exact (norm_K_bilinHJ_inner_le L h2.toScalar J.toTensor).trans_eq (by rw [hh, hJ]))

private def K {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M)
    (w : WindowPerturbation σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  let J := JMinusIO2 hσ₀ hσ₁ w
  let h2 := hSqMinusOneO2 hσ₀ hσ₁ w
  K_linJ L J + K_linH L (toO2ScalarCLM σ M h2) +
    K_bilinJJ L (toO2TensorCLM σ M J) (toO2TensorCLM σ M (J + o2ScalarSMulTensorCLM σ M h2 J)) +
    K_bilinHJ L (toO2ScalarCLM σ M h2) (toO2TensorCLM σ M J)

private theorem K_zero {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M) :
    K hσ₀ hσ₁ L 0 = 0 := by
  have hJ : JMinusIO2 hσ₀ hσ₁ (0 : WindowPerturbation σ M) = 0 := by
    apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro x
    change (-((uCyl hσ₀ hσ₁ 0).val x * invH hσ₀ hσ₁ 0 x)) • cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ 0).val x * invH hσ₀ hσ₁ 0 x) • cylT_ax hσ₀ hσ₁ x = 0
    simp only [map_zero, Submodule.coe_zero, CylinderHolder.coe_zero, Pi.zero_apply,
      zero_mul, neg_zero]
    rw [zero_smul ℝ (cylT_rad (σ := σ) x), zero_smul ℝ (cylT_ax hσ₀ hσ₁ x), sub_zero]
  have hh : hSqMinusOneO2 hσ₀ hσ₁ (0 : WindowPerturbation σ M) = 0 := by
    apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro x
    change ((2 : ℝ) • (uCyl hσ₀ hσ₁ 0).val x + (uCyl hσ₀ hσ₁ 0).val x * (uCyl hσ₀ hσ₁ 0).val x) = 0
    simp [map_zero]
  simp [K, hJ, hh, map_zero]

private noncomputable def uCylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ⟨uCyl hσ₀ hσ₁ w,
          ⟨fun φ x => by simp [rotateCartesian], fun x => by simp⟩⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp)) }
    6 (fun w => by
      change ‖(uCyl hσ₀ hσ₁ w).val‖ ≤ 6 * ‖w‖
      exact ((suppValCLM σ M).comp (uCyl hσ₀ hσ₁)).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
          ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
            (norm_uCyl_le hσ₀ hσ₁) (norm_nonneg (uCyl hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))) (norm_nonneg w)))

private noncomputable def vCylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ⟨vCyl hσ₀ hσ₁ w,
          ⟨fun φ x => by simp [rotateCartesian], fun x => by simp⟩⟩
      map_add' := fun w₁ w₂ => Subtype.ext (Subtype.ext (by ext x; simp [map_add]))
      map_smul' := fun r w => Subtype.ext (Subtype.ext (by ext x; simp [map_smul])) }
    6 (fun w => by
      change ‖(vCyl hσ₀ hσ₁ w).val‖ ≤ 6 * ‖w‖
      exact ((suppValCLM σ M).comp (vCyl hσ₀ hσ₁)).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
          ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
            (norm_vCyl_le hσ₀ hσ₁) (norm_nonneg (vCyl hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))) (norm_nonneg w)))

private def cylinderO2UnboundedSubmodule (σ : ℝ) : Submodule ℝ (CylinderHolder σ ℝ) where
  carrier := {f | (∀ (φ : ℝ) (x : ↥cylinderClosure),
      f ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ = f x) ∧
    (∀ x : ↥cylinderClosure,
      f ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ = f x)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun φ x => by change f _ + g _ = f x + g x; rw [hf.1 φ x, hg.1 φ x],
     fun x => by change f _ + g _ = f x + g x; rw [hf.2 x, hg.2 x]⟩
  smul_mem' r {f} hf :=
    ⟨fun φ x => by change r • f _ = r • f x; rw [hf.1 φ x],
     fun x => by change r • f _ = r • f x; rw [hf.2 x]⟩

private theorem isClosed_cylinderO2UnboundedSubmodule (σ : ℝ) :
    IsClosed (cylinderO2UnboundedSubmodule σ : Set (CylinderHolder σ ℝ)) := by
  have heq : (cylinderO2UnboundedSubmodule σ : Set (CylinderHolder σ ℝ)) =
      (⋂ p : ℝ × ↥cylinderClosure, {f : CylinderHolder σ ℝ |
        f ⟨rotateCartesian p.1 p.2.1, rotateCartesian_mem_cylinderClosure p.1 p.2.2⟩ = f p.2}) ∩
      (⋂ x : ↥cylinderClosure, {f : CylinderHolder σ ℝ |
        f ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ = f x}) := by
    ext f
    simp [cylinderO2UnboundedSubmodule]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter fun p => isClosed_eq (continuous_eval σ ℝ _) (continuous_eval σ ℝ p.2)
  · exact isClosed_iInter fun x => isClosed_eq (continuous_eval σ ℝ _) (continuous_eval σ ℝ x)

@[ext]
private structure CylinderO2Unbounded (σ : ℝ) where
  val : CylinderHolder σ ℝ
  property : val ∈ cylinderO2UnboundedSubmodule σ

section O2UnboundedInstances

variable {σ : ℝ}

private instance : Zero (CylinderO2Unbounded σ) :=
  ⟨⟨0, (cylinderO2UnboundedSubmodule σ).zero_mem⟩⟩

private instance : Add (CylinderO2Unbounded σ) :=
  ⟨fun a b => ⟨a.val + b.val, (cylinderO2UnboundedSubmodule σ).add_mem a.property b.property⟩⟩

private instance : Neg (CylinderO2Unbounded σ) :=
  ⟨fun a => ⟨-a.val, (cylinderO2UnboundedSubmodule σ).neg_mem a.property⟩⟩

private instance : Sub (CylinderO2Unbounded σ) :=
  ⟨fun a b => ⟨a.val - b.val, (cylinderO2UnboundedSubmodule σ).sub_mem a.property b.property⟩⟩

private instance : AddCommGroup (CylinderO2Unbounded σ) where
  add_assoc a b c := CylinderO2Unbounded.ext (add_assoc a.val b.val c.val)
  zero_add a := CylinderO2Unbounded.ext (zero_add a.val)
  add_zero a := CylinderO2Unbounded.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val, nsmul_mem a.property n⟩
  nsmul_zero a := CylinderO2Unbounded.ext (zero_nsmul a.val)
  nsmul_succ n a := CylinderO2Unbounded.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val, zsmul_mem a.property n⟩
  zsmul_zero' a := CylinderO2Unbounded.ext (zero_zsmul a.val)
  zsmul_succ' n a := CylinderO2Unbounded.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CylinderO2Unbounded.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := CylinderO2Unbounded.ext (neg_add_cancel a.val)
  add_comm a b := CylinderO2Unbounded.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := CylinderO2Unbounded.ext (sub_eq_add_neg a.val b.val)

private instance : CommRing (CylinderO2Unbounded σ) where
  mul f g := ⟨f.val * g.val,
    ⟨fun φ x => by change f.val _ * g.val _ = f.val x * g.val x; rw [f.property.1 φ x, g.property.1 φ x],
     fun x => by change f.val _ * g.val _ = f.val x * g.val x; rw [f.property.2 x, g.property.2 x]⟩⟩
  one := ⟨1, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
  npow n a := ⟨a.val ^ n, by
    induction n with
    | zero => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    | succ k hk =>
      rw [pow_succ]
      exact ⟨fun φ x => by change (a.val ^ k) _ * a.val _ = (a.val ^ k) x * a.val x; rw [hk.1 φ x, a.property.1 φ x],
        fun x => by change (a.val ^ k) _ * a.val _ = (a.val ^ k) x * a.val x; rw [hk.2 x, a.property.2 x]⟩⟩
  npow_zero a := CylinderO2Unbounded.ext (pow_zero a.val)
  npow_succ n a := CylinderO2Unbounded.ext (pow_succ a.val n)
  mul_assoc a b c := CylinderO2Unbounded.ext (mul_assoc _ _ _)
  one_mul a := CylinderO2Unbounded.ext (one_mul _)
  mul_one a := CylinderO2Unbounded.ext (mul_one _)
  mul_comm a b := CylinderO2Unbounded.ext (mul_comm _ _)
  left_distrib a b c := CylinderO2Unbounded.ext (mul_add _ _ _)
  right_distrib a b c := CylinderO2Unbounded.ext (add_mul _ _ _)
  zero_mul a := CylinderO2Unbounded.ext (zero_mul _)
  mul_zero a := CylinderO2Unbounded.ext (mul_zero _)

private instance : Norm (CylinderO2Unbounded σ) := ⟨fun a => ‖a.val‖⟩
private instance : Dist (CylinderO2Unbounded σ) := ⟨fun a b => dist a.val b.val⟩

private instance : NormedCommRing (CylinderO2Unbounded σ) where
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := CylinderO2Unbounded.ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    change dist a.val b.val = ‖-a.val + b.val‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul_le a b := norm_mul_le a.val b.val

private instance : NormOneClass (CylinderO2Unbounded σ) where
  norm_one := norm_one (α := CylinderHolder σ ℝ)

private instance : SMul ℝ (CylinderO2Unbounded σ) :=
  ⟨fun r a => ⟨r • a.val, (cylinderO2UnboundedSubmodule σ).smul_mem r a.property⟩⟩

private instance : Module ℝ (CylinderO2Unbounded σ) where
  one_smul a := CylinderO2Unbounded.ext (one_smul ℝ a.val)
  mul_smul r s a := CylinderO2Unbounded.ext (mul_smul r s a.val)
  smul_zero r := CylinderO2Unbounded.ext (smul_zero r)
  smul_add r a b := CylinderO2Unbounded.ext (smul_add r a.val b.val)
  add_smul r s a := CylinderO2Unbounded.ext (add_smul r s a.val)
  zero_smul a := CylinderO2Unbounded.ext (zero_smul ℝ a.val)

private instance : Algebra ℝ (CylinderO2Unbounded σ) :=
  Algebra.ofModule (fun r a b => CylinderO2Unbounded.ext (smul_mul_assoc r a.val b.val))
    (fun r a b => CylinderO2Unbounded.ext (mul_smul_comm r a.val b.val))

private instance : NormedAlgebra ℝ (CylinderO2Unbounded σ) where
  norm_smul_le r a := norm_smul_le r a.val

private instance : CompleteSpace (CylinderO2Unbounded σ) := by
  have : CompleteSpace ↥(cylinderO2UnboundedSubmodule σ) :=
    (isClosed_cylinderO2UnboundedSubmodule σ).completeSpace_coe
  let e : CylinderO2Unbounded σ ≃ᵢ ↥(cylinderO2UnboundedSubmodule σ) :=
    { toFun := fun u => ⟨u.val, u.property⟩
      invFun := fun u => ⟨u.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl }
  exact e.completeSpace_iff.mpr inferInstance

end O2UnboundedInstances

private noncomputable def oneAddRpowUnbounded {σ : ℝ} (a : ℝ) (u : CylinderO2Unbounded σ) :
    CylinderO2Unbounded σ :=
  (algebraBinomialSeries (CylinderO2Unbounded σ) a).sum u

private theorem oneAddRpowUnbounded_val {σ : ℝ} (a : ℝ) (u : CylinderO2Unbounded σ) :
    (oneAddRpowUnbounded a u).val = oneAddRpow a u.val := by
  let incl : CylinderO2Unbounded σ →L[ℝ] CylinderHolder σ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u => u.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun _ => by rw [one_mul]; rfl)
  have hPow (n : ℕ) : (u ^ n).val = u.val ^ n := by
    induction n with
    | zero => rfl
    | succ n hn =>
        change (u ^ n).val * u.val = _
        rw [hn, pow_succ]
  have hTerm (n : ℕ) :
      incl (algebraBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u)) =
        algebraBinomialSeries (CylinderHolder σ ℝ) a n (fun _ => u.val) := by
    simp only [algebraBinomialSeries, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate, incl.map_smul]
    change Ring.choose a n • (u ^ n).val = Ring.choose a n • u.val ^ n
    rw [hPow n]
  rw [oneAddRpowUnbounded, oneAddRpow, FormalMultilinearSeries.sum, FormalMultilinearSeries.sum]
  by_cases hSum : Summable fun n => algebraBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u)
  · have hEq : (fun n => incl (algebraBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u))) =
        fun n => algebraBinomialSeries (CylinderHolder σ ℝ) a n (fun _ => u.val) :=
      funext hTerm
    change incl (∑' n, algebraBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u)) = _
    rw [incl.map_tsum hSum, hEq]
  · have hSum2 : ¬ Summable fun n => algebraBinomialSeries (CylinderHolder σ ℝ) a n (fun _ => u.val) := by
      intro hS
      apply hSum
      rw [summable_iff_cauchySeq_finset] at hS ⊢
      rw [Metric.cauchySeq_iff] at hS ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hS ε hε
      refine ⟨N, fun s hs t ht => ?_⟩
      change dist (incl (∑ b ∈ s, algebraBinomialSeries (CylinderO2Unbounded σ) a b (fun _ => u)))
        (incl (∑ b ∈ t, algebraBinomialSeries (CylinderO2Unbounded σ) a b (fun _ => u))) < ε
      rw [map_sum, map_sum]
      simp only [hTerm]
      exact hN s hs t ht
    rw [tsum_eq_zero_of_not_summable hSum, tsum_eq_zero_of_not_summable hSum2]
    exact map_zero incl

private theorem oneAddRpowUnbounded_analyticOnNhd {σ : ℝ} (a : ℝ) :
    AnalyticOnNhd ℝ (oneAddRpowUnbounded (σ := σ) a) (Metric.ball 0 1) := by
  intro u hu
  have hFP : HasFPowerSeriesOnBall (oneAddRpowUnbounded (σ := σ) a)
      (algebraBinomialSeries (CylinderO2Unbounded σ) a) 0 1 :=
    { r_le := one_le_radius_algebraBinomialSeries a
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        rw [zero_add]
        exact (algebraBinomialSeries (CylinderO2Unbounded σ) a).hasSum
          ((Metric.mem_eball.mp hy).trans_le (one_le_radius_algebraBinomialSeries a)) }
  exact hFP.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    simpa [Metric.mem_ball, dist_zero_right] using hu)

private theorem norm_iteratedFDeriv_oneAddRpowUnbounded_le {σ : ℝ} (a : ℝ) (m : ℕ)
    {u : CylinderO2Unbounded σ} (hu : u ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2)) :
    ‖iteratedFDeriv ℝ m (oneAddRpowUnbounded (σ := σ) a) u‖ ≤ oneAddRpowBound a m := by
  have hFP : HasFPowerSeriesOnBall (oneAddRpowUnbounded (σ := σ) a)
      (algebraBinomialSeries (CylinderO2Unbounded σ) a) 0 1 :=
    { r_le := one_le_radius_algebraBinomialSeries a
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        rw [zero_add]
        exact (algebraBinomialSeries (CylinderO2Unbounded σ) a).hasSum
          ((Metric.mem_eball.mp hy).trans_le (one_le_radius_algebraBinomialSeries a)) }
  exact norm_iteratedFDeriv_le_majorantSeriesBound hFP (binomialSeries ℝ a)
    binomialSeries_radius_ge_one (fun n => by
      have h := norm_algebraBinomialSeries_le (A := CylinderO2Unbounded σ) a n
      have hq : |Ring.choose a n| ≤ ‖binomialSeries ℝ a n‖ := by
        have h1 := (binomialSeries ℝ a n).le_opNorm (fun _ => (1 : ℝ))
        rw [binomialSeries_apply] at h1
        simpa using h1
      exact h.trans hq) m u hu

private def o2ScalarToUnbounded (σ M : ℝ) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Unbounded σ :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨c.val.val, c.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun c => by rw [one_mul]; rfl)

private def mulSuppByUnbounded (σ M : ℝ) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Unbounded σ →L[ℝ] CylinderO2Scalar σ M :=
  LinearMap.mkContinuous₂
    { toFun := fun c =>
        { toFun := fun u =>
            ⟨⟨c.val.val * u.val, fun x hx => by
                change c.val.val x * u.val x = 0
                rw [c.val.property x hx, zero_mul]⟩,
              ⟨fun φ x => by
                  change c.val.val _ * u.val _ = c.val.val x * u.val x
                  rw [c.property.1 φ x, u.property.1 φ x],
                fun x => by
                  change c.val.val _ * u.val _ = c.val.val x * u.val x
                  rw [c.property.2 x, u.property.2 x]⟩⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add _ _ _))
          map_smul' := fun _ _ => Subtype.ext (Subtype.ext (mul_smul_comm _ _ _)) }
      map_add' := fun _ _ => by
        apply LinearMap.ext; intro u
        apply Subtype.ext; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := fun _ _ => by
        apply LinearMap.ext; intro u
        apply Subtype.ext; apply Subtype.ext; exact smul_mul_assoc _ _ _ }
    1 (fun c u => by
      change ‖c.val.val * u.val‖ ≤ 1 * ‖c.val.val‖ * ‖u.val‖
      rw [one_mul]
      exact norm_mul_le _ _)

@[simp] private theorem mulSuppByUnbounded_apply {σ M : ℝ} (c : CylinderO2Scalar σ M)
    (u : CylinderO2Unbounded σ) (x : ↥cylinderClosure) :
    (mulSuppByUnbounded σ M c u).val.val x = c.val.val x * u.val x := rfl

private def o2ScalarMulCLM (σ M : ℝ) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Scalar σ M →L[ℝ] CylinderO2Scalar σ M :=
  ((mulSuppByUnbounded σ M).flip.comp (o2ScalarToUnbounded σ M)).flip

@[simp] private theorem o2ScalarMulCLM_apply {σ M : ℝ} (c₁ c₂ : CylinderO2Scalar σ M)
    (x : ↥cylinderClosure) :
    (o2ScalarMulCLM σ M c₁ c₂).val.val x = c₁.val.val x * c₂.val.val x := rfl

private theorem norm_o2ScalarMulCLM_le (σ M : ℝ) : ‖o2ScalarMulCLM σ M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c₁ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c₂ => ?_
  change ‖c₁.val.val * c₂.val.val‖ ≤ 1 * ‖c₁‖ * ‖c₂‖
  rw [one_mul]
  exact norm_mul_le _ _

private theorem norm_cylT_rad_le {σ : ℝ} : ‖cylT_rad (σ := σ)‖ ≤ 1 := by
  let T0 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) (1 : ℝ))
  have hT0 : ‖T0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have h0 : (T0 v) 0 = v 0 := by simp [T0, EuclideanSpace.proj]
    have h1 : (T0 v) 1 = v 1 := by simp [T0, EuclideanSpace.proj]
    have h2 : (T0 v) 2 = 0 := by simp [T0, EuclideanSpace.proj]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (v 2)]
  unfold cylT_rad
  exact (CylinderHolder.norm_ofBounds_le _ _ 0 (norm_nonneg T0) le_rfl _ _).trans (by linarith)

private theorem norm_cylT_ax_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖cylT_ax (σ := σ) hσ₀ hσ₁‖ ≤ 6 := by
  let e0 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) (1 : ℝ))
  let e1 : Tensor :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) (1 : ℝ))
  have he0 : ‖e0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have h0 : (e0 v) 0 = v 2 := by simp [e0, EuclideanSpace.proj]
    have h1 : (e0 v) 1 = 0 := by simp [e0, EuclideanSpace.proj]
    have h2 : (e0 v) 2 = 0 := by simp [e0, EuclideanSpace.proj]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have he1 : ‖e1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have h0 : (e1 v) 0 = 0 := by simp [e1, EuclideanSpace.proj]
    have h1 : (e1 v) 1 = v 2 := by simp [e1, EuclideanSpace.proj]
    have h2 : (e1 v) 2 = 0 := by simp [e1, EuclideanSpace.proj]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let c0 : CylinderHolder σ Tensor :=
    CylinderHolder.ofBounds continuous_const ‖e0‖ 0 (norm_nonneg e0) le_rfl
      (fun _ => le_rfl) (fun _ _ => by simp)
  let c1 : CylinderHolder σ Tensor :=
    CylinderHolder.ofBounds continuous_const ‖e1‖ 0 (norm_nonneg e1) le_rfl
      (fun _ => le_rfl) (fun _ _ => by simp)
  have hc0 : ‖c0‖ ≤ 1 := (CylinderHolder.norm_ofBounds_le _ _ 0 (norm_nonneg e0) le_rfl _ _).trans (by linarith)
  have hc1 : ‖c1‖ ≤ 1 := (CylinderHolder.norm_ofBounds_le _ _ 0 (norm_nonneg e1) le_rfl _ _).trans (by linarith)
  have hT0 : ‖CylinderHolder.cylSMulCLM (transverseCoord 0 hσ₀ hσ₁) c0‖ ≤ 3 := by
    calc
      _ ≤ ‖transverseCoord 0 hσ₀ hσ₁‖ * ‖c0‖ := norm_cylSMul_apply_le _ _
      _ ≤ 3 * 1 := by gcongr; exact norm_transverseCoord_le 0 hσ₀ hσ₁
      _ = 3 := by ring
  have hT1 : ‖CylinderHolder.cylSMulCLM (transverseCoord 1 hσ₀ hσ₁) c1‖ ≤ 3 := by
    calc
      _ ≤ ‖transverseCoord 1 hσ₀ hσ₁‖ * ‖c1‖ := norm_cylSMul_apply_le _ _
      _ ≤ 3 * 1 := by gcongr; exact norm_transverseCoord_le 1 hσ₀ hσ₁
      _ = 3 := by ring
  unfold cylT_ax
  exact (norm_add_le _ _).trans (by linarith)

private def smulRadO2 (σ M : ℝ) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Tensor σ M :=
  LinearMap.mkContinuous
    { toFun := fun c =>
        ⟨⟨CylinderHolder.cylSMulCLM c.val.val cylT_rad, fun x hx => by
            change c.val.val x • cylT_rad (σ := σ) x = 0
            rw [c.val.property x hx]
            exact zero_smul ℝ (cylT_rad (σ := σ) x)⟩,
          ⟨fun φ x => by
              change tensorConjugation (rotation (φ : Real.Angle)) (c.val.val _ • cylT_rad (σ := σ) _) =
                c.val.val x • cylT_rad (σ := σ) x
              rw [map_smul, c.property.1 φ x, cylT_rad_rotation],
            fun x => by
              change tensorConjugation reflection (c.val.val _ • cylT_rad (σ := σ) _) =
                c.val.val x • cylT_rad (σ := σ) x
              rw [map_smul, c.property.2 x, cylT_rad_reflection]⟩⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp)) }
    1 (fun c => by
      change ‖CylinderHolder.cylSMulCLM c.val.val cylT_rad‖ ≤ 1 * ‖c.val.val‖
      calc
        ‖CylinderHolder.cylSMulCLM c.val.val cylT_rad‖
            ≤ ‖c.val.val‖ * ‖cylT_rad (σ := σ)‖ := norm_cylSMul_apply_le _ _
        _ ≤ ‖c.val.val‖ * 1 := by gcongr; exact norm_cylT_rad_le
        _ = 1 * ‖c.val.val‖ := by ring)

private def smulAxO2 {σ : ℝ} (M : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    CylinderO2Scalar σ M →L[ℝ] CylinderO2Tensor σ M :=
  LinearMap.mkContinuous
    { toFun := fun c =>
        ⟨⟨CylinderHolder.cylSMulCLM c.val.val (cylT_ax hσ₀ hσ₁), fun x hx => by
            change c.val.val x • cylT_ax hσ₀ hσ₁ x = 0
            rw [c.val.property x hx]
            exact zero_smul ℝ (cylT_ax hσ₀ hσ₁ x)⟩,
          ⟨fun φ x => by
              change tensorConjugation (rotation (φ : Real.Angle)) (c.val.val _ • cylT_ax hσ₀ hσ₁ _) =
                c.val.val x • cylT_ax hσ₀ hσ₁ x
              rw [map_smul, c.property.1 φ x, cylT_ax_rotation],
            fun x => by
              change tensorConjugation reflection (c.val.val _ • cylT_ax hσ₀ hσ₁ _) =
                c.val.val x • cylT_ax hσ₀ hσ₁ x
              rw [map_smul, c.property.2 x, cylT_ax_reflection]⟩⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (by ext x; simp)) }
    6 (fun c => by
      change ‖CylinderHolder.cylSMulCLM c.val.val (cylT_ax hσ₀ hσ₁)‖ ≤ 6 * ‖c.val.val‖
      calc
        ‖CylinderHolder.cylSMulCLM c.val.val (cylT_ax hσ₀ hσ₁)‖
            ≤ ‖c.val.val‖ * ‖cylT_ax hσ₀ hσ₁‖ := norm_cylSMul_apply_le _ _
        _ ≤ ‖c.val.val‖ * 6 := by gcongr; exact norm_cylT_ax_le hσ₀ hσ₁
        _ = 6 * ‖c.val.val‖ := by ring)

private theorem JMinusIO2_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (w : WindowPerturbation σ M) :
    JMinusIO2 hσ₀ hσ₁ w =
      smulRadO2 σ M (-(mulSuppByUnbounded σ M (uCylO2 hσ₀ hσ₁ w)
        (oneAddRpowUnbounded (-1) (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w))))) -
      smulAxO2 M hσ₀ hσ₁ (mulSuppByUnbounded σ M (vCylO2 hσ₀ hσ₁ w)
        (oneAddRpowUnbounded (-1) (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w)))) := by
  apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro x
  have hInv : invH hσ₀ hσ₁ w x =
      (oneAddRpowUnbounded (-1) (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w))).val x := by
    rw [oneAddRpowUnbounded_val]
    rfl
  change (-((uCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x)) • cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ w).val x * invH hσ₀ hσ₁ w x) • cylT_ax hσ₀ hσ₁ x =
    (-((uCyl hσ₀ hσ₁ w).val x *
        (oneAddRpowUnbounded (-1) (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w))).val x)) •
        cylT_rad (σ := σ) x -
      ((vCyl hσ₀ hσ₁ w).val x *
        (oneAddRpowUnbounded (-1) (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w))).val x) •
        cylT_ax hσ₀ hσ₁ x
  rw [hInv]

private theorem hSqMinusOneO2_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) :
    hSqMinusOneO2 hσ₀ hσ₁ w =
      (2 : ℝ) • uCylO2 hσ₀ hσ₁ w + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w) (uCylO2 hσ₀ hσ₁ w) := by
  apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro x
  rfl

private theorem norm_iteratedFDeriv_mulSupp_oneAddRpow_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (c : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) (hc : ‖c‖ ≤ 6) (a : ℝ) (m : ℕ)
    {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (fun w' => mulSuppByUnbounded σ M (c w')
      (oneAddRpowUnbounded a (o2ScalarToUnbounded σ M (uCylO2 hσ₀ hσ₁ w')))) w‖ ≤
      Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * (6 * (1 / 12 : ℝ) + 6) *
          (Nat.factorial (m - i) : ℝ) *
            (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound a j) * (6 : ℝ) ^ (m - i) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let f : WindowPerturbation σ M → CylinderO2Scalar σ M := c
  let uL : WindowPerturbation σ M →L[ℝ] CylinderO2Unbounded σ :=
    (o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁)
  have huL : ‖uL‖ ≤ 6 := by
    refine (opNorm_comp_le _ _).trans ?_
    calc
      ‖o2ScalarToUnbounded σ M‖ * ‖uCylO2 hσ₀ hσ₁‖ ≤ 1 * 6 :=
        mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
          (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg (uCylO2 hσ₀ hσ₁)) zero_le_one
      _ = 6 := one_mul 6
  let g : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' => oneAddRpowUnbounded a (uL w')
  have hfA : AnalyticOnNhd ℝ f s := c.analyticOnNhd s
  have huMap : MapsTo uL s (Metric.ball 0 1) := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    calc
      ‖uL w'‖ ≤ ‖uL‖ * ‖w'‖ := uL.le_opNorm w'
      _ < 6 * (1 / 12) := by nlinarith [norm_nonneg w']
      _ < 1 := by norm_num
  have huClosed : ∀ w' ∈ s, uL w' ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2) := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right] at hw'
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖uL w'‖ ≤ ‖uL‖ * ‖w'‖ := uL.le_opNorm w'
      _ ≤ 6 * (1 / 12) := mul_le_mul huL hw'.le (norm_nonneg w') (by norm_num)
      _ = 1 / 2 := by norm_num
  have hgA : AnalyticOnNhd ℝ g s :=
    (oneAddRpowUnbounded_analyticOnNhd a).comp (uL.analyticOnNhd s) huMap
  have hB := norm_iteratedFDeriv_bilin_le (mulSuppByUnbounded σ M) hs hfA hgA hw (n := m)
  have hNormB : ‖mulSuppByUnbounded σ M‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  refine hB.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hf_i : ‖iteratedFDeriv ℝ i f w‖ ≤ 6 * (1 / 12 : ℝ) + 6 := by
    rcases i with _ | _ | i'
    · rw [norm_iteratedFDeriv_zero]
      have hwlt : ‖w‖ < 1 / 12 := mem_ball_zero_iff.mp hw
      calc
        ‖c w‖ ≤ ‖c‖ * ‖w‖ := c.le_opNorm w
        _ ≤ 6 * (1 / 12) := mul_le_mul hc hwlt.le (norm_nonneg w) (by norm_num)
        _ ≤ 6 * (1 / 12 : ℝ) + 6 := by linarith
    · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact hc.trans (by linarith)
    · rw [norm_clm_iteratedFDeriv_succ_succ c _ w]
      norm_num
  have hg_ni : ‖iteratedFDeriv ℝ (m - i) g w‖ ≤
      (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound a j) * (6 : ℝ) ^ (m - i) := by
    let Ctot : ℝ := Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound a j
    have hgCD : ContDiffOn ℝ ⊤ (oneAddRpowUnbounded (σ := σ) a) (Metric.ball 0 1) :=
      (oneAddRpowUnbounded_analyticOnNhd a).contDiffOn Metric.isOpen_ball.uniqueDiffOn
    have huCD : ContDiffOn ℝ ⊤ uL s := (uL.contDiff (n := ⊤)).contDiffOn
    have hComp := norm_iteratedFDerivWithin_comp_le hgCD huCD (n := m - i) (N := ⊤) le_top
      Metric.isOpen_ball.uniqueDiffOn hs.uniqueDiffOn huMap hw
      (C := Ctot) (D := 6)
      (fun j hj => by
        rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (huMap hw)]
        have hj_mem : j ∈ Finset.range (m - i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        exact (norm_iteratedFDeriv_oneAddRpowUnbounded_le a j (huClosed w hw)).trans
          (Finset.single_le_sum (fun r _ => oneAddRpowBound_nonneg a r) hj_mem))
      (fun j hj₁ _ => by
        rw [iteratedFDerivWithin_of_isOpen j hs hw]
        rcases j with _ | _ | j'
        · omega
        · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          simpa using huL
        · rw [norm_clm_iteratedFDeriv_succ_succ uL _ w]
          positivity)
    simpa only [g, Function.comp_def, iteratedFDerivWithin_of_isOpen (m - i) hs hw] using hComp
  calc
    (m.choose i : ℝ) * ‖mulSuppByUnbounded σ M‖ * ‖iteratedFDeriv ℝ i f w‖ * ‖iteratedFDeriv ℝ (m - i) g w‖
        ≤ (m.choose i : ℝ) * 1 * (6 * (1 / 12 : ℝ) + 6) *
            ((Nat.factorial (m - i) : ℝ) *
              (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound a j) * (6 : ℝ) ^ (m - i)) := by
          gcongr
    _ = (m.choose i : ℝ) * (6 * (1 / 12 : ℝ) + 6) * (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound a j) * (6 : ℝ) ^ (m - i) := by
          ring

private def JMinusIBound (m : ℕ) : ℝ :=
  7 * Finset.sum (Finset.range (m + 1)) fun i =>
    (m.choose i : ℝ) * (6 * (1 / 12 : ℝ) + 6) *
      (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1) j) * (6 : ℝ) ^ (m - i)

private theorem JMinusIBound_nonneg (m : ℕ) : 0 ≤ JMinusIBound m := by
  unfold JMinusIBound
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
  have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1) j :=
    Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-1) j
  positivity

private theorem JMinusIO2_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (JMinusIO2 (M := M) hσ₀ hσ₁) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  have heq : JMinusIO2 (M := M) hσ₀ hσ₁ = fun w =>
      smulRadO2 σ M (-(mulSuppByUnbounded σ M (uCylO2 hσ₀ hσ₁ w)
        (oneAddRpowUnbounded (-1) ((o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁) w)))) -
      smulAxO2 M hσ₀ hσ₁ (mulSuppByUnbounded σ M (vCylO2 hσ₀ hσ₁ w)
        (oneAddRpowUnbounded (-1) ((o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁) w))) :=
    funext (JMinusIO2_eq hσ₀ hσ₁)
  rw [heq]
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let uL : WindowPerturbation σ M →L[ℝ] CylinderO2Unbounded σ :=
    (o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁)
  have huL : ‖uL‖ ≤ 6 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg (uCylO2 hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))
  have huMap : MapsTo uL s (Metric.ball 0 1) := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    calc
      ‖uL w'‖ ≤ ‖uL‖ * ‖w'‖ := uL.le_opNorm w'
      _ < 6 * (1 / 12) := by nlinarith [norm_nonneg w']
      _ < 1 := by norm_num
  have hInvHA : AnalyticOnNhd ℝ (fun w => oneAddRpowUnbounded (-1) (uL w)) s :=
    (oneAddRpowUnbounded_analyticOnNhd (-1)).comp (uL.analyticOnNhd s) huMap
  have h1A := analyticOnNhd_bilin (mulSuppByUnbounded σ M)
    ((uCylO2 hσ₀ hσ₁).analyticOnNhd s) hInvHA
  have h2A := analyticOnNhd_bilin (mulSuppByUnbounded σ M)
    ((vCylO2 hσ₀ hσ₁).analyticOnNhd s) hInvHA
  exact (((smulRadO2 σ M).analyticOnNhd _).comp h1A.neg (mapsTo_univ _ _)).sub
    (((smulAxO2 (σ := σ) M hσ₀ hσ₁).analyticOnNhd _).comp h2A (mapsTo_univ _ _))

private theorem norm_iteratedFDeriv_JMinusIO2_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (JMinusIO2 (M := M) hσ₀ hσ₁) w‖ ≤ JMinusIBound m := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let uL : WindowPerturbation σ M →L[ℝ] CylinderO2Unbounded σ :=
    (o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁)
  have huL : ‖uL‖ ≤ 6 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg (uCylO2 hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))
  have huMap : MapsTo uL s (Metric.ball 0 1) := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    calc
      ‖uL w'‖ ≤ ‖uL‖ * ‖w'‖ := uL.le_opNorm w'
      _ < 6 * (1 / 12) := by nlinarith [norm_nonneg w']
      _ < 1 := by norm_num
  have hInvHA : AnalyticOnNhd ℝ (fun w' => oneAddRpowUnbounded (-1) (uL w')) s :=
    (oneAddRpowUnbounded_analyticOnNhd (-1)).comp (uL.analyticOnNhd s) huMap
  let f₁ : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' =>
    mulSuppByUnbounded σ M (uCylO2 hσ₀ hσ₁ w') (oneAddRpowUnbounded (-1) (uL w'))
  let f₂ : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' =>
    mulSuppByUnbounded σ M (vCylO2 hσ₀ hσ₁ w') (oneAddRpowUnbounded (-1) (uL w'))
  have hf₁A : AnalyticOnNhd ℝ f₁ s :=
    analyticOnNhd_bilin (mulSuppByUnbounded σ M) ((uCylO2 hσ₀ hσ₁).analyticOnNhd s) hInvHA
  have hf₂A : AnalyticOnNhd ℝ f₂ s :=
    analyticOnNhd_bilin (mulSuppByUnbounded σ M) ((vCylO2 hσ₀ hσ₁).analyticOnNhd s) hInvHA
  let g₁ : WindowPerturbation σ M → CylinderO2Tensor σ M := fun w' => (-(smulRadO2 σ M)) (f₁ w')
  let g₂ : WindowPerturbation σ M → CylinderO2Tensor σ M := fun w' => (smulAxO2 (σ := σ) M hσ₀ hσ₁) (f₂ w')
  have heq : JMinusIO2 (M := M) hσ₀ hσ₁ = g₁ - g₂ := by
    ext1 w'
    rw [JMinusIO2_eq hσ₀ hσ₁ w']
    simp [g₁, g₂, f₁, f₂, uL]
  have hg₁CD : ContDiffAt ℝ ⊤ g₁ w :=
    (((-(smulRadO2 σ M)).contDiff (n := ⊤)).contDiffAt).comp w (hf₁A w hw).contDiffAt
  have hg₂CD : ContDiffAt ℝ ⊤ g₂ w :=
    (((smulAxO2 (σ := σ) M hσ₀ hσ₁).contDiff (n := ⊤)).contDiffAt).comp w (hf₂A w hw).contDiffAt
  rw [heq]
  have hSub := norm_iteratedFDeriv_sub hg₁CD hg₂CD (m := m) le_top
  refine hSub.trans ?_
  have hb₁ : ‖iteratedFDeriv ℝ m g₁ w‖ ≤ 1 * ‖iteratedFDeriv ℝ m f₁ w‖ := by
    have hL := norm_iteratedFDeriv_clm_comp_le (-(smulRadO2 σ M)) hs (hf₁A.contDiffOn hs.uniqueDiffOn) hw (n := m)
    have hN : ‖-(smulRadO2 σ M)‖ ≤ 1 := by
      rw [norm_neg]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact hL.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg (iteratedFDeriv ℝ m f₁ w)))
  have hb₂ : ‖iteratedFDeriv ℝ m g₂ w‖ ≤ 6 * ‖iteratedFDeriv ℝ m f₂ w‖ := by
    have hL := norm_iteratedFDeriv_clm_comp_le (smulAxO2 (σ := σ) M hσ₀ hσ₁) hs (hf₂A.contDiffOn hs.uniqueDiffOn) hw (n := m)
    have hN : ‖smulAxO2 (σ := σ) M hσ₀ hσ₁‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    exact hL.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg (iteratedFDeriv ℝ m f₂ w)))
  have h1 := norm_iteratedFDeriv_mulSupp_oneAddRpow_le hσ₀ hσ₁ (uCylO2 hσ₀ hσ₁)
    (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (-1) m hw
  have h2 := norm_iteratedFDeriv_mulSupp_oneAddRpow_le hσ₀ hσ₁ (vCylO2 hσ₀ hσ₁)
    (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (-1) m hw
  calc
    ‖iteratedFDeriv ℝ m g₁ w‖ + ‖iteratedFDeriv ℝ m g₂ w‖
        ≤ 1 * ‖iteratedFDeriv ℝ m f₁ w‖ + 6 * ‖iteratedFDeriv ℝ m f₂ w‖ := add_le_add hb₁ hb₂
    _ ≤ 1 * (Finset.sum (Finset.range (m + 1)) fun i =>
          (m.choose i : ℝ) * (6 * (1 / 12 : ℝ) + 6) *
            (Nat.factorial (m - i) : ℝ) *
              (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1) j) * (6 : ℝ) ^ (m - i)) +
        6 * (Finset.sum (Finset.range (m + 1)) fun i =>
          (m.choose i : ℝ) * (6 * (1 / 12 : ℝ) + 6) *
            (Nat.factorial (m - i) : ℝ) *
              (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1) j) * (6 : ℝ) ^ (m - i)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_one) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = JMinusIBound m := by unfold JMinusIBound; ring

private theorem hSqMinusOneO2_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (hSqMinusOneO2 (M := M) hσ₀ hσ₁) univ := by
  have heq : hSqMinusOneO2 (M := M) hσ₀ hσ₁ = fun w =>
      (2 : ℝ) • uCylO2 hσ₀ hσ₁ w + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w) (uCylO2 hσ₀ hσ₁ w) :=
    funext (hSqMinusOneO2_eq hσ₀ hσ₁)
  rw [heq]
  have huA := (uCylO2 (M := M) hσ₀ hσ₁).analyticOnNhd univ
  exact (analyticOnNhd_const.smul huA).add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) huA huA)

private theorem norm_iteratedFDeriv_hSqMinusOneO2_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (hSqMinusOneO2 (M := M) hσ₀ hσ₁) w‖ ≤
      (if m = 0 then (2 : ℝ) * (6 * (1 / 12 : ℝ)) + 36 * (1 / 12 : ℝ) ^ 2
        else if m = 1 then 12 + 72 * (1 / 12 : ℝ)
        else if m = 2 then 72 else 0) := by
  have heq : hSqMinusOneO2 (M := M) hσ₀ hσ₁ = fun w' =>
      (2 : ℝ) • uCylO2 hσ₀ hσ₁ w' + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w') (uCylO2 hσ₀ hσ₁ w') :=
    funext (hSqMinusOneO2_eq hσ₀ hσ₁)
  rw [heq]
  let uL := uCylO2 (M := M) hσ₀ hσ₁
  have huL : ‖uL‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hwlt : ‖w‖ < 1 / 12 := mem_ball_zero_iff.mp hw
  have hLin : ContDiffAt ℝ ⊤ (fun w' => (2 : ℝ) • uL w') w :=
    (((2 : ℝ) • uL).contDiff (n := ⊤)).contDiffAt
  have hQuadA : AnalyticOnNhd ℝ (fun w' => o2ScalarMulCLM σ M (uL w') (uL w')) univ :=
    analyticOnNhd_bilin (o2ScalarMulCLM σ M) (uL.analyticOnNhd univ) (uL.analyticOnNhd univ)
  have hAdd := norm_iteratedFDeriv_add hLin (hQuadA w (mem_univ w)).contDiffAt (m := m) le_top
  refine hAdd.trans ?_
  have hQ := norm_iteratedFDeriv_bilin_le (o2ScalarMulCLM σ M) isOpen_univ (uL.analyticOnNhd univ) (uL.analyticOnNhd univ)
    (mem_univ w) (n := m)
  have hN : ‖o2ScalarMulCLM σ M‖ ≤ 1 := norm_o2ScalarMulCLM_le σ M
  have hu0 : ‖uL w‖ ≤ 6 * (1 / 12 : ℝ) := (uL.le_opNorm w).trans (mul_le_mul huL hwlt.le (norm_nonneg w) (by norm_num))
  rcases m with _ | _ | _ | m'
  · rw [show (0 + 1 : ℕ) = 1 from rfl] at hQ
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero] at hQ
    simp only [↓reduceIte]
    have hL0 : ‖(2 : ℝ) • uL w‖ ≤ 2 * (6 * (1 / 12 : ℝ)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hQ0 : ‖o2ScalarMulCLM σ M (uL w) (uL w)‖ ≤ 36 * (1 / 12 : ℝ) ^ 2 := by
      refine hQ.trans ?_
      calc
        ‖o2ScalarMulCLM σ M‖ * ‖uL w‖ * ‖uL w‖ ≤ 1 * (6 * (1 / 12 : ℝ)) * (6 * (1 / 12 : ℝ)) := by gcongr
        _ = 36 * (1 / 12 : ℝ) ^ 2 := by ring
    simp only [norm_iteratedFDeriv_zero] at hAdd ⊢
    linarith
  · rw [show (0 + 1 : ℕ) = 1 from rfl] at hQ ⊢
    simp only [Nat.one_ne_zero, ↓reduceIte]
    simp only [norm_iteratedFDeriv_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero, uL.fderiv] at hQ
    rw [show (1 - 1 : ℕ) = 0 from rfl, norm_iteratedFDeriv_zero] at hQ
    have hL1 : ‖iteratedFDeriv ℝ 1 (fun w' => (2 : ℝ) • uL w') w‖ ≤ 12 := by
      rw [norm_iteratedFDeriv_one]
      have hf := (((2 : ℝ) • uL).hasFDerivAt (x := w)).fderiv
      have hEqL : (fun w' => (2 : ℝ) • uL w') = ⇑((2 : ℝ) • uL) := rfl
      have h2N : ‖(2 : ℝ) • uL‖ ≤ 2 * ‖uL‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
          simpa only [FunLike.coe_smul, Pi.smul_apply, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc] using
            mul_le_mul_of_nonneg_left (uL.le_opNorm x) (by norm_num : (0 : ℝ) ≤ 2)
      rw [hEqL, hf]
      linarith
    have hQ1 : ‖iteratedFDeriv ℝ 1 (fun w' => o2ScalarMulCLM σ M (uL w') (uL w')) w‖ ≤ 72 * (1 / 12 : ℝ) := by
      rw [norm_iteratedFDeriv_one]
      refine hQ.trans ?_
      calc
        ‖o2ScalarMulCLM σ M‖ * ‖uL w‖ * ‖uL‖ + ‖o2ScalarMulCLM σ M‖ * ‖uL‖ * ‖uL w‖
            ≤ 1 * (6 * (1 / 12 : ℝ)) * 6 + 1 * 6 * (6 * (1 / 12 : ℝ)) := by gcongr
        _ = 72 * (1 / 12 : ℝ) := by ring
    linarith
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hL2 : ‖iteratedFDeriv ℝ 2 (fun w' => (2 : ℝ) • uL w') w‖ = 0 := by
      have hEqL : (fun w' => (2 : ℝ) • uL w') = ⇑((2 : ℝ) • uL) := rfl
      rw [hEqL, norm_clm_iteratedFDeriv_succ_succ ((2 : ℝ) • uL) 0 w]
    rw [hL2, zero_add]
    refine hQ.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hZ0 : ‖iteratedFDeriv ℝ 2 uL w‖ = 0 := norm_clm_iteratedFDeriv_succ_succ uL 0 w
    rw [show (0 + 1 + 1 - 0 : ℕ) = 2 from rfl, show (0 + 1 + 1 - 1 : ℕ) = 1 from rfl,
      show (0 + 1 + 1 - 2 : ℕ) = 0 from rfl,
      show (0 + 1 + 1 : ℕ) = 2 from rfl]
    simp only [hZ0, mul_zero, zero_mul, add_zero, zero_add, norm_iteratedFDeriv_one, uL.fderiv]
    norm_num [Nat.choose]
    calc
      2 * ‖o2ScalarMulCLM σ M‖ * ‖uL‖ * ‖uL‖ ≤ 2 * 1 * 6 * 6 := by gcongr
      _ = 72 := by norm_num
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hL3 : ‖iteratedFDeriv ℝ (m' + 3) (fun w' => (2 : ℝ) • uL w') w‖ = 0 := by
      have hEqL : (fun w' => (2 : ℝ) • uL w') = ⇑((2 : ℝ) • uL) := rfl
      rw [hEqL, norm_clm_iteratedFDeriv_succ_succ ((2 : ℝ) • uL) (m' + 1) w]
    rw [hL3, zero_add]
    refine hQ.trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi2 : i ≤ 1
    · obtain ⟨k, hk⟩ : ∃ k, (m' + 3) - i = k + 2 := ⟨(m' + 3) - i - 2, by omega⟩
      rw [show m' + 1 + 1 + 1 - i = (m' + 3) - i from rfl, hk, norm_clm_iteratedFDeriv_succ_succ uL k w, mul_zero]
    · obtain ⟨k, hk⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      rw [hk, norm_clm_iteratedFDeriv_succ_succ uL k w, mul_zero, zero_mul]

private def K_t1 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M)
    (w : WindowPerturbation σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  K_linJ L (JMinusIO2 hσ₀ hσ₁ w)

private def K_t2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M)
    (w : WindowPerturbation σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  K_linH L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w))

private def K_t3 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M)
    (w : WindowPerturbation σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  K_bilinJJ L (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
    (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)))

private def K_t4 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M)
    (w : WindowPerturbation σ M) : O2Data σ M →L[ℝ] O2Data σ M :=
  K_bilinHJ L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))

private theorem K_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (L : LinearCylinderInverse σ M) :
    K hσ₀ hσ₁ L = ((K_t1 hσ₀ hσ₁ L + K_t2 hσ₀ hσ₁ L) + K_t3 hσ₀ hσ₁ L) + K_t4 hσ₀ hσ₁ L := by
  funext w; rfl

private theorem K_t1_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) :
    AnalyticOnNhd ℝ (K_t1 hσ₀ hσ₁ L) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :=
  ((K_linJ L).analyticOnNhd _).comp (JMinusIO2_analyticOnNhd hσ₀ hσ₁) (mapsTo_univ _ _)

private theorem K_t2_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) :
    AnalyticOnNhd ℝ (K_t2 hσ₀ hσ₁ L) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :=
  ((K_linH L).analyticOnNhd _).comp
    (((toO2ScalarCLM σ M).analyticOnNhd _).comp
      ((hSqMinusOneO2_analyticOnNhd hσ₀ hσ₁).mono (subset_univ _)) (mapsTo_univ _ _))
    (mapsTo_univ _ _)

private theorem K_t3_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) :
    AnalyticOnNhd ℝ (K_t3 hσ₀ hσ₁ L) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hJA : AnalyticOnNhd ℝ (JMinusIO2 (M := M) hσ₀ hσ₁) s := JMinusIO2_analyticOnNhd hσ₀ hσ₁
  have hhA : AnalyticOnNhd ℝ (hSqMinusOneO2 (M := M) hσ₀ hσ₁) s :=
    (hSqMinusOneO2_analyticOnNhd hσ₀ hσ₁).mono (subset_univ _)
  have hhJA : AnalyticOnNhd ℝ (fun w => o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)
      (JMinusIO2 hσ₀ hσ₁ w)) s :=
    analyticOnNhd_bilin (o2ScalarSMulTensorCLM σ M) hhA hJA
  have hJTA : AnalyticOnNhd ℝ (fun w => toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w)) s :=
    ((toO2TensorCLM σ M).analyticOnNhd _).comp hJA (mapsTo_univ _ _)
  have hJTotA : AnalyticOnNhd ℝ (fun w => toO2TensorCLM σ M
      (JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w))) s :=
    ((toO2TensorCLM σ M).analyticOnNhd _).comp (hJA.add hhJA) (mapsTo_univ _ _)
  exact analyticOnNhd_bilin (K_bilinJJ L) hJTA hJTotA

private theorem K_t4_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) :
    AnalyticOnNhd ℝ (K_t4 hσ₀ hσ₁ L) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :=
  analyticOnNhd_bilin (K_bilinHJ L)
    (((toO2ScalarCLM σ M).analyticOnNhd _).comp
      ((hSqMinusOneO2_analyticOnNhd hσ₀ hσ₁).mono (subset_univ _)) (mapsTo_univ _ _))
    (((toO2TensorCLM σ M).analyticOnNhd _).comp (JMinusIO2_analyticOnNhd hσ₀ hσ₁) (mapsTo_univ _ _))

private theorem K_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) :
    AnalyticOnNhd ℝ (K hσ₀ hσ₁ L) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  rw [K_eq]
  exact (((K_t1_analyticOnNhd hσ₀ hσ₁ L).add (K_t2_analyticOnNhd hσ₀ hσ₁ L)).add
    (K_t3_analyticOnNhd hσ₀ hσ₁ L)).add (K_t4_analyticOnNhd hσ₀ hσ₁ L)

private def C_K_const : ℝ :=
  42 * oneAddRpowBound (-1) 0 * 11 + 15 * 3 +
    (42 * oneAddRpowBound (-1) 0) ^ 2 * (1 / 12 : ℝ) * (1 + 15 * (1 / 12 : ℝ)) * 6 +
    15 * (42 * oneAddRpowBound (-1) 0 * (1 / 12 : ℝ)) * 9

private theorem C_K_const_nonneg : 0 ≤ C_K_const := by
  unfold C_K_const
  have h1 := oneAddRpowBound_nonneg (-1) 0
  positivity

private theorem norm_K_le_of_lt {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (_hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) :
    ‖K hσ₀ hσ₁ L w‖ ≤ C_K_const * L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖w‖ := by
  let uL : WindowPerturbation σ M →L[ℝ] CylinderO2Unbounded σ :=
    (o2ScalarToUnbounded σ M).comp (uCylO2 hσ₀ hσ₁)
  have huL_le : ‖uL‖ ≤ 6 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg (uCylO2 hσ₀ hσ₁)) zero_le_one).trans_eq (one_mul 6))
  have hu_norm : ‖uCylO2 hσ₀ hσ₁ w‖ ≤ 6 * ‖w‖ :=
    (uCylO2 hσ₀ hσ₁).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg w))
  have hv_norm : ‖vCylO2 hσ₀ hσ₁ w‖ ≤ 6 * ‖w‖ :=
    (vCylO2 hσ₀ hσ₁).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg w))
  have hu_closed : uL w ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖uL w‖ ≤ ‖uL‖ * ‖w‖ := uL.le_opNorm w
      _ ≤ 6 * (1 / 12) := mul_le_mul huL_le hw.le (norm_nonneg w) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hInvH : ‖oneAddRpowUnbounded (-1) (uL w)‖ ≤ oneAddRpowBound (-1) 0 := by
    simpa only [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_oneAddRpowUnbounded_le (-1) 0 hu_closed
  have hInvH_nn : 0 ≤ oneAddRpowBound (-1) 0 := oneAddRpowBound_nonneg (-1) 0
  have hMulN : ‖mulSuppByUnbounded σ M‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have hJ : ‖JMinusIO2 hσ₀ hσ₁ w‖ ≤ 42 * oneAddRpowBound (-1) 0 * ‖w‖ := by
    rw [JMinusIO2_eq]
    have h1 : ‖smulRadO2 σ M (-(mulSuppByUnbounded σ M (uCylO2 hσ₀ hσ₁ w) (oneAddRpowUnbounded (-1) (uL w))))‖ ≤
        1 * (1 * (6 * ‖w‖) * oneAddRpowBound (-1) 0) := by
      refine ((smulRadO2 σ M).le_opNorm _).trans ?_
      refine mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_ (norm_nonneg _) zero_le_one
      rw [norm_neg]
      exact ((mulSuppByUnbounded σ M).le_opNorm₂ _ _).trans (by gcongr)
    have h2 : ‖smulAxO2 M hσ₀ hσ₁ (mulSuppByUnbounded σ M (vCylO2 hσ₀ hσ₁ w) (oneAddRpowUnbounded (-1) (uL w)))‖ ≤
        6 * (1 * (6 * ‖w‖) * oneAddRpowBound (-1) 0) := by
      refine ((smulAxO2 M hσ₀ hσ₁).le_opNorm _).trans ?_
      refine mul_le_mul (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_ (norm_nonneg _) (by norm_num)
      exact ((mulSuppByUnbounded σ M).le_opNorm₂ _ _).trans (by gcongr)
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hh2 : ‖hSqMinusOneO2 hσ₀ hσ₁ w‖ ≤ 15 * ‖w‖ := by
    rw [hSqMinusOneO2_eq]
    have hQuad : ‖o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w) (uCylO2 hσ₀ hσ₁ w)‖ ≤ 36 * (1 / 12 : ℝ) * ‖w‖ := by
      calc
        _ ≤ ‖o2ScalarMulCLM σ M‖ * ‖uCylO2 hσ₀ hσ₁ w‖ * ‖uCylO2 hσ₀ hσ₁ w‖ :=
              (o2ScalarMulCLM σ M).le_opNorm₂ _ _
        _ ≤ 1 * (6 * (1 / 12 : ℝ)) * (6 * ‖w‖) := by
              gcongr
              · exact norm_o2ScalarMulCLM_le σ M
              · linarith
        _ = 36 * (1 / 12 : ℝ) * ‖w‖ := by ring
    have hLin : ‖(2 : ℝ) • uCylO2 hσ₀ hσ₁ w‖ ≤ 12 * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hL_sum : ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) := by
    have h12 : ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤
        ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖ :=
      (add_le_add (norm_gradOfO2_le L) (norm_pressOfO2_le L)).trans
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (norm_nonneg L.linWallTrace))
          (norm_nonneg L.linAxialWallDefect))
    exact h12.trans L.op_bound
  have hGP_nn : 0 ≤ ‖gradOfO2 L‖ + ‖pressOfO2 L‖ :=
    add_nonneg (norm_nonneg (gradOfO2 L)) (norm_nonneg (pressOfO2 L))
  have hKL3 : ∀ J₁ J₂ : O2Tensor σ M,
      ‖K_bilinJJ L J₁ J₂‖ ≤ 6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J₁‖ * ‖J₂‖ := fun J₁ J₂ => by
    change ‖K_bilinJJ_inner L J₁.toTensor J₂.toTensor‖ ≤ _
    have h1 : ‖J₁.toTensor‖ = ‖J₁‖ := rfl
    have h2 : ‖J₂.toTensor‖ = ‖J₂‖ := rfl
    have hN : ‖K_bilinJJ_inner L J₁.toTensor J₂.toTensor‖ ≤ 6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖ :=
      (norm_K_bilinJJ_inner_le L J₁.toTensor J₂.toTensor).trans_eq (by rw [h1, h2])
    have hGP : ‖gradOfO2 L‖ ≤ ‖gradOfO2 L‖ + ‖pressOfO2 L‖ := le_add_of_nonneg_right (norm_nonneg _)
    exact hN.trans (by gcongr)
  have hKL4 : ∀ (h2 : O2Scalar σ M) (J : O2Tensor σ M),
      ‖K_bilinHJ L h2 J‖ ≤ 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ := fun h2 J => by
    change ‖K_bilinHJ_inner L h2.toScalar J.toTensor‖ ≤ _
    have hh : ‖h2.toScalar‖ = ‖h2‖ := rfl
    have hJ : ‖J.toTensor‖ = ‖J‖ := rfl
    have hB : ‖K_bilinHJ_inner L h2.toScalar J.toTensor‖ ≤ (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ :=
      (norm_K_bilinHJ_inner_le L h2.toScalar J.toTensor).trans_eq (by rw [hh, hJ])
    have hGP : 9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖ ≤ 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
      linarith [norm_nonneg (pressOfO2 L)]
    exact hB.trans (by gcongr)
  have hJ_lt : ‖JMinusIO2 hσ₀ hσ₁ w‖ ≤ 42 * oneAddRpowBound (-1) 0 * (1 / 12 : ℝ) :=
    hJ.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have hh2_lt : ‖hSqMinusOneO2 hσ₀ hσ₁ w‖ ≤ 15 * (1 / 12 : ℝ) :=
    hh2.trans (mul_le_mul_of_nonneg_left hw.le (by norm_num))
  have hSM_norm : ‖o2ScalarSMulTensorCLM σ M‖ ≤ 1 := norm_o2ScalarSMulTensorCLM_le σ M
  have hJtot : ‖JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)‖ ≤
      (1 + 15 * (1 / 12 : ℝ)) * ‖JMinusIO2 hσ₀ hσ₁ w‖ := by
    refine (norm_add_le _ _).trans ?_
    have hSM : ‖o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)‖ ≤
        (15 * (1 / 12 : ℝ)) * ‖JMinusIO2 hσ₀ hσ₁ w‖ := by
      calc
        _ ≤ ‖o2ScalarSMulTensorCLM σ M‖ * ‖hSqMinusOneO2 hσ₀ hσ₁ w‖ * ‖JMinusIO2 hσ₀ hσ₁ w‖ :=
              (o2ScalarSMulTensorCLM σ M).le_opNorm₂ _ _
        _ ≤ 1 * (15 * (1 / 12 : ℝ)) * ‖JMinusIO2 hσ₀ hσ₁ w‖ := by gcongr
        _ = (15 * (1 / 12 : ℝ)) * ‖JMinusIO2 hσ₀ hσ₁ w‖ := by ring
    linarith
  have hT1 : ‖K_linJ L (JMinusIO2 hσ₀ hσ₁ w)‖ ≤
      42 * oneAddRpowBound (-1) 0 * 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖w‖ :=
    ((norm_K_linJ_inner_le L _).trans (mul_le_mul_of_nonneg_left hJ (by positivity))).trans_eq (by ring)
  have hT2 : ‖K_linH L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w))‖ ≤
      15 * 3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖w‖ := by
    have hK2 : ‖K_linH L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w))‖ ≤
        3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖hSqMinusOneO2 hσ₀ hσ₁ w‖ := by
      change ‖K_linH_inner L (hSqMinusOneO2 hσ₀ hσ₁ w)‖ ≤ _
      have hGP : 3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤ 3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
        linarith [norm_nonneg (pressOfO2 L)]
      exact (norm_K_linH_inner_le L _).trans (mul_le_mul_of_nonneg_right hGP (norm_nonneg _))
    exact (hK2.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))).trans_eq (by ring)
  have hT3 : ‖K_bilinJJ L (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
      (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w +
        o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)))‖ ≤
      (42 * oneAddRpowBound (-1) 0) ^ 2 * (1 / 12 : ℝ) * (1 + 15 * (1 / 12 : ℝ)) * 6 *
        (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖w‖ := by
    have hK3 := hKL3 (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
      (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w +
        o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)))
    have h1 : ‖toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w)‖ ≤ 42 * oneAddRpowBound (-1) 0 * ‖w‖ := hJ
    have h2 : ‖toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w +
        o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w))‖ ≤
        (1 + 15 * (1 / 12 : ℝ)) * (42 * oneAddRpowBound (-1) 0 * (1 / 12 : ℝ)) :=
      hJtot.trans (mul_le_mul_of_nonneg_left hJ_lt (by norm_num))
    have h1_nn : 0 ≤ 42 * oneAddRpowBound (-1) 0 * ‖w‖ := by positivity
    have hGP_nn' : 0 ≤ 6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by positivity
    have hM1 := mul_le_mul_of_nonneg_left h1 hGP_nn'
    have hM2 := mul_le_mul hM1 h2 (norm_nonneg _) (mul_nonneg hGP_nn' h1_nn)
    exact (hK3.trans hM2).trans_eq (by ring)
  have hT4 : ‖K_bilinHJ L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))‖ ≤
      15 * (42 * oneAddRpowBound (-1) 0 * (1 / 12 : ℝ)) * 9 *
        (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖w‖ := by
    have hK4 := hKL4 (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
    have h1 : ‖toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)‖ ≤ 15 * ‖w‖ := hh2
    have h2 : ‖toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w)‖ ≤ 42 * oneAddRpowBound (-1) 0 * (1 / 12 : ℝ) := hJ_lt
    have hGP_nn' : 0 ≤ 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by positivity
    have hM1 := mul_le_mul_of_nonneg_left h1 hGP_nn'
    have hM2 := mul_le_mul hM1 h2 (norm_nonneg _) (mul_nonneg hGP_nn' (by positivity))
    exact (hK4.trans hM2).trans_eq (by ring)
  unfold K
  calc
    ‖K_linJ L (JMinusIO2 hσ₀ hσ₁ w) + K_linH L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) +
        K_bilinJJ L (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
          (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w +
            o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w))) +
        K_bilinHJ L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))‖
        ≤ ‖K_linJ L (JMinusIO2 hσ₀ hσ₁ w)‖ + ‖K_linH L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w))‖ +
            ‖K_bilinJJ L (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))
              (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w +
                o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)))‖ +
            ‖K_bilinHJ L (toO2ScalarCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w)) (toO2TensorCLM σ M (JMinusIO2 hσ₀ hσ₁ w))‖ := by
          exact (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ C_K_const * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖w‖ := by
          unfold C_K_const
          linarith
    _ ≤ C_K_const * (L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖w‖ := by
          have hCk := C_K_const_nonneg
          gcongr
    _ = C_K_const * L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖w‖ := by ring

private def hSqBound (m : ℕ) : ℝ :=
  if m = 0 then (2 : ℝ) * (6 * (1 / 12 : ℝ)) + 36 * (1 / 12 : ℝ) ^ 2
    else if m = 1 then 12 + 72 * (1 / 12 : ℝ)
    else if m = 2 then 72 else 0

private theorem hSqBound_nonneg (m : ℕ) : 0 ≤ hSqBound m := by
  unfold hSqBound
  split_ifs <;> norm_num

private def KDerivBound (m : ℕ) : ℝ :=
  11 * JMinusIBound m + 3 * hSqBound m +
    6 * Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * JMinusIBound i *
        (JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
          ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j))) +
    9 * Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * hSqBound i * JMinusIBound (m - i)

private theorem KDerivBound_nonneg (m : ℕ) : 0 ≤ KDerivBound m := by
  unfold KDerivBound
  have h1 := JMinusIBound_nonneg m
  have h2 := hSqBound_nonneg m
  have h3 : 0 ≤ Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * JMinusIBound i *
        (JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
          ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j))) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hi := JMinusIBound_nonneg i
    have hni := JMinusIBound_nonneg (m - i)
    have hs : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j =>
        ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hSqBound_nonneg j)) (JMinusIBound_nonneg _)
    positivity
  have h4 : 0 ≤ Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * hSqBound i * JMinusIBound (m - i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hSqBound_nonneg i)) (JMinusIBound_nonneg _)
  linarith

private theorem norm_K_t3_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) (m : ℕ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (K_t3 hσ₀ hσ₁ L) w‖ ≤
      6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * JMinusIBound i *
          (JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
            ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let J : WindowPerturbation σ M → CylinderO2Tensor σ M := JMinusIO2 hσ₀ hσ₁
  let h2 : WindowPerturbation σ M → CylinderO2Scalar σ M := hSqMinusOneO2 hσ₀ hσ₁
  have hJA : AnalyticOnNhd ℝ J s := JMinusIO2_analyticOnNhd hσ₀ hσ₁
  have hhA : AnalyticOnNhd ℝ h2 s := (hSqMinusOneO2_analyticOnNhd hσ₀ hσ₁).mono (subset_univ _)
  let hJ : WindowPerturbation σ M → CylinderO2Tensor σ M := fun w' =>
    o2ScalarSMulTensorCLM σ M (h2 w') (J w')
  have hhJA : AnalyticOnNhd ℝ hJ s := analyticOnNhd_bilin (o2ScalarSMulTensorCLM σ M) hhA hJA
  let JT : WindowPerturbation σ M → O2Tensor σ M := fun w' => toO2TensorCLM σ M (J w')
  let JTot : WindowPerturbation σ M → O2Tensor σ M := fun w' => toO2TensorCLM σ M (J w' + hJ w')
  have hJTA : AnalyticOnNhd ℝ JT s := ((toO2TensorCLM σ M).analyticOnNhd _).comp hJA (mapsTo_univ _ _)
  have hJTotA : AnalyticOnNhd ℝ JTot s :=
    ((toO2TensorCLM σ M).analyticOnNhd _).comp (hJA.add hhJA) (mapsTo_univ _ _)
  have hKL3 : ∀ J₁ J₂ : O2Tensor σ M,
      ‖K_bilinJJ L J₁ J₂‖ ≤ 6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J₁‖ * ‖J₂‖ := fun J₁ J₂ => by
    change ‖K_bilinJJ_inner L J₁.toTensor J₂.toTensor‖ ≤ _
    have h1 : ‖J₁.toTensor‖ = ‖J₁‖ := rfl
    have h2 : ‖J₂.toTensor‖ = ‖J₂‖ := rfl
    have hN : ‖K_bilinJJ_inner L J₁.toTensor J₂.toTensor‖ ≤ 6 * ‖gradOfO2 L‖ * ‖J₁‖ * ‖J₂‖ :=
      (norm_K_bilinJJ_inner_le L J₁.toTensor J₂.toTensor).trans_eq (by rw [h1, h2])
    have hGP : ‖gradOfO2 L‖ ≤ ‖gradOfO2 L‖ + ‖pressOfO2 L‖ := le_add_of_nonneg_right (norm_nonneg _)
    exact hN.trans (by gcongr)
  have hbhJ (k : ℕ) : ‖iteratedFDeriv ℝ k hJ w‖ ≤
      Finset.sum (Finset.range (k + 1)) fun j =>
        (k.choose j : ℝ) * hSqBound j * JMinusIBound (k - j) := by
    have hB := norm_iteratedFDeriv_bilin_of_bound_le (o2ScalarSMulTensorCLM σ M) zero_le_one
      (fun c T => (norm_cylSMul_apply_le c.val.val T.val.val).trans_eq (by
        change ‖c‖ * ‖T‖ = 1 * ‖c‖ * ‖T‖; ring))
      hs hhA hJA hw (n := k)
    refine hB.trans (Finset.sum_le_sum fun j _ => ?_)
    have hHj : ‖iteratedFDeriv ℝ j h2 w‖ ≤ hSqBound j :=
      norm_iteratedFDeriv_hSqMinusOneO2_le hσ₀ hσ₁ j hw
    have hJkj := norm_iteratedFDeriv_JMinusIO2_le hσ₀ hσ₁ (k - j) hw
    have hSnn := hSqBound_nonneg j
    have hJnn := JMinusIBound_nonneg (k - j)
    calc
      (k.choose j : ℝ) * 1 * ‖iteratedFDeriv ℝ j h2 w‖ * ‖iteratedFDeriv ℝ (k - j) J w‖
          ≤ (k.choose j : ℝ) * 1 * hSqBound j * JMinusIBound (k - j) := by gcongr
      _ = (k.choose j : ℝ) * hSqBound j * JMinusIBound (k - j) := by ring
  have hB := norm_iteratedFDeriv_bilin_of_bound_le (K_bilinJJ L)
    (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg (gradOfO2 L)) (norm_nonneg (pressOfO2 L))))
    hKL3 hs hJTA hJTotA hw (n := m)
  refine hB.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hJi : ‖iteratedFDeriv ℝ i JT w‖ ≤ JMinusIBound i := by
    have hC := norm_iteratedFDeriv_clm_comp_of_le (toO2TensorCLM σ M) zero_le_one
      (fun v => by rw [one_mul, toO2TensorCLM_norm_eq]) hs (hJA.contDiffOn hs.uniqueDiffOn) hw (n := i)
    rw [one_mul] at hC
    exact hC.trans (norm_iteratedFDeriv_JMinusIO2_le hσ₀ hσ₁ i hw)
  have hSum : ‖iteratedFDeriv ℝ (m - i) JTot w‖ ≤
      JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
        ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j) := by
    have hC := norm_iteratedFDeriv_clm_comp_of_le (toO2TensorCLM σ M) zero_le_one
      (fun v => by rw [one_mul, toO2TensorCLM_norm_eq]) hs ((hJA.add hhJA).contDiffOn hs.uniqueDiffOn) hw (n := m - i)
    have hAdd := norm_iteratedFDeriv_add (hJA w hw).contDiffAt (hhJA w hw).contDiffAt (m := m - i) le_top
    have hS := hAdd.trans (add_le_add (norm_iteratedFDeriv_JMinusIO2_le hσ₀ hσ₁ (m - i) hw) (hbhJ (m - i)))
    rw [one_mul] at hC
    exact hC.trans hS
  have hJnn := JMinusIBound_nonneg i
  have hSnn : 0 ≤ JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
      ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j) :=
    add_nonneg (JMinusIBound_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hSqBound_nonneg j)) (JMinusIBound_nonneg _))
  calc
    (m.choose i : ℝ) * (6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * ‖iteratedFDeriv ℝ i JT w‖ *
        ‖iteratedFDeriv ℝ (m - i) JTot w‖
        ≤ (m.choose i : ℝ) * (6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * JMinusIBound i *
            (JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
              ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j)) := by gcongr
    _ = 6 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ((m.choose i : ℝ) * JMinusIBound i *
          (JMinusIBound (m - i) + Finset.sum (Finset.range (m - i + 1)) fun j =>
            ((m - i).choose j : ℝ) * hSqBound j * JMinusIBound (m - i - j))) := by ring

private theorem norm_iteratedFDeriv_K_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) (m : ℕ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (K hσ₀ hσ₁ L) w‖ ≤ KDerivBound m * L.C * (1 + M) ^ (3 / 2 : ℝ) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let J : WindowPerturbation σ M → CylinderO2Tensor σ M := JMinusIO2 hσ₀ hσ₁
  let h2 : WindowPerturbation σ M → CylinderO2Scalar σ M := hSqMinusOneO2 hσ₀ hσ₁
  have hJA : AnalyticOnNhd ℝ J s := JMinusIO2_analyticOnNhd hσ₀ hσ₁
  have hhA : AnalyticOnNhd ℝ h2 s := (hSqMinusOneO2_analyticOnNhd hσ₀ hσ₁).mono (subset_univ _)
  have ht1A := K_t1_analyticOnNhd hσ₀ hσ₁ L
  have ht2A := K_t2_analyticOnNhd hσ₀ hσ₁ L
  have ht3A := K_t3_analyticOnNhd hσ₀ hσ₁ L
  have ht4A := K_t4_analyticOnNhd hσ₀ hσ₁ L
  have hL_sum : ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) := by
    have h12 : ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤
        ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖ :=
      (add_le_add (norm_gradOfO2_le L) (norm_pressOfO2_le L)).trans
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (norm_nonneg L.linWallTrace))
          (norm_nonneg L.linAxialWallDefect))
    exact h12.trans L.op_bound
  let JT : WindowPerturbation σ M → O2Tensor σ M := fun w' => toO2TensorCLM σ M (J w')
  let HS : WindowPerturbation σ M → O2Scalar σ M := fun w' => toO2ScalarCLM σ M (h2 w')
  have hJTA : AnalyticOnNhd ℝ JT s := ((toO2TensorCLM σ M).analyticOnNhd _).comp hJA (mapsTo_univ _ _)
  have hHSA : AnalyticOnNhd ℝ HS s := ((toO2ScalarCLM σ M).analyticOnNhd _).comp hhA (mapsTo_univ _ _)
  have hKL1 : ∀ J' : CylinderO2Tensor σ M,
      ‖K_linJ L J'‖ ≤ 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖J'‖ := fun J' =>
    (norm_K_linJ_inner_le L J').trans_eq (by ring)
  have hKL2 : ∀ h2' : O2Scalar σ M,
      ‖K_linH L h2'‖ ≤ 3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2'‖ := fun h2' => by
    change ‖K_linH_inner L h2'.toScalar‖ ≤ _
    have hh : ‖h2'.toScalar‖ = ‖h2'‖ := rfl
    have hGP : 3 * ‖gradOfO2 L‖ + ‖pressOfO2 L‖ ≤ 3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
      linarith [norm_nonneg (pressOfO2 L)]
    exact ((norm_K_linH_inner_le L h2'.toScalar).trans_eq (by rw [hh])).trans (by gcongr)
  have hKL4 : ∀ (h2 : O2Scalar σ M) (J : O2Tensor σ M),
      ‖K_bilinHJ L h2 J‖ ≤ 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ := fun h2 J => by
    change ‖K_bilinHJ_inner L h2.toScalar J.toTensor‖ ≤ _
    have hh : ‖h2.toScalar‖ = ‖h2‖ := rfl
    have hJ : ‖J.toTensor‖ = ‖J‖ := rfl
    have hB : ‖K_bilinHJ_inner L h2.toScalar J.toTensor‖ ≤ (9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖) * ‖h2‖ * ‖J‖ :=
      (norm_K_bilinHJ_inner_le L h2.toScalar J.toTensor).trans_eq (by rw [hh, hJ])
    have hGP : 9 * ‖gradOfO2 L‖ + 2 * ‖pressOfO2 L‖ ≤ 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
      linarith [norm_nonneg (pressOfO2 L)]
    exact hB.trans (by gcongr)
  have hb1 : ‖iteratedFDeriv ℝ m (K_t1 hσ₀ hσ₁ L) w‖ ≤ 11 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * JMinusIBound m := by
    have hC := norm_iteratedFDeriv_clm_comp_of_le (K_linJ L) (by positivity) hKL1
      hs (hJA.contDiffOn hs.uniqueDiffOn) hw (n := m)
    have hJm := norm_iteratedFDeriv_JMinusIO2_le hσ₀ hσ₁ m hw
    exact hC.trans (mul_le_mul_of_nonneg_left hJm (by positivity))
  have hb2 : ‖iteratedFDeriv ℝ m (K_t2 hσ₀ hσ₁ L) w‖ ≤ 3 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * hSqBound m := by
    have hC := norm_iteratedFDeriv_clm_comp_of_le (K_linH L) (by positivity) hKL2
      hs (hHSA.contDiffOn hs.uniqueDiffOn) hw (n := m)
    have hCS := norm_iteratedFDeriv_clm_comp_of_le (toO2ScalarCLM σ M) zero_le_one
      (fun v => by rw [one_mul, toO2ScalarCLM_norm_eq]) hs (hhA.contDiffOn hs.uniqueDiffOn) hw (n := m)
    rw [one_mul] at hCS
    have hHm := hCS.trans (norm_iteratedFDeriv_hSqMinusOneO2_le hσ₀ hσ₁ m hw)
    exact hC.trans (mul_le_mul_of_nonneg_left hHm (by positivity))
  have hb3 := norm_K_t3_le hσ₀ hσ₁ L m hw
  have hb4 : ‖iteratedFDeriv ℝ m (K_t4 hσ₀ hσ₁ L) w‖ ≤
      9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) * Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * hSqBound i * JMinusIBound (m - i) := by
    have hB := norm_iteratedFDeriv_bilin_of_bound_le (K_bilinHJ L)
      (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg (gradOfO2 L)) (norm_nonneg (pressOfO2 L))))
      hKL4 hs hHSA hJTA hw (n := m)
    refine hB.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hHi : ‖iteratedFDeriv ℝ i HS w‖ ≤ hSqBound i := by
      have hC := norm_iteratedFDeriv_clm_comp_of_le (toO2ScalarCLM σ M) zero_le_one
        (fun v => by rw [one_mul, toO2ScalarCLM_norm_eq]) hs (hhA.contDiffOn hs.uniqueDiffOn) hw (n := i)
      rw [one_mul] at hC
      exact hC.trans (norm_iteratedFDeriv_hSqMinusOneO2_le hσ₀ hσ₁ i hw)
    have hJmi : ‖iteratedFDeriv ℝ (m - i) JT w‖ ≤ JMinusIBound (m - i) := by
      have hC := norm_iteratedFDeriv_clm_comp_of_le (toO2TensorCLM σ M) zero_le_one
        (fun v => by rw [one_mul, toO2TensorCLM_norm_eq]) hs (hJA.contDiffOn hs.uniqueDiffOn) hw (n := m - i)
      rw [one_mul] at hC
      exact hC.trans (norm_iteratedFDeriv_JMinusIO2_le hσ₀ hσ₁ (m - i) hw)
    have hSnn := hSqBound_nonneg i
    have hJnn := JMinusIBound_nonneg (m - i)
    calc
      (m.choose i : ℝ) * (9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * ‖iteratedFDeriv ℝ i HS w‖ *
          ‖iteratedFDeriv ℝ (m - i) JT w‖
          ≤ (m.choose i : ℝ) * (9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖)) * hSqBound i *
              JMinusIBound (m - i) := by gcongr
      _ = 9 * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) *
            ((m.choose i : ℝ) * hSqBound i * JMinusIBound (m - i)) := by ring
  rw [K_eq]
  have hA12 := norm_iteratedFDeriv_add (ht1A w hw).contDiffAt (ht2A w hw).contDiffAt (m := m) le_top
  have hA123 := norm_iteratedFDeriv_add ((ht1A.add ht2A) w hw).contDiffAt (ht3A w hw).contDiffAt (m := m) le_top
  have hA1234 := norm_iteratedFDeriv_add (((ht1A.add ht2A).add ht3A) w hw).contDiffAt (ht4A w hw).contDiffAt (m := m) le_top
  calc
    ‖iteratedFDeriv ℝ m (((K_t1 hσ₀ hσ₁ L + K_t2 hσ₀ hσ₁ L) + K_t3 hσ₀ hσ₁ L) + K_t4 hσ₀ hσ₁ L) w‖
        ≤ ‖iteratedFDeriv ℝ m (K_t1 hσ₀ hσ₁ L + K_t2 hσ₀ hσ₁ L) w‖ +
            ‖iteratedFDeriv ℝ m (K_t3 hσ₀ hσ₁ L) w‖ + ‖iteratedFDeriv ℝ m (K_t4 hσ₀ hσ₁ L) w‖ := by linarith
    _ ≤ ‖iteratedFDeriv ℝ m (K_t1 hσ₀ hσ₁ L) w‖ + ‖iteratedFDeriv ℝ m (K_t2 hσ₀ hσ₁ L) w‖ +
          ‖iteratedFDeriv ℝ m (K_t3 hσ₀ hσ₁ L) w‖ + ‖iteratedFDeriv ℝ m (K_t4 hσ₀ hσ₁ L) w‖ := by linarith
    _ ≤ KDerivBound m * (‖gradOfO2 L‖ + ‖pressOfO2 L‖) := by
          unfold KDerivBound
          linarith
    _ ≤ KDerivBound m * (L.C * (1 + M) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_sum (KDerivBound_nonneg m)
    _ = KDerivBound m * L.C * (1 + M) ^ (3 / 2 : ℝ) := by ring

/-! ### Shifted binomial series and boundary load `Load(w)` -/

private noncomputable def shiftedBinomialSeries (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    (a : ℝ) : FormalMultilinearSeries ℝ A A :=
  fun n => Ring.choose a (n + 1) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A

private theorem norm_shiftedBinomialSeries_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] (a : ℝ) (n : ℕ) :
    ‖shiftedBinomialSeries A a n‖ ≤ |Ring.choose a (n + 1)| := by
  rw [shiftedBinomialSeries, norm_smul, Real.norm_eq_abs]
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A‖ ≤ 1 := by
    have hle := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℝ) (n := n) (A := A)
    simp only [norm_one, max_self] at hle
    exact hle
  exact mul_le_of_le_one_right (abs_nonneg _) hmk

private theorem one_le_radius_shiftedBinomialSeries {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [NormOneClass A] (a : ℝ) :
    1 ≤ (shiftedBinomialSeries A a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  let r' : ℝ≥0 := ⟨((r : ℝ) + 1) / 2, by positivity⟩
  have hr'0 : (0 : ℝ) < r' := by change 0 < ((r : ℝ) + 1) / 2; linarith [r.coe_nonneg]
  have hr'1 : (r' : ℝ) < 1 := by change ((r : ℝ) + 1) / 2 < 1; linarith
  have hlt : r < r' := by
    rw [← NNReal.coe_lt_coe]
    change (r : ℝ) < ((r : ℝ) + 1) / 2
    linarith
  have hSummR : Summable fun n : ℕ => |Ring.choose a (n + 1)| * (r' : ℝ) ^ n := by
    have hFull := (summable_abs_ringChoose_mul_pow a hr'0.le hr'1).comp_injective Nat.succ_injective
    have hEq : (fun n : ℕ => |Ring.choose a (n + 1)| * (r' : ℝ) ^ n) =
        fun n : ℕ => (r' : ℝ)⁻¹ * (|Ring.choose a (n + 1)| * (r' : ℝ) ^ (n + 1)) := by
      ext n
      rw [pow_succ']
      field_simp [hr'0.ne']
    rw [hEq]
    exact hFull.mul_left _
  have hSummNN : Summable fun n : ℕ => ‖shiftedBinomialSeries A a n‖₊ * r' ^ n := by
    rw [← NNReal.summable_coe]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hSummR
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right (norm_shiftedBinomialSeries_le a n) (by positivity)
  have hRad : (r' : ℝ≥0∞) ≤ (shiftedBinomialSeries A a).radius :=
    (shiftedBinomialSeries A a).le_radius_of_summable_nnnorm hSummNN
  exact ((ENNReal.coe_lt_coe.mpr hlt).trans_le hRad).le

private noncomputable def oneAddRpowSubOneUnbounded {σ : ℝ} (a : ℝ) (u : CylinderO2Unbounded σ) :
    CylinderO2Unbounded σ :=
  (shiftedBinomialSeries (CylinderO2Unbounded σ) a).sum u

private theorem oneAddRpowSubOneUnbounded_analyticOnNhd {σ : ℝ} (a : ℝ) :
    AnalyticOnNhd ℝ (oneAddRpowSubOneUnbounded (σ := σ) a) (Metric.ball 0 1) := by
  intro u hu
  have hFP : HasFPowerSeriesOnBall (oneAddRpowSubOneUnbounded (σ := σ) a)
      (shiftedBinomialSeries (CylinderO2Unbounded σ) a) 0 1 :=
    { r_le := one_le_radius_shiftedBinomialSeries a
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        rw [zero_add]
        exact (shiftedBinomialSeries (CylinderO2Unbounded σ) a).hasSum
          ((Metric.mem_eball.mp hy).trans_le (one_le_radius_shiftedBinomialSeries a)) }
  exact hFP.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    simpa [Metric.mem_ball, dist_zero_right] using hu)

private def oneAddRpowSubOneBound (a : ℝ) (m : ℕ) : ℝ :=
  majorantSeriesBound (shiftedBinomialSeries ℝ a) m

private theorem oneAddRpowSubOneBound_nonneg (a : ℝ) (m : ℕ) : 0 ≤ oneAddRpowSubOneBound a m :=
  majorantSeriesBound_nonneg _ m

private theorem norm_iteratedFDeriv_oneAddRpowSubOneUnbounded_le {σ : ℝ} (a : ℝ) (m : ℕ)
    {u : CylinderO2Unbounded σ} (hu : u ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2)) :
    ‖iteratedFDeriv ℝ m (oneAddRpowSubOneUnbounded (σ := σ) a) u‖ ≤ oneAddRpowSubOneBound a m := by
  have hFP : HasFPowerSeriesOnBall (oneAddRpowSubOneUnbounded (σ := σ) a)
      (shiftedBinomialSeries (CylinderO2Unbounded σ) a) 0 1 :=
    { r_le := one_le_radius_shiftedBinomialSeries a
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        rw [zero_add]
        exact (shiftedBinomialSeries (CylinderO2Unbounded σ) a).hasSum
          ((Metric.mem_eball.mp hy).trans_le (one_le_radius_shiftedBinomialSeries a)) }
  exact norm_iteratedFDeriv_le_majorantSeriesBound hFP (shiftedBinomialSeries ℝ a)
    (one_le_radius_shiftedBinomialSeries a) (fun n => by
      have h := norm_shiftedBinomialSeries_le (A := CylinderO2Unbounded σ) a n
      have hq : |Ring.choose a (n + 1)| ≤ ‖shiftedBinomialSeries ℝ a n‖ := by
        have h1 := (shiftedBinomialSeries ℝ a n).le_opNorm (fun _ => (1 : ℝ))
        change ‖(Ring.choose a (n + 1) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ)
            (fun _ => (1 : ℝ))‖ ≤ ‖shiftedBinomialSeries ℝ a n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ at h1
        simpa [smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
          List.ofFn_const, List.prod_replicate] using h1
      exact h.trans hq) m u hu

private theorem mul_oneAddRpowSubOneUnbounded_eq {σ : ℝ} (a : ℝ) {u : CylinderO2Unbounded σ}
    (hu : ‖u‖ < 1) :
    u * oneAddRpowSubOneUnbounded a u = oneAddRpowUnbounded a u - 1 := by
  have hu_e : edist u 0 < 1 := by
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hu
  have hHas1 : HasSum (fun n : ℕ => algebraBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u))
      (oneAddRpowUnbounded a u) :=
    (algebraBinomialSeries (CylinderO2Unbounded σ) a).hasSum
      (Metric.mem_eball.mpr (hu_e.trans_le (one_le_radius_algebraBinomialSeries a)))
  have hHas2 : HasSum (fun n : ℕ => shiftedBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u))
      (oneAddRpowSubOneUnbounded a u) :=
    (shiftedBinomialSeries (CylinderO2Unbounded σ) a).hasSum
      (Metric.mem_eball.mpr (hu_e.trans_le (one_le_radius_shiftedBinomialSeries a)))
  have hZero : algebraBinomialSeries (CylinderO2Unbounded σ) a 0 (fun _ => u) = 1 := by
    rw [algebraBinomialSeries]
    simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate, Ring.choose_zero_right, pow_zero, one_smul]
  have hShift : HasSum (fun n : ℕ => algebraBinomialSeries (CylinderO2Unbounded σ) a (n + 1) (fun _ => u))
      (oneAddRpowUnbounded a u - 1) := by
    simpa only [Finset.sum_range_one, hZero] using (hasSum_nat_add_iff' 1).mpr hHas1
  have hTerm : ∀ n : ℕ,
      u * shiftedBinomialSeries (CylinderO2Unbounded σ) a n (fun _ => u) =
        algebraBinomialSeries (CylinderO2Unbounded σ) a (n + 1) (fun _ => u) := fun n => by
    rw [shiftedBinomialSeries, algebraBinomialSeries]
    simp only [smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate]
    rw [mul_smul_comm, pow_succ']
  have hMul : HasSum (fun n : ℕ => algebraBinomialSeries (CylinderO2Unbounded σ) a (n + 1) (fun _ => u))
      (u * oneAddRpowSubOneUnbounded a u) := by
    simpa only [hTerm] using hHas2.mul_left u
  exact hMul.unique hShift

private noncomputable def w2CylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ⟨w2Cyl hσ₀ w, ⟨fun φ x => by simp [rotateCartesian], fun x => by simp⟩⟩
      map_add' := fun w₁ w₂ => Subtype.ext (Subtype.ext (by ext x; simp [map_add]))
      map_smul' := fun r w => Subtype.ext (Subtype.ext (by ext x; simp [map_smul])) }
    4 (fun w => by
      change ‖(w2Cyl hσ₀ w).val‖ ≤ 4 * ‖w‖
      exact ((suppValCLM σ M).comp (w2Cyl hσ₀)).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
          ((mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
            (norm_w2Cyl_le hσ₀) (norm_nonneg (w2Cyl hσ₀)) zero_le_one).trans_eq (one_mul 4))) (norm_nonneg w)))

private def o2ScalarToSupp0 {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    CylinderO2Scalar σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  (cylToSupp0 hσ₀).comp (LinearMap.mkContinuous
    ({ toFun := fun c : CylinderO2Scalar σ M => c.val
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : CylinderO2Scalar σ M →ₗ[ℝ] CylinderSupportedHolder σ M ℝ)
    1 (fun c => by rw [one_mul]; rfl))

private def o2ScalarToSupp0O2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) :
    O2Scalar σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
  LinearMap.mkContinuous
    { toFun := fun c => o2ScalarToSupp0 hσ₀ c.toScalar
      map_add' := fun c₁ c₂ => (o2ScalarToSupp0 hσ₀).map_add c₁.toScalar c₂.toScalar
      map_smul' := fun r c => (o2ScalarToSupp0 hσ₀).map_smul r c.toScalar }
    2 (fun c => by
      change ‖cylToSupp0 hσ₀ c.toScalar.val‖ ≤ 2 * ‖c.toScalar‖
      exact (cylToSupp0 hσ₀).le_opNorm c.toScalar.val |>.trans
        (mul_le_mul_of_nonneg_right (norm_cylToSupp0_le hσ₀) (norm_nonneg _)))

private theorem norm_o2ScalarToSupp0O2_apply_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (c : O2Scalar σ M) :
    ‖o2ScalarToSupp0O2 (M := M) hσ₀ c‖ ≤ 2 * ‖c‖ := by
  change ‖cylToSupp0 hσ₀ c.toScalar.val‖ ≤ 2 * ‖c.toScalar‖
  exact (cylToSupp0 hσ₀).le_opNorm c.toScalar.val |>.trans
    (mul_le_mul_of_nonneg_right (norm_cylToSupp0_le hσ₀) (norm_nonneg _))

private noncomputable def radLoadCylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  let u := uCylO2 hσ₀ hσ₁ w
  let v := vCylO2 hσ₀ hσ₁ w
  let w2 := w2CylO2 hσ₀ w
  let v2 := o2ScalarMulCLM σ M v v
  let v2U := o2ScalarToUnbounded σ M v2
  let invNSub := oneAddRpowSubOneUnbounded (-1 / 2) v2U
  let invN3 := oneAddRpowUnbounded (-3 / 2) v2U
  u - mulSuppByUnbounded σ M v2 invNSub +
    mulSuppByUnbounded σ M (w2 + o2ScalarMulCLM σ M u w2) invN3

private noncomputable def axLoadCylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  let u := uCylO2 hσ₀ hσ₁ w
  let v := vCylO2 hσ₀ hσ₁ w
  let w2 := w2CylO2 hσ₀ w
  let v2U := o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M v v)
  let invN := oneAddRpowUnbounded (-1 / 2) v2U
  let invN3 := oneAddRpowUnbounded (-3 / 2) v2U
  let uw2v := o2ScalarMulCLM σ M v w2 + o2ScalarMulCLM σ M u (o2ScalarMulCLM σ M v w2)
  mulSuppByUnbounded σ M v invN - mulSuppByUnbounded σ M uw2v invN3 +
    (3 * e - 1) • (v + o2ScalarMulCLM σ M u v)

private theorem radLoadCylO2_eq_of_lt {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) (z : ℝ) :
    (cylToSupp0 hσ₀ (radLoadCylO2 hσ₀ hσ₁ w).val).onReal z =
      (1 + w.onReal z) * (1 - Prop01GraphBoundary.graphCurvature (fun t => 1 + w.onReal t) z) := by
  have hv2_lt : ‖o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))‖ < 1 := by
    change ‖vSqCyl hσ₀ hσ₁ w‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw).trans (by norm_num)
  have h1 : (mulSuppByUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))
      (oneAddRpowSubOneUnbounded (-1 / 2)
        (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))))).val.val
        ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      (oneAddRpow (-1 / 2) (vSqCyl hσ₀ hσ₁ w) ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ - 1) := by
    have hEq := mul_oneAddRpowSubOneUnbounded_eq (-1 / 2) hv2_lt
    have hEqVal := congrArg (fun u : CylinderO2Unbounded σ => u.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩) hEq
    change ((o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val *
        (oneAddRpowSubOneUnbounded (-1 / 2)
          (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val)
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      ((oneAddRpowUnbounded (-1 / 2)
          (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val - 1)
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ at hEqVal
    have hvSq_eq : (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val =
        vSqCyl hσ₀ hσ₁ w := by ext x; rfl
    conv_rhs at hEqVal => rw [oneAddRpowUnbounded_val, hvSq_eq]
    rw [mulSuppByUnbounded_apply]
    exact hEqVal
  have hInvN : oneAddRpow (-1 / 2) (vSqCyl hσ₀ hσ₁ w) ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      (Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z)⁻¹ := by
    have hv2_lt' : ‖vSqCyl hσ₀ hσ₁ w‖ < 1 := hv2_lt
    rw [oneAddRpow_apply (-1 / 2) hv2_lt' ⟨axialShift z, axialShift_mem_cylinderClosure z⟩]
    have hV2 : vSqCyl hσ₀ hσ₁ w ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2 := by
      rw [vSqCyl]
      change (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ *
          (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2
      have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
      rw [hd, sq, vCyl_apply]; simp [axialShift]
    rw [hV2, Prop01GraphBoundary.normalFactor, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hInvN3 : (oneAddRpowUnbounded (-3 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
        ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      (Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z ^ 3)⁻¹ := by
    rw [oneAddRpowUnbounded_val, oneAddRpow_apply (-3 / 2) hv2_lt ⟨axialShift z, axialShift_mem_cylinderClosure z⟩]
    have hV2 : (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2 := by
      change (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ *
          (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2
      have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
      rw [hd, sq, vCyl_apply]; simp [axialShift]
    change (1 + (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩) ^ (-3 / 2 : ℝ) = _
    rw [hV2, Prop01GraphBoundary.normalFactor, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  have hpos : 0 < 1 + w.onReal z := by
    have habs : |w.onReal z| ≤ ‖w‖ := w.val.abs_apply_le z
    linarith [abs_le.mp habs]
  have hd2 : deriv (deriv (fun t => 1 + w.onReal t)) z = deriv (deriv w.onReal) z := by
    have heq : deriv (fun t => 1 + w.onReal t) = deriv w.onReal := by ext t; simp
    rw [heq]
  have hKappa : Prop01GraphBoundary.graphCurvature (fun t => 1 + w.onReal t) z =
      1 / ((1 + w.onReal z) * Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z) -
        deriv (deriv w.onReal) z / Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z ^ 3 := by
    rw [Prop01GraphBoundary.graphCurvature, hd2]
  have hu_pt : (uCylO2 hσ₀ hσ₁ w).val.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = w.onReal z := by
    change (uCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = w.onReal z
    rw [uCyl_apply]; simp [axialShift]
  have hw2_pt : (w2CylO2 hσ₀ w).val.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv (deriv w.onReal) z := by
    change (w2Cyl hσ₀ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv (deriv w.onReal) z
    rw [w2Cyl_apply]; simp [axialShift]
  have hLhs : (cylToSupp0 hσ₀ (radLoadCylO2 hσ₀ hσ₁ w).val).onReal z =
      w.onReal z - ((oneAddRpow (-1 / 2) (vSqCyl hσ₀ hσ₁ w) ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ - 1)) +
        (deriv (deriv w.onReal) z + w.onReal z * deriv (deriv w.onReal) z) *
          (oneAddRpowUnbounded (-3 / 2)
            (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
            ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ := by
    rw [← h1]
    simp only [radLoadCylO2, cylToSupp0_onReal, Submodule.coe_add, Submodule.coe_sub,
      CylinderHolder.coe_add, CylinderHolder.coe_sub, Pi.add_apply, Pi.sub_apply,
      mulSuppByUnbounded_apply, o2ScalarMulCLM_apply, hu_pt, hw2_pt]
  rw [hLhs, hInvN, hInvN3, hKappa]
  field_simp [hpos.ne', (Prop01GraphBoundary.normalFactor_pos (fun t => 1 + w.onReal t) z).ne']
  ring

private theorem axLoadCylO2_eq_of_lt {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ)
    {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) (z : ℝ) :
    (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).onReal z =
      axialDensity 1 e (fun t => 1 + w.onReal t) z := by
  have hv2_lt : ‖o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))‖ < 1 := by
    change ‖vSqCyl hσ₀ hσ₁ w‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw).trans (by norm_num)
  have hInvN : (oneAddRpowUnbounded (-1 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
        ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      (Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z)⁻¹ := by
    rw [oneAddRpowUnbounded_val, oneAddRpow_apply (-1 / 2) hv2_lt ⟨axialShift z, axialShift_mem_cylinderClosure z⟩]
    have hV2 : (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2 := by
      change (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ *
          (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2
      have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
      rw [hd, sq, vCyl_apply]; simp [axialShift]
    change (1 + (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩) ^ (-1 / 2 : ℝ) = _
    rw [hV2, Prop01GraphBoundary.normalFactor, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hInvN3 : (oneAddRpowUnbounded (-3 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
        ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
      (Prop01GraphBoundary.normalFactor (fun t => 1 + w.onReal t) z ^ 3)⁻¹ := by
    rw [oneAddRpowUnbounded_val, oneAddRpow_apply (-3 / 2) hv2_lt ⟨axialShift z, axialShift_mem_cylinderClosure z⟩]
    have hV2 : (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2 := by
      change (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ *
          (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ =
        deriv (fun t => 1 + w.onReal t) z ^ 2
      have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
      rw [hd, sq, vCyl_apply]; simp [axialShift]
    change (1 + (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))).val
          ⟨axialShift z, axialShift_mem_cylinderClosure z⟩) ^ (-3 / 2 : ℝ) = _
    rw [hV2, Prop01GraphBoundary.normalFactor, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  have hpos : 0 < 1 + w.onReal z := by
    have habs : |w.onReal z| ≤ ‖w‖ := w.val.abs_apply_le z
    linarith [abs_le.mp habs]
  have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
  have hd2 : deriv (deriv (fun t => 1 + w.onReal t)) z = deriv (deriv w.onReal) z := by
    have heq : deriv (fun t => 1 + w.onReal t) = deriv w.onReal := by ext t; simp
    rw [heq]
  have hu_pt : (uCylO2 hσ₀ hσ₁ w).val.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = w.onReal z := by
    change (uCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = w.onReal z
    rw [uCyl_apply]; simp [axialShift]
  have hv_pt : (vCylO2 hσ₀ hσ₁ w).val.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv w.onReal z := by
    change (vCyl hσ₀ hσ₁ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv w.onReal z
    rw [vCyl_apply]; simp [axialShift]
  have hw2_pt : (w2CylO2 hσ₀ w).val.val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv (deriv w.onReal) z := by
    change (w2Cyl hσ₀ w).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = deriv (deriv w.onReal) z
    rw [w2Cyl_apply]; simp [axialShift]
  unfold axialDensity Prop01GraphBoundary.graphCurvature
  have hLhs : (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).onReal z =
      deriv w.onReal z *
          (oneAddRpowUnbounded (-1 / 2)
            (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
            ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ -
        (deriv w.onReal z * deriv (deriv w.onReal) z +
            w.onReal z * (deriv w.onReal z * deriv (deriv w.onReal) z)) *
          (oneAddRpowUnbounded (-3 / 2)
            (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w)))).val
            ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ +
        (3 * e - 1) * (deriv w.onReal z + w.onReal z * deriv w.onReal z) := by
    simp only [axLoadCylO2, cylToSupp0_onReal, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul_of_tower, CylinderHolder.coe_add, CylinderHolder.coe_sub,
      CylinderHolder.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      mulSuppByUnbounded_apply, o2ScalarMulCLM_apply, smul_eq_mul, hu_pt, hv_pt, hw2_pt]
  rw [hLhs, hInvN, hInvN3, hd, hd2]
  field_simp [hpos.ne', (Prop01GraphBoundary.normalFactor_pos (fun t => 1 + w.onReal t) z).ne']

private theorem axLoadCylO2_zero_mean_of_lt {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (e : ℝ) {w : WindowPerturbation σ M} (hw : ‖w‖ < 1 / 12) :
    (∫ z : ℝ, (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).onReal z) = 0 := by
  have heq : (fun z : ℝ => (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).onReal z) =
      axialDensity 1 e (fun t => 1 + w.onReal t) :=
    funext (axLoadCylO2_eq_of_lt hσ₀ hσ₁ e hw)
  rw [heq]
  have hCD : ContDiff ℝ 2 (fun t => 1 + w.onReal t) := contDiff_const.add w.val.contDiff
  have hPos : ∀ z, 0 < 1 + w.onReal z := fun z => by
    have habs : |w.onReal z| ≤ ‖w‖ := w.val.abs_apply_le z
    linarith [abs_le.mp habs]
  have hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → (1 + w.onReal z) = 1 ∧ deriv (fun t => 1 + w.onReal t) z = 0 := by
    intro z hz
    have h1 : w.onReal z = 0 := w.zero_of_not_mem hz
    have h2 : deriv (fun t => 1 + w.onReal t) z = 0 := by
      have hd : deriv (fun t => 1 + w.onReal t) z = deriv w.onReal z := by simp
      rw [hd]
      exact (windowPerturbation_deriv_zero_off w hz).1
    exact ⟨by linarith, h2⟩
  have hSupp : Function.support (axialDensity 1 e (fun t => 1 + w.onReal t)) ⊆ Icc (-(M + 1)) (M + 1) := by
    intro z hz
    by_contra hzNot
    apply hz
    rw [← heq]
    exact (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).zero_of_not_mem hzNot
  have hInt : Integrable (axialDensity 1 e (fun t => 1 + w.onReal t)) := by
    rw [← heq]
    exact ((cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).val.contDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun z hz => by
        by_contra hzNot; apply hz; exact (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).zero_of_not_mem hzNot)))
  have hEqI : (∫ z : ℝ, axialDensity 1 e (fun t => 1 + w.onReal t) z) =
      ∫ z in (-(M + 2))..(M + 2), axialDensity 1 e (fun t => 1 + w.onReal t) z := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [← heq]
    refine (cylToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w).val).zero_of_not_mem ?_
    intro hmem
    apply hz
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [hEqI, Prop01GraphBoundary.integral_axialDensity_eq_sub 1 e (-(M + 2)) (M + 2) hCD hPos]
  have hLeft : -(M + 2) ∉ Icc (-(M + 1)) (M + 1) := fun h => by linarith [h.1]
  have hRight : M + 2 ∉ Icc (-(M + 1)) (M + 1) := fun h => by linarith [h.2]
  have hL := hFlat _ hLeft
  have hR := hFlat _ hRight
  rw [show -(M + 2) = -2 + -M by ring] at hL
  simp [Prop01GraphBoundary.axialPrimitive, Prop01GraphBoundary.normalFactor, hL.1, hL.2, hR.1, hR.2]

private noncomputable def axLoadO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) (e : ℝ)
    (w : WindowPerturbation σ M) : ZeroMeanLineSupportedHolder σ M :=
  if hw : ‖w‖ < 1 / 12 then
    ⟨o2ScalarToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w), by
      change (∫ z : ℝ, (o2ScalarToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w)).onReal z) = 0
      exact axLoadCylO2_zero_mean_of_lt hσ₀ hσ₁ hM e hw⟩
  else 0

private noncomputable def Load {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) (e : ℝ)
    (w : WindowPerturbation σ M) : O2Data σ M :=
  injGrCLM σ M (o2ScalarToSupp0 hσ₀ (radLoadCylO2 hσ₀ hσ₁ w)) +
    injGzCLM σ M (axLoadO2 hσ₀ hσ₁ hM e w)

private theorem analyticOnNhd_subtype_of_zero_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ M : ℝ} (hM : 0 ≤ M) {s : Set P} (hs : IsOpen s)
    {f : P → LineSupportedHolderProfile 0 σ (M + 1)}
    (hf : AnalyticOnNhd ℝ f s)
    (hZero : ∀ w ∈ s, (∫ z : ℝ, (f w).onReal z) = 0)
    (g : P → ZeroMeanLineSupportedHolder σ M)
    (hg : ∀ w ∈ s, (g w).val = f w) :
    AnalyticOnNhd ℝ g s ∧
      ∀ (m : ℕ), ∀ w ∈ s, ‖iteratedFDeriv ℝ m g w‖ = ‖iteratedFDeriv ℝ m f w‖ := by
  have : CompleteSpace (LineSupportedHolderProfile 0 σ (M + 1)) :=
    (isClosed_lineSupportedHolderSubmodule 0 σ (M + 1)).completeSpace_coe
  let ι : ZeroMeanLineSupportedHolder σ M →ₗᵢ[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  let I : LineSupportedHolderProfile 0 σ (M + 1) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun p => ∫ z : ℝ, p.onReal z
        map_add' := fun p₁ p₂ => by
          have hi (q : LineSupportedHolderProfile 0 σ (M + 1)) : Integrable q.onReal :=
            q.val.contDiff.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz => by
                by_contra hnz; apply hz; exact q.zero_of_not_mem hnz)
          exact integral_add (hi p₁) (hi p₂)
        map_smul' := fun r p => by
          change (∫ z : ℝ, r * p.onReal z) = r * ∫ z : ℝ, p.onReal z
          exact integral_const_mul r p.onReal }
      (2 * (M + 1) + 1) (fun p => by
        change |∫ z : ℝ, p.onReal z| ≤ (2 * (M + 1) + 1) * ‖p‖
        have hEq : (∫ z : ℝ, p.onReal z) = ∫ z in Icc (-(M + 1)) (M + 1), p.onReal z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => p.zero_of_not_mem hz).symm
        rw [hEq]
        have hBound : ∀ z ∈ Icc (-(M + 1)) (M + 1), ‖p.onReal z‖ ≤ ‖p‖ := fun z _ =>
          (Real.norm_eq_abs _).trans_le (p.val.abs_apply_le z)
        have hVol : (volume (Icc (-(M + 1)) (M + 1))).toReal ≤ 2 * (M + 1) + 1 := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          linarith
        have hLe := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
          measure_Icc_lt_top hBound
        rw [Real.norm_eq_abs, MeasureTheory.measureReal_def] at hLe
        exact hLe.trans ((mul_le_mul_of_nonneg_left hVol (norm_nonneg p)).trans_eq (mul_comm _ _)))
  have hAnal : AnalyticOnNhd ℝ g s := by
    intro w₀ hw₀
    obtain ⟨p, r, hFP⟩ := hf w₀ hw₀
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hw₀)
    let r' : ℝ≥0∞ := min r (ENNReal.ofReal δ)
    have hr'0 : 0 < r' := lt_min hFP.r_pos (ENNReal.ofReal_pos.mpr hδ0)
    have hr'Ball : Metric.eball w₀ r' ⊆ s := fun y hy => by
      apply hδ
      rw [Metric.mem_ball, ← edist_lt_ofReal]
      exact (Metric.mem_eball.mp hy).trans_le (min_le_right _ _)
    have hFPr' : HasFPowerSeriesOnBall f p w₀ r' := hFP.mono hr'0 (min_le_left _ _)
    have hIterZero : ∀ n : ℕ, ∀ v : Fin n → P, I (iteratedFDeriv ℝ n f w₀ v) = 0 := fun n v => by
      have hEv : (fun w => I (f w)) =ᶠ[𝓝 w₀] 0 := by
        filter_upwards [hs.mem_nhds hw₀] with w hw
        exact hZero w hw
      have hF : ContDiffAt ℝ ⊤ f w₀ := (hf w₀ hw₀).contDiffAt
      have hIF : iteratedFDeriv ℝ n (fun w => I (f w)) w₀ =
          I.compContinuousMultilinearMap (iteratedFDeriv ℝ n f w₀) :=
        I.iteratedFDeriv_comp_left hF (le_top : (n : ℕ∞ω) ≤ ⊤)
      have h0 : iteratedFDeriv ℝ n (fun w => I (f w)) w₀ = 0 := by
        rw [(hEv.iteratedFDeriv ℝ n).eq_of_nhds]
        exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := P) (F := ℝ) (n := n)) w₀
      have hEq0 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n => P) ℝ => M v) hIF
      rw [h0] at hEq0
      exact hEq0.symm
    let pSub : FormalMultilinearSeries ℝ P (ZeroMeanLineSupportedHolder σ M) := fun n =>
      { toFun := fun v =>
          ⟨((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ v, by
            change I (((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ v) = 0
            rw [map_smul, smul_eq_mul, hIterZero n v, mul_zero]⟩
        map_update_add' := fun m i x y => by
          apply Subtype.ext
          change ((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ (Function.update m i (x + y)) = _
          rw [(iteratedFDeriv ℝ n f w₀).map_update_add m i x y, smul_add]
          rfl
        map_update_smul' := fun m i c x => by
          apply Subtype.ext
          change ((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ (Function.update m i (c • x)) = _
          rw [(iteratedFDeriv ℝ n f w₀).map_update_smul m i c x, smul_comm]
          rfl
        cont := Continuous.subtype_mk
          ((iteratedFDeriv ℝ n f w₀).cont.const_smul ((Nat.factorial n : ℝ)⁻¹))
          (fun v => show I (((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ v) = 0 by
            rw [map_smul, smul_eq_mul, hIterZero n v, mul_zero]) }
    have hpSub_norm (n : ℕ) : ‖pSub n‖ ≤ ‖p n‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (p n)) fun v => ?_
      change ‖((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ v‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
      rw [hFPr'.iteratedFDeriv_eq_sum_of_completeSpace v, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (Nat.factorial n : ℝ)⁻¹ * ‖∑ σp : Equiv.Perm (Fin n), (p n) fun i => v (σp i)‖
            ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ σp : Equiv.Perm (Fin n), ‖(p n) fun i => v (σp i)‖ := by
              gcongr; exact norm_sum_le _ _
        _ ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ σp : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v (σp i)‖ := by
              gcongr; exact (p n).le_opNorm _
        _ = (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * (‖p n‖ * ∏ i, ‖v i‖)) := by
              congr 1
              have hEq : (∑ σp : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v (σp i)‖) =
                  ∑ _σp : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ :=
                Finset.sum_congr rfl fun σp _ => by rw [Equiv.prod_comp σp fun i => ‖v i‖]
              rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ = ‖p n‖ * ∏ i, ‖v i‖ := by
              have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
              field_simp [hfac]
    have hpSub_rad : r' ≤ pSub.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
      have hSummP := p.summable_norm_mul_pow (ht.trans_le hFPr'.r_le)
      have hSummSub : Summable fun n => ‖pSub n‖ * (t : ℝ) ^ n :=
        Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun n => mul_le_mul_of_nonneg_right (hpSub_norm n) (by positivity)) hSummP
      exact pSub.le_radius_of_summable hSummSub
    exact ⟨pSub, r',
      { r_le := hpSub_rad
        r_pos := hr'0
        hasSum := fun {y} hy => by
          have hy_rad : y ∈ Metric.eball (0 : P) r' := hy
          have hSumF : HasSum (fun n => p n (fun _ => y)) (f (w₀ + y)) := hFPr'.hasSum hy_rad
          have hw_mem : w₀ + y ∈ Metric.eball w₀ r' := by
            simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hy_rad
          have hw_s : w₀ + y ∈ s := hr'Ball hw_mem
          have hTermVal (n : ℕ) : (pSub n (fun _ => y)).val = p n (fun _ => y) := by
            change ((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f w₀ (fun _ => y) = p n (fun _ => y)
            rw [hFPr'.iteratedFDeriv_eq_sum_of_completeSpace (fun _ => y)]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
            rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            rw [inv_mul_cancel₀ hfac, one_smul]
          rw [hasSum_iff_tendsto_nat_of_summable_norm]
          · rw [tendsto_subtype_rng]
            have hT := hSumF.tendsto_sum_nat
            simpa only [Function.comp_def, AddSubmonoidClass.coe_finsetSum, hTermVal,
              hg (w₀ + y) hw_s] using hT
          · exact pSub.summable_norm_apply (Metric.eball_subset_eball hpSub_rad hy_rad) }⟩
  refine ⟨hAnal, fun m w hw => ?_⟩
  let ιCLM : ZeroMeanLineSupportedHolder σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
    ι.toContinuousLinearMap
  have hEv : (fun w' => ιCLM (g w')) =ᶠ[𝓝 w] f := by
    filter_upwards [hs.mem_nhds hw] with w' hw'
    exact hg w' hw'
  have hG : ContDiffAt ℝ ⊤ g w := (hAnal w hw).contDiffAt
  have hIter := ιCLM.iteratedFDeriv_comp_left hG (le_top : (m : ℕ∞ω) ≤ ⊤)
  have hEq : iteratedFDeriv ℝ m f w = ιCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m g w) := by
    rw [← (hEv.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hIter
  rw [hEq]
  exact (ι.norm_compContinuousMultilinearMap (iteratedFDeriv ℝ m g w)).symm

private def radLoadDerivBound (m : ℕ) : ℝ :=
  6 +
    Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * 200 *
        (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowSubOneBound (-1 / 2) j) *
          (72 : ℝ) ^ (m - i)) +
    Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * (4 + 120) *
        (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
          (72 : ℝ) ^ (m - i)

private theorem radLoadDerivBound_nonneg (m : ℕ) : 0 ≤ radLoadDerivBound m := by
  unfold radLoadDerivBound
  have h1 : 0 ≤ Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * 200 *
        (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowSubOneBound (-1 / 2) j) *
          (72 : ℝ) ^ (m - i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowSubOneBound (-1 / 2) j :=
      Finset.sum_nonneg fun j _ => oneAddRpowSubOneBound_nonneg (-1 / 2) j
    positivity
  have h2 : 0 ≤ Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * (4 + 120) *
        (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
          (72 : ℝ) ^ (m - i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j :=
      Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-3 / 2) j
    positivity
  linarith

private theorem norm_iteratedFDeriv_v2U_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (k : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ k (fun w' => o2ScalarToUnbounded σ M
      (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w') (vCylO2 hσ₀ hσ₁ w'))) w‖ ≤ 72 := by
  let vL := vCylO2 (M := M) hσ₀ hσ₁
  let f : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (vL w') (vL w')
  have hfA : AnalyticOnNhd ℝ f univ := analyticOnNhd_bilin (o2ScalarMulCLM σ M) (vL.analyticOnNhd univ) (vL.analyticOnNhd univ)
  have hL := norm_iteratedFDeriv_clm_comp_le (o2ScalarToUnbounded σ M) isOpen_univ (hfA.contDiffOn uniqueDiffOn_univ) (mem_univ w) (n := k)
  have hN : ‖o2ScalarToUnbounded σ M‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine hL.trans ((mul_le_mul_of_nonneg_right hN (norm_nonneg (iteratedFDeriv ℝ k f w))).trans ?_)
  rw [one_mul]
  have hvL : ‖vL‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hwlt : ‖w‖ < 1 / 12 := mem_ball_zero_iff.mp hw
  have hv0 : ‖vL w‖ ≤ 6 * (1 / 12 : ℝ) := (vL.le_opNorm w).trans (mul_le_mul hvL hwlt.le (norm_nonneg w) (by norm_num))
  have hB := norm_iteratedFDeriv_bilin_le (o2ScalarMulCLM σ M) isOpen_univ (vL.analyticOnNhd univ) (vL.analyticOnNhd univ)
    (mem_univ w) (n := k)
  have hNM : ‖o2ScalarMulCLM σ M‖ ≤ 1 := norm_o2ScalarMulCLM_le σ M
  refine hB.trans ?_
  rcases k with _ | _ | _ | k'
  · rw [show (0 + 1 : ℕ) = 1 from rfl]
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero]
    rw [show (0 - 0 : ℕ) = 0 from rfl, norm_iteratedFDeriv_zero]
    calc
      ‖o2ScalarMulCLM σ M‖ * ‖vL w‖ * ‖vL w‖ ≤ 1 * (6 * (1 / 12 : ℝ)) * (6 * (1 / 12 : ℝ)) := by gcongr
      _ ≤ 72 := by norm_num
  · rw [show (0 + 1 : ℕ) = 1 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, vL.fderiv]
    rw [show (1 - 1 : ℕ) = 0 from rfl, norm_iteratedFDeriv_zero]
    calc
      ‖o2ScalarMulCLM σ M‖ * ‖vL w‖ * ‖vL‖ + ‖o2ScalarMulCLM σ M‖ * ‖vL‖ * ‖vL w‖
          ≤ 1 * (6 * (1 / 12 : ℝ)) * 6 + 1 * 6 * (6 * (1 / 12 : ℝ)) := by gcongr
      _ ≤ 72 := by norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hZ0 : ‖iteratedFDeriv ℝ 2 vL w‖ = 0 := norm_clm_iteratedFDeriv_succ_succ vL 0 w
    rw [show (0 + 1 + 1 - 0 : ℕ) = 2 from rfl, show (0 + 1 + 1 - 1 : ℕ) = 1 from rfl,
      show (0 + 1 + 1 - 2 : ℕ) = 0 from rfl, show (0 + 1 + 1 : ℕ) = 2 from rfl]
    simp only [hZ0, mul_zero, zero_mul, add_zero, zero_add]
    norm_num [Nat.choose, norm_iteratedFDeriv_one, vL.fderiv]
    calc
      2 * ‖o2ScalarMulCLM σ M‖ * ‖vL‖ * ‖vL‖ ≤ 2 * 1 * 6 * 6 := by gcongr
      _ = 72 := by norm_num
  · refine (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)).trans (by norm_num)
    by_cases hi2 : i ≤ 1
    · obtain ⟨j, hj⟩ : ∃ j, (k' + 3) - i = j + 2 := ⟨(k' + 3) - i - 2, by omega⟩
      rw [show k' + 1 + 1 + 1 - i = (k' + 3) - i from rfl, hj, norm_clm_iteratedFDeriv_succ_succ vL j w, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [hj, norm_clm_iteratedFDeriv_succ_succ vL j w, mul_zero, zero_mul]

private theorem norm_iteratedFDeriv_linearBound {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : P →L[ℝ] F) {B : ℝ} (hB : ‖L‖ ≤ B)
    (k : ℕ) {w : P} (hw : ‖w‖ ≤ 1 / 12) :
    ‖iteratedFDeriv ℝ k L w‖ ≤ B * (1 / 12 : ℝ) + B := by
  have hB0 : 0 ≤ B := (norm_nonneg L).trans hB
  rcases k with _ | _ | k'
  · rw [norm_iteratedFDeriv_zero]
    calc
      ‖L w‖ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      _ ≤ B * (1 / 12 : ℝ) := mul_le_mul hB hw (norm_nonneg w) hB0
      _ ≤ B * (1 / 12 : ℝ) + B := by linarith
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    linarith
  · rw [norm_clm_iteratedFDeriv_succ_succ L k' w]
    positivity

private theorem norm_iteratedFDeriv_bilin_clm_le {σ M : ℝ}
    (c₁ : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) {B₁ : ℝ} (hc₁ : ‖c₁‖ ≤ B₁)
    (c₂ : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) {B₂ : ℝ} (hc₂ : ‖c₂‖ ≤ B₂)
    (k : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ k (fun w' => o2ScalarMulCLM σ M (c₁ w') (c₂ w')) w‖ ≤
      (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) * 4 := by
  have hwlt : ‖w‖ ≤ 1 / 12 := (mem_ball_zero_iff.mp hw).le
  have hB1 : 0 ≤ B₁ := (norm_nonneg c₁).trans hc₁
  have hB2 : 0 ≤ B₂ := (norm_nonneg c₂).trans hc₂
  have hB := norm_iteratedFDeriv_bilin_le (o2ScalarMulCLM σ M) isOpen_univ
    (c₁.analyticOnNhd univ) (c₂.analyticOnNhd univ) (mem_univ w) (n := k)
  have hNM : ‖o2ScalarMulCLM σ M‖ ≤ 1 := norm_o2ScalarMulCLM_le σ M
  refine hB.trans ?_
  rcases k with _ | _ | _ | k'
  · rw [show (0 + 1 : ℕ) = 1 from rfl]
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero]
    have h1 := norm_iteratedFDeriv_linearBound c₁ hc₁ 0 hwlt
    have h2 := norm_iteratedFDeriv_linearBound c₂ hc₂ 0 hwlt
    rw [norm_iteratedFDeriv_zero] at h1 h2
    calc
      ‖o2ScalarMulCLM σ M‖ * ‖c₁ w‖ * ‖c₂ w‖
          ≤ 1 * (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) := by gcongr
      _ ≤ (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) * 4 := by
          nlinarith [mul_nonneg (show 0 ≤ B₁ * (1 / 12 : ℝ) + B₁ by positivity)
            (show 0 ≤ B₂ * (1 / 12 : ℝ) + B₂ by positivity)]
  · rw [show (0 + 1 : ℕ) = 1 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
    rw [show (1 - 1 : ℕ) = 0 from rfl, norm_iteratedFDeriv_zero]
    have h10 := norm_iteratedFDeriv_linearBound c₁ hc₁ 0 hwlt
    have h11 := norm_iteratedFDeriv_linearBound c₁ hc₁ 1 hwlt
    have h20 := norm_iteratedFDeriv_linearBound c₂ hc₂ 0 hwlt
    have h21 := norm_iteratedFDeriv_linearBound c₂ hc₂ 1 hwlt
    rw [norm_iteratedFDeriv_zero] at h10 h20
    rw [norm_iteratedFDeriv_one] at h11 h21
    calc
      ‖o2ScalarMulCLM σ M‖ * ‖c₁ w‖ * ‖fderiv ℝ c₂ w‖ +
          ‖o2ScalarMulCLM σ M‖ * ‖fderiv ℝ c₁ w‖ * ‖c₂ w‖
          ≤ 1 * (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) +
            1 * (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) := by gcongr
      _ ≤ (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) * 4 := by
          nlinarith [mul_nonneg (show 0 ≤ B₁ * (1 / 12 : ℝ) + B₁ by positivity)
            (show 0 ≤ B₂ * (1 / 12 : ℝ) + B₂ by positivity)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hz1 : ‖iteratedFDeriv ℝ 2 c₁ w‖ = 0 := norm_clm_iteratedFDeriv_succ_succ c₁ 0 w
    have hz2 : ‖iteratedFDeriv ℝ 2 c₂ w‖ = 0 := norm_clm_iteratedFDeriv_succ_succ c₂ 0 w
    rw [show (0 + 1 + 1 - 0 : ℕ) = 2 from rfl, show (0 + 1 + 1 - 1 : ℕ) = 1 from rfl,
      show (0 + 1 + 1 - 2 : ℕ) = 0 from rfl, show (0 + 1 + 1 : ℕ) = 2 from rfl]
    simp only [hz1, hz2, mul_zero, zero_mul, add_zero, zero_add]
    have h11 := norm_iteratedFDeriv_linearBound c₁ hc₁ 1 hwlt
    have h21 := norm_iteratedFDeriv_linearBound c₂ hc₂ 1 hwlt
    norm_num [Nat.choose, norm_iteratedFDeriv_one, c₁.fderiv, c₂.fderiv]
    have hc1' : ‖c₁‖ ≤ B₁ * (1 / 12 : ℝ) + B₁ := hc₁.trans (by linarith)
    have hc2' : ‖c₂‖ ≤ B₂ * (1 / 12 : ℝ) + B₂ := hc₂.trans (by linarith)
    calc
      2 * ‖o2ScalarMulCLM σ M‖ * ‖c₁‖ * ‖c₂‖
          ≤ 2 * 1 * (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) := by gcongr
      _ ≤ (B₁ * (1 / 12 : ℝ) + B₁) * (B₂ * (1 / 12 : ℝ) + B₂) * 4 := by
          nlinarith [mul_nonneg (show 0 ≤ B₁ * (1 / 12 : ℝ) + B₁ by positivity)
            (show 0 ≤ B₂ * (1 / 12 : ℝ) + B₂ by positivity)]
  · refine (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)).trans (by positivity)
    by_cases hi2 : i ≤ 1
    · obtain ⟨j, hj⟩ : ∃ j, (k' + 3) - i = j + 2 := ⟨(k' + 3) - i - 2, by omega⟩
      rw [show k' + 1 + 1 + 1 - i = (k' + 3) - i from rfl, hj, norm_clm_iteratedFDeriv_succ_succ c₂ j w, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [hj, norm_clm_iteratedFDeriv_succ_succ c₁ j w, mul_zero, zero_mul]

private theorem norm_iteratedFDeriv_mulSupp_v2_comp_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {f : WindowPerturbation σ M → CylinderO2Scalar σ M} {D_f : ℝ} (hDf : 0 ≤ D_f)
    (hfA : AnalyticOnNhd ℝ f (Metric.ball 0 (1 / 12)))
    (hfB : ∀ i : ℕ, ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12), ‖iteratedFDeriv ℝ i f w‖ ≤ D_f)
    (g : CylinderO2Unbounded σ → CylinderO2Unbounded σ)
    (hgA : AnalyticOnNhd ℝ g (Metric.ball 0 1))
    {G : ℕ → ℝ} (hGnn : ∀ j, 0 ≤ G j)
    (hgB : ∀ j : ℕ, ∀ u ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2),
      ‖iteratedFDeriv ℝ j g u‖ ≤ G j)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (fun w' => mulSuppByUnbounded σ M (f w')
      (g (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w') (vCylO2 hσ₀ hσ₁ w'))))) w‖ ≤
      Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * D_f * (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => G j) * (72 : ℝ) ^ (m - i) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' =>
    o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w') (vCylO2 hσ₀ hσ₁ w'))
  have hv2UA : AnalyticOnNhd ℝ v2U univ :=
    ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) ((vCylO2 hσ₀ hσ₁).analyticOnNhd univ) ((vCylO2 hσ₀ hσ₁).analyticOnNhd univ))
      (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  have hv2Closed : ∀ w' ∈ s, v2U w' ∈ Metric.closedBall (0 : CylinderO2Unbounded σ) (1 / 2) := fun w' hw' => by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖vSqCyl hσ₀ hσ₁ w'‖ ≤ 1 / 2
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').le
  have hgCompA : AnalyticOnNhd ℝ (fun w' => g (v2U w')) s :=
    hgA.comp (hv2UA.mono (subset_univ _)) hv2Map
  have hB := norm_iteratedFDeriv_bilin_le (mulSuppByUnbounded σ M) hs hfA hgCompA hw (n := m)
  have hNormB : ‖mulSuppByUnbounded σ M‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  refine hB.trans (Finset.sum_le_sum fun i _ => ?_)
  have hfi := hfB i w hw
  have hgni : ‖iteratedFDeriv ℝ (m - i) (fun w' => g (v2U w')) w‖ ≤
      (Nat.factorial (m - i) : ℝ) * (Finset.sum (Finset.range (m - i + 1)) fun j => G j) * (72 : ℝ) ^ (m - i) := by
    let Ctot : ℝ := Finset.sum (Finset.range (m - i + 1)) fun j => G j
    have hComp := norm_iteratedFDerivWithin_comp_le (hgA.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
      ((hv2UA.mono (subset_univ _)).contDiffOn hs.uniqueDiffOn)
      (n := m - i) (N := ⊤) le_top Metric.isOpen_ball.uniqueDiffOn hs.uniqueDiffOn hv2Map hw
      (C := Ctot) (D := 72)
      (fun j hj => by
        rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hv2Map hw)]
        have hj_mem : j ∈ Finset.range (m - i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        exact (hgB j (v2U w) (hv2Closed w hw)).trans (Finset.single_le_sum (fun r _ => hGnn r) hj_mem))
      (fun j hj₁ _ => by
        rw [iteratedFDerivWithin_of_isOpen j hs hw]
        have hj72 : ‖iteratedFDeriv ℝ j v2U w‖ ≤ 72 := norm_iteratedFDeriv_v2U_le hσ₀ hσ₁ j hw
        have hPow : (72 : ℝ) ≤ (72 : ℝ) ^ j := le_self_pow₀ (by norm_num) (by omega)
        exact hj72.trans hPow)
    simpa only [Function.comp_def, iteratedFDerivWithin_of_isOpen (m - i) hs hw] using hComp
  calc
    (m.choose i : ℝ) * ‖mulSuppByUnbounded σ M‖ * ‖iteratedFDeriv ℝ i f w‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun w' => g (v2U w')) w‖
        ≤ (m.choose i : ℝ) * 1 * D_f *
            ((Nat.factorial (m - i) : ℝ) * (Finset.sum (Finset.range (m - i + 1)) fun j => G j) *
              (72 : ℝ) ^ (m - i)) := by gcongr
    _ = (m.choose i : ℝ) * D_f * (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => G j) * (72 : ℝ) ^ (m - i) := by ring

private noncomputable def radLoadProf {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : LineSupportedHolderProfile 0 σ (M + 1) :=
  o2ScalarToSupp0 hσ₀ (radLoadCylO2 hσ₀ hσ₁ w)

private noncomputable def axLoadProf {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ)
    (w : WindowPerturbation σ M) : LineSupportedHolderProfile 0 σ (M + 1) :=
  o2ScalarToSupp0 hσ₀ (axLoadCylO2 hσ₀ hσ₁ e w)

private theorem radLoadProf_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (radLoadProf (M := M) hσ₀ hσ₁) (Metric.ball 0 (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let v2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (v w')
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' => o2ScalarToUnbounded σ M (v2 w')
  have hv2A : AnalyticOnNhd ℝ v2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (v.analyticOnNhd s)
  have hv2UA : AnalyticOnNhd ℝ v2U s :=
    ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp hv2A (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  have hSubA : AnalyticOnNhd ℝ (fun w' => oneAddRpowSubOneUnbounded (-1 / 2) (v2U w')) s :=
    (oneAddRpowSubOneUnbounded_analyticOnNhd (-1 / 2)).comp hv2UA hv2Map
  have hN3A : AnalyticOnNhd ℝ (fun w' => oneAddRpowUnbounded (-3 / 2) (v2U w')) s :=
    (oneAddRpowUnbounded_analyticOnNhd (-3 / 2)).comp hv2UA hv2Map
  have hUw2A : AnalyticOnNhd ℝ (fun w' => w2 w' + o2ScalarMulCLM σ M (u w') (w2 w')) s :=
    (w2.analyticOnNhd s).add
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s)
        (w2.analyticOnNhd s))
  have hCylA : AnalyticOnNhd ℝ (radLoadCylO2 (M := M) hσ₀ hσ₁) s :=
    ((u.analyticOnNhd s).sub
      (analyticOnNhd_bilin (mulSuppByUnbounded σ M) hv2A hSubA)).add
      (analyticOnNhd_bilin (mulSuppByUnbounded σ M) hUw2A hN3A)
  exact ((o2ScalarToSupp0 hσ₀).analyticOnNhd _).comp hCylA (mapsTo_univ _ _)

private theorem axLoadProf_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ) :
    AnalyticOnNhd ℝ (axLoadProf (M := M) hσ₀ hσ₁ e) (Metric.ball 0 (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' =>
    o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (v w') (v w'))
  have hv2UA : AnalyticOnNhd ℝ v2U s :=
    ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M)
        (v.analyticOnNhd s) (v.analyticOnNhd s))
      (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  have hNA : AnalyticOnNhd ℝ (fun w' => oneAddRpowUnbounded (-1 / 2) (v2U w')) s :=
    (oneAddRpowUnbounded_analyticOnNhd (-1 / 2)).comp hv2UA hv2Map
  have hN3A : AnalyticOnNhd ℝ (fun w' => oneAddRpowUnbounded (-3 / 2) (v2U w')) s :=
    (oneAddRpowUnbounded_analyticOnNhd (-3 / 2)).comp hv2UA hv2Map
  have hvw2A : AnalyticOnNhd ℝ (fun w' => o2ScalarMulCLM σ M (v w') (w2 w')) s :=
    analyticOnNhd_bilin (o2ScalarMulCLM σ M) (v.analyticOnNhd s)
      (w2.analyticOnNhd s)
  have huw2vA : AnalyticOnNhd ℝ (fun w' =>
      o2ScalarMulCLM σ M (v w') (w2 w') + o2ScalarMulCLM σ M (u w') (o2ScalarMulCLM σ M (v w') (w2 w'))) s :=
    hvw2A.add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) hvw2A)
  have huvA : AnalyticOnNhd ℝ (fun w' => v w' + o2ScalarMulCLM σ M (u w') (v w')) s :=
    (v.analyticOnNhd s).add
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s)
        (v.analyticOnNhd s))
  have hCylA : AnalyticOnNhd ℝ (axLoadCylO2 (M := M) hσ₀ hσ₁ e) s :=
    ((analyticOnNhd_bilin (mulSuppByUnbounded σ M) (v.analyticOnNhd s) hNA).sub
      (analyticOnNhd_bilin (mulSuppByUnbounded σ M) huw2vA hN3A)).add
      (analyticOnNhd_const.smul huvA)
  exact ((o2ScalarToSupp0 hσ₀).analyticOnNhd _).comp hCylA (mapsTo_univ _ _)

private noncomputable def radLoadT1 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  mulSuppByUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))
    (oneAddRpowSubOneUnbounded (-1 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))))

private noncomputable def radLoadT2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  mulSuppByUnbounded σ M
    (w2CylO2 hσ₀ w + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w) (w2CylO2 hσ₀ w))
    (oneAddRpowUnbounded (-3 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))))

private theorem radLoadCylO2_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    radLoadCylO2 (M := M) hσ₀ hσ₁ =
      (⇑(uCylO2 (M := M) hσ₀ hσ₁) - radLoadT1 hσ₀ hσ₁) + radLoadT2 hσ₀ hσ₁ := by
  funext w; rfl

private theorem norm_radLoad_t1_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (radLoadT1 (M := M) hσ₀ hσ₁) w‖ ≤
      Finset.sum (Finset.range (m + 1)) (fun i =>
        (m.choose i : ℝ) * 200 *
          (Nat.factorial (m - i) : ℝ) *
            (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowSubOneBound (-1 / 2) j) *
            (72 : ℝ) ^ (m - i)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let v := vCylO2 (M := M) hσ₀ hσ₁
  have hvN : ‖v‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  let v2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (v w')
  have hv2A : AnalyticOnNhd ℝ v2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (v.analyticOnNhd s)
  have hv2B : ∀ i : ℕ, ∀ w' ∈ s, ‖iteratedFDeriv ℝ i v2 w'‖ ≤ 200 := fun i w' hw' =>
    (norm_iteratedFDeriv_bilin_clm_le v hvN v hvN i hw').trans (by norm_num)
  exact norm_iteratedFDeriv_mulSupp_v2_comp_le hσ₀ hσ₁ (by norm_num) hv2A hv2B
    (oneAddRpowSubOneUnbounded (-1 / 2)) (oneAddRpowSubOneUnbounded_analyticOnNhd (-1 / 2))
    (oneAddRpowSubOneBound_nonneg (-1 / 2))
    (fun j u' hu' => norm_iteratedFDeriv_oneAddRpowSubOneUnbounded_le (-1 / 2) j hu') m hw

private theorem norm_radLoad_uw2_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (i : ℕ) {w' : WindowPerturbation σ M} (hw' : w' ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ i (fun w'' : WindowPerturbation σ M =>
        w2CylO2 hσ₀ w'' + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w'') (w2CylO2 hσ₀ w'')) w'‖ ≤
      4 + 120 := by
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  have huN : ‖u‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hw2N : ‖w2‖ ≤ 4 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hw'lt : ‖w'‖ ≤ 1 / 12 := (mem_ball_zero_iff.mp hw').le
  have hw2_i : ‖iteratedFDeriv ℝ i w2 w'‖ ≤ 4 := by
    rcases i with _ | _ | i'
    · rw [norm_iteratedFDeriv_zero]
      exact (w2.le_opNorm w').trans (by nlinarith [norm_nonneg w'])
    · rw [norm_iteratedFDeriv_one, w2.fderiv]
      exact hw2N
    · rw [norm_clm_iteratedFDeriv_succ_succ w2 i' w']
      norm_num
  have hProd : ‖iteratedFDeriv ℝ i (fun w'' => o2ScalarMulCLM σ M (u w'') (w2 w'')) w'‖ ≤ 120 :=
    (norm_iteratedFDeriv_bilin_clm_le u huN w2 hw2N i hw').trans (by norm_num)
  have hAdd := norm_iteratedFDeriv_add (w2.contDiff (n := ⊤)).contDiffAt
    ((analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd univ) (w2.analyticOnNhd univ)) w' (mem_univ w')).contDiffAt
    (m := i) le_top
  exact hAdd.trans (add_le_add hw2_i hProd)

private theorem norm_radLoad_t2_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (radLoadT2 (M := M) hσ₀ hσ₁) w‖ ≤
      Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * (4 + 120) *
          (Nat.factorial (m - i) : ℝ) *
            (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
            (72 : ℝ) ^ (m - i) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let uw2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => w2 w' + o2ScalarMulCLM σ M (u w') (w2 w')
  have huw2A : AnalyticOnNhd ℝ uw2 s :=
    (w2.analyticOnNhd s).add
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) (w2.analyticOnNhd s))
  exact norm_iteratedFDeriv_mulSupp_v2_comp_le hσ₀ hσ₁ (by norm_num) huw2A
    (fun i w' hw' => norm_radLoad_uw2_le hσ₀ hσ₁ i hw')
    (oneAddRpowUnbounded (-3 / 2)) (oneAddRpowUnbounded_analyticOnNhd (-3 / 2))
    (oneAddRpowBound_nonneg (-3 / 2))
    (fun j u' hu' => norm_iteratedFDeriv_oneAddRpowUnbounded_le (-3 / 2) j hu') m hw

private theorem radLoadT1_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (radLoadT1 (M := M) hσ₀ hσ₁) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let v2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (v w')
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' => o2ScalarToUnbounded σ M (v2 w')
  have hv2A : AnalyticOnNhd ℝ v2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (v.analyticOnNhd s)
  have hv2UA : AnalyticOnNhd ℝ v2U s := ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp hv2A (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  exact analyticOnNhd_bilin (mulSuppByUnbounded σ M) hv2A
    ((oneAddRpowSubOneUnbounded_analyticOnNhd (-1 / 2)).comp hv2UA hv2Map)

private theorem radLoadT2_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (radLoadT2 (M := M) hσ₀ hσ₁) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let v2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (v w')
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' => o2ScalarToUnbounded σ M (v2 w')
  have hv2A : AnalyticOnNhd ℝ v2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (v.analyticOnNhd s)
  have hv2UA : AnalyticOnNhd ℝ v2U s := ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp hv2A (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  let uw2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => w2 w' + o2ScalarMulCLM σ M (u w') (w2 w')
  have huw2A : AnalyticOnNhd ℝ uw2 s :=
    (w2.analyticOnNhd s).add
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) (w2.analyticOnNhd s))
  exact analyticOnNhd_bilin (mulSuppByUnbounded σ M) huw2A
    ((oneAddRpowUnbounded_analyticOnNhd (-3 / 2)).comp hv2UA hv2Map)

private theorem norm_radLoadCyl_iteratedFDeriv_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (radLoadCylO2 (M := M) hσ₀ hσ₁) w‖ ≤ radLoadDerivBound m := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  have huN : ‖u‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have ht1A := radLoadT1_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht2A := radLoadT2_analyticOnNhd (M := M) hσ₀ hσ₁
  have hU : ‖iteratedFDeriv ℝ m u w‖ ≤ 6 := by
    rcases m with _ | _ | m'
    · rw [norm_iteratedFDeriv_zero]
      exact (u.le_opNorm w).trans (by nlinarith [norm_nonneg w, (mem_ball_zero_iff.mp hw).le])
    · rw [norm_iteratedFDeriv_one, u.fderiv]
      exact huN
    · rw [norm_clm_iteratedFDeriv_succ_succ u _ w]
      norm_num
  have ht1B := norm_radLoad_t1_le hσ₀ hσ₁ m hw
  have ht2B := norm_radLoad_t2_le hσ₀ hσ₁ m hw
  have hSub := norm_iteratedFDeriv_sub (u.contDiff (n := ⊤)).contDiffAt (ht1A w hw).contDiffAt (m := m) le_top
  have hAdd := norm_iteratedFDeriv_add (((u.analyticOnNhd s).sub ht1A) w hw).contDiffAt
    (ht2A w hw).contDiffAt (m := m) le_top
  rw [radLoadCylO2_eq, radLoadDerivBound]
  exact hAdd.trans (add_le_add (hSub.trans (add_le_add hU ht1B)) ht2B)

private theorem norm_radLoadProf_iteratedFDeriv_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (radLoadProf (M := M) hσ₀ hσ₁) w‖ ≤ 2 * radLoadDerivBound m := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let u := uCylO2 (M := M) hσ₀ hσ₁
  have ht1A := radLoadT1_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht2A := radLoadT2_analyticOnNhd (M := M) hσ₀ hσ₁
  have hCylCD : ContDiffOn ℝ (⊤ : ℕ∞) (radLoadCylO2 (M := M) hσ₀ hσ₁) s := by
    rw [radLoadCylO2_eq]
    exact (((u.analyticOnNhd s).sub ht1A).add ht2A).contDiffOn hs.uniqueDiffOn
  let gCyl : WindowPerturbation σ M → O2Scalar σ M := fun w' =>
    toO2ScalarCLM σ M (radLoadCylO2 (M := M) hσ₀ hσ₁ w')
  have hgCD : ContDiffOn ℝ (⊤ : ℕ∞) gCyl s :=
    ((toO2ScalarCLM σ M).contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn hCylCD
  change ‖iteratedFDeriv ℝ m (fun w' => o2ScalarToSupp0O2 (M := M) hσ₀ (gCyl w')) w‖ ≤ _
  have hOuter2 := norm_iteratedFDeriv_clm_comp_of_le (o2ScalarToSupp0O2 (M := M) hσ₀) (by norm_num)
    (norm_o2ScalarToSupp0O2_apply_le (M := M) hσ₀) hs hgCD hw (n := m)
  have hOuter1 := norm_iteratedFDeriv_clm_comp_of_le (toO2ScalarCLM σ M) zero_le_one
    (fun c => by rw [one_mul, toO2ScalarCLM_norm_eq]) hs hCylCD hw (n := m)
  rw [one_mul] at hOuter1
  exact (hOuter2.trans (mul_le_mul_of_nonneg_left hOuter1 (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (norm_radLoadCyl_iteratedFDeriv_le hσ₀ hσ₁ m hw) (by norm_num))

private def axLoadDerivBound (m : ℕ) : ℝ :=
  Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * 6 * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j) *
        (72 : ℝ) ^ (m - i)) +
    Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * (120 + 9000) * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
        (72 : ℝ) ^ (m - i)) +
    3 * (6 + 200)

private theorem axLoadDerivBound_nonneg (m : ℕ) : 0 ≤ axLoadDerivBound m := by
  unfold axLoadDerivBound
  have h1 : 0 ≤ Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * 6 * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j) *
        (72 : ℝ) ^ (m - i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j :=
      Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-1 / 2) j
    positivity
  have h2 : 0 ≤ Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * (120 + 9000) * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
        (72 : ℝ) ^ (m - i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j :=
      Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-3 / 2) j
    positivity
  linarith

private noncomputable def axLoadT1 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  mulSuppByUnbounded σ M (vCylO2 hσ₀ hσ₁ w)
    (oneAddRpowUnbounded (-1 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))))

private noncomputable def axLoadT2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  mulSuppByUnbounded σ M
    (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (w2CylO2 hσ₀ w) +
      o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w)
        (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (w2CylO2 hσ₀ w)))
    (oneAddRpowUnbounded (-3 / 2)
      (o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))))

private noncomputable def axLoadT3 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ)
    (w : WindowPerturbation σ M) : CylinderO2Scalar σ M :=
  (3 * e - 1) • (vCylO2 hσ₀ hσ₁ w + o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w) (vCylO2 hσ₀ hσ₁ w))

private theorem axLoadCylO2_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ) :
    axLoadCylO2 (M := M) hσ₀ hσ₁ e = (axLoadT1 hσ₀ hσ₁ - axLoadT2 hσ₀ hσ₁) + axLoadT3 hσ₀ hσ₁ e := by
  funext w; rfl

private theorem norm_axLoad_t1_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (axLoadT1 (M := M) hσ₀ hσ₁) w‖ ≤
      Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * 6 * (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j) *
          (72 : ℝ) ^ (m - i) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let v := vCylO2 (M := M) hσ₀ hσ₁
  have hvN : ‖v‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hvB : ∀ i : ℕ, ∀ w' ∈ s, ‖iteratedFDeriv ℝ i v w'‖ ≤ 6 := fun i w' hw' => by
    rcases i with _ | _ | i'
    · rw [norm_iteratedFDeriv_zero]
      have hw'lt : ‖w'‖ ≤ 1 / 12 := (mem_ball_zero_iff.mp hw').le
      exact (v.le_opNorm w').trans (by nlinarith [norm_nonneg w'])
    · rw [norm_iteratedFDeriv_one, v.fderiv]; exact hvN
    · rw [norm_clm_iteratedFDeriv_succ_succ v _ w']; norm_num
  exact norm_iteratedFDeriv_mulSupp_v2_comp_le hσ₀ hσ₁ (by norm_num)
    (v.analyticOnNhd s) hvB
    (oneAddRpowUnbounded (-1 / 2)) (oneAddRpowUnbounded_analyticOnNhd (-1 / 2))
    (oneAddRpowBound_nonneg (-1 / 2))
    (fun j u' hu' => norm_iteratedFDeriv_oneAddRpowUnbounded_le (-1 / 2) j hu') m hw

private theorem norm_axLoad_uw2v_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (i : ℕ) {w' : WindowPerturbation σ M} (hw' : w' ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ i (fun w'' : WindowPerturbation σ M =>
        o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w'') (w2CylO2 hσ₀ w'') +
          o2ScalarMulCLM σ M (uCylO2 hσ₀ hσ₁ w'')
            (o2ScalarMulCLM σ M (vCylO2 hσ₀ hσ₁ w'') (w2CylO2 hσ₀ w''))) w'‖ ≤
      120 + 9000 := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  have huN : ‖u‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hvN : ‖v‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hw2N : ‖w2‖ ≤ 4 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  let vw2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w'' => o2ScalarMulCLM σ M (v w'') (w2 w'')
  have hvw2A : AnalyticOnNhd ℝ vw2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (w2.analyticOnNhd s)
  have hvw2B : ∀ j : ℕ, ∀ w'' ∈ s, ‖iteratedFDeriv ℝ j vw2 w''‖ ≤ 120 := fun j w'' hw'' =>
    (norm_iteratedFDeriv_bilin_clm_le v hvN w2 hw2N j hw'').trans (by norm_num)
  have hvw2_zero : ∀ {k : ℕ} {w'' : WindowPerturbation σ M}, 3 ≤ k →
      iteratedFDeriv ℝ k vw2 w'' = 0 := fun {k} {w''} hk => by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    subst hk'
    have hB := norm_iteratedFDeriv_bilin_le (o2ScalarMulCLM σ M) isOpen_univ (v.analyticOnNhd univ)
      (w2.analyticOnNhd univ) (mem_univ w'') (n := k' + 3)
    have hZeroNorm : ‖iteratedFDeriv ℝ (k' + 3) vw2 w''‖ ≤ 0 :=
      hB.trans (le_of_eq (Finset.sum_eq_zero fun j _ => by
        by_cases hj2 : j ≤ 1
        · obtain ⟨r, hr⟩ : ∃ r, (k' + 3) - j = r + 2 := ⟨(k' + 3) - j - 2, by omega⟩
          rw [show k' + 1 + 1 + 1 - j = (k' + 3) - j from rfl, hr, norm_clm_iteratedFDeriv_succ_succ w2 r w'', mul_zero]
        · obtain ⟨r, hr⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
          rw [hr, norm_clm_iteratedFDeriv_succ_succ v r w'', mul_zero, zero_mul]))
    apply ContinuousMultilinearMap.ext; intro args
    rw [zero_apply, ← norm_le_zero_iff]
    exact ((iteratedFDeriv ℝ (k' + 3) vw2 w'').le_opNorm args).trans
      (mul_nonpos_of_nonpos_of_nonneg hZeroNorm (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hB := norm_iteratedFDeriv_bilin_le (o2ScalarMulCLM σ M) Metric.isOpen_ball
    (u.analyticOnNhd s) hvw2A hw' (n := i)
  have hNM : ‖o2ScalarMulCLM σ M‖ ≤ 1 := norm_o2ScalarMulCLM_le σ M
  have huB : ∀ j : ℕ, ‖iteratedFDeriv ℝ j u w'‖ ≤ 6 := fun j => by
    rcases j with _ | _ | j'
    · rw [norm_iteratedFDeriv_zero]
      have hw'lt : ‖w'‖ ≤ 1 / 12 := (mem_ball_zero_iff.mp hw').le
      exact (u.le_opNorm w').trans (by nlinarith [norm_nonneg w'])
    · rw [norm_iteratedFDeriv_one, u.fderiv]; exact huN
    · rw [norm_clm_iteratedFDeriv_succ_succ u j' w']; norm_num
  have hSecond : ‖iteratedFDeriv ℝ i (fun x => o2ScalarMulCLM σ M (u x) (vw2 x)) w'‖ ≤ 9000 := by
    refine hB.trans ?_
    have hSub4 : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖o2ScalarMulCLM σ M‖ * ‖iteratedFDeriv ℝ j u w'‖ *
            ‖iteratedFDeriv ℝ (i - j) vw2 w'‖ ≤
          (if i ≤ 3 ∧ j ≤ 1 then 3 * 1 * 6 * 120 else 0) := by
      intro j _
      by_cases hj : j ≤ 1
      · by_cases hi : i ≤ 3
        · simp only [hi, hj, and_self, ↓reduceIte]
          have hCh : (i.choose j : ℝ) ≤ 3 := by interval_cases i <;> interval_cases j <;> norm_num
          have hvj := hvw2B (i - j) w' hw'
          have huj := huB j
          gcongr
        · have hni : 3 ≤ i - j := by omega
          simp only [hi, false_and, ↓reduceIte]
          have hz : ‖iteratedFDeriv ℝ (i - j) vw2 w'‖ = 0 := by
            rw [hvw2_zero hni]
            exact norm_zero (E := WindowPerturbation σ M [×(i - j)]→L[ℝ] CylinderO2Scalar σ M)
          rw [hz, mul_zero]
      · obtain ⟨r, hr⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
        have hfalse : ¬ (i ≤ 3 ∧ j ≤ 1) := fun h => hj h.2
        simp only [hfalse, ↓reduceIte]
        rw [hr, norm_clm_iteratedFDeriv_succ_succ u r w', mul_zero, zero_mul]
    refine (Finset.sum_le_sum hSub4).trans ?_
    by_cases hi : i ≤ 3
    · have hSplit : Finset.sum (Finset.range (i + 1)) (fun j => if i ≤ 3 ∧ j ≤ 1 then (3 * 1 * 6 * 120 : ℝ) else 0) ≤
          (Finset.range 2).sum (fun _ => (3 * 1 * 6 * 120 : ℝ)) := by
        have hSub : ∀ j ∈ Finset.range (i + 1),
            (if i ≤ 3 ∧ j ≤ 1 then (3 * 1 * 6 * 120 : ℝ) else 0) ≤
              (if j ∈ Finset.range 2 then (3 * 1 * 6 * 120 : ℝ) else 0) := fun j _ => by
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; apply h2; exact Finset.mem_range.mpr (by omega)
          · positivity
          · exact le_rfl
        refine (Finset.sum_le_sum hSub).trans ?_
        rw [Finset.sum_ite_mem, Finset.inter_comm]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => by norm_num)
      refine hSplit.trans (by norm_num)
    · refine (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)).trans (by norm_num)
      simp [hi]
  have hAdd := norm_iteratedFDeriv_add (hvw2A w' hw').contDiffAt
    ((analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) hvw2A) w' hw').contDiffAt
    (m := i) le_top
  exact hAdd.trans (add_le_add (hvw2B i w' hw') hSecond)

private theorem norm_axLoad_t2_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (axLoadT2 (M := M) hσ₀ hσ₁) w‖ ≤
      Finset.sum (Finset.range (m + 1)) fun i =>
        (m.choose i : ℝ) * (120 + 9000) * (Nat.factorial (m - i) : ℝ) *
          (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) *
          (72 : ℝ) ^ (m - i) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let vw2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (w2 w')
  let uw2v : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' =>
    vw2 w' + o2ScalarMulCLM σ M (u w') (vw2 w')
  have hvw2A : AnalyticOnNhd ℝ vw2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (w2.analyticOnNhd s)
  have huw2vA : AnalyticOnNhd ℝ uw2v s :=
    hvw2A.add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) hvw2A)
  exact norm_iteratedFDeriv_mulSupp_v2_comp_le hσ₀ hσ₁ (by norm_num) huw2vA
    (fun i w' hw' => norm_axLoad_uw2v_le hσ₀ hσ₁ i hw')
    (oneAddRpowUnbounded (-3 / 2)) (oneAddRpowUnbounded_analyticOnNhd (-3 / 2))
    (oneAddRpowBound_nonneg (-3 / 2))
    (fun j u' hu' => norm_iteratedFDeriv_oneAddRpowUnbounded_le (-3 / 2) j hu') m hw

private theorem norm_axLoad_t3_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (e : ℝ) (m : ℕ) {w : WindowPerturbation σ M} (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (axLoadT3 (M := M) hσ₀ hσ₁ e) w‖ ≤
      (1 + |e|) * (3 * (6 + 200)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  have huN : ‖u‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hvN : ‖v‖ ≤ 6 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  let uv : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => v w' + o2ScalarMulCLM σ M (u w') (v w')
  have huvA : AnalyticOnNhd ℝ uv s :=
    (v.analyticOnNhd s).add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) (v.analyticOnNhd s))
  have hvB : ‖iteratedFDeriv ℝ m v w‖ ≤ 6 := by
    rcases m with _ | _ | m'
    · rw [norm_iteratedFDeriv_zero]
      exact (v.le_opNorm w).trans (by nlinarith [norm_nonneg w, (mem_ball_zero_iff.mp hw).le])
    · rw [norm_iteratedFDeriv_one, v.fderiv]; exact hvN
    · rw [norm_clm_iteratedFDeriv_succ_succ v _ w]; norm_num
  have huvB : ‖iteratedFDeriv ℝ m uv w‖ ≤ 6 + 200 := by
    have hAdd := norm_iteratedFDeriv_add ((v.contDiff (n := ⊤)).contDiffAt (x := w))
      ((analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd univ) (v.analyticOnNhd univ)) w (mem_univ w)).contDiffAt
      (m := m) le_top
    have hProd : ‖iteratedFDeriv ℝ m (fun w' => o2ScalarMulCLM σ M (u w') (v w')) w‖ ≤ 200 :=
      (norm_iteratedFDeriv_bilin_clm_le u huN v hvN m hw).trans (by norm_num)
    exact hAdd.trans (add_le_add hvB hProd)
  have hSm : axLoadT3 (M := M) hσ₀ hσ₁ e =
      (((3 * e - 1 : ℝ) • ContinuousLinearMap.id ℝ (CylinderO2Scalar σ M)) ∘ uv) := rfl
  rw [hSm]
  have hC := norm_iteratedFDeriv_clm_comp_le ((3 * e - 1 : ℝ) • ContinuousLinearMap.id ℝ (CylinderO2Scalar σ M))
    hs (huvA.contDiffOn hs.uniqueDiffOn) hw (n := m)
  have hN : ‖(3 * e - 1 : ℝ) • ContinuousLinearMap.id ℝ (CylinderO2Scalar σ M)‖ ≤ 3 * (1 + |e|) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |3 * e - 1| * ‖ContinuousLinearMap.id ℝ (CylinderO2Scalar σ M)‖
          ≤ (3 * |e| + 1) * 1 := mul_le_mul
            ((abs_sub_le (3 * e) 0 1).trans (by rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num), abs_one]))
            ContinuousLinearMap.norm_id_le (by positivity) (by positivity)
      _ ≤ 3 * (1 + |e|) := by linarith [abs_nonneg e]
  refine hC.trans ?_
  calc
    ‖(3 * e - 1 : ℝ) • ContinuousLinearMap.id ℝ (CylinderO2Scalar σ M)‖ * ‖iteratedFDeriv ℝ m uv w‖
        ≤ (3 * (1 + |e|)) * (6 + 200) := mul_le_mul hN huvB (by positivity) (by positivity)
    _ = (1 + |e|) * (3 * (6 + 200)) := by ring

private theorem axLoadT1_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (axLoadT1 (M := M) hσ₀ hσ₁) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' =>
    o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (v w') (v w'))
  have hv2UA : AnalyticOnNhd ℝ v2U s :=
    ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (v.analyticOnNhd s) (v.analyticOnNhd s))
      (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  exact analyticOnNhd_bilin (mulSuppByUnbounded σ M)
    (v.analyticOnNhd s) ((oneAddRpowUnbounded_analyticOnNhd (-1 / 2)).comp hv2UA hv2Map)

private theorem axLoadT2_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    AnalyticOnNhd ℝ (axLoadT2 (M := M) hσ₀ hσ₁) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  let w2 := w2CylO2 (M := M) hσ₀
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w' =>
    o2ScalarToUnbounded σ M (o2ScalarMulCLM σ M (v w') (v w'))
  have hv2UA : AnalyticOnNhd ℝ v2U s :=
    ((o2ScalarToUnbounded σ M).analyticOnNhd _).comp
      (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (v.analyticOnNhd s) (v.analyticOnNhd s))
      (mapsTo_univ _ _)
  have hv2Map : MapsTo v2U s (Metric.ball 0 1) := fun w' hw' => by
    rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
    change ‖vSqCyl hσ₀ hσ₁ w'‖ < 1
    exact (norm_vSqCyl_lt_half (hσ₀ := hσ₀) (hσ₁ := hσ₁) hw').trans (by norm_num)
  let vw2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' => o2ScalarMulCLM σ M (v w') (w2 w')
  let uw2v : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w' =>
    vw2 w' + o2ScalarMulCLM σ M (u w') (vw2 w')
  have hvw2A : AnalyticOnNhd ℝ vw2 s := analyticOnNhd_bilin (o2ScalarMulCLM σ M)
    (v.analyticOnNhd s) (w2.analyticOnNhd s)
  have huw2vA : AnalyticOnNhd ℝ uw2v s :=
    hvw2A.add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) hvw2A)
  exact analyticOnNhd_bilin (mulSuppByUnbounded σ M)
    huw2vA ((oneAddRpowUnbounded_analyticOnNhd (-3 / 2)).comp hv2UA hv2Map)

private theorem axLoadT3_analyticOnNhd {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (e : ℝ) :
    AnalyticOnNhd ℝ (axLoadT3 (M := M) hσ₀ hσ₁ e) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀ hσ₁
  let v := vCylO2 (M := M) hσ₀ hσ₁
  have huvA : AnalyticOnNhd ℝ (fun w' => v w' + o2ScalarMulCLM σ M (u w') (v w')) s :=
    (v.analyticOnNhd s).add (analyticOnNhd_bilin (o2ScalarMulCLM σ M) (u.analyticOnNhd s) (v.analyticOnNhd s))
  exact analyticOnNhd_const.smul huvA

private theorem norm_axLoadCyl_iteratedFDeriv_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (e : ℝ) (m : ℕ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (axLoadCylO2 (M := M) hσ₀ hσ₁ e) w‖ ≤ (1 + |e|) * axLoadDerivBound m := by
  have ht1A := axLoadT1_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht2A := axLoadT2_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht3A := axLoadT3_analyticOnNhd (M := M) hσ₀ hσ₁ e
  have ht1B := norm_axLoad_t1_le hσ₀ hσ₁ m hw
  have ht2B := norm_axLoad_t2_le hσ₀ hσ₁ m hw
  have ht3B := norm_axLoad_t3_le hσ₀ hσ₁ e m hw
  have hSub := norm_iteratedFDeriv_sub (ht1A w hw).contDiffAt (ht2A w hw).contDiffAt (m := m) le_top
  have hAdd := norm_iteratedFDeriv_add ((ht1A.sub ht2A) w hw).contDiffAt (ht3A w hw).contDiffAt (m := m) le_top
  rw [axLoadCylO2_eq]
  have h1e : 1 ≤ 1 + |e| := le_add_of_nonneg_right (abs_nonneg e)
  have ht1_le : ‖iteratedFDeriv ℝ m (axLoadT1 (M := M) hσ₀ hσ₁) w‖ ≤ (1 + |e|) * Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * 6 * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j) * (72 : ℝ) ^ (m - i) :=
    ht1B.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => by
      have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-1 / 2) j :=
        Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-1 / 2) j
      positivity) h1e)
  have ht2_le : ‖iteratedFDeriv ℝ m (axLoadT2 (M := M) hσ₀ hσ₁) w‖ ≤ (1 + |e|) * Finset.sum (Finset.range (m + 1)) fun i =>
      (m.choose i : ℝ) * (120 + 9000) * (Nat.factorial (m - i) : ℝ) *
        (Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j) * (72 : ℝ) ^ (m - i) :=
    ht2B.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => by
      have hS : 0 ≤ Finset.sum (Finset.range (m - i + 1)) fun j => oneAddRpowBound (-3 / 2) j :=
        Finset.sum_nonneg fun j _ => oneAddRpowBound_nonneg (-3 / 2) j
      positivity) h1e)
  rw [axLoadDerivBound, mul_add, mul_add]
  exact hAdd.trans (add_le_add (hSub.trans (add_le_add ht1_le ht2_le)) ht3B)

private theorem norm_axLoadProf_iteratedFDeriv_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (e : ℝ) (m : ℕ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) :
    ‖iteratedFDeriv ℝ m (axLoadProf (M := M) hσ₀ hσ₁ e) w‖ ≤
      2 * (1 + |e|) * axLoadDerivBound m := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  have ht1A := axLoadT1_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht2A := axLoadT2_analyticOnNhd (M := M) hσ₀ hσ₁
  have ht3A := axLoadT3_analyticOnNhd (M := M) hσ₀ hσ₁ e
  have hCylCD : ContDiffOn ℝ (⊤ : ℕ∞) (axLoadCylO2 (M := M) hσ₀ hσ₁ e) s := by
    rw [axLoadCylO2_eq]
    exact ((ht1A.sub ht2A).add ht3A).contDiffOn hs.uniqueDiffOn
  let gCyl : WindowPerturbation σ M → O2Scalar σ M := fun w' =>
    toO2ScalarCLM σ M (axLoadCylO2 (M := M) hσ₀ hσ₁ e w')
  have hgCD : ContDiffOn ℝ (⊤ : ℕ∞) gCyl s :=
    ((toO2ScalarCLM σ M).contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn hCylCD
  change ‖iteratedFDeriv ℝ m (fun w' => o2ScalarToSupp0O2 (M := M) hσ₀ (gCyl w')) w‖ ≤ _
  have hOuter2 := norm_iteratedFDeriv_clm_comp_of_le (o2ScalarToSupp0O2 (M := M) hσ₀) (by norm_num)
    (norm_o2ScalarToSupp0O2_apply_le (M := M) hσ₀) hs hgCD hw (n := m)
  have hOuter1 := norm_iteratedFDeriv_clm_comp_of_le (toO2ScalarCLM σ M) zero_le_one
    (fun c => by rw [one_mul, toO2ScalarCLM_norm_eq]) hs hCylCD hw (n := m)
  rw [one_mul] at hOuter1
  exact ((hOuter2.trans (mul_le_mul_of_nonneg_left hOuter1 (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (norm_axLoadCyl_iteratedFDeriv_le hσ₀ hσ₁ e m hw) (by norm_num))).trans_eq
    (by ring)

private theorem Load_analyticOnNhd_and_bound {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) (e : ℝ) :
    AnalyticOnNhd ℝ (Load (M := M) hσ₀ hσ₁ hM e) (Metric.ball (0 : WindowPerturbation σ M) (1 / 12)) ∧
      ∀ (m : ℕ), ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (1 / 12),
        ‖iteratedFDeriv ℝ m (Load (M := M) hσ₀ hσ₁ hM e) w‖ ≤
          2 * (1 + |e|) * (radLoadDerivBound m + axLoadDerivBound m) := by
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  have hs : IsOpen s := Metric.isOpen_ball
  have hAxSub := analyticOnNhd_subtype_of_zero_int hM hs (axLoadProf_analyticOnNhd hσ₀ hσ₁ e)
    (fun w hw => axLoadCylO2_zero_mean_of_lt hσ₀ hσ₁ hM e (by simpa only [s, Metric.mem_ball, dist_zero_right] using hw))
    (axLoadO2 hσ₀ hσ₁ hM e)
    (fun w hw => by
      have hw' : ‖w‖ < 1 / 12 := by simpa only [s, Metric.mem_ball, dist_zero_right] using hw
      dsimp only [axLoadO2]
      simp only [hw', ↓reduceDIte]
      rfl)
  have hRadA := radLoadProf_analyticOnNhd (M := M) hσ₀ hσ₁
  have hAnal : AnalyticOnNhd ℝ (Load (M := M) hσ₀ hσ₁ hM e) s :=
    (((injGrCLM σ M).analyticOnNhd _).comp hRadA (mapsTo_univ _ _)).add
      (((injGzCLM σ M).analyticOnNhd _).comp hAxSub.1 (mapsTo_univ _ _))
  refine ⟨hAnal, fun m w hw => ?_⟩
  have hAdd := norm_iteratedFDeriv_add
    ((((injGrCLM σ M).analyticOnNhd _).comp hRadA (mapsTo_univ _ _)) w hw).contDiffAt
    ((((injGzCLM σ M).analyticOnNhd _).comp hAxSub.1 (mapsTo_univ _ _)) w hw).contDiffAt (m := m) le_top
  have hL1 := norm_iteratedFDeriv_clm_comp_le (injGrCLM σ M) hs (hRadA.contDiffOn hs.uniqueDiffOn) hw (n := m)
  have hL2 := norm_iteratedFDeriv_clm_comp_le (injGzCLM σ M) hs (hAxSub.1.contDiffOn hs.uniqueDiffOn) hw (n := m)
  have hN1 : ‖injGrCLM σ M‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hN2 : ‖injGzCLM σ M‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hR := norm_radLoadProf_iteratedFDeriv_le hσ₀ hσ₁ m hw
  have hA := (hAxSub.2 m w hw).le.trans (norm_axLoadProf_iteratedFDeriv_le hσ₀ hσ₁ e m hw)
  have h1e : 1 ≤ 1 + |e| := le_add_of_nonneg_right (abs_nonneg e)
  have hR_le : ‖iteratedFDeriv ℝ m (injGrCLM σ M ∘ radLoadProf hσ₀ hσ₁) w‖ ≤
      2 * (1 + |e|) * radLoadDerivBound m := by
    have h1 := hL1.trans (mul_le_mul hN1 hR (by positivity) zero_le_one)
    rw [one_mul] at h1
    exact h1.trans (by nlinarith [radLoadDerivBound_nonneg m])
  have hA_le : ‖iteratedFDeriv ℝ m (injGzCLM σ M ∘ axLoadO2 hσ₀ hσ₁ hM e) w‖ ≤
      2 * (1 + |e|) * axLoadDerivBound m := by
    have h1 := hL2.trans (mul_le_mul hN2 hA (by positivity) zero_le_one)
    rw [one_mul] at h1
    exact h1
  change ‖iteratedFDeriv ℝ m (injGrCLM σ M ∘ radLoadProf hσ₀ hσ₁ +
    injGzCLM σ M ∘ axLoadO2 hσ₀ hσ₁ hM e) w‖ ≤ _
  exact hAdd.trans ((add_le_add hR_le hA_le).trans_eq (by ring))

/-! ## Section 3: Solution operator `solOp`, velocity operator `unitVelocityOp`, and polynomial derivative bounds -/

noncomputable def rOpConst (C_L : ℝ) : ℝ :=
  1 / (2 * max 1 (C_K_const * C_L) + 12)

theorem rOpConst_pos (C_L : ℝ) : 0 < rOpConst C_L := by
  unfold rOpConst
  have h1 : (0 : ℝ) < 2 * max 1 (C_K_const * C_L) + 12 := by
    linarith [le_max_left (1 : ℝ) (C_K_const * C_L)]
  exact one_div_pos.mpr h1

theorem perturbationRadius_rOpConst_le_lt (C_L M : ℝ) (hM : 1 ≤ M) :
    perturbationRadius (rOpConst C_L) M < 1 / 12 := by
  rw [perturbationRadius]
  have h1M : 1 ≤ (1 + M) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hInv : (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ h1M
  have hPos : 0 < rOpConst C_L := rOpConst_pos C_L
  have hLt : rOpConst C_L < 1 / 12 := by
    unfold rOpConst
    rw [one_div_lt_one_div (by linarith [le_max_left (1 : ℝ) (C_K_const * C_L)]) (by norm_num)]
    linarith [le_max_left (1 : ℝ) (C_K_const * C_L)]
  calc
    rOpConst C_L * (1 + M) ^ (-(3 / 2 : ℝ)) ≤ rOpConst C_L * 1 :=
      mul_le_mul_of_nonneg_left hInv hPos.le
    _ = rOpConst C_L := mul_one _
    _ < 1 / 12 := hLt

theorem norm_K_le_half_on_ball {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M)) :
    ‖K hσ₀ hσ₁ L w‖ ≤ 1 / 2 := by
  have hwlt : ‖w‖ < perturbationRadius (rOpConst L.C) M := by
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hw12 : ‖w‖ < 1 / 12 := hwlt.trans (perturbationRadius_rOpConst_le_lt L.C M hM)
  have hK := norm_K_le_of_lt hσ₀ hσ₁ hM L hw12
  have h1M_pos : 0 < 1 + M := by linarith
  have hProd : (1 + M) ^ (3 / 2 : ℝ) * (1 + M) ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add h1M_pos, add_neg_cancel, Real.rpow_zero]
  have hMax : C_K_const * L.C ≤ max 1 (C_K_const * L.C) := le_max_right _ _
  have hMaxPos : 0 < max 1 (C_K_const * L.C) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_le : rOpConst L.C ≤ 1 / (2 * max 1 (C_K_const * L.C)) := by
    unfold rOpConst
    rw [one_div_le_one_div (by linarith) (by positivity)]
    linarith
  calc
    ‖K hσ₀ hσ₁ L w‖ ≤ C_K_const * L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖w‖ := hK
    _ ≤ max 1 (C_K_const * L.C) * (1 + M) ^ (3 / 2 : ℝ) * perturbationRadius (rOpConst L.C) M := by
          gcongr
    _ = max 1 (C_K_const * L.C) * rOpConst L.C * ((1 + M) ^ (3 / 2 : ℝ) * (1 + M) ^ (-(3 / 2 : ℝ))) := by
          rw [perturbationRadius]; ring
    _ = max 1 (C_K_const * L.C) * rOpConst L.C := by rw [hProd, mul_one]
    _ ≤ max 1 (C_K_const * L.C) * (1 / (2 * max 1 (C_K_const * L.C))) := by gcongr
    _ = 1 / 2 := by field_simp [hMaxPos.ne']

noncomputable def solOp {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (L : LinearCylinderInverse σ M) (e : ℝ) (w : WindowPerturbation σ M) : O2Data σ M :=
  (Ring.inverse (1 + K hσ₀ hσ₁ L w)) (Load hσ₀ hσ₁ hM e w)

private theorem solOp_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (e : ℝ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M)) :
    solOp hσ₀ hσ₁ (by linarith) L e w + K hσ₀ hσ₁ L w (solOp hσ₀ hσ₁ (by linarith) L e w) =
      Load hσ₀ hσ₁ (by linarith) e w := by
  have hK : ‖K hσ₀ hσ₁ L w‖ ≤ 1 / 2 := norm_K_le_half_on_ball hσ₀ hσ₁ hM L hw
  have hUnit : IsUnit (1 + K hσ₀ hσ₁ L w) := by
    have hlt : ‖-(K hσ₀ hσ₁ L w)‖ < 1 := by rw [norm_neg]; linarith
    simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt
  have hMul : (1 + K hσ₀ hσ₁ L w) * Ring.inverse (1 + K hσ₀ hσ₁ L w) = 1 :=
    Ring.mul_inverse_cancel _ hUnit
  change ((1 + K hσ₀ hσ₁ L w) * Ring.inverse (1 + K hσ₀ hσ₁ L w)) (Load hσ₀ hσ₁ (by linarith) e w) =
    Load hσ₀ hσ₁ (by linarith) e w
  rw [hMul]
  rfl

noncomputable def wpToVel {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    WindowPerturbation σ M →L[ℝ] LineHolderProfile 1 σ :=
  (toVelocityCLM hσ₀ hσ₁).comp
    (LinearMap.mkContinuous
      ({ toFun := Subtype.val
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : WindowPerturbation σ M →ₗ[ℝ] LineHolderProfile 2 σ)
      1 (fun _ => by rw [one_mul]; rfl))

noncomputable def unitVelocityOp {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) (w : WindowPerturbation σ M) :
    LineHolderProfile 1 σ :=
  let e := backgroundStrain 1 T
  let y := solOp hσ₀ hσ₁ hM L e w
  wallOfO2 L y - lineMul1CLM hσ₀ hσ₁ (wpDerivToVel w) (axialOfO2 L y) -
    (e / 2) • (toVelocityCLM hσ₀ hσ₁ (oneProfile σ) + wpToVel hσ₀ hσ₁ w)

private def solDerivBound (m : ℕ) : ℝ :=
  Finset.sum (Finset.range (m + 1)) fun i =>
    (m.choose i : ℝ) *
      ((Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
        (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i) *
      (2 * (radLoadDerivBound (m - i) + axLoadDerivBound (m - i)))

private theorem solDerivBound_nonneg (m : ℕ) : 0 ≤ solDerivBound m := by
  unfold solDerivBound
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : 0 ≤ Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j :=
    Finset.sum_nonneg fun j _ => ringInverseBound_nonneg j
  have h2 := radLoadDerivBound_nonneg (m - i)
  have h3 := axLoadDerivBound_nonneg (m - i)
  positivity

private theorem solOp_analytic_and_bound {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (e : ℝ) :
    AnalyticOnNhd ℝ (solOp hσ₀.le hσ₁.le (by linarith) L e)
        (Metric.ball 0 (perturbationRadius (rOpConst L.C) M)) ∧
      ∀ (m : ℕ), ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M),
        ‖iteratedFDeriv ℝ m (solOp hσ₀.le hσ₁.le (by linarith) L e) w‖ ≤
          solDerivBound m * (1 + |e|) * (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m) := by
  let _ : Nontrivial (O2Data σ M) := nontrivial_o2Data hσ₀.le hσ₁.le (by linarith)
  let rM := perturbationRadius (rOpConst L.C) M
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 rM
  have hs : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball (0 : WindowPerturbation σ M) (1 / 12) := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    exact hw.trans (perturbationRadius_rOpConst_le_lt L.C M hM)
  have hKA : AnalyticOnNhd ℝ (K hσ₀.le hσ₁.le L) s :=
    (K_analyticOnNhd hσ₀.le hσ₁.le L).mono hs_sub
  have hKMap : MapsTo (K hσ₀.le hσ₁.le L) s (Metric.ball (0 : O2Data σ M →L[ℝ] O2Data σ M) 1) :=
    fun w hw => by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_K_le_half_on_ball hσ₀.le hσ₁.le hM L hw).trans_lt (by norm_num)
  have hInvA : AnalyticOnNhd ℝ (fun T : O2Data σ M →L[ℝ] O2Data σ M => Ring.inverse (1 + T))
      (Metric.ball 0 1) := fun T hT =>
    (hasFPowerSeriesOnBall_inverse_one_add ℝ (O2Data σ M →L[ℝ] O2Data σ M)).analyticAt_of_mem (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
      simpa [Metric.mem_ball, dist_zero_right] using hT)
  have hInvKA : AnalyticOnNhd ℝ (fun w => Ring.inverse (1 + K hσ₀.le hσ₁.le L w)) s :=
    hInvA.comp hKA hKMap
  have hLoad := Load_analyticOnNhd_and_bound hσ₀.le hσ₁.le (by linarith) e
  have hLoadA : AnalyticOnNhd ℝ (Load hσ₀.le hσ₁.le (by linarith) e) s := hLoad.1.mono hs_sub
  let evalB : (O2Data σ M →L[ℝ] O2Data σ M) →L[ℝ] O2Data σ M →L[ℝ] O2Data σ M :=
    ContinuousLinearMap.id ℝ (O2Data σ M →L[ℝ] O2Data σ M)
  have hSolA : AnalyticOnNhd ℝ (solOp hσ₀.le hσ₁.le (by linarith) L e) s :=
    analyticOnNhd_bilin evalB hInvKA hLoadA
  refine ⟨hSolA, fun m w hw => ?_⟩
  have hB := norm_iteratedFDeriv_bilin_le evalB hs hInvKA hLoadA hw (n := m)
  have hEvalN : ‖evalB‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine hB.trans ?_
  unfold solDerivBound
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hInvK_i : ‖iteratedFDeriv ℝ i (fun w' => Ring.inverse (1 + K hσ₀.le hσ₁.le L w')) w‖ ≤
      ((Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
        (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i) *
      (max 1 L.C) ^ i * (1 + M) ^ ((3 / 2 : ℝ) * i) := by
    let Ctot := Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j
    let KMax := max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)
    let D := KMax * max 1 L.C * (1 + M) ^ (3 / 2 : ℝ)
    have hKMax : 1 ≤ KMax := le_max_left _ _
    have hLMax : 1 ≤ max 1 L.C := le_max_left _ _
    have h1M : 1 ≤ (1 + M) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKMax hLMax) h1M
    have hComp := norm_iteratedFDerivWithin_comp_le (hInvA.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
      (hKA.contDiffOn hs.uniqueDiffOn) (n := i) (N := ⊤) le_top
      Metric.isOpen_ball.uniqueDiffOn hs.uniqueDiffOn hKMap hw
      (C := Ctot) (D := D)
      (fun j hj => by
        rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hKMap hw)]
        have hj_mem : j ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hKcl : K hσ₀.le hσ₁.le L w ∈ Metric.closedBall (0 : O2Data σ M →L[ℝ] O2Data σ M) (1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_K_le_half_on_ball hσ₀.le hσ₁.le hM L hw
        exact (norm_iteratedFDeriv_ringInverse_one_add_le_bound _ j hKcl).trans
          (Finset.single_le_sum (fun r _ => ringInverseBound_nonneg r) hj_mem))
      (fun j hj₁ hj₂ => by
        rw [iteratedFDerivWithin_of_isOpen j hs hw]
        have hj_mem : j ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂)
        have hKj := norm_iteratedFDeriv_K_le hσ₀.le hσ₁.le L j (hs_sub hw)
        have hK_le : KDerivBound j ≤ KMax :=
          (Finset.single_le_sum (fun r _ => KDerivBound_nonneg r) hj_mem).trans (le_max_right _ _)
        have hL_le : L.C ≤ max 1 L.C := le_max_right _ _
        have h1M_nn : 0 ≤ (1 + M) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
        have hDj : KDerivBound j * L.C * (1 + M) ^ (3 / 2 : ℝ) ≤ D :=
          mul_le_mul (mul_le_mul hK_le hL_le L.C_nonneg (by positivity)) le_rfl h1M_nn (by positivity)
        exact (hKj.trans hDj).trans (le_self_pow₀ hD1 (by omega)))
    have hPowEq : D ^ i = KMax ^ i * (max 1 L.C) ^ i * (1 + M) ^ ((3 / 2 : ℝ) * i) := by
      dsimp only [D]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + M) ^ (3 / 2 : ℝ)) i,
        ← Real.rpow_mul (by linarith), mul_comm (3 / 2 : ℝ) (i : ℝ)]
    rw [Function.comp_def, iteratedFDerivWithin_of_isOpen i hs hw, hPowEq] at hComp
    dsimp only [Ctot, KMax] at hComp
    refine hComp.trans_eq ?_
    ring
  have hLoad_mi := hLoad.2 (m - i) w (hs_sub hw)
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›)
  have hL_pow : (max 1 L.C) ^ i ≤ (max 1 L.C) ^ m :=
    pow_le_pow_right₀ (le_max_left 1 L.C) hi_le
  have h1M_pow : (1 + M) ^ ((3 / 2 : ℝ) * i) ≤ (1 + M) ^ ((3 / 2 : ℝ) * m) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr)
  have hInvK_le : ‖iteratedFDeriv ℝ i (fun w' => Ring.inverse (1 + K hσ₀.le hσ₁.le L w')) w‖ ≤
      ((Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
        (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i) *
      (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m) := by
    refine hInvK_i.trans ?_
    have hF1 : 0 ≤ (Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
        (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i := by
      have hS := Finset.sum_nonneg (s := Finset.range (i + 1)) fun j _ => ringInverseBound_nonneg j
      have hM1 : (0 : ℝ) ≤ max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j) :=
        le_trans zero_le_one (le_max_left _ _)
      positivity
    gcongr
  have hS_nn : 0 ≤ Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j :=
    Finset.sum_nonneg fun j _ => ringInverseBound_nonneg j
  have hM1_nn : (0 : ℝ) ≤ max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j) :=
    le_trans zero_le_one (le_max_left _ _)
  calc
    (m.choose i : ℝ) * ‖evalB‖ *
        ‖iteratedFDeriv ℝ i (fun w' => Ring.inverse (1 + K hσ₀.le hσ₁.le L w')) w‖ *
        ‖iteratedFDeriv ℝ (m - i) (Load hσ₀.le hσ₁.le (by linarith) e) w‖
        ≤ (m.choose i : ℝ) * 1 *
            (((Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
              (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i) *
              (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m)) *
            (2 * (1 + |e|) * (radLoadDerivBound (m - i) + axLoadDerivBound (m - i))) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hEvalN (Nat.cast_nonneg _)) hInvK_le
              (by positivity) (by positivity))
            hLoad_mi (by positivity) (by positivity)
    _ = ((m.choose i : ℝ) *
          ((Nat.factorial i : ℝ) * (Finset.sum (Finset.range (i + 1)) fun j => ringInverseBound j) *
            (max 1 (Finset.sum (Finset.range (i + 1)) fun j => KDerivBound j)) ^ i) *
          (2 * (radLoadDerivBound (m - i) + axLoadDerivBound (m - i)))) *
          (1 + |e|) * (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m) := by ring

noncomputable def unitVelocityDerivBound (m : ℕ) : ℝ :=
  (4 / 3 : ℝ) * solDerivBound m +
    9 * Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * (3 * (1 / 12 : ℝ) + 3) * ((4 / 3 : ℝ) * solDerivBound (m - i))) +
    6

theorem unitVelocityDerivBound_nonneg (m : ℕ) : 0 ≤ unitVelocityDerivBound m := by
  unfold unitVelocityDerivBound
  have hs1 : 0 ≤ solDerivBound m := solDerivBound_nonneg m
  have hs2 : 0 ≤ Finset.sum (Finset.range (m + 1)) (fun i =>
      (m.choose i : ℝ) * (3 * (1 / 12 : ℝ) + 3) * ((4 / 3 : ℝ) * solDerivBound (m - i))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (mul_nonneg (by norm_num) (solDerivBound_nonneg _))
  positivity

theorem unitVelocityOp_analytic_and_deriv_bound {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) :
    AnalyticOnNhd ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (Metric.ball 0 (perturbationRadius (rOpConst L.C) M)) ∧
      ∀ (m : ℕ), 1 ≤ m →
        ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M),
          ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
            unitVelocityDerivBound m * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
  let rM := perturbationRadius (rOpConst L.C) M
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 rM
  have hs : IsOpen s := Metric.isOpen_ball
  let e := backgroundStrain 1 T
  have hSol := solOp_analytic_and_bound hσ₀ hσ₁ hM L e
  let yFun := solOp hσ₀.le hσ₁.le (by linarith) L e
  have hWallA : AnalyticOnNhd ℝ (fun w => wallOfO2 L (yFun w)) s :=
    ((wallOfO2 L).analyticOnNhd _).comp hSol.1 (mapsTo_univ _ _)
  have hAxA : AnalyticOnNhd ℝ (fun w => axialOfO2 L (yFun w)) s :=
    ((axialOfO2 L).analyticOnNhd _).comp hSol.1 (mapsTo_univ _ _)
  have hMulA : AnalyticOnNhd ℝ (fun w => lineMul1CLM hσ₀.le hσ₁.le (wpDerivToVel w) (axialOfO2 L (yFun w))) s :=
    analyticOnNhd_bilin (lineMul1CLM hσ₀.le hσ₁.le) (wpDerivToVel.analyticOnNhd s) hAxA
  have hLinA : AnalyticOnNhd ℝ (fun w : WindowPerturbation σ M =>
      (e / 2) • (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel hσ₀.le hσ₁.le w)) s :=
    analyticOnNhd_const.smul (analyticOnNhd_const.add ((wpToVel hσ₀.le hσ₁.le).analyticOnNhd s))
  have hUnitA : AnalyticOnNhd ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) s :=
    (hWallA.sub hMulA).sub hLinA
  refine ⟨hUnitA, fun m hm w hw => ?_⟩
  have hWallN : ‖wallOfO2 L‖ ≤ (max 1 L.C) * (1 + M) ^ (3 / 2 : ℝ) := by
    have h1 := norm_wallOfO2_le L
    have h3 : ‖wallOfO2 L‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
      h1.trans ((le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
          (add_nonneg (norm_nonneg L.linGrad) (norm_nonneg L.linPress)) le_rfl)
          (norm_nonneg L.linAxialWallDefect)).trans L.op_bound)
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
  have hAxN : ‖axialOfO2 L‖ ≤ (max 1 L.C) * (1 + M) ^ (3 / 2 : ℝ) := by
    have h1 := norm_axialOfO2_le L
    have h3 : ‖axialOfO2 L‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
      h1.trans ((le_add_of_nonneg_of_le
          (add_nonneg (add_nonneg (norm_nonneg L.linGrad) (norm_nonneg L.linPress))
            (norm_nonneg L.linWallTrace)) le_rfl).trans L.op_bound)
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
  have he_le : 1 + |e| ≤ (4 / 3 : ℝ) * (1 + |T|) := by
    dsimp [e]; rw [backgroundStrain]
    have habs : |(T - 1) / (3 * 1 ^ 2)| ≤ (|T| + 1) / 3 := by
      rw [one_pow, mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact div_le_div_of_nonneg_right
        ((abs_sub_le T 0 1).trans (by rw [sub_zero, zero_sub, abs_neg, abs_one])) (by norm_num)
    linarith [abs_nonneg T]
  have hWpToVelN : ‖wpToVel (M := M) hσ₀.le hσ₁.le‖ ≤ 6 := by
    refine (opNorm_comp_le _ _).trans ?_
    calc
      ‖toVelocityCLM hσ₀.le hσ₁.le‖ * ‖LinearMap.mkContinuous _ 1 _‖
          ≤ 6 * 1 := mul_le_mul (norm_toVelocityCLM_le hσ₀.le hσ₁.le)
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (by positivity) (by norm_num)
      _ = 6 := mul_one 6
  have hwlt : ‖w‖ < 1 / 12 := (by simpa only [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < rM).trans
    (perturbationRadius_rOpConst_le_lt L.C M hM)
  have hWallB : ‖iteratedFDeriv ℝ m (fun w' => wallOfO2 L (yFun w')) w‖ ≤
      ((4 / 3 : ℝ) * solDerivBound m) * (1 + |T|) * (max 1 L.C) ^ (m + 1) *
        (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
    have hL := norm_iteratedFDeriv_clm_comp_le (wallOfO2 L) hs (hSol.1.contDiffOn hs.uniqueDiffOn) hw (n := m)
    have hY := hSol.2 m w hw
    calc
      ‖iteratedFDeriv ℝ m (fun w' => wallOfO2 L (yFun w')) w‖
          ≤ ‖wallOfO2 L‖ * ‖iteratedFDeriv ℝ m yFun w‖ := hL
      _ ≤ ((max 1 L.C) * (1 + M) ^ (3 / 2 : ℝ)) *
            (solDerivBound m * (1 + |e|) * (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m)) :=
          mul_le_mul hWallN hY (by positivity) (by positivity)
      _ ≤ ((max 1 L.C) * (1 + M) ^ (3 / 2 : ℝ)) *
            (solDerivBound m * ((4 / 3 : ℝ) * (1 + |T|)) * (max 1 L.C) ^ m * (1 + M) ^ ((3 / 2 : ℝ) * m)) := by
          gcongr; exact solDerivBound_nonneg m
      _ = ((4 / 3 : ℝ) * solDerivBound m) * (1 + |T|) * (max 1 L.C) ^ (m + 1) *
            (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
          rw [pow_succ', show (3 / 2 : ℝ) * (↑m + 1) = (3 / 2 : ℝ) + (3 / 2 : ℝ) * ↑m by ring,
            Real.rpow_add (by linarith)]
          ring
  have hMulB : ‖iteratedFDeriv ℝ m (fun w' => lineMul1CLM hσ₀.le hσ₁.le (wpDerivToVel w') (axialOfO2 L (yFun w'))) w‖ ≤
      (9 * Finset.sum (Finset.range (m + 1)) (fun i =>
        (m.choose i : ℝ) * (3 * (1 / 12 : ℝ) + 3) * ((4 / 3 : ℝ) * solDerivBound (m - i)))) *
        (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
    have hB := norm_iteratedFDeriv_bilin_le (lineMul1CLM hσ₀.le hσ₁.le) hs
      (wpDerivToVel.analyticOnNhd s) hAxA hw (n := m)
    have hN : ‖lineMul1CLM hσ₀.le hσ₁.le‖ ≤ 9 := norm_lineMul1CLM_le hσ₀.le hσ₁.le
    refine hB.trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hW := norm_iteratedFDeriv_linearBound wpDerivToVel norm_wpDerivToVel_le i hwlt.le
    have hAx_ni : ‖iteratedFDeriv ℝ (m - i) (fun w' => axialOfO2 L (yFun w')) w‖ ≤
        ((4 / 3 : ℝ) * solDerivBound (m - i)) * (1 + |T|) * (max 1 L.C) ^ (m + 1) *
          (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
      have hL := norm_iteratedFDeriv_clm_comp_le (axialOfO2 L) hs (hSol.1.contDiffOn hs.uniqueDiffOn) hw (n := m - i)
      have hY := hSol.2 (m - i) w hw
      have hPowL : (max 1 L.C) ^ (m - i + 1) ≤ (max 1 L.C) ^ (m + 1) :=
        pow_le_pow_right₀ (le_max_left 1 L.C) (by omega)
      have hPowM : (1 + M) ^ ((3 / 2 : ℝ) * ((m - i : ℕ) + 1)) ≤ (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (show m - i + 1 ≤ m + 1 by omega)) (by norm_num))
      calc
        _ ≤ ((max 1 L.C) * (1 + M) ^ (3 / 2 : ℝ)) *
              (solDerivBound (m - i) * ((4 / 3 : ℝ) * (1 + |T|)) * (max 1 L.C) ^ (m - i) *
                (1 + M) ^ ((3 / 2 : ℝ) * ((m - i : ℕ) : ℝ))) := by
              refine hL.trans (mul_le_mul hAxN
                (hY.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left he_le (solDerivBound_nonneg _))
                    (by positivity))
                  (by positivity)))
                (by positivity) (by positivity))
        _ = ((4 / 3 : ℝ) * solDerivBound (m - i)) * (1 + |T|) * (max 1 L.C) ^ (m - i + 1) *
              (1 + M) ^ ((3 / 2 : ℝ) * ((m - i : ℕ) + 1)) := by
              rw [pow_succ', show (3 / 2 : ℝ) * (↑(m - i) + 1) = (3 / 2 : ℝ) + (3 / 2 : ℝ) * ↑(m - i) by ring,
                Real.rpow_add (by linarith)]
              ring
        _ ≤ _ := by
              have hnn : 0 ≤ ((4 / 3 : ℝ) * solDerivBound (m - i)) * (1 + |T|) :=
                mul_nonneg (mul_nonneg (by norm_num) (solDerivBound_nonneg _)) (by positivity)
              gcongr
    calc
      (m.choose i : ℝ) * ‖lineMul1CLM hσ₀.le hσ₁.le‖ * ‖iteratedFDeriv ℝ i wpDerivToVel w‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun w' => axialOfO2 L (yFun w')) w‖
          ≤ (m.choose i : ℝ) * 9 * (3 * (1 / 12 : ℝ) + 3) *
              (((4 / 3 : ℝ) * solDerivBound (m - i)) * (1 + |T|) * (max 1 L.C) ^ (m + 1) *
                (1 + M) ^ ((3 / 2 : ℝ) * (m + 1))) := by gcongr
      _ = 9 * ((m.choose i : ℝ) * (3 * (1 / 12 : ℝ) + 3) * ((4 / 3 : ℝ) * solDerivBound (m - i))) *
            (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by ring
  have hLinB : ‖iteratedFDeriv ℝ m (fun w' : WindowPerturbation σ M =>
      (e / 2) • (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel hσ₀.le hσ₁.le w')) w‖ ≤
      6 * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by
    have hEqF : (fun w' : WindowPerturbation σ M =>
        (e / 2) • (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel hσ₀.le hσ₁.le w')) =
        (fun _ => (e / 2) • toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ)) +
          ⇑((e / 2 : ℝ) • wpToVel (M := M) hσ₀.le hσ₁.le) := by
      ext1 w'; simp [smul_add]
    rw [hEqF]
    have hAdd := norm_iteratedFDeriv_add
      (contDiffAt_const (x := w) (c := (e / 2) • toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ)))
      ((((e / 2 : ℝ) • wpToVel (M := M) hσ₀.le hσ₁.le).contDiff (n := ⊤)).contDiffAt (x := w))
      (m := m) le_top
    refine hAdd.trans ?_
    have hm_pos : m ≠ 0 := by omega
    have hC0 : iteratedFDeriv ℝ m (fun _ : WindowPerturbation σ M =>
        (e / 2) • toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ)) w = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hm_pos ((e / 2) • toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ))) w
    have h0n : ‖(0 : WindowPerturbation σ M [×m]→L[ℝ] LineHolderProfile 1 σ)‖ = 0 :=
      ContinuousMultilinearMap.opNorm_zero
    rw [hC0, h0n, zero_add]
    have hL : ‖iteratedFDeriv ℝ m (((e / 2 : ℝ) • wpToVel (M := M) hσ₀.le hσ₁.le)) w‖ ≤
        6 * (1 + |T|) := by
      rcases m with _ | _ | m'
      · omega
      · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        have he2 : |e / 2| ≤ 1 + |T| := by
          dsimp [e]; rw [backgroundStrain, one_pow, mul_one, abs_div, abs_div,
            show |(3 : ℝ)| = 3 by norm_num, show |(2 : ℝ)| = 2 by norm_num]
          have hT_nn : 0 ≤ |T| := abs_nonneg T
          have : |T - 1| ≤ |T| + 1 := (abs_sub _ _).trans (by norm_num)
          linarith
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u' => ?_
        change ‖(e / 2) • wpToVel (M := M) hσ₀.le hσ₁.le u'‖ ≤ 6 * (1 + |T|) * ‖u'‖
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |e / 2| * ‖wpToVel (M := M) hσ₀.le hσ₁.le u'‖
              ≤ (1 + |T|) * (6 * ‖u'‖) :=
                mul_le_mul he2 ((wpToVel (M := M) hσ₀.le hσ₁.le).le_opNorm u' |>.trans
                  (mul_le_mul_of_nonneg_right hWpToVelN (norm_nonneg u')))
                  (norm_nonneg _) (by positivity)
          _ = 6 * (1 + |T|) * ‖u'‖ := by ring
      · rw [norm_clm_iteratedFDeriv_succ_succ ((e / 2 : ℝ) • wpToVel (M := M) hσ₀.le hσ₁.le) _ w]
        positivity
    have hPowL1 : 1 ≤ (max 1 L.C) ^ (m + 1) := one_le_pow₀ (le_max_left 1 L.C)
    have hPowM1 : 1 ≤ (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc
      _ ≤ 6 * (1 + |T|) := hL
      _ ≤ (6 * (1 + |T|)) * ((max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1))) :=
            le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hPowL1 hPowM1)
      _ = 6 * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) := by ring
  have hU1 := norm_iteratedFDeriv_sub (hWallA w hw).contDiffAt (hMulA w hw).contDiffAt (m := m) le_top
  have hU2 := norm_iteratedFDeriv_sub ((hWallA.sub hMulA) w hw).contDiffAt (hLinA w hw).contDiffAt
    (m := m) le_top
  change ‖iteratedFDeriv ℝ m ((fun w' => wallOfO2 L (yFun w')) -
    (fun w' => lineMul1CLM hσ₀.le hσ₁.le (wpDerivToVel w') (axialOfO2 L (yFun w'))) -
    (fun w' => (e / 2) • (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel hσ₀.le hσ₁.le w'))) w‖ ≤ _
  exact (hU2.trans (add_le_add (hU1.trans (add_le_add hWallB hMulB)) hLinB)).trans_eq
    (by dsimp only [unitVelocityDerivBound]; ring)

theorem unitVelocityOp_deriv_bound_explicit {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M)) :
    ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
      unitVelocityDerivBound m * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) :=
  (unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).2 m hm w hw

theorem unitVelocityOp_uniform_deriv_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧
      ∀ {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
        (L : LinearCylinderInverse σ M) (T : ℝ),
        ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M),
          ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
            C_m * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) :=
  ⟨unitVelocityDerivBound m, unitVelocityDerivBound_nonneg m,
    fun hσ₀ hσ₁ hM L T _ hw => unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T hm hw⟩

theorem unitVelocityOp_analytic_and_bound {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) :
    AnalyticOnNhd ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (Metric.ball 0 (perturbationRadius (rOpConst L.C) M)) ∧
      ∀ (m : ℕ), 1 ≤ m →
        ∃ C_m : ℝ, 0 ≤ C_m ∧
          ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M),
            ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
              C_m * (1 + |T|) * (max 1 L.C) ^ (m + 1) * (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) :=
  ⟨(unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).1, fun m hm =>
    ⟨unitVelocityDerivBound m, unitVelocityDerivBound_nonneg m, fun _ hw =>
      unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T hm hw⟩⟩

@[simp] theorem gradOfO2_apply {σ M : ℝ} (L : LinearCylinderInverse σ M) (y : O2Data σ M) :
    gradOfO2 L y = L.linGrad y.toProd := rfl

@[simp] theorem pressOfO2_apply {σ M : ℝ} (L : LinearCylinderInverse σ M) (y : O2Data σ M) :
    pressOfO2 L y = L.linPress y.toProd := rfl

@[simp] theorem wallOfO2_apply {σ M : ℝ} (L : LinearCylinderInverse σ M) (y : O2Data σ M) :
    wallOfO2 L y = L.linWallTrace y.toProd := rfl

@[simp] theorem axialOfO2_apply {σ M : ℝ} (L : LinearCylinderInverse σ M) (y : O2Data σ M) :
    axialOfO2 L y = L.linAxialWallDefect y.toProd := rfl

@[simp] theorem wpToVel_onReal {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (z : ℝ) :
    (wpToVel hσ₀ hσ₁ w).onReal z = w.onReal z := by
  change (toVelocityCLM hσ₀ hσ₁ w.val).onReal z = w.onReal z
  exact toVelocityCLM_onReal hσ₀ hσ₁ w.val z

private theorem o2Data_add_toProd {σ M : ℝ} (a b : O2Data σ M) :
    (a + b).toProd = a.toProd + b.toProd := rfl

private theorem hSqMinusOneO2_apply {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (xc : ↥cylinderClosure) :
    (hSqMinusOneO2 hσ₀ hσ₁ w).val.val xc =
      2 * w.onReal (xc.1 2) + w.onReal (xc.1 2) * w.onReal (xc.1 2) := by
  change (2 : ℝ) * (uCyl hσ₀ hσ₁ w).val xc + (uCyl hσ₀ hσ₁ w).val xc * (uCyl hσ₀ hσ₁ w).val xc = _
  rw [uCyl_apply]

private theorem K_linH_phi_apply {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (h2 : CylinderO2Scalar σ M) (y : O2Data σ M) (x : ↥cylinderClosure) :
    (K_linH_phi L h2 y).val.val x =
      -(h2.val.val x • (-(pressOfO2 L y x • ContinuousLinearMap.id ℝ Cartesian) +
        (gradOfO2 L y x + (gradOfO2 L y x).adjoint))) := rfl

private theorem stress_algebra_identity (Ax J0 : Cartesian →L[ℝ] Cartesian) (qx h2 : ℝ) :
    let S₀ := -(qx • ContinuousLinearMap.id ℝ Cartesian) + (Ax + Ax.adjoint)
    let SJ := Ax.comp J0 + (Ax.comp J0).adjoint
    S₀ + ((SJ + S₀.comp J0.adjoint) + h2 • S₀ + SJ.comp (J0 + h2 • J0).adjoint +
        h2 • (SJ + S₀.comp J0.adjoint)) =
      (1 + h2) • ((-(qx • ContinuousLinearMap.id ℝ Cartesian) +
        (Ax.comp (ContinuousLinearMap.id ℝ Cartesian + J0) +
          (Ax.comp (ContinuousLinearMap.id ℝ Cartesian + J0)).adjoint)).comp
        (ContinuousLinearMap.id ℝ Cartesian + J0).adjoint) := by
  intro S₀ SJ
  have hadj1 : (Ax.comp (ContinuousLinearMap.id ℝ Cartesian + J0)).adjoint =
      Ax.adjoint + (Ax.comp J0).adjoint := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.adjoint.map_add]
  have hadj2 : (ContinuousLinearMap.id ℝ Cartesian + J0).adjoint =
      ContinuousLinearMap.id ℝ Cartesian + J0.adjoint := by
    rw [ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint_id]
  have hadj3 : (J0 + h2 • J0).adjoint = J0.adjoint + h2 • J0.adjoint := by
    rw [ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint.map_smulₛₗ,
      starRingEnd_apply, star_trivial]
  apply ContinuousLinearMap.ext; intro v
  dsimp only [S₀, SJ]
  rw [hadj1, hadj2, hadj3]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
    map_smul, add_smul, smul_add, smul_neg, smul_smul]
  module

private theorem K_phi_apply_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (L : LinearCylinderInverse σ M) (w : WindowPerturbation σ M) (y : O2Data σ M)
    (xc : ↥cylinderClosure) :
    let J0 := (JMinusIO2 hσ₀ hσ₁ w).val.val xc
    let h2 := (hSqMinusOneO2 hσ₀ hσ₁ w).val.val xc
    let Ax := gradOfO2 L y xc
    let qx := pressOfO2 L y xc
    let S₀ := -(qx • ContinuousLinearMap.id ℝ Cartesian) + (Ax + Ax.adjoint)
    let SJ := Ax.comp J0 + (Ax.comp J0).adjoint
    (K hσ₀ hσ₁ L w y).toProd.1.val.val xc =
      -((SJ + S₀.comp J0.adjoint) + h2 • S₀ + SJ.comp (J0 + h2 • J0).adjoint +
        h2 • (SJ + S₀.comp J0.adjoint)) := by
  intro J0 h2 Ax qx S₀ SJ
  change (K_linJ_phi L (JMinusIO2 hσ₀ hσ₁ w) y).val.val xc +
      (K_linH_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) y).val.val xc +
      (K_bilinJJ_phi L (JMinusIO2 hσ₀ hσ₁ w)
        (JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)) y).val.val xc +
      (K_bilinHJ_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w) y).val.val xc = _
  rw [K_linJ_phi_apply, K_linH_phi_apply, K_bilinJJ_phi_apply, K_bilinHJ_phi_apply]
  change -((Ax.comp J0 + (Ax.comp J0).adjoint) + S₀.comp J0.adjoint) + -(h2 • S₀) +
      -(SJ.comp (J0 + h2 • J0).adjoint) + -(h2 • (SJ + S₀.comp J0.adjoint)) = _
  dsimp only [SJ]
  abel

/-- Realization identities satisfied by `solOp` and `unitVelocityOp` on the small perturbation ball:
transformed incompressibility, pulled-back stress residual identity, wall traction identity,
and explicit graph-velocity formula in terms of `L.linVel`. -/
theorem solOp_realization_data {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) {w : WindowPerturbation σ M}
    (hw : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M)) :
    let e := backgroundStrain 1 T
    let h := fun z => 1 + w.onReal z
    let y := solOp hσ₀ hσ₁ (by linarith) L e w
    let A := (L.linGrad y.toProd).toCartesian
    let q := (L.linPress y.toProd).toCartesian
    (∀ x ∈ graphTube unitCylH,
      divergenceOf ((A x).comp (inverseDifferential 1 h x)) = 0) ∧
    (∀ x ∈ cylinderClosure,
      stress 1 (q x) (A x) +
          (y.toProd.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x =
        stressOfWeakGradient 1 h A q x) ∧
    (∀ θ z : ℝ,
      cylinderWallVector y.toProd.2.2.1.onReal y.toProd.2.2.2.val.onReal
          (wallParam unitCylH θ z) =
        wallLoad 1 e h θ z) ∧
    (∀ z : ℝ,
      (unitVelocityOp hσ₀ hσ₁ (by linarith) L T w).onReal z =
        (L.linVel y.toProd (meridianPoint 1 z)) 0 -
          deriv w.onReal z *
            ((L.linVel y.toProd (meridianPoint 1 z)) 2 -
              sectionAxialMean unitCylH (L.linVel y.toProd) z) -
          (e / 2) * h z) := by
  intro e h y A q
  have hwlt : ‖w‖ < perturbationRadius (rOpConst L.C) M := mem_ball_zero_iff.mp hw
  have hw12 : ‖w‖ < 1 / 12 := hwlt.trans (perturbationRadius_rOpConst_le_lt L.C M hM)
  have hSol : y + K hσ₀ hσ₁ L w y = Load hσ₀ hσ₁ (by linarith) e w :=
    solOp_eq hσ₀ hσ₁ hM L e hw
  have hSolProd := congrArg O2Data.toProd hSol
  rw [o2Data_add_toProd] at hSolProd
  have hK1 : (K hσ₀ hσ₁ L w y).toProd.1 =
      K_linJ_phi L (JMinusIO2 hσ₀ hσ₁ w) y +
      K_linH_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) y +
      K_bilinJJ_phi L (JMinusIO2 hσ₀ hσ₁ w)
        (JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)) y +
      K_bilinHJ_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w) y := rfl
  have hK21 : (K hσ₀ hσ₁ L w y).toProd.2.1 = K_linJ_q L (JMinusIO2 hσ₀ hσ₁ w) y := by
    change K_linJ_q L (JMinusIO2 hσ₀ hσ₁ w) y + 0 + 0 + 0 = _
    simp only [add_zero]
  have hK221 : (K hσ₀ hσ₁ L w y).toProd.2.2.1 = 0 := by
    change (0 : LineSupportedHolderProfile 0 σ (M + 1)) + 0 + 0 + 0 = 0
    simp only [add_zero]
  have hK222 : (K hσ₀ hσ₁ L w y).toProd.2.2.2 = 0 := by
    change (0 : ZeroMeanLineSupportedHolder σ M) + 0 + 0 + 0 = 0
    simp only [add_zero]
  have hL1 : (Load hσ₀ hσ₁ (by linarith) e w).toProd.1 = 0 := by
    change (0 : CylinderO2Tensor σ M) + 0 = 0
    simp only [add_zero]
  have hL21 : (Load hσ₀ hσ₁ (by linarith) e w).toProd.2.1 = 0 := by
    change (0 : CylinderO2Scalar σ M) + 0 = 0
    simp only [add_zero]
  have hL221 : (Load hσ₀ hσ₁ (by linarith) e w).toProd.2.2.1 = radLoadProf hσ₀ hσ₁ w := by
    change radLoadProf hσ₀ hσ₁ w + 0 = _
    simp only [add_zero]
  have hL222 : (Load hσ₀ hσ₁ (by linarith) e w).toProd.2.2.2 = axLoadO2 hσ₀ hσ₁ (by linarith) e w := by
    change (0 : ZeroMeanLineSupportedHolder σ M) + axLoadO2 hσ₀ hσ₁ (by linarith) e w = _
    simp only [zero_add]
  have hPhiEq : y.toProd.1 + (K hσ₀ hσ₁ L w y).toProd.1 = 0 := by
    have h1 := congrArg Prod.fst hSolProd
    exact h1.trans hL1
  have hQEq : y.toProd.2.1 + (K hσ₀ hσ₁ L w y).toProd.2.1 = 0 := by
    have h1 := congrArg (fun p : Prop01O2DataSpace σ M => p.2.1) hSolProd
    exact h1.trans hL21
  have hGrEq : y.toProd.2.2.1 = radLoadProf hσ₀ hσ₁ w := by
    have h1 := congrArg (fun p : Prop01O2DataSpace σ M => p.2.2.1) hSolProd
    change y.toProd.2.2.1 + (K hσ₀ hσ₁ L w y).toProd.2.2.1 = _ at h1
    rw [hK221, hL221, add_zero] at h1
    exact h1
  have hGzEq : y.toProd.2.2.2 = axLoadO2 hσ₀ hσ₁ (by linarith) e w := by
    have h1 := congrArg (fun p : Prop01O2DataSpace σ M => p.2.2.2) hSolProd
    change y.toProd.2.2.2 + (K hσ₀ hσ₁ L w y).toProd.2.2.2 = _ at h1
    rw [hK222, hL222, add_zero] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    let xc : ↥cylinderClosure := ⟨x, subset_closure hx⟩
    have hQ0 := congrArg (fun q' : CylinderO2Scalar σ M => q'.val.val xc) hQEq
    have hKq : ((K hσ₀ hσ₁ L w y).toProd.2.1).val.val xc =
        divergenceOf ((gradOfO2 L y xc).comp ((JMinusIO2 hσ₀ hσ₁ w).val.val xc)) := by
      rw [hK21, K_linJ_q_apply]
    have hGradDiv : y.toProd.2.1.val.val xc = divergenceOf (A x) := by
      rw [← CylinderHolder.toCartesian_apply_mem _ xc.2, ← L.grad_div y.toProd x hx]
    have hGxc : gradOfO2 L y xc = A x := by
      change (L.linGrad y.toProd) xc = A x
      exact (CylinderHolder.toCartesian_apply_mem (L.linGrad y.toProd) xc.2).symm
    have hJxc : (JMinusIO2 hσ₀ hσ₁ w).val.val xc =
        inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian :=
      JMinusI_apply_of_lt hσ₀ hσ₁ hw12 xc
    change y.toProd.2.1.val.val xc + (K hσ₀ hσ₁ L w y).toProd.2.1.val.val xc = 0 at hQ0
    rw [hKq, hGradDiv, hGxc, hJxc, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at hQ0
    have hSub : divergenceOf ((A x).comp (inverseDifferential 1 h x) - A x) =
        divergenceOf ((A x).comp (inverseDifferential 1 h x)) - divergenceOf (A x) := by
      rw [Prop01GraphStress.divergenceOf_eq_trace, Prop01GraphStress.divergenceOf_eq_trace,
        Prop01GraphStress.divergenceOf_eq_trace]
      exact LinearMap.map_sub (LinearMap.trace ℝ Cartesian) _ _
    rw [hSub] at hQ0
    linarith
  · intro x hx
    let xc : ↥cylinderClosure := ⟨x, hx⟩
    have hPhi0 := congrArg (fun p : CylinderO2Tensor σ M => p.val.val xc) hPhiEq
    have hKphi : (K hσ₀ hσ₁ L w y).toProd.1.val.val xc =
        (K_linJ_phi L (JMinusIO2 hσ₀ hσ₁ w) y).val.val xc +
        (K_linH_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) y).val.val xc +
        (K_bilinJJ_phi L (JMinusIO2 hσ₀ hσ₁ w)
          (JMinusIO2 hσ₀ hσ₁ w + o2ScalarSMulTensorCLM σ M (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w)) y).val.val xc +
        (K_bilinHJ_phi L (hSqMinusOneO2 hσ₀ hσ₁ w) (JMinusIO2 hσ₀ hσ₁ w) y).val.val xc := by
      rw [hK1]
      rfl
    have hPhiCart : (y.toProd.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x = y.toProd.1.val.val xc :=
      CylinderHolder.toCartesian_apply_mem _ hx
    have hPhiNeg : y.toProd.1.val.val xc = -(K hσ₀ hσ₁ L w y).toProd.1.val.val xc :=
      eq_neg_of_add_eq_zero_left hPhi0
    have hGxc : gradOfO2 L y xc = A x := by
      change (L.linGrad y.toProd) xc = A x
      exact (CylinderHolder.toCartesian_apply_mem (L.linGrad y.toProd) xc.2).symm
    have hPxc : pressOfO2 L y xc = q x := by
      change (L.linPress y.toProd) xc = q x
      exact (CylinderHolder.toCartesian_apply_mem (L.linPress y.toProd) xc.2).symm
    have hJxc : (JMinusIO2 hσ₀ hσ₁ w).val.val xc =
        inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian :=
      JMinusI_apply_of_lt hσ₀ hσ₁ hw12 xc
    have hh2xc : (hSqMinusOneO2 hσ₀ hσ₁ w).val.val xc =
        2 * w.onReal (x 2) + w.onReal (x 2) * w.onReal (x 2) :=
      hSqMinusOneO2_apply hσ₀ hσ₁ w xc
    let Ax := A x
    let qx := q x
    let J0 := inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian
    let r := w.onReal (x 2)
    let h2 := 2 * r + r * r
    have hJtot : inverseDifferential 1 h x = ContinuousLinearMap.id ℝ Cartesian + J0 := by
      dsimp [J0]; abel
    have hhSq : (h (x 2) / 1) ^ 2 = 1 + h2 := by
      dsimp [h, h2, r]; ring
    rw [hPhiCart, hPhiNeg, K_phi_apply_eq, hGxc, hPxc, hJxc, hh2xc, neg_neg,
      stressOfWeakGradient, hhSq]
    have hStress1 : stress 1 qx Ax =
        -(qx • ContinuousLinearMap.id ℝ Cartesian) + (Ax + Ax.adjoint) := by
      rw [stress, strain, smul_smul]; norm_num
      exact neg_smul qx (ContinuousLinearMap.id ℝ Cartesian)
    have hStress2 : stress 1 qx (Ax.comp (inverseDifferential 1 h x)) =
        -(qx • ContinuousLinearMap.id ℝ Cartesian) +
          (Ax.comp (ContinuousLinearMap.id ℝ Cartesian + J0) +
            (Ax.comp (ContinuousLinearMap.id ℝ Cartesian + J0)).adjoint) := by
      rw [hJtot, stress, strain, smul_smul]; norm_num
      exact neg_smul qx (ContinuousLinearMap.id ℝ Cartesian)
    have hadjInv : (inverseDifferential 1 h x).adjoint =
        (ContinuousLinearMap.id ℝ Cartesian + J0).adjoint := by
      rw [hJtot]
    change stress 1 qx Ax + _ =
      (1 + h2) • (stress 1 qx (Ax.comp (inverseDifferential 1 h x))).comp
        (inverseDifferential 1 h x).adjoint
    rw [hStress1, hStress2, hadjInv]
    exact stress_algebra_identity Ax J0 qx h2
  · intro θ z
    have hGr : y.toProd.2.2.1.onReal z = h z * (1 - Prop01GraphBoundary.graphCurvature h z) := by
      rw [hGrEq]
      exact radLoadCylO2_eq_of_lt hσ₀ hσ₁ hw12 z
    have hGz : y.toProd.2.2.2.val.onReal z = axialDensity 1 e h z := by
      rw [hGzEq]
      dsimp only [axLoadO2]
      split_ifs with h'
      · exact axLoadCylO2_eq_of_lt hσ₀ hσ₁ e hw12 z
      · exact absurd hw12 h'
    have hNpos : 0 < normalFactor h z := Prop01GraphBoundary.normalFactor_pos h z
    ext i
    fin_cases i
    · change y.toProd.2.2.1.onReal z * (wallParam unitCylH θ z) 0 = wallLoad 1 e h θ z 0
      rw [hGr]
      simp only [wallParam, unitCylH, wallLoad, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [Prop01GraphBoundary.stretchStress_transverse 1 e (wallNormal h θ z) (by decide)]
      simp only [wallNormal, PiLp.toLp_apply, Matrix.cons_val_zero]
      field_simp [hNpos.ne']
      ring
    · change y.toProd.2.2.1.onReal z * (wallParam unitCylH θ z) 1 = wallLoad 1 e h θ z 1
      rw [hGr]
      simp only [wallParam, unitCylH, wallLoad, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [Prop01GraphBoundary.stretchStress_transverse 1 e (wallNormal h θ z) (by decide)]
      simp only [wallNormal, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hNpos.ne']
      ring
    · change y.toProd.2.2.2.val.onReal z = wallLoad 1 e h θ z 2
      rw [hGz, ← Prop01GraphBoundary.wallLoad_axial one_ne_zero e h θ z, one_mul]
  · intro z
    have hSub (a b : LineHolderProfile 1 σ) : (a - b).onReal z = a.onReal z - b.onReal z :=
      (LineHolderProfile.eval z).map_sub a b
    change (wallOfO2 L y - lineMul1CLM hσ₀ hσ₁ (wpDerivToVel w) (axialOfO2 L y) -
        (e / 2) • (toVelocityCLM hσ₀ hσ₁ (oneProfile σ) + wpToVel hσ₀ hσ₁ w)).onReal z = _
    rw [hSub, hSub]
    simp only [LineHolderProfile.smul_onReal, LineHolderProfile.add_onReal, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, wallOfO2_apply, lineMul1CLM_onReal, wpDerivToVel_onReal, axialOfO2_apply,
      toVelocityCLM_onReal, AppD.Lemma02LineProducts.oneProfile_onReal, wpToVel_onReal,
      L.wallTrace_onReal, L.axialWallDefect_onReal]
    rfl

private theorem zero_integral_vCylO2 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (e : ℝ) (g : WindowPerturbation σ M) :
    (3 * e) • o2ScalarToSupp0 hσ₀ (vCylO2 hσ₀ hσ₁ g) ∈ zeroMeanLineSupportedSubmodule σ M := by
  change (∫ z : ℝ, ((3 * e) • o2ScalarToSupp0 hσ₀ (vCylO2 hσ₀ hσ₁ g)).onReal z) = 0
  have heq : (fun z : ℝ => ((3 * e) • o2ScalarToSupp0 hσ₀ (vCylO2 hσ₀ hσ₁ g)).onReal z) =
      fun z => (3 * e) * deriv g.onReal z := by
    ext z
    change (3 * e) * (vCyl hσ₀ hσ₁ g).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = _
    rw [vCyl_apply]; simp [axialShift]
  rw [heq, integral_const_mul]
  have hSupp : ∀ z ∉ Icc (-(M + 1)) (M + 1), deriv g.onReal z = 0 := fun z hz =>
    (windowPerturbation_deriv_zero_off g hz).1
  have hEqI : (∫ z : ℝ, deriv g.onReal z) = ∫ z in (-(M + 2))..(M + 2), deriv g.onReal z := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hSupp z ?_).symm
    intro hmem
    apply hz
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hCD1 : ContDiff ℝ 1 g.val.onReal := g.val.contDiff.of_le (by norm_num)
  have hSub : (∫ z : ℝ, deriv g.val.onReal z) = g.val.onReal (M + 2) - g.val.onReal (-(M + 2)) := by
    rw [show (∫ z : ℝ, deriv g.val.onReal z) = ∫ z in (-(M + 2))..(M + 2), deriv g.val.onReal z from hEqI]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => (g.val.contDiff.differentiable (by norm_num) z).hasDerivAt)
      (hCD1.continuous_deriv_one.intervalIntegrable _ _)
  have hL : g.val.onReal (-(M + 2)) = 0 := g.zero_of_not_mem (fun h => by linarith [h.1])
  have hR : g.val.onReal (M + 2) = 0 := g.zero_of_not_mem (fun h => by linarith [h.2])
  change 3 * e * (∫ z : ℝ, deriv g.val.onReal z) = 0
  rw [hSub, hL, hR, sub_self, mul_zero]

private theorem hasFDerivAt_bilin_of_zero_left {P E₁ E₂ F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E₁ → E₂ → F} (hBadd₁ : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hBadd₂ : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (C : ℝ) (hC : 0 ≤ C) (hBnorm : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {f : P → E₁} {Df : P →L[ℝ] E₁} (hf0 : f 0 = 0) (hfD : HasFDerivAt f Df 0)
    {g : P → E₂} (hgC : ContinuousAt g 0)
    {Dg0 : P →L[ℝ] F} (hDg0 : ∀ w, Dg0 w = B (Df w) (g 0)) :
    HasFDerivAt (fun w => B (f w) (g w)) Dg0 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hB0y (y : E₂) : B 0 y = 0 :=
    add_eq_left.mp ((hBadd₁ 0 0 y).symm.trans (by rw [zero_add]))
  have hBx0 (x : E₁) : B x 0 = 0 :=
    add_eq_left.mp ((hBadd₂ x 0 0).symm.trans (by rw [zero_add]))
  have hBsub₁ (x₁ x₂ : E₁) (y : E₂) : B (x₁ - x₂) y = B x₁ y - B x₂ y := by
    have h := hBadd₁ (x₁ - x₂) x₂ y
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hBsub₂ (x : E₁) (y₁ y₂ : E₂) : B x (y₁ - y₂) = B x y₁ - B x y₂ := by
    have h := hBadd₂ x (y₁ - y₂) y₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hSub (w : P) : B (f w) (g w) - B (f 0) (g 0) - Dg0 (w - 0) =
      B (f w - Df w) (g 0) + B (f w) (g w - g 0) := by
    rw [sub_zero, hf0, hB0y, sub_zero, hDg0 w]
    have h1 : B (f w) (g w) - B (Df w) (g 0) =
        (B (f w) (g w) - B (f w) (g 0)) + (B (f w) (g 0) - B (Df w) (g 0)) := by abel
    rw [h1, ← hBsub₂, ← hBsub₁, add_comm]
  have hF0 : Tendsto (fun w => ‖w - 0‖⁻¹ * ‖f w - f 0 - Df (w - 0)‖) (𝓝 0) (𝓝 0) :=
    hasFDerivAt_iff_tendsto.mp hfD
  have hT1 : Tendsto (fun w => ‖w - 0‖⁻¹ * (C * ‖f w - Df w‖ * ‖g 0‖)) (𝓝 0) (𝓝 0) := by
    have hEq : (fun w => ‖w - 0‖⁻¹ * (C * ‖f w - Df w‖ * ‖g 0‖)) =
        fun w => (C * ‖g 0‖) * (‖w - 0‖⁻¹ * ‖f w - f 0 - Df (w - 0)‖) := by
      funext w; rw [hf0, sub_zero, sub_zero]; ring
    rw [hEq]
    simpa using (tendsto_const_nhds.mul hF0)
  have hLip : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝 (0 : P), ‖f w‖ ≤ K * ‖w‖ := by
    refine ⟨‖Df‖ + 1, by positivity, ?_⟩
    have hSmall := (Metric.tendsto_nhds.mp hF0) 1 zero_lt_one
    filter_upwards [hSmall] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hf0]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw
      have h1 : ‖f w - Df w‖ ≤ ‖w‖ := by
        have h' : ‖w - 0‖⁻¹ * ‖f w - f 0 - Df (w - 0)‖ < 1 := hw
        rw [hf0, sub_zero, sub_zero, inv_mul_lt_iff₀ hnw, mul_one] at h'
        exact h'.le
      calc
        ‖f w‖ = ‖(f w - Df w) + Df w‖ := by congr 1; abel
        _ ≤ ‖f w - Df w‖ + ‖Df w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + ‖Df‖ * ‖w‖ := add_le_add h1 (Df.le_opNorm w)
        _ = (‖Df‖ + 1) * ‖w‖ := by ring
  obtain ⟨K, hK, hFK⟩ := hLip
  have hT2 : Tendsto (fun w => ‖w - 0‖⁻¹ * (C * ‖f w‖ * ‖g w - g 0‖)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := C * K)).mul (hgC.tendsto.sub_const (g 0)).norm)
    filter_upwards [hFK] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hw0 : w = 0
    · subst hw0; simp [hf0]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hInv : ‖w - 0‖⁻¹ * ‖f w‖ ≤ K := by
        rw [sub_zero, inv_mul_le_iff₀ hnw]; exact hw.trans_eq (mul_comm K ‖w‖)
      calc
        ‖w - 0‖⁻¹ * (C * ‖f w‖ * ‖g w - g 0‖)
            = C * (‖w - 0‖⁻¹ * ‖f w‖) * ‖g w - g 0‖ := by ring
        _ ≤ C * K * ‖g w - g 0‖ := by gcongr
  refine squeeze_zero_norm' ?_ (by simpa only [zero_add] using hT1.add hT2)
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity), hSub w]
  calc
    ‖w - 0‖⁻¹ * ‖B (f w - Df w) (g 0) + B (f w) (g w - g 0)‖
        ≤ ‖w - 0‖⁻¹ * (‖B (f w - Df w) (g 0)‖ + ‖B (f w) (g w - g 0)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ‖w - 0‖⁻¹ * (C * ‖f w - Df w‖ * ‖g 0‖ + C * ‖f w‖ * ‖g w - g 0‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hBnorm _ _) (hBnorm _ _)) (by positivity)
    _ = ‖w - 0‖⁻¹ * (C * ‖f w - Df w‖ * ‖g 0‖) + ‖w - 0‖⁻¹ * (C * ‖f w‖ * ‖g w - g 0‖) := by ring

private theorem hasFDerivAt_unitVelocityOp_zero_auxiliary {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hM : 1 ≤ M) (L : LinearCylinderInverse σ M) (T : ℝ) :
    let e := backgroundStrain 1 T
    let linGr : WindowPerturbation σ M →L[ℝ] LineSupportedHolderProfile 0 σ (M + 1) :=
      (o2ScalarToSupp0 hσ₀.le).comp (uCylO2 hσ₀.le hσ₁.le + w2CylO2 hσ₀.le)
    let linGz : WindowPerturbation σ M →L[ℝ] ZeroMeanLineSupportedHolder σ M :=
      LinearMap.mkContinuous
        { toFun := fun g => ⟨(3 * e) • o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g),
            zero_integral_vCylO2 hσ₀.le hσ₁.le (by linarith) e g⟩
          map_add' := fun g₁ g₂ => Subtype.ext (by
            simp only [map_add, smul_add]; rfl)
          map_smul' := fun r g => Subtype.ext (by
            change (3 * e) • (o2ScalarToSupp0 hσ₀.le) ((vCylO2 hσ₀.le hσ₁.le) (r • g)) =
              r • ((3 * e) • (o2ScalarToSupp0 hσ₀.le) ((vCylO2 hσ₀.le hσ₁.le) g))
            rw [map_smul, map_smul, smul_comm]) }
        (|3 * e| * 12) (fun g => by
          change ‖(3 * e) • o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g)‖ ≤ |3 * e| * 12 * ‖g‖
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : ‖o2ScalarToSupp0 (M := M) hσ₀.le (vCylO2 hσ₀.le hσ₁.le g)‖ ≤
              2 * ‖vCylO2 (M := M) hσ₀.le hσ₁.le g‖ :=
            norm_o2ScalarToSupp0O2_apply_le (M := M) hσ₀.le (toO2ScalarCLM σ M (vCylO2 hσ₀.le hσ₁.le g))
          have h2 : ‖vCylO2 (M := M) hσ₀.le hσ₁.le g‖ ≤ 6 * ‖g‖ :=
            (vCylO2 hσ₀.le hσ₁.le).le_opNorm g |>.trans
              (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg g))
          calc
            |3 * e| * ‖o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g)‖
                ≤ |3 * e| * (2 * (6 * ‖g‖)) := mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (abs_nonneg _)
            _ = |3 * e| * 12 * ‖g‖ := by ring)
    HasFDerivAt (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
      ((wallOfO2 L).comp ((injGrCLM σ M).comp linGr + (injGzCLM σ M).comp linGz) -
        (e / 2) • wpToVel hσ₀.le hσ₁.le) 0 := by
  intro e linGr linGz
  let _ : Nontrivial (O2Data σ M) := nontrivial_o2Data hσ₀.le hσ₁.le (by linarith)
  let s : Set (WindowPerturbation σ M) := Metric.ball 0 (1 / 12)
  let u := uCylO2 (M := M) hσ₀.le hσ₁.le
  let v := vCylO2 (M := M) hσ₀.le hσ₁.le
  let w2 := w2CylO2 (M := M) hσ₀.le
  let v2 : WindowPerturbation σ M → CylinderO2Scalar σ M := fun w => o2ScalarMulCLM σ M (v w) (v w)
  let v2U : WindowPerturbation σ M → CylinderO2Unbounded σ := fun w => o2ScalarToUnbounded σ M (v2 w)
  have hv0 : v 0 = 0 := map_zero v
  have hu0 : u 0 = 0 := map_zero u
  have hw20 : w2 0 = 0 := map_zero w2
  have hv20 : v2 0 = 0 := by simp [v2, hv0]
  have hv2U0 : v2U 0 = 0 := by simp [v2U, hv20]
  have hMulNorm (x y : CylinderO2Scalar σ M) : ‖o2ScalarMulCLM σ M x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [one_mul]
    exact norm_mul_le x.val.val y.val.val
  have hMulSuppNorm (x : CylinderO2Scalar σ M) (y : CylinderO2Unbounded σ) :
      ‖mulSuppByUnbounded σ M x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [one_mul]
    exact norm_mul_le x.val.val y.val
  have hv2D : HasFDerivAt v2 0 0 :=
    hasFDerivAt_bilin_of_zero_left (fun a b c => (o2ScalarMulCLM σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (o2ScalarMulCLM σ M a).map_add b c) 1 zero_le_one hMulNorm
      hv0 v.hasFDerivAt v.continuous.continuousAt (fun w => by
        change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = o2ScalarMulCLM σ M (v w) (v 0)
        rw [hv0, map_zero, zero_apply])
  have hv2UD : HasFDerivAt v2U (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Unbounded σ) 0 := by
    have hComp : HasFDerivAt (fun w => o2ScalarToUnbounded σ M (v2 w))
        ((o2ScalarToUnbounded σ M).comp (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M)) 0 :=
      ((o2ScalarToUnbounded σ M).hasFDerivAt (x := v2 0)).comp (0 : WindowPerturbation σ M) hv2D
    exact hComp.congr_fderiv (by ext w; simp)
  have h1Neg12_zero : oneAddRpowUnbounded (σ := σ) (-1 / 2) 0 = 1 := by
    rw [oneAddRpowUnbounded, FormalMultilinearSeries.sum]
    have hZero : algebraBinomialSeries (CylinderO2Unbounded σ) (-1 / 2) 0 (fun _ => 0) = 1 := by
      rw [algebraBinomialSeries]
      simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    have hSucc : ∀ n : ℕ, n ≠ 0 → algebraBinomialSeries (CylinderO2Unbounded σ) (-1 / 2) n (fun _ => 0) = 0 := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
      rw [algebraBinomialSeries]
      simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [tsum_eq_single 0 hSucc, hZero]
  have h1Neg32_zero : oneAddRpowUnbounded (σ := σ) (-3 / 2) 0 = 1 := by
    rw [oneAddRpowUnbounded, FormalMultilinearSeries.sum]
    have hZero : algebraBinomialSeries (CylinderO2Unbounded σ) (-3 / 2) 0 (fun _ => 0) = 1 := by
      rw [algebraBinomialSeries]
      simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    have hSucc : ∀ n : ℕ, n ≠ 0 → algebraBinomialSeries (CylinderO2Unbounded σ) (-3 / 2) n (fun _ => 0) = 0 := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
      rw [algebraBinomialSeries]
      simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [tsum_eq_single 0 hSucc, hZero]
  have hPowSubDiff : DifferentiableAt ℝ (oneAddRpowSubOneUnbounded (σ := σ) (-1 / 2)) 0 :=
    (oneAddRpowSubOneUnbounded_analyticOnNhd (-1 / 2) 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt
  have hPow12Diff : DifferentiableAt ℝ (oneAddRpowUnbounded (σ := σ) (-1 / 2)) 0 :=
    (oneAddRpowUnbounded_analyticOnNhd (-1 / 2) 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt
  have hPow32Diff : DifferentiableAt ℝ (oneAddRpowUnbounded (σ := σ) (-3 / 2)) 0 :=
    (oneAddRpowUnbounded_analyticOnNhd (-3 / 2) 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt
  have hSubCompC : ContinuousAt (fun w => oneAddRpowSubOneUnbounded (σ := σ) (-1 / 2) (v2U w)) 0 :=
    hPowSubDiff.continuousAt.comp_of_eq hv2UD.continuousAt hv2U0
  have h12CompC : ContinuousAt (fun w => oneAddRpowUnbounded (σ := σ) (-1 / 2) (v2U w)) 0 :=
    hPow12Diff.continuousAt.comp_of_eq hv2UD.continuousAt hv2U0
  have h32CompC : ContinuousAt (fun w => oneAddRpowUnbounded (σ := σ) (-3 / 2) (v2U w)) 0 :=
    hPow32Diff.continuousAt.comp_of_eq hv2UD.continuousAt hv2U0
  have hMulOne {c : CylinderO2Scalar σ M} : mulSuppByUnbounded σ M c 1 = c := by
    apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro x
    change c.val.val x * (1 : CylinderHolder σ ℝ) x = c.val.val x
    simp [mul_one]
  have hTermRad1 :=
    hasFDerivAt_bilin_of_zero_left (fun a b c => (mulSuppByUnbounded σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (mulSuppByUnbounded σ M a).map_add b c) 1 zero_le_one hMulSuppNorm
      hv20 hv2D hSubCompC (fun w => by
        change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = _
        simp)
  have huw2D :=
    hasFDerivAt_bilin_of_zero_left (fun a b c => (o2ScalarMulCLM σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (o2ScalarMulCLM σ M a).map_add b c) 1 zero_le_one hMulNorm
      hu0 u.hasFDerivAt w2.continuous.continuousAt (fun w => by
        change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = _
        simp [hw20])
  have hTermRad2 := by
    have hFst := w2.hasFDerivAt.add huw2D
    exact hasFDerivAt_bilin_of_zero_left (fun a b c => (mulSuppByUnbounded σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (mulSuppByUnbounded σ M a).map_add b c) 1 zero_le_one hMulSuppNorm
      (by simp [hw20, hu0]) hFst h32CompC (fun w => by
        change w2 w = _
        simp [hv2U0, h1Neg32_zero, hMulOne])
  have hRadCylD := (u.hasFDerivAt.sub hTermRad1).add hTermRad2
  have hRadProfD :=
    ((o2ScalarToSupp0 hσ₀.le).hasFDerivAt (x := radLoadCylO2 (M := M) hσ₀.le hσ₁.le 0)).comp 0 hRadCylD
  have hvw2D : HasFDerivAt (fun w => o2ScalarMulCLM σ M (v w) (w2 w)) 0 0 :=
    hasFDerivAt_bilin_of_zero_left (fun a b c => (o2ScalarMulCLM σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (o2ScalarMulCLM σ M a).map_add b c) 1 zero_le_one hMulNorm
      hv0 v.hasFDerivAt w2.continuous.continuousAt (fun w => by simp [hw20])
  have huw2vD :=
    hvw2D.add (hasFDerivAt_bilin_of_zero_left
      (fun a b c => (o2ScalarMulCLM σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (o2ScalarMulCLM σ M a).map_add b c) 1 zero_le_one hMulNorm
      hu0 u.hasFDerivAt hvw2D.continuousAt (fun w => by
        change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = _
        simp [hv0, hw20]))
  have huvD :=
    hasFDerivAt_bilin_of_zero_left (fun a b c => (o2ScalarMulCLM σ M).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (o2ScalarMulCLM σ M a).map_add b c) 1 zero_le_one hMulNorm
      hu0 u.hasFDerivAt v.continuous.continuousAt (fun w => by
        change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = _
        simp [hv0])
  have hAxCylD : HasFDerivAt (axLoadCylO2 (M := M) hσ₀.le hσ₁.le e) ((3 * e) • v) 0 := by
    have ht1 :=
      hasFDerivAt_bilin_of_zero_left (fun a b c => (mulSuppByUnbounded σ M).map_add a b |>.symm ▸ by simp [add_apply])
        (fun a b c => (mulSuppByUnbounded σ M a).map_add b c) 1 zero_le_one hMulSuppNorm
        hv0 v.hasFDerivAt h12CompC (fun w => by
          change v w = _
          simp [hv2U0, h1Neg12_zero, hMulOne])
    have ht2 :=
      hasFDerivAt_bilin_of_zero_left (fun a b c => (mulSuppByUnbounded σ M).map_add a b |>.symm ▸ by simp [add_apply])
        (fun a b c => (mulSuppByUnbounded σ M a).map_add b c) 1 zero_le_one hMulSuppNorm
        (by simp [hv0, hw20, hu0]) huw2vD h32CompC (fun w => by
          change (0 : WindowPerturbation σ M →L[ℝ] CylinderO2Scalar σ M) w = _
          simp)
    have ht3 := (v.hasFDerivAt.add huvD).const_smul (3 * e - 1)
    exact ((ht1.sub ht2).add ht3).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro g
      simp only [add_apply, sub_zero, smul_apply, add_zero]
      module)
  have hAxValD : HasFDerivAt (fun w => (axLoadO2 hσ₀.le hσ₁.le (by linarith) e w).val)
      ((3 * e) • (o2ScalarToSupp0 hσ₀.le).comp v) 0 := by
    have hSuppD : HasFDerivAt (fun w => o2ScalarToSupp0 hσ₀.le (axLoadCylO2 (M := M) hσ₀.le hσ₁.le e w))
        ((3 * e) • (o2ScalarToSupp0 hσ₀.le).comp v) 0 :=
      (((o2ScalarToSupp0 hσ₀.le).hasFDerivAt (x := axLoadCylO2 (M := M) hσ₀.le hσ₁.le e 0)).comp 0 hAxCylD).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro g; simp)
    refine hSuppD.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : WindowPerturbation σ M) (by positivity : (0 : ℝ) < 1 / 12)] with w hw
    have hw' : ‖w‖ < 1 / 12 := mem_ball_zero_iff.mp hw
    dsimp only [axLoadO2]
    simp only [hw', ↓reduceDIte]
  have hAxO2D : HasFDerivAt (axLoadO2 hσ₀.le hσ₁.le (by linarith) e) linGz 0 := by
    rw [hasFDerivAt_iff_tendsto] at hAxValD ⊢
    refine hAxValD.congr fun w => ?_
    congr 1
  let linLoad : WindowPerturbation σ M →L[ℝ] O2Data σ M :=
    (injGrCLM σ M).comp linGr + (injGzCLM σ M).comp linGz
  have hLoadD : HasFDerivAt (Load hσ₀.le hσ₁.le (by linarith) e) linLoad 0 :=
    (((injGrCLM σ M).hasFDerivAt.comp 0 hRadProfD).add
      ((injGzCLM σ M).hasFDerivAt.comp 0 hAxO2D)).congr_fderiv (by
        apply ContinuousLinearMap.ext; intro g
        dsimp only [linLoad, linGr, u, w2]
        simp [sub_zero])
  have hLoad0 : Load hσ₀.le hσ₁.le (by linarith) e 0 = 0 := by
    have hr0 : o2ScalarToSupp0 hσ₀.le (radLoadCylO2 (M := M) hσ₀.le hσ₁.le 0) = 0 := by
      apply Subtype.ext; apply lineHolder_eq_of_onReal; funext z
      change (cylToSupp0 hσ₀.le (radLoadCylO2 (M := M) hσ₀.le hσ₁.le 0).val).onReal z = 0
      rw [radLoadCylO2_eq_of_lt hσ₀.le hσ₁.le (by norm_num : ‖(0 : WindowPerturbation σ M)‖ < 1 / 12) z]
      have hκ : Prop01GraphBoundary.graphCurvature (fun _ => (1 : ℝ)) z = 1 := by
        simp [Prop01GraphBoundary.graphCurvature, Prop01GraphBoundary.normalFactor]
      have hfn : (fun t : ℝ => 1 + (0 : WindowPerturbation σ M).onReal t) = fun _ => 1 := by
        ext t; change 1 + (0 : LineHolderProfile 2 σ).onReal t = 1; simp
      rw [hfn, hκ, sub_self, mul_zero]
    have ha0 : axLoadO2 hσ₀.le hσ₁.le (by linarith) e 0 = 0 := by
      apply Subtype.ext; apply Subtype.ext; apply lineHolder_eq_of_onReal; funext z
      dsimp only [axLoadO2]
      have hw0 : ‖(0 : WindowPerturbation σ M)‖ < 1 / 12 := by norm_num
      simp only [hw0, ↓reduceDIte]
      change (cylToSupp0 hσ₀.le (axLoadCylO2 (M := M) hσ₀.le hσ₁.le e 0).val).onReal z = 0
      rw [axLoadCylO2_eq_of_lt hσ₀.le hσ₁.le e hw0 z]
      have hfn0 : (0 : WindowPerturbation σ M).onReal = 0 := rfl
      rw [hfn0]
      simp [axialDensity]
    dsimp only [Load]
    rw [hr0, ha0, map_zero, map_zero, add_zero]
  have hInvKDiff : DifferentiableAt ℝ (fun w : WindowPerturbation σ M => Ring.inverse (1 + K hσ₀.le hσ₁.le L w)) 0 := by
    have hKA : AnalyticAt ℝ (K hσ₀.le hσ₁.le L) 0 :=
      K_analyticOnNhd hσ₀.le hσ₁.le L 0 (Metric.mem_ball_self (by norm_num))
    have hInvA : AnalyticAt ℝ (fun T : O2Data σ M →L[ℝ] O2Data σ M => Ring.inverse (1 + T)) 0 :=
      (hasFPowerSeriesOnBall_inverse_one_add ℝ (O2Data σ M →L[ℝ] O2Data σ M)).analyticAt_of_mem
        (Metric.mem_eball_self zero_lt_one)
    rw [← K_zero hσ₀.le hσ₁.le L] at hInvA
    exact (hInvA.comp hKA).differentiableAt
  have hInvK0 : Ring.inverse (1 + K hσ₀.le hσ₁.le L 0) = 1 := by
    rw [K_zero, add_zero, Ring.inverse_one]
  have hSolD : HasFDerivAt (solOp hσ₀.le hσ₁.le (by linarith) L e) linLoad 0 :=
    hasFDerivAt_bilin_of_zero_left
      (B := fun (y : O2Data σ M) (T : O2Data σ M →L[ℝ] O2Data σ M) => T y)
      (fun x₁ x₂ T => T.map_add x₁ x₂) (fun x T₁ T₂ => rfl) 1 zero_le_one
      (fun x T => by rw [one_mul, mul_comm]; exact T.le_opNorm x)
      hLoad0 hLoadD hInvKDiff.continuousAt (fun w => by rw [hInvK0]; rfl)
  have hSol0 : solOp hσ₀.le hσ₁.le (by linarith) L e 0 = 0 := by
    change (Ring.inverse (1 + K hσ₀.le hσ₁.le L 0)) (Load hσ₀.le hσ₁.le (by linarith) e 0) = 0
    rw [hLoad0, map_zero]
  have hWallD : HasFDerivAt (fun w => wallOfO2 L (solOp hσ₀.le hσ₁.le (by linarith) L e w))
      ((wallOfO2 L).comp linLoad) 0 :=
    (wallOfO2 L).hasFDerivAt.comp 0 hSolD
  have hAxSolD : HasFDerivAt (fun w => axialOfO2 L (solOp hσ₀.le hσ₁.le (by linarith) L e w))
      ((axialOfO2 L).comp linLoad) 0 :=
    (axialOfO2 L).hasFDerivAt.comp 0 hSolD
  have hMulD : HasFDerivAt
      (fun w => lineMul1CLM hσ₀.le hσ₁.le (wpDerivToVel w) (axialOfO2 L (solOp hσ₀.le hσ₁.le (by linarith) L e w)))
      0 0 :=
    hasFDerivAt_bilin_of_zero_left
      (fun a b c => (lineMul1CLM hσ₀.le hσ₁.le).map_add a b |>.symm ▸ by simp [add_apply])
      (fun a b c => (lineMul1CLM hσ₀.le hσ₁.le a).map_add b c)
      9 (by norm_num)
      (fun a b => ((lineMul1CLM hσ₀.le hσ₁.le a).le_opNorm b).trans
        (mul_le_mul_of_nonneg_right (((lineMul1CLM hσ₀.le hσ₁.le).le_opNorm a).trans
          (mul_le_mul_of_nonneg_right (norm_lineMul1CLM_le hσ₀.le hσ₁.le) (norm_nonneg a))) (norm_nonneg b)))
      (map_zero wpDerivToVel) wpDerivToVel.hasFDerivAt hAxSolD.continuousAt
      (fun w => by rw [hSol0, map_zero, map_zero, zero_apply])
  have hLinD : HasFDerivAt
      (fun w : WindowPerturbation σ M =>
        (e / 2) • (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel (M := M) hσ₀.le hσ₁.le w))
      ((e / 2) • wpToVel (M := M) hσ₀.le hσ₁.le) 0 := by
    have hAdd : HasFDerivAt
        (fun w : WindowPerturbation σ M =>
          toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ) + wpToVel (M := M) hσ₀.le hσ₁.le w)
        (wpToVel (M := M) hσ₀.le hσ₁.le) 0 :=
      ((hasFDerivAt_const (toVelocityCLM hσ₀.le hσ₁.le (oneProfile σ))
        (0 : WindowPerturbation σ M)).add (wpToVel (M := M) hσ₀.le hσ₁.le).hasFDerivAt).congr_fderiv (by
        apply ContinuousLinearMap.ext; intro g; simp)
    exact (hAdd.const_smul (e / 2)).congr_fderiv (by apply ContinuousLinearMap.ext; intro g; simp)
  exact ((hWallD.sub hMulD).sub hLinD).congr_fderiv (by rw [sub_zero])

/-- Exact linear Fréchet derivative of `unitVelocityOp` at `0`:
it equals the trace minus `(e/2) • g` of the unit-cylinder linear Stokes inverse applied
to the linearized radial load `g + g''` and linearized axial load `3 e g'`. -/
theorem fderiv_unitVelocityOp_zero_formula {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hM : 1 ≤ M) (L : LinearCylinderInverse σ M) (T : ℝ) (g : WindowPerturbation σ M) :
    let e := backgroundStrain 1 T
    ∃ (g_r : LineSupportedHolderProfile 0 σ (M + 1)) (g_z : ZeroMeanLineSupportedHolder σ M),
      (∀ z : ℝ, g_r.onReal z = g.onReal z + deriv (deriv g.onReal) z) ∧
      (∀ z : ℝ, g_z.val.onReal z = (3 * e) * deriv g.onReal z) ∧
      fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 g =
        L.linWallTrace (0, 0, g_r, g_z) - (e / 2) • wpToVel hσ₀.le hσ₁.le g := by
  intro e
  have hD := hasFDerivAt_unitVelocityOp_zero_auxiliary hσ₀ hσ₁ hM L T
  dsimp only at hD
  refine ⟨o2ScalarToSupp0 hσ₀.le (uCylO2 hσ₀.le hσ₁.le g + w2CylO2 hσ₀.le g),
    ⟨(3 * e) • o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g),
      zero_integral_vCylO2 hσ₀.le hσ₁.le (by linarith) e g⟩,
    ?_, ?_, ?_⟩
  · intro z
    change (cylToSupp0 hσ₀.le (uCylO2 hσ₀.le hσ₁.le g + w2CylO2 hσ₀.le g).val).onReal z = _
    rw [cylToSupp0_onReal]
    change (uCyl hσ₀.le hσ₁.le g).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ +
        (w2Cyl hσ₀.le g).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = _
    rw [uCyl_apply, w2Cyl_apply]
    simp [axialShift]
  · intro z
    change (3 * e) * (cylToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g).val).onReal z = _
    rw [cylToSupp0_onReal]
    change (3 * e) * (vCyl hσ₀.le hσ₁.le g).val ⟨axialShift z, axialShift_mem_cylinderClosure z⟩ = _
    rw [vCyl_apply]
    simp [axialShift]
  · rw [hD.fderiv]
    simp only [comp_apply, add_apply, sub_apply, smul_apply, wallOfO2_apply]
    change L.linWallTrace ((injGrCLM σ M (o2ScalarToSupp0 hσ₀.le (uCylO2 hσ₀.le hσ₁.le g + w2CylO2 hσ₀.le g)) +
        injGzCLM σ M ⟨(3 * e) • o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g),
          zero_integral_vCylO2 hσ₀.le hσ₁.le (by linarith) e g⟩).toProd) -
      (e / 2) • wpToVel hσ₀.le hσ₁.le g = _
    congr 2
    apply Prod.ext
    · change (0 : CylinderO2Tensor σ M) + 0 = 0; exact add_zero 0
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : CylinderO2Scalar σ M) + 0 = 0; exact add_zero 0
      · change o2ScalarToSupp0 hσ₀.le (uCylO2 hσ₀.le hσ₁.le g + w2CylO2 hσ₀.le g) + 0 = _
        exact add_zero _
      · change (0 : ZeroMeanLineSupportedHolder σ M) +
            ⟨(3 * e) • o2ScalarToSupp0 hσ₀.le (vCylO2 hσ₀.le hσ₁.le g),
              zero_integral_vCylO2 hσ₀.le hσ₁.le (by linarith) e g⟩ = _
        exact zero_add _

end
end DropFormation.Manuscript.AppC.Prop01AnalyticOperator
