import DropFormation.Manuscript.S01.Theorem01ExteriorOperator
import DropFormation.Manuscript.S07.Lemma03CylinderSpaces
import DropFormation.Manuscript.AppF.Lemma05StokesAgreement
import DropFormation.Manuscript.AppF.Lemma05BoundaryJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Constructions

/-!
# Invertibility and analytic shift-pullback of the Stokes graph velocity

Implements the `Differentiation by a local shift` ingredient of
`reference/manuscript/proof-exterior.tex` (lines 110–136).
-/

namespace DropFormation.Manuscript.S01.Theorem01ExteriorShift

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology
open DropFormation (LittleHolder HolderProfile circleJet liftCircle smoothHolderProfiles
  isOpen_liftedTube)
open DropFormation.Manuscript.AppC.Prop01CylinderHolder
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
  (normalFactor graphCurvature wallNormal graphCurvature_liftCircle wallNormal_liftCircle)
open DropFormation.Manuscript.AppC.Prop01GraphChange
  (graphTube radialMap radialDifferential inverseDifferential fderiv_graphChart_symm_image
   graphChart_symm_contDiff hasFDerivAt_graphChart differential det_radialDifferential
   graphChart_jacobian)
open DropFormation.Manuscript.AppC.Prop01Perturbation
open DropFormation.Manuscript.S01.Theorem01ExteriorSpaces
open DropFormation.Manuscript.S01.Theorem01ExteriorOperator
open DropFormation.Manuscript.S07.Lemma02ClassicalWeak
  (sameStokesFields_of_isAugmentedStokesSolution_eq sameStokesFields_of_classicalStokes_eq)
open DropFormation.Manuscript.S07.Lemma02HolderBridge
  (liftedClosedTube_eq_closure contDiffOn_one_of_closedPatchJets
   continuousOn_liftedClosedTube_of_hasClosedTubeHolder eqOn_liftedClosedTube_of_ae_eq)
open DropFormation.Manuscript.S07.Lemma02Statement
  (HasClosedTubeHolder HasWallHolder IsAugmentedStokesSolution
   VelocityO2EquivariantOn ScalarO2InvariantOn wallPullback)
open DropFormation.Manuscript.S07.Lemma03CylinderSpaces
  (TubeJetTuple TubeVel TubePres WallProfile tubeVal shiftCylinderClosure
   pushPeriodicField liftField_pushPeriodicField hasClosedTubeHolder_pushPeriodicField
   velocityO2EquivariantOn_pushPeriodicField scalarO2InvariantOn_pushPeriodicField
   exists_pullToTubeVel exists_pullToTubePres
   wallFieldOfProfile wallFieldOfProfile_wallPullback
   hasWallHolder_wallFieldOfProfile velocityO2EquivariantOn_wallFieldOfProfile
   profileOfWallField graphMap graphMap_mem_liftedTube_iff
   graphMap_mem_liftedClosedTube_iff graphMap_symm_mem_cylinderClosure_iff
   graphMap_image_cylinderTube graphMap_image_cylinderClosure
   hasFDerivWithinAt_liftField_pushPeriodicField_closure
   fderivWithin_liftField_pushPeriodicField tubeFDerivCLM)
open DropFormation.Manuscript.AppF.Lemma05StokesAgreement
  (augmentedStokes_capillary_ell_zero classicalStokes_hasClosedTubeHolder)

noncomputable section

section CylinderTubeBridges

private theorem shiftCylinderClosure_eq_axialPeriodShift {L : ℝ} (x : ↥cylinderClosure) :
    shiftCylinderClosure L x =
      ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ := by
  ext i; fin_cases i <;> simp [shiftCylinderClosure, S07.Lemma03CylinderSpaces.axialShift,
    axialPeriodShift]

private def curry2CLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Cartesian) F →L[ℝ]
      (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ Cartesian
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Cartesian) F) (Cartesian →L[ℝ] F)
      (continuousMultilinearCurryFin1 ℝ Cartesian F).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F).toContinuousLinearEquiv.toContinuousLinearMap

private def uncurry2CLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (Cartesian →L[ℝ] Cartesian →L[ℝ] F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Cartesian) F :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ Cartesian (Cartesian →L[ℝ] F)
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Cartesian) F)
      (continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] private theorem curry2CLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Cartesian) F) (v w : Cartesian) :
    curry2CLM F M v w = M ![v, w] := by
  change (continuousMultilinearCurryFin1 ℝ Cartesian F
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F M v)) w = M ![v, w]
  rw [continuousMultilinearCurryFin1_apply]
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F M v) (fun _ => w) =
    M ![v, w]
  rw [continuousMultilinearCurryLeftEquiv_apply]
  congr 1
  ext i; fin_cases i <;> rfl

@[simp] private theorem uncurry2CLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Cartesian →L[ℝ] Cartesian →L[ℝ] F) (m : Fin 2 → Cartesian) :
    uncurry2CLM F B m = B (m 0) (m 1) := by
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F).symm
    (((continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp B) m =
    B (m 0) (m 1)
  rw [continuousMultilinearCurryLeftEquiv_symm_apply]
  change (continuousMultilinearCurryFin1 ℝ Cartesian F).symm (B (m 0)) (Fin.tail m) = B (m 0) (m 1)
  rw [continuousMultilinearCurryFin1_symm_apply]
  rfl

private def cylHolderCompCLM {α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (f : CylinderHolder α E) : CylinderHolder α F :=
  CylinderHolder.ofBounds (T.continuous.comp f.continuous_toFun)
    (‖T‖ * ‖f‖) (‖T‖ * ‖f‖) (by positivity) (by positivity)
    (fun x => (T.le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg T)))
    (fun x y => by
      change ‖T (f x) - T (f y)‖ ≤ ‖T‖ * ‖f‖ * dist x.1 y.1 ^ α
      rw [← T.map_sub]
      refine (T.le_opNorm (f x - f y)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (f.norm_sub_le_holder x y) (norm_nonneg T))

@[simp] private theorem cylHolderCompCLM_apply {α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (f : CylinderHolder α E) (x : ↥cylinderClosure) :
    cylHolderCompCLM T f x = T (f x) :=
  CylinderHolder.ofBounds_apply _ _ _ _ _ _ _ x

private theorem cylHolderCompCLM_toCartesian {α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (f : CylinderHolder α E) :
    (cylHolderCompCLM T f).toCartesian = T ∘ f.toCartesian := by
  classical
  funext x
  by_cases hx : x ∈ cylinderClosure
  · rw [CylinderHolder.toCartesian_apply_mem _ hx, Function.comp_apply,
      CylinderHolder.toCartesian_apply_mem _ hx, cylHolderCompCLM_apply]
  · rw [CylinderHolder.toCartesian_apply_notMem _ hx, Function.comp_apply,
      CylinderHolder.toCartesian_apply_notMem _ hx, map_zero]

private def cyl0ToTube0 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : PeriodicCyl0 L α F) : TubeJetTuple L 0 α F :=
  let curry0 := (continuousMultilinearCurryFin0 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap
  let f : (j : Fin 1) → CylinderHolder α (ContinuousMultilinearMap ℝ (fun _ : Fin j.val => Cartesian) F) :=
    fun ⟨j, hj⟩ => match j, hj with
    | 0, _ => cylHolderCompCLM curry0 u.val
  ⟨f,
    ⟨fun j => Fin.elim0 j, fun j x => by
      fin_cases j
      change cylHolderCompCLM curry0 u.val (shiftCylinderClosure L x) =
        cylHolderCompCLM curry0 u.val x
      simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg curry0 (u.property x)⟩⟩

@[simp] private theorem tubeVal_cyl0ToTube0 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : PeriodicCyl0 L α F) (x : ↥cylinderClosure) :
    tubeVal (cyl0ToTube0 u) x = u.val x := by
  dsimp only [tubeVal, cyl0ToTube0]
  rw [cylHolderCompCLM_apply]
  change (continuousMultilinearCurryFin0 ℝ Cartesian F).symm (u.val x) Fin.elim0 = u.val x
  simp [continuousMultilinearCurryFin0_symm_apply]

private def cyl1ToTube1 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl1 L α F) : TubeJetTuple L 1 α F :=
  let curry0 := (continuousMultilinearCurryFin0 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap
  let curry1 := (continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap
  let f : (j : Fin 2) → CylinderHolder α (ContinuousMultilinearMap ℝ (fun _ : Fin j.val => Cartesian) F) :=
    fun ⟨j, hj⟩ => match j, hj with
    | 0, _ => cylHolderCompCLM curry0 (cyl1Val L α F u).val
    | 1, _ => cylHolderCompCLM curry1 (cyl1Deriv L α F u).val
  ⟨f,
    ⟨fun j x hx => by
      fin_cases j
      have hxCl := subset_cylinderClosure_of_mem_tube hx
      have hBase : HasFDerivAt (cyl1Val L α F u).val.toCartesian
          ((cyl1Deriv L α F u).val ⟨x, hxCl⟩) x := u.toSub.property x hx
      have hComp : HasFDerivAt (curry0 ∘ (cyl1Val L α F u).val.toCartesian)
          (curry0.comp ((cyl1Deriv L α F u).val ⟨x, hxCl⟩)) x :=
        curry0.hasFDerivAt.comp x hBase
      rw [← cylHolderCompCLM_toCartesian curry0 (cyl1Val L α F u).val] at hComp
      have hDer : curry0.comp ((cyl1Deriv L α F u).val ⟨x, hxCl⟩) =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
            ((f ⟨1, by decide⟩).toCartesian x) := by
        ext v m
        rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
        change curry0 ((cyl1Deriv L α F u).val ⟨x, hxCl⟩ v) m =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
            (curry1 ((cyl1Deriv L α F u).val ⟨x, hxCl⟩)) v m
        rw [continuousMultilinearCurryLeftEquiv_apply, Subsingleton.elim m Fin.elim0]
        change ((cyl1Deriv L α F u).val ⟨x, hxCl⟩ v) =
          (continuousMultilinearCurryFin1 ℝ Cartesian F).symm
            ((cyl1Deriv L α F u).val ⟨x, hxCl⟩) (Fin.cons v Fin.elim0)
        rw [continuousMultilinearCurryFin1_symm_apply]
        rfl
      exact hDer ▸ hComp,
    fun j x => by
      fin_cases j
      · change cylHolderCompCLM curry0 (cyl1Val L α F u).val (shiftCylinderClosure L x) =
          cylHolderCompCLM curry0 (cyl1Val L α F u).val x
        simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
        exact congrArg curry0 ((cyl1Val L α F u).property x)
      · change cylHolderCompCLM curry1 (cyl1Deriv L α F u).val (shiftCylinderClosure L x) =
          cylHolderCompCLM curry1 (cyl1Deriv L α F u).val x
        simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
        exact congrArg curry1 ((cyl1Deriv L α F u).property x)⟩⟩

@[simp] private theorem tubeVal_cyl1ToTube1 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl1 L α F) (x : ↥cylinderClosure) :
    tubeVal (cyl1ToTube1 u) x = (cyl1Val L α F u).val x := by
  change (continuousMultilinearCurryFin0 ℝ Cartesian F).symm ((cyl1Val L α F u).val x) Fin.elim0 =
    (cyl1Val L α F u).val x
  simp [continuousMultilinearCurryFin0_symm_apply]

private def cyl2ToTube2 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl2 L α F) : TubeJetTuple L 2 α F :=
  let curry0 := (continuousMultilinearCurryFin0 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap
  let curry1 := (continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap
  let f : (j : Fin 3) → CylinderHolder α (ContinuousMultilinearMap ℝ (fun _ : Fin j.val => Cartesian) F) :=
    fun ⟨j, hj⟩ => match j, hj with
    | 0, _ => cylHolderCompCLM curry0 (cyl2Val L α F u).val
    | 1, _ => cylHolderCompCLM curry1 (cyl2D1 L α F u).val
    | 2, _ => cylHolderCompCLM (uncurry2CLM F) (cyl2D2 L α F u).val
  ⟨f,
    ⟨fun j x hx => by
      have hxCl := subset_cylinderClosure_of_mem_tube hx
      fin_cases j
      · have hBase : HasFDerivAt (cyl2Val L α F u).val.toCartesian
            ((cyl2D1 L α F u).val ⟨x, hxCl⟩) x := (cyl2ToCyl1 L α F u).toSub.property x hx
        have hComp := curry0.hasFDerivAt.comp x hBase
        rw [← cylHolderCompCLM_toCartesian curry0 (cyl2Val L α F u).val] at hComp
        have hDer : curry0.comp ((cyl2D1 L α F u).val ⟨x, hxCl⟩) =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
              ((f ⟨1, by decide⟩).toCartesian x) := by
          ext v m
          rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
          change curry0 ((cyl2D1 L α F u).val ⟨x, hxCl⟩ v) m =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
              (curry1 ((cyl2D1 L α F u).val ⟨x, hxCl⟩)) v m
          rw [continuousMultilinearCurryLeftEquiv_apply, Subsingleton.elim m Fin.elim0]
          change ((cyl2D1 L α F u).val ⟨x, hxCl⟩ v) =
            (continuousMultilinearCurryFin1 ℝ Cartesian F).symm
              ((cyl2D1 L α F u).val ⟨x, hxCl⟩) (Fin.cons v Fin.elim0)
          rw [continuousMultilinearCurryFin1_symm_apply]
          rfl
        exact hDer ▸ hComp
      · have hBase : HasFDerivAt (cyl2D1 L α F u).val.toCartesian
            ((cyl2D2 L α F u).val ⟨x, hxCl⟩) x := u.toSub.property x hx
        have hComp := curry1.hasFDerivAt.comp x hBase
        rw [← cylHolderCompCLM_toCartesian curry1 (cyl2D1 L α F u).val] at hComp
        have hDer : curry1.comp ((cyl2D2 L α F u).val ⟨x, hxCl⟩) =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
              ((f ⟨2, by decide⟩).toCartesian x) := by
          ext v m
          rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
          change curry1 (((cyl2D2 L α F u).val ⟨x, hxCl⟩) v) m =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
              (uncurry2CLM F ((cyl2D2 L α F u).val ⟨x, hxCl⟩)) v m
          rw [continuousMultilinearCurryLeftEquiv_apply, uncurry2CLM_apply]
          change ((cyl2D2 L α F u).val ⟨x, hxCl⟩ v) (m 0) =
            ((cyl2D2 L α F u).val ⟨x, hxCl⟩ v) ((Fin.cons v m : Fin 2 → Cartesian) 1)
          rfl
        exact hDer ▸ hComp,
    fun j x => by
      fin_cases j
      · change cylHolderCompCLM curry0 (cyl2Val L α F u).val (shiftCylinderClosure L x) =
          cylHolderCompCLM curry0 (cyl2Val L α F u).val x
        simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
        exact congrArg curry0 ((cyl2Val L α F u).property x)
      · change cylHolderCompCLM curry1 (cyl2D1 L α F u).val (shiftCylinderClosure L x) =
          cylHolderCompCLM curry1 (cyl2D1 L α F u).val x
        simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
        exact congrArg curry1 ((cyl2D1 L α F u).property x)
      · change cylHolderCompCLM (uncurry2CLM F) (cyl2D2 L α F u).val (shiftCylinderClosure L x) =
          cylHolderCompCLM (uncurry2CLM F) (cyl2D2 L α F u).val x
        simp only [cylHolderCompCLM_apply, shiftCylinderClosure_eq_axialPeriodShift]
        exact congrArg (uncurry2CLM F) ((cyl2D2 L α F u).property x)⟩⟩

@[simp] private theorem tubeVal_cyl2ToTube2 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl2 L α F) (x : ↥cylinderClosure) :
    tubeVal (cyl2ToTube2 u) x = (cyl2Val L α F u).val x := by
  change (continuousMultilinearCurryFin0 ℝ Cartesian F).symm ((cyl2Val L α F u).val x) Fin.elim0 =
    (cyl2Val L α F u).val x
  simp [continuousMultilinearCurryFin0_symm_apply]

private def tube1ToCyl1 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 1 α F) : Cyl1 L α F :=
  let c0 := (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  let c1 := (continuousMultilinearCurryFin1 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  let p0 : PeriodicCyl0 L α F :=
    ⟨cylHolderCompCLM c0 (u.1 0), fun x => by
      simp only [cylHolderCompCLM_apply, ← shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg c0 (u.2.2 0 x)⟩
  let p1 : PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
    ⟨cylHolderCompCLM c1 (u.1 1), fun x => by
      simp only [cylHolderCompCLM_apply, ← shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg c1 (u.2.2 1 x)⟩
  ⟨⟨(p0, p1), fun x hx => by
    have hxCl := subset_cylinderClosure_of_mem_tube hx
    have hBase : HasFDerivAt (u.1 0).toCartesian
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
          ((u.1 1).toCartesian x)) x := u.2.1 0 x hx
    have hComp := c0.hasFDerivAt.comp x hBase
    rw [← cylHolderCompCLM_toCartesian c0 (u.1 0)] at hComp
    have hDer : c0.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
          ((u.1 1).toCartesian x)) = p1.val ⟨x, hxCl⟩ := by
      ext v
      rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
      change continuousMultilinearCurryFin0 ℝ Cartesian F
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
            ((u.1 1 ⟨x, hxCl⟩)) v) =
        continuousMultilinearCurryFin1 ℝ Cartesian F (u.1 1 ⟨x, hxCl⟩) v
      rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryLeftEquiv_apply,
        continuousMultilinearCurryFin1_apply]
      congr 1; ext i; fin_cases i; rfl
    exact hDer ▸ hComp⟩⟩

@[simp] private theorem cyl1Val_tube1ToCyl1 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 1 α F) (x : ↥cylinderClosure) :
    (cyl1Val L α F (tube1ToCyl1 u)).val x = tubeVal u x := by
  change continuousMultilinearCurryFin0 ℝ Cartesian F (u.1 0 x) = u.1 0 x Fin.elim0
  rw [continuousMultilinearCurryFin0_apply]
  congr 1
  exact Subsingleton.elim _ _

private def tube2ToCyl2 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 2 α F) : Cyl2 L α F :=
  let c0 := (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  let c1 := (continuousMultilinearCurryFin1 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  let c2 := curry2CLM F
  let p0 : PeriodicCyl0 L α F :=
    ⟨cylHolderCompCLM c0 (u.1 0), fun x => by
      simp only [cylHolderCompCLM_apply, ← shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg c0 (u.2.2 0 x)⟩
  let p1 : PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
    ⟨cylHolderCompCLM c1 (u.1 1), fun x => by
      simp only [cylHolderCompCLM_apply, ← shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg c1 (u.2.2 1 x)⟩
  let p2 : PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
    ⟨cylHolderCompCLM c2 (u.1 2), fun x => by
      simp only [cylHolderCompCLM_apply, ← shiftCylinderClosure_eq_axialPeriodShift]
      exact congrArg c2 (u.2.2 2 x)⟩
  let c1Part : Cyl1 L α F :=
    ⟨⟨(p0, p1), fun x hx => by
      have hxCl := subset_cylinderClosure_of_mem_tube hx
      have hBase : HasFDerivAt (u.1 0).toCartesian
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
            ((u.1 1).toCartesian x)) x := u.2.1 0 x hx
      have hComp := c0.hasFDerivAt.comp x hBase
      rw [← cylHolderCompCLM_toCartesian c0 (u.1 0)] at hComp
      have hDer : c0.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
            ((u.1 1).toCartesian x)) = p1.val ⟨x, hxCl⟩ := by
        ext v
        rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
        change continuousMultilinearCurryFin0 ℝ Cartesian F
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
              ((u.1 1 ⟨x, hxCl⟩)) v) =
          continuousMultilinearCurryFin1 ℝ Cartesian F (u.1 1 ⟨x, hxCl⟩) v
        rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryLeftEquiv_apply,
          continuousMultilinearCurryFin1_apply]
        congr 1; ext i; fin_cases i; rfl
      exact hDer ▸ hComp⟩⟩
  ⟨⟨(c1Part, p2), fun x hx => by
    have hxCl := subset_cylinderClosure_of_mem_tube hx
    have hBase : HasFDerivAt (u.1 1).toCartesian
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
          ((u.1 2).toCartesian x)) x := u.2.1 1 x hx
    have hComp := c1.hasFDerivAt.comp x hBase
    rw [← cylHolderCompCLM_toCartesian c1 (u.1 1)] at hComp
    have hDer : c1.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
          ((u.1 2).toCartesian x)) = p2.val ⟨x, hxCl⟩ := by
      ext v w
      rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
      change continuousMultilinearCurryFin1 ℝ Cartesian F
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
            ((u.1 2 ⟨x, hxCl⟩)) v) w =
        curry2CLM F (u.1 2 ⟨x, hxCl⟩) v w
      rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply,
        curry2CLM_apply]
      congr 1; ext i; fin_cases i <;> rfl
    exact hDer ▸ hComp⟩⟩

@[simp] private theorem cyl2Val_tube2ToCyl2 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 2 α F) (x : ↥cylinderClosure) :
    (cyl2Val L α F (tube2ToCyl2 u)).val x = tubeVal u x := by
  change continuousMultilinearCurryFin0 ℝ Cartesian F (u.1 0 x) = u.1 0 x Fin.elim0
  rw [continuousMultilinearCurryFin0_apply]
  congr 1
  exact Subsingleton.elim _ _

end CylinderTubeBridges

section ShiftChart

/-- Parameter validity on `Param L α`: positive radius and positive axial Jacobian `1 + a ψ'`. -/
def ParamValid (L α : ℝ) (p : Param L α) : Prop :=
  (∀ z : AddCircle L, 0 < p.2.1 z) ∧
  (∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z)

theorem exists_pos_lower_bound_periodic {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hgC : Continuous g) (hgP : Function.Periodic g L) (hgPos : ∀ z, 0 < g z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, c ≤ g z := by
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, hL.le⟩
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMinOn hne hgC.continuousOn
  refine ⟨g z₀, hgPos z₀, fun z => ?_⟩
  let r := toIcoMod hL 0 z
  have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
  have hz : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
  rw [← hz, hgP.zsmul (toIcoDiv hL 0 z) r]
  exact hz₀ hr

theorem exists_upper_bound_periodic {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hgC : Continuous g) (hgP : Function.Periodic g L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |g z| ≤ M := by
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, hL.le⟩
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn hne hgC.abs.continuousOn
  refine ⟨|g z₀|, abs_nonneg _, fun z => ?_⟩
  let r := toIcoMod hL 0 z
  have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
  have hz : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
  rw [← hz, hgP.zsmul (toIcoDiv hL 0 z) r]
  exact hz₀ hr

/-- Axial shift map `Z_a(z) = z + a ψ(z)`. -/
def shiftAx (L : ℝ) {α : ℝ} (p : Param L α) (z : ℝ) : ℝ :=
  z + p.1 * liftCircle L p.2.2 z

theorem contDiff_shiftAx {L α : ℝ} (p : Param L α) : ContDiff ℝ 3 (shiftAx L p) :=
  contDiff_id.add (contDiff_const.mul p.2.2.val.property.1)

theorem contDiff_shiftAx_top {L α : ℝ} (p : Param L α)
    (hSmooth : p.2.2.val ∈ smoothHolderProfiles L 3 α) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (shiftAx L p) :=
  contDiff_id.add (contDiff_const.mul hSmooth)

theorem shiftAx_add_L {L α : ℝ} (p : Param L α) (z : ℝ) :
    shiftAx L p (z + L) = shiftAx L p z + L := by
  unfold shiftAx
  rw [liftCircle_periodic p.2.2 z]
  ring

theorem shiftAx_add_zsmul {L α : ℝ} (p : Param L α) (m : ℤ) (z : ℝ) :
    shiftAx L p (z + m • L) = shiftAx L p z + m • L := by
  unfold shiftAx
  have hPer : Function.Periodic (liftCircle L p.2.2) L := fun x => liftCircle_periodic p.2.2 x
  rw [hPer.zsmul m z]
  ring

theorem deriv_shiftAx {L α : ℝ} (p : Param L α) (z : ℝ) :
    deriv (shiftAx L p) z = 1 + p.1 * deriv (liftCircle L p.2.2) z := by
  have h1 : HasDerivAt (fun x => x) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (liftCircle L p.2.2) (deriv (liftCircle L p.2.2) z) z :=
    (p.2.2.val.property.1.differentiable (by norm_num) z).hasDerivAt
  exact (h1.add (h2.const_mul p.1)).deriv

theorem shiftAx_strictMono {L α : ℝ} (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) :
    StrictMono (shiftAx L p) :=
  strictMono_of_deriv_pos fun z => by rw [deriv_shiftAx]; exact hz z

theorem shiftAx_bijective {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) :
    Function.Bijective (shiftAx L p) := by
  refine ⟨(shiftAx_strictMono p hz).injective, fun y => ?_⟩
  let N : ℕ := Nat.ceil (|y - shiftAx L p 0| / L) + 1
  have hN : |y - shiftAx L p 0| ≤ (N : ℝ) * L := by
    have hc : |y - shiftAx L p 0| / L ≤ (N : ℝ) := by
      have : |y - shiftAx L p 0| / L ≤ ↑(Nat.ceil (|y - shiftAx L p 0| / L)) := Nat.le_ceil _
      have : (Nat.ceil (|y - shiftAx L p 0| / L) : ℝ) ≤ (N : ℝ) := by
        dsimp [N]; push_cast; linarith
      linarith
    exact (div_le_iff₀ hL).mp hc
  have hLower : shiftAx L p (-(N : ℤ) • L) ≤ y := by
    rw [show (-(N : ℤ) • L) = 0 + (-(N : ℤ)) • L by simp, shiftAx_add_zsmul]
    simp only [neg_smul, zsmul_eq_mul, Int.cast_natCast]
    linarith [(abs_le.mp hN).1]
  have hUpper : y ≤ shiftAx L p ((N : ℤ) • L) := by
    rw [show ((N : ℤ) • L) = 0 + (N : ℤ) • L by simp, shiftAx_add_zsmul]
    simp only [zsmul_eq_mul, Int.cast_natCast]
    linarith [(abs_le.mp hN).2]
  have hLe : -(N : ℤ) • L ≤ (N : ℤ) • L := by
    simp only [neg_smul, zsmul_eq_mul, Int.cast_natCast]
    nlinarith [hL.le, show (0 : ℝ) ≤ N by positivity]
  obtain ⟨z, _, hzy⟩ := intermediate_value_Icc hLe (contDiff_shiftAx p).continuous.continuousOn
    ⟨hLower, hUpper⟩
  exact ⟨z, hzy⟩

/-- Order isomorphism `shiftAxOrderIso` and its inverse `shiftAxInv`. -/
def shiftAxOrderIso {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective (shiftAx L p) (shiftAx_bijective hL p hz)
  map_rel_iff' := (shiftAx_strictMono p hz).le_iff_le

def shiftAxInv {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (y : ℝ) : ℝ :=
  (shiftAxOrderIso hL p hz).symm y

@[simp] theorem shiftAx_shiftAxInv {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (y : ℝ) :
    shiftAx L p (shiftAxInv hL p hz y) = y :=
  (shiftAxOrderIso hL p hz).apply_symm_apply y

@[simp] theorem shiftAxInv_shiftAx {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (z : ℝ) :
    shiftAxInv hL p hz (shiftAx L p z) = z :=
  (shiftAxOrderIso hL p hz).symm_apply_apply z

theorem continuous_shiftAxInv {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) :
    Continuous (shiftAxInv hL p hz) :=
  (shiftAxOrderIso hL p hz).toHomeomorph.continuous_symm

theorem shiftAxInv_add_zsmul {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (m : ℤ) (y : ℝ) :
    shiftAxInv hL p hz (y + m • L) = shiftAxInv hL p hz y + m • L := by
  apply (shiftAx_strictMono p hz).injective
  rw [shiftAx_shiftAxInv, shiftAx_add_zsmul, shiftAx_shiftAxInv]

theorem shiftAxInv_add_L {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (y : ℝ) :
    shiftAxInv hL p hz (y + L) = shiftAxInv hL p hz y + L := by
  simpa using shiftAxInv_add_zsmul hL p hz 1 y

theorem contDiff_shiftAxInv_of {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z)
    {n : ℕ∞ω} (hn : n ≠ 0) (hC : ContDiff ℝ n (shiftAx L p)) :
    ContDiff ℝ n (shiftAxInv hL p hz) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hCy : ContDiffAt ℝ n (shiftAx L p) (shiftAxInv hL p hz y) := hC.contDiffAt
  have hNe : deriv (shiftAx L p) (shiftAxInv hL p hz y) ≠ 0 := by
    rw [deriv_shiftAx]
    exact (hz _).ne'
  have hD := ((hCy.differentiableAt hn).hasDerivAt).hasFDerivAt_equiv hNe
  let W := ContDiffAt.localInverse hCy hD hn
  have hWC : ContDiffAt ℝ n W y := by
    have hW := ContDiffAt.to_localInverse hCy hD hn
    rwa [shiftAx_shiftAxInv] at hW
  have hNear := (continuous_shiftAxInv hL p hz).continuousAt.eventually
    (ContDiffAt.hasStrictFDerivAt' hCy hD hn).eventually_left_inverse
  have hEq : shiftAxInv hL p hz =ᶠ[𝓝 y] W := by
    filter_upwards [hNear] with w hw
    change W (shiftAx L p (shiftAxInv hL p hz w)) = shiftAxInv hL p hz w at hw
    rw [shiftAx_shiftAxInv] at hw
    exact hw.symm
  exact hWC.congr_of_eventuallyEq hEq

theorem contDiff_shiftAxInv {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) :
    ContDiff ℝ 3 (shiftAxInv hL p hz) :=
  contDiff_shiftAxInv_of hL p hz (by decide) (contDiff_shiftAx p)

theorem deriv_shiftAxInv {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (y : ℝ) :
    deriv (shiftAxInv hL p hz) y =
      (1 + p.1 * deriv (liftCircle L p.2.2) (shiftAxInv hL p hz y))⁻¹ := by
  have hDiffInv : DifferentiableAt ℝ (shiftAxInv hL p hz) y :=
    (contDiff_shiftAxInv hL p hz).differentiable (by norm_num) y
  have hDiffAx : DifferentiableAt ℝ (shiftAx L p) (shiftAxInv hL p hz y) :=
    (contDiff_shiftAx p).differentiable (by norm_num) _
  have hComp : deriv (fun w => shiftAx L p (shiftAxInv hL p hz w)) y =
      deriv (shiftAx L p) (shiftAxInv hL p hz y) * deriv (shiftAxInv hL p hz) y :=
    (hDiffAx.hasDerivAt.comp y hDiffInv.hasDerivAt).deriv
  have hId : (fun w => shiftAx L p (shiftAxInv hL p hz w)) = id := funext (shiftAx_shiftAxInv hL p hz)
  rw [hId] at hComp
  change deriv (fun x : ℝ => x) y = _ at hComp
  rw [deriv_id'', deriv_shiftAx] at hComp
  exact eq_inv_of_mul_eq_one_right hComp.symm

/-- Shifted periodic radius profile `h_Z(Z) = v(Z_a⁻¹(Z))` on `AddCircle L`. -/
def shiftProfileFun {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) : AddCircle L → ℝ :=
  Quotient.lift (fun ζ => liftCircle L p.2.1 (shiftAxInv hL p hz ζ)) fun a b hab => by
    have hab' : -a + b ∈ AddSubgroup.zmultiples L := (QuotientAddGroup.leftRel_apply).mp hab
    rw [AddSubgroup.mem_zmultiples_iff] at hab'
    obtain ⟨m, hm⟩ := hab'
    have hb : b = a + m • L := by linarith [show (m : ℤ) • L = m • L from rfl]
    rw [hb, shiftAxInv_add_zsmul hL p hz m a]
    have hPer : Function.Periodic (liftCircle L p.2.1) L := fun x => liftCircle_periodic p.2.1 x
    exact (hPer.zsmul m _).symm

theorem liftCircle_shiftProfileFun {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (ζ : ℝ) :
    liftCircle L (shiftProfileFun hL p hz) ζ = liftCircle L p.2.1 (shiftAxInv hL p hz ζ) := rfl

theorem shiftProfileFun_pos {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (z : AddCircle L) :
    0 < shiftProfileFun hL p hp.2 z :=
  Quotient.inductionOn z fun ζ => hp.1 ((shiftAxInv hL p hp.2 ζ : ℝ) : AddCircle L)

theorem contDiff_shiftProfileFun {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) :
    ContDiff ℝ 3 (liftCircle L (shiftProfileFun hL p hz)) := by
  change ContDiff ℝ 3 (fun ζ => liftCircle L p.2.1 (shiftAxInv hL p hz ζ))
  exact p.2.1.val.property.1.comp (contDiff_shiftAxInv hL p hz)

/-- Global cylinder-to-liquid diffeomorphism `Φ_p(y', z) = (v(z) y', Z_a(z))`. -/
def axialShiftHomeo {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) : Cartesian ≃ₜ Cartesian where
  toFun x := WithLp.toLp 2 ![x 0, x 1, shiftAx L p (x 2)]
  invFun y := WithLp.toLp 2 ![y 0, y 1, shiftAxInv hL p hz (y 2)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i; fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
    · exact (contDiff_shiftAx p).continuous.comp (EuclideanSpace.proj 2).continuous
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i; fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
    · exact (continuous_shiftAxInv hL p hz).comp (EuclideanSpace.proj 2).continuous

def shiftChart {L α : ℝ} (hL : 0 < L) (p : Param L α) (hp : ParamValid L α p) :
    Cartesian ≃ₜ Cartesian :=
  (axialShiftHomeo hL p hp.2).trans
    (graphMap (shiftProfileFun hL p hp.2)
      (contDiff_shiftProfileFun hL p hp.2).continuous (shiftProfileFun_pos hL p hp))

theorem shiftChart_apply {L α : ℝ} (hL : 0 < L) (p : Param L α) (hp : ParamValid L α p)
    (x : Cartesian) :
    shiftChart hL p hp x =
      WithLp.toLp 2 ![liftCircle L p.2.1 (x 2) * x 0,
        liftCircle L p.2.1 (x 2) * x 1, shiftAx L p (x 2)] := by
  change radialMap (fun z => liftCircle L (shiftProfileFun hL p hp.2) z / 1)
      (axialShiftHomeo hL p hp.2 x) = _
  ext i
  fin_cases i <;>
    simp [radialMap, axialShiftHomeo, liftCircle_shiftProfileFun]

theorem axialShiftHomeo_mem_cylinderClosure_iff {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (x : Cartesian) :
    axialShiftHomeo hL p hz x ∈ cylinderClosure ↔ x ∈ cylinderClosure := by
  simp only [mem_cylinderClosure_iff]
  rfl

theorem axialShiftHomeo_mem_cylinderTube_iff {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hz : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L p.2.2) z) (x : Cartesian) :
    axialShiftHomeo hL p hz x ∈ cylinderTube ↔ x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1
  rfl

theorem shiftChart_mem_liftedClosedTube_iff {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (x : Cartesian) :
    shiftChart hL p hp x ∈ liftedClosedTube (shiftProfileFun hL p hp.2) ↔ x ∈ cylinderClosure := by
  dsimp only [shiftChart, Homeomorph.trans_apply]
  rw [graphMap_mem_liftedClosedTube_iff, axialShiftHomeo_mem_cylinderClosure_iff]

theorem shiftChart_mem_liftedTube_iff {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (x : Cartesian) :
    shiftChart hL p hp x ∈ liftedTube (shiftProfileFun hL p hp.2) ↔ x ∈ cylinderTube := by
  dsimp only [shiftChart, Homeomorph.trans_apply]
  rw [graphMap_mem_liftedTube_iff, axialShiftHomeo_mem_cylinderTube_iff]

theorem shiftChart_symm_mem_cylinderClosure_iff {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (y : Cartesian) :
    (shiftChart hL p hp).symm y ∈ cylinderClosure ↔
      y ∈ liftedClosedTube (shiftProfileFun hL p hp.2) := by
  rw [← shiftChart_mem_liftedClosedTube_iff hL p hp, (shiftChart hL p hp).apply_symm_apply]

theorem shiftChart_add_zsmul {L α : ℝ} (hL : 0 < L) (p : Param L α) (hp : ParamValid L α p)
    (m : ℤ) (x : Cartesian) :
    shiftChart hL p hp (x + (m : ℝ) • EuclideanSpace.single (2 : Fin 3) L) =
      shiftChart hL p hp x + (m : ℝ) • EuclideanSpace.single (2 : Fin 3) L := by
  ext i
  have hPer : Function.Periodic (liftCircle L p.2.1) L := fun z => liftCircle_periodic p.2.1 z
  fin_cases i
  · simp [shiftChart_apply]; left; simpa [zsmul_eq_mul] using hPer.zsmul m (x 2)
  · simp [shiftChart_apply]; left; simpa [zsmul_eq_mul] using hPer.zsmul m (x 2)
  · simpa [shiftChart_apply] using shiftAx_add_zsmul p m (x 2)

/-- Purely axial diffeomorphism `T(y) = (y₀, y₁, τ(y₂))` preserving `PeriodicCyl0/Cyl1/Cyl2`
and `O(2)` equivariance. -/
private def axTrans (τ : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![x 0, x 1, τ (x 2)]

private def axTransDeriv (τ : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  ContinuousLinearMap.id ℝ Cartesian +
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)
      ((deriv τ (x 2) - 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

private theorem axTransDeriv_apply (τ : ℝ → ℝ) (x w : Cartesian) :
    axTransDeriv τ x w = WithLp.toLp 2 ![w 0, w 1, deriv τ (x 2) * w 2] := by
  ext i
  fin_cases i
  · simp [axTransDeriv]
  · simp [axTransDeriv]
  · simp [axTransDeriv]; ring

private def axTransDeriv2 (τ : ℝ → ℝ) (x : Cartesian) :
    Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian :=
  (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)
      (deriv (deriv τ) (x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

private theorem axTransDeriv2_apply (τ : ℝ → ℝ) (x v w : Cartesian) :
    axTransDeriv2 τ x v w =
      WithLp.toLp 2 ![0, 0, deriv (deriv τ) (x 2) * v 2 * w 2] := by
  ext i
  fin_cases i
  · simp [axTransDeriv2]
  · simp [axTransDeriv2]
  · simp [axTransDeriv2]; ring

private theorem contDiff_deriv_succ {n : ℕ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) τ) :
    ContDiff ℝ (n : ℕ∞ω) (deriv τ) := by
  have hF : ContDiff ℝ (n : ℕ∞ω) (fderiv ℝ τ) :=
    hτ.fderiv_right (m := (n : ℕ∞ω)) (by exact_mod_cast le_rfl)
  have hA : ContDiff ℝ (n : ℕ∞ω) (fun z => fderiv ℝ τ z (1 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hF
  have hEq : (fun z => fderiv ℝ τ z (1 : ℝ)) = deriv τ := funext fun z => by
    have hD := (hτ.differentiable (by exact_mod_cast Nat.succ_ne_zero n) z).hasDerivAt.hasFDerivAt.fderiv
    rw [hD]
    simp
  rwa [hEq] at hA

private theorem hasFDerivAt_axTrans {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (x : Cartesian) :
    HasFDerivAt (axTrans τ) (axTransDeriv τ x) x := by
  have hc0 : HasFDerivAt (fun y : Cartesian => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : Cartesian => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hDiff : HasDerivAt τ (deriv τ (x 2)) (x 2) := (hτ.differentiable (by norm_num) (x 2)).hasDerivAt
  have hc2 : HasFDerivAt (fun y : Cartesian => τ (y 2))
      (deriv τ (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    hDiff.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hFun : axTrans τ = fun y =>
      (y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (τ (y 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext y i; fin_cases i <;> simp [axTrans]
  rw [hFun]
  have hSum := ((hc0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hc1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (hc2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hEq : (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
      (deriv τ (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = axTransDeriv τ x := by
    ext w i
    rw [axTransDeriv_apply]
    fin_cases i <;> simp
  exact hEq ▸ hSum

private theorem hasFDerivAt_axTransDeriv {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (x : Cartesian) :
    HasFDerivAt (axTransDeriv τ) (axTransDeriv2 τ x) x := by
  have hτ' : ContDiff ℝ 1 (deriv τ) := contDiff_deriv_succ (n := 1) hτ
  have hDiff : HasDerivAt (deriv τ) (deriv (deriv τ) (x 2)) (x 2) :=
    (hτ'.differentiable (by norm_num) (x 2)).hasDerivAt
  have hC : HasFDerivAt (fun y : Cartesian => deriv τ (y 2) - 1)
      (deriv (deriv τ) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x := by
    simpa [Function.comp_def] using
      (hDiff.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt).sub_const 1
  have hR := (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).hasFDerivAt.comp x
    (hC.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hFun : axTransDeriv τ = fun y =>
      ContinuousLinearMap.id ℝ Cartesian +
        (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))
          ((deriv τ (y 2) - 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := rfl
  have hDer : 0 + (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
      ((deriv (deriv τ) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = axTransDeriv2 τ x := by
    ext v w i
    rw [axTransDeriv2_apply]
    fin_cases i
    · simp
    · simp
    · simp
  rw [hFun, ← hDer]
  exact (hasFDerivAt_const _ x).add hR

private def periodicHolderOfSmoothAx {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgP : Function.Periodic g L) :
    PeriodicCyl0 L α ℝ :=
  let hgC : Continuous g := hg.continuous
  let hg'C : Continuous (deriv g) := hg.continuous_deriv (by decide)
  let hg'P : Function.Periodic (deriv g) L := fun z => by
    have hEq : (fun w => g (w + L)) = g := funext hgP
    have hD := congrFun (congrArg deriv hEq) z
    simpa [deriv_comp_add_const] using hD
  let exB := exists_upper_bound_periodic hL hgC hgP
  let exM := exists_upper_bound_periodic hL hg'C hg'P
  let B := exB.choose
  let hB := exB.choose_spec.1
  let hB_le := exB.choose_spec.2
  let M := exM.choose
  let hM := exM.choose_spec.1
  let hM_le := exM.choose_spec.2
  let hLip : ∀ x y : ℝ, |g x - g y| ≤ M * |x - y| := fun x y => by
    have hMV := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg.differentiable (by norm_num) z)
      (fun z _ => by simpa [Real.norm_eq_abs] using hM_le z) (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs, dist_eq_norm] using hMV
  let diam : ℝ := max (2 * B) (M * (2 ^ (1 - α)))
  let hDiam : 0 ≤ diam := le_max_of_le_left (by positivity)
  let c : CylinderHolder α ℝ := CylinderHolder.ofBounds
    (f := fun x : ↥cylinderClosure => g (x.1 2))
    (hgC.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_subtype_val))
    B diam hB hDiam
    (fun x => by simpa [Real.norm_eq_abs] using hB_le (x.1 2))
    (fun x y => by
      have hProjNorm : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v 2
      have hDist2 : |x.1 2 - y.1 2| ≤ dist x.1 y.1 := by
        have hL2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).lipschitzWith.dist_le_mul x.1 y.1
        change dist (x.1 2) (y.1 2) ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2‖ * dist x.1 y.1 at hL2
        rw [Real.dist_eq] at hL2
        exact (hL2.trans (mul_le_mul_of_nonneg_right hProjNorm dist_nonneg)).trans_eq (one_mul _)
      rw [Real.norm_eq_abs]
      by_cases hd : dist x.1 y.1 ≤ 2
      · rcases eq_or_lt_of_le (dist_nonneg (x := x.1) (y := y.1)) with h0 | hPos
        · have hxEq : x.1 2 = y.1 2 := by
            have := hDist2
            rw [← h0] at this
            exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
          rw [hxEq, sub_self, abs_zero]
          exact mul_nonneg hDiam (Real.rpow_nonneg dist_nonneg _)
        · have h1 : |g (x.1 2) - g (y.1 2)| ≤ M * dist x.1 y.1 :=
            (hLip (x.1 2) (y.1 2)).trans (mul_le_mul_of_nonneg_left hDist2 hM)
          have hPow : dist x.1 y.1 = dist x.1 y.1 ^ (1 - α) * dist x.1 y.1 ^ α := by
            rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
          have hPowLe : dist x.1 y.1 ^ (1 - α) ≤ 2 ^ (1 - α) :=
            Real.rpow_le_rpow dist_nonneg hd (sub_nonneg.mpr hα₁)
          calc
            |g (x.1 2) - g (y.1 2)| ≤ M * dist x.1 y.1 := h1
            _ = M * dist x.1 y.1 ^ (1 - α) * dist x.1 y.1 ^ α := by nth_rw 1 [hPow]; ring
            _ ≤ M * (2 ^ (1 - α)) * dist x.1 y.1 ^ α := by gcongr
            _ ≤ diam * dist x.1 y.1 ^ α := by gcongr; exact le_max_right _ _
      · have hd2 : 2 < dist x.1 y.1 := lt_of_not_ge hd
        have h1 : |g (x.1 2) - g (y.1 2)| ≤ 2 * B := by
          calc
            |g (x.1 2) - g (y.1 2)| ≤ |g (x.1 2)| + |g (y.1 2)| := abs_sub _ _
            _ ≤ B + B := add_le_add (hB_le _) (hB_le _)
            _ = 2 * B := by ring
        have h2 : (1 : ℝ) ≤ dist x.1 y.1 ^ α :=
          Real.one_le_rpow (by linarith) hα₀
        calc
          |g (x.1 2) - g (y.1 2)| ≤ 2 * B * 1 := by linarith
          _ ≤ (2 * B) * dist x.1 y.1 ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ diam * dist x.1 y.1 ^ α := by
              gcongr; exact le_max_left _ _)
  ⟨c, fun x => by
    simp only [c, CylinderHolder.ofBounds_apply]
    change g ((axialPeriodShift L x.1) 2) = g (x.1 2)
    have hAx : (axialPeriodShift L x.1) 2 = x.1 2 + L := by
      simp [axialPeriodShift]
    rw [hAx, hgP (x.1 2)]⟩

private theorem norm_axTrans_sub_le {L : ℝ} (hL : 0 < L)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hτP : ∀ z, τ (z + L) = τ z + L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : Cartesian, dist (axTrans τ x) (axTrans τ y) ≤ K * dist x y := by
  have hτ'P : Function.Periodic (deriv τ) L := fun z => by
    have hEq : (fun w => τ (w + L)) = fun w => τ w + L := funext hτP
    have hD := congrFun (congrArg deriv hEq) z
    simpa [deriv_comp_add_const, deriv_add_const] using hD
  obtain ⟨M, hM, hM_le⟩ := exists_upper_bound_periodic hL (hτ.continuous_deriv (by decide)) hτ'P
  let K : ℝ := max 1 M
  refine ⟨K, le_max_left 1 M, fun x y => ?_⟩
  have hLip : |τ (x 2) - τ (y 2)| ≤ K * |x 2 - y 2| := by
    have hMV := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hτ.differentiable (by norm_num) z)
      (fun z _ => by simpa [Real.norm_eq_abs] using hM_le z) (mem_univ (y 2)) (mem_univ (x 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
    exact hMV.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (abs_nonneg _))
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith [le_max_left 1 M]) (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, axTrans, PiLp.sub_apply]
  have h0 : (WithLp.toLp 2 ![x 0, x 1, τ (x 2)] : Cartesian) 0 = x 0 := rfl
  have h1 : (WithLp.toLp 2 ![x 0, x 1, τ (x 2)] : Cartesian) 1 = x 1 := rfl
  have h2 : (WithLp.toLp 2 ![x 0, x 1, τ (x 2)] : Cartesian) 2 = τ (x 2) := rfl
  have h0' : (WithLp.toLp 2 ![y 0, y 1, τ (y 2)] : Cartesian) 0 = y 0 := rfl
  have h1' : (WithLp.toLp 2 ![y 0, y 1, τ (y 2)] : Cartesian) 1 = y 1 := rfl
  have h2' : (WithLp.toLp 2 ![y 0, y 1, τ (y 2)] : Cartesian) 2 = τ (y 2) := rfl
  change (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (τ (x 2) - τ (y 2)) ^ 2 ≤
    K ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)
  have hK1 : (1 : ℝ) ≤ K ^ 2 := by nlinarith [le_max_left 1 M]
  have hsq : (τ (x 2) - τ (y 2)) ^ 2 ≤ K ^ 2 * (x 2 - y 2) ^ 2 := by
    rw [← sq_abs (τ (x 2) - τ (y 2)), ← sq_abs (x 2 - y 2), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hLip 2
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private theorem axTrans_mem_cylinderClosure_iff (τ : ℝ → ℝ) (x : Cartesian) :
    axTrans τ x ∈ cylinderClosure ↔ x ∈ cylinderClosure := by
  simp only [mem_cylinderClosure_iff, axTrans]
  rfl

private theorem axTrans_mem_cylinderTube_iff (τ : ℝ → ℝ) (x : Cartesian) :
    axTrans τ x ∈ cylinderTube ↔ x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1
  rfl

private def compAxCyl0 {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (f : PeriodicCyl0 L α F) : PeriodicCyl0 L α F :=
  let K := (norm_axTrans_sub_le hL hτ hτP).choose
  let hK := (norm_axTrans_sub_le hL hτ hτP).choose_spec
  let hCl : ∀ x : ↥cylinderClosure, axTrans τ x.1 ∈ cylinderClosure := fun x =>
    (axTrans_mem_cylinderClosure_iff τ x.1).mpr x.2
  let c : CylinderHolder α F := CylinderHolder.ofBounds
    (f := fun x => f.val ⟨axTrans τ x.1, hCl x⟩)
    (f.val.continuous_toFun.comp ((Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_subtype_val
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp continuous_subtype_val
        · exact hτ.continuous.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_subtype_val)) hCl)))
    ‖f.val‖ (‖f.val‖ * K ^ α) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [hK.1]) _))
    (fun x => f.val.norm_apply_le _)
    (fun x y => by
      calc
        ‖f.val ⟨axTrans τ x.1, hCl x⟩ - f.val ⟨axTrans τ y.1, hCl y⟩‖
            ≤ ‖f.val‖ * dist (axTrans τ x.1) (axTrans τ y.1) ^ α :=
              f.val.norm_sub_le_holder ⟨axTrans τ x.1, hCl x⟩ ⟨axTrans τ y.1, hCl y⟩
        _ ≤ ‖f.val‖ * (K * dist x.1 y.1) ^ α := by
              gcongr
              exact hK.2 x.1 y.1
        _ = (‖f.val‖ * K ^ α) * dist x.1 y.1 ^ α := by
              rw [Real.mul_rpow (by linarith [hK.1]) dist_nonneg]; ring)
  ⟨c, fun x => by
    simp only [c, CylinderHolder.ofBounds_apply]
    have hShift : axTrans τ (axialPeriodShift L x.1) = axialPeriodShift L (axTrans τ x.1) := by
      ext i
      fin_cases i
      · simp [axTrans, axialPeriodShift]
      · simp [axTrans, axialPeriodShift]
      · simp [axTrans, axialPeriodShift, hτP]
    have hSub : (⟨axTrans τ (axialPeriodShift L x.1),
        (axTrans_mem_cylinderClosure_iff τ _).mpr (axialPeriodShift_mem_cylinderClosure L x.2)⟩ :
        ↥cylinderClosure) =
        ⟨axialPeriodShift L (axTrans τ x.1), axialPeriodShift_mem_cylinderClosure L (hCl x)⟩ :=
      Subtype.ext hShift
    exact (congrArg f.val hSub).trans (f.property ⟨axTrans τ x.1, hCl x⟩)⟩

@[simp] private theorem compAxCyl0_apply {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (f : PeriodicCyl0 L α F) (x : ↥cylinderClosure) :
    (compAxCyl0 hL hα₀ hτ hτP f).val x =
      f.val ⟨axTrans τ x.1, (axTrans_mem_cylinderClosure_iff τ x.1).mpr x.2⟩ := rfl

private theorem compAxCyl0_toCartesian {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (f : PeriodicCyl0 L α F) (x : Cartesian) :
    (compAxCyl0 hL hα₀ hτ hτP f).val.toCartesian x = f.val.toCartesian (axTrans τ x) := by
  by_cases hx : x ∈ cylinderClosure
  · have hxT : axTrans τ x ∈ cylinderClosure := (axTrans_mem_cylinderClosure_iff τ x).mpr hx
    rw [CylinderHolder.toCartesian_apply_mem _ hx, CylinderHolder.toCartesian_apply_mem _ hxT,
      compAxCyl0_apply]
  · have hxT : axTrans τ x ∉ cylinderClosure :=
      mt (axTrans_mem_cylinderClosure_iff τ x).mp hx
    rw [CylinderHolder.toCartesian_apply_notMem _ hx,
      CylinderHolder.toCartesian_apply_notMem _ hxT]

private def axTransDerivCyl0 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτP : ∀ z, τ (z + L) = τ z + L) :
    PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian) :=
  let hτ'P : Function.Periodic (deriv τ) L := fun z => by
    have hEq : (fun w => τ (w + L)) = fun w => τ w + L := funext hτP
    have hD := congrFun (congrArg deriv hEq) z
    simpa [deriv_comp_add_const, deriv_add_const] using hD
  let hτ' : ContDiff ℝ 1 (deriv τ) := contDiff_deriv_succ (n := 1) hτ
  let d1 : PeriodicCyl0 L α ℝ :=
    periodicHolderOfSmoothAx hL hα₀ hα₁ hτ' hτ'P
  let c : Cartesian →L[ℝ] Cartesian :=
    ContinuousLinearMap.id ℝ Cartesian
  let e : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) |>.comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  periodicCyl0Const L α c + periodicCyl0CompCLM L α e (d1 - periodicCyl0Const L α 1)

private theorem axTransDerivCyl0_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (x : ↥cylinderClosure) :
    (axTransDerivCyl0 hL hα₀ hα₁ hτ hτP).val x = axTransDeriv τ x.1 := by
  ext w i
  fin_cases i
  · simp [axTransDerivCyl0, axTransDeriv]
  · simp [axTransDerivCyl0, axTransDeriv]
  · simp [axTransDerivCyl0, axTransDeriv, periodicHolderOfSmoothAx]; ring

private def compAxCyl1 {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (u : Cyl1 L α F) : Cyl1 L α F :=
  let v0 : PeriodicCyl0 L α F := compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Val L α F u)
  let v1 : PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
    periodicCyl0BilinCLM L α
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian F)
      (compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Deriv L α F u))
      (axTransDerivCyl0 hL hα₀ hα₁ hτ hτP)
  ⟨⟨(v0, v1), fun x hx => by
    have hxT : axTrans τ x ∈ cylinderTube := (axTrans_mem_cylinderTube_iff τ x).mpr hx
    have hxTCl := subset_cylinderClosure_of_mem_tube hxT
    have hBase : HasFDerivAt (cyl1Val L α F u).val.toCartesian
        ((cyl1Deriv L α F u).val.toCartesian (axTrans τ x)) (axTrans τ x) := by
      have hU : HasFDerivAt (cyl1Val L α F u).val.toCartesian
          ((cyl1Deriv L α F u).val ⟨axTrans τ x, hxTCl⟩) (axTrans τ x) :=
        u.toSub.property (axTrans τ x) hxT
      rwa [CylinderHolder.toCartesian_apply_mem _ hxTCl]
    have hComp := hBase.comp x (hasFDerivAt_axTrans (hτ.of_le (by norm_num)) x)
    have hFun : v0.val.toCartesian = (cyl1Val L α F u).val.toCartesian ∘ axTrans τ :=
      funext (compAxCyl0_toCartesian hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Val L α F u))
    have hxCl := subset_cylinderClosure_of_mem_tube hx
    have hDer : ((cyl1Deriv L α F u).val.toCartesian (axTrans τ x)).comp (axTransDeriv τ x) =
        v1.val ⟨x, hxCl⟩ := by
      rw [CylinderHolder.toCartesian_apply_mem _ hxTCl]
      ext w
      simp [v1, periodicCyl0BilinCLM_apply, axTransDerivCyl0_apply]
    change HasFDerivAt v0.val.toCartesian (v1.val ⟨x, hxCl⟩) x
    rwa [hFun, ← hDer]⟩⟩

@[simp] private theorem cyl1Val_compAxCyl1 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (u : Cyl1 L α F) (x : ↥cylinderClosure) :
    (cyl1Val L α F (compAxCyl1 hL hα₀ hα₁ hτ hτP u)).val x =
      (cyl1Val L α F u).val ⟨axTrans τ x.1, (axTrans_mem_cylinderClosure_iff τ x.1).mpr x.2⟩ :=
  rfl

private def axTransDeriv2Cyl0 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L) :
    PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :=
  let hτ''P : Function.Periodic (deriv (deriv τ)) L := fun z => by
    have hEq : (fun w => τ (w + L)) = fun w => τ w + L := funext hτP
    have hD1 : (fun w => deriv τ (w + L)) = deriv τ := funext fun w => by
      have h := congrFun (congrArg deriv hEq) w
      simpa [deriv_comp_add_const, deriv_add_const] using h
    have hD2 := congrFun (congrArg deriv hD1) z
    simpa [deriv_comp_add_const] using hD2
  let hτ' : ContDiff ℝ 2 (deriv τ) := contDiff_deriv_succ (n := 2) hτ
  let hτ'' : ContDiff ℝ 1 (deriv (deriv τ)) := contDiff_deriv_succ (n := 1) hτ'
  let d2 : PeriodicCyl0 L α ℝ :=
    periodicHolderOfSmoothAx hL hα₀ hα₁ hτ'' hτ''P
  let e2 : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian (Cartesian →L[ℝ] Cartesian)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
      ((ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))
  periodicCyl0CompCLM L α e2 d2

private theorem axTransDeriv2Cyl0_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (x : ↥cylinderClosure) :
    (axTransDeriv2Cyl0 hL hα₀ hα₁ hτ hτP).val x = axTransDeriv2 τ x.1 := by
  ext v w i
  fin_cases i
  · simp [axTransDeriv2Cyl0, axTransDeriv2]
  · simp [axTransDeriv2Cyl0, axTransDeriv2]
  · simp [axTransDeriv2Cyl0, periodicHolderOfSmoothAx, axTransDeriv2]; ring

private def axTransD2Scalar {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L) :
    PeriodicCyl0 L α ℝ :=
  let hτ''P : Function.Periodic (deriv (deriv τ)) L := fun z => by
    have hEq : (fun w => τ (w + L)) = fun w => τ w + L := funext hτP
    have hD1 : (fun w => deriv τ (w + L)) = deriv τ := funext fun w => by
      have h := congrFun (congrArg deriv hEq) w
      simpa [deriv_comp_add_const, deriv_add_const] using h
    have hD2 := congrFun (congrArg deriv hD1) z
    simpa [deriv_comp_add_const] using hD2
  let hτ' : ContDiff ℝ 2 (deriv τ) := contDiff_deriv_succ (n := 2) hτ
  let hτ'' : ContDiff ℝ 1 (deriv (deriv τ)) := contDiff_deriv_succ (n := 1) hτ'
  periodicHolderOfSmoothAx hL hα₀ hα₁ hτ'' hτ''P

@[simp] private theorem axTransD2Scalar_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (x : ↥cylinderClosure) :
    (axTransD2Scalar hL hα₀ hα₁ hτ hτP).val x = deriv (deriv τ) (x.1 2) := rfl

private def quadAx2CLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  (ContinuousLinearMap.smulRightL ℝ Cartesian (Cartesian →L[ℝ] F)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
    (ContinuousLinearMap.smulRightL ℝ Cartesian F
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))

@[simp] private theorem quadAx2CLM_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F) (v w : Cartesian) :
    quadAx2CLM F f v w = (v 2 * w 2) • f := by
  simp [quadAx2CLM, smul_smul]

private def compAxCyl2 {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (u : Cyl2 L α F) : Cyl2 L α F :=
  let u1 : Cyl1 L α F := cyl2ToCyl1 L α F u
  let v1 := compAxCyl1 hL hα₀ hα₁ (hτ.of_le (by norm_num)) hτP u1
  let d1Comp := compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Deriv L α F u1)
  let d2Comp := compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl2D2 L α F u)
  let DT0 := axTransDerivCyl0 hL hα₀ hα₁ (hτ.of_le (by norm_num)) hτP
  let d1e2 : PeriodicCyl0 L α F :=
    periodicCyl0CompCLM L α (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      d1Comp
  let t1Half : PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F) := periodicCyl0BilinCLM L α
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian (Cartesian →L[ℝ] F)) d2Comp DT0
  let B1 : (Cartesian →L[ℝ] Cartesian →L[ℝ] F) →L[ℝ]
      (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
    ((ContinuousLinearMap.compL ℝ Cartesian (Cartesian →L[ℝ] F) (Cartesian →L[ℝ] F)).comp
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian F).flip).flip
  let t1 := periodicCyl0BilinCLM L α B1 t1Half DT0
  let t2 : PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
    periodicCyl0CompCLM L α (quadAx2CLM F)
      (periodicCylSMulCLM L α F (axTransD2Scalar hL hα₀ hα₁ hτ hτP) d1e2)
  let d2New := t1 + t2
  ⟨⟨(v1, d2New), fun x hx => by
    have hxT : axTrans τ x ∈ cylinderTube := (axTrans_mem_cylinderTube_iff τ x).mpr hx
    have hxTCl := subset_cylinderClosure_of_mem_tube hxT
    have hxCl := subset_cylinderClosure_of_mem_tube hx
    have hBase1 : HasFDerivAt (cyl1Deriv L α F u1).val.toCartesian
        ((cyl2D2 L α F u).val.toCartesian (axTrans τ x)) (axTrans τ x) := by
      have hU : HasFDerivAt (cyl1Deriv L α F u1).val.toCartesian
          ((cyl2D2 L α F u).val ⟨axTrans τ x, hxTCl⟩) (axTrans τ x) :=
        u.toSub.property (axTrans τ x) hxT
      rwa [CylinderHolder.toCartesian_apply_mem _ hxTCl]
    have hD1 : HasFDerivAt d1Comp.val.toCartesian
        (((cyl2D2 L α F u).val.toCartesian (axTrans τ x)).comp (axTransDeriv τ x)) x := by
      have hC := hBase1.comp x (hasFDerivAt_axTrans (hτ.of_le (by norm_num)) x)
      rwa [show (cyl1Deriv L α F u1).val.toCartesian ∘ axTrans τ = d1Comp.val.toCartesian from
        (funext (compAxCyl0_toCartesian hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Deriv L α F u1))).symm] at hC
    have hDT : HasFDerivAt DT0.val.toCartesian (axTransDeriv2 τ x) x := by
      have hB := hasFDerivAt_axTransDeriv (hτ.of_le (by norm_num)) x
      have hEq : DT0.val.toCartesian =ᶠ[𝓝 x] axTransDeriv τ := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
        exact axTransDerivCyl0_apply hL hα₀ hα₁ (hτ.of_le (by norm_num)) hτP ⟨y, _⟩
      exact hB.congr_of_eventuallyEq hEq
    have hComp := hD1.clm_comp hDT
    have hFun : (cyl1Deriv L α F v1).val.toCartesian =
        fun y => (d1Comp.val.toCartesian y).comp (DT0.val.toCartesian y) := by
      ext y w
      by_cases hy : y ∈ cylinderClosure
      · rw [CylinderHolder.toCartesian_apply_mem _ hy,
          CylinderHolder.toCartesian_apply_mem _ hy,
          CylinderHolder.toCartesian_apply_mem _ hy]
        change ((periodicCyl0BilinCLM L α (ContinuousLinearMap.compL ℝ Cartesian Cartesian F)
            d1Comp DT0).val ⟨y, hy⟩) w = (d1Comp.val ⟨y, hy⟩).comp (DT0.val ⟨y, hy⟩) w
        rw [periodicCyl0BilinCLM_apply]
        rfl
      · rw [CylinderHolder.toCartesian_apply_notMem _ hy,
          CylinderHolder.toCartesian_apply_notMem _ hy,
          CylinderHolder.toCartesian_apply_notMem _ hy]
        simp
    have hDer : ((ContinuousLinearMap.compL ℝ Cartesian Cartesian F) (d1Comp.val.toCartesian x) ∘SL
          axTransDeriv2 τ x +
        (ContinuousLinearMap.compL ℝ Cartesian Cartesian F).flip (DT0.val.toCartesian x) ∘SL
          ((cyl2D2 L α F u).val.toCartesian (axTrans τ x) ∘SL axTransDeriv τ x)) =
        d2New.val ⟨x, hxCl⟩ := by
      rw [CylinderHolder.toCartesian_apply_mem _ hxTCl,
        CylinderHolder.toCartesian_apply_mem _ hxCl,
        CylinderHolder.toCartesian_apply_mem _ hxCl]
      ext v w
      change d1Comp.val ⟨x, hxCl⟩ (axTransDeriv2 τ x v w) +
          ((cyl2D2 L α F u).val ⟨axTrans τ x, hxTCl⟩ (axTransDeriv τ x v))
            (DT0.val ⟨x, hxCl⟩ w) =
        t1.val ⟨x, hxCl⟩ v w + t2.val ⟨x, hxCl⟩ v w
      rw [add_comm (t1.val ⟨x, hxCl⟩ v w), axTransDerivCyl0_apply]
      congr 1
      rw [axTransDeriv2_apply]
      have hSmul : (WithLp.toLp 2 ![0, 0, deriv (deriv τ) (x 2) * v 2 * w 2] : Cartesian) =
          (deriv (deriv τ) (x 2) * (v 2 * w 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [mul_assoc]
      rw [hSmul, map_smul, show deriv (deriv τ) (x 2) * (v 2 * w 2) =
          (v 2 * w 2) * deriv (deriv τ) (x 2) by ring, mul_smul]
      dsimp only [t2, d1e2]
      rw [periodicCyl0CompCLM_apply, periodicCylSMulCLM_apply, axTransD2Scalar_apply,
        periodicCyl0CompCLM_apply, quadAx2CLM_apply, ContinuousLinearMap.apply_apply, smul_comm]
    change HasFDerivAt (cyl1Deriv L α F v1).val.toCartesian (d2New.val ⟨x, hxCl⟩) x
    rw [hFun, ← hDer]
    exact hComp⟩⟩

@[simp] private theorem cyl2Val_compAxCyl2 {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (u : Cyl2 L α F) (x : ↥cylinderClosure) :
    (cyl2Val L α F (compAxCyl2 hL hα₀ hα₁ hτ hτP u)).val x =
      (cyl2Val L α F u).val ⟨axTrans τ x.1, (axTrans_mem_cylinderClosure_iff τ x.1).mpr x.2⟩ :=
  rfl

private theorem reflection_mem_cylinderClosure {x : Cartesian} (hx : x ∈ cylinderClosure) :
    AppB.Lemma01OrthogonalAction.reflection x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hSq : ‖(WithLp.toLp 2 ![(AppB.Lemma01OrthogonalAction.reflection x) 0,
        (AppB.Lemma01OrthogonalAction.reflection x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp [AppB.Lemma01OrthogonalAction.reflection_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
  rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq]

private def compAxVelO2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (u : VelO2Space L α) : VelO2Space L α :=
  ⟨⟨compAxCyl2 hL hα₀ hα₁ hτ hτP u.toSub, fun q => by
    have hCl : axTrans τ q.1 ∈ cylinderClosure := (axTrans_mem_cylinderClosure_iff τ q.1).mpr q.2
    have hO2 := u.toSub.property ⟨axTrans τ q.1, hCl⟩
    refine ⟨fun θ => ?_, ?_⟩
    · have hRot : axTrans τ (rotateCartesian θ q.1) = rotateCartesian θ (axTrans τ q.1) := by
        ext i; fin_cases i <;> simp [axTrans, rotateCartesian]
      have hSub : (⟨axTrans τ (rotateCartesian θ q.1),
          (axTrans_mem_cylinderClosure_iff τ _).mpr (rotateCartesian_mem_cylinderClosure θ q.2)⟩ :
          ↥cylinderClosure) =
          ⟨rotateCartesian θ (axTrans τ q.1), rotateCartesian_mem_cylinderClosure θ hCl⟩ :=
        Subtype.ext hRot
      exact (congrArg (cyl2Val L α Cartesian u.toSub.val).val hSub).trans (hO2.1 θ)
    · have hRef : axTrans τ (AppB.Lemma01OrthogonalAction.reflection q.1) =
          AppB.Lemma01OrthogonalAction.reflection (axTrans τ q.1) := by
        ext i; fin_cases i <;> simp [axTrans, AppB.Lemma01OrthogonalAction.reflection_apply]
      have hSub : (⟨axTrans τ (AppB.Lemma01OrthogonalAction.reflection q.1),
          (axTrans_mem_cylinderClosure_iff τ _).mpr (reflection_mem_cylinderClosure q.2)⟩ :
          ↥cylinderClosure) =
          ⟨AppB.Lemma01OrthogonalAction.reflection (axTrans τ q.1),
            reflection_mem_cylinderClosure hCl⟩ :=
        Subtype.ext hRef
      exact (congrArg (cyl2Val L α Cartesian u.toSub.val).val hSub).trans hO2.2⟩⟩

private def compAxPresO2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτP : ∀ z, τ (z + L) = τ z + L)
    (q : PresO2Space L α) : PresO2Space L α :=
  ⟨⟨compAxCyl1 hL hα₀ hα₁ hτ hτP q.toSub, fun x => by
    have hCl : axTrans τ x.1 ∈ cylinderClosure := (axTrans_mem_cylinderClosure_iff τ x.1).mpr x.2
    have hO2 := q.toSub.property ⟨axTrans τ x.1, hCl⟩
    refine ⟨fun θ => ?_, ?_⟩
    · have hRot : axTrans τ (rotateCartesian θ x.1) = rotateCartesian θ (axTrans τ x.1) := by
        ext i; fin_cases i <;> simp [axTrans, rotateCartesian]
      have hSub : (⟨axTrans τ (rotateCartesian θ x.1),
          (axTrans_mem_cylinderClosure_iff τ _).mpr (rotateCartesian_mem_cylinderClosure θ x.2)⟩ :
          ↥cylinderClosure) =
          ⟨rotateCartesian θ (axTrans τ x.1), rotateCartesian_mem_cylinderClosure θ hCl⟩ :=
        Subtype.ext hRot
      exact (congrArg (cyl1Val L α ℝ q.toSub.val).val hSub).trans (hO2.1 θ)
    · have hRef : axTrans τ (AppB.Lemma01OrthogonalAction.reflection x.1) =
          AppB.Lemma01OrthogonalAction.reflection (axTrans τ x.1) := by
        ext i; fin_cases i <;> simp [axTrans, AppB.Lemma01OrthogonalAction.reflection_apply]
      have hSub : (⟨axTrans τ (AppB.Lemma01OrthogonalAction.reflection x.1),
          (axTrans_mem_cylinderClosure_iff τ _).mpr (reflection_mem_cylinderClosure x.2)⟩ :
          ↥cylinderClosure) =
          ⟨AppB.Lemma01OrthogonalAction.reflection (axTrans τ x.1),
            reflection_mem_cylinderClosure hCl⟩ :=
        Subtype.ext hRef
      exact (congrArg (cyl1Val L α ℝ q.toSub.val).val hSub).trans hO2.2⟩⟩

end ShiftChart

section StokesOperatorAgreement

private theorem isOpen_liftedTube_of_cont {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) : IsOpen (liftedTube h) := by
  exact isOpen_liftedTube (continuous_coinduced_dom.mpr hc)

private theorem invJacEntry_00 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ 0 0 p)).val x =
      (liftCircle L p.2.1 (x.1 2))⁻¹ := by
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_lower_bound_periodic hL
    p.2.1.val.property.1.continuous (fun z => liftCircle_periodic p.2.1 z)
    (fun z => hp.1 (z : AddCircle L))
  exact invRCyl1_val_apply hL hα₀ hα₁ hc₀ hc₀_le x

private theorem invJacEntry_11 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ 1 1 p)).val x =
      (liftCircle L p.2.1 (x.1 2))⁻¹ :=
  invJacEntry_00 hL hα₀ hα₁ p hp x

private theorem invJacEntry_22 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ 2 2 p)).val x =
      (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2))⁻¹ := by
  have hCont : Continuous (fun z => 1 + p.1 * deriv (liftCircle L p.2.2) z) :=
    continuous_const.add (continuous_const.mul (p.2.2.val.property.1.continuous_deriv (by decide)))
  have hPer : Function.Periodic (fun z => 1 + p.1 * deriv (liftCircle L p.2.2) z) L := fun z => by
    have hD : Function.Periodic (deriv (liftCircle L p.2.2)) L := fun w => by
      have hEq : (fun ζ => liftCircle L p.2.2 (ζ + L)) = liftCircle L p.2.2 :=
        funext (liftCircle_periodic p.2.2)
      have h := congrFun (congrArg deriv hEq) w
      simpa [deriv_comp_add_const] using h
    simp [hD z]
  obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_pos_lower_bound_periodic hL hCont hPer hp.2
  exact invZCyl1_val_apply hL hα₀ hα₁ hc₁ hc₁_le x

private theorem invJacEntry_02 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ 0 2 p)).val x =
      -(deriv (liftCircle L p.2.1) (x.1 2) /
        (liftCircle L p.2.1 (x.1 2) * (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2)))) * x.1 0 := by
  change (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x = _
  dsimp only [shear0Cyl1, shearCoeffCyl1]
  rw [cyl1Mul_val_apply]
  change -(cyl1Val L α ℝ (cyl1Mul L α (cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p)
      (invZCyl1 L α hL hα₀ hα₁ p)) (vpCyl1 L α hL hα₀ hα₁ p))).val x *
    (cyl1Val L α ℝ (yCoordCyl1 L α hα₀ hα₁ 0)).val x = _
  rw [cyl1Mul_val_apply, cyl1Mul_val_apply, vpCyl1_val_apply, yCoordCyl1_0_val_apply]
  have hR : (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x = (liftCircle L p.2.1 (x.1 2))⁻¹ :=
    invJacEntry_00 hL hα₀ hα₁ p hp x
  have hZ : (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val x =
      (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2))⁻¹ :=
    invJacEntry_22 hL hα₀ hα₁ p hp x
  rw [hR, hZ, div_eq_mul_inv, mul_inv]
  ring

private theorem invJacEntry_12 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ 1 2 p)).val x =
      -(deriv (liftCircle L p.2.1) (x.1 2) /
        (liftCircle L p.2.1 (x.1 2) * (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2)))) * x.1 1 := by
  change (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x = _
  dsimp only [shear1Cyl1, shearCoeffCyl1]
  rw [cyl1Mul_val_apply]
  change -(cyl1Val L α ℝ (cyl1Mul L α (cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p)
      (invZCyl1 L α hL hα₀ hα₁ p)) (vpCyl1 L α hL hα₀ hα₁ p))).val x *
    (cyl1Val L α ℝ (yCoordCyl1 L α hα₀ hα₁ 1)).val x = _
  rw [cyl1Mul_val_apply, cyl1Mul_val_apply, vpCyl1_val_apply, yCoordCyl1_1_val_apply]
  have hR : (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x = (liftCircle L p.2.1 (x.1 2))⁻¹ :=
    invJacEntry_00 hL hα₀ hα₁ p hp x
  have hZ : (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val x =
      (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2))⁻¹ :=
    invJacEntry_22 hL hα₀ hα₁ p hp x
  rw [hR, hZ, div_eq_mul_inv, mul_inv]
  ring

/-- Inverse Jacobian `D(Φ_p⁻¹)(Φ_p x)` built directly from `invJacEntry`. -/
private def shiftInvJacCLM {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) : Cartesian →L[ℝ] Cartesian :=
  ∑ k : Fin 3, ∑ j : Fin 3,
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j)
      ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val x •
        EuclideanSpace.single k (1 : ℝ)))

private theorem shiftInvJacCLM_single {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (j : Fin 3) :
    shiftInvJacCLM hL hα₀ hα₁ p x (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val x •
        EuclideanSpace.single k (1 : ℝ) := by
  dsimp only [shiftInvJacCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j]
  · change (EuclideanSpace.single j (1 : ℝ)) j • _ = _
    simp
  · intro m _ hm
    have h0 : (EuclideanSpace.single j (1 : ℝ) : Cartesian) m = 0 := by simp [hm]
    change (EuclideanSpace.single j (1 : ℝ) m) • _ = 0
    rw [h0, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

private theorem shiftInvJacCLM_apply_basis_coord {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (k j : Fin 3) :
    shiftInvJacCLM hL hα₀ hα₁ p x (EuclideanSpace.single j (1 : ℝ)) k =
      (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val x := by
  rw [shiftInvJacCLM_single]
  change (∑ m : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val x •
      EuclideanSpace.single m (1 : ℝ)).ofLp k = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm
    have h0 : (EuclideanSpace.single m (1 : ℝ) : Cartesian) k = 0 := by simp [hm.symm]
    change _ * (EuclideanSpace.single m (1 : ℝ) k) = 0
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private theorem deriv_shiftProfileFun {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (z : ℝ) :
    deriv (liftCircle L (shiftProfileFun hL p hp.2)) (shiftAx L p z) =
      deriv (liftCircle L p.2.1) z * (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ := by
  have hFun : liftCircle L (shiftProfileFun hL p hp.2) =
      fun ζ => liftCircle L p.2.1 (shiftAxInv hL p hp.2 ζ) := rfl
  have hV : HasDerivAt (liftCircle L p.2.1) (deriv (liftCircle L p.2.1) z) z :=
    (p.2.1.val.property.1.differentiable (by norm_num) z).hasDerivAt
  have hInv : HasDerivAt (shiftAxInv hL p hp.2)
      ((1 + p.1 * deriv (liftCircle L p.2.2) (shiftAxInv hL p hp.2 (shiftAx L p z)))⁻¹)
      (shiftAx L p z) := by
    rw [← deriv_shiftAxInv hL p hp.2 (shiftAx L p z)]
    exact ((contDiff_shiftAxInv hL p hp.2).differentiable (by norm_num) _).hasDerivAt
  rw [shiftAxInv_shiftAx] at hInv
  have hV' : HasDerivAt (liftCircle L p.2.1) (deriv (liftCircle L p.2.1) z)
      (shiftAxInv hL p hp.2 (shiftAx L p z)) := by
    rwa [shiftAxInv_shiftAx]
  have hComp := hV'.comp (shiftAx L p z) hInv
  rw [hFun]
  exact hComp.deriv

private theorem shiftInvJacCLM_eq_comp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    shiftInvJacCLM hL hα₀ hα₁ p x =
      (axTransDeriv (shiftAxInv hL p hp.2) (axialShiftHomeo hL p hp.2 x.1)).comp
        (inverseDifferential 1 (liftCircle L (shiftProfileFun hL p hp.2))
          (axialShiftHomeo hL p hp.2 x.1)) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  clear hj
  congr 1
  ext i
  rw [EuclideanSpace.basisFun_apply, shiftInvJacCLM_apply_basis_coord]
  simp only [ContinuousLinearMap.comp_apply]
  rw [axTransDeriv_apply]
  have h2 : (axialShiftHomeo hL p hp.2 x.1) 2 = shiftAx L p (x.1 2) := rfl
  have h0 : (axialShiftHomeo hL p hp.2 x.1) 0 = x.1 0 := rfl
  have h1 : (axialShiftHomeo hL p hp.2 x.1) 1 = x.1 1 := rfl
  have hH : liftCircle L (shiftProfileFun hL p hp.2) (shiftAx L p (x.1 2)) =
      liftCircle L p.2.1 (x.1 2) := by
    rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
  have hInv := deriv_shiftAxInv hL p hp.2 (shiftAx L p (x.1 2))
  rw [shiftAxInv_shiftAx] at hInv
  have hD := deriv_shiftProfileFun hL p hp (x.1 2)
  have hZ0 : (cyl1Val L α ℝ (0 : Cyl1 L α ℝ)).val x = 0 := rfl
  have hFin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ k, P k := fun P h0' h1' h2' k => by
    fin_cases k <;> assumption
  revert j i
  refine hFin3 _ (hFin3 _ ?_ ?_ ?_) (hFin3 _ ?_ ?_ ?_) (hFin3 _ ?_ ?_ ?_)
  · rw [invJacEntry_00 hL hα₀ hα₁ p hp x]
    simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_zero, h2, hH]
  · change (cyl1Val L α ℝ (0 : Cyl1 L α ℝ)).val x = _
    rw [hZ0]; simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_zero]
  · change (cyl1Val L α ℝ (0 : Cyl1 L α ℝ)).val x = _
    rw [hZ0]; simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_zero]
  · change (cyl1Val L α ℝ (0 : Cyl1 L α ℝ)).val x = _
    rw [hZ0]; simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_one]
  · rw [invJacEntry_11 hL hα₀ hα₁ p hp x]
    simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_one, h2, hH]
  · change (cyl1Val L α ℝ (0 : Cyl1 L α ℝ)).val x = _
    rw [hZ0]; simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_one]
  · rw [invJacEntry_02 hL hα₀ hα₁ p hp x]
    simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_two, h0, h2, hH, hInv, hD]
    left
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [invJacEntry_12 hL hα₀ hα₁ p hp x]
    simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_two, h1, h2, hH, hInv, hD]
    left
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [invJacEntry_22 hL hα₀ hα₁ p hp x]
    simp [inverseDifferential, AppC.Prop01GraphChange.radialDifferential_two, h2, hInv]

/-- Pushforward of `VelO2Space` across `shiftChart`. -/
private def pushShiftVel {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α) : Velocity L :=
  let hτ := contDiff_shiftAxInv hL p hp.2
  let hτP := shiftAxInv_add_L hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  pushPeriodicField L hZ hhZ hpZ (cyl2ToTube2 (compAxVelO2 hL hα₀ hα₁ hτ hτP u).toSub.val)

/-- Pushforward of `PresO2Space` across `shiftChart`. -/
private def pushShiftPres {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (q : PresO2Space L α) : Pressure L :=
  let hτ : ContDiff ℝ 2 (shiftAxInv hL p hp.2) := (contDiff_shiftAxInv hL p hp.2).of_le (by norm_num)
  let hτP := shiftAxInv_add_L hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  pushPeriodicField L hZ hhZ hpZ (cyl1ToTube1 (compAxPresO2 hL hα₀ hα₁ hτ hτP q).toSub.val)

private theorem liftField_pushShiftVel {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderClosure) :
    liftField L (pushShiftVel hL hα₀ hα₁ p hp u) (shiftChart hL p hp x) =
      (cyl2Val L α Cartesian u.toSub.val).val ⟨x, hx⟩ := by
  let τ := shiftAxInv hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x
  have hAxCl : ax ∈ cylinderClosure :=
    (axialShiftHomeo_mem_cylinderClosure_iff hL p hp.2 x).mpr hx
  have hGCl : graphMap hZ hhZ.continuous hpZ ax ∈ liftedClosedTube hZ :=
    (graphMap_mem_liftedClosedTube_iff hhZ.continuous hpZ ax).mpr hAxCl
  dsimp only [pushShiftVel, shiftChart, Homeomorph.trans_apply]
  rw [liftField_pushPeriodicField hhZ hpZ _ hGCl, tubeVal_cyl2ToTube2]
  refine congrArg (cyl2Val L α Cartesian u.toSub.val).val (Subtype.ext ?_)
  dsimp only
  rw [(graphMap hZ hhZ.continuous hpZ).symm_apply_apply]
  ext i
  fin_cases i <;> simp [ax, axTrans, axialShiftHomeo]

private theorem liftField_pushShiftPres {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (q : PresO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderClosure) :
    liftField L (pushShiftPres hL hα₀ hα₁ p hp q) (shiftChart hL p hp x) =
      (cyl1Val L α ℝ q.toSub.val).val ⟨x, hx⟩ := by
  let τ := shiftAxInv hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x
  have hAxCl : ax ∈ cylinderClosure :=
    (axialShiftHomeo_mem_cylinderClosure_iff hL p hp.2 x).mpr hx
  have hGCl : graphMap hZ hhZ.continuous hpZ ax ∈ liftedClosedTube hZ :=
    (graphMap_mem_liftedClosedTube_iff hhZ.continuous hpZ ax).mpr hAxCl
  dsimp only [pushShiftPres, shiftChart, Homeomorph.trans_apply]
  rw [liftField_pushPeriodicField hhZ hpZ _ hGCl, tubeVal_cyl1ToTube1]
  refine congrArg (cyl1Val L α ℝ q.toSub.val).val (Subtype.ext ?_)
  dsimp only
  rw [(graphMap hZ hhZ.continuous hpZ).symm_apply_apply]
  ext i
  fin_cases i <;> simp [ax, axTrans, axialShiftHomeo]

private theorem fderivWithin_pushShiftVel_closure {L α : ℝ} [Fact (0 < L)] (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderClosure) :
    fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
        (liftedClosedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      ((cyl2D1 L α Cartesian u.toSub.val).val ⟨x, hx⟩).comp
        (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, hx⟩) := by
  let τ := shiftAxInv hL p hp.2
  let hτ := contDiff_shiftAxInv hL p hp.2
  let hτP := shiftAxInv_add_L hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x
  have hAxCl : ax ∈ cylinderClosure :=
    (axialShiftHomeo_mem_cylinderClosure_iff hL p hp.2 x).mpr hx
  let uAx := (compAxVelO2 hL hα₀ hα₁ hτ hτP u).toSub.val
  dsimp only [pushShiftVel, shiftChart, Homeomorph.trans_apply]
  rw [hasFDerivWithinAt_liftField_pushPeriodicField_closure (k := 1) (hk := le_rfl)
    hα₀ hα₁ hhZ hpZ (cyl2ToTube2 uAx) hAxCl]
  rw [shiftInvJacCLM_eq_comp hL hα₀ hα₁ p hp ⟨x, hx⟩, ← ContinuousLinearMap.comp_assoc]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change (tubeFDerivCLM L 1 α Cartesian (cyl2ToTube2 uAx) ⟨ax, hAxCl⟩) v =
    (cyl2D1 L α Cartesian u.toSub.val).val ⟨x, hx⟩ (axTransDeriv τ ax v)
  have hTF : ∀ w, tubeFDerivCLM L 1 α Cartesian (cyl2ToTube2 uAx) ⟨ax, hAxCl⟩ w =
      (cyl2D1 L α Cartesian uAx).val ⟨ax, hAxCl⟩ w := by
    intro w
    dsimp only [tubeFDerivCLM, cyl2ToTube2]
    change continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
        ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm
          ((cyl2D1 L α Cartesian uAx).val ⟨ax, hAxCl⟩)) w = _
    simp
  rw [hTF]
  dsimp only [uAx, compAxVelO2, compAxCyl2, compAxCyl1]
  change ((periodicCyl0BilinCLM L α (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian)
      (compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Deriv L α Cartesian (cyl2ToCyl1 L α Cartesian u.toSub.val)))
      (axTransDerivCyl0 hL hα₀ hα₁ (hτ.of_le (by norm_num)) hτP)).val ⟨ax, hAxCl⟩) v = _
  rw [periodicCyl0BilinCLM_apply, ContinuousLinearMap.compL_apply, compAxCyl0_apply,
    axTransDerivCyl0_apply]
  change (cyl2D1 L α Cartesian u.toSub.val).val
      ⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ (axTransDeriv τ ax v) = _
  have hSub : (⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ : ↥cylinderClosure) =
      ⟨x, hx⟩ := Subtype.ext (by ext i; fin_cases i <;> simp [ax, axTrans, axialShiftHomeo, τ])
  rw [hSub]

private theorem fderivWithin_pushShiftVel_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      ((cyl2D1 L α Cartesian u.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩).comp
        (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) := by
  let τ := shiftAxInv hL p hp.2
  let hτ := contDiff_shiftAxInv hL p hp.2
  let hτP := shiftAxInv_add_L hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x
  have hAxTube : ax ∈ cylinderTube :=
    (axialShiftHomeo_mem_cylinderTube_iff hL p hp.2 x).mpr hx
  have hAxCl : ax ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hAxTube
  let uAx := (compAxVelO2 hL hα₀ hα₁ hτ hτP u).toSub.val
  dsimp only [pushShiftVel, shiftChart, Homeomorph.trans_apply]
  rw [fderivWithin_liftField_pushPeriodicField hhZ hpZ (cyl2ToTube2 uAx) hAxTube]
  rw [shiftInvJacCLM_eq_comp hL hα₀ hα₁ p hp ⟨x, subset_cylinderClosure_of_mem_tube hx⟩,
    ← ContinuousLinearMap.comp_assoc]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change (tubeFDerivCLM L 1 α Cartesian (cyl2ToTube2 uAx) ⟨ax, hAxCl⟩) v =
    (cyl2D1 L α Cartesian u.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
      (axTransDeriv τ ax v)
  have hTF : ∀ w, tubeFDerivCLM L 1 α Cartesian (cyl2ToTube2 uAx) ⟨ax, hAxCl⟩ w =
      (cyl2D1 L α Cartesian uAx).val ⟨ax, hAxCl⟩ w := by
    intro w
    dsimp only [tubeFDerivCLM, cyl2ToTube2]
    change continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
        ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm
          ((cyl2D1 L α Cartesian uAx).val ⟨ax, hAxCl⟩)) w = _
    simp
  rw [hTF]
  dsimp only [uAx, compAxVelO2, compAxCyl2, compAxCyl1]
  change ((periodicCyl0BilinCLM L α (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian)
      (compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP
        (cyl1Deriv L α Cartesian (cyl2ToCyl1 L α Cartesian u.toSub.val)))
      (axTransDerivCyl0 hL hα₀ hα₁ (hτ.of_le (by norm_num)) hτP)).val ⟨ax, hAxCl⟩) v = _
  rw [periodicCyl0BilinCLM_apply, ContinuousLinearMap.compL_apply, compAxCyl0_apply,
    axTransDerivCyl0_apply]
  change (cyl2D1 L α Cartesian u.toSub.val).val
      ⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ (axTransDeriv τ ax v) = _
  have hSub : (⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ : ↥cylinderClosure) =
      ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ :=
    Subtype.ext (by ext i; fin_cases i <;> simp [ax, axTrans, axialShiftHomeo, τ])
  rw [hSub]

private theorem fderivWithin_pushShiftPres_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (q : PresO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    fderivWithin ℝ (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      ((cyl1Deriv L α ℝ q.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩).comp
        (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) := by
  let τ := shiftAxInv hL p hp.2
  let hτ : ContDiff ℝ 2 τ := (contDiff_shiftAxInv hL p hp.2).of_le (by norm_num)
  let hτP := shiftAxInv_add_L hL p hp.2
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x
  have hAxTube : ax ∈ cylinderTube :=
    (axialShiftHomeo_mem_cylinderTube_iff hL p hp.2 x).mpr hx
  have hAxCl : ax ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hAxTube
  let qAx := (compAxPresO2 hL hα₀ hα₁ hτ hτP q).toSub.val
  dsimp only [pushShiftPres, shiftChart, Homeomorph.trans_apply]
  rw [fderivWithin_liftField_pushPeriodicField hhZ hpZ (cyl1ToTube1 qAx) hAxTube]
  rw [shiftInvJacCLM_eq_comp hL hα₀ hα₁ p hp ⟨x, subset_cylinderClosure_of_mem_tube hx⟩,
    ← ContinuousLinearMap.comp_assoc]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change (tubeFDerivCLM L 0 α ℝ (cyl1ToTube1 qAx) ⟨ax, hAxCl⟩) v =
    (cyl1Deriv L α ℝ q.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
      (axTransDeriv τ ax v)
  have hTF : ∀ w, tubeFDerivCLM L 0 α ℝ (cyl1ToTube1 qAx) ⟨ax, hAxCl⟩ w =
      (cyl1Deriv L α ℝ qAx).val ⟨ax, hAxCl⟩ w := by
    intro w
    dsimp only [tubeFDerivCLM, cyl1ToTube1]
    change continuousMultilinearCurryFin1 ℝ Cartesian ℝ
        ((continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm
          ((cyl1Deriv L α ℝ qAx).val ⟨ax, hAxCl⟩)) w = _
    simp
  rw [hTF]
  dsimp only [qAx, compAxPresO2, compAxCyl1]
  change ((periodicCyl0BilinCLM L α (ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ)
      (compAxCyl0 hL hα₀ (hτ.of_le (by norm_num)) hτP (cyl1Deriv L α ℝ q.toSub.val))
      (axTransDerivCyl0 hL hα₀ hα₁ hτ hτP)).val ⟨ax, hAxCl⟩) v = _
  rw [periodicCyl0BilinCLM_apply, ContinuousLinearMap.compL_apply, compAxCyl0_apply,
    axTransDerivCyl0_apply]
  change (cyl1Deriv L α ℝ q.toSub.val).val
      ⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ (axTransDeriv τ ax v) = _
  have hSub : (⟨axTrans τ ax, (axTrans_mem_cylinderClosure_iff τ ax).mpr hAxCl⟩ : ↥cylinderClosure) =
      ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ :=
    Subtype.ext (by ext i; fin_cases i <;> simp [ax, axTrans, axialShiftHomeo, τ])
  rw [hSub]

private theorem hasFDerivAt_shiftChart_symm {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (x : ↥cylinderClosure) :
    HasFDerivAt (shiftChart hL p hp).symm (shiftInvJacCLM hL hα₀ hα₁ p x)
      (shiftChart hL p hp x.1) := by
  let τ := shiftAxInv hL p hp.2
  let hτ : ContDiff ℝ 1 τ := (contDiff_shiftAxInv hL p hp.2).of_le (by norm_num)
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  let hpZ := shiftProfileFun_pos hL p hp
  let ax := axialShiftHomeo hL p hp.2 x.1
  let G := graphMap hZ hhZ.continuous hpZ
  have hG : HasFDerivAt G.symm (inverseDifferential 1 (liftCircle L hZ) ax) (G ax) := by
    have hDiff : DifferentiableAt ℝ G.symm (G ax) :=
      (graphChart_symm_contDiff (R := 1) one_pos (hhZ.of_le (by norm_num))
        (fun z => hpZ (z : AddCircle L))).differentiable one_ne_zero (G ax)
    rw [← fderiv_graphChart_symm_image (R := 1) one_pos (hhZ.of_le (by norm_num))
      (fun z => hpZ (z : AddCircle L)) ax]
    exact hDiff.hasFDerivAt
  have hAx : HasFDerivAt (axTrans τ) (axTransDeriv τ ax) (G.symm (G ax)) := by
    rw [G.symm_apply_apply]
    exact hasFDerivAt_axTrans hτ ax
  have hFun : (shiftChart hL p hp).symm = axTrans τ ∘ G.symm := rfl
  rw [shiftInvJacCLM_eq_comp hL hα₀ hα₁ p hp x, hFun]
  exact hAx.comp (G ax) hG

private theorem periodicCyl0_sum_val {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (f : ι → PeriodicCyl0 L α F) (y : ↥cylinderClosure) :
    (∑ i ∈ s, f i).val y = ∑ i ∈ s, (f i).val y := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).val y + (∑ i ∈ s, f i).val y = _
      rw [ih]

private theorem divergenceOf_pushShiftVel_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    divergenceOf (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)) =
      (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0))).val
        ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ := by
  let hxCl := subset_cylinderClosure_of_mem_tube hx
  rw [fderivWithin_pushShiftVel_tube hL hα₀ hα₁ p hp u hx]
  change ∑ i : Fin 3, ((cyl2D1 L α Cartesian u.toSub.val).val ⟨x, hxCl⟩
      (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, hxCl⟩ (EuclideanSpace.single i 1))) i =
    (cyl1Val L α ℝ (∑ j : Fin 3, ∑ k : Fin 3,
      (liftBilinLeft (cyl1MulCLM L α)
        ((uPartialCyl1CLM L α j k).comp
          ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
            (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
        (invJacEntry L α hL hα₀ hα₁ k j p)) (u, 0, 0))).val ⟨x, hxCl⟩
  simp only [map_sum, periodicCyl0_sum_val, liftBilinLeft_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftInvJacCLM_single]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    SubspaceWrap.subtypeL_apply]
  rw [cyl1MulCLM_apply, cyl1Mul_val_apply, uPartialCyl1CLM_val_apply]

private theorem gradientWithin_pushShiftPres_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (q : PresO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    gradientWithin (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ *
          (partialCyl1CLM L α k q.toSub.val).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) •
          EuclideanSpace.single j (1 : ℝ) := by
  let hxCl := subset_cylinderClosure_of_mem_tube hx
  ext j
  have hGrad : (gradientWithin (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
      (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)) j =
      fderivWithin ℝ (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)
        (EuclideanSpace.single j (1 : ℝ)) := by
    change ((InnerProductSpace.toDual ℝ Cartesian).symm _) j = _
    have hIn : ⟪(InnerProductSpace.toDual ℝ Cartesian).symm
          (fderivWithin ℝ (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
            (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ((InnerProductSpace.toDual ℝ Cartesian).symm
          (fderivWithin ℝ (liftField L (pushShiftPres hL hα₀ hα₁ p hp q))
            (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x))) j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hIn, InnerProductSpace.toDual_symm_apply]
  rw [hGrad, fderivWithin_pushShiftPres_tube hL hα₀ hα₁ p hp q hx,
    ContinuousLinearMap.comp_apply, shiftInvJacCLM_single, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hRHS : (∑ m : Fin 3, ∑ k : Fin 3,
      ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k m p)).val ⟨x, hxCl⟩ *
        (partialCyl1CLM L α k q.toSub.val).val ⟨x, hxCl⟩) •
        EuclideanSpace.single m (1 : ℝ)) j =
      ∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val ⟨x, hxCl⟩ *
        (partialCyl1CLM L α k q.toSub.val).val ⟨x, hxCl⟩ := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp
    · intro m _ hm
      simp [hm.symm]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hRHS]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [partialCyl1CLM_apply]

private theorem hasClosedTubeHolder_pushShiftVel {L α : ℝ} [Fact (0 < L)]
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α) :
    HasClosedTubeHolder L (shiftProfileFun (Fact.out : 0 < L) p hp.2) 2 α
      (pushShiftVel (Fact.out : 0 < L) hα₀ hα₁ p hp u) :=
  (hasClosedTubeHolder_pushPeriodicField (contDiff_shiftProfileFun _ p hp.2)
    (shiftProfileFun_pos _ p hp) (by norm_num : 2 ≤ 2) hα₀ hα₁).choose_spec.2 _ |>.1

private theorem contDiffOn_pushShiftVel_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α) :
    ContDiffOn ℝ 2 (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
      (liftedTube (shiftProfileFun hL p hp.2)) := by
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨J, _, _, _, _⟩ := hasClosedTubeHolder_pushShiftVel hα₀ hα₁ p hp u
  exact J.contDiffOn

private theorem fderiv_fderiv_pushShiftVel_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) (j : Fin 3) :
    (fderiv ℝ (fderiv ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))) (shiftChart hL p hp x)
        (EuclideanSpace.single j (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ •
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single k (1 : ℝ))).comp
            ((cyl2D2 L α Cartesian u.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩))
            (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
              (EuclideanSpace.single j (1 : ℝ))) +
          ((cyl1Deriv L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val
              ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
            (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
              (EuclideanSpace.single j (1 : ℝ)))) •
            (uD1VecCLM L α k u.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) := by
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  have hOpen : IsOpen (liftedTube hZ) := isOpen_liftedTube_of_cont hhZ.continuous
  have hxPhi : shiftChart hL p hp x ∈ liftedTube hZ :=
    (shiftChart_mem_liftedTube_iff hL p hp x).mpr hx
  let hxCl := subset_cylinderClosure_of_mem_tube hx
  have hu2 : ContDiffOn ℝ 2 (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) (liftedTube hZ) :=
    contDiffOn_pushShiftVel_tube hL hα₀ hα₁ p hp u
  have hu2At : ContDiffAt ℝ 2 (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) (shiftChart hL p hp x) :=
    hu2.contDiffAt (hOpen.mem_nhds hxPhi)
  have huDerivDiff : DifferentiableAt ℝ (fderiv ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)))
      (shiftChart hL p hp x) :=
    (hu2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let ej : Cartesian := EuclideanSpace.single j (1 : ℝ)
  let Wj : Cartesian → Cartesian := fun z =>
    ∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val.toCartesian z •
      (uD1VecCLM L α k u.toSub.val).val.toCartesian z
  have hD_inv : ∀ k : Fin 3, HasFDerivAt
      (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val.toCartesian
      ((cyl1Deriv L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val ⟨x, hxCl⟩) x :=
    fun k => (invJacEntry L α hL hα₀ hα₁ k j p).toSub.property x hx
  have hD_u1 : ∀ k : Fin 3, HasFDerivAt
      (uD1VecCLM L α k u.toSub.val).val.toCartesian
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single k (1 : ℝ))).comp
        ((cyl2D2 L α Cartesian u.toSub.val).val ⟨x, hxCl⟩)) x := by
    intro k
    have hB : HasFDerivAt (cyl2D1 L α Cartesian u.toSub.val).val.toCartesian
        ((cyl2D2 L α Cartesian u.toSub.val).val ⟨x, hxCl⟩) x :=
      u.toSub.val.toSub.property x hx
    have hC := (ContinuousLinearMap.apply ℝ Cartesian
      (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp x hB
    refine hC.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ cylinderClosure
    · rw [CylinderHolder.toCartesian_apply_mem _ hz, Function.comp_apply,
        CylinderHolder.toCartesian_apply_mem _ hz]
      rfl
    · rw [CylinderHolder.toCartesian_apply_notMem _ hz, Function.comp_apply,
        CylinderHolder.toCartesian_apply_notMem _ hz, map_zero]
  have hDWj := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hD_inv k).smul (hD_u1 k)
  simp only [CylinderHolder.toCartesian_apply_mem _ hxCl] at hDWj
  have hDWj' := hDWj
  conv at hDWj' => arg 3; rw [← (shiftChart hL p hp).symm_apply_apply x]
  have hComp := hDWj'.comp (shiftChart hL p hp x)
    (hasFDerivAt_shiftChart_symm hL hα₀ hα₁ p hp ⟨x, hxCl⟩)
  have hEqF : (fun y : Cartesian =>
      fderiv ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) y ej) =ᶠ[𝓝 (shiftChart hL p hp x)]
      (Wj ∘ (shiftChart hL p hp).symm) := by
    filter_upwards [hOpen.mem_nhds hxPhi] with y hy
    have hyTube : (shiftChart hL p hp).symm y ∈ cylinderTube :=
      (shiftChart_mem_liftedTube_iff hL p hp _).mp (by
        rwa [(shiftChart hL p hp).apply_symm_apply])
    have hzCl := subset_cylinderClosure_of_mem_tube hyTube
    have hyEq : y = shiftChart hL p hp ((shiftChart hL p hp).symm y) :=
      ((shiftChart hL p hp).apply_symm_apply y).symm
    rw [← fderivWithin_of_isOpen hOpen hy]
    conv_lhs => rw [hyEq]
    rw [fderivWithin_pushShiftVel_tube hL hα₀ hα₁ p hp u hyTube,
      ContinuousLinearMap.comp_apply, shiftInvJacCLM_single, map_sum]
    dsimp only [Function.comp_def, Wj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, CylinderHolder.toCartesian_apply_mem _ hzCl,
      CylinderHolder.toCartesian_apply_mem _ hzCl, uD1VecCLM_apply]
  have hDf1 : HasFDerivAt (fun y : Cartesian =>
      fderiv ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) y ej)
      ((ContinuousLinearMap.apply ℝ Cartesian ej).comp
        (fderiv ℝ (fderiv ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)))
          (shiftChart hL p hp x))) (shiftChart hL p hp x) :=
    (ContinuousLinearMap.apply ℝ Cartesian ej).hasFDerivAt.comp
      (shiftChart hL p hp x) huDerivDiff.hasFDerivAt
  have hDerivEq := hDf1.unique (hComp.congr_of_eventuallyEq hEqF)
  have hEval := congrArg (fun M : Cartesian →L[ℝ] Cartesian => M ej) hDerivEq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply] at hEval
  exact hEval

private theorem laplacianWithin_pushShiftVel_tube_term {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) (j : Fin 3) :
    iteratedFDerivWithin ℝ 2 (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)
        ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j] =
      ∑ m : Fin 3, ∑ k : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ *
          (partialCyl1CLM L α m (invJacEntry L α hL hα₀ hα₁ k j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) •
            (uD1VecCLM L α k u.toSub.val).val
              ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ +
      ∑ m : Fin 3, ∑ k : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ *
          (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val
            ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) •
            (uD2VecCLM L α m k u.toSub.val).val
              ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ := by
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  have hOpen : IsOpen (liftedTube hZ) := isOpen_liftedTube_of_cont hhZ.continuous
  have hxPhi : shiftChart hL p hp x ∈ liftedTube hZ :=
    (shiftChart_mem_liftedTube_iff hL p hp x).mpr hx
  rw [iteratedFDerivWithin_of_isOpen 2 hOpen hxPhi]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply]
  rw [fderiv_fderiv_pushShiftVel_tube hL hα₀ hα₁ p hp u hx j, shiftInvJacCLM_single]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
  rw [add_comm]
  congr 1
  · conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (fun r => ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val
        ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ * r) •
      (uD1VecCLM L α k u.toSub.val).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩)
      (partialCyl1CLM_apply m (invJacEntry L α hL hα₀ hα₁ k j p)
        ⟨x, subset_cylinderClosure_of_mem_tube hx⟩).symm
  · conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    exact congrArg₂ (· • ·) (mul_comm _ _)
      (uD2VecCLM_apply m k u.toSub.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩).symm

private theorem laplacianWithin_pushShiftVel_tube {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    InnerProductSpace.laplacianWithin (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        periodicCylSMulCLM L α Cartesian (lapCoeff2 L α hL hα₀ hα₁ a b p)
          (uD2VecCLM L α a b u.toSub.val)).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ +
      (∑ k : Fin 3,
        periodicCylSMulCLM L α Cartesian (lapCoeff1 L α hL hα₀ hα₁ k p)
          (uD1VecCLM L α k u.toSub.val)).val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ := by
  let hZ := shiftProfileFun hL p hp.2
  let hhZ := contDiff_shiftProfileFun hL p hp.2
  have hOpen : IsOpen (liftedTube hZ) := isOpen_liftedTube_of_cont hhZ.continuous
  have hxPhi : shiftChart hL p hp x ∈ liftedTube hZ :=
    (shiftChart_mem_liftedTube_iff hL p hp x).mpr hx
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) hOpen.uniqueDiffOn hxPhi
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine (Finset.sum_congr rfl fun j _ =>
    laplacianWithin_pushShiftVel_tube_term hL hα₀ hα₁ p hp u hx j).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp only [periodicCyl0_sum_val, periodicCylSMulCLM_apply, lapCoeff2, cyl0Mul_apply,
      Finset.sum_smul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    conv_lhs => rw [Finset.sum_comm]
  · simp only [periodicCyl0_sum_val, periodicCylSMulCLM_apply, lapCoeff1, cyl0Mul_apply,
      Finset.sum_smul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm]

end StokesOperatorAgreement

section StokesEquivalence

open DropFormation.Manuscript.AppF.Lemma05BoundaryJets (wallPullbackClosedPatchJets)

private theorem stokesMomOp_eq_at_interior {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    (-1 : ℝ) • InnerProductSpace.laplacianWithin
          (liftField L (pushShiftVel hL hα₀ hα₁ p hp sol.1))
          (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) +
        gradientWithin (liftField L (pushShiftPres hL hα₀ hα₁ p hp sol.2.1))
          (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x) =
      (stokesMomOp L α hL hα₀ hα₁ p sol).toSub.val.val
          ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ +
        sol.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let : Fact (0 < L) := ⟨hL⟩
  rcases sol with ⟨u, π, ℓ⟩
  let hxCl := subset_cylinderClosure_of_mem_tube hx
  have hMom : (stokesMomOp L α hL hα₀ hα₁ p (u, π, ℓ)).toSub.val.val ⟨x, hxCl⟩ =
      -((∑ a : Fin 3, ∑ b : Fin 3,
          periodicCylSMulCLM L α Cartesian (lapCoeff2 L α hL hα₀ hα₁ a b p)
            (uD2VecCLM L α a b u.toSub.val)).val ⟨x, hxCl⟩ +
        (∑ k : Fin 3,
          periodicCylSMulCLM L α Cartesian (lapCoeff1 L α hL hα₀ hα₁ k p)
            (uD1VecCLM L α k u.toSub.val)).val ⟨x, hxCl⟩) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val ⟨x, hxCl⟩ *
          (partialCyl1CLM L α k π.toSub.val).val ⟨x, hxCl⟩) •
          EuclideanSpace.single j (1 : ℝ)) -
      ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    change (stokesMomRawOp L α hL hα₀ hα₁ p (u, π, ℓ)).val ⟨x, hxCl⟩ = _
    dsimp only [stokesMomRawOp]
    change (-(∑ a : Fin 3, ∑ b : Fin 3,
        liftBilinLeft (periodicCylSMulCLM L α Cartesian)
          ((uD2VecCLM L α a b).comp ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
            (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
          (lapCoeff2 L α hL hα₀ hα₁ a b p) (u, π, ℓ)).val ⟨x, hxCl⟩ -
        (∑ k : Fin 3,
          liftBilinLeft (periodicCylSMulCLM L α Cartesian)
            ((uD1VecCLM L α k).comp ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
              (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
            (lapCoeff1 L α hL hα₀ hα₁ k p) (u, π, ℓ)).val ⟨x, hxCl⟩) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        liftBilinBoth ((periodicCylSMulCLM L α Cartesian).flip
            (periodicCyl0Const L α (EuclideanSpace.single j (1 : ℝ))))
          (periodicCylSMulCLM L α ℝ)
          ((partialCyl1CLM L α k).comp ((SubspaceWrap.subtypeL (presO2Submodule L α)).comp
            ((ContinuousLinearMap.fst ℝ (PresO2Space L α) ℝ).comp
              (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))))
          (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)) (u, π, ℓ)).val ⟨x, hxCl⟩ -
      (ContinuousLinearMap.smulRight
        ((ContinuousLinearMap.snd ℝ (PresO2Space L α) ℝ).comp
          (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))
        (periodicCyl0Const L α (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
          (u, π, ℓ)).val ⟨x, hxCl⟩ = _
    simp only [periodicCyl0_sum_val, liftBilinLeft_apply, liftBilinBoth_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      SubspaceWrap.subtypeL_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, periodicCylSMulCLM_apply, periodicCyl0Const_apply,
      smul_eq_mul]
    abel
  rw [neg_one_smul]
  have hLap := laplacianWithin_pushShiftVel_tube hL hα₀ hα₁ p hp u hx
  have hGrad := gradientWithin_pushShiftPres_tube hL hα₀ hα₁ p hp π hx
  rw [hLap, hGrad, hMom]
  abel

private theorem stokesDivOp_eq_at_interior {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    divergenceOf (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp sol.1))
        (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)) =
      (cyl1Val L α ℝ (stokesDivOp L α hL hα₀ hα₁ p sol).toSub.val).val
        ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ := by
  rcases sol with ⟨u, π, ℓ⟩
  change divergenceOf (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
      (liftedTube (shiftProfileFun hL p hp.2)) (shiftChart hL p hp x)) =
    (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, π, ℓ))).val
      ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
  have hLin : stokesDivRawOp L α hL hα₀ hα₁ p (u, π, ℓ) =
      stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0) := by
    simp [stokesDivRawOp, liftBilinLeft]
  rw [hLin]
  exact divergenceOf_pushShiftVel_tube hL hα₀ hα₁ p hp u hx

private noncomputable def rotIso (θ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  LinearIsometryEquiv.mk
    { toFun := rotateCartesian θ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      invFun := rotateCartesian (-θ)
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [rotateCartesian]
        · calc Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
                Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
              = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 0 := by ring
            _ = x 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
        · calc -(Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1)) +
                Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
              = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 1 := by ring
            _ = x 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [rotateCartesian]
        · calc Real.cos θ * (Real.cos θ * x 0 + Real.sin θ * x 1) -
                Real.sin θ * (-(Real.sin θ * x 0) + Real.cos θ * x 1)
              = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 0 := by ring
            _ = x 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
        · calc Real.sin θ * (Real.cos θ * x 0 + Real.sin θ * x 1) +
                Real.cos θ * (-(Real.sin θ * x 0) + Real.cos θ * x 1)
              = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 1 := by ring
            _ = x 1 := by rw [Real.sin_sq_add_cos_sq, one_mul] }
    (fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      change (rotateCartesian θ x 0) ^ 2 + (rotateCartesian θ x 1) ^ 2 +
          (rotateCartesian θ x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      simp only [rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        WithLp.ofLp_toLp]
      calc
        (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
            (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul])

private theorem rotIso_apply (θ : ℝ) (x : Cartesian) : rotIso θ x = rotateCartesian θ x := rfl

private noncomputable def refIso : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  LinearIsometryEquiv.mk
    { toFun := AppB.Lemma01OrthogonalAction.reflection
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [AppB.Lemma01OrthogonalAction.reflection_apply]; ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;>
          simp [AppB.Lemma01OrthogonalAction.reflection_apply, smul_eq_mul]
      invFun := AppB.Lemma01OrthogonalAction.reflection
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [AppB.Lemma01OrthogonalAction.reflection_apply]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [AppB.Lemma01OrthogonalAction.reflection_apply] }
    (fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      change (AppB.Lemma01OrthogonalAction.reflection x 0) ^ 2 +
          (AppB.Lemma01OrthogonalAction.reflection x 1) ^ 2 +
          (AppB.Lemma01OrthogonalAction.reflection x 2) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      have hR0 : (AppB.Lemma01OrthogonalAction.reflection x 0) ^ 2 = (x 0) ^ 2 := by
        simp [AppB.Lemma01OrthogonalAction.reflection_apply]
      have hR1 : (AppB.Lemma01OrthogonalAction.reflection x 1) ^ 2 = (x 1) ^ 2 := by
        simp [AppB.Lemma01OrthogonalAction.reflection_apply]
      have hR2 : (AppB.Lemma01OrthogonalAction.reflection x 2) ^ 2 = (x 2) ^ 2 := by
        simp [AppB.Lemma01OrthogonalAction.reflection_apply]
      rw [hR0, hR1, hR2])

private theorem refIso_apply (x : Cartesian) :
    refIso x = AppB.Lemma01OrthogonalAction.reflection x := rfl

private theorem strain_conj (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (M : Cartesian →L[ℝ] Cartesian) :
    strain (A.symm.toContinuousLinearMap.comp (M.comp A.toContinuousLinearMap)) =
      A.symm.toContinuousLinearMap.comp ((strain M).comp A.toContinuousLinearMap) := by
  have hAdj : (A.symm.toContinuousLinearMap.comp (M.comp A.toContinuousLinearMap)).adjoint =
      A.symm.toContinuousLinearMap.comp (M.adjoint.comp A.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext; intro u
    apply ext_inner_left ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change ⟪A.symm (M (A v)), u⟫_ℝ = ⟪v, A.symm (M.adjoint (A u))⟫_ℝ
    rw [← A.inner_map_map v (A.symm (M.adjoint (A u))), A.apply_symm_apply,
      ContinuousLinearMap.adjoint_inner_right,
      ← A.inner_map_map (A.symm (M (A v))) u, A.apply_symm_apply]
  unfold strain
  rw [hAdj]
  ext v i
  simp [ContinuousLinearMap.comp_apply]

private theorem stress_conj (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (η p : ℝ)
    (M : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
    stress η p M (A n) =
      A (stress η p (A.symm.toContinuousLinearMap.comp (M.comp A.toContinuousLinearMap)) n) := by
  rw [stress, stress, strain_conj]
  change -p • A n + (2 * η) • strain M (A n) =
    A (-p • n + (2 * η) • A.symm (strain M (A n)))
  rw [map_add, map_smul, map_smul, A.apply_symm_apply]

private theorem mem_closure_tube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (q : PeriodicSpace L) :
    q ∈ closure (tube h) ↔ ‖q.1‖ ≤ h q.2 := by
  rw [closure_eq_self_union_frontier, ← surface, surface_eq_radiusGraph hc hp]
  change (‖q.1‖ < h q.2 ∨ ‖q.1‖ = h q.2) ↔ ‖q.1‖ ≤ h q.2
  exact le_iff_lt_or_eq.symm

private theorem rotIso_mem_liftedClosedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (θ : ℝ) (x : Cartesian) :
    rotIso θ x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  change periodicProjection L (rotIso θ x) ∈ closure (tube h) ↔
    periodicProjection L x ∈ closure (tube h)
  rw [mem_closure_tube_iff hc hp, mem_closure_tube_iff hc hp]
  have h2 : (rotIso θ x) 2 = x 2 := rfl
  have hProj2 : (periodicProjection L (rotIso θ x)).2 = (periodicProjection L x).2 := by
    simp [periodicProjection, h2]
  have hNorm : ‖(periodicProjection L (rotIso θ x)).1‖ = ‖(periodicProjection L x).1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ((rotateCartesian θ x) 0) ^ 2 + ((rotateCartesian θ x) 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    simp only [rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), hsc]
  rw [hProj2, hNorm]

private theorem refIso_mem_liftedClosedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    refIso x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  change periodicProjection L (refIso x) ∈ closure (tube h) ↔
    periodicProjection L x ∈ closure (tube h)
  rw [mem_closure_tube_iff hc hp, mem_closure_tube_iff hc hp]
  have h2 : (refIso x) 2 = x 2 := by simp [refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply]
  have hProj2 : (periodicProjection L (refIso x)).2 = (periodicProjection L x).2 := by
    simp [periodicProjection, h2]
  have hNorm : ‖(periodicProjection L (refIso x)).1‖ = ‖(periodicProjection L x).1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ((AppB.Lemma01OrthogonalAction.reflection x) 0) ^ 2 +
        ((AppB.Lemma01OrthogonalAction.reflection x) 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    simp [AppB.Lemma01OrthogonalAction.reflection_apply]
  rw [hProj2, hNorm]

private theorem fderivWithin_liftedClosedTube_conj {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hMap : ∀ x, A x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h)
    {f : Cartesian → Cartesian} {x : Cartesian} (hx : x ∈ liftedClosedTube h)
    (hDiff : DifferentiableWithinAt ℝ f (liftedClosedTube h) (A x))
    (hEq : ∀ y ∈ liftedClosedTube h, f (A y) = A (f y)) :
    fderivWithin ℝ f (liftedClosedTube h) (A x) =
      A.toContinuousLinearMap.comp
        ((fderivWithin ℝ f (liftedClosedTube h) x).comp A.symm.toContinuousLinearMap) := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hUniqX : UniqueDiffWithinAt ℝ (liftedClosedTube h) x :=
    uniqueDiffOn_liftedClosedTube hc hp (hh.differentiable (by decide)) x hx
  have hComp1 : HasFDerivWithinAt (f ∘ A)
      ((fderivWithin ℝ f (liftedClosedTube h) (A x)).comp A.toContinuousLinearMap)
      (liftedClosedTube h) x :=
    hDiff.hasFDerivWithinAt.comp x A.toContinuousLinearMap.hasFDerivWithinAt
      (fun y hy => (hMap y).mpr hy)
  have hFun : Set.EqOn f (fun y => A.symm.toContinuousLinearMap (f (A y)))
      (liftedClosedTube h) := fun y hy => by
    change f y = A.symm (f (A y))
    rw [hEq y hy, A.symm_apply_apply]
  have hComp3 : HasFDerivWithinAt f
      (A.symm.toContinuousLinearMap.comp
        ((fderivWithin ℝ f (liftedClosedTube h) (A x)).comp A.toContinuousLinearMap))
      (liftedClosedTube h) x :=
    (A.symm.toContinuousLinearMap.hasFDerivWithinAt.comp x hComp1
      (mapsTo_univ _ _)).congr hFun (hFun hx)
  apply ContinuousLinearMap.ext
  intro v
  have hD := congrArg (fun M : Cartesian →L[ℝ] Cartesian => A (M (A.symm v)))
    (hComp3.fderivWithin hUniqX)
  simp only [ContinuousLinearMap.comp_apply] at hD
  change A (fderivWithin ℝ f (liftedClosedTube h) x (A.symm v)) =
    A (A.symm (fderivWithin ℝ f (liftedClosedTube h) (A x) (A (A.symm v)))) at hD
  rw [A.apply_symm_apply, A.apply_symm_apply] at hD
  exact hD.symm

private def velO2ToTubeVel {L α : ℝ} (u : VelO2Space L α) : TubeVel L 2 α :=
  ⟨cyl2ToTube2 u.toSub.val, fun x => by
    have hu := u.toSub.property x
    refine ⟨fun θ => ?_, ?_⟩
    · have hEqPt : ∀ hM, (⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) =
          cylRotate θ x := fun _ =>
        Subtype.ext (by ext i; fin_cases i <;> simp [cylRotate, rotateCartesian])
      change tubeVal (cyl2ToTube2 u.toSub.val) _ = rotateCartesian θ (tubeVal (cyl2ToTube2 u.toSub.val) x)
      rw [hEqPt _, tubeVal_cyl2ToTube2, tubeVal_cyl2ToTube2]
      exact hu.1 θ
    · have hEqPt : ∀ hM, (⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) =
          cylReflect x := fun _ => Subtype.ext (by
        ext i; fin_cases i <;> simp [cylReflect, AppB.Lemma01OrthogonalAction.reflection_apply])
      have hRef : (cyl2Val L α Cartesian u.toSub.val).val (cylReflect x) =
          AppB.Lemma01OrthogonalAction.reflection ((cyl2Val L α Cartesian u.toSub.val).val x) :=
        hu.2
      change tubeVal (cyl2ToTube2 u.toSub.val) _ =
        WithLp.toLp 2 ![tubeVal (cyl2ToTube2 u.toSub.val) x 0,
          -(tubeVal (cyl2ToTube2 u.toSub.val) x 1), tubeVal (cyl2ToTube2 u.toSub.val) x 2]
      rw [hEqPt _, tubeVal_cyl2ToTube2, tubeVal_cyl2ToTube2, hRef]
      ext i; fin_cases i <;> simp [AppB.Lemma01OrthogonalAction.reflection_apply]⟩

private def presO2ToTubePres {L α : ℝ} (q : PresO2Space L α) : TubePres L 1 α :=
  ⟨cyl1ToTube1 q.toSub.val, fun x => by
    have hq := q.toSub.property x
    refine ⟨fun θ => ?_, ?_⟩
    · have hEqPt : ∀ hM, (⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) =
          cylRotate θ x := fun _ =>
        Subtype.ext (by ext i; fin_cases i <;> simp [cylRotate, rotateCartesian])
      change tubeVal (cyl1ToTube1 q.toSub.val) _ = tubeVal (cyl1ToTube1 q.toSub.val) x
      rw [hEqPt _, tubeVal_cyl1ToTube1, tubeVal_cyl1ToTube1]
      exact hq.1 θ
    · have hEqPt : ∀ hM, (⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) =
          cylReflect x := fun _ => Subtype.ext (by
        ext i; fin_cases i <;> simp [cylReflect, AppB.Lemma01OrthogonalAction.reflection_apply])
      have hRef : (cyl1Val L α ℝ q.toSub.val).val (cylReflect x) =
          (cyl1Val L α ℝ q.toSub.val).val x := hq.2
      change tubeVal (cyl1ToTube1 q.toSub.val) _ = tubeVal (cyl1ToTube1 q.toSub.val) x
      rw [hEqPt _, tubeVal_cyl1ToTube1, tubeVal_cyl1ToTube1, hRef]⟩

private theorem pushShiftVel_velocityO2EquivariantOn {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α) :
    VelocityO2EquivariantOn (closure (tube (shiftProfileFun hL p hp.2)))
      (pushShiftVel hL hα₀ hα₁ p hp u) := by
  let hτ := contDiff_shiftAxInv hL p hp.2
  let hτP := shiftAxInv_add_L hL p hp.2
  exact velocityO2EquivariantOn_pushPeriodicField (contDiff_shiftProfileFun hL p hp.2)
    (shiftProfileFun_pos hL p hp) (velO2ToTubeVel (compAxVelO2 hL hα₀ hα₁ hτ hτP u))

private theorem pushShiftPres_scalarO2InvariantOn {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (q : PresO2Space L α) :
    ScalarO2InvariantOn (closure (tube (shiftProfileFun hL p hp.2)))
      (pushShiftPres hL hα₀ hα₁ p hp q) := by
  let hτ : ContDiff ℝ 2 (shiftAxInv hL p hp.2) := (contDiff_shiftAxInv hL p hp.2).of_le (by norm_num)
  let hτP := shiftAxInv_add_L hL p hp.2
  exact scalarO2InvariantOn_pushPeriodicField (contDiff_shiftProfileFun hL p hp.2)
    (shiftProfileFun_pos hL p hp) (presO2ToTubePres (compAxPresO2 hL hα₀ hα₁ hτ hτP q))

private theorem liftField_velocityO2_rot {L : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u) (θ : ℝ)
    {y : Cartesian} (hy : y ∈ liftedClosedTube h) :
    liftField L u (rotIso θ y) = rotIso θ (liftField L u y) := by
  have hy' : periodicProjection L y ∈ closure (tube h) := hy
  have hProj : periodicProjection L (rotIso θ y) =
      (rotateTransverse θ (periodicProjection L y).1, (periodicProjection L y).2) := by
    apply Prod.ext
    · change (WithLp.toLp 2 ![(rotateCartesian θ y) 0, (rotateCartesian θ y) 1] : Transverse) =
        rotateTransverse θ (WithLp.toLp 2 ![y 0, y 1])
      ext k; fin_cases k <;> rfl
    · simp [periodicProjection, rotIso_apply, rotateCartesian]
  change u (periodicProjection L (rotIso θ y)) = rotateCartesian θ (u (periodicProjection L y))
  rw [hProj]
  exact (hu (periodicProjection L y) hy').1 θ

private theorem liftField_velocityO2_ref {L : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u)
    {y : Cartesian} (hy : y ∈ liftedClosedTube h) :
    liftField L u (refIso y) = refIso (liftField L u y) := by
  have hy' : periodicProjection L y ∈ closure (tube h) := hy
  have hProj : periodicProjection L (refIso y) =
      (WithLp.toLp 2 ![(periodicProjection L y).1 0, -(periodicProjection L y).1 1],
        (periodicProjection L y).2) := by
    apply Prod.ext
    · ext k; fin_cases k <;>
        simp [periodicProjection, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply]
    · simp [periodicProjection, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply]
  change u (periodicProjection L (refIso y)) =
    AppB.Lemma01OrthogonalAction.reflection (u (periodicProjection L y))
  rw [hProj]
  have hRef := (hu (periodicProjection L y) hy').2
  ext i; fin_cases i <;>
    simp [hRef, AppB.Lemma01OrthogonalAction.reflection_apply]

private theorem liftField_scalarO2_rot {L : ℝ} {h : AddCircle L → ℝ}
    {q : Pressure L} (hq : ScalarO2InvariantOn (closure (tube h)) q) (θ : ℝ)
    {y : Cartesian} (hy : y ∈ liftedClosedTube h) :
    liftField L q (rotIso θ y) = liftField L q y := by
  have hy' : periodicProjection L y ∈ closure (tube h) := hy
  have hProj : periodicProjection L (rotIso θ y) =
      (rotateTransverse θ (periodicProjection L y).1, (periodicProjection L y).2) := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · simp [periodicProjection, rotIso_apply, rotateCartesian]
  change q (periodicProjection L (rotIso θ y)) = q (periodicProjection L y)
  rw [hProj]
  exact (hq (periodicProjection L y) hy').1 θ

private theorem cyl1Val_fin_sum_apply {L α : ℝ} {ι : Type*} [Fintype ι] (f : ι → Cyl1 L α ℝ)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (∑ k, f k)).val x = ∑ k, (cyl1Val L α ℝ (f k)).val x := by
  rw [map_sum, periodicCyl0_sum_val]

private theorem cyl1Val_liftBilinLeft_mul {L α : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] Cyl1 L α ℝ) (J : Cyl1 L α ℝ) (e : E)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (liftBilinLeft (cyl1MulCLM L α) A J e)).val x =
      (cyl1Val L α ℝ (A e)).val x * (cyl1Val L α ℝ J).val x := by
  rw [liftBilinLeft_apply, cyl1MulCLM_apply, cyl1Mul_val_apply]
  exact mul_comm _ _

private theorem physGradEntryOp_eq {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) (u : VelO2Space L α)
    (π : PresO2Space L α) (ℓ : ℝ) (z : ℝ) (a b : Fin 3) :
    let x := meridianPointOfCircle 1 z
    let hxCl := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    ((cyl2D1 L α Cartesian u.toSub.val).val ⟨x, hxCl⟩
        (shiftInvJacCLM hL hα₀ hα₁ p ⟨x, hxCl⟩ (EuclideanSpace.single b 1))) a =
      (cyl1Val L α ℝ (physGradEntryOp L α hL hα₀ hα₁ a b p (u, π, ℓ))).val ⟨x, hxCl⟩ := by
  intro x hxCl
  rw [shiftInvJacCLM_single]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  have hP : physGradEntryOp L α hL hα₀ hα₁ a b p =
      ∑ k : Fin 3, liftBilinLeft (cyl1MulCLM L α)
        ((uPartialCyl1CLM L α a k).comp ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
          (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
        (invJacEntry L α hL hα₀ hα₁ k b p) := rfl
  rw [hP, sum_apply, cyl1Val_fin_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cyl1Val_liftBilinLeft_mul]
  have hU : ((uPartialCyl1CLM L α a k).comp ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))) (u, π, ℓ) =
      uPartialCyl1CLM L α a k u.toSub.val := rfl
  rw [hU, uPartialCyl1CLM_val_apply, mul_comm]

private theorem adjoint_single_entry (M : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    (M.adjoint (EuclideanSpace.single j (1 : ℝ))) i =
      (M (EuclideanSpace.single i (1 : ℝ))) j := by
  have h1 := EuclideanSpace.inner_single_right i (1 : ℝ)
    (M.adjoint (EuclideanSpace.single j (1 : ℝ)))
  simp only [one_mul, starRingEnd_apply, star_trivial] at h1
  rw [real_inner_comm] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_right]
  have h2 := EuclideanSpace.inner_single_right j (1 : ℝ)
    (M (EuclideanSpace.single i (1 : ℝ)))
  simpa [one_mul] using h2

private theorem stress_single_entry (q : ℝ) (D : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    stress 1 q D (EuclideanSpace.single j (1 : ℝ)) i =
      (D (EuclideanSpace.single j 1) i + D (EuclideanSpace.single i 1) j) -
        if i = j then q else 0 := by
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [adjoint_single_entry D i j]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

private theorem stressCompOp_val_apply {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (u : VelO2Space L α) (π : PresO2Space L α) (ℓ : ℝ)
    (i j : Fin 3) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (stressCompOp L α hL hα₀ hα₁ i j p (u, π, ℓ))).val x =
      (cyl1Val L α ℝ (physGradEntryOp L α hL hα₀ hα₁ i j p (u, π, ℓ))).val x +
        (cyl1Val L α ℝ (physGradEntryOp L α hL hα₀ hα₁ j i p (u, π, ℓ))).val x -
        if i = j then (cyl1Val L α ℝ π.toSub.val).val x else 0 := by
  have hSub : stressCompOp L α hL hα₀ hα₁ i j p (u, π, ℓ) =
      physGradEntryOp L α hL hα₀ hα₁ i j p (u, π, ℓ) +
        physGradEntryOp L α hL hα₀ hα₁ j i p (u, π, ℓ) -
        if i = j then π.toSub.val else 0 := by
    dsimp only [stressCompOp]
    split_ifs <;> rfl
  rw [hSub]
  have hCylAdd : ∀ a b : PeriodicCyl0 L α ℝ, (a + b).val x = a.val x + b.val x := fun _ _ => rfl
  have hCylSub : ∀ a b : PeriodicCyl0 L α ℝ, (a - b).val x = a.val x - b.val x := fun _ _ => rfl
  rw [map_sub, map_add, hCylSub, hCylAdd]
  congr 1
  split_ifs
  · rfl
  · simp only [map_zero]; rfl

private theorem stressCompOp_eq_at_meridian {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    (i j : Fin 3) (z : ℝ) :
    let x := meridianPointOfCircle 1 z
    let hxCl := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    let y₀ := shiftChart hL p hp x
    let hZ := shiftProfileFun hL p hp.2
    stress 1 (liftField L (pushShiftPres hL hα₀ hα₁ p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp sol.1))
          (liftedClosedTube hZ) y₀)
        (EuclideanSpace.single j (1 : ℝ)) i =
      (cyl1Val L α ℝ (stressCompOp L α hL hα₀ hα₁ i j p sol)).val ⟨x, hxCl⟩ := by
  let : Fact (0 < L) := ⟨hL⟩
  rcases sol with ⟨u, π, ℓ⟩
  intro x hxCl y₀ hZ
  have hDu := fderivWithin_pushShiftVel_closure hL hα₀ hα₁ p hp u hxCl
  have hPq := liftField_pushShiftPres hL hα₀ hα₁ p hp π hxCl
  have hEntry := physGradEntryOp_eq hL hα₀ hα₁ p u π ℓ z
  let D : Cartesian →L[ℝ] Cartesian :=
    fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) (liftedClosedTube hZ) y₀
  have hS : stress 1 (liftField L (pushShiftPres hL hα₀ hα₁ p hp π) y₀) D
        (EuclideanSpace.single j (1 : ℝ)) i =
      (D (EuclideanSpace.single j 1) i + D (EuclideanSpace.single i 1) j) -
        if i = j then liftField L (pushShiftPres hL hα₀ hα₁ p hp π) y₀ else 0 :=
    stress_single_entry _ D i j
  have hDji : D (EuclideanSpace.single j 1) i =
      (cyl1Val L α ℝ (physGradEntryOp L α hL hα₀ hα₁ i j p (u, π, ℓ))).val ⟨x, hxCl⟩ := by
    dsimp only [D]
    rw [hDu, ContinuousLinearMap.comp_apply]
    exact hEntry i j
  have hDij : D (EuclideanSpace.single i 1) j =
      (cyl1Val L α ℝ (physGradEntryOp L α hL hα₀ hα₁ j i p (u, π, ℓ))).val ⟨x, hxCl⟩ := by
    dsimp only [D]
    rw [hDu, ContinuousLinearMap.comp_apply]
    exact hEntry j i
  rw [hS, hDji, hDij, hPq, ← stressCompOp_val_apply]

private theorem shiftChart_meridianPointOfCircle {L α : ℝ} (hL : 0 < L)
    (p : Param L α) (hp : ParamValid L α p) (z : ℝ) :
    shiftChart hL p hp (meridianPointOfCircle 1 z) =
      WithLp.toLp 2 ![liftCircle L p.2.1 z, 0, shiftAx L p z] := by
  ext i
  fin_cases i <;>
    simp [shiftChart_apply, meridianPointOfCircle]

private theorem outwardNormal_shiftChart_meridian {L α : ℝ} (hL : 0 < L)
    (p : Param L α) (hp : ParamValid L α p) (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let s := deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)
    let N := Real.sqrt (1 + s ^ 2)
    outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2) =
      N⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-s * N⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  intro y₀ hZ s N
  have hy0_eq : y₀ = WithLp.toLp 2 ![liftCircle L p.2.1 z, 0, shiftAx L p z] :=
    shiftChart_meridianPointOfCircle hL p hp z
  have h2 : y₀ 2 = shiftAx L p z := by rw [hy0_eq]; rfl
  have h0 : (periodicProjection L y₀).1 0 = liftCircle L p.2.1 z := by
    change y₀ 0 = _; rw [hy0_eq]; rfl
  have h1 : (periodicProjection L y₀).1 1 = 0 := by
    change y₀ 1 = _; rw [hy0_eq]; rfl
  have hH : liftCircle L hZ (shiftAx L p z) = liftCircle L p.2.1 z := by
    rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
  have hD : deriv (liftCircle L hZ) (shiftAx L p z) = s := by
    simpa [s, div_eq_mul_inv] using deriv_shiftProfileFun hL p hp z
  have hPos : liftCircle L p.2.1 z ≠ 0 := (hp.1 (z : AddCircle L)).ne'
  ext i
  fin_cases i
  · simp [outwardNormal, h2, h0, hH, hD, s, N, hPos, div_eq_mul_inv]
  · simp [outwardNormal, h2, h1]
  · simp [outwardNormal, h2, hD, s, N, div_eq_mul_inv]

private theorem stokesWallOp_fst_meridian {L α : ℝ} (hα₀ : 0 < α)
    (r n₀' n₂' s₀₀ s₀₂ : Cyl1 L α ℝ) (z : ℝ) :
    let x := meridianPointOfCircle 1 z
    let hxCl := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    liftCircle L (meridianTrace1CLM L α hα₀ (cyl1MulCLM L α r
      (cyl1MulCLM L α n₀' s₀₀ + cyl1MulCLM L α n₂' s₀₂))).val z =
    (cyl1Val L α ℝ r).val ⟨x, hxCl⟩ *
      ((cyl1Val L α ℝ n₀').val ⟨x, hxCl⟩ * (cyl1Val L α ℝ s₀₀).val ⟨x, hxCl⟩ +
        (cyl1Val L α ℝ n₂').val ⟨x, hxCl⟩ * (cyl1Val L α ℝ s₀₂).val ⟨x, hxCl⟩) := by
  intro x hxCl
  have hAdd : ∀ a b : PeriodicCyl0 L α ℝ, (a + b).val ⟨x, hxCl⟩ = a.val ⟨x, hxCl⟩ + b.val ⟨x, hxCl⟩ :=
    fun _ _ => rfl
  rw [meridianTrace1CLM_apply, cyl1MulCLM_apply, cyl1Mul_val_apply, map_add, hAdd,
    cyl1MulCLM_apply, cyl1MulCLM_apply, cyl1Mul_val_apply, cyl1Mul_val_apply]

private theorem stokesWallOp_snd_meridian {L α : ℝ} (hα₀ : 0 < α)
    (n₀' n₂' s₂₀ s₂₂ : Cyl1 L α ℝ) (z : ℝ) :
    let x := meridianPointOfCircle 1 z
    let hxCl := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    liftCircle L (meridianTrace1CLM L α hα₀
      (cyl1MulCLM L α n₀' s₂₀ + cyl1MulCLM L α n₂' s₂₂)).val z =
    (cyl1Val L α ℝ n₀').val ⟨x, hxCl⟩ * (cyl1Val L α ℝ s₂₀).val ⟨x, hxCl⟩ +
      (cyl1Val L α ℝ n₂').val ⟨x, hxCl⟩ * (cyl1Val L α ℝ s₂₂).val ⟨x, hxCl⟩ := by
  intro x hxCl
  have hAdd : ∀ a b : PeriodicCyl0 L α ℝ, (a + b).val ⟨x, hxCl⟩ = a.val ⟨x, hxCl⟩ + b.val ⟨x, hxCl⟩ :=
    fun _ _ => rfl
  rw [meridianTrace1CLM_apply, map_add, hAdd, cyl1MulCLM_apply, cyl1MulCLM_apply,
    cyl1Mul_val_apply, cyl1Mul_val_apply]

private theorem stokesWallOp_meridian_coeffs {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹)
    (z : ℝ) :
    let x := meridianPointOfCircle 1 z
    let hxCl := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    let s := deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)
    let N := Real.sqrt (1 + s ^ 2)
    (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ = N⁻¹ ∧
    (cyl1Val L α ℝ (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ = -s * N⁻¹ ∧
    (cyl1Val L α ℝ (invRCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ = (liftCircle L p.2.1 z)⁻¹ := by
  intro x hxCl s N
  have hN0 : (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ = N⁻¹ :=
    hInvN z
  have hSlope : (cyl1Val L α ℝ (slopeCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ = s := by
    have hPer : Function.Periodic (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) L := fun w => by
      have hEq : (fun ζ => liftCircle L p.2.2 (ζ + L)) = liftCircle L p.2.2 :=
        funext (liftCircle_periodic p.2.2)
      have hD : deriv (liftCircle L p.2.2) (w + L) = deriv (liftCircle L p.2.2) w := by
        simpa [deriv_comp_add_const] using congrFun (congrArg deriv hEq) w
      simp [hD]
    have hCont : Continuous (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) :=
      continuous_const.add (continuous_const.mul (p.2.2.val.property.1.continuous_deriv (by decide)))
    obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_pos_lower_bound_periodic hL hCont hPer hp.2
    dsimp only [slopeCyl1]
    rw [cyl1Mul_val_apply, vpCyl1_val_apply, invZCyl1_val_apply hL hα₀.le hα₁.le hc₁ hc₁_le]
    have hx2 : x.1 2 = z := rfl
    rw [hx2]
    exact div_eq_mul_inv _ _
  have hN2 : (cyl1Val L α ℝ (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ =
      -s * N⁻¹ := by
    dsimp only [meridianNormal2Cyl1]
    change -((cyl1Val L α ℝ (cyl1Mul L α (slopeCyl1 L α hL hα₀.le hα₁.le p)
      (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p))).val ⟨x, hxCl⟩) = _
    rw [cyl1Mul_val_apply, hSlope, hN0]
    ring
  have hInvR : (cyl1Val L α ℝ (invRCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ =
      (liftCircle L p.2.1 z)⁻¹ := by
    obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_lower_bound_periodic hL
      p.2.1.val.property.1.continuous (liftCircle_periodic p.2.1) (fun w => hp.1 (w : AddCircle L))
    rw [invRCyl1_val_apply hL hα₀.le hα₁.le hc₀ hc₀_le]
    rfl
  exact ⟨hN0, hN2, hInvR⟩

private theorem stokesWallOp_tr_exp {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α) (z : ℝ) (i : Fin 3) :
    stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1)
          (shiftChart hL p hp (meridianPointOfCircle 1 z)))
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube (shiftProfileFun hL p hp.2))
          (shiftChart hL p hp (meridianPointOfCircle 1 z)))
        (outwardNormal (shiftProfileFun hL p hp.2)
          (periodicProjection L (shiftChart hL p hp (meridianPointOfCircle 1 z))).1
          ((shiftChart hL p hp (meridianPointOfCircle 1 z)) 2)) i =
      (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
        (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹ *
          (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le i 0 p sol)).val
            ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ +
        (-(deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)) *
          (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
            (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹) *
          (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le i 2 p sol)).val
            ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ := by
  let x := meridianPointOfCircle 1 z
  let hxCl := meridianPointOfCircle_mem_closure (z := z) zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
  let y₀ := shiftChart hL p hp x
  let hZ := shiftProfileFun hL p hp.2
  let n₀ := outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)
  let s := deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)
  let N := Real.sqrt (1 + s ^ 2)
  have hn₀ : n₀ = N⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-s * N⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    outwardNormal_shiftChart_meridian hL p hp z
  have hE0 := stressCompOp_eq_at_meridian hL hα₀.le hα₁.le p hp sol i 0 z
  have hE2 := stressCompOp_eq_at_meridian hL hα₀.le hα₁.le p hp sol i 2 z
  change stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
      (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
        (liftedClosedTube hZ) y₀) n₀ i =
    N⁻¹ * (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le i 0 p sol)).val ⟨x, hxCl⟩ +
      (-s * N⁻¹) * (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le i 2 p sol)).val ⟨x, hxCl⟩
  rw [hn₀]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact congrArg₂ (· + ·) (congrArg (N⁻¹ * ·) hE0) (congrArg ((-s * N⁻¹) * ·) hE2)

private theorem stokesWallOp_0_alg (r a b s00 s02 : ℝ) (hr : r ≠ 0) :
    a * s00 + b * s02 = r * (r⁻¹ * (a * s00 + b * s02)) := by
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

private theorem stokesWallOp_eq_at_meridian_0 {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹) (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let n₀ := outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)
    stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ 0 =
      liftCircle L p.2.1 z *
        liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).1.val z := by
  intro y₀ hZ n₀
  dsimp only [y₀, hZ, n₀]
  obtain ⟨hN0, hN2, hInvR⟩ := stokesWallOp_meridian_coeffs hL hα₀ hα₁ v₀ ψ₀ p hp hInvN z
  have hTr0 := stokesWallOp_tr_exp hL hα₀ hα₁ p hp sol z 0
  have hPos : liftCircle L p.2.1 z ≠ 0 := (hp.1 (z : AddCircle L)).ne'
  have hW0_eq : liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).1.val z =
      liftCircle L (meridianTrace1CLM L α hα₀ (cyl1MulCLM L α (invRCyl1 L α hL hα₀.le hα₁.le p)
        (cyl1MulCLM L α (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
            (stressCompOp L α hL hα₀.le hα₁.le 0 0 p sol) +
          cyl1MulCLM L α (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
            (stressCompOp L α hL hα₀.le hα₁.le 0 2 p sol)))).val z := rfl
  have hW0 := hW0_eq.trans (stokesWallOp_fst_meridian hα₀ (invRCyl1 L α hL hα₀.le hα₁.le p)
    (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
    (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
    (stressCompOp L α hL hα₀.le hα₁.le 0 0 p sol)
    (stressCompOp L α hL hα₀.le hα₁.le 0 2 p sol) z)
  have hW0_num := hW0.trans
    (congrArg₂ (· * ·) hInvR (congrArg₂ (· + ·) (congrArg (· * _) hN0) (congrArg (· * _) hN2)))
  exact hTr0.trans ((stokesWallOp_0_alg _ _ _ _ _ hPos).trans
    (congrArg (liftCircle L p.2.1 z * ·) hW0_num.symm))

private theorem stokesWallOp_eq_at_meridian_1 {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α) (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let n₀ := outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)
    stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ 1 = 0 := by
  intro y₀ hZ n₀
  let x := meridianPointOfCircle 1 z
  let hxCl : x ∈ cylinderClosure := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
  let s := deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)
  let N := Real.sqrt (1 + s ^ 2)
  have hn₀ : n₀ = N⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-s * N⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    outwardNormal_shiftChart_meridian hL p hp z
  have hcZ : Continuous hZ := continuous_coinduced_dom.mpr (contDiff_shiftProfileFun hL p hp.2).continuous
  have hhZ : ContDiff ℝ 2 (liftCircle L hZ) :=
    (contDiff_shiftProfileFun hL p hp.2).of_le (by norm_num)
  have hpZ := shiftProfileFun_pos hL p hp
  have hy0_cl' : y₀ ∈ liftedClosedTube hZ :=
    (shiftChart_mem_liftedClosedTube_iff hL p hp x).mpr hxCl
  have hRefY : refIso y₀ = y₀ := by
    ext i; fin_cases i <;>
      simp [y₀, shiftChart_meridianPointOfCircle, refIso_apply,
        AppB.Lemma01OrthogonalAction.reflection_apply]
  have hRefN : refIso n₀ = n₀ := by
    ext i; fin_cases i <;>
      simp [hn₀, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply]
  have huEq := pushShiftVel_velocityO2EquivariantOn hL hα₀.le hα₁.le p hp sol.1
  have hDuConj : fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
        (liftedClosedTube hZ) y₀ =
      refIso.toContinuousLinearMap.comp
        ((fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀).comp refIso.symm.toContinuousLinearMap) := by
    have hDiff : DifferentiableWithinAt ℝ
        (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1)) (liftedClosedTube hZ) y₀ := by
      let : Fact (0 < L) := ⟨hL⟩
      obtain ⟨J, hVal, _, _, _⟩ := hasClosedTubeHolder_pushPeriodicField
        (contDiff_shiftProfileFun hL p hp.2) hpZ (by norm_num : 2 ≤ 2) hα₀.le hα₁.le |>.choose_spec.2
        (cyl2ToTube2 (compAxVelO2 hL hα₀.le hα₁.le (contDiff_shiftAxInv hL p hp.2)
          (shiftAxInv_add_L hL p hp.2) sol.1).toSub.val) |>.1
      exact (contDiffOn_one_of_closedPatchJets hcZ (hhZ.of_le (by norm_num)) hpZ (by norm_num)
        J hVal).differentiableOn one_ne_zero y₀ hy0_cl'
    have hC := fderivWithin_liftedClosedTube_conj hhZ hpZ refIso
      (refIso_mem_liftedClosedTube_iff hcZ hpZ) hy0_cl' (hRefY.symm ▸ hDiff)
      (fun w hw => liftField_velocityO2_ref huEq hw)
    rwa [hRefY] at hC
  have hStressRef : refIso (stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
      (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
        (liftedClosedTube hZ) y₀) n₀) =
      stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ := by
    have hDuConj' : refIso.symm.toContinuousLinearMap.comp
        ((fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀).comp refIso.toContinuousLinearMap) =
        fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀ := by
      ext v w
      have hApply := congrArg (fun T => (refIso.symm (T (refIso v))) w) hDuConj
      simpa [ContinuousLinearMap.comp_apply] using hApply
    have h1 := stress_conj refIso 1
      (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
      (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
        (liftedClosedTube hZ) y₀) n₀
    rw [hRefN, hDuConj'] at h1
    exact h1.symm
  have hNeg : stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ 1 =
      -(stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ 1) := by
    have h1 := congrArg (fun v : Cartesian => v 1) hStressRef
    simpa [refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply] using h1.symm
  linarith

private theorem stokesWallOp_eq_at_meridian_2 {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹) (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let n₀ := outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)
    stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube hZ) y₀) n₀ 2 =
      liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).2.val z := by
  intro y₀ hZ n₀
  dsimp only [y₀, hZ, n₀]
  obtain ⟨hN0, hN2, _⟩ := stokesWallOp_meridian_coeffs hL hα₀ hα₁ v₀ ψ₀ p hp hInvN z
  have hTr2 := stokesWallOp_tr_exp hL hα₀ hα₁ p hp sol z 2
  have hW2_eq : liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).2.val z =
      liftCircle L (meridianTrace1CLM L α hα₀
        (cyl1MulCLM L α (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
            (stressCompOp L α hL hα₀.le hα₁.le 2 0 p sol) +
          cyl1MulCLM L α (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
            (stressCompOp L α hL hα₀.le hα₁.le 2 2 p sol))).val z := rfl
  have hW2 := hW2_eq.trans (stokesWallOp_snd_meridian hα₀
    (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
    (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)
    (stressCompOp L α hL hα₀.le hα₁.le 2 0 p sol)
    (stressCompOp L α hL hα₀.le hα₁.le 2 2 p sol) z)
  have hStep2 :
      stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1)
          (shiftChart hL p hp (meridianPointOfCircle 1 z)))
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
          (liftedClosedTube (shiftProfileFun hL p hp.2))
          (shiftChart hL p hp (meridianPointOfCircle 1 z)))
        (outwardNormal (shiftProfileFun hL p hp.2)
          (periodicProjection L (shiftChart hL p hp (meridianPointOfCircle 1 z))).1
          ((shiftChart hL p hp (meridianPointOfCircle 1 z)) 2)) 2 =
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ *
          (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le 2 0 p sol)).val
            ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ +
        (cyl1Val L α ℝ (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ *
          (cyl1Val L α ℝ (stressCompOp L α hL hα₀.le hα₁.le 2 2 p sol)).val
            ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ := by
    rw [hTr2, hN0, hN2]
  exact hStep2.trans hW2.symm

private theorem stokesWallOp_eq_at_meridian {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹) (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let n₀ := outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)
    let tr := stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) y₀)
      (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
        (liftedClosedTube hZ) y₀) n₀
    tr 0 = liftCircle L p.2.1 z *
        liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).1.val z ∧
      tr 1 = 0 ∧
      tr 2 = liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).2.val z :=
  ⟨stokesWallOp_eq_at_meridian_0 hL hα₀ hα₁ v₀ ψ₀ p hp sol hInvN z,
   stokesWallOp_eq_at_meridian_1 hL hα₀ hα₁ p hp sol z,
   stokesWallOp_eq_at_meridian_2 hL hα₀ hα₁ v₀ ψ₀ p hp sol hInvN z⟩

private theorem deriv_deriv_shiftProfileFun {L α : ℝ} (hL : 0 < L) (p : Param L α)
    (hp : ParamValid L α p) (z : ℝ) :
    deriv (deriv (liftCircle L (shiftProfileFun hL p hp.2))) (shiftAx L p z) =
      deriv (deriv (liftCircle L p.2.1)) z * (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ ^ 2 -
        p.1 * (deriv (liftCircle L p.2.1) z * deriv (deriv (liftCircle L p.2.2)) z) *
          (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ ^ 3 := by
  let g : ℝ → ℝ := deriv (liftCircle L (shiftProfileFun hL p hp.2))
  let φ : ℝ → ℝ := shiftAx L p
  have hEq : g ∘ φ = fun w =>
      deriv (liftCircle L p.2.1) w * (1 + p.1 * deriv (liftCircle L p.2.2) w)⁻¹ :=
    funext fun w => deriv_shiftProfileFun hL p hp w
  have hgD : HasDerivAt g (deriv g (φ z)) (φ z) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp (contDiff_shiftProfileFun hL p hp.2)).2.2.differentiable
      (by norm_num) _).hasDerivAt
  have hφD : HasDerivAt φ (1 + p.1 * deriv (liftCircle L p.2.2) z) z := by
    rw [← deriv_shiftAx p z]
    exact ((contDiff_shiftAx p).differentiable (by norm_num) z).hasDerivAt
  have hComp := hgD.comp z hφD
  have hv1D : HasDerivAt (deriv (liftCircle L p.2.1)) (deriv (deriv (liftCircle L p.2.1)) z) z :=
    (((contDiff_succ_iff_deriv (n := 2)).mp p.2.1.val.property.1).2.2.differentiable
      (by norm_num) z).hasDerivAt
  have hψ1D : HasDerivAt (deriv (liftCircle L p.2.2)) (deriv (deriv (liftCircle L p.2.2)) z) z :=
    (((contDiff_succ_iff_deriv (n := 2)).mp p.2.2.val.property.1).2.2.differentiable
      (by norm_num) z).hasDerivAt
  have hZPos : 1 + p.1 * deriv (liftCircle L p.2.2) z ≠ 0 := (hp.2 z).ne'
  have hDenD : HasDerivAt (fun w => (1 + p.1 * deriv (liftCircle L p.2.2) w)⁻¹)
      (-(p.1 * deriv (deriv (liftCircle L p.2.2)) z) /
        (1 + p.1 * deriv (liftCircle L p.2.2) z) ^ 2) z := by
    have hLin : HasDerivAt (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w)
        (0 + p.1 * deriv (deriv (liftCircle L p.2.2)) z) z :=
      (hasDerivAt_const z 1).add (hψ1D.const_mul p.1)
    exact (hLin.inv hZPos).congr_deriv (by ring)
  have hProd := hv1D.mul hDenD
  have hEqDeriv : deriv g (φ z) * (1 + p.1 * deriv (liftCircle L p.2.2) z) =
      deriv (deriv (liftCircle L p.2.1)) z * (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ +
        deriv (liftCircle L p.2.1) z *
          (-(p.1 * deriv (deriv (liftCircle L p.2.2)) z) /
            (1 + p.1 * deriv (liftCircle L p.2.2) z) ^ 2) := by
    rw [hEq] at hComp
    exact hComp.unique hProd
  field_simp [hZPos] at hEqDeriv ⊢
  linarith

private theorem capillaryLoad_eq_at_meridian {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹)
    (hInvN3 : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormal3Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹ ^ 3)
    (z : ℝ) :
    let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
    let hZ := shiftProfileFun hL p hp.2
    let cap := liftField L (AppF.Lemma05StokesAgreement.capillaryLoad 1 hZ) y₀
    cap 0 = liftCircle L p.2.1 z * liftCircle L (capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p).1.val z ∧
      cap 1 = 0 ∧
      cap 2 = liftCircle L (capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p).2.val z := by
  intro y₀ hZ cap
  let x := meridianPointOfCircle 1 z
  let hxCl : x ∈ cylinderClosure := meridianPointOfCircle_mem_closure zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
  let s := deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)
  let N := Real.sqrt (1 + s ^ 2)
  have hN_pos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hN0 : (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ = N⁻¹ :=
    hInvN z
  have hN3 : (cyl1Val L α ℝ (invNormal3Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ = N⁻¹ ^ 3 :=
    hInvN3 z
  have hInvR : (cyl1Val L α ℝ (invRCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ =
      (liftCircle L p.2.1 z)⁻¹ := by
    obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_lower_bound_periodic hL
      p.2.1.val.property.1.continuous (liftCircle_periodic p.2.1) (fun w => hp.1 (w : AddCircle L))
    rw [invRCyl1_val_apply hL hα₀.le hα₁.le hc₀ hc₀_le]
    rfl
  have hInvZ : (cyl1Val L α ℝ (invZCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ =
      (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ := by
    have hPer : Function.Periodic (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) L := fun w => by
      have hEq : (fun ζ => liftCircle L p.2.2 (ζ + L)) = liftCircle L p.2.2 :=
        funext (liftCircle_periodic p.2.2)
      have hD : deriv (liftCircle L p.2.2) (w + L) = deriv (liftCircle L p.2.2) w := by
        simpa [deriv_comp_add_const] using congrFun (congrArg deriv hEq) w
      simp [hD]
    have hCont : Continuous (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) :=
      continuous_const.add (continuous_const.mul (p.2.2.val.property.1.continuous_deriv (by decide)))
    obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_pos_lower_bound_periodic hL hCont hPer hp.2
    rw [invZCyl1_val_apply hL hα₀.le hα₁.le hc₁ hc₁_le]
    rfl
  have hSlope : (cyl1Val L α ℝ (slopeCyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ = s := by
    dsimp only [slopeCyl1]
    rw [cyl1Mul_val_apply, vpCyl1_val_apply, hInvZ]
    change deriv (liftCircle L p.2.1) z * (1 + p.1 * deriv (liftCircle L p.2.2) z)⁻¹ = s
    exact (div_eq_mul_inv _ _).symm
  have hD2 : (cyl1Val L α ℝ (hpD2Cyl1 L α hL hα₀.le hα₁.le p)).val ⟨x, hxCl⟩ =
      deriv (deriv (liftCircle L hZ)) (shiftAx L p z) := by
    dsimp only [hpD2Cyl1]
    rw [map_sub, map_smul]
    have hSub : ∀ a b : PeriodicCyl0 L α ℝ,
        (a - b).val ⟨x, hxCl⟩ = a.val ⟨x, hxCl⟩ - b.val ⟨x, hxCl⟩ := fun _ _ => rfl
    have hSm : ∀ r : ℝ, ∀ a : PeriodicCyl0 L α ℝ,
        (r • a).val ⟨x, hxCl⟩ = r * a.val ⟨x, hxCl⟩ := fun _ _ => rfl
    rw [hSub, hSm]
    simp only [cyl1Mul_val_apply]
    rw [vppCyl1_val_apply, vpCyl1_val_apply, psiDeriv2Cyl1_val_apply, hInvZ]
    have hx2 : x.1 2 = z := rfl
    rw [hx2, deriv_deriv_shiftProfileFun hL p hp z]
    ring
  have hCurv : (cyl1Val L α ℝ (curvCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val ⟨x, hxCl⟩ =
      curvature hZ (shiftAx L p z) := by
    dsimp only [curvCyl1]
    rw [map_sub]
    have hSub : ∀ a b : PeriodicCyl0 L α ℝ,
        (a - b).val ⟨x, hxCl⟩ = a.val ⟨x, hxCl⟩ - b.val ⟨x, hxCl⟩ := fun _ _ => rfl
    rw [hSub, cyl1Mul_val_apply, cyl1Mul_val_apply, hInvR, hN0, hD2, hN3]
    change (liftCircle L p.2.1 z)⁻¹ * N⁻¹ -
        deriv (deriv (liftCircle L hZ)) (shiftAx L p z) * N⁻¹ ^ 3 =
      1 / (liftCircle L hZ (shiftAx L p z) * normalFactor (liftCircle L hZ) (shiftAx L p z)) -
        deriv (deriv (liftCircle L hZ)) (shiftAx L p z) /
          normalFactor (liftCircle L hZ) (shiftAx L p z) ^ 3
    have hH : liftCircle L hZ (shiftAx L p z) = liftCircle L p.2.1 z := by
      rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
    have hNF : normalFactor (liftCircle L hZ) (shiftAx L p z) = N := by
      rw [normalFactor, deriv_shiftProfileFun hL p hp z, ← div_eq_mul_inv]
    rw [hH, hNF]
    ring
  have hy0_eq : y₀ = WithLp.toLp 2 ![liftCircle L p.2.1 z, 0, shiftAx L p z] :=
    shiftChart_meridianPointOfCircle hL p hp z
  have hy0_2 : y₀ 2 = shiftAx L p z := by rw [hy0_eq]; rfl
  have hn₀ := outwardNormal_shiftChart_meridian hL p hp z
  have hCapEq : cap = (-1 * curvature hZ (shiftAx L p z)) •
      (N⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-s * N⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    have hNormEq : outwardNormal hZ (periodicProjection L y₀).1 (shiftAx L p z) =
        N⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (-s * N⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rw [← hy0_2]
      exact hn₀
    dsimp only [cap]
    rw [AppF.Lemma05StokesAgreement.liftField_capillaryLoad, hy0_2, hNormEq]
  have hPos : liftCircle L p.2.1 z ≠ 0 := (hp.1 (z : AddCircle L)).ne'
  have hCylNeg : ∀ a : PeriodicCyl0 L α ℝ, (-a).val ⟨x, hxCl⟩ = -a.val ⟨x, hxCl⟩ := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [capillaryLoad]
    rw [meridianTrace1CLM_apply, map_neg, hCylNeg]
    simp only [cyl1Mul_val_apply]
    rw [hInvR, hCurv, hN0]
    have h0 := congrArg (fun v : Cartesian => v 0) hCapEq
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.single_apply, PiLp.single_apply] at h0
    simp at h0
    rw [h0]
    field_simp [hPos]
  · have h1 := congrArg (fun v : Cartesian => v 1) hCapEq
    simpa [PiLp.single_apply] using h1
  · dsimp only [capillaryLoad]
    rw [meridianTrace1CLM_apply]
    simp only [cyl1Mul_val_apply]
    rw [hCurv, hSlope, hN0]
    have h2 := congrArg (fun v : Cartesian => v 2) hCapEq
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.single_apply, PiLp.single_apply] at h2
    simp at h2
    rw [h2]

private theorem traction_eq_of_meridian_eq {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α) (π : PresO2Space L α)
    {b : PeriodicSpace L → Cartesian}
    (hbEq : VelocityO2EquivariantOn (surface (shiftProfileFun hL p hp.2)) b)
    (hMer : ∀ z : ℝ,
      let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
      let hZ := shiftProfileFun hL p hp.2
      stress 1 (liftField L (pushShiftPres hL hα₀ hα₁ p hp π) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) (liftedClosedTube hZ) y₀)
        (outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)) = liftField L b y₀) :
    ∀ y ∈ liftedSurface (shiftProfileFun hL p hp.2),
      stress 1 (liftField L (pushShiftPres hL hα₀ hα₁ p hp π) y)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
          (liftedClosedTube (shiftProfileFun hL p hp.2)) y)
        (outwardNormal (shiftProfileFun hL p hp.2) (periodicProjection L y).1 (y 2)) =
          liftField L b y := by
  let hZ := shiftProfileFun hL p hp.2
  have hhZ : ContDiff ℝ 3 (liftCircle L hZ) := contDiff_shiftProfileFun hL p hp.2
  have hcZ : Continuous hZ := continuous_coinduced_dom.mpr hhZ.continuous
  have hpZ := shiftProfileFun_pos hL p hp
  intro y hy
  have hySurf : periodicProjection L y ∈ surface hZ := hy
  rw [surface_eq_radiusGraph hcZ hpZ] at hySurf
  change ‖(periodicProjection L y).1‖ = hZ (periodicProjection L y).2 at hySurf
  let z : ℝ := shiftAxInv hL p hp.2 (y 2)
  let y₀ := shiftChart hL p hp (meridianPointOfCircle 1 z)
  have hAxZ : shiftAx L p z = y 2 := shiftAx_shiftAxInv hL p hp.2 (y 2)
  have hr : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ = liftCircle L p.2.1 z := by
    calc
      ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ = liftCircle L hZ (y 2) := hySurf
      _ = liftCircle L hZ (shiftAx L p z) := by rw [hAxZ]
      _ = liftCircle L p.2.1 z := by rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
  let w : ℂ := ⟨y 0, y 1⟩
  have hwNorm : ‖w‖ = liftCircle L p.2.1 z := by
    have hSq : ‖w‖ ^ 2 = (liftCircle L p.2.1 z) ^ 2 := by
      have hrSq : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ^ 2 = (liftCircle L p.2.1 z) ^ 2 := by
        rw [hr]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hrSq
      rw [Complex.sq_norm, Complex.normSq_apply]
      change y 0 * y 0 + y 1 * y 1 = _
      simpa [pow_two] using hrSq
    exact (sq_eq_sq₀ (norm_nonneg _) (hp.1 (z : AddCircle L)).le).mp hSq
  have hwNe : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero] at hwNorm
    exact (hp.1 (z : AddCircle L)).ne' hwNorm.symm
  let θ : ℝ := Complex.arg w
  have hYEq : y = rotIso θ y₀ := by
    have hCos := Complex.cos_arg hwNe
    have hSin := Complex.sin_arg w
    have hy0_eq : y₀ = WithLp.toLp 2 ![liftCircle L p.2.1 z, 0, shiftAx L p z] :=
      shiftChart_meridianPointOfCircle hL p hp z
    have hWN : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hwNe
    ext i
    fin_cases i
    · simp only [rotIso_apply, rotateCartesian, hy0_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero]
      change y 0 = Real.cos θ * liftCircle L p.2.1.val z
      rw [← hwNorm, hCos]
      change y 0 = (y 0 / ‖w‖) * ‖w‖
      exact (div_mul_cancel₀ (y 0) hWN).symm
    · simp only [rotIso_apply, rotateCartesian, hy0_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero]
      change y 1 = Real.sin θ * liftCircle L p.2.1.val z
      rw [← hwNorm, hSin]
      change y 1 = (y 1 / ‖w‖) * ‖w‖
      exact (div_mul_cancel₀ (y 1) hWN).symm
    · simp [rotIso_apply, rotateCartesian, hy0_eq, hAxZ]
  have hy0_cl : y₀ ∈ liftedClosedTube hZ :=
    (shiftChart_mem_liftedClosedTube_iff hL p hp (meridianPointOfCircle 1 z)).mpr
      (meridianPointOfCircle_mem_closure zero_le_one le_rfl)
  have huEq := pushShiftVel_velocityO2EquivariantOn hL hα₀ hα₁ p hp u
  have hpEq := pushShiftPres_scalarO2InvariantOn hL hα₀ hα₁ p hp π
  have hDiff : DifferentiableWithinAt ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
      (liftedClosedTube hZ) (rotIso θ y₀) := by
    let : Fact (0 < L) := ⟨hL⟩
    obtain ⟨J, hVal, _, _, _⟩ := hasClosedTubeHolder_pushPeriodicField hhZ hpZ (by norm_num : 2 ≤ 2)
      hα₀ hα₁ |>.choose_spec.2
      (cyl2ToTube2 (compAxVelO2 hL hα₀ hα₁ (contDiff_shiftAxInv hL p hp.2)
        (shiftAxInv_add_L hL p hp.2) u).toSub.val) |>.1
    have hyRotCl : rotIso θ y₀ ∈ liftedClosedTube hZ :=
      (rotIso_mem_liftedClosedTube_iff hcZ hpZ θ y₀).mpr hy0_cl
    exact (contDiffOn_one_of_closedPatchJets hcZ (hhZ.of_le (by norm_num)) hpZ (by norm_num)
      J hVal).differentiableOn one_ne_zero (rotIso θ y₀) hyRotCl
  have hDu := fderivWithin_liftedClosedTube_conj (hhZ.of_le (by norm_num)) hpZ (rotIso θ)
    (rotIso_mem_liftedClosedTube_iff hcZ hpZ θ) hy0_cl hDiff
    (fun q hq => liftField_velocityO2_rot huEq θ hq)
  have hPr := liftField_scalarO2_rot hpEq θ hy0_cl
  have hnRot : outwardNormal hZ (periodicProjection L (rotIso θ y₀)).1 ((rotIso θ y₀) 2) =
      rotIso θ (outwardNormal hZ (periodicProjection L y₀).1 (y₀ 2)) := by
    have h2 : (rotIso θ y₀) 2 = y₀ 2 := rfl
    ext i; fin_cases i <;>
      simp [outwardNormal, periodicProjection, rotIso_apply, rotateCartesian] <;> ring
  have hbRot : liftField L b (rotIso θ y₀) = rotIso θ (liftField L b y₀) := by
    have hy0Surf : periodicProjection L y₀ ∈ surface hZ := by
      rw [surface_eq_radiusGraph hcZ hpZ]
      change ‖(periodicProjection L y₀).1‖ = hZ (periodicProjection L y₀).2
      have hy0_eq : y₀ = WithLp.toLp 2 ![liftCircle L p.2.1 z, 0, shiftAx L p z] :=
        shiftChart_meridianPointOfCircle hL p hp z
      have h2 : y₀ 2 = shiftAx L p z := by rw [hy0_eq]; rfl
      have hNorm : ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ = liftCircle L p.2.1 z := by
        have hSq : ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ ^ 2 = (liftCircle L p.2.1 z) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change (y₀ 0) ^ 2 + (y₀ 1) ^ 2 = (liftCircle L p.2.1 z) ^ 2
          rw [hy0_eq]
          simp [pow_two]
        exact (sq_eq_sq₀ (norm_nonneg _) (hp.1 (z : AddCircle L)).le).mp hSq
      change ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ = liftCircle L hZ (y₀ 2)
      rw [h2, liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
      exact hNorm
    have hProjRot : periodicProjection L (rotIso θ y₀) =
        (rotateTransverse θ (periodicProjection L y₀).1, (periodicProjection L y₀).2) := by
      apply Prod.ext
      · ext k; fin_cases k <;> rfl
      · simp [periodicProjection, rotIso_apply, rotateCartesian]
    change b (periodicProjection L (rotIso θ y₀)) = rotateCartesian θ (b (periodicProjection L y₀))
    rw [hProjRot]
    exact (hbEq (periodicProjection L y₀) hy0Surf).1 θ
  have hConjId : (rotIso θ).symm.toContinuousLinearMap.comp
      (((rotIso θ).toContinuousLinearMap.comp
        ((fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
          (liftedClosedTube hZ) y₀).comp (rotIso θ).symm.toContinuousLinearMap)).comp
        (rotIso θ).toContinuousLinearMap) =
      fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u)) (liftedClosedTube hZ) y₀ := by
    apply ContinuousLinearMap.ext
    intro v
    change (rotIso θ).symm ((rotIso θ) (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀ hα₁ p hp u))
      (liftedClosedTube hZ) y₀ ((rotIso θ).symm ((rotIso θ) v)))) = _
    rw [(rotIso θ).symm_apply_apply, (rotIso θ).symm_apply_apply]
  rw [hYEq, hPr, hDu, hnRot, stress_conj, hbRot, hConjId]
  exact congrArg (rotIso θ) (hMer z)

private theorem intervalIntegral_swap_cylBox {L : ℝ} (hL : 0 < L)
    (G : ℝ × (ℝ × ℝ) → ℝ)
    (hGC : ContinuousOn G (univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1))) :
    (∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, G (z, θ, s)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..L, G (z, θ, s) := by
  let μz : Measure ℝ := volume.restrict (Ioc (0 : ℝ) L)
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hBox : IsCompact (Icc (0 : ℝ) L ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hInt : Integrable G (μz.prod (μθ.prod μs)) := by
    have hSub : Ioc (0 : ℝ) L ×ˢ (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) ⊆
        Icc (0 : ℝ) L ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hMono : Icc (0 : ℝ) L ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) ⊆
        univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      prod_mono (subset_univ _) Subset.rfl
    have hOn : IntegrableOn G (Ioc (0 : ℝ) L ×ˢ (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1))
        volume :=
      ((hGC.mono hMono).integrableOn_compact hBox).mono_set hSub
    rwa [Measure.prod_restrict, Measure.prod_restrict]
  have hLHS : (∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, G (z, θ, s)) =
      ∫ q, G q ∂(μz.prod (μθ.prod μs)) := by
    rw [intervalIntegral.integral_of_le hL.le]
    have h1 : (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, G (z, θ, s)) =
        fun z => ∫ p, G (z, p) ∂(μθ.prod μs) := by
      ext z
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hIntθs : Integrable (fun p : ℝ × ℝ => G (z, p)) (μθ.prod μs) := by
        have hSubθs : Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1 ⊆
            Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1 :=
          prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
        have hBoxθs : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
          isCompact_Icc.prod isCompact_Icc
        have hContθs : ContinuousOn (fun p : ℝ × ℝ => G (z, p))
            (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
          hGC.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun p hp' => ⟨mem_univ z, hp'⟩)
        have hOnθs : IntegrableOn (fun p : ℝ × ℝ => G (z, p))
            (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) volume :=
          (hContθs.integrableOn_compact hBoxθs).mono_set hSubθs
        rwa [Measure.prod_restrict]
      rw [integral_prod _ hIntθs]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      exact intervalIntegral.integral_of_le zero_le_one
    rw [h1, ← integral_prod _ hInt]
  have hRHS : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..L, G (z, θ, s)) =
      ∫ q, G q ∂(μz.prod (μθ.prod μs)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h2 : (fun θ => ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..L, G (z, θ, s)) =
        fun θ => ∫ s, (∫ z, G (z, θ, s) ∂μz) ∂μs := by
      ext θ
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      exact intervalIntegral.integral_of_le hL.le
    rw [h2, ← integral_prod _ hInt.integral_prod_right]
    have hSwap1 : (∫ p : ℝ × ℝ, ∫ z : ℝ, G (z, p) ∂μz ∂(μθ.prod μs)) =
        ∫ q, (G ∘ Prod.swap) q ∂((μθ.prod μs).prod μz) :=
      (integral_prod (G ∘ Prod.swap) hInt.swap).symm
    have hSwap2 : ∫ q, (G ∘ Prod.swap) q ∂((μθ.prod μs).prod μz) =
        ∫ z : ℝ, ∫ p : ℝ × ℝ, G (z, p) ∂(μθ.prod μs) ∂μz :=
      integral_prod_symm (G ∘ Prod.swap) hInt.swap
    rw [hSwap1, hSwap2, ← integral_prod _ hInt]
  exact hLHS.trans hRHS.symm

private theorem jacDetCyl1_eval {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p)).val x =
      (liftCircle L p.2.1 (x.1 2)) ^ 2 * (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2)) := by
  dsimp only [jacDetCyl1]
  rw [cyl1Mul_val_apply, cyl1Mul_val_apply, vCyl1_val_apply, zDerivCyl1_val_apply]
  ring

private theorem axialIntegral_integrand_eq {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (u : VelO2Space L α)
    (θ z s : ℝ) (hsIcc : s ∈ Icc (0 : ℝ) 1) :
    let hZ := shiftProfileFun hL p hp.2
    let hOne : AddCircle L → ℝ := fun _ => (1 : ℝ)
    let F0 : PeriodicCyl0 L α ℝ :=
      periodicCylSMulCLM L α ℝ
        (cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p))
        ((periodicCyl0CompCLM L α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))
          (cyl2Val L α Cartesian u.toSub.val))
    (s * (liftCircle L hZ (shiftAx L p z)) ^ 2 *
        liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
          (S07.Lemma02ClassicalWeak.cylMap hZ θ (shiftAx L p z) s) 2) *
        (1 + p.1 * deriv (liftCircle L p.2.2) z) =
      s * (liftCircle L hOne z) ^ 2 *
        F0.val.toCartesian (S07.Lemma02ClassicalWeak.cylMap hOne θ z s) := by
  let : Fact (0 < L) := ⟨hL⟩
  intro hZ hOne F0
  have hOneZ : liftCircle L hOne z = 1 := rfl
  have hCylEq : ∀ (h : AddCircle L → ℝ) (θ z s : ℝ),
      S07.Lemma02ClassicalWeak.cylMap h θ z s =
        WithLp.toLp 2 ![s * liftCircle L h z * Real.cos θ, s * liftCircle L h z * Real.sin θ, z] :=
    fun _ _ _ _ => rfl
  have hPtMem : S07.Lemma02ClassicalWeak.cylMap hOne θ z s ∈ cylinderClosure := by
    rw [mem_cylinderClosure_iff]
    have hEq : S07.Lemma02ClassicalWeak.cylMap hOne θ z s = WithLp.toLp 2
        ![s * 1 * Real.cos θ, s * 1 * Real.sin θ, z] := hCylEq hOne θ z s
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hsIcc.1, hsIcc.2]
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (S07.Lemma02ClassicalWeak.cylMap hOne θ z s 0) ^ 2 +
      (S07.Lemma02ClassicalWeak.cylMap hOne θ z s 1) ^ 2 ≤ 1 ^ 2
    rw [hEq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
        = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 ^ 2 := by linarith
  have hPtEq : S07.Lemma02ClassicalWeak.cylMap hZ θ (shiftAx L p z) s =
      shiftChart hL p hp (S07.Lemma02ClassicalWeak.cylMap hOne θ z s) := by
    have hH : liftCircle L hZ (shiftAx L p z) = liftCircle L p.2.1 z := by
      rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
    rw [hCylEq, hCylEq]
    ext i
    fin_cases i
    · simp [shiftChart_apply, hH, hOneZ]; ring
    · simp [shiftChart_apply, hH, hOneZ]; ring
    · simp [shiftChart_apply]
  have hV : liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
        (S07.Lemma02ClassicalWeak.cylMap hZ θ (shiftAx L p z) s) 2 =
      ((cyl2Val L α Cartesian u.toSub.val).val
        ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩) 2 := by
    rw [hPtEq, liftField_pushShiftVel hL hα₀ hα₁ p hp u hPtMem]
  have hH : liftCircle L hZ (shiftAx L p z) = liftCircle L p.2.1 z := by
    rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
  have hJac := jacDetCyl1_eval hL hα₀ hα₁ p ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩
  have hC2 : (S07.Lemma02ClassicalWeak.cylMap hOne θ z s) 2 = z := rfl
  rw [hC2] at hJac
  have hF0 : F0.val.toCartesian (S07.Lemma02ClassicalWeak.cylMap hOne θ z s) =
      ((cyl2Val L α Cartesian u.toSub.val).val
          ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩) 2 *
        ((liftCircle L p.2.1 z) ^ 2 * (1 + p.1 * deriv (liftCircle L p.2.2) z)) := by
    rw [CylinderHolder.toCartesian_apply_mem _ hPtMem]
    have hF0Eq : F0.val ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩ =
        (cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p)).val
            ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩ *
          ((cyl2Val L α Cartesian u.toSub.val).val
            ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩ 2) := by
      dsimp only [F0]
      rw [periodicCylSMulCLM_apply, periodicCyl0CompCLM_apply]
      rfl
    have hMul : ((cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p)).val
          ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩) *
        ((cyl2Val L α Cartesian u.toSub.val).val
          ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩ 2) =
        ((cyl2Val L α Cartesian u.toSub.val).val
          ⟨S07.Lemma02ClassicalWeak.cylMap hOne θ z s, hPtMem⟩ 2) *
        ((liftCircle L p.2.1 z) ^ 2 * (1 + p.1 * deriv (liftCircle L p.2.2) z)) := by
      rw [hJac, mul_comm]
    exact hF0Eq.trans hMul
  rw [hV, hH, hF0, hOneZ]
  ring

private theorem axialIntegral_pushShiftVel {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α) :
    (∫ y in fundamentalTube (shiftProfileFun hL p hp.2),
        liftField L (pushShiftVel hL hα₀ hα₁ p hp sol.1) y 2) =
      stokesAxOp L α hL hα₀ hα₁ p sol := by
  let : Fact (0 < L) := ⟨hL⟩
  rcases sol with ⟨u, π, ℓ⟩
  let hZ := shiftProfileFun hL p hp.2
  have hhZ := contDiff_shiftProfileFun hL p hp.2
  have hcZ : Continuous hZ := continuous_coinduced_dom.mpr hhZ.continuous
  have hpZ := shiftProfileFun_pos hL p hp
  have huCont : ContinuousOn (fun y => liftField L (pushShiftVel hL hα₀ hα₁ p hp u) y 2)
      (liftedClosedTube hZ) := by
    have huH := hasClosedTubeHolder_pushShiftVel hα₀ hα₁ p hp u
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      (continuousOn_liftedClosedTube_of_hasClosedTubeHolder hcZ hpZ huH)
  rw [S07.Lemma02ClassicalWeak.integral_fundamentalTube_eq_cylMap (hhZ.of_le (by decide)) hpZ huCont]
  let hOne : AddCircle L → ℝ := fun _ => (1 : ℝ)
  have hhOne : ContDiff ℝ 1 (liftCircle L hOne) := contDiff_const
  have hpOne : ∀ z, 0 < hOne z := fun _ => one_pos
  let F0 : PeriodicCyl0 L α ℝ :=
    periodicCylSMulCLM L α ℝ
      (cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p))
      ((periodicCyl0CompCLM L α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))
        (cyl2Val L α Cartesian u.toSub.val))
  have hCl : liftedClosedTube hOne = cylinderClosure := by
    ext x
    change periodicProjection L x ∈ closure (tube hOne) ↔ x ∈ cylinderClosure
    rw [mem_closure_tube_iff (h := hOne) continuous_const hpOne, mem_cylinderClosure_iff]
    rfl
  have hAxCont : ContinuousOn F0.val.toCartesian (liftedClosedTube hOne) := by
    rw [hCl]; exact F0.val.continuousOn_toCartesian
  have hCylEq : ∀ (h : AddCircle L → ℝ) (θ z s : ℝ),
      S07.Lemma02ClassicalWeak.cylMap h θ z s =
        WithLp.toLp 2 ![s * liftCircle L h z * Real.cos θ, s * liftCircle L h z * Real.sin θ, z] :=
    fun _ _ _ _ => rfl
  have hStAx : stokesAxOp L α hL hα₀ hα₁ p (u, π, ℓ) =
      ∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
        s * (liftCircle L hOne z) ^ 2 *
          F0.val.toCartesian (S07.Lemma02ClassicalWeak.cylMap hOne θ z s) := by
    rw [← S07.Lemma02ClassicalWeak.integral_fundamentalTube_eq_cylMap hhOne hpOne hAxCont]
    dsimp only [stokesAxOp]
    rw [liftBilinBoth_apply]
    dsimp only [axIntegralCLM]
    refine setIntegral_congr_fun (measurableSet_fundamentalTube continuous_const) fun y _ => ?_
    rfl
  rw [hStAx]
  let gZ (q : ℝ × (ℝ × ℝ)) : ℝ :=
    q.2.2 * (liftCircle L hZ q.1) ^ 2 *
      liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
        (S07.Lemma02ClassicalWeak.cylMap hZ q.2.1 q.1 q.2.2) 2
  have hCylMem : ∀ θ z s, s ∈ Icc (0 : ℝ) 1 →
      S07.Lemma02ClassicalWeak.cylMap hZ θ z s ∈ liftedClosedTube hZ := by
    intro θ z s hs
    rw [mem_liftedClosedTube_iff_definingFunction_le hcZ hpZ, tubeDefiningFunction, hCylEq, sub_nonpos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    calc
      (s * liftCircle L hZ z * Real.cos θ) ^ 2 + (s * liftCircle L hZ z * Real.sin θ) ^ 2
        = (s ^ 2) * (liftCircle L hZ z) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 * (liftCircle L hZ z) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 * (liftCircle L hZ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
      _ = (liftCircle L hZ z) ^ 2 := one_mul _
  have hcL_hZ : Continuous (liftCircle L hZ) := hhZ.continuous
  have hCylCont : Continuous
      (fun q : ℝ × (ℝ × ℝ) => S07.Lemma02ClassicalWeak.cylMap hZ q.2.1 q.1 q.2.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((continuous_snd.snd.mul (hcL_hZ.comp continuous_fst)).mul
        (Real.continuous_cos.comp continuous_snd.fst))
    · exact ((continuous_snd.snd.mul (hcL_hZ.comp continuous_fst)).mul
        (Real.continuous_sin.comp continuous_snd.fst))
    · exact continuous_fst
  have hgZCont : ContinuousOn gZ (univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)) := by
    have hU : ContinuousOn
        (fun q : ℝ × (ℝ × ℝ) =>
          liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
            (S07.Lemma02ClassicalWeak.cylMap hZ q.2.1 q.1 q.2.2) 2)
        (univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)) :=
      huCont.comp hCylCont.continuousOn (fun q hq => hCylMem q.2.1 q.1 q.2.2 hq.2.2)
    exact (continuousOn_snd.snd.mul ((hcL_hZ.comp continuous_fst).pow 2).continuousOn).mul hU
  have hPerθs : ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
      Function.Periodic (fun ζ => gZ (ζ, θ, s)) L := by
    intro θ s _ ζ
    dsimp only [gZ]
    have hHPer := liftCircle_periodic hZ ζ
    have hPt : S07.Lemma02ClassicalWeak.cylMap hZ θ (ζ + L) s =
        S07.Lemma02ClassicalWeak.cylMap hZ θ ζ s + L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rw [hCylEq, hCylEq]
      ext i; fin_cases i <;> simp [hHPer]
    have hProj : periodicProjection L (S07.Lemma02ClassicalWeak.cylMap hZ θ ζ s +
        L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        periodicProjection L (S07.Lemma02ClassicalWeak.cylMap hZ θ ζ s) := by
      apply Prod.ext
      · ext k; fin_cases k <;> simp [periodicProjection]
      · simp only [periodicProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one]
        exact QuotientAddGroup.eq_iff_sub_mem.2 (by
          refine AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩
          simp)
    have hLF : liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
          (S07.Lemma02ClassicalWeak.cylMap hZ θ (ζ + L) s) =
        liftField L (pushShiftVel hL hα₀ hα₁ p hp u)
          (S07.Lemma02ClassicalWeak.cylMap hZ θ ζ s) := by
      change pushShiftVel hL hα₀ hα₁ p hp u
          (periodicProjection L (S07.Lemma02ClassicalWeak.cylMap hZ θ (ζ + L) s)) = _
      rw [hPt, hProj]
      rfl
    rw [hHPer, hLF]
  let g1 (q : ℝ × (ℝ × ℝ)) : ℝ :=
    q.2.2 * (liftCircle L hOne q.1) ^ 2 *
      F0.val.toCartesian (S07.Lemma02ClassicalWeak.cylMap hOne q.2.1 q.1 q.2.2)
  have hCyl1Mem : ∀ θ z s, s ∈ Icc (0 : ℝ) 1 →
      S07.Lemma02ClassicalWeak.cylMap hOne θ z s ∈ liftedClosedTube hOne := by
    intro θ z s hs
    rw [hCl, mem_cylinderClosure_iff]
    have hEq : S07.Lemma02ClassicalWeak.cylMap hOne θ z s = WithLp.toLp 2
        ![s * 1 * Real.cos θ, s * 1 * Real.sin θ, z] := hCylEq hOne θ z s
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (S07.Lemma02ClassicalWeak.cylMap hOne θ z s 0) ^ 2 +
      (S07.Lemma02ClassicalWeak.cylMap hOne θ z s 1) ^ 2 ≤ 1 ^ 2
    rw [hEq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
        = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 ^ 2 := by linarith
  have hCyl1Cont : Continuous
      (fun q : ℝ × (ℝ × ℝ) => S07.Lemma02ClassicalWeak.cylMap hOne q.2.1 q.1 q.2.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((continuous_snd.snd.mul continuous_const).mul
        (Real.continuous_cos.comp continuous_snd.fst))
    · exact ((continuous_snd.snd.mul continuous_const).mul
        (Real.continuous_sin.comp continuous_snd.fst))
    · exact continuous_fst
  have hg1Cont : ContinuousOn g1 (univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)) :=
    (continuousOn_snd.snd.mul ((hhOne.continuous.comp continuous_fst).pow 2).continuousOn).mul
      (hAxCont.comp hCyl1Cont.continuousOn
        (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)) =>
          hCyl1Mem q.2.1 q.1 q.2.2 hq.2.2))
  rw [intervalIntegral_swap_cylBox hL gZ hgZCont, intervalIntegral_swap_cylBox hL g1 hg1Cont]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hθIcc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    simpa [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
  have hContZ : Continuous (fun ζ => gZ (ζ, θ, s)) := by
    rw [← continuousOn_univ]
    exact hgZCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun ζ _ => ⟨mem_univ ζ, hθIcc, hsIcc⟩)
  have hPerInt : (∫ ζ in (0 : ℝ)..L, gZ (ζ, θ, s)) =
      ∫ ζ in (shiftAx L p 0)..(shiftAx L p L), gZ (ζ, θ, s) := by
    have hShL : shiftAx L p L = shiftAx L p 0 + L := by simpa using shiftAx_add_L p 0
    have hPer := (hPerθs θ s hsIcc).intervalIntegral_add_eq 0 (shiftAx L p 0)
    rw [zero_add] at hPer
    rw [hShL]
    exact hPer
  rw [hPerInt]
  have hDiffAx : ∀ z ∈ Ioo (min (0 : ℝ) L) (max (0 : ℝ) L),
      HasDerivWithinAt (shiftAx L p) (1 + p.1 * deriv (liftCircle L p.2.2) z) (Ioi z) z := fun z _ => by
    rw [← deriv_shiftAx p z]
    exact ((contDiff_shiftAx p).differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt
  have hContAx' : ContinuousOn (fun z => 1 + p.1 * deriv (liftCircle L p.2.2) z) (uIcc (0 : ℝ) L) :=
    (continuous_const.add (continuous_const.mul
      (p.2.2.val.property.1.continuous_deriv (by decide)))).continuousOn
  rw [← intervalIntegral.integral_comp_mul_deriv'' ((contDiff_shiftAx p).continuous.continuousOn)
    hDiffAx hContAx' hContZ.continuousOn]
  refine intervalIntegral.integral_congr fun z _ => ?_
  exact axialIntegral_integrand_eq hL hα₀ hα₁ p hp u θ z s hsIcc

private theorem pushShift_isAugmentedStokesSolution {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (p : Param L α) (hp : ParamValid L α p) (sol : SolSpace L α)
    (fMom : ForceO2Space L α) (gDiv : DivO2Space L α)
    (b : PeriodicSpace L → Cartesian) (c : ℝ)
    (hbEq : VelocityO2EquivariantOn (surface (shiftProfileFun hL p hp.2)) b)
    (hInvN : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
          (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹)
    (hMom : stokesMomOp L α hL hα₀.le hα₁.le p sol = fMom)
    (hDiv : stokesDivOp L α hL hα₀.le hα₁.le p sol = gDiv)
    (hAx : stokesAxOp L α hL hα₀.le hα₁.le p sol = c)
    (hMer : ∀ z : ℝ,
      liftCircle L p.2.1 z * liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).1.val z =
        liftField L b (shiftChart hL p hp (meridianPointOfCircle 1 z)) 0 ∧
      (0 : ℝ) = liftField L b (shiftChart hL p hp (meridianPointOfCircle 1 z)) 1 ∧
      liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p sol).2.val z =
        liftField L b (shiftChart hL p hp (meridianPointOfCircle 1 z)) 2) :
    let hZ := shiftProfileFun hL p hp.2
    let hhZ := contDiff_shiftProfileFun hL p hp.2
    let hpZ := shiftProfileFun_pos hL p hp
    let hτ := contDiff_shiftAxInv hL p hp.2
    let hτP := shiftAxInv_add_L hL p hp.2
    let fPush : Velocity L :=
      pushPeriodicField L hZ hhZ hpZ (cyl0ToTube0 (compAxCyl0 hL hα₀.le (hτ.of_le (by norm_num))
        hτP fMom.toSub.val))
    let dPush : Pressure L :=
      pushPeriodicField L hZ hhZ hpZ (cyl1ToTube1 (compAxPresO2 hL hα₀.le hα₁.le
        (hτ.of_le (by norm_num)) hτP gDiv).toSub.val)
    IsAugmentedStokesSolution 1 hZ fPush dPush b c
      (pushShiftVel hL hα₀.le hα₁.le p hp sol.1)
      (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) sol.2.2 := by
  let : Fact (0 < L) := ⟨hL⟩
  intro hZ hhZ hpZ hτ hτP fPush dPush
  have hcZ : Continuous hZ := continuous_coinduced_dom.mpr hhZ.continuous
  have huH : HasClosedTubeHolder L hZ 2 α (pushShiftVel hL hα₀.le hα₁.le p hp sol.1) :=
    hasClosedTubeHolder_pushShiftVel hα₀.le hα₁.le p hp sol.1
  have hpH : HasClosedTubeHolder L hZ 1 α (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1) :=
    (hasClosedTubeHolder_pushPeriodicField hhZ hpZ (by norm_num : 1 ≤ 2) hα₀.le hα₁.le).choose_spec.2
      _ |>.1
  have hpCl : ContinuousOn (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1))
      (liftedClosedTube hZ) :=
    continuousOn_liftedClosedTube_of_hasClosedTubeHolder hcZ hpZ hpH
  obtain ⟨Ju, hJuVal, _⟩ := huH
  obtain ⟨Jp, _hJpVal, _⟩ := hpH
  have huInt : ContDiffOn ℝ 2 (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
      (liftedTube hZ) :=
    contDiffOn_pushShiftVel_tube hL hα₀.le hα₁.le p hp sol.1
  have huCl : ContDiffOn ℝ 1 (liftField L (pushShiftVel hL hα₀.le hα₁.le p hp sol.1))
      (liftedClosedTube hZ) :=
    contDiffOn_one_of_closedPatchJets hcZ (hhZ.of_le (by norm_num)) hpZ (by norm_num) Ju hJuVal
  have hpInt : ContDiffOn ℝ 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p hp sol.2.1))
      (liftedTube hZ) :=
    Jp.contDiffOn
  refine
    { velocityInterior := huInt
      velocityClosure := huCl
      pressureInterior := hpInt
      pressureClosure := hpCl
      velocityEquivariant := pushShiftVel_velocityO2EquivariantOn hL hα₀.le hα₁.le p hp sol.1
      pressureInvariant := pushShiftPres_scalarO2InvariantOn hL hα₀.le hα₁.le p hp sol.2.1
      momentum := fun y hy => by
        let x := (shiftChart hL p hp).symm y
        have hx : x ∈ cylinderTube := (shiftChart_mem_liftedTube_iff hL p hp x).mp (by
          simpa [x] using hy)
        have hyEq : y = shiftChart hL p hp x := ((shiftChart hL p hp).apply_symm_apply y).symm
        rw [hyEq, stokesMomOp_eq_at_interior hL hα₀.le hα₁.le p hp sol hx, hMom]
        have hxCl := subset_cylinderClosure_of_mem_tube hx
        have hAxCl : axialShiftHomeo hL p hp.2 x ∈ cylinderClosure :=
          (axialShiftHomeo_mem_cylinderClosure_iff hL p hp.2 x).mpr hxCl
        have hGCl : graphMap hZ hhZ.continuous hpZ (axialShiftHomeo hL p hp.2 x) ∈
            liftedClosedTube hZ :=
          (graphMap_mem_liftedClosedTube_iff hhZ.continuous hpZ _).mpr hAxCl
        have hfEq : liftField L fPush (shiftChart hL p hp x) = fMom.toSub.val.val ⟨x, hxCl⟩ := by
          dsimp only [fPush, shiftChart, Homeomorph.trans_apply]
          rw [liftField_pushPeriodicField hhZ hpZ _ hGCl, tubeVal_cyl0ToTube0, compAxCyl0_apply]
          refine congrArg fMom.toSub.val.val (Subtype.ext ?_)
          dsimp only
          rw [(graphMap hZ hhZ.continuous hpZ).symm_apply_apply]
          ext i; fin_cases i <;> simp [axTrans, axialShiftHomeo]
        rw [hfEq]
      incompressible := fun y hy => by
        let x := (shiftChart hL p hp).symm y
        have hx : x ∈ cylinderTube := (shiftChart_mem_liftedTube_iff hL p hp x).mp (by
          simpa [x] using hy)
        have hyEq : y = shiftChart hL p hp x := ((shiftChart hL p hp).apply_symm_apply y).symm
        rw [hyEq, stokesDivOp_eq_at_interior hL hα₀.le hα₁.le p hp sol hx, hDiv]
        have hxCl := subset_cylinderClosure_of_mem_tube hx
        have hAxCl : axialShiftHomeo hL p hp.2 x ∈ cylinderClosure :=
          (axialShiftHomeo_mem_cylinderClosure_iff hL p hp.2 x).mpr hxCl
        have hGCl : graphMap hZ hhZ.continuous hpZ (axialShiftHomeo hL p hp.2 x) ∈
            liftedClosedTube hZ :=
          (graphMap_mem_liftedClosedTube_iff hhZ.continuous hpZ _).mpr hAxCl
        have hdEq : liftField L dPush (shiftChart hL p hp x) =
            (cyl1Val L α ℝ gDiv.toSub.val).val ⟨x, hxCl⟩ := by
          dsimp only [dPush, shiftChart, Homeomorph.trans_apply]
          rw [liftField_pushPeriodicField hhZ hpZ _ hGCl, tubeVal_cyl1ToTube1]
          refine congrArg (cyl1Val L α ℝ gDiv.toSub.val).val (Subtype.ext ?_)
          dsimp only
          rw [(graphMap hZ hhZ.continuous hpZ).symm_apply_apply]
          ext i; fin_cases i <;> simp [axTrans, axialShiftHomeo]
        rw [hdEq]
      traction := traction_eq_of_meridian_eq hL hα₀.le hα₁.le p hp sol.1 sol.2.1 hbEq fun z => by
        obtain ⟨h0, h1, h2⟩ :=
          stokesWallOp_eq_at_meridian hL hα₀ hα₁ v₀ ψ₀ p hp sol hInvN z
        obtain ⟨hb0, hb1, hb2⟩ := hMer z
        ext i; fin_cases i
        · exact h0.trans hb0
        · exact h1.trans hb1
        · exact h2.trans hb2
      axialIntegral := by
        rw [← hAx]
        exact axialIntegral_pushShiftVel hL hα₀.le hα₁.le p hp sol }

private theorem periodicCyl1_eq_zero_of_val {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : PeriodicCyl1 L α F}
    (h : ∀ x : ↥cylinderClosure, (cyl1ValCLM L α F u).val x = 0) : u = 0 := by
  have hu1 : u.val.1 = 0 := Subtype.ext (CylinderHolder.ext fun x => h x)
  have hu2 : u.val.2 = 0 := by
    apply Subtype.ext; apply CylinderHolder.ext; intro ⟨x, hxCl⟩
    have hEqTube : EqOn u.val.2.val.toCartesian (fun _ : Cartesian => (0 : Cartesian →L[ℝ] F))
        cylinderTube := fun y hy => by
      have hFd := u.property y hy
      have hZero : HasFDerivAt u.val.1.val.toCartesian (0 : Cartesian →L[ℝ] F) y := by
        refine (hasFDerivAt_const (0 : F) y).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
        have hzCl := subset_cylinderClosure_of_mem_tube hz
        rw [CylinderHolder.toCartesian_apply_mem _ hzCl]
        exact h ⟨z, hzCl⟩
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
        hFd.unique hZero]
    have hOn := hEqTube.of_subset_closure u.val.2.val.continuousOn_toCartesian continuousOn_const
      (fun _ hy => subset_cylinderClosure_of_mem_tube hy) Subset.rfl
    have hVal := hOn hxCl
    rw [CylinderHolder.toCartesian_apply_mem _ hxCl] at hVal
    exact hVal
  exact Subtype.ext (Prod.ext hu1 hu2)

private theorem cyl1_eq_of_val {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Cyl1 L α F}
    (h : ∀ x : ↥cylinderClosure, (cyl1Val L α F u).val x = (cyl1Val L α F v).val x) : u = v := by
  apply SubspaceWrap.ext
  apply sub_eq_zero.mp
  apply periodicCyl1_eq_zero_of_val (u := u.toSub - v.toSub)
  intro x
  change (cyl1Val L α F u).val x - (cyl1Val L α F v).val x = 0
  rw [h x, sub_self]

private theorem cyl2_eq_zero_of_val {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Cyl2 L α F}
    (h : ∀ x : ↥cylinderClosure, (cyl2Val L α F u).val x = 0) : u = 0 := by
  apply SubspaceWrap.ext; apply Subtype.ext
  have hu1 : u.toSub.val.1 = 0 := by
    refine cyl1_eq_of_val fun x => ?_
    exact h x
  have hu2 : u.toSub.val.2 = 0 := by
    apply Subtype.ext; apply CylinderHolder.ext; intro ⟨x, hxCl⟩
    have hEqTube : EqOn u.toSub.val.2.val.toCartesian
        (fun _ : Cartesian => (0 : Cartesian →L[ℝ] Cartesian →L[ℝ] F))
        cylinderTube := fun y hy => by
      have hFd := u.toSub.property y hy
      rw [hu1, map_zero] at hFd
      have hZero : HasFDerivAt (0 : PeriodicCyl0 L α (Cartesian →L[ℝ] F)).val.toCartesian
          (0 : Cartesian →L[ℝ] Cartesian →L[ℝ] F) y := by
        refine (hasFDerivAt_const (0 : Cartesian →L[ℝ] F) y).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz)]
        rfl
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
        hFd.unique hZero]
    have hOn := hEqTube.of_subset_closure u.toSub.val.2.val.continuousOn_toCartesian
      continuousOn_const (fun _ hy => subset_cylinderClosure_of_mem_tube hy) Subset.rfl
    have hVal := hOn hxCl
    rw [CylinderHolder.toCartesian_apply_mem _ hxCl] at hVal
    exact hVal
  exact Prod.ext hu1 hu2

private theorem stokesOp_surj_mom {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hp₀ : ParamValid L α ((0 : ℝ), v₀, ψ₀))
    (hZ₀ : shiftProfileFun hL ((0 : ℝ), v₀, ψ₀) hp₀.2 = v₀.val)
    (hhZ₀ : ContDiff ℝ 3 (liftCircle L v₀.val))
    (hcZ₀ : Continuous v₀.val)
    (hShift₀ : ∀ x : Cartesian, shiftChart hL ((0 : ℝ), v₀, ψ₀) hp₀ x =
      graphMap v₀.val hhZ₀.continuous hv₀ x)
    (fMom : ForceO2Space L α)
    (fPhys : Velocity L) (dPhys : Pressure L) (bPhys : PeriodicSpace L → Cartesian) (c : ℝ)
    (uSol : Velocity L) (pSol : Pressure L) (ℓSol : ℝ)
    (hAugSol : IsAugmentedStokesSolution 1 v₀.val fPhys dPhys bPhys c uSol pSol ℓSol)
    (hfLift : ∀ y : ↥cylinderClosure,
      liftField L fPhys (graphMap v₀.val hhZ₀.continuous hv₀ y.1) = fMom.toSub.val.val.toCartesian y.1)
    (solPre : SolSpace L α)
    (hPushU : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftVel hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) hp₀ solPre.1) y = liftField L uSol y)
    (hPushP : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftPres hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) hp₀ solPre.2.1) y = liftField L pSol y)
    (hEllEq : solPre.2.2 = ℓSol) :
    stokesMomOp L α hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) solPre = fMom := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  apply SubspaceWrap.ext; apply Subtype.ext; apply Subtype.ext; apply CylinderHolder.ext; intro ⟨x, hx⟩
  have hContL : ContinuousOn (stokesMomOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val.val.toCartesian
      cylinderClosure :=
    (stokesMomOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val.val.continuousOn_toCartesian
  have hContR : ContinuousOn fMom.toSub.val.val.toCartesian cylinderClosure :=
    fMom.toSub.val.val.continuousOn_toCartesian
  have hEqTube : EqOn (stokesMomOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val.val.toCartesian
      fMom.toSub.val.val.toCartesian cylinderTube := fun y hy => by
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
      CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
    have hyTube : shiftChart hL p₀ hp₀ y ∈ liftedTube v₀.val := by
      rw [← hZ₀]; exact (shiftChart_mem_liftedTube_iff hL p₀ hp₀ y).mpr hy
    have hLapEq : InnerProductSpace.laplacianWithin
          (liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1))
          (liftedTube (shiftProfileFun hL p₀ hp₀.2)) (shiftChart hL p₀ hp₀ y) =
        InnerProductSpace.laplacianWithin (liftField L uSol)
          (liftedTube v₀.val) (shiftChart hL p₀ hp₀ y) := by
      rw [hZ₀]
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
          (isOpen_liftedTube hcZ₀).uniqueDiffOn hyTube (EuclideanSpace.basisFun (Fin 3) ℝ),
        InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
          (isOpen_liftedTube hcZ₀).uniqueDiffOn hyTube (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDerivWithin_congr
        (fun w hw => hPushU w ((liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hw)))
        hyTube 2]
    have hGradEq : gradientWithin
          (liftField L (pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ solPre.2.1))
          (liftedTube (shiftProfileFun hL p₀ hp₀.2)) (shiftChart hL p₀ hp₀ y) =
        gradientWithin (liftField L pSol) (liftedTube v₀.val) (shiftChart hL p₀ hp₀ y) := by
      rw [hZ₀]
      unfold gradientWithin
      rw [fderivWithin_congr
        (fun w hw => hPushP w ((liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hw)))
        (hPushP _ ((liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hyTube)))]
    have hMEq := stokesMomOp_eq_at_interior hL hα₀.le hα₁.le p₀ hp₀ solPre hy
    rw [hLapEq, hGradEq] at hMEq
    have hMAug := hAugSol.momentum (shiftChart hL p₀ hp₀ y) hyTube
    have hFVal : liftField L fPhys (shiftChart hL p₀ hp₀ y) =
        fMom.toSub.val.val ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ := by
      rw [hShift₀ y, hfLift ⟨y, subset_cylinderClosure_of_mem_tube hy⟩,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
    rw [hFVal] at hMAug
    rw [hEllEq] at hMEq
    exact add_right_cancel (hMEq.symm.trans hMAug)
  have hOn : EqOn (stokesMomOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val.val.toCartesian
      fMom.toSub.val.val.toCartesian cylinderClosure :=
    hEqTube.of_subset_closure hContL hContR (fun _ hy => subset_cylinderClosure_of_mem_tube hy)
      Subset.rfl
  simpa only [CylinderHolder.toCartesian_apply_mem _ hx] using hOn hx

private theorem stokesOp_surj_div {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hp₀ : ParamValid L α ((0 : ℝ), v₀, ψ₀))
    (hZ₀ : shiftProfileFun hL ((0 : ℝ), v₀, ψ₀) hp₀.2 = v₀.val)
    (hhZ₀ : ContDiff ℝ 3 (liftCircle L v₀.val))
    (hcZ₀ : Continuous v₀.val)
    (hShift₀ : ∀ x : Cartesian, shiftChart hL ((0 : ℝ), v₀, ψ₀) hp₀ x =
      graphMap v₀.val hhZ₀.continuous hv₀ x)
    (gDiv : DivO2Space L α)
    (fPhys : Velocity L) (dPhys : Pressure L) (bPhys : PeriodicSpace L → Cartesian) (c : ℝ)
    (uSol : Velocity L) (pSol : Pressure L) (ℓSol : ℝ)
    (hAugSol : IsAugmentedStokesSolution 1 v₀.val fPhys dPhys bPhys c uSol pSol ℓSol)
    (hdLift : ∀ y : ↥cylinderClosure,
      liftField L dPhys (graphMap v₀.val hhZ₀.continuous hv₀ y.1) =
        (cyl1Val L α ℝ gDiv.toSub.val).val.toCartesian y.1)
    (solPre : SolSpace L α)
    (hPushU : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftVel hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) hp₀ solPre.1) y = liftField L uSol y) :
    stokesDivOp L α hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) solPre = gDiv := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  apply SubspaceWrap.ext; apply Subtype.ext
  refine cyl1_eq_of_val fun ⟨x, hx⟩ => ?_
  have hContL : ContinuousOn
      (cyl1Val L α ℝ (stokesDivOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val).val.toCartesian
      cylinderClosure :=
    (cyl1Val L α ℝ (stokesDivOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val).val.continuousOn_toCartesian
  have hContR : ContinuousOn (cyl1Val L α ℝ gDiv.toSub.val).val.toCartesian cylinderClosure :=
    (cyl1Val L α ℝ gDiv.toSub.val).val.continuousOn_toCartesian
  have hEqTube : EqOn
      (cyl1Val L α ℝ (stokesDivOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val).val.toCartesian
      (cyl1Val L α ℝ gDiv.toSub.val).val.toCartesian cylinderTube := fun y hy => by
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
      CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
    have hyTube : shiftChart hL p₀ hp₀ y ∈ liftedTube v₀.val := by
      rw [← hZ₀]; exact (shiftChart_mem_liftedTube_iff hL p₀ hp₀ y).mpr hy
    have hFDEq : fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1))
          (liftedTube (shiftProfileFun hL p₀ hp₀.2)) (shiftChart hL p₀ hp₀ y) =
        fderivWithin ℝ (liftField L uSol) (liftedTube v₀.val) (shiftChart hL p₀ hp₀ y) := by
      rw [hZ₀]
      exact fderivWithin_congr
        (fun w hw => hPushU w ((liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hw)))
        (hPushU _ ((liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hyTube)))
    have hDEq := stokesDivOp_eq_at_interior hL hα₀.le hα₁.le p₀ hp₀ solPre hy
    rw [hFDEq] at hDEq
    have hDAug := hAugSol.incompressible (shiftChart hL p₀ hp₀ y) hyTube
    have hDVal : liftField L dPhys (shiftChart hL p₀ hp₀ y) =
        (cyl1Val L α ℝ gDiv.toSub.val).val ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ := by
      rw [hShift₀ y, hdLift ⟨y, subset_cylinderClosure_of_mem_tube hy⟩,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
    rw [hDVal] at hDAug
    exact hDEq.symm.trans hDAug
  have hOn : EqOn
      (cyl1Val L α ℝ (stokesDivOp L α hL hα₀.le hα₁.le p₀ solPre).toSub.val).val.toCartesian
      (cyl1Val L α ℝ gDiv.toSub.val).val.toCartesian cylinderClosure :=
    hEqTube.of_subset_closure hContL hContR (fun _ hy => subset_cylinderClosure_of_mem_tube hy)
      Subset.rfl
  simpa only [CylinderHolder.toCartesian_apply_mem _ hx] using hOn hx

private theorem stokesOp_surj_wall {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hp₀ : ParamValid L α ((0 : ℝ), v₀, ψ₀))
    (hZ₀ : shiftProfileFun hL ((0 : ℝ), v₀, ψ₀) hp₀.2 = v₀.val)
    (hcZ₀ : Continuous v₀.val)
    (hInvN₀ : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ ((0 : ℝ), v₀, ψ₀))).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L v₀.val) z /
          (1 + (0 : ℝ) * deriv (liftCircle L ψ₀.val) z)) ^ 2))⁻¹)
    (w₁ w₂ : HolderProfile L 1 α) (c : ℝ)
    (fPhys : Velocity L) (dPhys : Pressure L) (bPhys : PeriodicSpace L → Cartesian)
    (uSol : Velocity L) (pSol : Pressure L) (ℓSol : ℝ)
    (hAugSol : IsAugmentedStokesSolution 1 v₀.val fPhys dPhys bPhys c uSol pSol ℓSol)
    (hbValMer : ∀ z : ℝ,
      liftField L bPhys (WithLp.toLp 2 ![liftCircle L v₀.val z, 0, z]) =
        WithLp.toLp 2 ![liftCircle L v₀.val z * liftCircle L w₁.val z, 0, liftCircle L w₂.val z])
    (solPre : SolSpace L α)
    (hPushU : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftVel hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) hp₀ solPre.1) y = liftField L uSol y)
    (hPushP : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftPres hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) hp₀ solPre.2.1) y = liftField L pSol y) :
    stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ ((0 : ℝ), v₀, ψ₀) solPre = (w₁, w₂) := by
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  have hMer : ∀ z : ℝ,
      liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p₀ solPre).1.val z = liftCircle L w₁.val z ∧
      liftCircle L (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p₀ solPre).2.val z = liftCircle L w₂.val z := by
    intro z
    have h0 := stokesWallOp_eq_at_meridian_0 hL hα₀ hα₁ v₀ ψ₀ p₀ hp₀ solPre hInvN₀ z
    have h2 := stokesWallOp_eq_at_meridian_2 hL hα₀ hα₁ v₀ ψ₀ p₀ hp₀ solPre hInvN₀ z
    let y₀ := shiftChart hL p₀ hp₀ (meridianPointOfCircle 1 z)
    have hy0_eq : y₀ = WithLp.toLp 2 ![liftCircle L v₀.val z, 0, z] := by
      simpa [p₀, shiftAx] using shiftChart_meridianPointOfCircle hL p₀ hp₀ z
    have hy0Surf : y₀ ∈ liftedSurface v₀.val := by
      rw [liftedSurface, mem_preimage, surface_eq_radiusGraph hcZ₀ hv₀]
      have hNorm : ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ = liftCircle L v₀.val z := by
        have hSq : ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ ^ 2 = (liftCircle L v₀.val z) ^ 2 := by
          rw [hy0_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [pow_two]
        exact (sq_eq_sq₀ (norm_nonneg _) (hv₀ (z : AddCircle L)).le).mp hSq
      have hy2 : y₀ 2 = z := by rw [hy0_eq]; rfl
      change ‖(WithLp.toLp 2 ![y₀ 0, y₀ 1] : Transverse)‖ = liftCircle L v₀.val (y₀ 2)
      rw [hNorm, hy2]
    have hFDEq : fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1))
          (liftedClosedTube (shiftProfileFun hL p₀ hp₀.2)) y₀ =
        fderivWithin ℝ (liftField L uSol) (liftedClosedTube v₀.val) y₀ := by
      rw [hZ₀]
      exact fderivWithin_congr (fun w hw => hPushU w hw)
        (hPushU y₀ (frontier_subset_closure hy0Surf))
    have hPEq : liftField L (pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ solPre.2.1) y₀ =
        liftField L pSol y₀ :=
      hPushP y₀ (frontier_subset_closure hy0Surf)
    have hTr := hAugSol.traction y₀ hy0Surf
    have hbVal : liftField L bPhys y₀ =
        WithLp.toLp 2 ![liftCircle L v₀.val z * liftCircle L w₁.val z, 0, liftCircle L w₂.val z] := by
      rw [hy0_eq]; exact hbValMer z
    have hStr0 : stress 1 (liftField L (pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ solPre.2.1) y₀)
        (fderivWithin ℝ (liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1))
          (liftedClosedTube (shiftProfileFun hL p₀ hp₀.2)) y₀)
        (outwardNormal (shiftProfileFun hL p₀ hp₀.2) (periodicProjection L y₀).1 (y₀ 2)) =
        liftField L bPhys y₀ := by
      have h1 : outwardNormal (shiftProfileFun hL p₀ hp₀.2) (periodicProjection L y₀).1 (y₀ 2) =
          outwardNormal v₀.val (periodicProjection L y₀).1 (y₀ 2) :=
        congrArg (fun h => outwardNormal h (periodicProjection L y₀).1 (y₀ 2)) hZ₀
      rw [h1, hPEq, hFDEq]
      exact hTr
    have h0' := (congrArg (fun v : Cartesian => v 0) hStr0).symm.trans h0
    have h2' := (congrArg (fun v : Cartesian => v 2) hStr0).symm.trans h2
    rw [hbVal] at h0' h2'
    have hv0Pos : liftCircle L v₀.val z ≠ 0 := (hv₀ (z : AddCircle L)).ne'
    exact ⟨mul_left_cancel₀ hv0Pos h0'.symm, h2'.symm⟩
  apply Prod.ext <;> apply Subtype.ext <;> ext z <;>
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      first | exact (hMer x).1 | exact (hMer x).2

private theorem stokesOp_surj_of_aug {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hp₀ : ParamValid L α ((0 : ℝ), v₀, ψ₀))
    (hZ₀ : shiftProfileFun hL ((0 : ℝ), v₀, ψ₀) hp₀.2 = v₀.val)
    (hhZ₀ : ContDiff ℝ 3 (liftCircle L v₀.val))
    (hcZ₀ : Continuous v₀.val)
    (hInvN₀ : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ ((0 : ℝ), v₀, ψ₀))).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L v₀.val) z /
          (1 + (0 : ℝ) * deriv (liftCircle L ψ₀.val) z)) ^ 2))⁻¹)
    (hShift₀ : ∀ x : Cartesian, shiftChart hL ((0 : ℝ), v₀, ψ₀) hp₀ x =
      graphMap v₀.val hhZ₀.continuous hv₀ x)
    (fMom : ForceO2Space L α) (gDiv : DivO2Space L α)
    (w₁ w₂ : HolderProfile L 1 α) (c : ℝ)
    (fPhys : Velocity L) (dPhys : Pressure L) (bPhys : PeriodicSpace L → Cartesian)
    (uSol : Velocity L) (pSol : Pressure L) (ℓSol : ℝ)
    (huSol_H : HasClosedTubeHolder L v₀.val 2 α uSol)
    (hpSol_H : HasClosedTubeHolder L v₀.val 1 α pSol)
    (hAugSol : IsAugmentedStokesSolution 1 v₀.val fPhys dPhys bPhys c uSol pSol ℓSol)
    (hfLift : ∀ y : ↥cylinderClosure,
      liftField L fPhys (graphMap v₀.val hhZ₀.continuous hv₀ y.1) = fMom.toSub.val.val.toCartesian y.1)
    (hdLift : ∀ y : ↥cylinderClosure,
      liftField L dPhys (graphMap v₀.val hhZ₀.continuous hv₀ y.1) =
        (cyl1Val L α ℝ gDiv.toSub.val).val.toCartesian y.1)
    (hbValMer : ∀ z : ℝ,
      liftField L bPhys (WithLp.toLp 2 ![liftCircle L v₀.val z, 0, z]) =
        WithLp.toLp 2 ![liftCircle L v₀.val z * liftCircle L w₁.val z, 0, liftCircle L w₂.val z]) :
    ∃ solPre : SolSpace L α,
      stokesOp L α hL hα₀ hα₁ v₀ ψ₀ ((0 : ℝ), v₀, ψ₀) solPre = (fMom, gDiv, (w₁, w₂), c) := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  have huSol_Eq : VelocityO2EquivariantOn (closure (tube v₀.val)) uSol :=
    hAugSol.velocityEquivariant
  have hpSol_Inv : ScalarO2InvariantOn (closure (tube v₀.val)) pSol :=
    hAugSol.pressureInvariant
  have hPullURes := exists_pullToTubeVel hhZ₀ hv₀ (by norm_num : 2 ≤ 2) hα₀.le hα₁.le
  obtain ⟨uTube, huTubeEq, _⟩ := hPullURes.choose_spec.2 huSol_H huSol_Eq
  have hPullPRes := exists_pullToTubePres hhZ₀ hv₀ (by norm_num : 1 ≤ 2) hα₀.le hα₁.le
  obtain ⟨pTube, hpTubeEq, _⟩ := hPullPRes.choose_spec.2 hpSol_H hpSol_Inv
  let uCyl : Cyl2 L α Cartesian := tube2ToCyl2 uTube.1
  let pCyl : Cyl1 L α ℝ := tube1ToCyl1 pTube.1
  have huO2 : uCyl ∈ velO2Submodule L α := by
    intro x
    have hU := uTube.2 x
    refine ⟨fun θ => ?_, ?_⟩
    · have hEqPt : ∀ hM, cylRotate θ x =
          (⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) :=
        fun _ => Subtype.ext (by ext i; fin_cases i <;> simp [cylRotate, rotateCartesian])
      change (cyl2Val L α Cartesian uCyl).val (cylRotate θ x) =
        rotateCartesian θ ((cyl2Val L α Cartesian uCyl).val x)
      rw [cyl2Val_tube2ToCyl2, cyl2Val_tube2ToCyl2]
      have hU1 := hU.1 θ
      rwa [← hEqPt _] at hU1
    · have hEqPt : ∀ hM, cylReflect x =
          (⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) :=
        fun _ => Subtype.ext (by
          ext i; fin_cases i <;> simp [cylReflect, AppB.Lemma01OrthogonalAction.reflection_apply])
      change (cyl2Val L α Cartesian uCyl).val (cylReflect x) =
        AppB.Lemma01OrthogonalAction.reflection ((cyl2Val L α Cartesian uCyl).val x)
      rw [cyl2Val_tube2ToCyl2, cyl2Val_tube2ToCyl2]
      have hU2 := hU.2
      rwa [← hEqPt _] at hU2
  have hpO2 : pCyl ∈ presO2Submodule L α := by
    intro x
    have hP := pTube.2 x
    refine ⟨fun θ => ?_, ?_⟩
    · have hEqPt : ∀ hM, cylRotate θ x =
          (⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) :=
        fun _ => Subtype.ext (by ext i; fin_cases i <;> simp [cylRotate, rotateCartesian])
      change (cyl1Val L α ℝ pCyl).val (cylRotate θ x) = (cyl1Val L α ℝ pCyl).val x
      rw [cyl1Val_tube1ToCyl1, cyl1Val_tube1ToCyl1]
      have hP1 := hP.1 θ
      rwa [← hEqPt _] at hP1
    · have hEqPt : ∀ hM, cylReflect x =
          (⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], hM⟩ : ↥cylinderClosure) :=
        fun _ => Subtype.ext (by
          ext i; fin_cases i <;> simp [cylReflect, AppB.Lemma01OrthogonalAction.reflection_apply])
      change (cyl1Val L α ℝ pCyl).val (cylReflect x) = (cyl1Val L α ℝ pCyl).val x
      rw [cyl1Val_tube1ToCyl1, cyl1Val_tube1ToCyl1]
      have hP2 := hP.2
      rwa [← hEqPt _] at hP2
  let solPre : SolSpace L α := (⟨⟨uCyl, huO2⟩⟩, ⟨⟨pCyl, hpO2⟩⟩, ℓSol)
  refine ⟨solPre, ?_⟩
  have hPushU : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1) y = liftField L uSol y := by
    intro y hy
    rw [← hZ₀] at hy
    let x := (shiftChart hL p₀ hp₀).symm y
    have hx : x ∈ cylinderClosure := (shiftChart_mem_liftedClosedTube_iff hL p₀ hp₀ x).mp (by
      simpa [x] using hy)
    have hyEq : y = shiftChart hL p₀ hp₀ x := ((shiftChart hL p₀ hp₀).apply_symm_apply y).symm
    have hLhs := liftField_pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1 hx
    have hRhs : liftField L uSol (shiftChart hL p₀ hp₀ x) =
        (cyl2Val L α Cartesian uCyl).val ⟨x, hx⟩ := by
      rw [hShift₀ x, cyl2Val_tube2ToCyl2]
      exact (huTubeEq ⟨x, hx⟩).symm
    rw [hyEq, hLhs, hRhs]
  have hPushP : ∀ y ∈ liftedClosedTube v₀.val,
      liftField L (pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ solPre.2.1) y = liftField L pSol y := by
    intro y hy
    rw [← hZ₀] at hy
    let x := (shiftChart hL p₀ hp₀).symm y
    have hx : x ∈ cylinderClosure := (shiftChart_mem_liftedClosedTube_iff hL p₀ hp₀ x).mp (by
      simpa [x] using hy)
    have hyEq : y = shiftChart hL p₀ hp₀ x := ((shiftChart hL p₀ hp₀).apply_symm_apply y).symm
    have hLhs := liftField_pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ solPre.2.1 hx
    have hRhs : liftField L pSol (shiftChart hL p₀ hp₀ x) =
        (cyl1Val L α ℝ pCyl).val ⟨x, hx⟩ := by
      rw [hShift₀ x, cyl1Val_tube1ToCyl1]
      exact (hpTubeEq ⟨x, hx⟩).symm
    rw [hyEq, hLhs, hRhs]
  have hMomOut := stokesOp_surj_mom hL hα₀ hα₁ v₀ ψ₀ hv₀ hp₀ hZ₀ hhZ₀ hcZ₀ hShift₀ fMom
    fPhys dPhys bPhys c uSol pSol ℓSol hAugSol hfLift solPre hPushU hPushP rfl
  have hDivOut := stokesOp_surj_div hL hα₀ hα₁ v₀ ψ₀ hv₀ hp₀ hZ₀ hhZ₀ hcZ₀ hShift₀ gDiv
    fPhys dPhys bPhys c uSol pSol ℓSol hAugSol hdLift solPre hPushU
  have hWallOut := stokesOp_surj_wall hL hα₀ hα₁ v₀ ψ₀ hv₀ hp₀ hZ₀ hcZ₀ hInvN₀ w₁ w₂ c
    fPhys dPhys bPhys uSol pSol ℓSol hAugSol hbValMer solPre hPushU hPushP
  have hAxOut : stokesAxOp L α hL hα₀.le hα₁.le p₀ solPre = c := by
    rw [← axialIntegral_pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre]
    have hEqInt : ∫ y in fundamentalTube (shiftProfileFun hL p₀ hp₀.2),
          liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ solPre.1) y 2 =
        ∫ y in fundamentalTube v₀.val, liftField L uSol y 2 := by
      rw [hZ₀]
      refine setIntegral_congr_fun (measurableSet_fundamentalTube hcZ₀) fun y hy => ?_
      have hyCl : y ∈ liftedClosedTube v₀.val :=
        (liftedClosedTube_eq_closure hcZ₀ hv₀).symm.subset (subset_closure hy.1)
      exact congrArg (fun v : Cartesian => v 2) (hPushU y hyCl)
    rw [hEqInt]
    exact hAugSol.axialIntegral
  exact Prod.ext hMomOut (Prod.ext hDivOut (Prod.ext hWallOut hAxOut))

private theorem stokesOp_bijective_at_zero {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hS07 : S07.Lemma02Statement.statement) :
    Function.Bijective (stokesOp L α hL hα₀ hα₁ v₀ ψ₀ ((0 : ℝ), v₀, ψ₀)) := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  have hp₀ : ParamValid L α p₀ := ⟨hv₀, fun _ => by simp [p₀]⟩
  have hZ₀ : shiftProfileFun hL p₀ hp₀.2 = v₀.val := by
    ext z
    refine Quotient.inductionOn z fun x => ?_
    change liftCircle L v₀.val (shiftAxInv hL p₀ hp₀.2 x) = liftCircle L v₀.val x
    have hEq : shiftAx L p₀ x = x := by simp [shiftAx, p₀]
    have hInv : shiftAxInv hL p₀ hp₀.2 x = x := by
      simpa [hEq] using shiftAxInv_shiftAx hL p₀ hp₀.2 x
    rw [hInv]
  have hhZ₀ : ContDiff ℝ 3 (liftCircle L v₀.val) := v₀.val.property.1
  have hcZ₀ : Continuous v₀.val := continuous_coinduced_dom.mpr hhZ₀.continuous
  have hInvN₀ : ∀ z : ℝ,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p₀)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        (Real.sqrt (1 + (deriv (liftCircle L p₀.2.1) z /
          (1 + p₀.1 * deriv (liftCircle L p₀.2.2) z)) ^ 2))⁻¹ := by
    intro z
    dsimp only [invNormalCyl1]
    rw [cyl1RpowAt_self]
    have hOne : (cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p₀)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        1 + (deriv (liftCircle L p₀.2.1) z / (1 + p₀.1 * deriv (liftCircle L p₀.2.2) z)) ^ 2 := by
      have hSlope : (cyl1Val L α ℝ (slopeCyl1 L α hL hα₀.le hα₁.le p₀)).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
          deriv (liftCircle L p₀.2.1) z / (1 + p₀.1 * deriv (liftCircle L p₀.2.2) z) := by
        dsimp only [slopeCyl1]
        rw [cyl1Mul_val_apply, vpCyl1_val_apply,
          invZCyl1_val_apply hL hα₀.le hα₁.le (c := 1) one_pos (fun w => by simp [p₀])]
        have hx2 : (meridianPointOfCircle 1 z) 2 = z := rfl
        rw [hx2, div_eq_mul_inv]
      dsimp only [onePlusSlopeSqCyl1]
      rw [map_add]
      have hAdd : ∀ a b : PeriodicCyl0 L α ℝ,
          (a + b).val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
            a.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ +
              b.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
        fun _ _ => rfl
      have hC1 : (cyl1Val L α ℝ (cyl1Const L α (1 : ℝ))).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ = 1 := rfl
      rw [hAdd, hC1, cyl1Mul_val_apply, hSlope]
      ring
    rw [hOne, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  have hShift₀ : ∀ x : Cartesian, shiftChart hL p₀ hp₀ x =
      graphMap v₀.val hhZ₀.continuous hv₀ x := by
    intro x
    have hAx : axialShiftHomeo hL p₀ hp₀.2 x = x := by
      ext i; fin_cases i <;> simp [axialShiftHomeo, shiftAx, p₀]
    have hGM : ∀ (h₁ h₂ : AddCircle L → ℝ) hc₁ hp₁ hc₂ hp₂, h₁ = h₂ →
        graphMap h₁ hc₁ hp₁ x = graphMap h₂ hc₂ hp₂ x := by
      rintro h₁ _ hc₁ hp₁ hc₂ hp₂ rfl
      rfl
    dsimp only [shiftChart, Homeomorph.trans_apply]
    rw [hAx]
    exact hGM _ _ _ _ _ _ hZ₀
  constructor
  · intro s₁ s₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    let sol := s₁ - s₂
    have hMom0 : stokesMomOp L α hL hα₀.le hα₁.le p₀ sol = 0 := congrArg Prod.fst hEq
    have hDiv0 : stokesDivOp L α hL hα₀.le hα₁.le p₀ sol = 0 :=
      congrArg (fun d => d.2.1) hEq
    have hWall0 : stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p₀ sol = 0 :=
      congrArg (fun d => d.2.2.1) hEq
    have hAx0 : stokesAxOp L α hL hα₀.le hα₁.le p₀ sol = 0 :=
      congrArg (fun d => d.2.2.2) hEq
    have hbEq0 : VelocityO2EquivariantOn (surface (shiftProfileFun hL p₀ hp₀.2))
        (0 : PeriodicSpace L → Cartesian) := by
      intro q _; refine ⟨fun θ => ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [rotateCartesian]
    have hSolAug := pushShift_isAugmentedStokesSolution hL hα₀ hα₁ v₀ ψ₀ p₀ hp₀ sol 0 0 0 0
      hbEq0 hInvN₀ hMom0 hDiv0 hAx0 (fun z => by
        rw [hWall0]
        change liftCircle L p₀.2.1.val z * (0 : ℝ) = (0 : ℝ) ∧
          (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
        simp)
    have hF0 : pushPeriodicField L (shiftProfileFun hL p₀ hp₀.2)
          (contDiff_shiftProfileFun hL p₀ hp₀.2) (shiftProfileFun_pos hL p₀ hp₀)
          (cyl0ToTube0 (compAxCyl0 hL hα₀.le ((contDiff_shiftAxInv hL p₀ hp₀.2).of_le (by norm_num))
            (shiftAxInv_add_L hL p₀ hp₀.2) (0 : ForceO2Space L α).toSub.val)) = 0 := by
      ext q i
      dsimp only [pushPeriodicField]
      split_ifs with hx
      · rw [tubeVal_cyl0ToTube0, compAxCyl0_apply]
        rfl
      · rfl
    have hD0 : pushPeriodicField L (shiftProfileFun hL p₀ hp₀.2)
          (contDiff_shiftProfileFun hL p₀ hp₀.2) (shiftProfileFun_pos hL p₀ hp₀)
          (cyl1ToTube1 (compAxPresO2 hL hα₀.le hα₁.le ((contDiff_shiftAxInv hL p₀ hp₀.2).of_le (by norm_num))
            (shiftAxInv_add_L hL p₀ hp₀.2) (0 : DivO2Space L α)).toSub.val) = 0 := by
      ext q
      dsimp only [pushPeriodicField]
      split_ifs with hx
      · rw [tubeVal_cyl1ToTube1]
        rfl
      · rfl
    dsimp only at hSolAug
    rw [hF0, hD0] at hSolAug
    have hcZ_sh : Continuous (shiftProfileFun hL p₀ hp₀.2) :=
      continuous_coinduced_dom.mpr (contDiff_shiftProfileFun hL p₀ hp₀.2).continuous
    have hZeroAug : IsAugmentedStokesSolution 1 (shiftProfileFun hL p₀ hp₀.2) 0 0 0 0
        (0 : Velocity L) (0 : Pressure L) 0 :=
      { velocityInterior := contDiffOn_const
        velocityClosure := contDiffOn_const
        pressureInterior := contDiffOn_const
        pressureClosure := continuousOn_const
        velocityEquivariant := fun q _ => ⟨fun θ => by
          ext i; fin_cases i <;> simp [rotateCartesian], by
          ext i; fin_cases i <;> simp⟩
        pressureInvariant := fun _ _ => ⟨fun _ => rfl, rfl⟩
        momentum := fun x hx => by
          have hLap0 : InnerProductSpace.laplacianWithin (fun _ : Cartesian => (0 : Cartesian))
              (liftedTube (shiftProfileFun hL p₀ hp₀.2)) x = 0 := by
            rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
              (isOpen_liftedTube hcZ_sh).uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
            simp [iteratedFDerivWithin_fun_zero]
          have hGrad0 : gradientWithin (fun _ : Cartesian => (0 : ℝ))
              (liftedTube (shiftProfileFun hL p₀ hp₀.2)) x = 0 := by
            simp [gradientWithin]
          change (-1 : ℝ) • InnerProductSpace.laplacianWithin (fun _ : Cartesian => (0 : Cartesian))
              (liftedTube (shiftProfileFun hL p₀ hp₀.2)) x +
            gradientWithin (fun _ : Cartesian => (0 : ℝ))
              (liftedTube (shiftProfileFun hL p₀ hp₀.2)) x =
            (0 : Cartesian) + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
          simp [hLap0, hGrad0]
        incompressible := fun x _ => by
          change divergenceOf
            (fderivWithin ℝ (fun _ : Cartesian => (0 : Cartesian))
              (liftedTube (shiftProfileFun hL p₀ hp₀.2)) x) = (0 : ℝ)
          simp [divergenceOf]
        traction := fun x _ => by
          change (stress 1 0 (fderivWithin ℝ (fun _ : Cartesian => (0 : Cartesian))
            (liftedClosedTube (shiftProfileFun hL p₀ hp₀.2)) x)) _ = 0
          simp [stress, strain]
        axialIntegral := by
          change ∫ y in fundamentalTube (shiftProfileFun hL p₀ hp₀.2), (0 : ℝ) = 0
          simp }
    obtain ⟨hSame, hEll0⟩ := sameStokesFields_of_isAugmentedStokesSolution_eq
      ((contDiff_shiftProfileFun hL p₀ hp₀.2).of_le (by norm_num))
      (shiftProfileFun_pos hL p₀ hp₀) one_pos hSolAug hZeroAug
    have hu0 : sol.1 = 0 := by
      apply SubspaceWrap.ext; apply Subtype.ext
      refine cyl2_eq_zero_of_val fun ⟨x, hx⟩ => ?_
      have hG : liftField L (pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ sol.1) (shiftChart hL p₀ hp₀ x) = 0 :=
        hSame.1 ((shiftChart_mem_liftedClosedTube_iff hL p₀ hp₀ x).mpr hx)
      rw [liftField_pushShiftVel hL hα₀.le hα₁.le p₀ hp₀ sol.1 hx] at hG
      exact hG
    have hp0 : sol.2.1 = 0 := by
      apply SubspaceWrap.ext; apply Subtype.ext
      refine cyl1_eq_of_val fun ⟨x, hx⟩ => ?_
      have hG : liftField L (pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ sol.2.1) (shiftChart hL p₀ hp₀ x) = 0 :=
        hSame.2 ((shiftChart_mem_liftedClosedTube_iff hL p₀ hp₀ x).mpr hx)
      rw [liftField_pushShiftPres hL hα₀.le hα₁.le p₀ hp₀ sol.2.1 hx] at hG
      exact hG
    exact Prod.ext hu0 (Prod.ext hp0 hEll0)
  · rintro ⟨fMom, gDiv, ⟨w₁, w₂⟩, c⟩
    obtain ⟨C, U, P, Λ, _hC, hSolGen, _, _⟩ := hS07 L 1 one_pos 0 α hα₀ hα₁ v₀.val hv₀
    let fPhys : Velocity L :=
      pushPeriodicField L v₀.val hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val)
    let dPhys : Pressure L :=
      pushPeriodicField L v₀.val hhZ₀ hv₀ (cyl1ToTube1 gDiv.toSub.val)
    let v₀_1 : HolderProfile L 1 α :=
      holderInclCLM L α 1 hL hα₀.le hα₁.le (holderInclCLM L α 2 hL hα₀.le hα₁.le v₀.val)
    let w1Phys : HolderProfile L 1 α := S07.Lemma03HolderProduct.holderProfileMul hα₀.le hα₁.le v₀_1 w₁
    let bPhys : PeriodicSpace L → Cartesian := wallFieldOfProfile L (w1Phys, w₂)
    have hfH : HasClosedTubeHolder L v₀.val 0 α fPhys :=
      (hasClosedTubeHolder_pushPeriodicField hhZ₀ hv₀ (by norm_num : 0 ≤ 2) hα₀.le hα₁.le).choose_spec.2
        _ |>.1
    have hfEq : VelocityO2EquivariantOn (closure (tube v₀.val)) fPhys := by
      intro q hq
      let x₀ : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
      have hx0 : x₀ ∈ liftedClosedTube v₀.val := by
        rw [mem_liftedClosedTube_iff_definingFunction_le hcZ₀ hv₀, tubeDefiningFunction]
        have hq' := (mem_closure_tube_iff hcZ₀ hv₀ q).mp hq
        have hSq := (sq_le_sq₀ (norm_nonneg _) (hv₀ q.2).le).2 hq'
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
        simpa [x₀, liftCircle] using hSq
      let y₀ : ↥cylinderClosure := ⟨(graphMap v₀.val hhZ₀.continuous hv₀).symm x₀,
        (graphMap_symm_mem_cylinderClosure_iff hhZ₀.continuous hv₀ x₀).mpr hx0⟩
      have hfProp := fMom.toSub.property y₀
      refine ⟨fun θ => ?_, ?_⟩
      · have hRotX : rotIso θ x₀ ∈ liftedClosedTube v₀.val :=
          (rotIso_mem_liftedClosedTube_iff hcZ₀ hv₀ θ x₀).mpr hx0
        have hRotY : (graphMap v₀.val hhZ₀.continuous hv₀).symm (rotIso θ x₀) = (cylRotate θ y₀).1 := by
          apply (graphMap v₀.val hhZ₀.continuous hv₀).injective
          rw [Homeomorph.apply_symm_apply]
          have hx0_eq : x₀ = graphMap v₀.val hhZ₀.continuous hv₀ y₀.1 :=
            ((graphMap v₀.val hhZ₀.continuous hv₀).apply_symm_apply x₀).symm
          rw [hx0_eq]
          ext i; fin_cases i <;>
            (simp [graphMap, AppC.Prop01GraphChange.graphChart, AppC.Prop01GraphChange.radialMap,
              cylRotate, rotIso_apply, rotateCartesian]; try ring)
        have hProjRot : periodicProjection L (rotIso θ x₀) = (rotateTransverse θ q.1, q.2) := by
          apply Prod.ext
          · ext k; fin_cases k <;>
              simp [x₀, rotIso_apply, rotateCartesian, periodicProjection, rotateTransverse]
          · simp [x₀, rotIso_apply, rotateCartesian, periodicProjection]
        have hProj0 : periodicProjection L x₀ = q := by
          apply Prod.ext
          · ext k; fin_cases k <;> simp [x₀, periodicProjection]
          · simp [x₀, periodicProjection]
        have hL1 := liftField_pushPeriodicField hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val) hRotX
        have hL0 := liftField_pushPeriodicField hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val) hx0
        have hEqL1 : liftField L fPhys (rotIso θ x₀) = fPhys (rotateTransverse θ q.1, q.2) := by
          change fPhys (periodicProjection L (rotIso θ x₀)) = _; rw [hProjRot]
        have hEqL0 : liftField L fPhys x₀ = fPhys q := by
          change fPhys (periodicProjection L x₀) = _; rw [hProj0]
        change fPhys (rotateTransverse θ q.1, q.2) = rotateCartesian θ (fPhys q)
        rw [← hEqL1, ← hEqL0, hL1, hL0, tubeVal_cyl0ToTube0, tubeVal_cyl0ToTube0]
        rw [show (⟨(graphMap v₀.val hhZ₀.continuous hv₀).symm (rotIso θ x₀), _⟩ : ↥cylinderClosure) =
          cylRotate θ y₀ from Subtype.ext hRotY]
        exact hfProp.1 θ
      · have hRefX : refIso x₀ ∈ liftedClosedTube v₀.val :=
          (refIso_mem_liftedClosedTube_iff hcZ₀ hv₀ x₀).mpr hx0
        have hRefY : (graphMap v₀.val hhZ₀.continuous hv₀).symm (refIso x₀) = (cylReflect y₀).1 := by
          apply (graphMap v₀.val hhZ₀.continuous hv₀).injective
          rw [Homeomorph.apply_symm_apply]
          have hx0_eq : x₀ = graphMap v₀.val hhZ₀.continuous hv₀ y₀.1 :=
            ((graphMap v₀.val hhZ₀.continuous hv₀).apply_symm_apply x₀).symm
          rw [hx0_eq]
          ext i; fin_cases i <;>
            simp [graphMap, AppC.Prop01GraphChange.graphChart, AppC.Prop01GraphChange.radialMap,
              cylReflect, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply]
        have hProjRef : periodicProjection L (refIso x₀) =
            (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := by
          apply Prod.ext
          · ext k; fin_cases k <;>
              simp [x₀, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply,
                periodicProjection]
          · simp [x₀, refIso_apply, AppB.Lemma01OrthogonalAction.reflection_apply,
              periodicProjection]
        have hProj0 : periodicProjection L x₀ = q := by
          apply Prod.ext
          · ext k; fin_cases k <;> simp [x₀, periodicProjection]
          · simp [x₀, periodicProjection]
        have hL1 := liftField_pushPeriodicField hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val) hRefX
        have hL0 := liftField_pushPeriodicField hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val) hx0
        have hEqL1 : liftField L fPhys (refIso x₀) =
            fPhys (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := by
          change fPhys (periodicProjection L (refIso x₀)) = _; rw [hProjRef]
        have hEqL0 : liftField L fPhys x₀ = fPhys q := by
          change fPhys (periodicProjection L x₀) = _; rw [hProj0]
        change fPhys (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) =
          AppB.Lemma01OrthogonalAction.reflection (fPhys q)
        rw [← hEqL1, ← hEqL0, hL1, hL0, tubeVal_cyl0ToTube0, tubeVal_cyl0ToTube0]
        rw [show (⟨(graphMap v₀.val hhZ₀.continuous hv₀).symm (refIso x₀), _⟩ : ↥cylinderClosure) =
          cylReflect y₀ from Subtype.ext hRefY]
        exact hfProp.2
    have hdH : HasClosedTubeHolder L v₀.val 1 α dPhys :=
      (hasClosedTubeHolder_pushPeriodicField hhZ₀ hv₀ (by norm_num : 1 ≤ 2) hα₀.le hα₁.le).choose_spec.2
        _ |>.1
    have hdInv : ScalarO2InvariantOn (closure (tube v₀.val)) dPhys :=
      scalarO2InvariantOn_pushPeriodicField hhZ₀ hv₀ (presO2ToTubePres gDiv)
    have hbH : HasWallHolder L v₀.val 1 α bPhys :=
      hasWallHolder_wallFieldOfProfile hv₀ hα₀.le hα₁.le (w1Phys, w₂)
    have hbEq : VelocityO2EquivariantOn (surface v₀.val) bPhys :=
      velocityO2EquivariantOn_wallFieldOfProfile L v₀.val (w1Phys, w₂)
    have hSolEx := hSolGen fPhys dPhys bPhys c hfH hfEq hdH hdInv hbH hbEq
    exact stokesOp_surj_of_aug hL hα₀ hα₁ v₀ ψ₀ hv₀ hp₀ hZ₀ hhZ₀ hcZ₀ hInvN₀ hShift₀
      fMom gDiv w₁ w₂ c fPhys dPhys bPhys
      (U fPhys dPhys bPhys c) (P fPhys dPhys bPhys c) (Λ fPhys dPhys bPhys c)
      hSolEx.1 hSolEx.2.1 hSolEx.2.2.1
      (fun y => by
        have hM := (graphMap_mem_liftedClosedTube_iff hhZ₀.continuous hv₀ y.1).mpr y.2
        rw [liftField_pushPeriodicField hhZ₀ hv₀ (cyl0ToTube0 fMom.toSub.val) hM,
          tubeVal_cyl0ToTube0, CylinderHolder.toCartesian_apply_mem _ y.2]
        exact congrArg fMom.toSub.val.val (Subtype.ext ((graphMap v₀.val hhZ₀.continuous hv₀).symm_apply_apply y.1)))
      (fun y => by
        have hM := (graphMap_mem_liftedClosedTube_iff hhZ₀.continuous hv₀ y.1).mpr y.2
        rw [liftField_pushPeriodicField hhZ₀ hv₀ (cyl1ToTube1 gDiv.toSub.val) hM,
          tubeVal_cyl1ToTube1, CylinderHolder.toCartesian_apply_mem _ y.2]
        exact congrArg (cyl1Val L α ℝ gDiv.toSub.val).val
          (Subtype.ext ((graphMap v₀.val hhZ₀.continuous hv₀).symm_apply_apply y.1)))
      (fun z => by
        have hW := wallFieldOfProfile_wallPullback L v₀.val hv₀ (w1Phys, w₂) 0 z
        have hPt : wallPullback L v₀.val bPhys (0, z) =
            liftField L bPhys (WithLp.toLp 2 ![liftCircle L v₀.val z, 0, z]) := by
          dsimp only [wallPullback]
          congr 1; ext i; fin_cases i <;> simp [AppC.Prop01GraphBoundary.wallParam]
        rw [hPt] at hW
        have hW1 : liftCircle L w1Phys.val z = liftCircle L v₀.val z * liftCircle L w₁.val z := rfl
        rw [hW1] at hW
        simpa using hW)

end StokesEquivalence

section Analyticity

open DropFormation.Manuscript.AppF.Lemma05BoundaryJets (wallPullbackClosedPatchJets)

/-- On an open neighborhood of `((0 : ℝ), v₀, ψ₀)` in `Param L α`, the pulled-back normalized
Stokes system with capillary load defines an analytic map `G : Param L α → LittleHolder L 2 α`
representing the exact normal graph velocity of the unique `ClassicalStokes 1 1` solution on the
reparameterized tube `shiftProfileFun`. -/
private theorem analyticAt_shift_sol_vel {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hS07 : S07.Lemma02Statement.statement) :
    ∃ (solRaw : Param L α → SolSpace L α) (velRaw : Param L α → HolderProfile L 2 α),
      AnalyticAt ℝ solRaw ((0 : ℝ), v₀, ψ₀) ∧
      AnalyticAt ℝ velRaw ((0 : ℝ), v₀, ψ₀) ∧
      (∀ p, velRaw p = kinematicVelOp hL hα₀ hα₁ p (solRaw p).1) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), v₀, ψ₀),
        stokesOp L α hL hα₀ hα₁ v₀ ψ₀ p (solRaw p) =
          ((0 : ForceO2Space L α), (0 : DivO2Space L α),
            capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p, (0 : ℝ)) := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  have hBij := stokesOp_bijective_at_zero hL hα₀ hα₁ v₀ ψ₀ hv₀ hS07
  let L₀ : SolSpace L α ≃L[ℝ] DataSpace L α :=
    ContinuousLinearEquiv.ofBijective
      (stokesOp L α hL hα₀ hα₁ v₀ ψ₀ p₀)
      (LinearMap.ker_eq_bot.mpr hBij.1)
      (LinearMap.range_eq_top.mpr hBij.2)
  let T : Param L α → SolSpace L α →L[ℝ] SolSpace L α := fun p =>
    L₀.symm.toContinuousLinearMap.comp (stokesOp L α hL hα₀ hα₁ v₀ ψ₀ p)
  have hT_an : AnalyticAt ℝ T p₀ :=
    ((ContinuousLinearMap.compL ℝ (SolSpace L α) (DataSpace L α) (SolSpace L α)
      L₀.symm.toContinuousLinearMap).analyticAt _).comp
      (analyticAt_stokesOp hL hα₀ hα₁ v₀ ψ₀ hv₀)
  have hT0 : T p₀ = (1 : SolSpace L α →L[ℝ] SolSpace L α) := by
    apply ContinuousLinearMap.ext; intro s
    change L₀.symm (L₀ s) = s
    exact L₀.symm_apply_apply s
  have hUnit : IsUnit (T p₀) := by rw [hT0]; exact isUnit_one
  have hInv_an : AnalyticAt ℝ (fun p => Ring.inverse (T p)) p₀ :=
    (analyticOnNhd_inverse (𝕜 := ℝ) (A := SolSpace L α →L[ℝ] SolSpace L α) _ hUnit).comp hT_an
  let rhs : Param L α → DataSpace L α := fun p =>
    ((0 : ForceO2Space L α), (0 : DivO2Space L α), capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p, (0 : ℝ))
  have hrhs_an : AnalyticAt ℝ rhs p₀ :=
    analyticAt_const.prod
      (analyticAt_const.prod ((analyticAt_capillaryLoad hL hα₀ hα₁ v₀ ψ₀ hv₀).prod analyticAt_const))
  let solRaw : Param L α → SolSpace L α := fun p => Ring.inverse (T p) (L₀.symm (rhs p))
  have hSol_an : AnalyticAt ℝ solRaw p₀ := by
    have hB : AnalyticAt ℝ (fun p => (Ring.inverse (T p), L₀.symm (rhs p))) p₀ :=
      hInv_an.prod ((L₀.symm.toContinuousLinearMap.analyticAt _).comp hrhs_an)
    exact AnalyticAt.comp (f := fun p => (Ring.inverse (T p), L₀.symm (rhs p)))
      (analyticAt_bilinear
        (fun (A : SolSpace L α →L[ℝ] SolSpace L α) (x : SolSpace L α) => A x)
        (fun _ _ _ => add_apply _ _ _)
        (fun _ _ _ => smul_apply _ _ _)
        (fun _ _ _ => map_add _ _ _)
        (fun _ _ _ => map_smul _ _ _)
        (C := 1) (fun A x => by simpa only [one_mul] using A.le_opNorm x)
        (Ring.inverse (T p₀), L₀.symm (rhs p₀)))
      hB
  let velRaw : Param L α → HolderProfile L 2 α := fun p =>
    kinematicVelOp hL hα₀ hα₁ p (solRaw p).1
  have hVel_an : AnalyticAt ℝ velRaw p₀ := by
    have hB : AnalyticAt ℝ (fun p => (kinematicVelOp hL hα₀ hα₁ p, (solRaw p).1)) p₀ :=
      (analyticAt_kinematicVelOp hL hα₀ hα₁ v₀ ψ₀).prod
        ((ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ)).analyticAt _ |>.comp
          hSol_an)
    exact AnalyticAt.comp (f := fun p => (kinematicVelOp hL hα₀ hα₁ p, (solRaw p).1))
      (analyticAt_bilinear
        (fun (A : VelO2Space L α →L[ℝ] HolderProfile L 2 α) (u : VelO2Space L α) => A u)
        (fun _ _ _ => add_apply _ _ _)
        (fun _ _ _ => smul_apply _ _ _)
        (fun _ _ _ => map_add _ _ _)
        (fun _ _ _ => map_smul _ _ _)
        (C := 1) (fun A u => by simpa only [one_mul] using A.le_opNorm u)
        (kinematicVelOp hL hα₀ hα₁ p₀, (solRaw p₀).1))
      hB
  have hIsUnit_ev : ∀ᶠ p in 𝓝 p₀, IsUnit (T p) :=
    hT_an.continuousAt.eventually (Units.isOpen.mem_nhds hUnit)
  refine ⟨solRaw, velRaw, hSol_an, hVel_an, fun _ => rfl, hIsUnit_ev.mono fun p hU => ?_⟩
  have h1 : T p (solRaw p) = L₀.symm (rhs p) := by
    dsimp only [solRaw]
    have hMul : T p * Ring.inverse (T p) = 1 := Ring.mul_inverse_cancel (T p) hU
    have := congrArg (fun M : SolSpace L α →L[ℝ] SolSpace L α => M (L₀.symm (rhs p))) hMul
    simpa [ContinuousLinearMap.mul_def] using this
  have h2 := congrArg L₀ h1
  simpa [T, rhs, L₀.apply_symm_apply] using h2

private theorem paramValid_eventually {L α : ℝ} (hL : 0 < L)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    ∀ᶠ p : Param L α in 𝓝 ((0 : ℝ), v₀, ψ₀), ParamValid L α p := by
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_lower_bound_periodic hL
    v₀.val.property.1.continuous (liftCircle_periodic v₀.val) (fun z => hv₀ (z : AddCircle L))
  have hV_near : ∀ᶠ p in 𝓝 p₀, ‖p.2.1 - v₀‖ < c₀ / 2 :=
    ((continuous_snd.fst.sub continuous_const).norm.continuousAt).eventually
      (Iio_mem_nhds (by simpa [p₀] using half_pos hc₀))
  have hA_near : ∀ᶠ p in 𝓝 p₀, |p.1| * (‖ψ₀‖ + 1) < 1 / 2 ∧ ‖p.2.2 - ψ₀‖ < 1 := by
    have h1 : ∀ᶠ p in 𝓝 p₀, |p.1| * (‖ψ₀‖ + 1) < 1 / 2 :=
      ((continuous_fst.abs.mul continuous_const).continuousAt).eventually
        (Iio_mem_nhds (by simp [p₀]))
    have h2 : ∀ᶠ p in 𝓝 p₀, ‖p.2.2 - ψ₀‖ < 1 :=
      ((continuous_snd.snd.sub continuous_const).norm.continuousAt).eventually
        (Iio_mem_nhds (by simp [p₀]))
    exact h1.and h2
  filter_upwards [hV_near, hA_near] with p hpV ⟨hpA, hpΨ⟩
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    have hDiff : |liftCircle L p.2.1.val x - liftCircle L v₀.val x| ≤ ‖p.2.1 - v₀‖ := by
      have hE := dist_circleJet_le_dist_holderProfile (by norm_num : 0 ≤ 3) p.2.1.val v₀.val x
      rw [Real.dist_eq, dist_eq_norm] at hE
      exact hE
    have hLow : c₀ ≤ liftCircle L v₀.val x := hc₀_le x
    change 0 < liftCircle L p.2.1.val x
    linarith [(abs_le.1 (hDiff.trans hpV.le)).1]
  · have hPsiNorm : ‖p.2.2‖ ≤ ‖ψ₀‖ + 1 := by
      have hLe := norm_add_le (p.2.2 - ψ₀) ψ₀
      simp only [sub_add_cancel] at hLe
      linarith
    have hPsiDeriv : |deriv (liftCircle L p.2.2.val) z| ≤ ‖p.2.2‖ := by
      have hE := dist_circleJet_le_dist_holderProfile (by norm_num : 1 ≤ 3) p.2.2.val 0 z
      rw [Real.dist_eq, dist_zero_right] at hE
      have hD0 : deriv (liftCircle L (0 : HolderProfile L 3 α).val) z = 0 := deriv_const z (0 : ℝ)
      simp only [circleJet, iteratedDeriv_one] at hE
      rw [hD0, sub_zero] at hE
      exact hE
    have hProd : |p.1 * deriv (liftCircle L p.2.2.val) z| < 1 / 2 := by
      rw [abs_mul]
      calc |p.1| * |deriv (liftCircle L p.2.2.val) z|
          ≤ |p.1| * ‖p.2.2‖ := mul_le_mul_of_nonneg_left hPsiDeriv (abs_nonneg _)
        _ ≤ |p.1| * (‖ψ₀‖ + 1) := mul_le_mul_of_nonneg_left hPsiNorm (abs_nonneg _)
        _ < 1 / 2 := hpA
    linarith [(abs_lt.1 hProd).1]

/-- On an open neighborhood of `((0 : ℝ), v₀, ψ₀)` in `Param L α`, the pulled-back normalized
Stokes system with capillary load defines an analytic map `G : Param L α → LittleHolder L 2 α`
representing the exact normal graph velocity of the unique `ClassicalStokes 1 1` solution on the
reparameterized tube `shiftProfileFun`. -/
private theorem exists_analytic_shift_stokes_family_core {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hS07 : S07.Lemma02Statement.statement) :
    ∃ (U : Set (Param L α)) (G : Param L α → LittleHolder L 2 α) (B_u B_p : ℝ),
      IsOpen U ∧ ((0 : ℝ), v₀, ψ₀) ∈ U ∧
      AnalyticAt ℝ G ((0 : ℝ), v₀, ψ₀) ∧
      0 ≤ B_u ∧ 0 ≤ B_p ∧
      ∀ p ∈ U, ∃ hp : ParamValid L α p, ∃ (u : Velocity L) (π : Pressure L),
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 2 α u ∧
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 1 α π ∧
        ClassicalStokes 1 1 (shiftProfileFun hL p hp.2) u π ∧
        (∀ y ∈ liftedClosedTube (shiftProfileFun hL p hp.2),
          ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) ∧
        ∀ z : ℝ, liftCircle L (G p).val z =
          kinematicVelocity (shiftProfileFun hL p hp.2) u (shiftAx L p z) := by
  let : Fact (0 < L) := ⟨hL⟩
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  obtain ⟨solRaw, velRaw, hSol_an, hVel_an, hVelDef, hSolEq_ev⟩ :=
    analyticAt_shift_sol_vel hL hα₀ hα₁ v₀ ψ₀ hv₀ hS07
  let B_sol : ℝ := ‖solRaw p₀‖ + 1
  let B_u : ℝ := ‖cyl2Val L α Cartesian‖ * B_sol
  let B_p : ℝ := ‖cyl1Val L α ℝ‖ * B_sol
  have hB_sol_nn : 0 ≤ B_sol := by positivity
  have hSol_bd_ev : ∀ᶠ p in 𝓝 p₀, ‖solRaw p‖ ≤ B_sol :=
    (hSol_an.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hp => hp.le
  have hValid_ev : ∀ᶠ p in 𝓝 p₀, ParamValid L α p :=
    paramValid_eventually hL v₀ ψ₀ hv₀
  have hOnePlus_an : AnalyticAt ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le) p₀ :=
    analyticAt_const.fun_add
      (analyticAt_cyl1Mul_comp (analyticAt_slopeCyl1 hL hα₀.le hα₁.le v₀ ψ₀)
        (analyticAt_slopeCyl1 hL hα₀.le hα₁.le v₀ ψ₀))
  have hInvN_ev : ∀ᶠ p in 𝓝 p₀, ∀ x : ↥cylinderClosure,
      (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val x =
        ((cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p)).val x) ^ (-(1 / 2 : ℝ)) :=
    hOnePlus_an.continuousAt.eventually
      (cyl1RpowAt_eventually_eq zero_lt_one hα₀.le
        (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p₀) (onePlusSlopeSqCyl1_ge_one hL hα₀.le hα₁.le p₀)
        (-(1 / 2 : ℝ)))
  have hInvN3_ev : ∀ᶠ p in 𝓝 p₀, ∀ x : ↥cylinderClosure,
      (cyl1Val L α ℝ (invNormal3Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val x =
        ((cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p)).val x) ^ (-(3 / 2 : ℝ)) :=
    hOnePlus_an.continuousAt.eventually
      (cyl1RpowAt_eventually_eq zero_lt_one hα₀.le
        (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p₀) (onePlusSlopeSqCyl1_ge_one hL hα₀.le hα₁.le p₀)
        (-(3 / 2 : ℝ)))
  have hVel_cont : ∀ᶠ p in 𝓝 p₀, ContinuousAt velRaw p :=
    hVel_an.eventually_analyticAt.mono fun p hp => hp.continuousAt
  let B_slope : Param L α → LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α := fun p =>
    S07.Lemma03HolderProduct.littleHolderMul hα₀.le hα₁.le
      (p.1 • S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.2)
  have hBSlope_ev : ∀ᶠ p in 𝓝 p₀,
      ‖AppC.Prop01Perturbation.neumannParameter
        (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B_slope p)‖ < 1 := by
    have hB_cont : Continuous B_slope := by
      let mOp := S07.Lemma03HolderProduct.littleHolderMul (L := L) (k := 2) hα₀.le hα₁.le
      exact mOp.continuous.comp
        (continuous_fst.smul ((S07.Prop01AxialDerivative.axialDerivative (k := 2)).continuous.comp
          continuous_snd.snd))
    have hB0 : B_slope p₀ = 0 := by
      simp only [B_slope, p₀, zero_smul, map_zero]
    have hN_cont : Continuous (fun p =>
        ‖AppC.Prop01Perturbation.neumannParameter
          (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B_slope p)‖) :=
      (((ContinuousLinearMap.compL ℝ (LittleHolder L 2 α) (LittleHolder L 2 α)
        (LittleHolder L 2 α)) (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)).symm).continuous.comp
        hB_cont).norm
    exact hN_cont.continuousAt.eventually (Iio_mem_nhds (by simp [hB0,
      AppC.Prop01Perturbation.neumannParameter]))
  have hAll_ev : ∀ᶠ p in 𝓝 p₀,
      stokesOp L α hL hα₀ hα₁ v₀ ψ₀ p (solRaw p) =
        ((0 : ForceO2Space L α), (0 : DivO2Space L α),
          capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p, (0 : ℝ)) ∧
      ParamValid L α p ∧
      (∀ x : ↥cylinderClosure,
        (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val x =
          ((cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p)).val x) ^ (-(1 / 2 : ℝ))) ∧
      (∀ x : ↥cylinderClosure,
        (cyl1Val L α ℝ (invNormal3Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val x =
          ((cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p)).val x) ^ (-(3 / 2 : ℝ))) ∧
      ContinuousAt velRaw p ∧
      ‖AppC.Prop01Perturbation.neumannParameter
        (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B_slope p)‖ < 1 ∧
      ‖solRaw p‖ ≤ B_sol :=
    hSolEq_ev.and (hValid_ev.and (hInvN_ev.and (hInvN3_ev.and (hVel_cont.and (hBSlope_ev.and hSol_bd_ev)))))
  rw [eventually_nhds_iff] at hAll_ev
  obtain ⟨U, hU_sub, hU_open, hp0_U⟩ := hAll_ev
  have hClProp : ∀ p ∈ U,
      ∃ (hp : ParamValid L α p) (u : Velocity L) (π : Pressure L),
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 2 α u ∧
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 1 α π ∧
        ClassicalStokes 1 1 (shiftProfileFun hL p hp.2) u π ∧
        (∀ y ∈ liftedClosedTube (shiftProfileFun hL p hp.2),
          ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) ∧
        ∀ z : ℝ, liftCircle L (velRaw p).val z =
          kinematicVelocity (shiftProfileFun hL p hp.2) u (shiftAx L p z) := by
    intro p hpU
    obtain ⟨hSolEq, hpValid, hInvN_raw, hInvN3_raw, _, hBSlope_lt, hSolBd⟩ := hU_sub p hpU
    have hSlopeVal (z : ℝ) : (cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀.le hα₁.le p)).val
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        1 + (deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2 := by
      have hPer : Function.Periodic (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) L := fun w => by
        have hEq : (fun ζ => liftCircle L p.2.2 (ζ + L)) = liftCircle L p.2.2 :=
          funext (liftCircle_periodic p.2.2)
        have hD : deriv (liftCircle L p.2.2) (w + L) = deriv (liftCircle L p.2.2) w := by
          simpa [deriv_comp_add_const] using congrFun (congrArg deriv hEq) w
        simp [hD]
      have hCont : Continuous (fun w => 1 + p.1 * deriv (liftCircle L p.2.2) w) :=
        continuous_const.add (continuous_const.mul (p.2.2.val.property.1.continuous_deriv (by decide)))
      obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_pos_lower_bound_periodic hL hCont hPer hpValid.2
      have hAdd : ∀ a b : PeriodicCyl0 L α ℝ,
          (a + b).val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
            a.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ +
              b.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
        fun _ _ => rfl
      have hC1 : (cyl1Val L α ℝ (cyl1Const L α (1 : ℝ))).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ = 1 := rfl
      dsimp only [onePlusSlopeSqCyl1, slopeCyl1]
      rw [map_add, hAdd, hC1, cyl1Mul_val_apply, cyl1Mul_val_apply, vpCyl1_val_apply,
        invZCyl1_val_apply hL hα₀.le hα₁.le hc₁ hc₁_le]
      have hx2 : (meridianPointOfCircle 1 z) 2 = z := rfl
      rw [hx2, div_eq_mul_inv]
      ring
    have hInvN : ∀ z : ℝ,
        (cyl1Val L α ℝ (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
          (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
            (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹ := fun z => by
      let b : ℝ := 1 + (deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2
      have hb : 0 ≤ b := by positivity
      change _ = (Real.sqrt b)⁻¹
      rw [hInvN_raw, hSlopeVal, Real.sqrt_eq_rpow, ← Real.rpow_neg hb]
    have hInvN3 : ∀ z : ℝ,
        (cyl1Val L α ℝ (invNormal3Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
          (Real.sqrt (1 + (deriv (liftCircle L p.2.1) z /
            (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2))⁻¹ ^ 3 := fun z => by
      let b : ℝ := 1 + (deriv (liftCircle L p.2.1) z / (1 + p.1 * deriv (liftCircle L p.2.2) z)) ^ 2
      have hb : 0 ≤ b := by positivity
      change _ = (Real.sqrt b)⁻¹ ^ 3
      rw [hInvN3_raw, hSlopeVal, Real.sqrt_eq_rpow, ← Real.rpow_neg hb]
      have h3 : (b ^ (-(1 / 2 : ℝ))) ^ (3 : ℕ) = b ^ (-(1 / 2 : ℝ) * (3 : ℕ)) := by
        rw [← Real.rpow_natCast (b ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul hb]
      change b ^ (-(3 / 2 : ℝ)) = (b ^ (-(1 / 2 : ℝ))) ^ 3
      rw [h3]
      congr 1
      norm_num
    let hZ := shiftProfileFun hL p hpValid.2
    have hhZ := contDiff_shiftProfileFun hL p hpValid.2
    have hpZ := shiftProfileFun_pos hL p hpValid
    let uPhys := pushShiftVel hL hα₀.le hα₁.le p hpValid (solRaw p).1
    let πPhys := pushShiftPres hL hα₀.le hα₁.le p hpValid (solRaw p).2.1
    have hMom0 : stokesMomOp L α hL hα₀.le hα₁.le p (solRaw p) = 0 := congrArg Prod.fst hSolEq
    have hDiv0 : stokesDivOp L α hL hα₀.le hα₁.le p (solRaw p) = 0 :=
      congrArg (fun d => d.2.1) hSolEq
    have hWallCap : stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p (solRaw p) =
        capillaryLoad hL hα₀ hα₁ v₀ ψ₀ p := congrArg (fun d => d.2.2.1) hSolEq
    have hAx0 : stokesAxOp L α hL hα₀.le hα₁.le p (solRaw p) = 0 :=
      congrArg (fun d => d.2.2.2) hSolEq
    have hAug := pushShift_isAugmentedStokesSolution hL hα₀ hα₁ v₀ ψ₀ p hpValid (solRaw p)
      0 0 (AppF.Lemma05StokesAgreement.capillaryLoad 1 hZ) 0
      (AppF.Lemma05StokesAgreement.velocityO2EquivariantOn_capillaryLoad 1 hZ) hInvN hMom0 hDiv0 hAx0
      (fun z => by
        rw [hWallCap]
        obtain ⟨h0, h1, h2⟩ :=
          capillaryLoad_eq_at_meridian hL hα₀ hα₁ v₀ ψ₀ p hpValid hInvN hInvN3 z
        exact ⟨h0.symm, h1.symm, h2.symm⟩)
    dsimp only at hAug
    have hF0 : pushPeriodicField L hZ hhZ hpZ
          (cyl0ToTube0 (compAxCyl0 hL hα₀.le ((contDiff_shiftAxInv hL p hpValid.2).of_le (by norm_num))
            (shiftAxInv_add_L hL p hpValid.2) (0 : ForceO2Space L α).toSub.val)) = 0 := by
      ext q i
      dsimp only [pushPeriodicField, cyl0ToTube0, tubeVal]
      split_ifs <;> rfl
    have hD0 : pushPeriodicField L hZ hhZ hpZ
          (cyl1ToTube1 (compAxPresO2 hL hα₀.le hα₁.le ((contDiff_shiftAxInv hL p hpValid.2).of_le (by norm_num))
            (shiftAxInv_add_L hL p hpValid.2) (0 : DivO2Space L α)).toSub.val) = 0 := by
      ext q
      dsimp only [pushPeriodicField, cyl1ToTube1, tubeVal]
      split_ifs <;> rfl
    rw [hF0, hD0] at hAug
    have hEll0 : (solRaw p).2.2 = 0 :=
      augmentedStokes_capillary_ell_zero (hhZ.of_le (by norm_num)) hpZ hAug
    have huH : HasClosedTubeHolder L hZ 2 α uPhys :=
      hasClosedTubeHolder_pushShiftVel hα₀.le hα₁.le p hpValid (solRaw p).1
    have hpH : HasClosedTubeHolder L hZ 1 α πPhys :=
      (hasClosedTubeHolder_pushPeriodicField hhZ hpZ (by norm_num : 1 ≤ 2) hα₀.le hα₁.le).choose_spec.2
        _ |>.1
    have hClSt : ClassicalStokes 1 1 hZ uPhys πPhys :=
      { velocityInterior := hAug.velocityInterior
        velocityClosure := hAug.velocityClosure
        pressureInterior := hAug.pressureInterior
        pressureClosure := hAug.pressureClosure
        axisymmetric := AppF.Lemma05StokesAgreement.axisymmetricOn_of_velocityO2EquivariantOn
          hAug.velocityEquivariant
        swirlFree := AppF.Lemma05StokesAgreement.swirlFreeOn_of_velocityO2EquivariantOn
          hAug.velocityEquivariant
        momentum := fun y hy => by
          have hm := hAug.momentum y hy
          have hZeroF : (liftField L (0 : Velocity L) y) = 0 := rfl
          simpa [hEll0, hZeroF] using hm
        incompressible := fun y hy => by
          have hd := hAug.incompressible y hy
          have hZeroD : (liftField L (0 : Pressure L) y) = 0 := rfl
          simpa [hZeroD] using hd
        traction := fun y hy => by
          have ht := hAug.traction y hy
          rwa [AppF.Lemma05StokesAgreement.liftField_capillaryLoad] at ht
        axialNormalization := hAug.axialIntegral }
    have hPtBd : ∀ y ∈ liftedClosedTube hZ,
        ‖liftField L uPhys y‖ ≤ B_u ∧ |liftField L πPhys y| ≤ B_p := by
      intro y hy
      let x := (shiftChart hL p hpValid).symm y
      have hx : x ∈ cylinderClosure :=
        (shiftChart_symm_mem_cylinderClosure_iff hL p hpValid y).mpr hy
      have hxy : shiftChart hL p hpValid x = y := (shiftChart hL p hpValid).apply_symm_apply y
      have hU_sol : ‖(solRaw p).1.toSub.val‖ ≤ B_sol := by
        have h1 : ‖(solRaw p).1.toSub.val‖ = ‖(solRaw p).1‖ := rfl
        rw [h1]
        exact (le_max_left _ _).trans hSolBd
      have hP_sol : ‖(solRaw p).2.1.toSub.val‖ ≤ B_sol := by
        have h1 : ‖(solRaw p).2.1.toSub.val‖ = ‖(solRaw p).2.1‖ := rfl
        rw [h1]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans hSolBd
      refine ⟨?_, ?_⟩
      · calc
          ‖liftField L uPhys y‖
              = ‖(cyl2Val L α Cartesian (solRaw p).1.toSub.val).val ⟨x, hx⟩‖ := by
                  rw [← hxy, liftField_pushShiftVel hL hα₀.le hα₁.le p hpValid (solRaw p).1 hx]
          _ ≤ ‖(cyl2Val L α Cartesian (solRaw p).1.toSub.val).val‖ :=
                CylinderHolder.norm_apply_le _ _
          _ ≤ ‖cyl2Val L α Cartesian‖ * ‖(solRaw p).1.toSub.val‖ := by
                change ‖cyl2Val L α Cartesian (solRaw p).1.toSub.val‖ ≤ _
                exact (cyl2Val L α Cartesian).le_opNorm _
          _ ≤ B_u := mul_le_mul_of_nonneg_left hU_sol (ContinuousLinearMap.opNorm_nonneg _)
      · calc
          |liftField L πPhys y|
              = ‖liftField L πPhys y‖ := (Real.norm_eq_abs _).symm
          _ = ‖(cyl1Val L α ℝ (solRaw p).2.1.toSub.val).val ⟨x, hx⟩‖ := by
                  rw [← hxy, liftField_pushShiftPres hL hα₀.le hα₁.le p hpValid (solRaw p).2.1 hx]
          _ ≤ ‖(cyl1Val L α ℝ (solRaw p).2.1.toSub.val).val‖ :=
                CylinderHolder.norm_apply_le _ _
          _ ≤ ‖cyl1Val L α ℝ‖ * ‖(solRaw p).2.1.toSub.val‖ := by
                change ‖cyl1Val L α ℝ (solRaw p).2.1.toSub.val‖ ≤ _
                exact (cyl1Val L α ℝ).le_opNorm _
          _ ≤ B_p := mul_le_mul_of_nonneg_left hP_sol (ContinuousLinearMap.opNorm_nonneg _)
    refine ⟨hpValid, uPhys, πPhys, huH, hpH, hClSt, hPtBd, fun z => ?_⟩
    have hSlope : (slopeLittle2 hL hα₀.le hα₁.le p).val z =
        deriv (liftCircle L hZ) (shiftAx L p z) := by
      have hInv := (AppC.Prop01Perturbation.perturbedInverse_isInverse
        (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B_slope p) hBSlope_lt).2
      have hApp := congrArg
        (fun M : LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α =>
          liftCircle L (M (S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.1)).val z)
        hInv
      have hLHS : liftCircle L
            ((((ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α) :
                LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α) + B_slope p).comp
              (AppC.Prop01Perturbation.perturbedInverse
                (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B_slope p)))
              (S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.1)).val z =
          (1 + p.1 * deriv (liftCircle L p.2.2.val) z) *
            liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z := by
        change ((slopeLittle2 hL hα₀.le hα₁.le p +
            B_slope p (slopeLittle2 hL hα₀.le hα₁.le p)) (z : AddCircle L)) = _
        rw [littleHolder_add_apply]
        have hBVal : (B_slope p (slopeLittle2 hL hα₀.le hα₁.le p)) (z : AddCircle L) =
            (p.1 * deriv (liftCircle L p.2.2.val) z) *
              liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z := by
          dsimp only [B_slope]
          rw [S07.Lemma03HolderProduct.littleHolderMul_apply]
          have hD : (p.1 • S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.2 :
                LittleHolder L 2 α) (z : AddCircle L) =
              p.1 * deriv (liftCircle L p.2.2.val) z := by
            rw [littleHolder_smul_apply]
            exact congrArg (p.1 * ·)
              (congrFun (S07.Prop01AxialDerivative.liftCircle_axialDerivative p.2.2) z)
          rw [hD]
          rfl
        rw [hBVal]
        change liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z +
            p.1 * deriv (liftCircle L p.2.2.val) z *
              liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z = _
        ring
      have hOneApp : (1 : LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α)
          (S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.1) =
          S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.1 := rfl
      have hRHS : liftCircle L (S07.Prop01AxialDerivative.axialDerivative (k := 2) p.2.1).val z =
          deriv (liftCircle L p.2.1.val) z :=
        congrFun (S07.Prop01AxialDerivative.liftCircle_axialDerivative p.2.1) z
      rw [hLHS, hOneApp, hRHS] at hApp
      have hZPos : (1 + p.1 * deriv (liftCircle L p.2.2.val) z) ≠ 0 := (hpValid.2 z).ne'
      rw [deriv_shiftProfileFun hL p hpValid z]
      calc liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z
          = (liftCircle L (slopeLittle2 hL hα₀.le hα₁.le p).val z *
              (1 + p.1 * deriv (liftCircle L p.2.2.val) z)) *
              (1 + p.1 * deriv (liftCircle L p.2.2.val) z)⁻¹ := by
            rw [mul_inv_cancel_right₀ hZPos]
        _ = deriv (liftCircle L p.2.1.val) z * (1 + p.1 * deriv (liftCircle L p.2.2.val) z)⁻¹ := by
            rw [mul_comm _ (1 + _), hApp]
    let x := meridianPointOfCircle 1 z
    have hxCl := meridianPointOfCircle_mem_closure (z := z) zero_le_one (le_rfl : (1 : ℝ) ≤ 1)
    have hPtWall : shiftChart hL p hpValid x =
        WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0, shiftAx L p z] := by
      have hH : liftCircle L hZ (shiftAx L p z) = liftCircle L p.2.1.val z := by
        rw [liftCircle_shiftProfileFun, shiftAxInv_shiftAx]
      rw [shiftChart_meridianPointOfCircle, hH]
    have hUVal : ∀ k : Fin 3,
        liftCircle L (meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α k) (solRaw p).1.toSub.val)).val z =
          liftField L uPhys (shiftChart hL p hpValid x) k := by
      intro k
      rw [meridianTrace2CLM_apply, cyl2ProjCLM_val_apply,
        ← liftField_pushShiftVel hL hα₀.le hα₁.le p hpValid (solRaw p).1 hxCl]
    rw [hVelDef p]
    change liftCircle L ((meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 0) (solRaw p).1.toSub.val)).val -
        (S07.Lemma03HolderProduct.holderProfileMul hα₀.le hα₁.le
          (slopeLittle2 hL hα₀.le hα₁.le p).val
          (meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 2) (solRaw p).1.toSub.val))).val) z = _
    have hSub : liftCircle L ((meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 0) (solRaw p).1.toSub.val)).val -
          (S07.Lemma03HolderProduct.holderProfileMul hα₀.le hα₁.le
            (slopeLittle2 hL hα₀.le hα₁.le p).val
            (meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 2) (solRaw p).1.toSub.val))).val) z =
        liftCircle L (meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 0) (solRaw p).1.toSub.val)).val z -
          (slopeLittle2 hL hα₀.le hα₁.le p).val z *
            liftCircle L (meridianTrace2CLM L α hα₀ ((cyl2ProjCLM L α 2) (solRaw p).1.toSub.val)).val z := rfl
    rw [hSub, hUVal 0, hUVal 2, hSlope, hPtWall]
    change (liftField L uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0, shiftAx L p z])).ofLp 0 -
        deriv (liftCircle L hZ) (shiftAx L p z) *
          (liftField L uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0, shiftAx L p z])).ofLp 2 =
      kinematicVelocity hZ uPhys (shiftAx L p z)
    have hPos : 0 < liftCircle L hZ (shiftAx L p z) := hpZ (shiftAx L p z : AddCircle L)
    have hNorm : ‖(WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0] : Transverse)‖ =
        liftCircle L hZ (shiftAx L p z) := by
      have hSq : ‖(WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0] : Transverse)‖ ^ 2 =
          (liftCircle L hZ (shiftAx L p z)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [pow_two]
      exact (sq_eq_sq₀ (norm_nonneg _) hPos.le).mp hSq
    dsimp only [kinematicVelocity, radialVelocity, axialVelocity, liftField]
    have hProj : periodicProjection L
          (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0, shiftAx L p z]) =
        (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0], (shiftAx L p z : AddCircle L)) := rfl
    simp only [Function.comp_apply]
    rw [hProj, hNorm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    have hDiv : (liftCircle L hZ (shiftAx L p z) *
          (uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0],
            (shiftAx L p z : AddCircle L))).ofLp 0) /
          liftCircle L hZ (shiftAx L p z) =
        (uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0],
          (shiftAx L p z : AddCircle L))).ofLp 0 :=
      mul_div_cancel_left₀ _ hPos.ne'
    rw [hDiv]
  have hMem_smooth : ∀ p ∈ U,
      p.2.1.val ∈ smoothHolderProfiles L 3 α →
      p.2.2.val ∈ smoothHolderProfiles L 3 α →
      velRaw p ∈ closure (smoothHolderProfiles L 2 α) := by
    intro p hpU hvSm hψSm
    obtain ⟨hpValid, uPhys, πPhys, _huH, _hpH, hClSt, _hPtBd, hVelEq⟩ := hClProp p hpU
    let hZ := shiftProfileFun hL p hpValid.2
    have hvTop : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L p.2.1.val) := hvSm
    have hψTop : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L p.2.2.val) := hψSm
    have hShiftTop : ContDiff ℝ (↑(⊤ : ℕ∞)) (shiftAx L p) := by
      change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => z + p.1 * liftCircle L p.2.2.val z)
      exact contDiff_id.add (contDiff_const.mul hψTop)
    have hShiftInvTop : ContDiff ℝ (↑(⊤ : ℕ∞)) (shiftAxInv hL p hpValid.2) :=
      contDiff_shiftAxInv_of hL p hpValid.2 (by simp) hShiftTop
    have hhZTop : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L hZ) :=
      hvTop.comp hShiftInvTop
    have hhZ5 : ContDiff ℝ (5 + 1 : ℕ) (liftCircle L hZ) :=
      hhZTop.of_le (by norm_cast)
    have hhZ6 : ContDiff ℝ (6 + 1 : ℕ) (liftCircle L hZ) :=
      hhZTop.of_le (by norm_cast)
    let hZ_hp5 : HolderProfile L (2 + 3) α := HolderProfile.ofContDiffSucc hL hα₀.le hα₁.le hhZ5
    let hZ_hp6 : HolderProfile L (3 + 3) α := HolderProfile.ofContDiffSucc hL hα₀.le hα₁.le hhZ6
    have hpZ : ∀ z : AddCircle L, 0 < hZ z := shiftProfileFun_pos hL p hpValid
    have hu4 : HasClosedTubeHolder L hZ (2 + 2) α uPhys :=
      (classicalStokes_hasClosedTubeHolder hS07 L 1 1 one_pos one_pos 2 α hα₀ hα₁
        hZ_hp5 hpZ hClSt).1
    obtain ⟨Ju, hJuVal, M, H, hB⟩ := hu4
    obtain ⟨C_wall, hCw0, hWallBd⟩ :=
      wallPullbackClosedPatchJets (m := 3) hα₀.le hα₁.le hZ_hp6 hpZ 4 (by norm_num)
    obtain ⟨Jw, _⟩ := hWallBd Ju hJuVal ⟨M, H, hB, le_rfl⟩
    have hWallCD : ContDiff ℝ (4 : ℕ∞) (wallPullback L hZ uPhys) :=
      contDiffOn_univ.mp Jw.contDiffOn
    have hU_CD : ContDiff ℝ (4 : ℕ∞) (fun z : ℝ => wallPullback L hZ uPhys (0, shiftAx L p z)) :=
      hWallCD.comp (contDiff_const.prodMk (hShiftTop.of_le (by exact_mod_cast le_top)))
    have hD_hZ : ContDiff ℝ (4 : ℕ∞) (deriv (liftCircle L hZ) ∘ shiftAx L p) := by
      have hD : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (liftCircle L hZ)) :=
        (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp hhZTop |>.2.2
      exact (hD.comp hShiftTop).of_le (by exact_mod_cast le_top)
    have hVel4 : ContDiff ℝ (4 : ℕ∞) (liftCircle L (velRaw p).val) := by
      have hEq : liftCircle L (velRaw p).val = fun z : ℝ =>
          wallPullback L hZ uPhys (0, shiftAx L p z) 0 -
            (deriv (liftCircle L hZ) (shiftAx L p z)) *
              wallPullback L hZ uPhys (0, shiftAx L p z) 2 := by
        funext z
        rw [hVelEq z]
        have hPos : 0 < liftCircle L hZ (shiftAx L p z) := hpZ (shiftAx L p z : AddCircle L)
        have hWallEq : AppC.Prop01GraphBoundary.wallParam (liftCircle L hZ) 0 (shiftAx L p z) =
            WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0, shiftAx L p z] := by
          ext i; fin_cases i <;> simp [AppC.Prop01GraphBoundary.wallParam]
        have hProjWall : periodicProjection L
              (AppC.Prop01GraphBoundary.wallParam (liftCircle L hZ) 0 (shiftAx L p z)) =
            (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0], (shiftAx L p z : AddCircle L)) := by
          rw [hWallEq]; rfl
        have hNorm : ‖(WithLp.toLp 2 ![liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z), 0] :
              Transverse)‖ = liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z) := by
          have hSq : ‖(WithLp.toLp 2 ![liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z), 0] :
                Transverse)‖ ^ 2 = (liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z)) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [pow_two]
          exact (sq_eq_sq₀ (norm_nonneg _) hPos.le).mp hSq
        have hWall0 : wallPullback L hZ uPhys (0, shiftAx L p z) =
            uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0], (shiftAx L p z : AddCircle L)) := by
          change uPhys (periodicProjection L
            (AppC.Prop01GraphBoundary.wallParam (liftCircle L hZ) 0 (shiftAx L p z))) = _
          rw [hProjWall]
        rw [hWall0]
        dsimp only [kinematicVelocity, radialVelocity, axialVelocity]
        rw [hNorm]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
        have hDiv : (liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z) *
              (uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0],
                (shiftAx L p z : AddCircle L))).ofLp 0) /
              liftCircle L (shiftProfileFun hL p hpValid.2) (shiftAx L p z) =
            (uPhys (WithLp.toLp 2 ![liftCircle L hZ (shiftAx L p z), 0],
              (shiftAx L p z : AddCircle L))).ofLp 0 :=
          mul_div_cancel_left₀ _ hPos.ne'
        rw [hDiv]
      rw [hEq]
      have h0 : ContDiff ℝ (4 : ℕ∞) (fun z => wallPullback L hZ uPhys (0, shiftAx L p z) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.comp hU_CD
      have h2 : ContDiff ℝ (4 : ℕ∞) (fun z => wallPullback L hZ uPhys (0, shiftAx L p z) 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp hU_CD
      exact h0.sub (hD_hZ.mul h2)
    let w3 : HolderProfile L 3 α := HolderProfile.ofContDiffSucc hL hα₀.le hα₁.le
      (by simpa using hVel4)
    have hMem := holderProfile_succ_mem_littleHolder L α 2 hL hα₀ hα₁ w3
    have hInclEq : holderInclCLM L α 2 hL hα₀.le hα₁.le w3 = velRaw p := Subtype.ext rfl
    rwa [hInclEq] at hMem
  have hMem_all : ∀ p ∈ U, velRaw p ∈ closure (smoothHolderProfiles L 2 α) := by
    intro p hpU
    have hCont : ContinuousAt velRaw p := (hU_sub p hpU).2.2.2.2.1
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hSubBall⟩ := Metric.isOpen_iff.mp hU_open p hpU
    obtain ⟨δ₂, hδ₂, hBallCont⟩ := Metric.continuousAt_iff.mp hCont (ε / 2) (half_pos hε)
    let r : ℝ := min δ₁ δ₂
    have hr : 0 < r := lt_min hδ₁ hδ₂
    obtain ⟨g₁, hg₁_sm, hg₁_dist⟩ := (mem_closure_smoothHolderProfiles_iff p.2.1.val).mp
      p.2.1.property r hr
    obtain ⟨g₂, hg₂_sm, hg₂_dist⟩ := (mem_closure_smoothHolderProfiles_iff p.2.2.val).mp
      p.2.2.property r hr
    let g₁' : LittleHolder L 3 α := ⟨g₁, subset_closure hg₁_sm⟩
    let g₂' : LittleHolder L 3 α := ⟨g₂, subset_closure hg₂_sm⟩
    let q : Param L α := (p.1, g₁', g₂')
    have hqDist : dist q p < r := by
      have d1 : dist g₁' p.2.1 < r := by
        change (holderEDist L 3 α g₁ p.2.1.val).toReal < r
        simpa [holderEDist_comm] using hg₁_dist
      have d2 : dist g₂' p.2.2 < r := by
        change (holderEDist L 3 α g₂ p.2.2.val).toReal < r
        simpa [holderEDist_comm] using hg₂_dist
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [q, hr], max_lt d1 d2⟩
    have hqU : q ∈ U := hSubBall (hqDist.trans_le (min_le_left _ _))
    have hqMem := hMem_smooth q hqU hg₁_sm hg₂_sm
    obtain ⟨y, hySm, hyDist⟩ := Metric.mem_closure_iff.mp hqMem (ε / 2) (half_pos hε)
    have hVelDist : dist (velRaw q) (velRaw p) < ε / 2 :=
      hBallCont (hqDist.trans_le (min_le_right _ _))
    refine ⟨y, hySm, ?_⟩
    have hTri : dist (velRaw p) y ≤ dist (velRaw p) (velRaw q) + dist (velRaw q) y :=
      dist_triangle _ _ _
    have hQP : dist (velRaw p) (velRaw q) < ε / 2 := by
      rw [dist_comm]
      exact hVelDist
    exact hTri.trans_lt (add_halves ε ▸ add_lt_add hQP hyDist)
  let S : Submodule ℝ (HolderProfile L 2 α) :=
    ({ carrier := smoothHolderProfiles L 2 α
       zero_mem' := by
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (0 : HolderProfile L 2 α))
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ℝ => (0 : ℝ))
         exact contDiff_const
       add_mem' := fun {f g} hf hg => by
         have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f) := hf
         have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L g) := hg
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (f + g))
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => liftCircle L f x + liftCircle L g x)
         exact hf'.add hg'
       smul_mem' := fun a {f} hf => by
         have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f) := hf
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (a • f))
         change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => a • liftCircle L f x)
         exact hf'.const_smul a } :
      Submodule ℝ (HolderProfile L 2 α)).topologicalClosure
  let coeLittle : LittleHolder L 2 α →L[ℝ] HolderProfile L 2 α :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_subtype_val }
  let := Classical.propDecidable
  let G : Param L α → LittleHolder L 2 α := fun p =>
    if hp : velRaw p ∈ closure (smoothHolderProfiles L 2 α) then ⟨velRaw p, hp⟩ else 0
  have hG_eq : ∀ p ∈ U, (G p).val = velRaw p := fun p hp => by
    have hD : G p = ⟨velRaw p, hMem_all p hp⟩ := by
      dsimp only [G]
      exact dite_eq_left (hMem_all p hp)
    exact congrArg Subtype.val hD
  have hG_an : AnalyticAt ℝ G p₀ :=
    analyticAt_codRestrict_closedSubmodule_via S (Submodule.isClosed_topologicalClosure _)
      coeLittle (fun _ => rfl) Subtype.val_injective (fun y hy => ⟨y, hy⟩) (fun _ _ => rfl)
      (fun hf _ => hf.subtype_mk _) hVel_an
      (Filter.eventually_of_mem (hU_open.mem_nhds hp0_U) hMem_all)
      (Filter.eventually_of_mem (hU_open.mem_nhds hp0_U) hG_eq)
  refine ⟨U, G, B_u, B_p, hU_open, hp0_U, hG_an,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hB_sol_nn,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hB_sol_nn, fun p hpU => ?_⟩
  obtain ⟨hpValid, uPhys, πPhys, huH, hpH, hClSt, hPtBd, hVelEq⟩ := hClProp p hpU
  refine ⟨hpValid, uPhys, πPhys, huH, hpH, hClSt, hPtBd, fun z => ?_⟩
  simpa [hG_eq p hpU] using hVelEq z

/-- On an open neighborhood of `((0 : ℝ), v₀, ψ₀)` in `Param L α`, the pulled-back normalized
Stokes system with capillary load defines an analytic map `G : Param L α → LittleHolder L 2 α`
representing the exact normal graph velocity of the unique `ClassicalStokes 1 1` solution on the
reparameterized tube `shiftProfileFun`, together with uniform `L^∞` bounds on the fields. -/
theorem exists_bounded_analytic_shift_stokes_family {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hS07 : S07.Lemma02Statement.statement) :
    ∃ (U : Set (Param L α)) (G : Param L α → LittleHolder L 2 α) (B_u B_p : ℝ),
      IsOpen U ∧ ((0 : ℝ), v₀, ψ₀) ∈ U ∧
      AnalyticAt ℝ G ((0 : ℝ), v₀, ψ₀) ∧
      0 ≤ B_u ∧ 0 ≤ B_p ∧
      ∀ p ∈ U, ∃ hp : ParamValid L α p, ∃ (u : Velocity L) (π : Pressure L),
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 2 α u ∧
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 1 α π ∧
        ClassicalStokes 1 1 (shiftProfileFun hL p hp.2) u π ∧
        (∀ y ∈ liftedClosedTube (shiftProfileFun hL p hp.2),
          ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) ∧
        ∀ z : ℝ, liftCircle L (G p).val z =
          kinematicVelocity (shiftProfileFun hL p hp.2) u (shiftAx L p z) :=
  exists_analytic_shift_stokes_family_core hL hα₀ hα₁ v₀ ψ₀ hv₀ hS07

/-- On an open neighborhood of `((0 : ℝ), v₀, ψ₀)` in `Param L α`, the pulled-back normalized
Stokes system with capillary load defines an analytic map `G : Param L α → LittleHolder L 2 α`
representing the exact normal graph velocity of the unique `ClassicalStokes 1 1` solution on the
reparameterized tube `shiftProfileFun`. -/
theorem exists_analytic_shift_stokes_family {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα₁ : α < 1) (v₀ ψ₀ : LittleHolder L 3 α)
    (hv₀ : ∀ z : AddCircle L, 0 < v₀ z)
    (hS07 : S07.Lemma02Statement.statement) :
    ∃ (U : Set (Param L α)) (G : Param L α → LittleHolder L 2 α),
      IsOpen U ∧ ((0 : ℝ), v₀, ψ₀) ∈ U ∧
      AnalyticAt ℝ G ((0 : ℝ), v₀, ψ₀) ∧
      ∀ p ∈ U, ∃ hp : ParamValid L α p, ∃ (u : Velocity L) (π : Pressure L),
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 2 α u ∧
        HasClosedTubeHolder L (shiftProfileFun hL p hp.2) 1 α π ∧
        ClassicalStokes 1 1 (shiftProfileFun hL p hp.2) u π ∧
        ∀ z : ℝ, liftCircle L (G p).val z =
          kinematicVelocity (shiftProfileFun hL p hp.2) u (shiftAx L p z) := by
  obtain ⟨U, G, _, _, hU, hp0, hG, _, _, hProp⟩ :=
    exists_analytic_shift_stokes_family_core hL hα₀ hα₁ v₀ ψ₀ hv₀ hS07
  refine ⟨U, G, hU, hp0, hG, fun p hpU => ?_⟩
  obtain ⟨hp, u, π, hu, hπ, hs, _, hVel⟩ := hProp p hpU
  exact ⟨hp, u, π, hu, hπ, hs, hVel⟩

end Analyticity

end

end DropFormation.Manuscript.S01.Theorem01ExteriorShift