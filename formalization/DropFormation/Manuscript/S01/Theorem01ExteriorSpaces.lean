import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppC.Prop01CompactPrimitive
import DropFormation.Manuscript.AppC.Prop01CylinderHolder
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01Perturbation
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.S07.Lemma03HolderProduct
import DropFormation.Manuscript.S07.Prop01AxialDerivative

/-!
# Banach spaces and pulled-back Stokes maps for exterior smoothing

Defines the periodic `C^{k, α}` spaces on the fixed unit cylinder and on the
wall, proves completeness via closed submodules (`UniformLimitsDeriv`), and
sets up the pulled-back augmented Stokes operator and meridian trace map for
`Theorem01Exterior.lean`.
-/

namespace DropFormation.Manuscript.S01.Theorem01ExteriorSpaces

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal NNReal Topology
open DropFormation (LittleHolder HolderProfile circleJet liftCircle smoothHolderProfiles
  holderEDist)
open DropFormation.Manuscript.AppC.Prop01CylinderHolder
open DropFormation.Manuscript.AppC.Prop01GraphBoundary (normalFactor wallParam)
open DropFormation.Manuscript.AppC.Prop01Perturbation
open DropFormation.Manuscript.S07.Lemma02Statement

noncomputable section

section PeriodicCylinderBanach

/-- Axial translation by period `L` on `Cartesian`. -/
def axialPeriodShift (L : ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![x 0, x 1, x 2 + L]

@[simp] theorem axialPeriodShift_apply (L : ℝ) (x : Cartesian) :
    (axialPeriodShift L x 0 = x 0) ∧ (axialPeriodShift L x 1 = x 1) ∧
      (axialPeriodShift L x 2 = x 2 + L) :=
  ⟨rfl, rfl, rfl⟩

private theorem transverse_axialPeriodShift (L : ℝ) (x : Cartesian) :
    (WithLp.toLp 2 ![(axialPeriodShift L x) 0, (axialPeriodShift L x) 1] : Transverse) =
      WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

theorem axialPeriodShift_mem_cylinderClosure (L : ℝ) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    axialPeriodShift L x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff, transverse_axialPeriodShift, ← mem_cylinderClosure_iff]
  exact hx

theorem axialPeriodShift_mem_cylinderTube (L : ℝ) {x : Cartesian} (hx : x ∈ cylinderTube) :
    axialPeriodShift L x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(axialPeriodShift L x) 0, (axialPeriodShift L x) 1] : Transverse)‖ < 1
  rw [transverse_axialPeriodShift]
  exact hx

theorem mem_cylinderClosure_of_axialPeriodShift (L : ℝ) {x : Cartesian}
    (hx : axialPeriodShift L x ∈ cylinderClosure) : x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  rw [mem_cylinderClosure_iff, transverse_axialPeriodShift] at hx
  exact hx

/-- The closed submodule of `L`-periodic `C^α` fields on `cylinderClosure`. -/
def periodicCyl0Submodule (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (CylinderHolder α F) where
  carrier := {f | ∀ x : ↥cylinderClosure,
    f ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ = f x}
  zero_mem' := fun _ => rfl
  add_mem' := fun {f g} hf hg x => by
    change f ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ +
        g ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ = f x + g x
    rw [hf x, hg x]
  smul_mem' := fun r f hf x => by
    change r • f ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ = r • f x
    rw [hf x]

theorem isClosed_periodicCyl0Submodule (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (periodicCyl0Submodule L α F : Set (CylinderHolder α F)) := by
  have hEq : (periodicCyl0Submodule L α F : Set (CylinderHolder α F)) =
      ⋂ x : ↥cylinderClosure,
        {f : CylinderHolder α F |
          f ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ = f x} := by
    ext f
    simp [periodicCyl0Submodule]
  rw [hEq]
  refine isClosed_iInter fun x => isClosed_eq
    (continuous_eval α F ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩)
    (continuous_eval α F x)

/-- `L`-periodic `C^α` fields on `cylinderClosure`. -/
abbrev PeriodicCyl0 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(periodicCyl0Submodule L α F)

instance instCompleteSpacePeriodicCyl0 (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (PeriodicCyl0 L α F) :=
  (isClosed_periodicCyl0Submodule L α F).completeSpace_coe

/-- Pointwise multiplication on scalar `PeriodicCyl0 L α ℝ` (reusing the `Submodule` linear structure to avoid `Module` diamonds). -/
instance instOnePeriodicCyl0 (L α : ℝ) : One (PeriodicCyl0 L α ℝ) :=
  ⟨⟨1, fun _ => rfl⟩⟩

instance instMulPeriodicCyl0 (L α : ℝ) : Mul (PeriodicCyl0 L α ℝ) :=
  ⟨fun f g => ⟨f.val * g.val, fun x => by
    change f.val ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ *
        g.val ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩ = f.val x * g.val x
    rw [f.property x, g.property x]⟩⟩

@[simp] theorem periodicCyl0_coe_mul {L α : ℝ} (f g : PeriodicCyl0 L α ℝ)
    (x : ↥cylinderClosure) : (f * g).val x = f.val x * g.val x := rfl

@[simp] theorem periodicCyl0_coe_one {L α : ℝ} (x : ↥cylinderClosure) :
    ((1 : PeriodicCyl0 L α ℝ).val x) = 1 := rfl

instance instCommRingPeriodicCyl0 (L α : ℝ) : CommRing (PeriodicCyl0 L α ℝ) where
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  left_distrib a b c := Subtype.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Subtype.ext (right_distrib a.val b.val c.val)
  zero_mul a := Subtype.ext (zero_mul a.val)
  mul_zero a := Subtype.ext (mul_zero a.val)
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)
  npow := npowRec

instance instNormedCommRingPeriodicCyl0 (L α : ℝ) : NormedCommRing (PeriodicCyl0 L α ℝ) where
  dist_eq f g := by rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le f g := by
    change ‖(f.val * g.val : CylinderHolder α ℝ)‖ ≤ ‖f.val‖ * ‖g.val‖
    exact norm_mul_le f.val g.val

instance instAlgebraPeriodicCyl0 (L α : ℝ) : Algebra ℝ (PeriodicCyl0 L α ℝ) :=
  Algebra.ofModule
    (fun r x y => Subtype.ext (by ext z; exact smul_mul_assoc r (x.val z) (y.val z)))
    (fun r x y => Subtype.ext (by ext z; exact mul_smul_comm r (x.val z) (y.val z)))

instance instNormOneClassPeriodicCyl0 (L α : ℝ) : NormOneClass (PeriodicCyl0 L α ℝ) where
  norm_one := by
    change ‖(1 : CylinderHolder α ℝ)‖ = 1
    exact norm_one

instance instNormedAlgebraPeriodicCyl0 (L α : ℝ) : NormedAlgebra ℝ (PeriodicCyl0 L α ℝ) where
  norm_smul_le := fun a f => norm_smul_le a f.val

@[simp] theorem periodicCyl0_coe_algebraMap {L α : ℝ} (r : ℝ) (x : ↥cylinderClosure) :
    ((algebraMap ℝ (PeriodicCyl0 L α ℝ) r).val x) = r := by
  change (r • (1 : PeriodicCyl0 L α ℝ)).val x = r
  simp

/-- Constant `PeriodicCyl0` field. -/
def periodicCyl0Const (L α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] PeriodicCyl0 L α F :=
  let mkConst (v : F) : CylinderHolder α F :=
    CylinderHolder.ofBounds (f := fun _ : ↥cylinderClosure => v) continuous_const ‖v‖ 0
      (norm_nonneg _) le_rfl (fun _ => le_rfl)
      (fun _ _ => by simp only [sub_self, norm_zero]; positivity)
  LinearMap.mkContinuous
    { toFun := fun v => ⟨mkConst v, fun _ => rfl⟩
      map_add' := fun u v => by ext x; simp [mkConst, CylinderHolder.ofBounds_apply]
      map_smul' := fun r v => by ext x; simp [mkConst, CylinderHolder.ofBounds_apply] }
    1 (fun v => by
      change ‖mkConst v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact (CylinderHolder.norm_ofBounds_le _ ‖v‖ 0 (norm_nonneg _) le_rfl
        (fun _ => le_rfl) (fun _ _ => by simp only [sub_self, norm_zero]; positivity)).trans_eq
        (add_zero ‖v‖))

@[simp] theorem periodicCyl0Const_apply {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) (x : ↥cylinderClosure) :
    (periodicCyl0Const L α v).val x = v := rfl

/-- Post-composition with a fixed continuous linear map on `PeriodicCyl0`. -/
def periodicCyl0CompCLM (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : PeriodicCyl0 L α E →L[ℝ] PeriodicCyl0 L α F :=
  let mkComp (u : PeriodicCyl0 L α E) : CylinderHolder α F :=
    CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => T (u.val x))
      (T.continuous.comp u.val.continuous_toFun)
      (‖T‖ * ‖u.val‖) (‖T‖ * ‖u.val‖) (by positivity) (by positivity)
      (fun x => (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg _)))
      (fun x y => by
        rw [← map_sub]
        exact ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) (norm_nonneg _))).trans_eq
          (by ring))
  LinearMap.mkContinuous
    { toFun := fun u => ⟨mkComp u, fun x => by
        simp only [mkComp, CylinderHolder.ofBounds_apply]
        exact congrArg T (u.property x)⟩
      map_add' := fun u v => by
        ext x
        change T ((u + v).val x) = T (u.val x) + T (v.val x)
        rw [← map_add]; rfl
      map_smul' := fun r u => by
        ext x
        change T ((r • u).val x) = r • T (u.val x)
        rw [← map_smul]; rfl }
    (2 * ‖T‖) (fun u => by
      change ‖mkComp u‖ ≤ 2 * ‖T‖ * ‖u.val‖
      have hB := CylinderHolder.norm_ofBounds_le
        (f := fun x : ↥cylinderClosure => T (u.val x))
        (T.continuous.comp u.val.continuous_toFun)
        (‖T‖ * ‖u.val‖) (‖T‖ * ‖u.val‖) (by positivity) (by positivity)
        (fun x => (T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg _)))
        (fun x y => by
          rw [← map_sub]
          exact ((T.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) (norm_nonneg _))).trans_eq
            (by ring))
      exact hB.trans (by ring_nf; rfl))

@[simp] theorem periodicCyl0CompCLM_apply {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (u : PeriodicCyl0 L α E) (x : ↥cylinderClosure) :
    (periodicCyl0CompCLM L α T u).val x = T (u.val x) := rfl

/-- Pointwise bilinear combination on `PeriodicCyl0`. -/
def periodicCyl0BilinCLM (L α : ℝ) {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) :
    PeriodicCyl0 L α E →L[ℝ] PeriodicCyl0 L α G →L[ℝ] PeriodicCyl0 L α F :=
  let mkBilin (u : PeriodicCyl0 L α E) (v : PeriodicCyl0 L α G) : CylinderHolder α F :=
    CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => B (u.val x) (v.val x))
      (Continuous.clm_apply (B.continuous.comp u.val.continuous_toFun) v.val.continuous_toFun)
      (‖B‖ * ‖u.val‖ * ‖v.val‖) (2 * ‖B‖ * ‖u.val‖ * ‖v.val‖)
      (by positivity) (by positivity)
      (fun x => (B.le_opNorm₂ (u.val x) (v.val x)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg B))
          (v.val.norm_apply_le x) (norm_nonneg _) (by positivity)))
      (fun x y => by
        have hSplit : B (u.val x) (v.val x) - B (u.val y) (v.val y) =
            B (u.val x) (v.val x - v.val y) + B (u.val x - u.val y) (v.val y) := by
          simp only [map_sub, sub_apply]; abel
        rw [hSplit]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖B (u.val x) (v.val x - v.val y)‖ ≤
            ‖B‖ * ‖u.val‖ * (‖v.val‖ * dist x.1 y.1 ^ α) :=
          (B.le_opNorm₂ _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg B))
              (v.val.norm_sub_le_holder x y) (norm_nonneg _) (by positivity))
        have h2 : ‖B (u.val x - u.val y) (v.val y)‖ ≤
            ‖B‖ * (‖u.val‖ * dist x.1 y.1 ^ α) * ‖v.val‖ :=
          (B.le_opNorm₂ _ _).trans
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) (norm_nonneg B))
              (v.val.norm_apply_le y) (norm_nonneg _) (by positivity))
        linarith only [h1, h2])
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ⟨mkBilin u v, fun x => by
            simp only [mkBilin, CylinderHolder.ofBounds_apply]
            exact congrArg₂ (fun a b => B a b) (u.property x) (v.property x)⟩
          map_add' := fun v₁ v₂ => by
            ext x
            change B (u.val x) (v₁.val x + v₂.val x) = B (u.val x) (v₁.val x) + B (u.val x) (v₂.val x)
            exact map_add (B (u.val x)) (v₁.val x) (v₂.val x)
          map_smul' := fun r v => by
            ext x
            change B (u.val x) (r • v.val x) = r • B (u.val x) (v.val x)
            exact map_smul (B (u.val x)) r (v.val x) }
      map_add' := fun u₁ u₂ => by
        ext v x
        change B (u₁.val x + u₂.val x) (v.val x) = B (u₁.val x) (v.val x) + B (u₂.val x) (v.val x)
        rw [map_add, add_apply]
      map_smul' := fun r u => by
        ext v x
        change B (r • u.val x) (v.val x) = r • B (u.val x) (v.val x)
        rw [map_smul, smul_apply] }
    (3 * ‖B‖) (fun u v => by
      change ‖mkBilin u v‖ ≤ 3 * ‖B‖ * ‖u.val‖ * ‖v.val‖
      have hB := CylinderHolder.norm_ofBounds_le
        (f := fun x : ↥cylinderClosure => B (u.val x) (v.val x))
        (Continuous.clm_apply (B.continuous.comp u.val.continuous_toFun) v.val.continuous_toFun)
        (‖B‖ * ‖u.val‖ * ‖v.val‖) (2 * ‖B‖ * ‖u.val‖ * ‖v.val‖)
        (by positivity) (by positivity)
        (fun x => (B.le_opNorm₂ (u.val x) (v.val x)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg B))
            (v.val.norm_apply_le x) (norm_nonneg _) (by positivity)))
        (fun x y => by
          have hSplit : B (u.val x) (v.val x) - B (u.val y) (v.val y) =
              B (u.val x) (v.val x - v.val y) + B (u.val x - u.val y) (v.val y) := by
            simp only [map_sub, sub_apply]; abel
          rw [hSplit]
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖B (u.val x) (v.val x - v.val y)‖ ≤
              ‖B‖ * ‖u.val‖ * (‖v.val‖ * dist x.1 y.1 ^ α) :=
            (B.le_opNorm₂ _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (norm_nonneg B))
                (v.val.norm_sub_le_holder x y) (norm_nonneg _) (by positivity))
          have h2 : ‖B (u.val x - u.val y) (v.val y)‖ ≤
              ‖B‖ * (‖u.val‖ * dist x.1 y.1 ^ α) * ‖v.val‖ :=
            (B.le_opNorm₂ _ _).trans
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) (norm_nonneg B))
                (v.val.norm_apply_le y) (norm_nonneg _) (by positivity))
          linarith only [h1, h2])
      exact hB.trans (by ring_nf; rfl))

@[simp] theorem periodicCyl0BilinCLM_apply {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl0 L α E) (v : PeriodicCyl0 L α G)
    (x : ↥cylinderClosure) :
    (periodicCyl0BilinCLM L α B u v).val x = B (u.val x) (v.val x) := by
  dsimp only [periodicCyl0BilinCLM, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact CylinderHolder.ofBounds_apply _ _ _ _ _ _ _ x

theorem periodicCyl0BilinCLM_norm_le_of_bound {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (u : PeriodicCyl0 L α E) (v : PeriodicCyl0 L α G) :
    ‖periodicCyl0BilinCLM L α B u v‖ ≤ 3 * C * ‖u‖ * ‖v‖ := by
  let mkBilin : CylinderHolder α F :=
    CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => B (u.val x) (v.val x))
      (Continuous.clm_apply (B.continuous.comp u.val.continuous_toFun) v.val.continuous_toFun)
      (C * ‖u.val‖ * ‖v.val‖) (2 * C * ‖u.val‖ * ‖v.val‖)
      (by positivity) (by positivity)
      (fun x => (hC (u.val x) (v.val x)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC0)
          (v.val.norm_apply_le x) (norm_nonneg _) (by positivity)))
      (fun x y => by
        have hSplit : B (u.val x) (v.val x) - B (u.val y) (v.val y) =
            B (u.val x) (v.val x - v.val y) + B (u.val x - u.val y) (v.val y) := by
          simp only [map_sub, sub_apply]; abel
        rw [hSplit]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖B (u.val x) (v.val x - v.val y)‖ ≤
            C * ‖u.val‖ * (‖v.val‖ * dist x.1 y.1 ^ α) :=
          (hC _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC0)
              (v.val.norm_sub_le_holder x y) (norm_nonneg _) (by positivity))
        have h2 : ‖B (u.val x - u.val y) (v.val y)‖ ≤
            C * (‖u.val‖ * dist x.1 y.1 ^ α) * ‖v.val‖ :=
          (hC _ _).trans
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) hC0)
              (v.val.norm_apply_le y) (norm_nonneg _) (by positivity))
        linarith only [h1, h2])
  have hEq : (periodicCyl0BilinCLM L α B u v).val = mkBilin :=
    CylinderHolder.ext fun x => by
      simp only [mkBilin, CylinderHolder.ofBounds_apply, periodicCyl0BilinCLM_apply]
  change ‖(periodicCyl0BilinCLM L α B u v).val‖ ≤ 3 * C * ‖u.val‖ * ‖v.val‖
  rw [hEq]
  have hB := CylinderHolder.norm_ofBounds_le
    (f := fun x : ↥cylinderClosure => B (u.val x) (v.val x))
    (Continuous.clm_apply (B.continuous.comp u.val.continuous_toFun) v.val.continuous_toFun)
    (C * ‖u.val‖ * ‖v.val‖) (2 * C * ‖u.val‖ * ‖v.val‖)
    (by positivity) (by positivity)
    (fun x => (hC (u.val x) (v.val x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC0)
        (v.val.norm_apply_le x) (norm_nonneg _) (by positivity)))
    (fun x y => by
      have hSplit : B (u.val x) (v.val x) - B (u.val y) (v.val y) =
          B (u.val x) (v.val x - v.val y) + B (u.val x - u.val y) (v.val y) := by
        simp only [map_sub, sub_apply]; abel
      rw [hSplit]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖B (u.val x) (v.val x - v.val y)‖ ≤
          C * ‖u.val‖ * (‖v.val‖ * dist x.1 y.1 ^ α) :=
        (hC _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC0)
            (v.val.norm_sub_le_holder x y) (norm_nonneg _) (by positivity))
      have h2 : ‖B (u.val x - u.val y) (v.val y)‖ ≤
          C * (‖u.val‖ * dist x.1 y.1 ^ α) * ‖v.val‖ :=
        (hC _ _).trans
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) hC0)
            (v.val.norm_apply_le y) (norm_nonneg _) (by positivity))
      linarith only [h1, h2])
  exact hB.trans (by ring_nf; rfl)

/-- Bounded linear smul of `PeriodicCyl0` scalars onto `PeriodicCyl0` vector fields. -/
def periodicCylSMulCLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl0 L α ℝ →L[ℝ] PeriodicCyl0 L α F →L[ℝ] PeriodicCyl0 L α F :=
  periodicCyl0BilinCLM L α (ContinuousLinearMap.lsmul ℝ ℝ)

@[simp] theorem periodicCylSMulCLM_apply {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : PeriodicCyl0 L α ℝ) (v : PeriodicCyl0 L α F) (x : ↥cylinderClosure) :
    (periodicCylSMulCLM L α F c v).val x = c.val x • v.val x :=
  periodicCyl0BilinCLM_apply _ c v x

/-- Bounded linear tensor composition on `PeriodicCyl0`. -/
def periodicCylTensorCompCLM (L α : ℝ) (E G H : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    PeriodicCyl0 L α (G →L[ℝ] H) →L[ℝ] PeriodicCyl0 L α (E →L[ℝ] G) →L[ℝ]
      PeriodicCyl0 L α (E →L[ℝ] H) :=
  periodicCyl0BilinCLM L α (ContinuousLinearMap.compL ℝ E G H)

@[simp] theorem periodicCylTensorCompCLM_apply {L α : ℝ} {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : PeriodicCyl0 L α (G →L[ℝ] H)) (B : PeriodicCyl0 L α (E →L[ℝ] G))
    (x : ↥cylinderClosure) :
    (periodicCylTensorCompCLM L α E G H A B).val x = (A.val x).comp (B.val x) :=
  periodicCyl0BilinCLM_apply _ A B x

/-- Bounded evaluation of a `PeriodicCyl0` linear map at a `PeriodicCyl0` vector. -/
def periodicCylApplyCLM (L α : ℝ) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl0 L α (E →L[ℝ] F) →L[ℝ] PeriodicCyl0 L α E →L[ℝ] PeriodicCyl0 L α F :=
  periodicCyl0BilinCLM L α (ContinuousLinearMap.id ℝ (E →L[ℝ] F))

@[simp] theorem periodicCylApplyCLM_apply {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : PeriodicCyl0 L α (E →L[ℝ] F)) (v : PeriodicCyl0 L α E) (x : ↥cylinderClosure) :
    (periodicCylApplyCLM L α E F A v).val x = (A.val x) (v.val x) :=
  periodicCyl0BilinCLM_apply _ A v x

/-- Any uniformly positive `f : PeriodicCyl0 L α ℝ` is a unit, so `Ring.inverse` is analytic at `f`. -/
theorem periodicCyl0_isUnit_of_pos {L α c₀ : ℝ} (hc₀ : 0 < c₀) (_hα : 0 ≤ α)
    (f : PeriodicCyl0 L α ℝ) (hf : ∀ x : ↥cylinderClosure, c₀ ≤ f.val x) : IsUnit f := by
  have hPos : ∀ x : ↥cylinderClosure, 0 < f.val x := fun x => hc₀.trans_le (hf x)
  have hCont : Continuous (fun x : ↥cylinderClosure => (f.val x)⁻¹) :=
    f.val.continuous_toFun.inv₀ (fun x => (hPos x).ne')
  let invVal : CylinderHolder α ℝ :=
    CylinderHolder.ofBounds hCont c₀⁻¹ (c₀⁻¹ ^ 2 * ‖f.val‖) (by positivity) (by positivity)
      (fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hPos x))]
        exact inv_anti₀ hc₀ (hf x))
      (fun x y => by
        have hEq : (f.val x)⁻¹ - (f.val y)⁻¹ = (f.val y - f.val x) / (f.val x * f.val y) := by
          field_simp [(hPos x).ne', (hPos y).ne']
        rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos (mul_pos (hPos x) (hPos y)), div_le_iff₀
          (mul_pos (hPos x) (hPos y))]
        have hDiff : |f.val y - f.val x| ≤ ‖f.val‖ * dist x.1 y.1 ^ α := by
          simpa only [Real.norm_eq_abs, dist_comm x.1 y.1] using f.val.norm_sub_le_holder y x
        have hProd : c₀ ^ 2 ≤ f.val x * f.val y := by
          rw [sq]
          exact mul_le_mul (hf x) (hf y) hc₀.le (hPos x).le
        have hR : 0 ≤ ‖f.val‖ * dist x.1 y.1 ^ α :=
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)
        calc
          |f.val y - f.val x| ≤ ‖f.val‖ * dist x.1 y.1 ^ α := hDiff
          _ = (c₀⁻¹ ^ 2 * ‖f.val‖ * dist x.1 y.1 ^ α) * c₀ ^ 2 := by
            field_simp [hc₀.ne']
          _ ≤ (c₀⁻¹ ^ 2 * ‖f.val‖ * dist x.1 y.1 ^ α) * (f.val x * f.val y) :=
            mul_le_mul_of_nonneg_left hProd (by positivity))
  let invP : PeriodicCyl0 L α ℝ :=
    ⟨invVal, fun x => by
      simp only [invVal, CylinderHolder.ofBounds_apply]
      rw [f.property x]⟩
  refine ⟨⟨f, invP, ?_, ?_⟩, rfl⟩ <;>
  · ext x
    simp only [periodicCyl0_coe_mul, invP, invVal, CylinderHolder.ofBounds_apply,
      periodicCyl0_coe_one]
    field_simp [(hPos x).ne']

theorem analyticAt_ringInverse_of_pos {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f : PeriodicCyl0 L α ℝ) (hf : ∀ x : ↥cylinderClosure, c₀ ≤ f.val x) :
    AnalyticAt ℝ (Ring.inverse : PeriodicCyl0 L α ℝ → PeriodicCyl0 L α ℝ) f :=
  analyticOnNhd_inverse _ (periodicCyl0_isUnit_of_pos hc₀ hα f hf)

@[simp] theorem ringInverse_periodicCyl0_apply {L α : ℝ} {f : PeriodicCyl0 L α ℝ}
    (hf : IsUnit f) (x : ↥cylinderClosure) :
    (Ring.inverse f).val x = (f.val x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hf
  rw [Ring.inverse_unit]
  have h1 : ((u⁻¹ : Units (PeriodicCyl0 L α ℝ)) : PeriodicCyl0 L α ℝ).val x *
      (u : PeriodicCyl0 L α ℝ).val x = 1 := by
    rw [← periodicCyl0_coe_mul, Units.inv_mul, periodicCyl0_coe_one]
  exact eq_inv_of_mul_eq_one_left h1

/-- Fractional powers `(1 + u)^a` inside `PeriodicCyl0 L α ℝ` for `‖u‖ < 1`. -/
def periodicCylOneAddRpow {L α : ℝ} (a : ℝ) (u : PeriodicCyl0 L α ℝ) : PeriodicCyl0 L α ℝ :=
  (algebraBinomialSeries (PeriodicCyl0 L α ℝ) a).sum u

theorem periodicCylOneAddRpow_hasFPowerSeriesOnBall {L α : ℝ} (a : ℝ) :
    HasFPowerSeriesOnBall (periodicCylOneAddRpow (L := L) (α := α) a)
      (algebraBinomialSeries (PeriodicCyl0 L α ℝ) a) 0 1 where
  r_le := one_le_radius_algebraBinomialSeries a
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [zero_add]
    exact (algebraBinomialSeries (PeriodicCyl0 L α ℝ) a).hasSum
      ((Metric.mem_eball.mp hy).trans_le (one_le_radius_algebraBinomialSeries a))

theorem periodicCylOneAddRpow_analyticOnNhd {L α : ℝ} (a : ℝ) :
    AnalyticOnNhd ℝ (periodicCylOneAddRpow (L := L) (α := α) a) (Metric.ball 0 1) :=
  fun _ hx => (periodicCylOneAddRpow_hasFPowerSeriesOnBall a).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    simpa [Metric.mem_ball, dist_zero_right] using hx)

theorem periodicCylOneAddRpow_apply {L α : ℝ} (a : ℝ) (u : PeriodicCyl0 L α ℝ)
    (hu : ‖u‖ < 1) (x : ↥cylinderClosure) :
    (periodicCylOneAddRpow a u).val x = (1 + u.val x) ^ a := by
  let ev : PeriodicCyl0 L α ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun f => by
        change |f.val x| ≤ 1 * ‖f.val‖
        simpa only [one_mul, Real.norm_eq_abs] using f.val.norm_apply_le x)
  have hev_pow (n : ℕ) :
      ev ((algebraBinomialSeries (PeriodicCyl0 L α ℝ) a n) fun _ => u) =
        Ring.choose a n * (u.val x) ^ n := by
    change (Ring.choose a n • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n (PeriodicCyl0 L α ℝ)
      fun _ => u)).val x = _
    rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
    have hpow : ∀ k : ℕ, (u ^ k).val x = (u.val x) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => simp [pow_succ, ih]
    change Ring.choose a n * (u ^ n).val x = _
    rw [hpow n]
  have hu_eb : u ∈ Metric.eball (0 : PeriodicCyl0 L α ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hu
  have hSumA : HasSum (fun n : ℕ => algebraBinomialSeries (PeriodicCyl0 L α ℝ) a n fun _ => u)
      (periodicCylOneAddRpow a u) := by
    simpa only [zero_add] using (periodicCylOneAddRpow_hasFPowerSeriesOnBall a).hasSum hu_eb
  have hSumR1 : HasSum (fun n : ℕ => Ring.choose a n * (u.val x) ^ n)
      ((periodicCylOneAddRpow a u).val x) :=
    (hSumA.map ev ev.continuous).congr_fun fun n => (hev_pow n).symm
  have hux : u.val x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact (u.val.norm_apply_le x).trans_lt hu
  have hSumR2 : HasSum (fun n : ℕ => Ring.choose a n * (u.val x) ^ n) ((1 + u.val x) ^ a) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hux
    rw [zero_add] at h
    refine h.congr_fun fun n => ?_
    change Ring.choose a n * u.val x ^ n = (binomialSeries ℝ a n) (fun _ => u.val x)
    rw [binomialSeries_apply]
    simp
  exact hSumR1.unique hSumR2

private theorem isClosed_hasFDerivAt_cylinderTube {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed {p : PeriodicCyl0 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] F) |
      ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
        HasFDerivAt p.1.val.toCartesian (p.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hSeq hLim x hx
  have hLim1 : Tendsto (fun n => (seq n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hLim
  have hLim2 : Tendsto (fun n => (seq n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hLim
  have hUnif2 : TendstoUniformlyOn (fun n (y : Cartesian) => (seq n).2.val.toCartesian y)
      p.2.val.toCartesian atTop cylinderTube := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLim2 ε hε
    refine ⟨N, fun n hn y hy => ?_⟩
    have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hy
    have hNn : ‖(p.2 - (seq n).2).val‖ < ε := by
      have hDist : ‖(seq n).2 - p.2‖ < ε := by simpa only [dist_eq_norm] using hN n hn
      rwa [norm_sub_rev] at hDist
    rw [dist_eq_norm]
    calc
      ‖p.2.val.toCartesian y - (seq n).2.val.toCartesian y‖
          = ‖(p.2 - (seq n).2).val ⟨y, hyCl⟩‖ := by
            rw [CylinderHolder.toCartesian_apply_mem _ hyCl,
              CylinderHolder.toCartesian_apply_mem _ hyCl]; rfl
      _ ≤ ‖(p.2 - (seq n).2).val‖ := (p.2 - (seq n).2).val.norm_apply_le ⟨y, hyCl⟩
      _ < ε := by simpa only [norm_sub_rev] using hNn
  have hPt1 : ∀ y ∈ cylinderTube,
      Tendsto (fun n => (seq n).1.val.toCartesian y) atTop (𝓝 (p.1.val.toCartesian y)) := by
    intro y hy
    have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hy
    have hEv := (continuous_eval α F ⟨y, hyCl⟩).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hLim1)
    have hEv' : Tendsto (fun n => (seq n).1.val.toCartesian y) atTop (𝓝 (p.1.val ⟨y, hyCl⟩)) :=
      hEv.congr fun n => (CylinderHolder.toCartesian_apply_mem (seq n).1.val hyCl).symm
    exact hEv'.trans_eq (by rw [CylinderHolder.toCartesian_apply_mem p.1.val hyCl])
  have hRes := hasFDerivAt_of_tendstoUniformlyOn isOpen_cylinderTube hUnif2
    (fun n y hy => by
      rw [CylinderHolder.toCartesian_apply_mem (seq n).2.val (subset_cylinderClosure_of_mem_tube hy)]
      exact hSeq n y hy)
    hPt1 hx
  rwa [CylinderHolder.toCartesian_apply_mem p.2.val (subset_cylinderClosure_of_mem_tube hx)] at hRes

private theorem toCartesian_eqOn_zero {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (0 : PeriodicCyl0 L α F).val.toCartesian = 0 := by
  ext y
  by_cases hy : y ∈ cylinderClosure
  · rw [CylinderHolder.toCartesian_apply_mem _ hy]; rfl
  · rw [CylinderHolder.toCartesian_apply_notMem _ hy]; rfl

private theorem toCartesian_eqOn_add {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u v : PeriodicCyl0 L α F) :
    (u + v).val.toCartesian = u.val.toCartesian + v.val.toCartesian := by
  ext y
  by_cases hy : y ∈ cylinderClosure
  · simp [CylinderHolder.toCartesian_apply_mem _ hy]
  · simp [CylinderHolder.toCartesian_apply_notMem _ hy]

private theorem toCartesian_eqOn_smul {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (u : PeriodicCyl0 L α F) :
    (r • u).val.toCartesian = r • u.val.toCartesian := by
  ext y
  by_cases hy : y ∈ cylinderClosure
  · simp [CylinderHolder.toCartesian_apply_mem _ hy]
  · simp [CylinderHolder.toCartesian_apply_notMem _ hy]

/-- Closed submodule of `C^{1, α}` `L`-periodic fields on `cylinderClosure`. -/
def periodicCyl1Submodule (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (PeriodicCyl0 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] F)) where
  carrier := {p | ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
    HasFDerivAt p.1.val.toCartesian (p.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x}
  zero_mem' := fun x _ => by
    change HasFDerivAt (0 : PeriodicCyl0 L α F).val.toCartesian _ x
    rw [toCartesian_eqOn_zero]
    exact hasFDerivAt_const _ _
  add_mem' := fun {p q} hp hq x hx => by
    change HasFDerivAt (p.1 + q.1).val.toCartesian ((p.2 + q.2).val _) x
    rw [toCartesian_eqOn_add]
    exact (hp x hx).add (hq x hx)
  smul_mem' := fun r p hp x hx => by
    change HasFDerivAt (r • p.1).val.toCartesian ((r • p.2).val _) x
    rw [toCartesian_eqOn_smul]
    exact (hp x hx).const_smul r

theorem isClosed_periodicCyl1Submodule (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (periodicCyl1Submodule L α F :
      Set (PeriodicCyl0 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] F))) :=
  isClosed_hasFDerivAt_cylinderTube

abbrev PeriodicCyl1 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(periodicCyl1Submodule L α F)

instance instCompleteSpacePeriodicCyl1 (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (PeriodicCyl1 L α F) :=
  (isClosed_periodicCyl1Submodule L α F).completeSpace_coe

def cyl1ValCLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl1 L α F →L[ℝ] PeriodicCyl0 L α F :=
  (ContinuousLinearMap.fst ℝ (PeriodicCyl0 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] F))).comp (periodicCyl1Submodule L α F).subtypeL

def cyl1DerivCLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl1 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
  (ContinuousLinearMap.snd ℝ (PeriodicCyl0 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] F))).comp (periodicCyl1Submodule L α F).subtypeL

@[simp] theorem cyl1ValCLM_apply {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : PeriodicCyl1 L α F) : cyl1ValCLM L α F u = u.val.1 := rfl

@[simp] theorem cyl1DerivCLM_apply {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : PeriodicCyl1 L α F) : cyl1DerivCLM L α F u = u.val.2 := rfl

theorem cyl1_hasFDerivAt {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : PeriodicCyl1 L α F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt u.val.1.val.toCartesian
      (u.val.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x :=
  u.property x hx

/-- Closed submodule of `C^{2, α}` `L`-periodic fields on `cylinderClosure`. -/
def periodicCyl2Submodule (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (PeriodicCyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) where
  carrier := {p | ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
    HasFDerivAt (cyl1DerivCLM L α F p.1).val.toCartesian
      (p.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x}
  zero_mem' := fun x _ => by
    change HasFDerivAt (0 : PeriodicCyl0 L α (Cartesian →L[ℝ] F)).val.toCartesian _ x
    rw [toCartesian_eqOn_zero]
    exact hasFDerivAt_const _ _
  add_mem' := fun {p q} hp hq x hx => by
    change HasFDerivAt ((cyl1DerivCLM L α F p.1) + (cyl1DerivCLM L α F q.1)).val.toCartesian
      ((p.2 + q.2).val _) x
    rw [toCartesian_eqOn_add]
    exact (hp x hx).add (hq x hx)
  smul_mem' := fun r p hp x hx => by
    change HasFDerivAt (r • (cyl1DerivCLM L α F p.1)).val.toCartesian ((r • p.2).val _) x
    rw [toCartesian_eqOn_smul]
    exact (hp x hx).const_smul r

theorem isClosed_periodicCyl2Submodule (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (periodicCyl2Submodule L α F :
      Set (PeriodicCyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))) := by
  let Lmap : (PeriodicCyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) →L[ℝ]
      (PeriodicCyl0 L α (Cartesian →L[ℝ] F) × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) :=
    (cyl1DerivCLM L α F).prodMap (ContinuousLinearMap.id ℝ _)
  have hEq : (periodicCyl2Submodule L α F :
      Set (PeriodicCyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))) =
      Lmap ⁻¹' {q | ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
        HasFDerivAt q.1.val.toCartesian (q.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x} :=
    rfl
  rw [hEq]
  exact isClosed_hasFDerivAt_cylinderTube.preimage Lmap.continuous

abbrev PeriodicCyl2 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(periodicCyl2Submodule L α F)

instance instCompleteSpacePeriodicCyl2 (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (PeriodicCyl2 L α F) :=
  (isClosed_periodicCyl2Submodule L α F).completeSpace_coe

def cyl2ToCyl1CLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl2 L α F →L[ℝ] PeriodicCyl1 L α F :=
  (ContinuousLinearMap.fst ℝ (PeriodicCyl1 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))).comp
      (periodicCyl2Submodule L α F).subtypeL

def cyl2Deriv1CLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl2 L α F →L[ℝ] PeriodicCyl1 L α (Cartesian →L[ℝ] F) where
  toLinearMap :=
    { toFun := fun u => ⟨(cyl1DerivCLM L α F u.val.1, u.val.2), fun x hx => u.property x hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := (((cyl1DerivCLM L α F).continuous.comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtype_val |>.subtype_mk _

def cyl2ValCLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl2 L α F →L[ℝ] PeriodicCyl0 L α F :=
  (cyl1ValCLM L α F).comp (cyl2ToCyl1CLM L α F)

def cyl2D1CLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl2 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
  (cyl1DerivCLM L α F).comp (cyl2ToCyl1CLM L α F)

def cyl2D2CLM (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PeriodicCyl2 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  (ContinuousLinearMap.snd ℝ (PeriodicCyl1 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))).comp
      (periodicCyl2Submodule L α F).subtypeL

end PeriodicCylinderBanach

section PeriodicCyl1Operations

/-- Constant `PeriodicCyl1` field. -/
def cyl1ConstCLM (L α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] PeriodicCyl1 L α F where
  toLinearMap :=
    { toFun := fun v =>
        ⟨(periodicCyl0Const L α v, 0), fun x hx => by
          have hEq : (periodicCyl0Const L α v).val.toCartesian =ᶠ[𝓝 x] fun _ => v := by
            filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
            exact CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)
          exact (hasFDerivAt_const v x).congr_of_eventuallyEq hEq⟩
      map_add' := fun u v => Subtype.ext (Prod.ext ((periodicCyl0Const L α).map_add u v) (add_zero 0).symm)
      map_smul' := fun r v => Subtype.ext (Prod.ext ((periodicCyl0Const L α).map_smul r v) (smul_zero r).symm) }
  cont := ((periodicCyl0Const L α).continuous.prodMk continuous_const).subtype_mk _

@[simp] theorem cyl1ConstCLM_val {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F) (x : ↥cylinderClosure) :
    (cyl1ValCLM L α F (cyl1ConstCLM L α v)).val x = v := rfl

@[simp] theorem cyl1ConstCLM_deriv {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F) : cyl1DerivCLM L α F (cyl1ConstCLM L α v) = 0 := rfl

/-- Post-composition with a fixed continuous linear map on `PeriodicCyl1`. -/
def cyl1CompCLM (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : PeriodicCyl1 L α E →L[ℝ] PeriodicCyl1 L α F where
  toLinearMap :=
    { toFun := fun u =>
        ⟨(periodicCyl0CompCLM L α T (cyl1ValCLM L α E u),
          periodicCyl0CompCLM L α (ContinuousLinearMap.compL ℝ Cartesian E F T) (cyl1DerivCLM L α E u)),
          fun x hx => by
            have hEq : (periodicCyl0CompCLM L α T (cyl1ValCLM L α E u)).val.toCartesian =ᶠ[𝓝 x]
                fun y => T (u.val.1.val.toCartesian y) := by
              filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
              have hyCl := subset_cylinderClosure_of_mem_tube hy
              rw [CylinderHolder.toCartesian_apply_mem _ hyCl, CylinderHolder.toCartesian_apply_mem _ hyCl]
              rfl
            exact (T.hasFDerivAt.comp x (u.property x hx)).congr_of_eventuallyEq hEq⟩
      map_add' := fun u v => Subtype.ext (Prod.ext
        ((periodicCyl0CompCLM L α T).comp (cyl1ValCLM L α E) |>.map_add u v)
        ((periodicCyl0CompCLM L α (ContinuousLinearMap.compL ℝ Cartesian E F T)).comp
          (cyl1DerivCLM L α E) |>.map_add u v))
      map_smul' := fun r u => Subtype.ext (Prod.ext
        ((periodicCyl0CompCLM L α T).comp (cyl1ValCLM L α E) |>.map_smul r u)
        ((periodicCyl0CompCLM L α (ContinuousLinearMap.compL ℝ Cartesian E F T)).comp
          (cyl1DerivCLM L α E) |>.map_smul r u)) }
  cont := (((periodicCyl0CompCLM L α T).continuous.comp (cyl1ValCLM L α E).continuous).prodMk
    ((periodicCyl0CompCLM L α (ContinuousLinearMap.compL ℝ Cartesian E F T)).continuous.comp
      (cyl1DerivCLM L α E).continuous)).subtype_mk _

@[simp] theorem cyl1CompCLM_val {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (u : PeriodicCyl1 L α E) (x : ↥cylinderClosure) :
    (cyl1ValCLM L α F (cyl1CompCLM L α T u)).val x = T ((cyl1ValCLM L α E u).val x) :=
  periodicCyl0CompCLM_apply T (cyl1ValCLM L α E u) x

@[simp] theorem cyl1CompCLM_deriv {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (u : PeriodicCyl1 L α E) (x : ↥cylinderClosure) :
    (cyl1DerivCLM L α F (cyl1CompCLM L α T u)).val x =
      T.comp ((cyl1DerivCLM L α E u).val x) :=
  periodicCyl0CompCLM_apply (ContinuousLinearMap.compL ℝ Cartesian E F T) (cyl1DerivCLM L α E u) x

private theorem cyl1Bilin_hasFDerivAt {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G)
    {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt
      (periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)).val.toCartesian
      ((periodicCyl0BilinCLM L α ((ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip)
          (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u) +
        periodicCyl0BilinCLM L α ((ContinuousLinearMap.compL ℝ Cartesian G F).comp B)
          (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)).val
        ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
  have hxCl := subset_cylinderClosure_of_mem_tube hx
  have hEq : (periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)).val.toCartesian
      =ᶠ[𝓝 x] fun y => (B (u.val.1.val.toCartesian y)) (v.val.1.val.toCartesian y) := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyCl, CylinderHolder.toCartesian_apply_mem _ hyCl,
      CylinderHolder.toCartesian_apply_mem _ hyCl]
    exact periodicCyl0BilinCLM_apply B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v) ⟨y, hyCl⟩
  have hc : HasFDerivAt (fun y => B (u.val.1.val.toCartesian y))
      (B.comp (u.val.2.val ⟨x, hxCl⟩)) x :=
    B.hasFDerivAt.comp x (u.property x hx)
  have hApply := (hc.clm_apply (v.property x hx)).congr_of_eventuallyEq hEq
  refine hApply.congr_fderiv ?_
  ext w
  rw [CylinderHolder.toCartesian_apply_mem v.val.1.val hxCl,
    CylinderHolder.toCartesian_apply_mem u.val.1.val hxCl]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

private def cyl1BilinRight (L α : ℝ) {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) :
    PeriodicCyl1 L α G →L[ℝ] PeriodicCyl1 L α F :=
  let BL : G →L[ℝ] (Cartesian →L[ℝ] E) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip
  let BR : E →L[ℝ] (Cartesian →L[ℝ] G) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian G F).comp B
  let mkVal (v : PeriodicCyl1 L α G) : PeriodicCyl0 L α F :=
    periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)
  let mkDeriv (v : PeriodicCyl1 L α G) : PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
    periodicCyl0BilinCLM L α BL (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u) +
      periodicCyl0BilinCLM L α BR (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)
  { toLinearMap :=
      { toFun := fun v => ⟨(mkVal v, mkDeriv v), fun _ hx => cyl1Bilin_hasFDerivAt B u v hx⟩
        map_add' := fun v₁ v₂ => by
          apply Subtype.ext
          rw [Submodule.coe_add]
          apply Prod.ext
          · apply Subtype.ext; apply CylinderHolder.ext; intro z
            change B (u.val.1.val z) ((v₁ + v₂).val.1.val z) =
              B (u.val.1.val z) (v₁.val.1.val z) + B (u.val.1.val z) (v₂.val.1.val z)
            have hv1 : (v₁ + v₂).val.1.val z = v₁.val.1.val z + v₂.val.1.val z := rfl
            rw [hv1, map_add]
          · apply Subtype.ext; apply CylinderHolder.ext; intro z
            change BL ((v₁ + v₂).val.1.val z) (u.val.2.val z) +
                BR (u.val.1.val z) ((v₁ + v₂).val.2.val z) =
              (BL (v₁.val.1.val z) (u.val.2.val z) + BR (u.val.1.val z) (v₁.val.2.val z)) +
                (BL (v₂.val.1.val z) (u.val.2.val z) + BR (u.val.1.val z) (v₂.val.2.val z))
            have hv1 : (v₁ + v₂).val.1.val z = v₁.val.1.val z + v₂.val.1.val z := rfl
            have hv2 : (v₁ + v₂).val.2.val z = v₁.val.2.val z + v₂.val.2.val z := rfl
            rw [hv1, hv2, map_add, add_apply, map_add]
            abel
        map_smul' := fun r v => by
          apply Subtype.ext
          rw [Submodule.coe_smul]
          apply Prod.ext
          · apply Subtype.ext; apply CylinderHolder.ext; intro z
            change B (u.val.1.val z) ((r • v).val.1.val z) = r • B (u.val.1.val z) (v.val.1.val z)
            have hv1 : (r • v).val.1.val z = r • v.val.1.val z := rfl
            rw [hv1, map_smul]
          · apply Subtype.ext; apply CylinderHolder.ext; intro z
            change BL ((r • v).val.1.val z) (u.val.2.val z) +
                BR (u.val.1.val z) ((r • v).val.2.val z) =
              r • (BL (v.val.1.val z) (u.val.2.val z) + BR (u.val.1.val z) (v.val.2.val z))
            have hv1 : (r • v).val.1.val z = r • v.val.1.val z := rfl
            have hv2 : (r • v).val.2.val z = r • v.val.2.val z := rfl
            rw [hv1, hv2, map_smul, smul_apply, map_smul, smul_add] }
    cont :=
      ((((periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u)).continuous.comp
        (cyl1ValCLM L α G).continuous)).prodMk
          ((((periodicCyl0BilinCLM L α BL).flip (cyl1DerivCLM L α E u)).continuous.comp
            (cyl1ValCLM L α G).continuous).add
              (((periodicCyl0BilinCLM L α BR (cyl1ValCLM L α E u)).continuous.comp
                (cyl1DerivCLM L α G).continuous)))).subtype_mk _ }

private theorem cyl1BilinRight_norm_le {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    ‖cyl1BilinRight L α B u v‖ ≤ (9 * ‖B‖) * ‖u‖ * ‖v‖ := by
  let BL : G →L[ℝ] (Cartesian →L[ℝ] E) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip
  let BR : E →L[ℝ] (Cartesian →L[ℝ] G) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian G F).comp B
  have hu1 : ‖cyl1ValCLM L α E u‖ ≤ ‖u‖ := le_max_left _ _
  have hu2 : ‖cyl1DerivCLM L α E u‖ ≤ ‖u‖ := le_max_right _ _
  have hv1 : ‖cyl1ValCLM L α G v‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖cyl1DerivCLM L α G v‖ ≤ ‖v‖ := le_max_right _ _
  have hBL_bound (g : G) (T : Cartesian →L[ℝ] E) : ‖BL g T‖ ≤ ‖B‖ * ‖g‖ * ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound (BL g T)
      (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg g)) (norm_nonneg T)) fun x => by
      change ‖B (T x) g‖ ≤ ‖B‖ * ‖g‖ * ‖T‖ * ‖x‖
      have h1 : ‖B (T x) g‖ ≤ ‖B‖ * ‖T x‖ * ‖g‖ := B.le_opNorm₂ (T x) g
      have h2 : ‖B‖ * ‖T x‖ * ‖g‖ ≤ ‖B‖ * (‖T‖ * ‖x‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg B)) (norm_nonneg g)
      exact h1.trans (h2.trans_eq (by ring))
  have hBR_bound (e : E) (T : Cartesian →L[ℝ] G) : ‖BR e T‖ ≤ ‖B‖ * ‖e‖ * ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound (BR e T)
      (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg e)) (norm_nonneg T)) fun x => by
      change ‖B e (T x)‖ ≤ ‖B‖ * ‖e‖ * ‖T‖ * ‖x‖
      have h1 : ‖B e (T x)‖ ≤ ‖B‖ * ‖e‖ * ‖T x‖ := B.le_opNorm₂ e (T x)
      have h2 : ‖B‖ * ‖e‖ * ‖T x‖ ≤ ‖B‖ * ‖e‖ * (‖T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm x) (mul_nonneg (norm_nonneg B) (norm_nonneg e))
      exact h1.trans (h2.trans_eq (by ring))
  have hVal : ‖periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)‖ ≤
      (3 * ‖B‖) * ‖u‖ * ‖v‖ := by
    have h0 := periodicCyl0BilinCLM_norm_le_of_bound B (norm_nonneg B) B.le_opNorm₂
      (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)
    exact h0.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu1 (mul_nonneg (by norm_num) (norm_nonneg B)))
      hv1 (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg B)) (norm_nonneg u)))
  have hD1 : ‖periodicCyl0BilinCLM L α BL (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u)‖ ≤
      (3 * ‖B‖) * ‖u‖ * ‖v‖ := by
    have h0 := periodicCyl0BilinCLM_norm_le_of_bound BL (norm_nonneg B) hBL_bound
      (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u)
    exact h0.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by norm_num) (norm_nonneg B)))
      hu2 (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg B)) (norm_nonneg v))).trans_eq
      (by ring))
  have hD2 : ‖periodicCyl0BilinCLM L α BR (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)‖ ≤
      (3 * ‖B‖) * ‖u‖ * ‖v‖ := by
    have h0 := periodicCyl0BilinCLM_norm_le_of_bound BR (norm_nonneg B) hBR_bound
      (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)
    exact h0.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu1 (mul_nonneg (by norm_num) (norm_nonneg B)))
      hv2 (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg B)) (norm_nonneg u)))
  have hDeriv : ‖periodicCyl0BilinCLM L α BL (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u) +
      periodicCyl0BilinCLM L α BR (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)‖ ≤
      (6 * ‖B‖) * ‖u‖ * ‖v‖ :=
    (norm_add_le _ _).trans (by linarith [hD1, hD2])
  change max ‖periodicCyl0BilinCLM L α B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v)‖
      ‖periodicCyl0BilinCLM L α BL (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u) +
        periodicCyl0BilinCLM L α BR (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)‖ ≤
      (9 * ‖B‖) * ‖u‖ * ‖v‖
  exact max_le
    (hVal.trans (by
      have : 0 ≤ (6 * ‖B‖) * ‖u‖ * ‖v‖ := by positivity
      linarith))
    (hDeriv.trans (by
      have : 0 ≤ (3 * ‖B‖) * ‖u‖ * ‖v‖ := by positivity
      linarith))

/-- Pointwise bilinear combination on `PeriodicCyl1`. -/
def cyl1Bilin (L α : ℝ) {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    PeriodicCyl1 L α F :=
  cyl1BilinRight L α B u v

theorem cyl1Bilin_add_left {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u₁ u₂ : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    cyl1Bilin L α B (u₁ + u₂) v = cyl1Bilin L α B u₁ v + cyl1Bilin L α B u₂ v := by
  let BL : G →L[ℝ] (Cartesian →L[ℝ] E) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip
  let BR : E →L[ℝ] (Cartesian →L[ℝ] G) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian G F).comp B
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; apply CylinderHolder.ext; intro z
    change B ((u₁ + u₂).val.1.val z) (v.val.1.val z) =
      B (u₁.val.1.val z) (v.val.1.val z) + B (u₂.val.1.val z) (v.val.1.val z)
    have hu1 : (u₁ + u₂).val.1.val z = u₁.val.1.val z + u₂.val.1.val z := rfl
    rw [hu1, map_add, add_apply]
  · apply Subtype.ext; apply CylinderHolder.ext; intro z
    change BL (v.val.1.val z) ((u₁ + u₂).val.2.val z) +
        BR ((u₁ + u₂).val.1.val z) (v.val.2.val z) =
      (BL (v.val.1.val z) (u₁.val.2.val z) + BR (u₁.val.1.val z) (v.val.2.val z)) +
        (BL (v.val.1.val z) (u₂.val.2.val z) + BR (u₂.val.1.val z) (v.val.2.val z))
    have hu1 : (u₁ + u₂).val.1.val z = u₁.val.1.val z + u₂.val.1.val z := rfl
    have hu2 : (u₁ + u₂).val.2.val z = u₁.val.2.val z + u₂.val.2.val z := rfl
    rw [hu1, hu2, map_add, map_add, add_apply]
    abel

theorem cyl1Bilin_smul_left {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (r : ℝ) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    cyl1Bilin L α B (r • u) v = r • cyl1Bilin L α B u v := by
  let BL : G →L[ℝ] (Cartesian →L[ℝ] E) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip
  let BR : E →L[ℝ] (Cartesian →L[ℝ] G) →L[ℝ] (Cartesian →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Cartesian G F).comp B
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; apply CylinderHolder.ext; intro z
    change B ((r • u).val.1.val z) (v.val.1.val z) = r • B (u.val.1.val z) (v.val.1.val z)
    have hu1 : (r • u).val.1.val z = r • u.val.1.val z := rfl
    rw [hu1, map_smul, smul_apply]
  · apply Subtype.ext; apply CylinderHolder.ext; intro z
    change BL (v.val.1.val z) ((r • u).val.2.val z) +
        BR ((r • u).val.1.val z) (v.val.2.val z) =
      r • (BL (v.val.1.val z) (u.val.2.val z) + BR (u.val.1.val z) (v.val.2.val z))
    have hu1 : (r • u).val.1.val z = r • u.val.1.val z := rfl
    have hu2 : (r • u).val.2.val z = r • u.val.2.val z := rfl
    rw [hu1, hu2, map_smul, map_smul, smul_apply, smul_add]

theorem cyl1Bilin_add_right {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v₁ v₂ : PeriodicCyl1 L α G) :
    cyl1Bilin L α B u (v₁ + v₂) = cyl1Bilin L α B u v₁ + cyl1Bilin L α B u v₂ :=
  (cyl1BilinRight L α B u).map_add v₁ v₂

theorem cyl1Bilin_smul_right {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (r : ℝ) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    cyl1Bilin L α B u (r • v) = r • cyl1Bilin L α B u v :=
  (cyl1BilinRight L α B u).map_smul r v

theorem cyl1Bilin_norm_le {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G) :
    ‖cyl1Bilin L α B u v‖ ≤ (9 * ‖B‖) * ‖u‖ * ‖v‖ :=
  cyl1BilinRight_norm_le B u v

@[simp] theorem cyl1Bilin_val {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G)
    (x : ↥cylinderClosure) :
    (cyl1ValCLM L α F (cyl1Bilin L α B u v)).val x =
      B ((cyl1ValCLM L α E u).val x) ((cyl1ValCLM L α G v).val x) :=
  periodicCyl0BilinCLM_apply B (cyl1ValCLM L α E u) (cyl1ValCLM L α G v) x

@[simp] theorem cyl1Bilin_deriv {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : PeriodicCyl1 L α E) (v : PeriodicCyl1 L α G)
    (x : ↥cylinderClosure) (w : Cartesian) :
    ((cyl1DerivCLM L α F (cyl1Bilin L α B u v)).val x) w =
      B (((cyl1DerivCLM L α E u).val x) w) ((cyl1ValCLM L α G v).val x) +
        B ((cyl1ValCLM L α E u).val x) (((cyl1DerivCLM L α G v).val x) w) := by
  change ((periodicCyl0BilinCLM L α ((ContinuousLinearMap.compL ℝ Cartesian E F).comp B.flip)
      (cyl1ValCLM L α G v) (cyl1DerivCLM L α E u) +
    periodicCyl0BilinCLM L α ((ContinuousLinearMap.compL ℝ Cartesian G F).comp B)
      (cyl1ValCLM L α E u) (cyl1DerivCLM L α G v)).val x) w = _
  simp [periodicCyl0BilinCLM_apply]

/-- Real analyticity of any bounded bilinear map on `E × G`. -/
theorem analyticAt_bilinear {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E → G → F)
    (hAddL : ∀ u₁ u₂ v, M (u₁ + u₂) v = M u₁ v + M u₂ v)
    (hSmulL : ∀ (r : ℝ) u v, M (r • u) v = r • M u v)
    (hAddR : ∀ u v₁ v₂, M u (v₁ + v₂) = M u v₁ + M u v₂)
    (hSmulR : ∀ (r : ℝ) u v, M u (r • v) = r • M u v)
    {C : ℝ} (hBound : ∀ u v, ‖M u v‖ ≤ C * ‖u‖ * ‖v‖)
    (p₀ : E × G) : AnalyticAt ℝ (fun p : E × G => M p.1 p.2) p₀ := by
  let bil : IsBoundedBilinearMap ℝ (fun p : E × G => M p.1 p.2) :=
    { add_left := hAddL
      smul_left := hSmulL
      add_right := hAddR
      smul_right := hSmulR
      bound := ⟨max C 1, by positivity, fun x y =>
        (hBound x y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg x)) (norm_nonneg y))⟩ }
  let c0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E × G) F :=
    { toFun := fun _ => M p₀.1 p₀.2
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i
      cont := continuous_const }
  let c1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E × G) F :=
    { toFun := fun v => M p₀.1 (v 0).2 + M (v 0).1 p₀.2
      map_update_add' := fun _ i x y => by
        fin_cases i; dsimp
        simp only [Function.update_self, Prod.fst_add, Prod.snd_add, hAddL, hAddR]
        abel
      map_update_smul' := fun _ i r x => by
        fin_cases i; dsimp
        simp only [Function.update_self, Prod.smul_fst, Prod.smul_snd, hSmulL, hSmulR, smul_add]
      cont :=
        (bil.continuous.comp
          (Continuous.prodMk (continuous_const (y := p₀.1))
            (continuous_snd.comp (continuous_apply (0 : Fin 1) : Continuous fun v : Fin 1 → E × G => v 0)))).add
          (bil.continuous.comp
            (Continuous.prodMk
              (continuous_fst.comp (continuous_apply (0 : Fin 1) : Continuous fun v : Fin 1 → E × G => v 0))
              (continuous_const (y := p₀.2)))) }
  let c2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E × G) F :=
    { toFun := fun v => (1 / 2 : ℝ) • (M (v 0).1 (v 1).2 + M (v 1).1 (v 0).2)
      map_update_add' := fun v i x y => by
        have h10 : (1 : Fin 2) ≠ 0 := fun h => by cases h
        have h01 : (0 : Fin 2) ≠ 1 := fun h => by cases h
        fin_cases i <;> dsimp <;>
          simp only [Function.update_apply, ↓reduceIte, h10, h01,
            Prod.fst_add, Prod.snd_add, hAddL, hAddR, smul_add] <;>
          abel
      map_update_smul' := fun v i r x => by
        have h10 : (1 : Fin 2) ≠ 0 := fun h => by cases h
        have h01 : (0 : Fin 2) ≠ 1 := fun h => by cases h
        fin_cases i <;> dsimp <;>
          simp only [Function.update_apply, ↓reduceIte, h10, h01,
            Prod.smul_fst, Prod.smul_snd, hSmulL, hSmulR, smul_add] <;>
          rw [smul_comm (1 / 2 : ℝ) r, smul_comm (1 / 2 : ℝ) r]
      cont :=
        continuous_const.smul
          ((bil.continuous.comp
            (Continuous.prodMk
              (continuous_fst.comp (continuous_apply (0 : Fin 2) : Continuous fun v : Fin 2 → E × G => v 0))
              (continuous_snd.comp (continuous_apply (1 : Fin 2) : Continuous fun v : Fin 2 → E × G => v 1)))).add
            (bil.continuous.comp
              (Continuous.prodMk
                (continuous_fst.comp (continuous_apply (1 : Fin 2) : Continuous fun v : Fin 2 → E × G => v 1))
                (continuous_snd.comp (continuous_apply (0 : Fin 2) : Continuous fun v : Fin 2 → E × G => v 0))))) }
  let ps : FormalMultilinearSeries ℝ (E × G) F
    | 0 => c0
    | 1 => ContinuousMultilinearMap.domDomCongr (Equiv.refl (Fin 1)) c1
    | 2 => ContinuousMultilinearMap.domDomCongr (Equiv.refl (Fin 2)) c2
    | _ + 3 => 0
  have hRad : (1 : ℝ≥0∞) ≤ ps.radius := by
    refine ps.le_radius_of_bound (max ‖c0‖ (max ‖c1‖ ‖c2‖)) fun n => ?_
    rcases n with _ | _ | _ | n
    · simp [ps]
    · simp [ps]
    · simp [ps]
    · simp only [ps, norm_zero, zero_mul]
      exact le_trans (norm_nonneg _) (le_max_left _ _)
  refine ⟨ps, 1, ⟨hRad, zero_lt_one, fun {y} _ => ?_⟩⟩
  have hZero : ∀ n ∉ Finset.range 3, ps n (fun _ => y) = 0 := by
    intro n hn
    rcases n with _ | _ | _ | n
    · exact absurd (by decide) hn
    · exact absurd (by decide) hn
    · exact absurd (by decide) hn
    · rfl
  have hVal : (∑ i ∈ Finset.range 3, ps i (fun _ => y)) = M (p₀.1 + y.1) (p₀.2 + y.2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ps 0 (fun _ => y) = M p₀.1 p₀.2 := rfl
    have h1 : ps 1 (fun _ => y) = M p₀.1 y.2 + M y.1 p₀.2 := rfl
    have h2 : ps 2 (fun _ => y) = M y.1 y.2 := by
      change (1 / 2 : ℝ) • (M y.1 y.2 + M y.1 y.2) = M y.1 y.2
      rw [← two_smul ℝ (M y.1 y.2), smul_smul]
      norm_num
    rw [h0, h1, h2, hAddL, hAddR, hAddR]
    abel
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ps i (fun _ => y)) atTop (𝓝 (M (p₀.1 + y.1) (p₀.2 + y.2)))
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Finset.range 3, fun s hs => ?_⟩)
  rw [← hVal, Finset.sum_subset hs (fun n _ hn => hZero n hn)]

theorem analyticAt_cyl1Bilin {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (p₀ : PeriodicCyl1 L α E × PeriodicCyl1 L α G) :
    AnalyticAt ℝ (fun p : PeriodicCyl1 L α E × PeriodicCyl1 L α G => cyl1Bilin L α B p.1 p.2) p₀ :=
  let instNSE : @NormedSpace ℝ (PeriodicCyl1 L α E) _
      (NormedAddCommGroup.toSeminormedAddCommGroup) :=
    { norm_smul_le := fun c x => norm_smul_le c x.1 }
  let instNSG : @NormedSpace ℝ (PeriodicCyl1 L α G) _
      (NormedAddCommGroup.toSeminormedAddCommGroup) :=
    { norm_smul_le := fun c x => norm_smul_le c x.1 }
  let instNSF : @NormedSpace ℝ (PeriodicCyl1 L α F) _
      (NormedAddCommGroup.toSeminormedAddCommGroup) :=
    { norm_smul_le := fun c x => norm_smul_le c x.1 }
  @analyticAt_bilinear (PeriodicCyl1 L α E) (PeriodicCyl1 L α G) (PeriodicCyl1 L α F)
    inferInstance instNSE inferInstance instNSG inferInstance instNSF
    (cyl1Bilin L α B) (cyl1Bilin_add_left B) (cyl1Bilin_smul_left B)
    (cyl1Bilin_add_right B) (cyl1Bilin_smul_right B) (9 * ‖B‖) (cyl1Bilin_norm_le B) p₀

/-- Analyticity of codomain restriction to any space linearly isometric to a closed submodule. -/
theorem analyticAt_codRestrict_closedSubmodule_via {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    (coeW : W →L[ℝ] F) (hCoeNorm : ∀ w : W, ‖w‖ = ‖coeW w‖)
    (hCoeInj : Function.Injective coeW)
    (mkW : ∀ y : F, y ∈ (S : Set F) → W) (hMkW : ∀ y hy, coeW (mkW y hy) = y)
    (hMkCont : ∀ {n : ℕ} {f : (Fin n → E) → F}
      (_hf : Continuous f) (hMem : ∀ t, f t ∈ (S : Set F)), Continuous fun t => mkW (f t) (hMem t))
    {G : E → F} {x₀ : E} (hG : AnalyticAt ℝ G x₀)
    (hMem : ∀ᶠ x in 𝓝 x₀, G x ∈ (S : Set F))
    {H : E → W} (hH : ∀ᶠ x in 𝓝 x₀, coeW (H x) = G x) :
    AnalyticAt ℝ H x₀ := by
  have hIterMem : ∀ (n : ℕ) (x : E), AnalyticAt ℝ G x → (∀ᶠ y in 𝓝 x, G y ∈ (S : Set F)) →
      ∀ v : Fin n → E, iteratedFDeriv ℝ n G x v ∈ (S : Set F) := by
    intro n
    induction n with
    | zero =>
      intro x _ hfx v
      simpa using hfx.self_of_nhds
    | succ n ih =>
      intro x hx hfx v
      have hNear : ∀ᶠ y in 𝓝 x, iteratedFDeriv ℝ n G y (Fin.tail v) ∈ (S : Set F) := by
        filter_upwards [hx.eventually_analyticAt.and hfx.eventually_nhds] with y ⟨hyA, hyM⟩
        exact ih y hyA hyM (Fin.tail v)
      have hContInf : ContDiffAt ℝ ⊤ (iteratedFDeriv ℝ n G) x :=
        (hx.contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ⊤) (by simp)
      have hDiff : HasFDerivAt (fun y => iteratedFDeriv ℝ n G y (Fin.tail v))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (Fin.tail v)).comp
            (fderiv ℝ (iteratedFDeriv ℝ n G) x)) x :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (Fin.tail v)).hasFDerivAt.comp x
          (hContInf.differentiableAt (by simp)).hasFDerivAt
      have hSlope : Tendsto (fun t : ℝ => t⁻¹ • (iteratedFDeriv ℝ n G (x + t • v 0) (Fin.tail v) -
          iteratedFDeriv ℝ n G x (Fin.tail v))) (𝓝[≠] 0)
          (𝓝 (iteratedFDeriv ℝ (n + 1) G x v)) := by
        have hEq : iteratedFDeriv ℝ (n + 1) G x v =
            fderiv ℝ (iteratedFDeriv ℝ n G) x (v 0) (Fin.tail v) :=
          iteratedFDeriv_succ_apply_left v
        rw [hEq]
        have hLine : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ n G (x + t • v 0) (Fin.tail v))
            (fderiv ℝ (iteratedFDeriv ℝ n G) x (v 0) (Fin.tail v)) (0 : ℝ) := by
          have hArg : HasDerivAt (fun t : ℝ => x + t • v 0) (v 0) (0 : ℝ) := by
            have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x
            rwa [one_smul] at h1
          have hDiff' : HasFDerivAt (fun y => iteratedFDeriv ℝ n G y (Fin.tail v))
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (Fin.tail v)).comp
                (fderiv ℝ (iteratedFDeriv ℝ n G) x)) (x + (0 : ℝ) • v 0) := by
            simpa only [zero_smul, add_zero] using hDiff
          exact hDiff'.comp_hasDerivAt (0 : ℝ) hArg
        simpa [zero_add, smul_sub] using hLine.tendsto_slope_zero
      refine hS.mem_of_tendsto hSlope ?_
      have hT : Tendsto (fun t : ℝ => x + t • v 0) (𝓝[≠] 0) (𝓝 x) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by
          simpa using (tendsto_const_nhds (x := x)).add
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).smul_const (v 0)))
      filter_upwards [hT hNear] with t ht
      exact S.smul_mem t⁻¹ (S.sub_mem ht hNear.self_of_nhds)
  obtain ⟨p, r, hp⟩ := hG
  obtain ⟨r₁, hr₁_pos, hr₁, hMemBall, hHBall⟩ :
      ∃ r₁ : ℝ≥0∞, 0 < r₁ ∧ r₁ ≤ r ∧
        (∀ x ∈ Metric.eball x₀ r₁, G x ∈ (S : Set F)) ∧
        (∀ x ∈ Metric.eball x₀ r₁, coeW (H x) = G x) := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hMem.and hH)
    let r₁ : ℝ≥0∞ := min r (ENNReal.ofReal δ)
    refine ⟨r₁, lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hδ0), min_le_left _ _, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, ← ENNReal.ofReal_lt_ofReal_iff hδ0, ← edist_dist]
        exact (Metric.mem_eball.mp hx).trans_le (min_le_right _ _)
      exact (hδ hx').1
    · intro x hx
      have hx' : x ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, ← ENNReal.ofReal_lt_ofReal_iff hδ0, ← edist_dist]
        exact (Metric.mem_eball.mp hx).trans_le (min_le_right _ _)
      exact (hδ hx').2
  have hScoeff (n : ℕ) (v : Fin n → E) :
      ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G x₀) v ∈ (S : Set F) :=
    S.smul_mem _ (hIterMem n x₀ hp.analyticAt hMem v)
  let pS : FormalMultilinearSeries ℝ E W := fun n =>
    { toFun := fun v => mkW (((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G x₀) v) (hScoeff n v)
      map_update_add' := fun m i x y => hCoeInj (by
        rw [map_add, hMkW, hMkW, hMkW]
        exact ContinuousMultilinearMap.map_update_add _ m i x y)
      map_update_smul' := fun m i c x => hCoeInj (by
        rw [map_smul, hMkW, hMkW]
        exact ContinuousMultilinearMap.map_update_smul _ m i c x)
      cont := hMkCont ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G x₀).cont (hScoeff n) }
  have hpS_norm (n : ℕ) : ‖pS n‖ ≤ ‖p n‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (p n)) fun v => ?_
    change ‖mkW (((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G x₀) v) (hScoeff n v)‖ ≤
      ‖p n‖ * ∏ i, ‖v i‖
    rw [hCoeNorm, hMkW]
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      hp.iteratedFDeriv_eq_sum_of_completeSpace v]
    have hSumNorm : ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖ ≤
        (n.factorial : ℝ) * ‖p n‖ * ∏ i, ‖v i‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖
            ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v (σ i)‖ := by
              gcongr with σ; exact (p n).le_opNorm _
        _ = ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              congr 1
              exact Equiv.prod_comp σ fun i => ‖v i‖
        _ = (n.factorial : ℝ) * ‖p n‖ * ∏ i, ‖v i‖ := by
              simp [Fintype.card_perm, nsmul_eq_mul, mul_assoc]
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      (n.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖
          ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * ‖p n‖ * ∏ i, ‖v i‖) := by gcongr
      _ = ‖p n‖ * ∏ i, ‖v i‖ := by field_simp [hfac.ne']
  have hrS : r₁ ≤ pS.radius := by
    refine le_trans hr₁ (le_trans hp.r_le ?_)
    refine le_of_forall_lt_imp_le_of_dense fun (s : ℝ≥0∞) hs => ?_
    lift s to ℝ≥0 using ne_top_of_lt hs
    obtain ⟨C, hC⟩ := (p.summable_norm_mul_pow hs).tendsto_atTop_zero.bddAbove_range
    refine pS.le_radius_of_bound C fun n => ?_
    have h1 := mul_le_mul_of_nonneg_right (hpS_norm n) (pow_nonneg s.coe_nonneg n)
    exact h1.trans (hC ⟨n, rfl⟩)
  refine ⟨pS, r₁, ⟨hrS, hr₁_pos, ?_⟩⟩
  intro y hy
  have hy_ed : edist y 0 < r₁ := by simpa [Metric.mem_eball] using hy
  have hy' : y ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball]
    exact hy_ed.trans_le hr₁
  have hHy : x₀ + y ∈ Metric.eball x₀ r₁ := by
    rw [Metric.mem_eball, edist_dist]
    have hd : dist (x₀ + y) x₀ = dist y 0 := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [hd, ← edist_dist]
    exact hy_ed
  have hSumG : HasSum (fun n => p n fun _ => y) (G (x₀ + y)) :=
    hp.hasSum (by simpa [zero_add] using hy')
  have hEqTerm (n : ℕ) : coeW (pS n (fun _ => y)) = p n (fun _ => y) := by
    change coeW (mkW (((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G x₀) (fun _ => y)) _) = _
    rw [hMkW, smul_apply, hp.iteratedFDeriv_eq_sum_of_completeSpace,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    change (n.factorial : ℝ)⁻¹ • ((n.factorial : ℝ) • p n fun _ => y) = p n fun _ => y
    rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
  have hHasSumS : Summable (fun n => pS n fun _ => y) := by
    have hy0 : y ∈ Metric.eball (0 : E) pS.radius := by
      rw [Metric.mem_eball]
      exact hy_ed.trans_le hrS
    exact pS.summable hy0
  obtain ⟨sLim, hsLim⟩ := hHasSumS
  have hsLimVal : HasSum (fun n => coeW (pS n (fun _ => y))) (coeW sLim) :=
    hsLim.map coeW coeW.continuous
  have hEqVal : coeW sLim = coeW (H (x₀ + y)) := by
    rw [hHBall _ hHy]
    exact (hsLimVal.congr_fun fun n => (hEqTerm n).symm).unique hSumG
  have hsEq : sLim = H (x₀ + y) := hCoeInj hEqVal
  rwa [hsEq] at hsLim

/-- Analyticity of codomain restriction to a closed linear subspace. -/
theorem analyticAt_codRestrict_closedSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {G : E → F} {x₀ : E} (hG : AnalyticAt ℝ G x₀)
    (hMem : ∀ᶠ x in 𝓝 x₀, G x ∈ (S : Set F))
    {H : E → ↥S} (hH : ∀ᶠ x in 𝓝 x₀, (H x : F) = G x) :
    AnalyticAt ℝ H x₀ :=
  analyticAt_codRestrict_closedSubmodule_via S hS S.subtypeL (fun _ => rfl) Subtype.val_injective
    (fun y hy => ⟨y, hy⟩) (fun _ _ => rfl) (fun hf _ => hf.subtype_mk _) hG hMem hH

private theorem convex_cylinderTube : Convex ℝ cylinderTube := by
  intro x hx y hy a b ha hb hab
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 at hx
  change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < 1 at hy
  change ‖(WithLp.toLp 2 ![(a • x + b • y) 0, (a • x + b • y) 1] : Transverse)‖ < 1
  have hSplit :
      (WithLp.toLp 2 ![(a • x + b • y) 0, (a • x + b • y) 1] : Transverse) =
      a • WithLp.toLp 2 ![x 0, x 1] + b • WithLp.toLp 2 ![y 0, y 1] := by
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hSplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; simp [hab, hy]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; simp [hab, hx]
    · calc
        a * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ +
            b * ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖
            < a * 1 + b * 1 := add_lt_add (mul_lt_mul_of_pos_left hx ha_pos)
              (mul_lt_mul_of_pos_left hy hb_pos)
        _ = 1 := by linarith

private def radialScale (r : ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![r * x 0, r * x 1, x 2]

private theorem radialScale_mem_cylinderTube {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {x : Cartesian} (hx : x ∈ cylinderClosure) : radialScale r x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(radialScale r x) 0, (radialScale r x) 1] : Transverse)‖ < 1
  have hEq :
      (WithLp.toLp 2 ![(radialScale r x) 0, (radialScale r x) 1] : Transverse) =
      r • WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [radialScale]
  rw [hEq, norm_smul, Real.norm_of_nonneg hr₀]
  exact (mul_le_of_le_one_right hr₀ ((mem_cylinderClosure_iff x).mp hx)).trans_lt hr₁

private theorem radialScale_mem_cylinderClosure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    {x : Cartesian} (hx : x ∈ cylinderClosure) : radialScale r x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have hEq :
      (WithLp.toLp 2 ![(radialScale r x) 0, (radialScale r x) 1] : Transverse) =
      r • WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [radialScale]
  rw [hEq, norm_smul, Real.norm_of_nonneg hr₀]
  exact mul_le_one₀ hr₁ (norm_nonneg _) ((mem_cylinderClosure_iff x).mp hx)

private theorem tendsto_radialScale (x : Cartesian) :
    Tendsto (fun n : ℕ => radialScale (1 - 1 / ((n : ℝ) + 2)) x) atTop (𝓝 x) := by
  have hR : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hInv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hInv
  have hCont : Continuous (fun r : ℝ => radialScale r x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id.mul continuous_const
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  have h1 : radialScale 1 x = x := by
    ext i; fin_cases i <;> simp [radialScale]
  conv_rhs => rw [← h1]
  exact hCont.continuousAt.tendsto.comp hR

/-- Mean value increment bound for `PeriodicCyl1` extending up to the lateral boundary. -/
theorem cyl1_norm_sub_fderiv_le {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hα₀ : 0 ≤ α)
    (u : PeriodicCyl1 L α F) (x y : ↥cylinderClosure) :
    ‖u.val.1.val y - u.val.1.val x - (u.val.2.val x) (y.1 - x.1)‖ ≤
      ‖u.val.2.val‖ * ‖y.1 - x.1‖ ^ (1 + α) := by
  let rSeq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_mem (n : ℕ) : 0 ≤ rSeq n ∧ rSeq n < 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    constructor
    · rw [sub_nonneg, div_le_one hn]; linarith
    · linarith [div_pos zero_lt_one hn]
  have hStep (n : ℕ) :
      let xr : ↥cylinderClosure := ⟨radialScale (rSeq n) x.1,
        radialScale_mem_cylinderClosure (hr_mem n).1 (hr_mem n).2.le x.2⟩
      let yr : ↥cylinderClosure := ⟨radialScale (rSeq n) y.1,
        radialScale_mem_cylinderClosure (hr_mem n).1 (hr_mem n).2.le y.2⟩
      ‖u.val.1.val yr - u.val.1.val xr - (u.val.2.val xr) (yr.1 - xr.1)‖ ≤
        ‖u.val.2.val‖ * ‖yr.1 - xr.1‖ ^ (1 + α) := by
    intro xr yr
    let γ : ℝ → Cartesian := fun t => xr.1 + t • (yr.1 - xr.1)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cylinderTube := fun t ht => by
      have hxt : xr.1 ∈ cylinderTube := radialScale_mem_cylinderTube (hr_mem n).1 (hr_mem n).2 x.2
      have hyt : yr.1 ∈ cylinderTube := radialScale_mem_cylinderTube (hr_mem n).1 (hr_mem n).2 y.2
      have hEq : γ t = (1 - t) • xr.1 + t • yr.1 := by
        dsimp only [γ]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [hEq]
      exact convex_cylinderTube hxt hyt (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let g : ℝ → F := fun t => u.val.1.val.toCartesian (γ t) - t • ((u.val.2.val xr) (yr.1 - xr.1))
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g
          ((u.val.2.val.toCartesian (γ t) - u.val.2.val xr) (yr.1 - xr.1))
          (Icc 0 1) t := by
      intro t ht
      have hγ_deriv : HasDerivAt γ (yr.1 - xr.1) t := by
        have hL := ((hasDerivAt_id t).smul_const (yr.1 - xr.1)).const_add xr.1
        rwa [one_smul] at hL
      have hU := (u.property (γ t) (hγ_mem t ht)).comp_hasDerivAt t hγ_deriv
      rw [← CylinderHolder.toCartesian_apply_mem u.val.2.val
        (subset_cylinderClosure_of_mem_tube (hγ_mem t ht))] at hU
      have hLin : HasDerivAt (fun s : ℝ => s • ((u.val.2.val xr) (yr.1 - xr.1)))
          ((u.val.2.val xr) (yr.1 - xr.1)) t := by
        simpa using (hasDerivAt_id t).smul_const ((u.val.2.val xr) (yr.1 - xr.1))
      exact (hU.sub hLin).hasDerivWithinAt
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(u.val.2.val.toCartesian (γ t) - u.val.2.val xr) (yr.1 - xr.1)‖ ≤
          ‖u.val.2.val‖ * ‖yr.1 - xr.1‖ ^ (1 + α) := by
      intro t ht
      rw [CylinderHolder.toCartesian_apply_mem u.val.2.val
        (subset_cylinderClosure_of_mem_tube (hγ_mem t ht))]
      have h1 : ‖(u.val.2.val ⟨γ t, subset_cylinderClosure_of_mem_tube (hγ_mem t ht)⟩ -
          u.val.2.val xr) (yr.1 - xr.1)‖ ≤
          ‖u.val.2.val ⟨γ t, subset_cylinderClosure_of_mem_tube (hγ_mem t ht)⟩ -
            u.val.2.val xr‖ * ‖yr.1 - xr.1‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖u.val.2.val ⟨γ t, subset_cylinderClosure_of_mem_tube (hγ_mem t ht)⟩ -
          u.val.2.val xr‖ ≤ ‖u.val.2.val‖ * dist (γ t) xr.1 ^ α :=
        u.val.2.val.norm_sub_le_holder _ _
      have hDist : dist (γ t) xr.1 = t * ‖yr.1 - xr.1‖ := by
        rw [dist_eq_norm]
        have hSub : γ t - xr.1 = t • (yr.1 - xr.1) := by dsimp only [γ]; abel
        rw [hSub, norm_smul, Real.norm_of_nonneg ht.1]
      have hPow : dist (γ t) xr.1 ^ α ≤ ‖yr.1 - xr.1‖ ^ α := by
        rw [hDist]
        exact Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) ht.2) hα₀
      calc
        _ ≤ (‖u.val.2.val‖ * ‖yr.1 - xr.1‖ ^ α) * ‖yr.1 - xr.1‖ :=
          h1.trans (mul_le_mul_of_nonneg_right
            (h2.trans (mul_le_mul_of_nonneg_left hPow (norm_nonneg _))) (norm_nonneg _))
        _ = ‖u.val.2.val‖ * (‖yr.1 - xr.1‖ ^ (1 : ℝ) * ‖yr.1 - xr.1‖ ^ α) := by
          rw [Real.rpow_one]; ring
        _ = ‖u.val.2.val‖ * ‖yr.1 - xr.1‖ ^ (1 + α) := by
          by_cases h0 : ‖yr.1 - xr.1‖ = 0
          · have hPos : 0 < 1 + α := by linarith
            simp [h0, Real.zero_rpow hPos.ne']
          · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
    have hMV := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hg1 : g 1 = u.val.1.val yr - (u.val.2.val xr) (yr.1 - xr.1) := by
      dsimp only [g, γ]
      rw [one_smul, one_smul, add_sub_cancel, CylinderHolder.toCartesian_apply_mem]
    have hg0 : g 0 = u.val.1.val xr := by
      dsimp only [g, γ]
      rw [zero_smul, zero_smul, add_zero, sub_zero, CylinderHolder.toCartesian_apply_mem]
    have hEq : g 1 - g 0 = u.val.1.val yr - u.val.1.val xr - (u.val.2.val xr) (yr.1 - xr.1) := by
      rw [hg1, hg0]; abel
    simpa [hEq, Real.norm_of_nonneg zero_le_one, mul_one] using hMV
  let xrSeq : ℕ → ↥cylinderClosure := fun n =>
    ⟨radialScale (rSeq n) x.1, radialScale_mem_cylinderClosure (hr_mem n).1 (hr_mem n).2.le x.2⟩
  let yrSeq : ℕ → ↥cylinderClosure := fun n =>
    ⟨radialScale (rSeq n) y.1, radialScale_mem_cylinderClosure (hr_mem n).1 (hr_mem n).2.le y.2⟩
  have hLimX : Tendsto xrSeq atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (tendsto_radialScale x.1)
  have hLimY : Tendsto yrSeq atTop (𝓝 y) :=
    tendsto_subtype_rng.mpr (tendsto_radialScale y.1)
  have hLHS : Tendsto (fun n => ‖u.val.1.val (yrSeq n) - u.val.1.val (xrSeq n) -
      (u.val.2.val (xrSeq n)) ((yrSeq n).1 - (xrSeq n).1)‖) atTop
      (𝓝 ‖u.val.1.val y - u.val.1.val x - (u.val.2.val x) (y.1 - x.1)‖) := by
    have h1 := u.val.1.val.continuous_toFun.continuousAt.tendsto.comp hLimY
    have h2 := u.val.1.val.continuous_toFun.continuousAt.tendsto.comp hLimX
    have h3 : Tendsto (fun n => (u.val.2.val (xrSeq n)) ((yrSeq n).1 - (xrSeq n).1)) atTop
        (𝓝 ((u.val.2.val x) (y.1 - x.1))) :=
      (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        ((u.val.2.val.continuous_toFun.continuousAt.tendsto.comp hLimX).prodMk_nhds
          ((continuous_subtype_val.continuousAt.tendsto.comp hLimY).sub
            (continuous_subtype_val.continuousAt.tendsto.comp hLimX)))
    exact ((h1.sub h2).sub h3).norm
  have hRHS : Tendsto (fun n => ‖u.val.2.val‖ * ‖(yrSeq n).1 - (xrSeq n).1‖ ^ (1 + α)) atTop
      (𝓝 (‖u.val.2.val‖ * ‖y.1 - x.1‖ ^ (1 + α))) := by
    have hDiff : Tendsto (fun n => ‖(yrSeq n).1 - (xrSeq n).1‖) atTop (𝓝 ‖y.1 - x.1‖) :=
      ((continuous_subtype_val.continuousAt.tendsto.comp hLimY).sub
        (continuous_subtype_val.continuousAt.tendsto.comp hLimX)).norm
    exact tendsto_const_nhds.mul (hDiff.rpow_const (Or.inr (by linarith)))
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hStep)

theorem cyl1_hasFDerivWithinAt {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : 0 < α)
    (u : PeriodicCyl1 L α F) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    HasFDerivWithinAt u.val.1.val.toCartesian (u.val.2.val ⟨x, hx⟩) cylinderClosure x := by
  rw [hasFDerivWithinAt_iff_tendsto]
  have hBound : ∀ y ∈ cylinderClosure,
      ‖y - x‖⁻¹ * ‖u.val.1.val.toCartesian y - u.val.1.val.toCartesian x -
        (u.val.2.val ⟨x, hx⟩) (y - x)‖ ≤ ‖u.val.2.val‖ * ‖y - x‖ ^ α := fun y hy => by
    rw [CylinderHolder.toCartesian_apply_mem _ hy, CylinderHolder.toCartesian_apply_mem _ hx]
    by_cases h0 : ‖y - x‖ = 0
    · simp [h0]; positivity
    · have hPos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := cyl1_norm_sub_fderiv_le hα.le u ⟨x, hx⟩ ⟨y, hy⟩
      have hMul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hPos.le)
      refine hMul.trans_eq ?_
      rw [Real.rpow_add hPos, Real.rpow_one]
      field_simp [hPos.ne']
  have hT : Tendsto (fun y => ‖u.val.2.val‖ * ‖y - x‖ ^ α) (𝓝[cylinderClosure] x) (𝓝 0) := by
    have hLim : Tendsto (fun y : Cartesian => ‖y - x‖) (𝓝 x) (𝓝 0) := by
      have h : Tendsto (fun y : Cartesian => ‖y - x‖) (𝓝 x) (𝓝 ‖x - x‖) :=
        ((continuous_id.sub continuous_const).continuousAt).norm.tendsto
      rwa [sub_self, norm_zero] at h
    have hRpow : Tendsto (fun y : Cartesian => ‖u.val.2.val‖ * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
      rw [← mul_zero ‖u.val.2.val‖, ← h0]
      exact tendsto_const_nhds.mul (hLim.rpow_const (Or.inr hα.le))
    exact hRpow.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (eventually_nhdsWithin_of_forall hBound) hT

end PeriodicCyl1Operations

section SubspaceWrap

/-- Flat 1-field wrapper around `↥S` avoiding nested-submodule `NormedSpace` diamonds. -/
@[ext] structure SubspaceWrap {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (S : Submodule ℝ M) where
  toSub : ↥S

namespace SubspaceWrap

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Submodule ℝ M}

instance : Zero (SubspaceWrap S) := ⟨⟨0⟩⟩
instance : Add (SubspaceWrap S) := ⟨fun x y => ⟨x.toSub + y.toSub⟩⟩
instance : Neg (SubspaceWrap S) := ⟨fun x => ⟨-x.toSub⟩⟩
instance : Sub (SubspaceWrap S) := ⟨fun x y => ⟨x.toSub - y.toSub⟩⟩
instance : SMul ℕ (SubspaceWrap S) := ⟨fun n x => ⟨n • x.toSub⟩⟩
instance : SMul ℤ (SubspaceWrap S) := ⟨fun n x => ⟨n • x.toSub⟩⟩
instance : SMul ℝ (SubspaceWrap S) := ⟨fun r x => ⟨r • x.toSub⟩⟩
instance : Norm (SubspaceWrap S) := ⟨fun x => ‖x.toSub‖⟩
instance : Dist (SubspaceWrap S) := ⟨fun x y => dist x.toSub y.toSub⟩

theorem toSub_injective : Function.Injective (toSub : SubspaceWrap S → ↥S) :=
  fun _ _ h => SubspaceWrap.ext h

@[instance_reducible]
private def subspaceWrapAddCommGroup {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (S : Submodule ℝ M) : AddCommGroup (SubspaceWrap S) :=
  toSub_injective.addCommGroup toSub rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instNormedAddCommGroup : NormedAddCommGroup (SubspaceWrap S) :=
  { subspaceWrapAddCommGroup S with
    dist_self := fun x => dist_self x.toSub
    dist_comm := fun x y => dist_comm x.toSub y.toSub
    dist_triangle := fun x y z => dist_triangle x.toSub y.toSub z.toSub
    eq_of_dist_eq_zero := fun h => SubspaceWrap.ext (eq_of_dist_eq_zero h)
    dist_eq := fun x y => (dist_eq_norm x.toSub y.toSub).trans
      (by rw [norm_sub_rev, sub_eq_neg_add]; rfl) }

instance instModule : Module ℝ (SubspaceWrap S) :=
  toSub_injective.module ℝ
    ({ toFun := toSub, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      SubspaceWrap S →+ ↥S)
    (fun _ _ => rfl)

instance instNormedSpace : NormedSpace ℝ (SubspaceWrap S) where
  norm_smul_le r x := norm_smul_le r x.toSub

theorem completeSpace [CompleteSpace M] (hS : IsClosed (S : Set M)) :
    CompleteSpace (SubspaceWrap S) := by
  let _ : CompleteSpace ↥S := hS.completeSpace_coe
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n).toSub) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨⟨L⟩, Metric.tendsto_atTop.mpr fun ε hε => Metric.tendsto_atTop.mp hL ε hε⟩

/-- Linear isometry equivalence between `SubspaceWrap S` and `↥S`. -/
def toSubLIE (S : Submodule ℝ M) : SubspaceWrap S ≃ₗᵢ[ℝ] ↥S where
  toFun := toSub
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Ambient inclusion into `M` as a continuous linear map. -/
def subtypeL (S : Submodule ℝ M) : SubspaceWrap S →L[ℝ] M :=
  S.subtypeL.comp (toSubLIE S).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem subtypeL_apply (S : Submodule ℝ M) (x : SubspaceWrap S) :
    subtypeL S x = (x.toSub : M) := rfl

theorem analyticAt_of_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace M] (hS : IsClosed (S : Set M))
    {G : E → M} {x₀ : E} (hG : AnalyticAt ℝ G x₀)
    (hMem : ∀ᶠ x in 𝓝 x₀, G x ∈ (S : Set M))
    {H : E → SubspaceWrap S} (hH : ∀ᶠ x in 𝓝 x₀, (H x).toSub.val = G x) :
    AnalyticAt ℝ H x₀ := by
  let _ : CompleteSpace (SubspaceWrap S) := completeSpace hS
  exact analyticAt_codRestrict_closedSubmodule_via S hS (subtypeL S) (fun _ => rfl)
    (fun _ _ h => SubspaceWrap.ext (Subtype.ext h))
    (fun y hy => ⟨⟨y, hy⟩⟩) (fun _ _ => rfl)
    (fun hf _ =>
      continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε =>
        Metric.tendsto_nhds.mp (hf.tendsto t) ε hε)
    hG hMem hH

theorem analyticAt_iff_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace M] (hS : IsClosed (S : Set M))
    {H : E → SubspaceWrap S} {x₀ : E} :
    AnalyticAt ℝ H x₀ ↔ AnalyticAt ℝ (fun x => (H x).toSub.val) x₀ :=
  ⟨fun h => (subtypeL S).analyticAt (H x₀) |>.comp h,
    fun hAmb => analyticAt_of_ambient hS hAmb
      (Eventually.of_forall fun x => (H x).toSub.property) (Eventually.of_forall fun _ => rfl)⟩

end SubspaceWrap

end SubspaceWrap

section PeriodicCyl0Power

/-- Constant positive power `(f₀)^a` as a `PeriodicCyl0` scalar field. -/
def periodicCyl0ConstRpow {L α c₀ : ℝ} (hc₀ : 0 < c₀) (_hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x) (a : ℝ) :
    PeriodicCyl0 L α ℝ :=
  let M₀ : ℝ := max c₀ ‖f₀.val‖
  let K : ℝ := |a| * max (c₀ ^ (a - 1)) (M₀ ^ (a - 1))
  let R₀ : ℝ := max (c₀ ^ a) (M₀ ^ a)
  have hM₀ : c₀ ≤ M₀ := le_max_left _ _
  have hBound_f (x : ↥cylinderClosure) : f₀.val x ∈ Icc c₀ M₀ :=
    ⟨hf₀ x, (le_abs_self _).trans ((f₀.val.norm_apply_le x).trans (le_max_right _ _))⟩
  have hCont : Continuous (fun x : ↥cylinderClosure => (f₀.val x) ^ a) :=
    f₀.val.continuous_toFun.rpow continuous_const
      fun x => Or.inl (hc₀.trans_le (hf₀ x)).ne'
  have hDeriv (t : ℝ) (ht : t ∈ Icc c₀ M₀) :
      HasDerivWithinAt (fun s : ℝ => s ^ a) (a * t ^ (a - 1)) (Icc c₀ M₀) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (hc₀.trans_le ht.1).ne')).hasDerivWithinAt
  have hDerivBd (t : ℝ) (ht : t ∈ Icc c₀ M₀) : ‖a * t ^ (a - 1)‖ ≤ K := by
    have ht0 : 0 < t := hc₀.trans_le ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    rcases le_total 0 (a - 1) with ha | ha
    · exact (Real.rpow_le_rpow ht0.le ht.2 ha).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc₀ ht.1 ha).trans (le_max_left _ _)
  let ch : CylinderHolder α ℝ :=
    CylinderHolder.ofBounds hCont R₀ (K * ‖f₀.val‖) (by positivity) (by positivity)
      (fun x => by
        have ht0 : 0 < f₀.val x := hc₀.trans_le (hf₀ x)
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        rcases le_total 0 a with ha | ha
        · exact (Real.rpow_le_rpow ht0.le (hBound_f x).2 ha).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hc₀ (hBound_f x).1 ha).trans (le_max_left _ _))
      (fun x y => by
        have hMV := (convex_Icc c₀ M₀).norm_image_sub_le_of_norm_hasDerivWithin_le
          hDeriv hDerivBd (hBound_f y) (hBound_f x)
        rw [mul_assoc]
        exact hMV.trans (mul_le_mul_of_nonneg_left (f₀.val.norm_sub_le_holder x y) (by positivity)))
  ⟨ch, fun x => by
    simp only [ch, CylinderHolder.ofBounds_apply]
    rw [f₀.property x]⟩

@[simp] theorem periodicCyl0ConstRpow_apply {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x)
    (a : ℝ) (x : ↥cylinderClosure) :
    (periodicCyl0ConstRpow hc₀ hα f₀ hf₀ a).val x = (f₀.val x) ^ a := rfl

/-- Local power `f ↦ f^a` around a uniformly positive `f₀ : PeriodicCyl0 L α ℝ`. -/
def periodicCyl0RpowAt {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x)
    (a : ℝ) (f : PeriodicCyl0 L α ℝ) : PeriodicCyl0 L α ℝ :=
  periodicCyl0ConstRpow hc₀ hα f₀ hf₀ a * periodicCylOneAddRpow a (Ring.inverse f₀ * (f - f₀))

theorem analyticAt_periodicCyl0RpowAt {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x) (a : ℝ) :
    AnalyticAt ℝ (periodicCyl0RpowAt hc₀ hα f₀ hf₀ a) f₀ := by
  let q : PeriodicCyl0 L α ℝ → PeriodicCyl0 L α ℝ := fun f => Ring.inverse f₀ * (f - f₀)
  have hq : AnalyticAt ℝ q f₀ := analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hq0 : q f₀ = 0 := by simp [q]
  have hOne : AnalyticAt ℝ (fun f => periodicCylOneAddRpow a (q f)) f₀ := by
    have hA : AnalyticAt ℝ (periodicCylOneAddRpow (L := L) (α := α) a) (q f₀) := by
      rw [hq0]
      exact periodicCylOneAddRpow_analyticOnNhd a 0 (Metric.mem_ball_self zero_lt_one)
    exact hA.comp hq
  exact analyticAt_const.mul hOne

theorem periodicCyl0RpowAt_eventually_eq {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x) (a : ℝ) :
    ∀ᶠ f in 𝓝 f₀, ∀ x : ↥cylinderClosure,
      (periodicCyl0RpowAt hc₀ hα f₀ hf₀ a f).val x = (f.val x) ^ a := by
  have hUnit : IsUnit f₀ := periodicCyl0_isUnit_of_pos hc₀ hα f₀ hf₀
  let rInv : ℝ := ‖Ring.inverse f₀‖ + 1
  have hrInv : 0 < rInv := by positivity
  let δ : ℝ := min (c₀ / 2) rInv⁻¹
  have hδ : 0 < δ := lt_min (half_pos hc₀) (inv_pos.mpr hrInv)
  filter_upwards [Metric.ball_mem_nhds f₀ hδ] with f hf x
  have hNorm : ‖f - f₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hf
  have hSmall : ‖Ring.inverse f₀ * (f - f₀)‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    have h1 : ‖Ring.inverse f₀‖ * ‖f - f₀‖ < rInv * rInv⁻¹ := by
      rcases eq_or_lt_of_le (norm_nonneg (Ring.inverse f₀)) with h0 | hpos
      · rw [← h0, zero_mul, mul_inv_cancel₀ hrInv.ne']; exact zero_lt_one
      · have hLt : ‖Ring.inverse f₀‖ < rInv := by linarith
        exact mul_lt_mul' hLt.le (hNorm.trans_le (min_le_right _ _)) (norm_nonneg _) hrInv
    simpa [mul_inv_cancel₀ hrInv.ne'] using h1
  have hfPos : 0 < f.val x := by
    have hDiff : |f.val x - f₀.val x| ≤ ‖f - f₀‖ := by
      change |(f - f₀).val x| ≤ ‖(f - f₀).val‖
      simpa only [Real.norm_eq_abs] using (f - f₀).val.norm_apply_le x
    have hLow : f₀.val x - f.val x ≤ |f.val x - f₀.val x| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hf₀ x, hNorm.trans_le (min_le_left _ _)]
  have hf₀Pos : 0 < f₀.val x := hc₀.trans_le (hf₀ x)
  rw [periodicCyl0RpowAt, periodicCyl0_coe_mul, periodicCyl0ConstRpow_apply,
    periodicCylOneAddRpow_apply a _ hSmall x, periodicCyl0_coe_mul,
    ringInverse_periodicCyl0_apply hUnit x]
  have hRatio : 1 + (f₀.val x)⁻¹ * ((f - f₀).val x) = f.val x / f₀.val x := by
    change 1 + (f₀.val x)⁻¹ * (f.val x - f₀.val x) = f.val x / f₀.val x
    field_simp [hf₀Pos.ne']
    ring
  rw [hRatio, ← Real.mul_rpow hf₀Pos.le (div_nonneg hfPos.le hf₀Pos.le)]
  congr 1
  field_simp [hf₀Pos.ne']

end PeriodicCyl0Power

section Cyl12Wrappers

/-- Flat wrapper around `PeriodicCyl1` for fast `AnalyticAt` and `→L[ℝ]` synthesis. -/
abbrev Cyl1 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  SubspaceWrap (periodicCyl1Submodule L α F)

instance instCompleteSpaceCyl1 (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (Cyl1 L α F) :=
  SubspaceWrap.completeSpace (isClosed_periodicCyl1Submodule L α F)

def cyl1Val (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl1 L α F →L[ℝ] PeriodicCyl0 L α F :=
  (cyl1ValCLM L α F).comp (SubspaceWrap.toSubLIE _).toContinuousLinearEquiv.toContinuousLinearMap

def cyl1Deriv (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl1 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
  (cyl1DerivCLM L α F).comp (SubspaceWrap.toSubLIE _).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem cyl1Val_apply {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl1 L α F) : cyl1Val L α F u = u.toSub.val.1 := rfl

@[simp] theorem cyl1Deriv_apply {L α : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Cyl1 L α F) : cyl1Deriv L α F u = u.toSub.val.2 := rfl

def cyl1Const (L α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] Cyl1 L α F :=
  (SubspaceWrap.toSubLIE _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (cyl1ConstCLM L α)

def cyl1Comp (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : Cyl1 L α E →L[ℝ] Cyl1 L α F :=
  (SubspaceWrap.toSubLIE _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((cyl1CompCLM L α T).comp (SubspaceWrap.toSubLIE _).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Closed `C^{2, α}` submodule over `Cyl1` for diamond-free `NormedSpace`/`AnalyticAt`. -/
def cyl2Submodule (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (Cyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) where
  carrier := {p | ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
    HasFDerivAt (cyl1Deriv L α F p.1).val.toCartesian
      (p.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x}
  zero_mem' := fun x _ => by
    change HasFDerivAt (0 : PeriodicCyl0 L α (Cartesian →L[ℝ] F)).val.toCartesian _ x
    rw [toCartesian_eqOn_zero]
    exact hasFDerivAt_const _ _
  add_mem' := fun {p q} hp hq x hx => by
    change HasFDerivAt ((cyl1Deriv L α F p.1) + (cyl1Deriv L α F q.1)).val.toCartesian
      ((p.2 + q.2).val _) x
    rw [toCartesian_eqOn_add]
    exact (hp x hx).add (hq x hx)
  smul_mem' := fun r p hp x hx => by
    change HasFDerivAt (r • (cyl1Deriv L α F p.1)).val.toCartesian ((r • p.2).val _) x
    rw [toCartesian_eqOn_smul]
    exact (hp x hx).const_smul r

theorem isClosed_cyl2Submodule (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (cyl2Submodule L α F :
      Set (Cyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))) := by
  let Lmap : (Cyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) →L[ℝ]
      (PeriodicCyl0 L α (Cartesian →L[ℝ] F) × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F)) :=
    (cyl1Deriv L α F).prodMap (ContinuousLinearMap.id ℝ _)
  have hEq : (cyl2Submodule L α F :
      Set (Cyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))) =
      Lmap ⁻¹' {q | ∀ x : Cartesian, ∀ hx : x ∈ cylinderTube,
        HasFDerivAt q.1.val.toCartesian (q.2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x} :=
    rfl
  rw [hEq]
  exact isClosed_hasFDerivAt_cylinderTube.preimage Lmap.continuous

/-- Flat wrapper around `cyl2Submodule` for fast `AnalyticAt` and `→L[ℝ]` synthesis. -/
abbrev Cyl2 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  SubspaceWrap (M := Cyl1 L α F × PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))
    (cyl2Submodule L α F)

instance instCompleteSpaceCyl2 (L α : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (Cyl2 L α F) :=
  SubspaceWrap.completeSpace (isClosed_cyl2Submodule L α F)

def cyl2ToCyl1 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl2 L α F →L[ℝ] Cyl1 L α F :=
  (ContinuousLinearMap.fst ℝ (Cyl1 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))).comp (SubspaceWrap.subtypeL _)

def cyl2Deriv1 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl2 L α F →L[ℝ] Cyl1 L α (Cartesian →L[ℝ] F) where
  toLinearMap :=
    { toFun := fun u => ⟨⟨(cyl1Deriv L α F u.toSub.val.1, u.toSub.val.2), fun x hx => u.toSub.property x hx⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont :=
    continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε => by
      have hCont : Continuous (fun u : Cyl2 L α F =>
          (cyl1Deriv L α F u.toSub.val.1, u.toSub.val.2)) :=
        (((cyl1Deriv L α F).continuous.comp continuous_fst).prodMk continuous_snd).comp
          (SubspaceWrap.subtypeL _).continuous
      filter_upwards [Metric.tendsto_nhds.mp (hCont.tendsto t) ε hε] with u hu
      exact hu

def cyl2Val (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl2 L α F →L[ℝ] PeriodicCyl0 L α F :=
  (cyl1Val L α F).comp (cyl2ToCyl1 L α F)

def cyl2D1 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl2 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] F) :=
  (cyl1Deriv L α F).comp (cyl2ToCyl1 L α F)

def cyl2D2 (L α : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Cyl2 L α F →L[ℝ] PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  (ContinuousLinearMap.snd ℝ (Cyl1 L α F)
    (PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] F))).comp (SubspaceWrap.subtypeL _)

def cyl1MulBilin (L α : ℝ) {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (u : Cyl1 L α E) (v : Cyl1 L α G) : Cyl1 L α F :=
  ⟨cyl1Bilin L α B u.toSub v.toSub⟩

theorem analyticAt_cyl1MulBilin {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (p₀ : Cyl1 L α E × Cyl1 L α G) :
    AnalyticAt ℝ (fun p : Cyl1 L α E × Cyl1 L α G => cyl1MulBilin L α B p.1 p.2) p₀ :=
  analyticAt_bilinear (cyl1MulBilin L α B)
    (fun u₁ u₂ v => SubspaceWrap.ext (cyl1Bilin_add_left B u₁.toSub u₂.toSub v.toSub))
    (fun r u v => SubspaceWrap.ext (cyl1Bilin_smul_left B r u.toSub v.toSub))
    (fun u v₁ v₂ => SubspaceWrap.ext (cyl1Bilin_add_right B u.toSub v₁.toSub v₂.toSub))
    (fun r u v => SubspaceWrap.ext (cyl1Bilin_smul_right B r u.toSub v.toSub))
    (cyl1Bilin_norm_le B ·.toSub ·.toSub) p₀

theorem analyticAt_periodicCyl0BilinCLM {L α : ℝ} {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] G →L[ℝ] F) (p₀ : PeriodicCyl0 L α E × PeriodicCyl0 L α G) :
    AnalyticAt ℝ (fun p : PeriodicCyl0 L α E × PeriodicCyl0 L α G =>
      periodicCyl0BilinCLM L α B p.1 p.2) p₀ :=
  analyticAt_bilinear (fun a b => periodicCyl0BilinCLM L α B a b)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (periodicCyl0BilinCLM_norm_le_of_bound B (norm_nonneg B) B.le_opNorm₂) p₀

theorem analyticAt_periodicCylSMulCLM_prod {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p₀ : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α F) :
    AnalyticAt ℝ (fun p : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α F =>
      periodicCylSMulCLM L α F p.1 p.2) p₀ :=
  analyticAt_bilinear (fun a b => periodicCylSMulCLM L α F a b)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (periodicCyl0BilinCLM_norm_le_of_bound
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) zero_le_one
      (fun a v => by simp [norm_smul])) p₀

theorem analyticAt_cyl1_iff {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : E → Cyl1 L α F} {x₀ : E} :
    AnalyticAt ℝ H x₀ ↔
      AnalyticAt ℝ (fun x => cyl1Val L α F (H x)) x₀ ∧
      AnalyticAt ℝ (fun x => cyl1Deriv L α F (H x)) x₀ := by
  rw [SubspaceWrap.analyticAt_iff_ambient (isClosed_periodicCyl1Submodule L α F)]
  exact ⟨fun h =>
      ⟨(ContinuousLinearMap.fst ℝ (PeriodicCyl0 L α F)
          (PeriodicCyl0 L α (Cartesian →L[ℝ] F))).analyticAt _ |>.comp h,
       (ContinuousLinearMap.snd ℝ (PeriodicCyl0 L α F)
          (PeriodicCyl0 L α (Cartesian →L[ℝ] F))).analyticAt _ |>.comp h⟩,
    fun ⟨h1, h2⟩ => h1.prod h2⟩

private theorem hasFDerivAt_cyl1RingInverse_raw {L α c : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (f : Cyl1 L α ℝ) (hfPos : ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x) :
    (Ring.inverse (cyl1Val L α ℝ f),
      periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ)
        (-(Ring.inverse (cyl1Val L α ℝ f) * Ring.inverse (cyl1Val L α ℝ f)))
        (cyl1Deriv L α ℝ f)) ∈ periodicCyl1Submodule L α ℝ := by
  intro x hx
  let inv0 : PeriodicCyl0 L α ℝ := Ring.inverse (cyl1Val L α ℝ f)
  let negSq : PeriodicCyl0 L α ℝ := -(inv0 * inv0)
  let d0 : PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) :=
    periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ) negSq (cyl1Deriv L α ℝ f)
  have hUnit : IsUnit (cyl1Val L α ℝ f) := periodicCyl0_isUnit_of_pos hc hα _ hfPos
  have hxCl : x ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hx
  have hPosVal : ∀ y ∈ cylinderTube, 0 < (cyl1Val L α ℝ f).val.toCartesian y := fun y hy => by
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
    exact hc.trans_le (hfPos _)
  have hEq : inv0.val.toCartesian =ᶠ[𝓝 x] fun y => ((cyl1Val L α ℝ f).val.toCartesian y)⁻¹ := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyCl, CylinderHolder.toCartesian_apply_mem _ hyCl,
      ringInverse_periodicCyl0_apply hUnit]
  have hInv := ((hasFDerivAt_inv (hPosVal x hx).ne').comp x (f.toSub.property x hx)).congr_of_eventuallyEq hEq
  refine hInv.congr_fderiv ?_
  ext w
  symm
  rw [periodicCylSMulCLM_apply]
  have hInvEq : inv0.val ⟨x, hxCl⟩ = ((cyl1Val L α ℝ f).val ⟨x, hxCl⟩)⁻¹ :=
    ringInverse_periodicCyl0_apply hUnit ⟨x, hxCl⟩
  have hNegSq : negSq.val ⟨x, hxCl⟩ = -(inv0.val ⟨x, hxCl⟩ * inv0.val ⟨x, hxCl⟩) := rfl
  change negSq.val ⟨x, hxCl⟩ * ((cyl1Deriv L α ℝ f).val ⟨x, hxCl⟩ w) =
    ((cyl1Deriv L α ℝ f).val ⟨x, hxCl⟩ w) * -((cyl1Val L α ℝ f).val.toCartesian x ^ 2)⁻¹
  rw [hNegSq, hInvEq, CylinderHolder.toCartesian_apply_mem _ hxCl, sq]
  ring

/-- Multiplicative inverse on `Cyl1 L α ℝ` (defined on uniformly positive elements, `0` otherwise). -/
def cyl1RingInverse (L α : ℝ) (f : Cyl1 L α ℝ) : Cyl1 L α ℝ := by
  classical
  exact if h : ∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x then
    if hα : 0 ≤ α then
      ⟨⟨_, hasFDerivAt_cyl1RingInverse_raw h.choose_spec.1 hα f h.choose_spec.2⟩⟩
    else 0
  else 0

theorem analyticAt_cyl1RingInverse_of_pos {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x) :
    AnalyticAt ℝ (cyl1RingInverse L α) f₀ := by
  let raw : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun f =>
    (Ring.inverse (cyl1Val L α ℝ f),
      periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ)
        (-(Ring.inverse (cyl1Val L α ℝ f) * Ring.inverse (cyl1Val L α ℝ f))) (cyl1Deriv L α ℝ f))
  have hInv0 : AnalyticAt ℝ (fun f => Ring.inverse (cyl1Val L α ℝ f)) f₀ :=
    (analyticAt_ringInverse_of_pos hc₀ hα (cyl1Val L α ℝ f₀) hf₀).comp ((cyl1Val L α ℝ).analyticAt f₀)
  have hRaw : AnalyticAt ℝ raw f₀ := by
    refine hInv0.prod ?_
    have hNegSq : AnalyticAt ℝ
        (fun f => -(Ring.inverse (cyl1Val L α ℝ f) * Ring.inverse (cyl1Val L α ℝ f))) f₀ :=
      (hInv0.mul hInv0).neg
    let Fp : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) →
        PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun p =>
      periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ) p.1 p.2
    let gp : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun f =>
      (-(Ring.inverse (cyl1Val L α ℝ f) * Ring.inverse (cyl1Val L α ℝ f)), cyl1Deriv L α ℝ f)
    exact AnalyticAt.comp (g := Fp) (f := gp)
      (analyticAt_periodicCylSMulCLM_prod (gp f₀))
      (hNegSq.prod ((cyl1Deriv L α ℝ).analyticAt f₀))
  have hBall : ∀ᶠ f in 𝓝 f₀, ∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x := by
    filter_upwards [Metric.ball_mem_nhds f₀ (half_pos hc₀)] with f hf
    have hDiff : ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ < c₀ / 2 := by
      have h1 : ‖cyl1Val L α ℝ (f - f₀)‖ ≤ ‖f - f₀‖ := le_max_left _ _
      rw [ContinuousLinearMap.map_sub] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hf)
    refine ⟨c₀ / 2, half_pos hc₀, fun x => ?_⟩
    have hPt : |(cyl1Val L α ℝ (f - f₀)).val x| ≤ ‖cyl1Val L α ℝ (f - f₀)‖ :=
      (cyl1Val L α ℝ (f - f₀)).val.norm_apply_le x
    change |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| ≤ ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ at hPt
    have hLe : (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| := by
      change (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f).val x - (cyl1Val L α ℝ f₀).val x|
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hf₀ x, hPt.trans_lt hDiff]
  have hMem : ∀ᶠ f in 𝓝 f₀, raw f ∈ (periodicCyl1Submodule L α ℝ :
      Set (PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ))) :=
    hBall.mono fun f ⟨c, hc, hfPos⟩ => hasFDerivAt_cyl1RingInverse_raw hc hα f hfPos
  have hH : ∀ᶠ f in 𝓝 f₀, (cyl1RingInverse L α f).toSub.val = raw f :=
    hBall.mono fun f hfEx => by
      simp only [cyl1RingInverse, hfEx, hα, ↓reduceDIte]
      rfl
  exact SubspaceWrap.analyticAt_of_ambient (isClosed_periodicCyl1Submodule L α ℝ) hRaw hMem hH

theorem periodicCyl0RpowAt_self {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : PeriodicCyl0 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ f₀.val x)
    (a : ℝ) (x : ↥cylinderClosure) :
    (periodicCyl0RpowAt hc₀ hα f₀ hf₀ a f₀).val x = (f₀.val x) ^ a := by
  have hSmall : ‖Ring.inverse f₀ * (f₀ - f₀)‖ < 1 := by simp
  rw [periodicCyl0RpowAt, periodicCyl0_coe_mul, periodicCyl0ConstRpow_apply,
    periodicCylOneAddRpow_apply a _ hSmall x]
  simp

private theorem hasFDerivAt_cyl1RpowAt_raw {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x)
    (a : ℝ) (f : Cyl1 L α ℝ)
    (hc : ∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x)
    (hu0 : ∀ x : ↥cylinderClosure,
      (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f)).val x =
        ((cyl1Val L α ℝ f).val x) ^ a)
    (hu1 : ∀ x : ↥cylinderClosure,
      (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f)).val x =
        ((cyl1Val L α ℝ f).val x) ^ (a - 1)) :
    (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f),
      periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ)
        (a • periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f))
        (cyl1Deriv L α ℝ f)) ∈ periodicCyl1Submodule L α ℝ := by
  intro x hx
  rcases hc with ⟨c, hcPos, hfPos⟩
  let u0 := periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f)
  let u1 := periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f)
  let d0 := periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ) (a • u1) (cyl1Deriv L α ℝ f)
  have hxCl : x ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hx
  have hPosVal : 0 < (cyl1Val L α ℝ f).val.toCartesian x := by
    rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
    exact hcPos.trans_le (hfPos _)
  have hEq : u0.val.toCartesian =ᶠ[𝓝 x] fun y => ((cyl1Val L α ℝ f).val.toCartesian y) ^ a := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyCl, CylinderHolder.toCartesian_apply_mem _ hyCl, hu0]
  have hPow := ((Real.hasDerivAt_rpow_const (Or.inl hPosVal.ne')).hasFDerivAt.comp x
    (f.toSub.property x hx)).congr_of_eventuallyEq hEq
  refine hPow.congr_fderiv ?_
  ext w
  symm
  rw [periodicCylSMulCLM_apply]
  change (a * u1.val ⟨x, hxCl⟩) * ((cyl1Deriv L α ℝ f).val ⟨x, hxCl⟩ w) =
    ((cyl1Deriv L α ℝ f).val ⟨x, hxCl⟩ w) *
      (a * ((cyl1Val L α ℝ f).val.toCartesian x) ^ (a - 1))
  rw [hu1 ⟨x, hxCl⟩, CylinderHolder.toCartesian_apply_mem _ hxCl]
  ring

/-- Local fractional power `f ↦ f^a` on `Cyl1 L α ℝ` around a uniformly positive `f₀`. -/
def cyl1RpowAt {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x)
    (a : ℝ) (f : Cyl1 L α ℝ) : Cyl1 L α ℝ := by
  classical
  exact if h :
      (∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x) ∧
      (∀ x : ↥cylinderClosure,
        (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f)).val x =
          ((cyl1Val L α ℝ f).val x) ^ a) ∧
      (∀ x : ↥cylinderClosure,
        (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f)).val x =
          ((cyl1Val L α ℝ f).val x) ^ (a - 1)) then
    ⟨⟨_, hasFDerivAt_cyl1RpowAt_raw hc₀ hα f₀ hf₀ a f h.1 h.2.1 h.2.2⟩⟩
  else 0

theorem analyticAt_cyl1RpowAt {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x) (a : ℝ) :
    AnalyticAt ℝ (cyl1RpowAt hc₀ hα f₀ hf₀ a) f₀ := by
  let u0 : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ := fun f =>
    periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f)
  let u1 : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ := fun f =>
    periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f)
  let raw : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun f =>
    (u0 f, periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ) (a • u1 f) (cyl1Deriv L α ℝ f))
  have hu0A : AnalyticAt ℝ u0 f₀ :=
    (analyticAt_periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a).comp
      ((cyl1Val L α ℝ).analyticAt f₀)
  have hu1A : AnalyticAt ℝ u1 f₀ :=
    (analyticAt_periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1)).comp
      ((cyl1Val L α ℝ).analyticAt f₀)
  have hRaw : AnalyticAt ℝ raw f₀ := by
    refine hu0A.prod ?_
    let Fp : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) →
        PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun p =>
      periodicCylSMulCLM L α (Cartesian →L[ℝ] ℝ) p.1 p.2
    let gp : Cyl1 L α ℝ → PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) := fun f =>
      (a • u1 f, cyl1Deriv L α ℝ f)
    exact AnalyticAt.comp (g := Fp) (f := gp)
      (analyticAt_periodicCylSMulCLM_prod (gp f₀))
      (((analyticAt_const (v := a)).smul hu1A).prod ((cyl1Deriv L α ℝ).analyticAt f₀))
  have hPosBall : ∀ᶠ f in 𝓝 f₀, ∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x := by
    filter_upwards [Metric.ball_mem_nhds f₀ (half_pos hc₀)] with f hf
    have hDiff : ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ < c₀ / 2 := by
      have h1 : ‖cyl1Val L α ℝ (f - f₀)‖ ≤ ‖f - f₀‖ := le_max_left _ _
      rw [ContinuousLinearMap.map_sub] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hf)
    refine ⟨c₀ / 2, half_pos hc₀, fun x => ?_⟩
    have hPt : |(cyl1Val L α ℝ (f - f₀)).val x| ≤ ‖cyl1Val L α ℝ (f - f₀)‖ :=
      (cyl1Val L α ℝ (f - f₀)).val.norm_apply_le x
    change |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| ≤ ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ at hPt
    have hLe : (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| := by
      change (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f).val x - (cyl1Val L α ℝ f₀).val x|
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hf₀ x, hPt.trans_lt hDiff]
  have hEv0 : ∀ᶠ f in 𝓝 f₀, ∀ x : ↥cylinderClosure,
      (u0 f).val x = ((cyl1Val L α ℝ f).val x) ^ a :=
    ((cyl1Val L α ℝ).continuous.continuousAt).eventually
      (periodicCyl0RpowAt_eventually_eq hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a)
  have hEv1 : ∀ᶠ f in 𝓝 f₀, ∀ x : ↥cylinderClosure,
      (u1 f).val x = ((cyl1Val L α ℝ f).val x) ^ (a - 1) :=
    ((cyl1Val L α ℝ).continuous.continuousAt).eventually
      (periodicCyl0RpowAt_eventually_eq hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1))
  have hAll : ∀ᶠ f in 𝓝 f₀,
      (∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x) ∧
      (∀ x : ↥cylinderClosure, (u0 f).val x = ((cyl1Val L α ℝ f).val x) ^ a) ∧
      (∀ x : ↥cylinderClosure, (u1 f).val x = ((cyl1Val L α ℝ f).val x) ^ (a - 1)) :=
    hPosBall.and (hEv0.and hEv1)
  have hMem : ∀ᶠ f in 𝓝 f₀, raw f ∈ (periodicCyl1Submodule L α ℝ :
      Set (PeriodicCyl0 L α ℝ × PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ))) :=
    hAll.mono fun f hf => hasFDerivAt_cyl1RpowAt_raw hc₀ hα f₀ hf₀ a f hf.1 hf.2.1 hf.2.2
  have hH : ∀ᶠ f in 𝓝 f₀, (cyl1RpowAt hc₀ hα f₀ hf₀ a f).toSub.val = raw f :=
    hAll.mono fun f hf => by
      dsimp only [cyl1RpowAt]
      split_ifs with hCond
      · rfl
      · exact absurd hf hCond
  exact SubspaceWrap.analyticAt_of_ambient (isClosed_periodicCyl1Submodule L α ℝ) hRaw hMem hH

theorem cyl1RpowAt_eventually_eq {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x) (a : ℝ) :
    ∀ᶠ f in 𝓝 f₀, ∀ x : ↥cylinderClosure,
      (cyl1Val L α ℝ (cyl1RpowAt hc₀ hα f₀ hf₀ a f)).val x = ((cyl1Val L α ℝ f).val x) ^ a := by
  have hPosBall : ∀ᶠ f in 𝓝 f₀, ∃ c > 0, ∀ x : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f).val x := by
    filter_upwards [Metric.ball_mem_nhds f₀ (half_pos hc₀)] with f hf
    have hDiff : ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ < c₀ / 2 := by
      have h1 : ‖cyl1Val L α ℝ (f - f₀)‖ ≤ ‖f - f₀‖ := le_max_left _ _
      rw [ContinuousLinearMap.map_sub] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hf)
    refine ⟨c₀ / 2, half_pos hc₀, fun x => ?_⟩
    have hPt : |(cyl1Val L α ℝ (f - f₀)).val x| ≤ ‖cyl1Val L α ℝ (f - f₀)‖ :=
      (cyl1Val L α ℝ (f - f₀)).val.norm_apply_le x
    change |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| ≤ ‖cyl1Val L α ℝ f - cyl1Val L α ℝ f₀‖ at hPt
    have hLe : (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f - cyl1Val L α ℝ f₀).val x| := by
      change (cyl1Val L α ℝ f₀).val x - (cyl1Val L α ℝ f).val x ≤
        |(cyl1Val L α ℝ f).val x - (cyl1Val L α ℝ f₀).val x|
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hf₀ x, hPt.trans_lt hDiff]
  have hEv0 := ((cyl1Val L α ℝ).continuous.continuousAt).eventually
    (periodicCyl0RpowAt_eventually_eq hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a)
  have hEv1 := ((cyl1Val L α ℝ).continuous.continuousAt).eventually
    (periodicCyl0RpowAt_eventually_eq hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1))
  filter_upwards [hPosBall.and (hEv0.and hEv1)] with f hf x
  dsimp only [cyl1RpowAt]
  split_ifs with hCond
  · exact hf.2.1 x
  · exact absurd hf hCond

theorem cyl1RpowAt_self {L α c₀ : ℝ} (hc₀ : 0 < c₀) (hα : 0 ≤ α)
    (f₀ : Cyl1 L α ℝ) (hf₀ : ∀ x : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ f₀).val x)
    (a : ℝ) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (cyl1RpowAt hc₀ hα f₀ hf₀ a f₀)).val x = ((cyl1Val L α ℝ f₀).val x) ^ a := by
  have hCond :
      (∃ c > 0, ∀ y : ↥cylinderClosure, c ≤ (cyl1Val L α ℝ f₀).val y) ∧
      (∀ y : ↥cylinderClosure,
        (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ a (cyl1Val L α ℝ f₀)).val y =
          ((cyl1Val L α ℝ f₀).val y) ^ a) ∧
      (∀ y : ↥cylinderClosure,
        (periodicCyl0RpowAt hc₀ hα (cyl1Val L α ℝ f₀) hf₀ (a - 1) (cyl1Val L α ℝ f₀)).val y =
          ((cyl1Val L α ℝ f₀).val y) ^ (a - 1)) :=
    ⟨⟨c₀, hc₀, hf₀⟩,
      fun y => periodicCyl0RpowAt_self hc₀ hα _ hf₀ a y,
      fun y => periodicCyl0RpowAt_self hc₀ hα _ hf₀ (a - 1) y⟩
  dsimp only [cyl1RpowAt]
  split_ifs with hC
  · exact periodicCyl0RpowAt_self hc₀ hα _ hf₀ a x
  · exact absurd hCond hC

end Cyl12Wrappers

section HolderAndAxialLifts

private theorem holderIncl_norm_le (L α : ℝ) (k : ℕ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v : HolderProfile L (k + 1) α) :
    ‖HolderProfile.ofContDiffSucc hL hα₀ hα₁ v.property.1‖ ≤ ((k : ℝ) + 3) * ‖v‖ := by
  have hDist : dist (HolderProfile.ofContDiffSucc hL hα₀ hα₁ v.property.1) 0 =
      (holderEDist L k α v.val 0).toReal := by
    rw [holderProfile_dist]; rfl
  rw [← dist_zero_right, hDist]
  have hBound : holderEDist L k α v.val 0 ≤ ENNReal.ofReal (((k : ℝ) + 3) * ‖v‖) := by
    refine holderEDist_le_of_jet_bounds hα₀ hα₁ v.property.1 contDiff_const (norm_nonneg v)
      fun j hj z => ?_
    change |circleJet L j v.val z - circleJet L j (0 : HolderProfile L (k + 1) α).val z| ≤ ‖v‖
    simpa only [Real.dist_eq, dist_zero_right] using
      dist_circleJet_le_dist_holderProfile (L := L) (α := α) hj v 0 z
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Inclusion `HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α`. -/
def holderInclCLM (L α : ℝ) (k : ℕ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  ({ toFun := fun v => HolderProfile.ofContDiffSucc hL hα₀ hα₁ v.property.1
     map_add' := fun _ _ => Subtype.ext rfl
     map_smul' := fun _ _ => Subtype.ext rfl } :
      HolderProfile L (k + 1) α →ₗ[ℝ] HolderProfile L k α).mkContinuous ((k : ℝ) + 3)
    (holderIncl_norm_le L α k hL hα₀ hα₁)

private theorem norm_holderInclCLM_apply_le (L α : ℝ) (k : ℕ) (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (v : HolderProfile L (k + 1) α) :
    ‖holderInclCLM L α k hL hα₀ hα₁ v‖ ≤ ((k : ℝ) + 3) * ‖v‖ :=
  holderIncl_norm_le L α k hL hα₀ hα₁ v

@[simp] theorem holderInclCLM_apply {L α : ℝ} {k : ℕ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v : HolderProfile L (k + 1) α) :
    (holderInclCLM L α k hL hα₀ hα₁ v).val = v.val := rfl

theorem holderProfile_succ_mem_littleHolder (L α : ℝ) (k : ℕ)
    (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1) (v : HolderProfile L (k + 1) α) :
    holderInclCLM L α k hL hα₀.le hα₁.le v ∈ closure (smoothHolderProfiles L k α) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  obtain ⟨J, K, hJ⟩ := S07.Lemma02HolderBridge.exists_holderBudget_of_periodic_contDiffSucc
    hL hα₀.le hα₁.le k v.property.1 (liftCircle_periodic v.val)
  have hLittle : AppA.Lemma05Statement.LittleTop J α := by
    intro ε hε
    let M : ℝ := ‖v‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := (ε / M) ^ ((1 - α)⁻¹)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hM) _
    refine ⟨δ, hδ, fun x _ y _ hxy => ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · simp; positivity
    · have hDistPos : 0 < dist x y := dist_pos.mpr hne
      have hSlope : ∀ z : ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ k (liftCircle L v.val)) z‖ ≤ ‖v‖ := fun z => by
        have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k (liftCircle L v.val)) z‖ =
            ‖iteratedFDeriv ℝ (k + 1) (liftCircle L v.val) z‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [hNorm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        have hJ := dist_circleJet_le_dist_holderProfile (L := L) (α := α) le_rfl v 0 z
        rw [Real.dist_eq, dist_zero_right] at hJ
        have hZ : circleJet L (k + 1) (0 : HolderProfile L (k + 1) α).val z = 0 :=
          circleJet_zero L (k + 1) z
        rw [hZ, sub_zero] at hJ
        exact hJ
      have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k (liftCircle L v.val)) :=
        v.property.1.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hMV : ‖J.jet k x - J.jet k y‖ ≤ ‖v‖ * dist x y := by
        simpa only [J.agree k le_rfl (mem_univ x), J.agree k le_rfl (mem_univ y),
          iteratedFDerivWithin_univ, dist_eq_norm] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => hDiffK z) (fun z _ => hSlope z) (mem_univ y) (mem_univ x)
      have hOneSub : 0 < 1 - α := sub_pos.mpr hα₁
      have hPowSplit : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
        rw [← Real.rpow_add hDistPos]; ring_nf; rw [Real.rpow_one]
      have hPowSmall : dist x y ^ (1 - α) ≤ δ ^ (1 - α) :=
        Real.rpow_le_rpow dist_nonneg hxy.le hOneSub.le
      have hDeltaPow : M * δ ^ (1 - α) = ε := by
        dsimp only [δ]
        rw [← Real.rpow_mul (div_pos hε hM).le, inv_mul_cancel₀ hOneSub.ne', Real.rpow_one]
        field_simp [hM.ne']
      calc
        ‖J.jet k x - J.jet k y‖ ≤ ‖v‖ * dist x y := hMV
        _ ≤ M * dist x y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ = M * (dist x y ^ (1 - α) * dist x y ^ α) := by conv_lhs => rw [hPowSplit]
        _ = (M * dist x y ^ (1 - α)) * dist x y ^ α := by ring
        _ ≤ (M * δ ^ (1 - α)) * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowSmall hM.le)
            (Real.rpow_nonneg dist_nonneg _)
        _ = ε * dist x y ^ α := by rw [hDeltaPow]
  have hMem := AppA.Lemma05LittleHolderBridge.littleHolder_of_littleTop hα₀ hα₁ J hJ hLittle
  have hEq : AppA.Lemma05LittleHolderBridge.holderProfileOfClosedPatchJets hα₀.le J hJ =
      holderInclCLM L α k hL hα₀.le hα₁.le v :=
    Subtype.ext rfl
  rwa [← hEq]

/-- Continuous inclusion of `HolderProfile L (k + 1) α` into `LittleHolder L k α`. -/
def holderInclLittleCLM (L α : ℝ) (k : ℕ)
    (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1) :
    HolderProfile L (k + 1) α →L[ℝ] LittleHolder L k α where
  toFun v := ⟨holderInclCLM L α k hL hα₀.le hα₁.le v,
    holderProfile_succ_mem_littleHolder L α k hL hα₀ hα₁ v⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  cont := ((holderInclCLM L α k hL hα₀.le hα₁.le).continuous).subtype_mk _

@[simp] theorem holderInclLittleCLM_apply {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1) (v : HolderProfile L (k + 1) α) (z : AddCircle L) :
    holderInclLittleCLM L α k hL hα₀ hα₁ v z = v.val z := rfl

/-- Ambient inclusion `LittleHolder L k α →L[ℝ] HolderProfile L k α`. -/
def littleHolderSubtypeL (L α : ℝ) (k : ℕ) :
    LittleHolder L k α →L[ℝ] HolderProfile L k α where
  toFun f := f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

@[simp] theorem littleHolderSubtypeL_apply {L α : ℝ} {k : ℕ}
    (f : LittleHolder L k α) : littleHolderSubtypeL L α k f = f.val := rfl

/-- Axial projection `(x₀, x₁, x₂) ↦ x₂` as a continuous linear map. -/
def axialProjCLM : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2

@[simp] theorem axialProjCLM_apply (x : Cartesian) : axialProjCLM x = x 2 := rfl

private theorem norm_axialProjCLM_le_one : ‖axialProjCLM‖ ≤ 1 :=
  axialProjCLM.opNorm_le_bound zero_le_one fun x => by
    simpa only [axialProjCLM_apply, Real.norm_eq_abs, one_mul] using
      PiLp.norm_apply_le (p := 2) x 2

private theorem dist_addCircle_le_abs {L : ℝ} (z₁ z₂ : ℝ) :
    dist (z₁ : AddCircle L) (z₂ : AddCircle L) ≤ |z₁ - z₂| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := z₁ - z₂))

private theorem nearest_lift_distance_eq (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) =
      |x - (y + round (L⁻¹ * (x - y)) • L)| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, zsmul_eq_mul,
    sub_add_eq_sub_sub]

private theorem circleJet_sub_le_holderProfile_norm {L α : ℝ} {k : ℕ}
    (f : HolderProfile L k α) (x y : ℝ) :
    |circleJet L k f.val x - circleJet L k f.val y| ≤
      ‖f‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  rcases eq_or_ne (x : AddCircle L) (y : AddCircle L) with hEq | hxy
  · have hLift : circleJet L k f.val x = circleJet L k f.val y := by
      have hD : dist (x : AddCircle L) (y : AddCircle L) = 0 := dist_eq_zero.mpr hEq
      rw [nearest_lift_distance_eq] at hD
      have hShift : x = y + round (L⁻¹ * (x - y)) • L := sub_eq_zero.mp (abs_eq_zero.mp hD)
      rw [hShift]
      exact (circleJet_periodic L k f.val).zsmul (round (L⁻¹ * (x - y))) y
    rw [hLift, sub_self, abs_zero]
    exact mul_nonneg (norm_nonneg f) (Real.rpow_nonneg dist_nonneg _)
  · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
    have hp : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd α
    have hLe : edist (circleJet L k f.val x - circleJet L k f.val y) 0 /
        ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
          holderEDist L k α f.val 0 := by
      refine le_trans ?_ (le_add_self : holderIncrementEDist L k α f.val 0 ≤ _)
      unfold holderIncrementEDist
      refine le_iSup₂_of_le x y ?_
      rw [ite_eq_right hxy]
      change edist (circleJet L k f.val x - circleJet L k f.val y) 0 /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
        edist (circleJet L k f.val x - circleJet L k f.val y)
            (circleJet L k (0 : HolderProfile L k α).val x -
              circleJet L k (0 : HolderProfile L k α).val y) /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α)
      have hz0 : circleJet L k (0 : HolderProfile L k α).val x -
          circleJet L k (0 : HolderProfile L k α).val y = 0 := by
        change circleJet L k 0 x - circleJet L k 0 y = 0
        simp [circleJet_zero]
      rw [hz0]
    have hReal : (edist (circleJet L k f.val x - circleJet L k f.val y) 0 /
        ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α)).toReal ≤ ‖f‖ :=
      ENNReal.toReal_mono f.property.2 hLe
    rw [edist_dist, Real.dist_eq, sub_zero, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hp.le] at hReal
    exact (div_le_iff₀ hp).mp hReal

private theorem axialCyl0_sup {L α : ℝ} (f : HolderProfile L 0 α) (x : ↥cylinderClosure) :
    ‖liftCircle L f.val (x.1 2)‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs]
  have hJ := dist_circleJet_le_dist_holderProfile (L := L) (α := α) le_rfl f 0 (x.1 2)
  have hZ : circleJet L 0 (0 : HolderProfile L 0 α).val (x.1 2) = 0 := circleJet_zero L 0 _
  rw [Real.dist_eq, dist_zero_right, hZ, sub_zero] at hJ
  exact hJ

private theorem axialCyl0_inc {L α : ℝ} (hα₀ : 0 ≤ α) (f : HolderProfile L 0 α)
    (x y : ↥cylinderClosure) :
    ‖liftCircle L f.val (x.1 2) - liftCircle L f.val (y.1 2)‖ ≤ ‖f‖ * dist x.1 y.1 ^ α := by
  have hInc : |liftCircle L f.val (x.1 2) - liftCircle L f.val (y.1 2)| ≤
      ‖f‖ * dist (x.1 2 : AddCircle L) (y.1 2 : AddCircle L) ^ α := by
    simpa only [circleJet, iteratedDeriv_zero] using
      circleJet_sub_le_holderProfile_norm f (x.1 2) (y.1 2)
  have hDist : dist (x.1 2 : AddCircle L) (y.1 2 : AddCircle L) ≤ dist x.1 y.1 := by
    refine (dist_addCircle_le_abs (x.1 2) (y.1 2)).trans ?_
    simpa only [Real.norm_eq_abs, dist_eq_norm, PiLp.sub_apply] using
      PiLp.norm_apply_le (p := 2) (x.1 - y.1) 2
  rw [Real.norm_eq_abs]
  exact hInc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hDist hα₀) (norm_nonneg f))

private noncomputable def axialCyl0Fun (L α : ℝ) (hα₀ : 0 ≤ α)
    (f : HolderProfile L 0 α) : PeriodicCyl0 L α ℝ :=
  ⟨CylinderHolder.ofBounds
    (f := fun x : ↥cylinderClosure => liftCircle L f.val (x.1 2))
    (f.property.1.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val))
    ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f) (axialCyl0_sup f) (axialCyl0_inc hα₀ f), fun x => by
    simp only [CylinderHolder.ofBounds_apply, axialPeriodShift_apply]
    exact liftCircle_periodic f.val (x.1 2)⟩

/-- Embed `HolderProfile L 0 α` as an axially-dependent field in `PeriodicCyl0 L α ℝ`. -/
def axialCyl0CLM (L α : ℝ) (hα₀ : 0 ≤ α) :
    HolderProfile L 0 α →L[ℝ] PeriodicCyl0 L α ℝ :=
  ({ toFun := axialCyl0Fun L α hα₀
     map_add' := fun f g => by
       ext x
       change liftCircle L (f + g).val (x.1 2) =
         liftCircle L f.val (x.1 2) + liftCircle L g.val (x.1 2)
       rfl
     map_smul' := fun r f => by
       ext x
       change liftCircle L (r • f).val (x.1 2) = r * liftCircle L f.val (x.1 2)
       rfl } : HolderProfile L 0 α →ₗ[ℝ] PeriodicCyl0 L α ℝ).mkContinuous 2 fun f => by
    rw [two_mul]
    exact CylinderHolder.norm_ofBounds_le _ ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
      (axialCyl0_sup f) (axialCyl0_inc hα₀ f)

@[simp] theorem axialCyl0CLM_apply {L α : ℝ} (hα₀ : 0 ≤ α) (f : HolderProfile L 0 α)
    (x : ↥cylinderClosure) :
    (axialCyl0CLM L α hα₀ f).val x = liftCircle L f.val (x.1 2) := by
  rfl

/-- Embed `LittleHolder L 0 α` as an axially-dependent field in `PeriodicCyl0 L α ℝ`. -/
def littleAxialCyl0CLM (L α : ℝ) (hα₀ : 0 ≤ α) :
    LittleHolder L 0 α →L[ℝ] PeriodicCyl0 L α ℝ :=
  (axialCyl0CLM L α hα₀).comp (littleHolderSubtypeL L α 0)

@[simp] theorem littleAxialCyl0CLM_apply {L α : ℝ} (hα₀ : 0 ≤ α) (f : LittleHolder L 0 α)
    (x : ↥cylinderClosure) :
    (littleAxialCyl0CLM L α hα₀ f).val x = liftCircle L f (x.1 2) := by
  rfl

private def axialDualCLM : ℝ →L[ℝ] (Cartesian →L[ℝ] ℝ) :=
  (ContinuousLinearMap.smulRightL ℝ Cartesian ℝ) axialProjCLM

@[simp] theorem axialDualCLM_apply (r : ℝ) (w : Cartesian) :
    axialDualCLM r w = r * w 2 := by
  simp [axialDualCLM, mul_comm]

private def axialDual2CLM : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.smulRightL ℝ Cartesian (Cartesian →L[ℝ] ℝ)) axialProjCLM).comp
    axialDualCLM

@[simp] theorem axialDual2CLM_apply (r : ℝ) (v w : Cartesian) :
    axialDual2CLM r v w = (r * v 2) * w 2 := by
  simp [axialDual2CLM]
  ring

private noncomputable def periodicCyl0CompBoundFun (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ e : E, ‖T e‖ ≤ C * ‖e‖)
    (u : PeriodicCyl0 L α E) : CylinderHolder α F :=
  CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => T (u.val x))
    (T.continuous.comp u.val.continuous_toFun)
    (C * ‖u.val‖) (C * ‖u.val‖) (by positivity) (by positivity)
    (fun x => (hT _).trans
      (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC))
    (fun x y => by
      rw [← map_sub]
      exact ((hT _).trans
        (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) hC)).trans_eq
        (by ring))

private theorem norm_periodicCyl0CompBoundFun_le (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ e : E, ‖T e‖ ≤ C * ‖e‖)
    (u : PeriodicCyl0 L α E) :
    ‖periodicCyl0CompBoundFun L α T C hC hT u‖ ≤ (2 * C) * ‖u‖ := by
  have hB := CylinderHolder.norm_ofBounds_le
    (f := fun x : ↥cylinderClosure => T (u.val x))
    (T.continuous.comp u.val.continuous_toFun)
    (C * ‖u.val‖) (C * ‖u.val‖) (by positivity) (by positivity)
    (fun x => (hT _).trans
      (mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) hC))
    (fun x y => by
      rw [← map_sub]
      exact ((hT _).trans
        (mul_le_mul_of_nonneg_left (u.val.norm_sub_le_holder x y) hC)).trans_eq
        (by ring))
  exact hB.trans_eq (by change C * ‖u.val‖ + C * ‖u.val‖ = 2 * C * ‖u.val‖; ring)

private def periodicCyl0CompBoundCLM (L α : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ e : E, ‖T e‖ ≤ C * ‖e‖) :
    PeriodicCyl0 L α E →L[ℝ] PeriodicCyl0 L α F :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨periodicCyl0CompBoundFun L α T C hC hT u, fun x => by
        simp only [periodicCyl0CompBoundFun, CylinderHolder.ofBounds_apply]
        exact congrArg T (u.property x)⟩
      map_add' := fun u v => by
        ext x
        change T ((u + v).val x) = T (u.val x) + T (v.val x)
        rw [← map_add]; rfl
      map_smul' := fun r u => by
        ext x
        change T ((r • u).val x) = r • T (u.val x)
        rw [← map_smul]; rfl }
    (2 * C) (fun u => norm_periodicCyl0CompBoundFun_le L α T C hC hT u)

@[simp] private theorem periodicCyl0CompBoundCLM_apply {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ e : E, ‖T e‖ ≤ C * ‖e‖)
    (u : PeriodicCyl0 L α E) (x : ↥cylinderClosure) :
    (periodicCyl0CompBoundCLM L α T C hC hT u).val x = T (u.val x) := rfl

private theorem norm_periodicCyl0CompBoundCLM_apply_le {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ e : E, ‖T e‖ ≤ C * ‖e‖)
    (u : PeriodicCyl0 L α E) :
    ‖periodicCyl0CompBoundCLM L α T C hC hT u‖ ≤ (2 * C) * ‖u‖ :=
  norm_periodicCyl0CompBoundFun_le L α T C hC hT u

private theorem norm_periodicCyl0CompCLM_apply_le {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (u : PeriodicCyl0 L α E) :
    ‖periodicCyl0CompCLM L α T u‖ ≤ (2 * ‖T‖) * ‖u‖ :=
  (periodicCyl0CompCLM L α T).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right ((periodicCyl0CompCLM L α T).opNorm_le_bound
      (by positivity) fun v =>
        norm_periodicCyl0CompBoundFun_le L α T ‖T‖ (norm_nonneg T) T.le_opNorm v) (norm_nonneg u))

private theorem norm_axialDualCLM_le : ‖axialDualCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
      rw [axialDualCLM_apply, Real.norm_eq_abs, abs_mul, one_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) w 2) (abs_nonneg r)

private theorem norm_axialDual2CLM_apply_le (r : ℝ) : ‖axialDual2CLM r‖ ≤ 1 * ‖r‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
      rw [axialDual2CLM_apply, Real.norm_eq_abs, abs_mul, abs_mul, one_mul]
      have hv : |v 2| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 2
      have hw : |w 2| ≤ ‖w‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) w 2
      calc
        |r| * |v 2| * |w 2| ≤ |r| * ‖v‖ * |w 2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (abs_nonneg _)
        _ ≤ |r| * ‖v‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        _ = ‖r‖ * ‖v‖ * ‖w‖ := by rw [Real.norm_eq_abs]

private theorem norm_axialCyl0CLM_apply_le {L α : ℝ} (hα₀ : 0 ≤ α) (f : HolderProfile L 0 α) :
    ‖axialCyl0CLM L α hα₀ f‖ ≤ 2 * ‖f‖ :=
  (axialCyl0CLM L α hα₀).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right ((axialCyl0CLM L α hα₀).opNorm_le_bound (by norm_num) fun g => by
      change ‖axialCyl0Fun L α hα₀ g‖ ≤ 2 * ‖g‖
      rw [two_mul]
      exact CylinderHolder.norm_ofBounds_le _ ‖g‖ ‖g‖ (norm_nonneg g) (norm_nonneg g)
        (axialCyl0_sup g) (axialCyl0_inc hα₀ g)) (norm_nonneg f))

/-- Embed `LittleHolder L 1 α` into `Cyl1 L α ℝ` as `x ↦ f (x 2)`. -/
def axialCyl1CLM (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LittleHolder L 1 α →L[ℝ] Cyl1 L α ℝ :=
  ({ toFun := fun f => by
      let v0 := littleAxialCyl0CLM L α hα₀
        (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f)
      let d0 := periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
        (littleAxialCyl0CLM L α hα₀ (S07.Prop01AxialDerivative.axialDerivative f))
      refine ⟨⟨(v0, d0), fun x hx => ?_⟩⟩
      have hDif : HasDerivAt (liftCircle L f)
          (liftCircle L (S07.Prop01AxialDerivative.axialDerivative f) (x 2)) (x 2) := by
        rw [S07.Prop01AxialDerivative.liftCircle_axialDerivative]
        exact (f.val.property.1.differentiable (by norm_num) (x 2)).hasDerivAt
      have hComp := hDif.comp_hasFDerivAt x (axialProjCLM.hasFDerivAt)
      have hEq : (fun y : Cartesian => liftCircle L f (y 2)) =ᶠ[𝓝 x] v0.val.toCartesian := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        rw [CylinderHolder.toCartesian_apply_mem _ hyCl, littleAxialCyl0CLM_apply]
        rfl
      refine (hComp.congr_of_eventuallyEq hEq.symm).congr_fderiv ?_
      ext w
      symm
      change d0.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ w =
        (liftCircle L (S07.Prop01AxialDerivative.axialDerivative f) (x 2) • axialProjCLM) w
      simp only [d0, periodicCyl0CompCLM_apply, littleAxialCyl0CLM_apply, axialDualCLM_apply,
        smul_apply, smul_eq_mul, axialProjCLM_apply]
     map_add' := fun f g => SubspaceWrap.ext <| Subtype.ext <| Prod.ext
       (by ext x; rfl) (by
         ext x w
         change (periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
             (littleAxialCyl0CLM L α hα₀
               (S07.Prop01AxialDerivative.axialDerivative (f + g)))).val x w =
           (periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
             (littleAxialCyl0CLM L α hα₀
               (S07.Prop01AxialDerivative.axialDerivative f)) +
           periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
             (littleAxialCyl0CLM L α hα₀
               (S07.Prop01AxialDerivative.axialDerivative g))).val x w
         rw [map_add, map_add, map_add])
     map_smul' := fun r f => SubspaceWrap.ext <| Subtype.ext <| Prod.ext
       (by ext x; rfl) (by
         ext x w
         change (periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
             (littleAxialCyl0CLM L α hα₀
               (S07.Prop01AxialDerivative.axialDerivative (r • f)))).val x w =
           (r • periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
             (littleAxialCyl0CLM L α hα₀
               (S07.Prop01AxialDerivative.axialDerivative f))).val x w
         rw [map_smul, map_smul, map_smul]) } :
      LittleHolder L 1 α →ₗ[ℝ] Cyl1 L α ℝ).mkContinuous 6 fun f => by
      have hLow : ‖S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f‖ ≤ 3 * ‖f‖ := by
        have hEq : (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f).val =
            holderInclCLM L α 0 hL hα₀ hα₁ f.val := Subtype.ext rfl
        change ‖(S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f).val‖ ≤ 3 * ‖f.val‖
        rw [hEq]
        simpa using norm_holderInclCLM_apply_le L α 0 hL hα₀ hα₁ f.val
      have hV0 : ‖littleAxialCyl0CLM L α hα₀
          (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f)‖ ≤ 6 * ‖f‖ := by
        calc
          _ ≤ 2 * ‖S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f‖ :=
            norm_axialCyl0CLM_apply_le hα₀ _
          _ ≤ 2 * (3 * ‖f‖) := mul_le_mul_of_nonneg_left hLow (by norm_num)
          _ = 6 * ‖f‖ := by ring
      have hD0 : ‖periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
          (littleAxialCyl0CLM L α hα₀ (S07.Prop01AxialDerivative.axialDerivative f))‖ ≤ 6 * ‖f‖ := by
        calc
          _ ≤ (2 * ‖axialDualCLM‖) *
              ‖littleAxialCyl0CLM L α hα₀ (S07.Prop01AxialDerivative.axialDerivative f)‖ :=
            norm_periodicCyl0CompCLM_apply_le _ _
          _ ≤ (2 * 1) * (2 * ‖S07.Prop01AxialDerivative.axialDerivative f‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left norm_axialDualCLM_le (by norm_num))
              (norm_axialCyl0CLM_apply_le hα₀ _) (norm_nonneg _) (by norm_num)
          _ ≤ (2 * 1) * (2 * ‖f‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (S07.Prop01AxialDerivative.norm_axialDerivative_apply_le f) (by norm_num)) (by norm_num)
          _ ≤ 6 * ‖f‖ := by linarith [norm_nonneg f]
      exact max_le hV0 hD0

@[simp] theorem axialCyl1CLM_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 1 α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (axialCyl1CLM L α hL hα₀ hα₁ f)).val x = liftCircle L f (x.1 2) := by
  rfl

@[simp] theorem axialCyl1CLM_deriv_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 1 α) (x : ↥cylinderClosure) (w : Cartesian) :
    (cyl1Deriv L α ℝ (axialCyl1CLM L α hL hα₀ hα₁ f)).val x w =
      liftCircle L (S07.Prop01AxialDerivative.axialDerivative f) (x.1 2) * w 2 := by
  change (periodicCyl0CompCLM L α (E := ℝ) (F := Cartesian →L[ℝ] ℝ) axialDualCLM
    (littleAxialCyl0CLM L α hα₀ (S07.Prop01AxialDerivative.axialDerivative f))).val x w = _
  simp only [periodicCyl0CompCLM_apply, littleAxialCyl0CLM_apply, axialDualCLM_apply]

private theorem norm_axialCyl1CLM_apply_le {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 1 α) :
    ‖axialCyl1CLM L α hL hα₀ hα₁ f‖ ≤ 6 * ‖f‖ :=
  (axialCyl1CLM L α hL hα₀ hα₁).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right ((axialCyl1CLM L α hL hα₀ hα₁).opNorm_le_bound
      (by norm_num) fun g => by
        refine max_le ?_ ?_
        · refine (norm_axialCyl0CLM_apply_le hα₀ _).trans ?_
          have hLow : ‖S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ g‖ ≤ 3 * ‖g‖ := by
            have hEq : (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ g).val =
                holderInclCLM L α 0 hL hα₀ hα₁ g.val := Subtype.ext rfl
            change ‖(S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ g).val‖ ≤ 3 * ‖g.val‖
            rw [hEq]
            simpa using norm_holderInclCLM_apply_le L α 0 hL hα₀ hα₁ g.val
          exact (mul_le_mul_of_nonneg_left hLow (by norm_num)).trans_eq (by ring)
        · calc
            _ ≤ (2 * ‖axialDualCLM‖) *
                ‖littleAxialCyl0CLM L α hα₀ (S07.Prop01AxialDerivative.axialDerivative g)‖ :=
              norm_periodicCyl0CompCLM_apply_le _ _
            _ ≤ (2 * 1) * (2 * ‖S07.Prop01AxialDerivative.axialDerivative g‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left norm_axialDualCLM_le (by norm_num))
                (norm_axialCyl0CLM_apply_le hα₀ _) (norm_nonneg _) (by norm_num)
            _ ≤ (2 * 1) * (2 * ‖g‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (S07.Prop01AxialDerivative.norm_axialDerivative_apply_le g) (by norm_num)) (by norm_num)
            _ ≤ 6 * ‖g‖ := by linarith [norm_nonneg g]) (norm_nonneg f))

private noncomputable def axialCyl2C1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 2 α) : Cyl1 L α ℝ :=
  axialCyl1CLM L α hL hα₀ hα₁ (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f)

private theorem norm_axialCyl2C1_le (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 2 α) : ‖axialCyl2C1 L α hL hα₀ hα₁ f‖ ≤ 24 * ‖f‖ := by
  have hLow : ‖S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f‖ ≤ 4 * ‖f‖ := by
    have hEq : (S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f).val =
        holderInclCLM L α 1 hL hα₀ hα₁ f.val := Subtype.ext rfl
    change ‖(S07.Prop01AxialDerivative.lowerAxialOrder hL hα₀ hα₁ f).val‖ ≤ 4 * ‖f.val‖
    rw [hEq]
    exact (norm_holderInclCLM_apply_le L α 1 hL hα₀ hα₁ f.val).trans_eq (by norm_num)
  exact (norm_axialCyl1CLM_apply_le hL hα₀ hα₁ _).trans
    ((mul_le_mul_of_nonneg_left hLow (by norm_num)).trans_eq (by ring))

private noncomputable def axialDual2Holder {L α : ℝ} (u : PeriodicCyl0 L α ℝ) :
    CylinderHolder α (Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :=
  CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => axialDual2CLM (u.val x))
    (axialDual2CLM.continuous.comp u.val.continuous_toFun)
    ‖u.val‖ ‖u.val‖ (norm_nonneg _) (norm_nonneg _)
    (fun x => (norm_axialDual2CLM_apply_le _).trans
      (by simpa only [one_mul] using u.val.norm_apply_le x))
    (fun x y => by
      rw [← map_sub axialDual2CLM]
      exact (norm_axialDual2CLM_apply_le _).trans
        (by simpa only [one_mul] using u.val.norm_sub_le_holder x y))

private theorem norm_axialDual2Holder_le {L α : ℝ} (u : PeriodicCyl0 L α ℝ) :
    ‖axialDual2Holder u‖ ≤ 2 * ‖u‖ :=
  (CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _).trans_eq (two_mul ‖u.val‖).symm

private noncomputable def axialCyl2D2 (L α : ℝ) (hα₀ : 0 ≤ α) (f : LittleHolder L 2 α) :
    PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :=
  let u := littleAxialCyl0CLM L α hα₀
    (S07.Prop01AxialDerivative.axialDerivative (S07.Prop01AxialDerivative.axialDerivative f))
  ⟨axialDual2Holder u, fun x => by
    simp only [axialDual2Holder, CylinderHolder.ofBounds_apply]
    exact congrArg axialDual2CLM (u.property x)⟩

private theorem norm_axialCyl2D2_le (L α : ℝ) (hα₀ : 0 ≤ α) (f : LittleHolder L 2 α) :
    ‖axialCyl2D2 L α hα₀ f‖ ≤ 24 * ‖f‖ := by
  let f'' := S07.Prop01AxialDerivative.axialDerivative
    (S07.Prop01AxialDerivative.axialDerivative f)
  let u := littleAxialCyl0CLM L α hα₀ f''
  have h1 : ‖axialCyl2D2 L α hα₀ f‖ ≤ 2 * ‖u‖ := norm_axialDual2Holder_le u
  calc
    ‖axialCyl2D2 L α hα₀ f‖ ≤ 2 * ‖u‖ := h1
    _ ≤ 2 * (2 * ‖f''‖) :=
      mul_le_mul_of_nonneg_left (norm_axialCyl0CLM_apply_le hα₀ _) (by norm_num)
    _ ≤ 2 * (2 * ‖S07.Prop01AxialDerivative.axialDerivative f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (S07.Prop01AxialDerivative.norm_axialDerivative_apply_le _) (by norm_num)) (by norm_num)
    _ ≤ 2 * (2 * ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (S07.Prop01AxialDerivative.norm_axialDerivative_apply_le f) (by norm_num)) (by norm_num)
    _ ≤ 24 * ‖f‖ := by linarith [norm_nonneg f]

private theorem axialCyl2_mem (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 2 α) :
    (axialCyl2C1 L α hL hα₀ hα₁ f, axialCyl2D2 L α hα₀ f) ∈ cyl2Submodule L α ℝ := by
  intro x hx
  let c1 := axialCyl2C1 L α hL hα₀ hα₁ f
  let f' := S07.Prop01AxialDerivative.axialDerivative f
  let f'' := S07.Prop01AxialDerivative.axialDerivative f'
  let d2 := axialCyl2D2 L α hα₀ f
  have hDif' : HasDerivAt (liftCircle L f') (liftCircle L f'' (x 2)) (x 2) := by
    simpa only [← S07.Prop01AxialDerivative.liftCircle_axialDerivative] using
      (f'.val.property.1.differentiable (by norm_num) (x 2)).hasDerivAt
  have hInner := hDif'.comp_hasFDerivAt x axialProjCLM.hasFDerivAt
  have hDualDif := axialDualCLM.hasFDerivAt.comp x hInner
  have hEq : (fun y : Cartesian => axialDualCLM (liftCircle L f' (y 2))) =ᶠ[𝓝 x]
      (cyl1Deriv L α ℝ c1).val.toCartesian := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyCl]
    ext w
    simp only [c1, axialCyl2C1, axialCyl1CLM_deriv_apply, axialDualCLM_apply]
    rfl
  refine (hDualDif.congr_of_eventuallyEq hEq.symm).congr_fderiv ?_
  ext v w
  symm
  change d2.val ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ v w =
    axialDualCLM ((liftCircle L f'' (x 2) • axialProjCLM) v) w
  simp only [d2, axialCyl2D2, axialDual2Holder, CylinderHolder.ofBounds_apply, littleAxialCyl0CLM_apply,
    axialDual2CLM_apply, axialDualCLM_apply, smul_apply, smul_eq_mul, axialProjCLM_apply]
  rfl

/-- Embed `LittleHolder L 2 α` into `Cyl2 L α ℝ` as `x ↦ f (x 2)`. -/
def axialCyl2CLM (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LittleHolder L 2 α →L[ℝ] Cyl2 L α ℝ :=
  ({ toFun := fun f =>
      ⟨⟨(axialCyl2C1 L α hL hα₀ hα₁ f, axialCyl2D2 L α hα₀ f),
        axialCyl2_mem L α hL hα₀ hα₁ f⟩⟩
     map_add' := fun f g => SubspaceWrap.ext <| Subtype.ext <| Prod.ext
       (by
         change axialCyl2C1 L α hL hα₀ hα₁ (f + g) =
           axialCyl2C1 L α hL hα₀ hα₁ f + axialCyl2C1 L α hL hα₀ hα₁ g
         unfold axialCyl2C1
         rw [map_add, map_add])
       (by
         change axialCyl2D2 L α hα₀ (f + g) = axialCyl2D2 L α hα₀ f + axialCyl2D2 L α hα₀ g
         ext x v w
         change (axialCyl2D2 L α hα₀ (f + g)).val x v w =
           (axialCyl2D2 L α hα₀ f).val x v w + (axialCyl2D2 L α hα₀ g).val x v w
         simp only [axialCyl2D2, axialDual2Holder, CylinderHolder.ofBounds_apply, littleAxialCyl0CLM_apply,
           axialDual2CLM_apply, map_add]
         change liftCircle L (S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative f) +
           S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative g)) (x.1 2) * v 2 * w 2 =
           liftCircle L (S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) * v 2 * w 2 +
           liftCircle L (S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative g)) (x.1 2) * v 2 * w 2
         rw [show liftCircle L (S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative f) +
             S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative g)) (x.1 2) =
             liftCircle L (S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) +
             liftCircle L (S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative g)) (x.1 2) from rfl]
         ring)
     map_smul' := fun r f => SubspaceWrap.ext <| Subtype.ext <| Prod.ext
       (by
         change axialCyl2C1 L α hL hα₀ hα₁ (r • f) = r • axialCyl2C1 L α hL hα₀ hα₁ f
         unfold axialCyl2C1
         rw [map_smul, map_smul])
       (by
         change axialCyl2D2 L α hα₀ (r • f) = r • axialCyl2D2 L α hα₀ f
         ext x v w
         change (axialCyl2D2 L α hα₀ (r • f)).val x v w =
           r * (axialCyl2D2 L α hα₀ f).val x v w
         simp only [axialCyl2D2, axialDual2Holder, CylinderHolder.ofBounds_apply, littleAxialCyl0CLM_apply,
           axialDual2CLM_apply, map_smul]
         change liftCircle L (r • S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) * v 2 * w 2 =
           r * (liftCircle L (S07.Prop01AxialDerivative.axialDerivative
             (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) * v 2 * w 2)
         rw [show liftCircle L (r • S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) =
             r * liftCircle L (S07.Prop01AxialDerivative.axialDerivative
               (S07.Prop01AxialDerivative.axialDerivative f)) (x.1 2) from rfl]
         ring) } :
      LittleHolder L 2 α →ₗ[ℝ] Cyl2 L α ℝ).mkContinuous 24 fun f => by
      change max ‖axialCyl2C1 L α hL hα₀ hα₁ f‖ ‖axialCyl2D2 L α hα₀ f‖ ≤ 24 * ‖f‖
      exact max_le (norm_axialCyl2C1_le L α hL hα₀ hα₁ f) (norm_axialCyl2D2_le L α hα₀ f)

@[simp] theorem axialCyl2CLM_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L 2 α) (x : ↥cylinderClosure) :
    (cyl2Val L α ℝ (axialCyl2CLM L α hL hα₀ hα₁ f)).val x = liftCircle L f (x.1 2) := by
  rfl

private def cylAxisVec : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem norm_cylAxisVec : ‖cylAxisVec‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [cylAxisVec]

def meridianPointOfCircle (r z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![r, 0, z]

private theorem meridianPointOfCircle_mem_tube {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    meridianPointOfCircle r z ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ < 1
  have hSq : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ ^ 2 = r ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hAbs : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
  linarith

theorem meridianPointOfCircle_mem_closure {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    meridianPointOfCircle r z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  change ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ ≤ 1
  have hSq : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ ^ 2 = r ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hAbs : ‖(WithLp.toLp 2 ![r, (0 : ℝ)] : Transverse)‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
  linarith

private theorem hasDerivAt_meridianPointOfCircle (r z : ℝ) :
    HasDerivAt (meridianPointOfCircle r) cylAxisVec z := by
  have hEq : meridianPointOfCircle r = fun s => meridianPointOfCircle r 0 + s • cylAxisVec := by
    funext s
    ext i; fin_cases i <;> simp [meridianPointOfCircle, cylAxisVec]
  rw [hEq]
  simpa using ((hasDerivAt_id z).smul_const cylAxisVec).const_add (meridianPointOfCircle r 0)

private theorem norm_meridianPoint_sub (z₁ z₂ : ℝ) :
    ‖meridianPointOfCircle 1 z₁ - meridianPointOfCircle 1 z₂‖ = |z₁ - z₂| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  simp [meridianPointOfCircle, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem hasDerivAt_cyl1_meridian {L α : ℝ} (hα₀ : 0 < α) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Cyl1 L α F) (z : ℝ) :
    HasDerivAt
      (fun s => (cyl1Val L α F u).val ⟨meridianPointOfCircle 1 s,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩)
      ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) z := by
  have hBound : ∀ t : ℝ,
      ‖(cyl1Val L α F u).val ⟨meridianPointOfCircle 1 t,
          meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ -
        (cyl1Val L α F u).val ⟨meridianPointOfCircle 1 z,
          meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ -
        (t - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle 1 z,
          meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec)‖ ≤
        |t - z| * (‖cyl1Deriv L α F u‖ * |t - z| ^ α) := by
    intro t
    have hSub : ∀ r (hr : r ∈ Ioo (0 : ℝ) 1),
        ‖(cyl1Val L α F u).val ⟨meridianPointOfCircle r t,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ -
          (cyl1Val L α F u).val ⟨meridianPointOfCircle r z,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ -
          (t - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec)‖ ≤
          (‖cyl1Deriv L α F u‖ * |t - z| ^ α) * |t - z| := fun r hr => by
      let gr : ℝ → F := fun s =>
        (cyl1Val L α F u).val.toCartesian (meridianPointOfCircle r s) -
          (s - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec)
      have hDeriv_gr : ∀ s : ℝ, HasDerivAt gr
          ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r s,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec -
            (cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec) s := fun s => by
        have hTube : meridianPointOfCircle r s ∈ cylinderTube :=
          meridianPointOfCircle_mem_tube hr.1.le hr.2
        have h1 := ((u.toSub.property _ hTube).comp_hasDerivAt s
          (hasDerivAt_meridianPointOfCircle r s))
        have h2 := ((hasDerivAt_id s).sub_const z).smul_const
          ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec)
        have hSub1 : HasDerivAt
            (fun s => (cyl1Val L α F u).val.toCartesian (meridianPointOfCircle r s))
            ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r s,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec) s := h1
        have hSub2 : HasDerivAt
            (fun s => (s - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec))
            ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec) s := by
          simpa only [id_eq, one_smul] using h2
        exact hSub1.sub hSub2
      have hSlope : ∀ s ∈ segment ℝ z t,
          ‖deriv gr s‖ ≤ ‖cyl1Deriv L α F u‖ * |t - z| ^ α := fun s hs => by
        rw [(hDeriv_gr s).deriv]
        have hOp := ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r s,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ -
          (cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
            meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩).le_opNorm cylAxisVec
        rw [norm_cylAxisVec, mul_one] at hOp
        have hHol := (cyl1Deriv L α F u).val.norm_sub_le_holder
          ⟨meridianPointOfCircle r s, meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩
          ⟨meridianPointOfCircle r z, meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩
        have hDistPt : dist (meridianPointOfCircle r s) (meridianPointOfCircle r z) ≤ |t - z| := by
          have hNorm : ‖meridianPointOfCircle r s - meridianPointOfCircle r z‖ = |s - z| := by
            apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
            rw [sq_abs]
            simp [meridianPointOfCircle, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          rw [dist_eq_norm, hNorm]
          rcases (segment_eq_image ℝ z t ▸ hs) with ⟨θ, hθ, hEq⟩
          have : s - z = θ * (t - z) := by rw [← hEq]; ring
          rw [this, abs_mul, abs_of_nonneg hθ.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
        exact hOp.trans (hHol.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hDistPt hα₀.le) (norm_nonneg _)))
      have hMV := (convex_segment z t).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hDeriv_gr s).differentiableAt) hSlope
        (left_mem_segment ℝ z t) (right_mem_segment ℝ z t)
      have hEq1 : gr t - gr z =
          (cyl1Val L α F u).val ⟨meridianPointOfCircle r t,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ -
            (cyl1Val L α F u).val ⟨meridianPointOfCircle r z,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ -
            (t - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle r z,
              meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩ cylAxisVec) := by
        simp only [gr, sub_self, zero_smul, sub_zero,
          CylinderHolder.toCartesian_apply_mem _
            (meridianPointOfCircle_mem_closure hr.1.le hr.2.le)]
        abel
      simpa only [hEq1, Real.norm_eq_abs] using hMV
    have hTendPt (s : ℝ) :
        Tendsto (fun r : ℝ => meridianPointOfCircle r s) (𝓝[<] (1 : ℝ))
          (𝓝 (meridianPointOfCircle 1 s)) := by
      have hCont : Continuous (fun r : ℝ => meridianPointOfCircle r s) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
      exact hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hEvMem : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
      (Ioo_mem_nhdsLT zero_lt_one)
    have hValLim (s : ℝ) :
        Tendsto (fun r : ℝ => (cyl1Val L α F u).val.toCartesian (meridianPointOfCircle r s))
          (𝓝[<] (1 : ℝ))
          (𝓝 ((cyl1Val L α F u).val ⟨meridianPointOfCircle 1 s,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩)) := by
      have hC := (cyl1Val L α F u).val.continuousOn_toCartesian
        (meridianPointOfCircle 1 s) (meridianPointOfCircle_mem_closure zero_le_one le_rfl)
      have hSubLim : Tendsto (fun r : ℝ => meridianPointOfCircle r s) (𝓝[<] (1 : ℝ))
          (𝓝[cylinderClosure] (meridianPointOfCircle 1 s)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hTendPt s,
          hEvMem.mono fun r hr => meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩
      rw [← CylinderHolder.toCartesian_apply_mem _
        (meridianPointOfCircle_mem_closure zero_le_one le_rfl)]
      exact hC.tendsto.comp hSubLim
    have hDerLim :
        Tendsto (fun r : ℝ => (cyl1Deriv L α F u).val.toCartesian
            (meridianPointOfCircle r z) cylAxisVec)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle 1 z,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec)) := by
      have hC : ContinuousOn (fun y => (cyl1Deriv L α F u).val.toCartesian y cylAxisVec)
          cylinderClosure :=
        (ContinuousLinearMap.apply ℝ F cylAxisVec).continuous.comp_continuousOn
          (cyl1Deriv L α F u).val.continuousOn_toCartesian
      have hSubLim : Tendsto (fun r : ℝ => meridianPointOfCircle r z) (𝓝[<] (1 : ℝ))
          (𝓝[cylinderClosure] (meridianPointOfCircle 1 z)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hTendPt z,
          hEvMem.mono fun r hr => meridianPointOfCircle_mem_closure hr.1.le hr.2.le⟩
      rw [← CylinderHolder.toCartesian_apply_mem _
        (meridianPointOfCircle_mem_closure zero_le_one le_rfl)]
      exact (hC _ (meridianPointOfCircle_mem_closure zero_le_one le_rfl)).tendsto.comp hSubLim
    have hNormLim : Tendsto (fun r : ℝ =>
        ‖(cyl1Val L α F u).val.toCartesian (meridianPointOfCircle r t) -
          (cyl1Val L α F u).val.toCartesian (meridianPointOfCircle r z) -
          (t - z) • ((cyl1Deriv L α F u).val.toCartesian (meridianPointOfCircle r z) cylAxisVec)‖)
        (𝓝[<] (1 : ℝ))
        (𝓝 ‖(cyl1Val L α F u).val ⟨meridianPointOfCircle 1 t,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ -
          (cyl1Val L α F u).val ⟨meridianPointOfCircle 1 z,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ -
          (t - z) • ((cyl1Deriv L α F u).val ⟨meridianPointOfCircle 1 z,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec)‖) :=
      (((hValLim t).sub (hValLim z)).sub (tendsto_const_nhds.smul hDerLim)).norm
    have hLeConst := le_of_tendsto hNormLim (hEvMem.mono fun r hr => by
      have h1 := hSub r hr
      rwa [← CylinderHolder.toCartesian_apply_mem _ (meridianPointOfCircle_mem_closure hr.1.le hr.2.le),
        ← CylinderHolder.toCartesian_apply_mem _ (meridianPointOfCircle_mem_closure hr.1.le hr.2.le),
        ← CylinderHolder.toCartesian_apply_mem _ (meridianPointOfCircle_mem_closure hr.1.le hr.2.le)]
        at h1)
    exact hLeConst.trans_eq (mul_comm _ _)
  rw [hasDerivAt_iff_tendsto]
  have hZero : Tendsto (fun t : ℝ => ‖cyl1Deriv L α F u‖ * |t - z| ^ α) (𝓝 z) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => |t - z|) (𝓝 z) (𝓝 0) := by
      simpa only [Pi.sub_apply, id_eq, sub_self, abs_zero] using
        (continuous_id.sub (continuous_const (y := z))).abs.continuousAt (x := z).tendsto
    have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα₀.ne'
    simpa [h0] using tendsto_const_nhds.mul (h1.rpow_const (Or.inr hα₀.le))
  refine squeeze_zero (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun t => ?_) hZero
  rcases eq_or_ne t z with rfl | ht
  · simp [Real.zero_rpow hα₀.ne']
  · have hPos : 0 < ‖t - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    have hMul := mul_le_mul_of_nonneg_left (hBound t) (inv_nonneg.mpr hPos.le)
    refine hMul.trans_eq ?_
    rw [Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr (sub_ne_zero.mpr ht)).ne',
      one_mul]

private theorem liftCircle_periodic_meridian {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : PeriodicCyl0 L α F) (n : ℤ) (z : ℝ) :
    u.val ⟨meridianPointOfCircle 1 (z + n • L), meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
      u.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ := by
  have hStep (k : ℤ) (s : ℝ) :
      u.val ⟨meridianPointOfCircle 1 (s + k • L),
          meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
        u.val ⟨meridianPointOfCircle 1 s, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ := by
    have hPer : Function.Periodic (fun w : ℝ => u.val ⟨meridianPointOfCircle 1 w,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩) L := fun w => by
      have hShift : meridianPointOfCircle 1 (w + L) = axialPeriodShift L (meridianPointOfCircle 1 w) := by
        ext i; fin_cases i <;> simp [meridianPointOfCircle, axialPeriodShift]
      exact (congrArg (fun p => u.val p) (Subtype.ext hShift)).trans (u.property _)
    exact hPer.zsmul k s
  exact hStep n z

private def meridianProfile {L α : ℝ} (u : PeriodicCyl0 L α ℝ) : AddCircle L → ℝ :=
  profileOfPeriodic
    (fun z => u.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩)
    (fun z => by
      have h := liftCircle_periodic_meridian u 1 z
      simpa using h)

@[simp] private theorem liftCircle_meridianProfile {L α : ℝ} (u : PeriodicCyl0 L α ℝ) (z : ℝ) :
    liftCircle L (meridianProfile u) z =
      u.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ := by
  change liftCircle L (profileOfPeriodic
    (fun w => u.val ⟨meridianPointOfCircle 1 w, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩)
    _) z = _
  exact congrFun (liftCircle_profileOfPeriodic _ _) z

private theorem periodicCyl0_meridian_increment {L α : ℝ}
    (u : PeriodicCyl0 L α ℝ) (x y : ℝ) :
    |u.val ⟨meridianPointOfCircle 1 x, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ -
      u.val ⟨meridianPointOfCircle 1 y, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩| ≤
      ‖u‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  let n : ℤ := round (L⁻¹ * (x - y))
  let y' : ℝ := y + n • L
  have hPer : u.val ⟨meridianPointOfCircle 1 y', meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ =
      u.val ⟨meridianPointOfCircle 1 y, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
    liftCircle_periodic_meridian u n y
  rw [← hPer]
  have hHol := u.val.norm_sub_le_holder
    ⟨meridianPointOfCircle 1 x, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
    ⟨meridianPointOfCircle 1 y', meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
  rw [Real.norm_eq_abs, dist_eq_norm, norm_meridianPoint_sub,
    ← nearest_lift_distance_eq L x y] at hHol
  exact hHol

private theorem meridianProfile_zero_edist_le {L α : ℝ} (u : PeriodicCyl0 L α ℝ) :
    holderEDist L 0 α (meridianProfile u) 0 ≤ ENNReal.ofReal (2 * ‖u‖) := by
  have hJ : holderJetEDist L 0 (meridianProfile u) 0 ≤ ENNReal.ofReal ‖u‖ := by
    unfold holderJetEDist
    simp only [Nat.zero_add, Finset.sum_range_one]
    refine iSup_le fun z => ?_
    rw [edist_dist, Real.dist_eq, circleJet, iteratedDeriv_zero, circleJet_zero, sub_zero,
      liftCircle_meridianProfile]
    let pt : ↥cylinderClosure :=
      ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
    change ENNReal.ofReal |u.val pt| ≤ ENNReal.ofReal ‖u.val‖
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using u.val.norm_apply_le pt)
  have hI : holderIncrementEDist L 0 α (meridianProfile u) 0 ≤ ENNReal.ofReal ‖u‖ := by
    unfold holderIncrementEDist
    refine iSup₂_le fun x y => ?_
    split_ifs with hxy
    · exact zero_le
    · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
      have hp : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd α
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hp]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hp]
      change |circleJet L 0 (meridianProfile u) x - circleJet L 0 (meridianProfile u) y -
          (circleJet L 0 0 x - circleJet L 0 0 y)| ≤
        ‖u‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α
      have hZ0 : ∀ s : ℝ, circleJet L 0 (0 : AddCircle L → ℝ) s = 0 := fun s => circleJet_zero L 0 s
      rw [hZ0 x, hZ0 y, sub_self, sub_zero]
      simp only [circleJet, iteratedDeriv_zero, liftCircle_meridianProfile]
      exact periodicCyl0_meridian_increment u x y
  exact (add_le_add hJ hI).trans_eq
    (by rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← two_mul])

/-- Meridian trace `(1, 0, z) ↦ u (1, 0, z)` from `PeriodicCyl0 L α ℝ` into `HolderProfile L 0 α`. -/
def meridianTrace0CLM (L α : ℝ) :
    PeriodicCyl0 L α ℝ →L[ℝ] HolderProfile L 0 α :=
  ({ toFun := fun u => ⟨meridianProfile u, by
      refine ⟨contDiff_zero.mpr ?_,
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (meridianProfile_zero_edist_le u)⟩
      have hEq : liftCircle L (meridianProfile u) = fun z => u.val
          ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
        funext (liftCircle_meridianProfile u)
      rw [hEq]
      refine u.val.continuous_toFun.comp (Continuous.subtype_mk ?_ _)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]⟩,
     map_add' := fun u v => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (u + v)) x =
           liftCircle L (meridianProfile u) x + liftCircle L (meridianProfile v) x
         simp
     map_smul' := fun r u => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (r • u)) x = r * liftCircle L (meridianProfile u) x
         simp [smul_eq_mul] } : PeriodicCyl0 L α ℝ →ₗ[ℝ] HolderProfile L 0 α).mkContinuous 2
    fun u => by
      change (holderEDist L 0 α (meridianProfile u) 0).toReal ≤ 2 * ‖u‖
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meridianProfile_zero_edist_le u)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))

@[simp] theorem meridianTrace0CLM_apply {L α : ℝ} (u : PeriodicCyl0 L α ℝ) (z : ℝ) :
    liftCircle L (meridianTrace0CLM L α u).val z =
      u.val ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
  liftCircle_meridianProfile u z

private theorem meridianTrace1_hasDeriv {L α : ℝ} (hα₀ : 0 < α) (u : Cyl1 L α ℝ) (z : ℝ) :
    HasDerivAt (liftCircle L (meridianProfile (cyl1Val L α ℝ u)))
      ((cyl1Deriv L α ℝ u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) z := by
  have hEq : liftCircle L (meridianProfile (cyl1Val L α ℝ u)) = fun s =>
      (cyl1Val L α ℝ u).val ⟨meridianPointOfCircle 1 s,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
    funext (liftCircle_meridianProfile (cyl1Val L α ℝ u))
  rw [hEq]
  exact hasDerivAt_cyl1_meridian hα₀ u z

private theorem meridianTrace1_edist_le {L α : ℝ} (hα₀ : 0 < α) (u : Cyl1 L α ℝ) :
    holderEDist L 1 α (meridianProfile (cyl1Val L α ℝ u)) 0 ≤ ENNReal.ofReal (3 * ‖u‖) := by
  have hDeriv := meridianTrace1_hasDeriv hα₀ u
  have hJ : holderJetEDist L 1 (meridianProfile (cyl1Val L α ℝ u)) 0 ≤
      ENNReal.ofReal (2 * ‖u‖) := by
    unfold holderJetEDist
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (⨆ x : ℝ, edist (circleJet L 0 (meridianProfile (cyl1Val L α ℝ u)) x)
        (circleJet L 0 0 x)) ≤ ENNReal.ofReal ‖u‖ := by
      refine iSup_le fun z => ?_
      let pt : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      rw [edist_dist, Real.dist_eq, circleJet, iteratedDeriv_zero, circleJet_zero, sub_zero,
        liftCircle_meridianProfile]
      exact ENNReal.ofReal_le_ofReal
        (((cyl1Val L α ℝ u).val.norm_apply_le pt).trans (le_max_left _ _))
    have h1 : (⨆ x : ℝ, edist (circleJet L 1 (meridianProfile (cyl1Val L α ℝ u)) x)
        (circleJet L 1 0 x)) ≤ ENNReal.ofReal ‖u‖ := by
      refine iSup_le fun z => ?_
      let pt : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      rw [edist_dist, Real.dist_eq, circleJet, iteratedDeriv_one, (hDeriv z).deriv,
        circleJet_zero, sub_zero]
      have hOp : ‖((cyl1Deriv L α ℝ u).val pt) cylAxisVec‖ ≤ ‖cyl1Deriv L α ℝ u‖ := by
        refine (((cyl1Deriv L α ℝ u).val pt).le_opNorm cylAxisVec).trans ?_
        rw [norm_cylAxisVec, mul_one]
        exact (cyl1Deriv L α ℝ u).val.norm_apply_le pt
      exact ENNReal.ofReal_le_ofReal (hOp.trans (le_max_right _ _))
    exact (add_le_add h0 h1).trans_eq
      (by rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← two_mul])
  have hI : holderIncrementEDist L 1 α (meridianProfile (cyl1Val L α ℝ u)) 0 ≤
      ENNReal.ofReal ‖u‖ := by
    unfold holderIncrementEDist
    refine iSup₂_le fun x y => ?_
    split_ifs with hxy
    · exact zero_le
    · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
      have hp : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd α
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hp]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hp]
      change |circleJet L 1 (meridianProfile (cyl1Val L α ℝ u)) x -
          circleJet L 1 (meridianProfile (cyl1Val L α ℝ u)) y -
          (circleJet L 1 0 x - circleJet L 1 0 y)| ≤
        ‖u‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α
      have hZ0 : ∀ s : ℝ, circleJet L 1 (0 : AddCircle L → ℝ) s = 0 := fun s => circleJet_zero L 1 s
      rw [hZ0 x, hZ0 y, sub_self, sub_zero]
      simp only [circleJet, iteratedDeriv_one, (hDeriv _).deriv]
      let px : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 x, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      let n : ℤ := round (L⁻¹ * (x - y))
      let y' : ℝ := y + n • L
      let py' : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 y', meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      have hPer : (cyl1Deriv L α ℝ u).val py' cylAxisVec =
          (cyl1Deriv L α ℝ u).val ⟨meridianPointOfCircle 1 y,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec := by
        rw [liftCircle_periodic_meridian (cyl1Deriv L α ℝ u) n y]
      rw [← hPer]
      have hOp := ((cyl1Deriv L α ℝ u).val px - (cyl1Deriv L α ℝ u).val py').le_opNorm cylAxisVec
      rw [norm_cylAxisVec, mul_one] at hOp
      have hHol := (cyl1Deriv L α ℝ u).val.norm_sub_le_holder px py'
      rw [dist_eq_norm, norm_meridianPoint_sub, ← nearest_lift_distance_eq L x y] at hHol
      exact hOp.trans (hHol.trans (mul_le_mul_of_nonneg_right
        (le_max_right ‖cyl1Val L α ℝ u‖ ‖cyl1Deriv L α ℝ u‖) hp.le))
  exact (add_le_add hJ hI).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]; congr 1; ring)

/-- Meridian trace from `Cyl1 L α ℝ` into `HolderProfile L 1 α`. -/
def meridianTrace1CLM (L α : ℝ) (hα₀ : 0 < α) :
    Cyl1 L α ℝ →L[ℝ] HolderProfile L 1 α :=
  ({ toFun := fun u => ⟨meridianProfile (cyl1Val L α ℝ u), by
      have hDeriv := meridianTrace1_hasDeriv hα₀ u
      have hCont' : Continuous (deriv (liftCircle L (meridianProfile (cyl1Val L α ℝ u)))) := by
        have hEq' : deriv (liftCircle L (meridianProfile (cyl1Val L α ℝ u))) = fun z =>
            (cyl1Deriv L α ℝ u).val ⟨meridianPointOfCircle 1 z,
              meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec :=
          funext fun z => (hDeriv z).deriv
        rw [hEq']
        refine ((ContinuousLinearMap.apply ℝ ℝ cylAxisVec).continuous.comp
          (cyl1Deriv L α ℝ u).val.continuous_toFun).comp (Continuous.subtype_mk ?_ _)
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
      exact ⟨contDiff_one_iff_deriv.mpr ⟨fun z => (hDeriv z).differentiableAt, hCont'⟩,
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (meridianTrace1_edist_le hα₀ u)⟩⟩,
     map_add' := fun u v => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (cyl1Val L α ℝ (u + v))) x =
           liftCircle L (meridianProfile (cyl1Val L α ℝ u)) x +
             liftCircle L (meridianProfile (cyl1Val L α ℝ v)) x
         simp only [liftCircle_meridianProfile, map_add]; rfl
     map_smul' := fun r u => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (cyl1Val L α ℝ (r • u))) x =
           r * liftCircle L (meridianProfile (cyl1Val L α ℝ u)) x
         simp only [liftCircle_meridianProfile, map_smul]; rfl } : Cyl1 L α ℝ →ₗ[ℝ] HolderProfile L 1 α).mkContinuous 3
    fun u => by
      change (holderEDist L 1 α (meridianProfile (cyl1Val L α ℝ u)) 0).toReal ≤ 3 * ‖u‖
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meridianTrace1_edist_le hα₀ u)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))

@[simp] theorem meridianTrace1CLM_apply {L α : ℝ} (hα₀ : 0 < α) (u : Cyl1 L α ℝ) (z : ℝ) :
    liftCircle L (meridianTrace1CLM L α hα₀ u).val z =
      (cyl1Val L α ℝ u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
  liftCircle_meridianProfile (cyl1Val L α ℝ u) z

private theorem meridianTrace2_hasD1 {L α : ℝ} (hα₀ : 0 < α) (u : Cyl2 L α ℝ) (z : ℝ) :
    HasDerivAt (liftCircle L (meridianProfile (cyl2Val L α ℝ u)))
      ((cyl2D1 L α ℝ u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) z :=
  meridianTrace1_hasDeriv hα₀ (cyl2ToCyl1 L α ℝ u) z

private theorem meridianTrace2_hasD2 {L α : ℝ} (hα₀ : 0 < α) (u : Cyl2 L α ℝ) (z : ℝ) :
    HasDerivAt (deriv (liftCircle L (meridianProfile (cyl2Val L α ℝ u))))
      (((cyl2D2 L α ℝ u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) cylAxisVec) z := by
  let u' : Cyl1 L α ℝ :=
    cyl1Comp L α (ContinuousLinearMap.apply ℝ ℝ cylAxisVec) (cyl2Deriv1 L α ℝ u)
  have hEq' : deriv (liftCircle L (meridianProfile (cyl2Val L α ℝ u))) = fun s =>
      (cyl1Val L α ℝ u').val ⟨meridianPointOfCircle 1 s,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
    funext fun s => (meridianTrace2_hasD1 hα₀ u s).deriv
  rw [hEq']
  exact hasDerivAt_cyl1_meridian hα₀ u' z

private theorem norm_cyl2D2_apply_sub_le (T₁ T₂ : Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :
    |(T₁ cylAxisVec) cylAxisVec - (T₂ cylAxisVec) cylAxisVec| ≤ ‖T₁ - T₂‖ := by
  have hOp1 := ((T₁ - T₂) cylAxisVec).le_opNorm cylAxisVec
  have hOp2 := (T₁ - T₂).le_opNorm cylAxisVec
  rw [norm_cylAxisVec, mul_one] at hOp1 hOp2
  exact hOp1.trans hOp2

private theorem norm_cyl2D2_le {L α : ℝ} (u : Cyl2 L α ℝ) : ‖cyl2D2 L α ℝ u‖ ≤ ‖u‖ :=
  le_max_right _ _

private theorem meridianTrace2_edist_le {L α : ℝ} (hα₀ : 0 < α) (u : Cyl2 L α ℝ) :
    holderEDist L 2 α (meridianProfile (cyl2Val L α ℝ u)) 0 ≤ ENNReal.ofReal (4 * ‖u‖) := by
  have hD1 := meridianTrace2_hasD1 hα₀ u
  have hD2 := meridianTrace2_hasD2 hα₀ u
  have hJ : holderJetEDist L 2 (meridianProfile (cyl2Val L α ℝ u)) 0 ≤
      ENNReal.ofReal (3 * ‖u‖) := by
    unfold holderJetEDist
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (⨆ x : ℝ, edist (circleJet L 0 (meridianProfile (cyl2Val L α ℝ u)) x)
        (circleJet L 0 0 x)) ≤ ENNReal.ofReal ‖u‖ := by
      refine iSup_le fun z => ?_
      let pt : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      rw [edist_dist, Real.dist_eq, circleJet, iteratedDeriv_zero, circleJet_zero, sub_zero,
        liftCircle_meridianProfile]
      exact ENNReal.ofReal_le_ofReal (((cyl2Val L α ℝ u).val.norm_apply_le pt).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
    have h1 : (⨆ x : ℝ, edist (circleJet L 1 (meridianProfile (cyl2Val L α ℝ u)) x)
        (circleJet L 1 0 x)) ≤ ENNReal.ofReal ‖u‖ := by
      refine iSup_le fun z => ?_
      let pt : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      rw [edist_dist, Real.dist_eq, circleJet, iteratedDeriv_one, (hD1 z).deriv,
        circleJet_zero, sub_zero]
      have hOp : ‖((cyl2D1 L α ℝ u).val pt) cylAxisVec‖ ≤ ‖u‖ := by
        refine (((cyl2D1 L α ℝ u).val pt).le_opNorm cylAxisVec).trans ?_
        rw [norm_cylAxisVec, mul_one]
        exact ((cyl2D1 L α ℝ u).val.norm_apply_le pt).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      exact ENNReal.ofReal_le_ofReal hOp
    have h2 : (⨆ x : ℝ, edist (circleJet L 2 (meridianProfile (cyl2Val L α ℝ u)) x)
        (circleJet L 2 0 x)) ≤ ENNReal.ofReal ‖u‖ := by
      refine iSup_le fun z => ?_
      let pt : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 z, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      rw [edist_dist, Real.dist_eq, circleJet, show (2 : ℕ) = 1 + 1 from rfl,
        iteratedDeriv_succ, iteratedDeriv_one, (hD2 z).deriv, circleJet_zero, sub_zero]
      have hOp : ‖(((cyl2D2 L α ℝ u).val pt) cylAxisVec) cylAxisVec‖ ≤ ‖u‖ := by
        refine ((((cyl2D2 L α ℝ u).val pt) cylAxisVec).le_opNorm cylAxisVec).trans ?_
        rw [norm_cylAxisVec, mul_one]
        refine (((cyl2D2 L α ℝ u).val pt).le_opNorm cylAxisVec).trans ?_
        rw [norm_cylAxisVec, mul_one]
        exact ((cyl2D2 L α ℝ u).val.norm_apply_le pt).trans (norm_cyl2D2_le u)
      exact ENNReal.ofReal_le_ofReal hOp
    exact (add_le_add (add_le_add h0 h1) h2).trans_eq
      (by rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]; congr 1; ring)
  have hI : holderIncrementEDist L 2 α (meridianProfile (cyl2Val L α ℝ u)) 0 ≤
      ENNReal.ofReal ‖u‖ := by
    unfold holderIncrementEDist
    refine iSup₂_le fun x y => ?_
    split_ifs with hxy
    · exact zero_le
    · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
      have hp : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd α
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hp]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hp]
      change |circleJet L 2 (meridianProfile (cyl2Val L α ℝ u)) x -
          circleJet L 2 (meridianProfile (cyl2Val L α ℝ u)) y -
          (circleJet L 2 0 x - circleJet L 2 0 y)| ≤
        ‖u‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α
      have hZ0 : ∀ s : ℝ, circleJet L 2 (0 : AddCircle L → ℝ) s = 0 := fun s => circleJet_zero L 2 s
      rw [hZ0 x, hZ0 y, sub_self, sub_zero]
      simp only [circleJet, show (2 : ℕ) = 1 + 1 from rfl,
        iteratedDeriv_succ, iteratedDeriv_zero, (hD2 _).deriv]
      let px : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 x, meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      let n : ℤ := round (L⁻¹ * (x - y))
      let y' : ℝ := y + n • L
      let py' : ↥cylinderClosure :=
        ⟨meridianPointOfCircle 1 y', meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩
      have hPer : ((cyl2D2 L α ℝ u).val py' cylAxisVec) cylAxisVec =
          ((cyl2D2 L α ℝ u).val ⟨meridianPointOfCircle 1 y,
            meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) cylAxisVec := by
        rw [liftCircle_periodic_meridian (cyl2D2 L α ℝ u) n y]
      rw [← hPer]
      have hOp := norm_cyl2D2_apply_sub_le ((cyl2D2 L α ℝ u).val px) ((cyl2D2 L α ℝ u).val py')
      have hHol := (cyl2D2 L α ℝ u).val.norm_sub_le_holder px py'
      rw [dist_eq_norm, norm_meridianPoint_sub, ← nearest_lift_distance_eq L x y] at hHol
      exact (hOp.trans hHol).trans
        (mul_le_mul_of_nonneg_right (norm_cyl2D2_le u) hp.le)
  exact (add_le_add hJ hI).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]; congr 1; ring)

/-- Meridian trace from `Cyl2 L α ℝ` into `HolderProfile L 2 α`. -/
def meridianTrace2CLM (L α : ℝ) (hα₀ : 0 < α) :
    Cyl2 L α ℝ →L[ℝ] HolderProfile L 2 α :=
  ({ toFun := fun u => ⟨meridianProfile (cyl2Val L α ℝ u), by
      have hD1 := meridianTrace2_hasD1 hα₀ u
      have hD2 := meridianTrace2_hasD2 hα₀ u
      have hCont2 : Continuous
          (deriv (deriv (liftCircle L (meridianProfile (cyl2Val L α ℝ u))))) := by
        have hEq2 : deriv (deriv (liftCircle L (meridianProfile (cyl2Val L α ℝ u)))) = fun z =>
            ((cyl2D2 L α ℝ u).val ⟨meridianPointOfCircle 1 z,
              meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ cylAxisVec) cylAxisVec :=
          funext fun z => (hD2 z).deriv
        rw [hEq2]
        refine ((ContinuousLinearMap.apply ℝ ℝ cylAxisVec).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] ℝ) cylAxisVec).continuous.comp
            (cyl2D2 L α ℝ u).val.continuous_toFun)).comp (Continuous.subtype_mk ?_ _)
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
      have hCD2 : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
          (liftCircle L (meridianProfile (cyl2Val L α ℝ u))) := by
        rw [show ((2 : ℕ) : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
        exact ⟨fun z => (hD1 z).differentiableAt, fun h => False.elim (by simp at h),
          contDiff_one_iff_deriv.mpr ⟨fun z => (hD2 z).differentiableAt, hCont2⟩⟩
      exact ⟨hCD2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (meridianTrace2_edist_le hα₀ u)⟩⟩,
     map_add' := fun u v => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (cyl2Val L α ℝ (u + v))) x =
           liftCircle L (meridianProfile (cyl2Val L α ℝ u)) x +
             liftCircle L (meridianProfile (cyl2Val L α ℝ v)) x
         simp only [liftCircle_meridianProfile, map_add]; rfl
     map_smul' := fun r u => Subtype.ext <| funext fun z =>
       Quotient.inductionOn z fun x => by
         change liftCircle L (meridianProfile (cyl2Val L α ℝ (r • u))) x =
           r * liftCircle L (meridianProfile (cyl2Val L α ℝ u)) x
         simp only [liftCircle_meridianProfile, map_smul]; rfl } : Cyl2 L α ℝ →ₗ[ℝ] HolderProfile L 2 α).mkContinuous 4
    fun u => by
      change (holderEDist L 2 α (meridianProfile (cyl2Val L α ℝ u)) 0).toReal ≤ 4 * ‖u‖
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meridianTrace2_edist_le hα₀ u)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))

@[simp] theorem meridianTrace2CLM_apply {L α : ℝ} (hα₀ : 0 < α) (u : Cyl2 L α ℝ) (z : ℝ) :
    liftCircle L (meridianTrace2CLM L α hα₀ u).val z =
      (cyl2Val L α ℝ u).val ⟨meridianPointOfCircle 1 z,
        meridianPointOfCircle_mem_closure zero_le_one le_rfl⟩ :=
  liftCircle_meridianProfile (cyl2Val L α ℝ u) z

end HolderAndAxialLifts

section O2FunctionSpaces

private theorem rotateCartesian_mem_cylinderClosure (θ : ℝ) {x : Cartesian}
    (hx : x ∈ cylinderClosure) : rotateCartesian θ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hSq : ‖(WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp only [rotateCartesian, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have hNorm : ‖(WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hNorm]

def cylRotate (θ : ℝ) (x : ↥cylinderClosure) : ↥cylinderClosure :=
  ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩

private theorem reflect_mem_cylinderClosure {x : Cartesian} (hx : x ∈ cylinderClosure) :
    AppB.Lemma01OrthogonalAction.reflection x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hSq : ‖(WithLp.toLp 2 ![(AppB.Lemma01OrthogonalAction.reflection x) 0,
        (AppB.Lemma01OrthogonalAction.reflection x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp [AppB.Lemma01OrthogonalAction.reflection_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
  have hNorm : ‖(WithLp.toLp 2 ![(AppB.Lemma01OrthogonalAction.reflection x) 0,
        (AppB.Lemma01OrthogonalAction.reflection x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hNorm]

def cylReflect (x : ↥cylinderClosure) : ↥cylinderClosure :=
  ⟨AppB.Lemma01OrthogonalAction.reflection x.1, reflect_mem_cylinderClosure x.2⟩

/-- Closed `O(2)`-equivariant submodule of `PeriodicCyl0 L α Cartesian`. -/
def cylO2EquivSubmodule (L α : ℝ) : Submodule ℝ (PeriodicCyl0 L α Cartesian) where
  carrier := {f | ∀ x : ↥cylinderClosure,
    (∀ θ : ℝ, f.val (cylRotate θ x) = rotateCartesian θ (f.val x)) ∧
    f.val (cylReflect x) = AppB.Lemma01OrthogonalAction.reflection (f.val x)}
  zero_mem' := fun _ => ⟨fun θ => by
    ext i; fin_cases i <;> simp [rotateCartesian], by
    ext i; fin_cases i <;> simp [AppB.Lemma01OrthogonalAction.reflection_apply]⟩
  add_mem' := fun {f g} hf hg x =>
    ⟨fun θ => by
      change f.val (cylRotate θ x) + g.val (cylRotate θ x) =
        rotateCartesian θ (f.val x + g.val x)
      rw [(hf x).1 θ, (hg x).1 θ]
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring,
     by
      change f.val (cylReflect x) + g.val (cylReflect x) =
        AppB.Lemma01OrthogonalAction.reflection (f.val x + g.val x)
      rw [(hf x).2, (hg x).2, map_add]⟩
  smul_mem' := fun r f hf x =>
    ⟨fun θ => by
      change r • f.val (cylRotate θ x) = rotateCartesian θ (r • f.val x)
      rw [(hf x).1 θ]
      ext i; fin_cases i <;> simp [rotateCartesian, smul_eq_mul] <;> ring,
     by
      change r • f.val (cylReflect x) =
        AppB.Lemma01OrthogonalAction.reflection (r • f.val x)
      rw [(hf x).2, map_smul]⟩

theorem isClosed_cylO2EquivSubmodule (L α : ℝ) :
    IsClosed (cylO2EquivSubmodule L α : Set (PeriodicCyl0 L α Cartesian)) := by
  have hEq : (cylO2EquivSubmodule L α : Set (PeriodicCyl0 L α Cartesian)) =
      (⋂ (x : ↥cylinderClosure) (θ : ℝ),
          {f : PeriodicCyl0 L α Cartesian | f.val (cylRotate θ x) = rotateCartesian θ (f.val x)}) ∩
      (⋂ x : ↥cylinderClosure,
          {f : PeriodicCyl0 L α Cartesian |
            f.val (cylReflect x) = AppB.Lemma01OrthogonalAction.reflection (f.val x)}) := by
    ext f; simp [cylO2EquivSubmodule, forall_and]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun θ => ?_)
    (isClosed_iInter fun x => ?_)
  · let rotL : Cartesian →L[ℝ] Cartesian :=
      (AppB.Lemma01OrthogonalAction.rotation (θ : Real.Angle)).toContinuousLinearEquiv.toContinuousLinearMap
    refine isClosed_eq ((continuous_eval α Cartesian (cylRotate θ x)).comp
        continuous_subtype_val)
      (rotL.continuous.comp
        ((continuous_eval α Cartesian x).comp continuous_subtype_val))
  · let refL : Cartesian →L[ℝ] Cartesian :=
      AppB.Lemma01OrthogonalAction.reflection.toContinuousLinearEquiv.toContinuousLinearMap
    refine isClosed_eq ((continuous_eval α Cartesian (cylReflect x)).comp
        continuous_subtype_val)
      (refL.continuous.comp
        ((continuous_eval α Cartesian x).comp continuous_subtype_val))

/-- Closed `O(2)`-invariant submodule of `PeriodicCyl0 L α ℝ`. -/
def cylO2InvSubmodule (L α : ℝ) : Submodule ℝ (PeriodicCyl0 L α ℝ) where
  carrier := {q | ∀ x : ↥cylinderClosure,
    (∀ θ : ℝ, q.val (cylRotate θ x) = q.val x) ∧ q.val (cylReflect x) = q.val x}
  zero_mem' := fun _ => ⟨fun _ => rfl, rfl⟩
  add_mem' := fun {p q} hp hq x =>
    ⟨fun θ => by
      change p.val (cylRotate θ x) + q.val (cylRotate θ x) = p.val x + q.val x
      rw [(hp x).1 θ, (hq x).1 θ],
     by
      change p.val (cylReflect x) + q.val (cylReflect x) = p.val x + q.val x
      rw [(hp x).2, (hq x).2]⟩
  smul_mem' := fun r q hq x =>
    ⟨fun θ => by
      change r * q.val (cylRotate θ x) = r * q.val x
      rw [(hq x).1 θ],
     by
      change r * q.val (cylReflect x) = r * q.val x
      rw [(hq x).2]⟩

theorem isClosed_cylO2InvSubmodule (L α : ℝ) :
    IsClosed (cylO2InvSubmodule L α : Set (PeriodicCyl0 L α ℝ)) := by
  have hEq : (cylO2InvSubmodule L α : Set (PeriodicCyl0 L α ℝ)) =
      (⋂ (x : ↥cylinderClosure) (θ : ℝ),
          {q : PeriodicCyl0 L α ℝ | q.val (cylRotate θ x) = q.val x}) ∩
      (⋂ x : ↥cylinderClosure,
          {q : PeriodicCyl0 L α ℝ | q.val (cylReflect x) = q.val x}) := by
    ext q; simp [cylO2InvSubmodule, forall_and]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun θ => ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_eq ((continuous_eval α ℝ (cylRotate θ x)).comp
        continuous_subtype_val)
      ((continuous_eval α ℝ x).comp continuous_subtype_val)
  · exact isClosed_eq ((continuous_eval α ℝ (cylReflect x)).comp
        continuous_subtype_val)
      ((continuous_eval α ℝ x).comp continuous_subtype_val)

abbrev ForceO2Space (L α : ℝ) := SubspaceWrap (cylO2EquivSubmodule L α)

instance instCompleteSpaceForceO2 (L α : ℝ) : CompleteSpace (ForceO2Space L α) :=
  SubspaceWrap.completeSpace (isClosed_cylO2EquivSubmodule L α)

def presO2Submodule (L α : ℝ) : Submodule ℝ (Cyl1 L α ℝ) :=
  (cylO2InvSubmodule L α).comap (cyl1Val L α ℝ).toLinearMap

theorem isClosed_presO2Submodule (L α : ℝ) :
    IsClosed (presO2Submodule L α : Set (Cyl1 L α ℝ)) :=
  (isClosed_cylO2InvSubmodule L α).preimage (cyl1Val L α ℝ).continuous

abbrev PresO2Space (L α : ℝ) := SubspaceWrap (presO2Submodule L α)

instance instCompleteSpacePresO2 (L α : ℝ) : CompleteSpace (PresO2Space L α) :=
  SubspaceWrap.completeSpace (isClosed_presO2Submodule L α)

abbrev DivO2Space (L α : ℝ) := PresO2Space L α

def velO2Submodule (L α : ℝ) : Submodule ℝ (Cyl2 L α Cartesian) :=
  (cylO2EquivSubmodule L α).comap (cyl2Val L α Cartesian).toLinearMap

theorem isClosed_velO2Submodule (L α : ℝ) :
    IsClosed (velO2Submodule L α : Set (Cyl2 L α Cartesian)) :=
  (isClosed_cylO2EquivSubmodule L α).preimage (cyl2Val L α Cartesian).continuous

abbrev VelO2Space (L α : ℝ) := SubspaceWrap (velO2Submodule L α)

instance instCompleteSpaceVelO2 (L α : ℝ) : CompleteSpace (VelO2Space L α) :=
  SubspaceWrap.completeSpace (isClosed_velO2Submodule L α)

/-- Meridional representation `(b_r, b_z)` of an `O(2)`-equivariant `C^{1, α}` wall field on `∂Ω₁`. -/
abbrev WallO2Space (L α : ℝ) := HolderProfile L 1 α × HolderProfile L 1 α

/-- Periodic wall vector field on `∂Ω₁` reconstructed from `(b_r, b_z)`. -/
def wallField {L : ℝ} (b : (AddCircle L → ℝ) × (AddCircle L → ℝ))
    (x : PeriodicSpace L) : Cartesian :=
  WithLp.toLp 2 ![b.1 x.2 * x.1 0, b.1 x.2 * x.1 1, b.2 x.2]

theorem wallField_o2Equivariant {L : ℝ} (b : (AddCircle L → ℝ) × (AddCircle L → ℝ))
    (s : Set (PeriodicSpace L)) :
    S07.Lemma02Statement.VelocityO2EquivariantOn s (wallField b) := by
  intro x _
  refine ⟨fun θ => ?_, ?_⟩
  · ext i; fin_cases i
    · simp [wallField, rotateTransverse, rotateCartesian]; ring
    · simp [wallField, rotateTransverse, rotateCartesian]; ring
    · simp [wallField, rotateCartesian]
  · ext i; fin_cases i <;> simp [wallField]

abbrev SolSpace (L α : ℝ) := VelO2Space L α × PresO2Space L α × ℝ

abbrev DataSpace (L α : ℝ) := ForceO2Space L α × DivO2Space L α × WallO2Space L α × ℝ

end O2FunctionSpaces

end

end DropFormation.Manuscript.S01.Theorem01ExteriorSpaces
