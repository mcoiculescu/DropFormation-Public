import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Cylindrical Hölder Banach spaces and analytic algebra maps for Proposition C.1

Defines the Banach space `CylinderHolder σ F` of bounded `C^σ` functions on the
closed unit cylinder `closure (graphTube (fun _ => 1))`, its compactly supported
subspaces on `|z| ≤ M + 1`, the linear Stokes data space `Prop01DataSpace σ M`,
and explicit analytic power-series bounds for `(1 + u)^a` and `Ring.inverse (1 + T)`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01CylinderHolder

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff
open Prop01GraphChange (graphTube isOpen_graphTube)

noncomputable section

/-- The open unit cylinder `Ω₁ = {|x'| < 1}`. -/
def cylinderTube : Set Cartesian := graphTube (fun _ => 1)

theorem isOpen_cylinderTube : IsOpen cylinderTube := isOpen_graphTube continuous_const

/-- The closed unit cylinder `closure Ω₁ = {|x'| ≤ 1}`. -/
def cylinderClosure : Set Cartesian := closure cylinderTube

theorem isClosed_cylinderClosure : IsClosed cylinderClosure := isClosed_closure

theorem mem_cylinderClosure_iff (x : Cartesian) :
    x ∈ cylinderClosure ↔ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 := by
  let p : Cartesian → Transverse := fun y => WithLp.toLp 2 ![y 0, y 1]
  have hpCont : Continuous p := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
  have hClosed : IsClosed {y : Cartesian | ‖p y‖ ≤ 1} :=
    isClosed_le hpCont.norm continuous_const
  have hEq : {y : Cartesian | ‖p y‖ ≤ 1} = cylinderClosure := by
    apply Subset.antisymm _ (closure_minimal (fun y (hy : ‖p y‖ < 1) => le_of_lt hy) hClosed)
    intro y hy
    change ‖p y‖ ≤ 1 at hy
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact subset_closure hlt
    · change y ∈ closure cylinderTube
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max (1 - ε / 2) 0
      have ht0 : 0 ≤ t := le_max_right _ _
      have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
      have h1mt : 1 - t ≤ ε / 2 := by
        have : 1 - ε / 2 ≤ t := le_max_left _ _
        linarith
      let z : Cartesian := WithLp.toLp 2 ![t * y 0, t * y 1, y 2]
      refine ⟨z, ?_, ?_⟩
      · show ‖p z‖ < 1
        have hpz : p z = t • p y := by
          ext i
          fin_cases i <;> simp [p, z]
        rw [hpz, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, heq, mul_one]
        exact ht1
      · rw [dist_eq_norm]
        have hdiff : y - z = WithLp.toLp 2 ![(1 - t) * y 0, (1 - t) * y 1, 0] := by
          ext i
          fin_cases i <;> simp [z] <;> ring
        have hnorm : ‖y - z‖ = (1 - t) * ‖p y‖ := by
          apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr ht1.le) (norm_nonneg _))).mp
          rw [hdiff, mul_pow]
          simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, p]
          change ((1 - t) * y 0) ^ 2 + ((1 - t) * y 1) ^ 2 + (0 : ℝ) ^ 2 =
            (1 - t) ^ 2 * (y 0 ^ 2 + y 1 ^ 2)
          ring
        rw [hnorm, heq, mul_one]
        linarith
  exact (Set.ext_iff.mp hEq x).symm

theorem subset_cylinderClosure_of_mem_tube {x : Cartesian} (hx : x ∈ cylinderTube) :
    x ∈ cylinderClosure := subset_closure hx

theorem rotateCartesian_mem_cylinderClosure (φ : ℝ) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    rotateCartesian φ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hnorm : ‖(WithLp.toLp 2 ![(rotateCartesian φ x) 0, (rotateCartesian φ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rotateCartesian]
    change (Real.cos φ * x 0 - Real.sin φ * x 1) ^ 2 +
      (Real.sin φ * x 0 + Real.cos φ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith [hcs]
  rw [hnorm]
  exact hx

theorem reflect_mem_cylinderClosure {x : Cartesian} (hx : x ∈ cylinderClosure) :
    WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hEq : ‖(WithLp.toLp 2 ![x 0, -x 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 ^ 2 + (-x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring
  simpa [hEq] using hx

/-! ## Hölder spaces on `cylinderClosure` -/

section CylinderHolderDef

variable {F : Type*} [NormedAddCommGroup F]

/-- Extended sup norm on `cylinderClosure`. -/
def cylSupENorm (f : ↥cylinderClosure → F) : ℝ≥0∞ :=
  ⨆ x : ↥cylinderClosure, ‖f x‖ₑ

/-- Extended `C^σ` Hölder seminorm on `cylinderClosure`. -/
def cylIncENorm (σ : ℝ) (f : ↥cylinderClosure → F) : ℝ≥0∞ :=
  ⨆ (x : ↥cylinderClosure) (y : ↥cylinderClosure),
    if x = y then 0 else ‖f x - f y‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ)

/-- Full extended `C^σ` norm on `cylinderClosure`. -/
def cylHolderENorm (σ : ℝ) (f : ↥cylinderClosure → F) : ℝ≥0∞ :=
  cylSupENorm f + cylIncENorm σ f

/-- Bounded `C^σ` functions on `cylinderClosure`. -/
structure CylinderHolder (σ : ℝ) (F : Type*) [NormedAddCommGroup F] where
  toFun : ↥cylinderClosure → F
  continuous_toFun : Continuous toFun
  enorm_ne_top : cylHolderENorm σ toFun ≠ ⊤

namespace CylinderHolder

variable {σ : ℝ}

instance : FunLike (CylinderHolder σ F) ↥cylinderClosure F where
  coe := CylinderHolder.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext] theorem ext {f g : CylinderHolder σ F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

open Classical in
/-- Evaluation on `Cartesian`, extended by `0` outside `cylinderClosure`. -/
def toCartesian (f : CylinderHolder σ F) (x : Cartesian) : F :=
  if hx : x ∈ cylinderClosure then f ⟨x, hx⟩ else 0

open Classical in
theorem toCartesian_apply_mem (f : CylinderHolder σ F) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    f.toCartesian x = f ⟨x, hx⟩ := by
  unfold toCartesian
  split_ifs
  rfl

open Classical in
theorem toCartesian_apply_notMem (f : CylinderHolder σ F) {x : Cartesian} (hx : x ∉ cylinderClosure) :
    f.toCartesian x = 0 := by
  unfold toCartesian
  split_ifs
  rfl

theorem continuousOn_toCartesian (f : CylinderHolder σ F) :
    ContinuousOn f.toCartesian cylinderClosure := by
  have hEq : EqOn f.toCartesian (Function.extend Subtype.val f (fun _ => 0)) cylinderClosure :=
    fun x hx => by
      rw [toCartesian_apply_mem f hx]
      exact (Subtype.coe_injective.extend_apply (⇑f) (fun _ => 0) ⟨x, hx⟩).symm
  refine ContinuousOn.congr ?_ hEq
  rw [continuousOn_iff_continuous_domRestrict]
  have hRes : cylinderClosure.domRestrict (Function.extend Subtype.val f (fun _ => 0)) = f := by
    ext ⟨x, hx⟩
    exact Subtype.coe_injective.extend_apply (⇑f) (fun _ => 0) ⟨x, hx⟩
  rw [hRes]
  exact f.continuous_toFun

theorem measurable_toCartesian [MeasurableSpace F] [BorelSpace F] (f : CylinderHolder σ F) :
    Measurable f.toCartesian := by
  have hEmb : MeasurableEmbedding (Subtype.val : ↥cylinderClosure → Cartesian) :=
    isClosed_cylinderClosure.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hEq : f.toCartesian = Function.extend Subtype.val f (fun _ => 0) := by
    ext x
    by_cases hx : x ∈ cylinderClosure
    · rw [toCartesian_apply_mem f hx]
      exact (Subtype.coe_injective.extend_apply (⇑f) (fun _ => 0) ⟨x, hx⟩).symm
    · rw [toCartesian_apply_notMem f hx]
      refine (Function.extend_apply' (⇑f) (fun _ => 0) x ?_).symm
      rintro ⟨y, rfl⟩
      exact hx y.property
  rw [hEq]
  exact hEmb.measurable_extend f.continuous_toFun.measurable measurable_zero

private theorem cylSupENorm_zero : cylSupENorm (0 : ↥cylinderClosure → F) = 0 := by
  simp [cylSupENorm]

private theorem cylIncENorm_zero (σ : ℝ) : cylIncENorm σ (0 : ↥cylinderClosure → F) = 0 := by
  simp [cylIncENorm]

private theorem cylHolderENorm_zero (σ : ℝ) : cylHolderENorm σ (0 : ↥cylinderClosure → F) = 0 := by
  simp [cylHolderENorm, cylSupENorm_zero, cylIncENorm_zero]

private theorem cylSupENorm_add_le (f g : ↥cylinderClosure → F) :
    cylSupENorm (f + g) ≤ cylSupENorm f + cylSupENorm g := by
  refine iSup_le fun x => ?_
  calc
    ‖f x + g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := enorm_add_le _ _
    _ ≤ cylSupENorm f + cylSupENorm g :=
      add_le_add (le_iSup (fun y => ‖f y‖ₑ) x) (le_iSup (fun y => ‖g y‖ₑ) x)

private theorem cylIncENorm_add_le (σ : ℝ) (f g : ↥cylinderClosure → F) :
    cylIncENorm σ (f + g) ≤ cylIncENorm σ f + cylIncENorm σ g := by
  classical
  refine iSup_le fun x => iSup_le fun y => ?_
  split_ifs with hxy
  · exact zero_le
  · have htri : ‖(f x + g x) - (f y + g y)‖ₑ ≤ ‖f x - f y‖ₑ + ‖g x - g y‖ₑ := by
      rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by abel]
      exact enorm_add_le _ _
    calc
      ‖(f x + g x) - (f y + g y)‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ)
          ≤ (‖f x - f y‖ₑ + ‖g x - g y‖ₑ) / ENNReal.ofReal (dist x.1 y.1 ^ σ) :=
        ENNReal.div_le_div_right htri _
      _ = ‖f x - f y‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ) +
            ‖g x - g y‖ₑ / ENNReal.ofReal (dist x.1 y.1 ^ σ) := ENNReal.add_div
      _ ≤ cylIncENorm σ f + cylIncENorm σ g := by
        apply add_le_add
        · exact le_iSup₂_of_le x y (by simp [hxy])
        · exact le_iSup₂_of_le x y (by simp [hxy])

private theorem cylHolderENorm_add_le (σ : ℝ) (f g : ↥cylinderClosure → F) :
    cylHolderENorm σ (f + g) ≤ cylHolderENorm σ f + cylHolderENorm σ g := by
  calc
    cylSupENorm (f + g) + cylIncENorm σ (f + g)
        ≤ (cylSupENorm f + cylSupENorm g) + (cylIncENorm σ f + cylIncENorm σ g) :=
      add_le_add (cylSupENorm_add_le f g) (cylIncENorm_add_le σ f g)
    _ = (cylSupENorm f + cylIncENorm σ f) + (cylSupENorm g + cylIncENorm σ g) := by ac_rfl

private theorem cylSupENorm_neg (f : ↥cylinderClosure → F) :
    cylSupENorm (-f) = cylSupENorm f := by
  simp [cylSupENorm]

private theorem cylIncENorm_neg (σ : ℝ) (f : ↥cylinderClosure → F) :
    cylIncENorm σ (-f) = cylIncENorm σ f := by
  classical
  unfold cylIncENorm
  refine iSup_congr fun x => iSup_congr fun y => ?_
  split_ifs
  · rfl
  · congr 1
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, enorm_sub_rev]

private theorem cylHolderENorm_neg (σ : ℝ) (f : ↥cylinderClosure → F) :
    cylHolderENorm σ (-f) = cylHolderENorm σ f := by
  simp [cylHolderENorm, cylSupENorm_neg, cylIncENorm_neg]

private theorem cylSupENorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ↥cylinderClosure → E) :
    cylSupENorm (a • f) = ‖a‖ₑ * cylSupENorm f := by
  unfold cylSupENorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  simp [enorm_smul]

private theorem cylIncENorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ a : ℝ) (f : ↥cylinderClosure → E) :
    cylIncENorm σ (a • f) = ‖a‖ₑ * cylIncENorm σ f := by
  classical
  unfold cylIncENorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun y => ?_
  split_ifs
  · simp
  · rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, enorm_smul, mul_div_assoc]

private theorem cylHolderENorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ a : ℝ) (f : ↥cylinderClosure → E) :
    cylHolderENorm σ (a • f) = ‖a‖ₑ * cylHolderENorm σ f := by
  simp [cylHolderENorm, cylSupENorm_smul, cylIncENorm_smul, mul_add]

instance : Zero (CylinderHolder σ F) :=
  ⟨⟨0, continuous_zero, by rw [cylHolderENorm_zero]; exact ENNReal.zero_ne_top⟩⟩

instance : Add (CylinderHolder σ F) :=
  ⟨fun f g => ⟨f + g, f.continuous_toFun.add g.continuous_toFun,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.enorm_ne_top, g.enorm_ne_top⟩)
      (cylHolderENorm_add_le σ f g)⟩⟩

instance : Neg (CylinderHolder σ F) :=
  ⟨fun f => ⟨-f, f.continuous_toFun.neg, by
    rw [cylHolderENorm_neg]; exact f.enorm_ne_top⟩⟩

instance : Sub (CylinderHolder σ F) :=
  ⟨fun f g => ⟨f - g, f.continuous_toFun.sub g.continuous_toFun, by
    rw [sub_eq_add_neg]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.enorm_ne_top,
      by rw [cylHolderENorm_neg]; exact g.enorm_ne_top⟩) (cylHolderENorm_add_le σ f (-g))⟩⟩

@[simp] theorem coe_zero : ((0 : CylinderHolder σ F) : ↥cylinderClosure → F) = 0 := rfl
@[simp] theorem coe_add (f g : CylinderHolder σ F) : ((f + g : CylinderHolder σ F) : ↥cylinderClosure → F) = f + g := rfl
@[simp] theorem coe_neg (f : CylinderHolder σ F) : ((-f : CylinderHolder σ F) : ↥cylinderClosure → F) = -f := rfl
@[simp] theorem coe_sub (f g : CylinderHolder σ F) : ((f - g : CylinderHolder σ F) : ↥cylinderClosure → F) = f - g := rfl

instance : AddCommGroup (CylinderHolder σ F) where
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

instance [NormedSpace ℝ F] : SMul ℝ (CylinderHolder σ F) :=
  ⟨fun a f => ⟨a • f, f.continuous_toFun.const_smul a, by
    rw [cylHolderENorm_smul]
    exact ENNReal.mul_ne_top enorm_lt_top.ne f.enorm_ne_top⟩⟩

@[simp] theorem coe_smul [NormedSpace ℝ F] (a : ℝ) (f : CylinderHolder σ F) :
    ((a • f : CylinderHolder σ F) : ↥cylinderClosure → F) = a • f := rfl

instance [NormedSpace ℝ F] : Module ℝ (CylinderHolder σ F) where
  one_smul f := by ext x; exact one_smul ℝ (f x)
  mul_smul a b f := by ext x; exact mul_smul a b (f x)
  smul_zero a := by ext x; exact smul_zero a
  smul_add a f g := by ext x; exact smul_add a (f x) (g x)
  add_smul a b f := by ext x; exact add_smul a b (f x)
  zero_smul f := by ext x; exact zero_smul ℝ (f x)

instance : Norm (CylinderHolder σ F) :=
  ⟨fun f => (cylHolderENorm σ f).toReal⟩

theorem norm_def (f : CylinderHolder σ F) : ‖f‖ = (cylHolderENorm σ f).toReal := rfl

theorem norm_nonneg' (f : CylinderHolder σ F) : 0 ≤ ‖f‖ := ENNReal.toReal_nonneg

theorem norm_apply_le (f : CylinderHolder σ F) (x : ↥cylinderClosure) : ‖f x‖ ≤ ‖f‖ := by
  have h1 : ENNReal.ofReal ‖f x‖ ≤ cylHolderENorm σ f := by
    rw [ofReal_norm]
    exact (le_iSup (fun y => ‖f y‖ₑ) x).trans le_self_add
  rw [norm_def]
  exact (ENNReal.ofReal_le_iff_le_toReal f.enorm_ne_top).mp h1

theorem toCartesian_norm_le (f : CylinderHolder σ F) (x : Cartesian) :
    ‖f.toCartesian x‖ ≤ ‖f‖ := by
  by_cases hx : x ∈ cylinderClosure
  · rw [toCartesian_apply_mem f hx]
    exact f.norm_apply_le ⟨x, hx⟩
  · rw [toCartesian_apply_notMem f hx, norm_zero]
    exact f.norm_nonneg'

theorem norm_sub_le_holder (f : CylinderHolder σ F) (x y : ↥cylinderClosure) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x.1 y.1 ^ σ := by
  classical
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg f.norm_nonneg' (Real.rpow_nonneg le_rfl _)
  · have hdist : 0 < dist x.1 y.1 := dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy)
    have hpow : 0 < dist x.1 y.1 ^ σ := Real.rpow_pos_of_pos hdist _
    have hle : ENNReal.ofReal (‖f x - f y‖ / dist x.1 y.1 ^ σ) ≤ cylHolderENorm σ f := by
      rw [ENNReal.ofReal_div_of_pos hpow, ofReal_norm]
      exact (le_iSup₂_of_le x y (by simp [hxy])).trans le_add_self
    exact (div_le_iff₀ hpow).mp ((ENNReal.ofReal_le_iff_le_toReal f.enorm_ne_top).mp hle)

theorem cylHolderENorm_le_of_bounds {f : ↥cylinderClosure → F} {B H : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hSup : ∀ x, ‖f x‖ ≤ B)
    (hInc : ∀ x y, ‖f x - f y‖ ≤ H * dist x.1 y.1 ^ σ) :
    cylHolderENorm σ f ≤ ENNReal.ofReal (B + H) := by
  classical
  rw [cylHolderENorm, ENNReal.ofReal_add hB hH]
  apply add_le_add
  · refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hSup x)
  · refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · exact zero_le
    · have hpow : 0 < dist x.1 y.1 ^ σ :=
        Real.rpow_pos_of_pos (dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy)) _
      rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos hpow]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpow).mpr (hInc x y))

/-- Build a `CylinderHolder σ F` from explicit uniform and `C^σ` bounds. -/
def ofBounds {f : ↥cylinderClosure → F} (hf : Continuous f) (B H : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hSup : ∀ x, ‖f x‖ ≤ B)
    (hInc : ∀ x y, ‖f x - f y‖ ≤ H * dist x.1 y.1 ^ σ) :
    CylinderHolder σ F :=
  ⟨f, hf, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cylHolderENorm_le_of_bounds hB hH hSup hInc)⟩

@[simp] theorem ofBounds_apply {f : ↥cylinderClosure → F} (hf : Continuous f) (B H : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hSup : ∀ x, ‖f x‖ ≤ B)
    (hInc : ∀ x y, ‖f x - f y‖ ≤ H * dist x.1 y.1 ^ σ) (x : ↥cylinderClosure) :
    ofBounds hf B H hB hH hSup hInc x = f x := rfl

theorem norm_ofBounds_le {f : ↥cylinderClosure → F} (hf : Continuous f) (B H : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hSup : ∀ x, ‖f x‖ ≤ B)
    (hInc : ∀ x y, ‖f x - f y‖ ≤ H * dist x.1 y.1 ^ σ) :
    ‖ofBounds hf B H hB hH hSup hInc‖ ≤ B + H := by
  rw [norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (cylHolderENorm_le_of_bounds hB hH hSup hInc)).trans_eq (ENNReal.toReal_ofReal (add_nonneg hB hH))

private theorem norm_eq_zero_iff (f : CylinderHolder σ F) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    have hx := (f.norm_apply_le x).trans_eq h
    exact norm_le_zero_iff.mp hx
  · rintro rfl
    rw [norm_def, coe_zero, cylHolderENorm_zero, ENNReal.toReal_zero]

private theorem norm_add_le' (f g : CylinderHolder σ F) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, coe_add]
  have hS : cylHolderENorm σ f.toFun ≠ ⊤ := f.enorm_ne_top
  have hI : cylHolderENorm σ g.toFun ≠ ⊤ := g.enorm_ne_top
  have hE := ENNReal.toReal_add hS hI
  calc
    (cylHolderENorm σ (⇑f + ⇑g)).toReal ≤ (cylHolderENorm σ f.toFun + cylHolderENorm σ g.toFun).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS, hI⟩) (cylHolderENorm_add_le σ f g)
    _ = (cylHolderENorm σ f.toFun).toReal + (cylHolderENorm σ g.toFun).toReal := hE

private theorem norm_neg' (f : CylinderHolder σ F) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, coe_neg, cylHolderENorm_neg]

noncomputable instance : NormedAddCommGroup (CylinderHolder σ F) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [norm_def, coe_zero, cylHolderENorm_zero, ENNReal.toReal_zero]
      add_le' := norm_add_le'
      neg' := norm_neg'
      eq_zero_of_map_eq_zero' := fun f hf => (norm_eq_zero_iff f).mp hf }

noncomputable instance [NormedSpace ℝ F] : NormedSpace ℝ (CylinderHolder σ F) where
  norm_smul_le a f := by
    change (cylHolderENorm σ (a • f.toFun)).toReal ≤ ‖a‖ * (cylHolderENorm σ f.toFun).toReal
    rw [cylHolderENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg a)]

instance [CompleteSpace F] : CompleteSpace (CylinderHolder σ F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hUnif : UniformCauchySeqOn (fun n x => (u n) x) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    rw [dist_eq_norm, ← Pi.sub_apply, ← coe_sub]
    exact ((u m - u n).norm_apply_le x).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
  have hLimPt : ∀ x : ↥cylinderClosure, ∃ a, Tendsto (fun n => (u n) x) atTop (𝓝 a) :=
    fun x => cauchySeq_tendsto_of_complete (hUnif.cauchySeq (mem_univ x))
  choose f hf using hLimPt
  have hTendU : TendstoUniformly (fun n x => (u n) x) f atTop :=
    tendstoUniformlyOn_univ.mp (hUnif.tendstoUniformlyOn_of_tendsto fun x _ => hf x)
  have hfCont : Continuous f :=
    hTendU.continuous (Eventually.of_forall fun n => (u n).continuous_toFun).frequently
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let B : ℝ := ‖u N₀‖ + 1
  have hB : 0 ≤ B := by positivity
  have hBound_n : ∀ n ≥ N₀, ‖u n‖ ≤ B := fun n hn => by
    have hsub := (hN₀ n hn N₀ le_rfl).le
    rw [dist_eq_norm] at hsub
    have htri := norm_add_le (u n - u N₀) (u N₀)
    rw [sub_add_cancel] at htri
    linarith
  have hfSup : ∀ x, ‖f x‖ ≤ B := fun x =>
    le_of_tendsto ((hf x).norm) (eventually_atTop.mpr ⟨N₀, fun n hn =>
      ((u n).norm_apply_le x).trans (hBound_n n hn)⟩)
  have hfInc : ∀ x y, ‖f x - f y‖ ≤ B * dist x.1 y.1 ^ σ := fun x y =>
    le_of_tendsto (((hf x).sub (hf y)).norm) (eventually_atTop.mpr ⟨N₀, fun n hn =>
      ((u n).norm_sub_le_holder x y).trans
        (mul_le_mul_of_nonneg_right (hBound_n n hn) (Real.rpow_nonneg dist_nonneg _))⟩)
  let flim : CylinderHolder σ F := ofBounds hfCont B B hB hB hfSup hfInc
  refine ⟨flim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by linarith)
  refine ⟨N₁, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hDiffSup : ∀ x, ‖(u n - flim) x‖ ≤ ε / 4 := fun x => by
    refine le_of_tendsto (tendsto_const_nhds.sub (hf x)).norm
      (eventually_atTop.mpr ⟨N₁, fun m hm => ?_⟩)
    change ‖(u n) x - (u m) x‖ ≤ ε / 4
    rw [← Pi.sub_apply, ← coe_sub]
    exact ((u n - u m).norm_apply_le x).trans (by simpa [dist_eq_norm] using (hN₁ n hn m hm).le)
  have hDiffInc : ∀ x y, ‖(u n - flim) x - (u n - flim) y‖ ≤ (ε / 4) * dist x.1 y.1 ^ σ :=
    fun x y => by
      refine le_of_tendsto (((tendsto_const_nhds.sub (hf x)).sub
          (tendsto_const_nhds.sub (hf y))).norm)
        (eventually_atTop.mpr ⟨N₁, fun m hm => ?_⟩)
      change ‖((u n) x - (u m) x) - ((u n) y - (u m) y)‖ ≤ (ε / 4) * dist x.1 y.1 ^ σ
      rw [← Pi.sub_apply, ← Pi.sub_apply, ← coe_sub]
      exact ((u n - u m).norm_sub_le_holder x y).trans
        (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hN₁ n hn m hm).le)
          (Real.rpow_nonneg dist_nonneg _))
  have hNorm : ‖u n - flim‖ ≤ ε / 4 + ε / 4 := by
    have hEq : u n - flim = ofBounds (u n - flim).continuous_toFun (ε / 4) (ε / 4)
        (by linarith) (by linarith) hDiffSup hDiffInc := rfl
    rw [hEq]
    exact norm_ofBounds_le _ (ε / 4) (ε / 4) (by linarith) (by linarith) hDiffSup hDiffInc
  linarith

theorem supNorm_le_norm (f : CylinderHolder σ F) :
    (cylSupENorm f).toReal ≤ ‖f‖ :=
  ENNReal.toReal_mono f.enorm_ne_top le_self_add

theorem incNorm_le_norm (f : CylinderHolder σ F) :
    (cylIncENorm σ f).toReal ≤ ‖f‖ :=
  ENNReal.toReal_mono f.enorm_ne_top le_add_self

theorem norm_eq_sup_add_inc (f : CylinderHolder σ F) :
    ‖f‖ = (cylSupENorm f).toReal + (cylIncENorm σ f).toReal := by
  have hf := f.enorm_ne_top
  unfold cylHolderENorm at hf
  obtain ⟨hS, hI⟩ := ENNReal.add_ne_top.mp hf
  exact ENNReal.toReal_add hS hI

theorem norm_apply_le_supNorm (f : CylinderHolder σ F) (x : ↥cylinderClosure) :
    ‖f x‖ ≤ (cylSupENorm f).toReal := by
  have hS : cylSupENorm f ≠ ⊤ := (ENNReal.add_ne_top.mp f.enorm_ne_top).1
  have hle : ENNReal.ofReal ‖f x‖ ≤ cylSupENorm f := by
    rw [ofReal_norm]
    exact le_iSup (fun y => ‖f y‖ₑ) x
  exact (ENNReal.ofReal_le_iff_le_toReal hS).mp hle

theorem norm_sub_le_incNorm (f : CylinderHolder σ F) (x y : ↥cylinderClosure) :
    ‖f x - f y‖ ≤ (cylIncENorm σ f).toReal * dist x.1 y.1 ^ σ := by
  classical
  have hI : cylIncENorm σ f ≠ ⊤ := (ENNReal.add_ne_top.mp f.enorm_ne_top).2
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl _)
  · have hpow : 0 < dist x.1 y.1 ^ σ :=
      Real.rpow_pos_of_pos (dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy)) _
    have hle : ENNReal.ofReal (‖f x - f y‖ / dist x.1 y.1 ^ σ) ≤ cylIncENorm σ f := by
      rw [ENNReal.ofReal_div_of_pos hpow, ofReal_norm]
      exact le_iSup₂_of_le x y (by simp [hxy])
    exact (div_le_iff₀ hpow).mp ((ENNReal.ofReal_le_iff_le_toReal hI).mp hle)

/-! ### Banach algebra and bilinear product operations -/

private theorem mul_bound_aux {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] (m : A → B → C) (hm : ∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖)
    (hm_add₁ : ∀ a₁ a₂ b, m (a₁ + a₂) b = m a₁ b + m a₂ b)
    (hm_add₂ : ∀ a b₁ b₂, m a (b₁ + b₂) = m a b₁ + m a b₂)
    (f : CylinderHolder σ A) (g : CylinderHolder σ B) :
    let B₀ := (cylSupENorm f).toReal * (cylSupENorm g).toReal
    let H₀ := (cylSupENorm f).toReal * (cylIncENorm σ g).toReal +
      (cylIncENorm σ f).toReal * (cylSupENorm g).toReal
    (∀ x, ‖m (f x) (g x)‖ ≤ B₀) ∧
    (∀ x y, ‖m (f x) (g x) - m (f y) (g y)‖ ≤ H₀ * dist x.1 y.1 ^ σ) ∧
    B₀ + H₀ ≤ ‖f‖ * ‖g‖ := by
  intro B₀ H₀
  have hSf : 0 ≤ (cylSupENorm f).toReal := ENNReal.toReal_nonneg
  have hSg : 0 ≤ (cylSupENorm g).toReal := ENNReal.toReal_nonneg
  have hIf : 0 ≤ (cylIncENorm σ f).toReal := ENNReal.toReal_nonneg
  have hIg : 0 ≤ (cylIncENorm σ g).toReal := ENNReal.toReal_nonneg
  have hm_sub₁ : ∀ a₁ a₂ b, m (a₁ - a₂) b = m a₁ b - m a₂ b := fun a₁ a₂ b => by
    have h := hm_add₁ (a₁ - a₂) a₂ b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hm_sub₂ : ∀ a b₁ b₂, m a (b₁ - b₂) = m a b₁ - m a b₂ := fun a b₁ b₂ => by
    have h := hm_add₂ a (b₁ - b₂) b₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  refine ⟨fun x => (hm (f x) (g x)).trans (mul_le_mul (f.norm_apply_le_supNorm x)
    (g.norm_apply_le_supNorm x) (norm_nonneg _) hSf), fun x y => ?_, ?_⟩
  · have hEq : m (f x) (g x) - m (f y) (g y) =
        m (f x) (g x - g y) + m (f x - f y) (g y) := by
      rw [hm_sub₂, hm_sub₁]
      abel
    rw [hEq]
    calc
      ‖m (f x) (g x - g y) + m (f x - f y) (g y)‖
          ≤ ‖m (f x) (g x - g y)‖ + ‖m (f x - f y) (g y)‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        add_le_add (hm _ _) (hm _ _)
      _ ≤ (cylSupENorm f).toReal * ((cylIncENorm σ g).toReal * dist x.1 y.1 ^ σ) +
            ((cylIncENorm σ f).toReal * dist x.1 y.1 ^ σ) * (cylSupENorm g).toReal :=
        add_le_add
          (mul_le_mul (f.norm_apply_le_supNorm x) (g.norm_sub_le_incNorm x y)
            (norm_nonneg _) hSf)
          (mul_le_mul (f.norm_sub_le_incNorm x y) (g.norm_apply_le_supNorm y)
            (norm_nonneg _) (mul_nonneg hIf (Real.rpow_nonneg dist_nonneg _)))
      _ = H₀ * dist x.1 y.1 ^ σ := by dsimp [H₀]; ring
  · rw [f.norm_eq_sup_add_inc, g.norm_eq_sup_add_inc]
    dsimp [B₀, H₀]
    nlinarith [mul_nonneg hIf hIg]

private theorem continuous_bilin_eval {A B C : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C] (m : A → B → C)
    (hm : ∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖)
    (hm_add₁ : ∀ a₁ a₂ b, m (a₁ + a₂) b = m a₁ b + m a₂ b)
    (hm_add₂ : ∀ a b₁ b₂, m a (b₁ + b₂) = m a b₁ + m a b₂)
    {f : ↥cylinderClosure → A} {g : ↥cylinderClosure → B}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => m (f x) (g x) := by
  have hm_sub₁ : ∀ a₁ a₂ b, m (a₁ - a₂) b = m a₁ b - m a₂ b := fun a₁ a₂ b => by
    have h := hm_add₁ (a₁ - a₂) a₂ b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hm_sub₂ : ∀ a b₁ b₂, m a (b₁ - b₂) = m a b₁ - m a b₂ := fun a b₁ b₂ => by
    have h := hm_add₂ a (b₁ - b₂) b₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := max (‖f x‖ + 1) (‖g x‖ + 1)
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  have hfAt := Metric.continuousAt_iff.mp (hf.continuousAt (x := x))
    (min 1 (ε / (2 * M))) (lt_min zero_lt_one (by positivity))
  have hgAt := Metric.continuousAt_iff.mp (hg.continuousAt (x := x))
    (min 1 (ε / (2 * M))) (lt_min zero_lt_one (by positivity))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hfAt
  obtain ⟨δ₂, hδ₂, h₂⟩ := hgAt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy => ?_⟩
  have hy₁ := h₁ (hy.trans_le (min_le_left _ _))
  have hy₂ := h₂ (hy.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hy₁ hy₂ ⊢
  have hfy : ‖f y‖ ≤ M := by
    have htri := norm_add_le (f y - f x) (f x)
    rw [sub_add_cancel] at htri
    have h1 := hy₁.le.trans (min_le_left _ _)
    linarith [le_max_left (‖f x‖ + 1) (‖g x‖ + 1)]
  have hEq : m (f y) (g y) - m (f x) (g x) =
      m (f y) (g y - g x) + m (f y - f x) (g x) := by
    rw [hm_sub₂, hm_sub₁]
    abel
  rw [hEq]
  have hA : ‖m (f y) (g y - g x)‖ < ε / 2 := by
    have hlt : M * ‖g y - g x‖ < M * (ε / (2 * M)) :=
      mul_lt_mul_of_pos_left (hy₂.trans_le (min_le_right _ _)) hM
    have hEqM : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
    rw [hEqM] at hlt
    exact (hm _ _).trans_lt ((mul_le_mul_of_nonneg_right hfy (norm_nonneg _)).trans_lt hlt)
  have hB : ‖m (f y - f x) (g x)‖ < ε / 2 := by
    have hgx : ‖g x‖ < M := by
      have := le_max_right (‖f x‖ + 1) (‖g x‖ + 1)
      linarith
    have hle := (hm (f y - f x) (g x)).trans
      (mul_le_mul_of_nonneg_left hgx.le (norm_nonneg _))
    have hlt : ‖f y - f x‖ * M < (ε / (2 * M)) * M :=
      mul_lt_mul_of_pos_right (hy₁.trans_le (min_le_right _ _)) hM
    have hEqM : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
    rw [hEqM] at hlt
    exact hle.trans_lt hlt
  exact (norm_add_le _ _).trans_lt (by linarith)

instance : One (CylinderHolder σ ℝ) :=
  ⟨ofBounds continuous_one 1 0 zero_le_one le_rfl (fun _ => by simp) (fun x y => by simp)⟩

@[simp] theorem coe_one : ((1 : CylinderHolder σ ℝ) : ↥cylinderClosure → ℝ) = 1 := rfl

instance : Mul (CylinderHolder σ ℝ) :=
  ⟨fun f g =>
    let b := mul_bound_aux (· * ·) (fun a b => by rw [Real.norm_eq_abs, abs_mul]; rfl)
      add_mul mul_add f g
    ofBounds (continuous_bilin_eval (· * ·) (fun a b => by rw [Real.norm_eq_abs, abs_mul]; rfl)
        add_mul mul_add f.continuous_toFun g.continuous_toFun)
      _ _ (by positivity) (by positivity) b.1 b.2.1⟩

@[simp] theorem coe_mul (f g : CylinderHolder σ ℝ) :
    ((f * g : CylinderHolder σ ℝ) : ↥cylinderClosure → ℝ) = f * g := rfl

instance : CommRing (CylinderHolder σ ℝ) where
  mul_assoc a b c := by ext x; exact mul_assoc (a x) (b x) (c x)
  one_mul a := by ext x; exact one_mul (a x)
  mul_one a := by ext x; exact mul_one (a x)
  left_distrib a b c := by ext x; exact left_distrib (a x) (b x) (c x)
  right_distrib a b c := by ext x; exact right_distrib (a x) (b x) (c x)
  zero_mul a := by ext x; exact zero_mul (a x)
  mul_zero a := by ext x; exact mul_zero (a x)
  mul_comm a b := by ext x; exact mul_comm (a x) (b x)
  npow := npowRec

noncomputable instance : NormedCommRing (CylinderHolder σ ℝ) where
  dist_eq f g := rfl
  norm_mul_le f g := by
    let b := mul_bound_aux (· * ·) (fun a b => by rw [Real.norm_eq_abs, abs_mul]; rfl)
      add_mul mul_add f g
    exact (norm_ofBounds_le _ _ _ (by positivity) (by positivity) b.1 b.2.1).trans b.2.2

instance : Algebra ℝ (CylinderHolder σ ℝ) :=
  Algebra.ofModule (fun r x y => by ext z; exact smul_mul_assoc r (x z) (y z))
    (fun r x y => by ext z; exact mul_smul_comm r (x z) (y z))

@[simp] theorem algebraMap_apply (r : ℝ) (x : ↥cylinderClosure) :
    (algebraMap ℝ (CylinderHolder σ ℝ) r) x = r := by
  change (r • (1 : CylinderHolder σ ℝ)) x = r
  simp

noncomputable instance : NormOneClass (CylinderHolder σ ℝ) where
  norm_one := by
    apply le_antisymm
    · exact (norm_ofBounds_le _ 1 0 zero_le_one le_rfl (fun _ => by simp)
        (fun _ _ => by simp)).trans_eq (add_zero 1)
    · have h0 : (0 : Cartesian) ∈ cylinderClosure := (mem_cylinderClosure_iff 0).mpr (by
        have hEq : (WithLp.toLp 2 ![((0 : Cartesian) 0), ((0 : Cartesian) 1)] : Transverse) = 0 := by
          ext i; fin_cases i <;> rfl
        rw [hEq, norm_zero]
        exact zero_le_one)
      simpa using (1 : CylinderHolder σ ℝ).norm_apply_le ⟨0, h0⟩

noncomputable instance : NormedAlgebra ℝ (CylinderHolder σ ℝ) where
  norm_smul_le r f := norm_smul_le r f

private def cylSMulApply [NormedSpace ℝ F] (c : CylinderHolder σ ℝ)
    (f : CylinderHolder σ F) : CylinderHolder σ F :=
  let b := mul_bound_aux (fun (r : ℝ) (v : F) => r • v)
    (fun r v => (norm_smul r v).le) add_smul smul_add c f
  ofBounds (continuous_bilin_eval (fun r (v : F) => r • v)
      (fun r v => (norm_smul r v).le) add_smul smul_add c.continuous_toFun f.continuous_toFun)
    _ _ (by positivity) (by positivity) b.1 b.2.1

/-- Continuous bilinear scalar multiplication `CylinderHolder σ ℝ →L[ℝ] CylinderHolder σ F →L[ℝ] CylinderHolder σ F`. -/
def cylSMulCLM [NormedSpace ℝ F] :
    CylinderHolder σ ℝ →L[ℝ] CylinderHolder σ F →L[ℝ] CylinderHolder σ F :=
  LinearMap.mkContinuous₂
    { toFun := fun c =>
        { toFun := cylSMulApply c
          map_add' := fun f₁ f₂ => by ext x; exact smul_add (c x) (f₁ x) (f₂ x)
          map_smul' := fun r f => by ext x; exact smul_comm (c x) r (f x) }
      map_add' := fun c₁ c₂ => by ext f x; exact add_smul (c₁ x) (c₂ x) (f x)
      map_smul' := fun r c => by ext f x; exact smul_assoc r (c x) (f x) }
    1 (fun c f => by
      let b := mul_bound_aux (fun (r : ℝ) (v : F) => r • v)
        (fun r v => (norm_smul r v).le) add_smul smul_add c f
      rw [one_mul]
      exact (norm_ofBounds_le _ _ _ (by positivity) (by positivity) b.1 b.2.1).trans b.2.2)

@[simp] theorem cylSMulCLM_apply [NormedSpace ℝ F] (c : CylinderHolder σ ℝ)
    (f : CylinderHolder σ F) (x : ↥cylinderClosure) :
    cylSMulCLM c f x = c x • f x := rfl

private def cylTensorCompApply {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : CylinderHolder σ (G →L[ℝ] H)) (B : CylinderHolder σ (E →L[ℝ] G)) :
    CylinderHolder σ (E →L[ℝ] H) :=
  let b := mul_bound_aux (fun (a : G →L[ℝ] H) (b : E →L[ℝ] G) => a.comp b)
    ContinuousLinearMap.opNorm_comp_le ContinuousLinearMap.add_comp
    ContinuousLinearMap.comp_add A B
  ofBounds (continuous_bilin_eval (fun (a : G →L[ℝ] H) (b : E →L[ℝ] G) => a.comp b)
      ContinuousLinearMap.opNorm_comp_le ContinuousLinearMap.add_comp
      ContinuousLinearMap.comp_add A.continuous_toFun B.continuous_toFun)
    _ _ (by positivity) (by positivity) b.1 b.2.1

/-- Continuous bilinear tensor-composition `(A, B) ↦ (x ↦ A x ∘L B x)` on `CylinderHolder σ`. -/
def cylTensorCompCLM {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] :
    CylinderHolder σ (G →L[ℝ] H) →L[ℝ] CylinderHolder σ (E →L[ℝ] G) →L[ℝ]
      CylinderHolder σ (E →L[ℝ] H) :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := cylTensorCompApply A
          map_add' := fun B₁ B₂ => by ext x v; exact map_add (A x) ((B₁ x) v) ((B₂ x) v)
          map_smul' := fun r B => by ext x v; exact map_smul (A x) r ((B x) v) }
      map_add' := fun A₁ A₂ => by ext B x v; rfl
      map_smul' := fun r A => by ext B x v; rfl }
    1 (fun A B => by
      let b := mul_bound_aux (fun (a : G →L[ℝ] H) (b : E →L[ℝ] G) => a.comp b)
        ContinuousLinearMap.opNorm_comp_le ContinuousLinearMap.add_comp
        ContinuousLinearMap.comp_add A B
      rw [one_mul]
      exact (norm_ofBounds_le _ _ _ (by positivity) (by positivity) b.1 b.2.1).trans b.2.2)

@[simp] theorem cylTensorCompCLM_apply {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : CylinderHolder σ (G →L[ℝ] H)) (B : CylinderHolder σ (E →L[ℝ] G))
    (x : ↥cylinderClosure) :
    cylTensorCompCLM A B x = (A x).comp (B x) := rfl

end CylinderHolder

end CylinderHolderDef

/-! ## Supported, O(2)-invariant, and zero-mean subspaces -/

section Subspaces

instance {k : ℕ} {α M : ℝ} : CompleteSpace (LineSupportedHolderProfile k α M) :=
  (isClosed_lineSupportedHolderSubmodule k α M).completeSpace_coe

/-- Pointwise evaluation `f ↦ f x` is continuous on `CylinderHolder`. -/
theorem continuous_eval (σ : ℝ) (F : Type*) [NormedAddCommGroup F] (x : ↥cylinderClosure) :
    Continuous (fun f : CylinderHolder σ F => f x) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun {g} hg => ?_⟩
  rw [dist_eq_norm] at hg ⊢
  simpa [CylinderHolder.coe_sub] using ((g - f).norm_apply_le x).trans_lt hg

variable (σ M : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `C^σ` functions on `cylinderClosure` vanishing for `z ∉ [-(M+1), M+1]`. -/
def cylinderSupportedSubmodule : Submodule ℝ (CylinderHolder σ F) where
  carrier := {f | ∀ x : ↥cylinderClosure, x.1 2 ∉ Icc (-(M + 1)) (M + 1) → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' a f hf x hx := by simp [hf x hx]

theorem isClosed_cylinderSupportedSubmodule :
    IsClosed (cylinderSupportedSubmodule σ M F : Set (CylinderHolder σ F)) := by
  have heq : (cylinderSupportedSubmodule σ M F : Set (CylinderHolder σ F)) =
      ⋂ x : {x : ↥cylinderClosure // x.1.1 2 ∉ Icc (-(M + 1)) (M + 1)},
        {f | f x.1 = 0} := by
    ext f
    change (∀ x : ↥cylinderClosure, x.1 2 ∉ Icc (-(M + 1)) (M + 1) → f x = 0) ↔
      f ∈ ⋂ x : {x : ↥cylinderClosure // x.1.1 2 ∉ Icc (-(M + 1)) (M + 1)}, {f | f x.1 = 0}
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h x => h x.1 x.2, fun h x hx => h ⟨x, hx⟩⟩
  rw [heq]
  exact isClosed_iInter fun x => isClosed_eq (continuous_eval σ F x.1) continuous_const

abbrev CylinderSupportedHolder (σ M : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(cylinderSupportedSubmodule σ M F)

instance [CompleteSpace F] : CompleteSpace (CylinderSupportedHolder σ M F) :=
  (isClosed_cylinderSupportedSubmodule σ M F).completeSpace_coe

/-- `O(2)`-invariant supported scalar `C^σ` functions on `cylinderClosure`. -/
def cylinderO2Submodule : Submodule ℝ (CylinderSupportedHolder σ M ℝ) where
  carrier := {f |
    (∀ (φ : ℝ) (x : ↥cylinderClosure),
      f.val ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩ = f.val x) ∧
    (∀ (x : ↥cylinderClosure),
      f.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ = f.val x)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun φ x => by
        change f.val ⟨rotateCartesian φ x.1, _⟩ + g.val ⟨rotateCartesian φ x.1, _⟩ =
          f.val x + g.val x
        rw [hf.1 φ x, hg.1 φ x],
     fun x => by
        change f.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩ +
          g.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩ = f.val x + g.val x
        rw [hf.2 x, hg.2 x]⟩
  smul_mem' a f hf :=
    ⟨fun φ x => by
        change a * f.val ⟨rotateCartesian φ x.1, _⟩ = a * f.val x
        rw [hf.1 φ x],
     fun x => by
        change a * f.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩ = a * f.val x
        rw [hf.2 x]⟩

theorem isClosed_cylinderO2Submodule :
    IsClosed (cylinderO2Submodule σ M : Set (CylinderSupportedHolder σ M ℝ)) := by
  have heq : (cylinderO2Submodule σ M : Set (CylinderSupportedHolder σ M ℝ)) =
      (⋂ p : ℝ × ↥cylinderClosure,
        {f | f.val ⟨rotateCartesian p.1 p.2.1, rotateCartesian_mem_cylinderClosure p.1 p.2.2⟩ =
          f.val p.2}) ∩
      (⋂ x : ↥cylinderClosure,
        {f | f.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ =
          f.val x}) := by
    ext f
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Prod.forall]
    rfl
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter fun p => isClosed_eq ((continuous_eval σ ℝ _).comp continuous_subtype_val)
      ((continuous_eval σ ℝ p.2).comp continuous_subtype_val)
  · exact isClosed_iInter fun x => isClosed_eq ((continuous_eval σ ℝ _).comp continuous_subtype_val)
      ((continuous_eval σ ℝ x).comp continuous_subtype_val)

abbrev CylinderO2Scalar (σ M : ℝ) := ↥(cylinderO2Submodule σ M)

instance : CompleteSpace (CylinderO2Scalar σ M) :=
  (isClosed_cylinderO2Submodule σ M).completeSpace_coe

/-- Supported `C^σ` scalar functions on `ℝ` with zero axial integral (`∫ z, g z = 0`). -/
def zeroMeanLineSupportedSubmodule (σ M : ℝ) :
    Submodule ℝ (LineSupportedHolderProfile 0 σ (M + 1)) where
  carrier := {g | (∫ z : ℝ, g.onReal z) = 0}
  zero_mem' := by simp [LineSupportedHolderProfile.onReal]
  add_mem' {f g} hf hg := by
    let B : ℝ := max (M + 1) 0
    have hInt (u : LineSupportedHolderProfile 0 σ (M + 1)) : Integrable u.onReal := by
      have hOn : IntegrableOn u.onReal (Icc (-B) B) := u.val.contDiff.continuous.integrableOn_Icc
      have hInd : (Icc (-B) B).indicator u.onReal = u.onReal := by
        ext z
        by_cases hz : z ∈ Icc (-B) B
        · exact indicator_of_mem hz u.onReal
        · rw [indicator_of_notMem hz, u.zero_of_not_mem]
          intro hmem
          exact hz ⟨by linarith [le_max_left (M + 1) 0, hmem.1],
            by linarith [le_max_left (M + 1) 0, hmem.2]⟩
      rw [← hInd]
      exact (integrable_indicator_iff measurableSet_Icc).2 hOn
    change (∫ z : ℝ, f.onReal z + g.onReal z) = 0
    rw [integral_add (hInt f) (hInt g)]
    change (∫ z : ℝ, f.onReal z) + (∫ z : ℝ, g.onReal z) = 0
    rw [hf, hg, add_zero]
  smul_mem' a f hf := by
    have heq : (a • f).onReal = a • f.onReal := rfl
    change (∫ z : ℝ, (a • f).onReal z) = 0
    rw [heq]
    change (∫ z : ℝ, a * f.onReal z) = 0
    rw [integral_const_mul]
    change a * (∫ z : ℝ, f.onReal z) = 0
    rw [hf, mul_zero]

theorem isClosed_zeroMeanLineSupportedSubmodule (σ M : ℝ) :
    IsClosed (zeroMeanLineSupportedSubmodule σ M : Set (LineSupportedHolderProfile 0 σ (M + 1))) := by
  let B : ℝ := max (M + 1) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hIntEq (g : LineSupportedHolderProfile 0 σ (M + 1)) :
      (∫ z : ℝ, g.onReal z) = ∫ z in Icc (-B) B, g.onReal z := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    funext z
    by_cases hz : z ∈ Icc (-B) B
    · exact (indicator_of_mem hz g.onReal).symm
    · rw [indicator_of_notMem hz, g.zero_of_not_mem]
      intro hmem
      exact hz ⟨by linarith [le_max_left (M + 1) 0, hmem.1],
        by linarith [le_max_left (M + 1) 0, hmem.2]⟩
  let φ : LineSupportedHolderProfile 0 σ (M + 1) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g => ∫ z in Icc (-B) B, g.onReal z
        map_add' := fun f g => by
          have h1 : IntegrableOn f.onReal (Icc (-B) B) := f.val.contDiff.continuous.integrableOn_Icc
          have h2 : IntegrableOn g.onReal (Icc (-B) B) := g.val.contDiff.continuous.integrableOn_Icc
          exact integral_add h1 h2
        map_smul' := fun a f => by
          change (∫ z in Icc (-B) B, a * f.onReal z) = a * ∫ z in Icc (-B) B, f.onReal z
          exact integral_const_mul a f.onReal }
      (2 * B) (fun g => by
        rw [Real.norm_eq_abs]
        have hBd : ∀ z ∈ Icc (-B) B, ‖g.onReal z‖ ≤ ‖g‖ := fun z _ => by
          rw [Real.norm_eq_abs]
          exact g.val.abs_apply_le z
        have hVol : volume.real (Icc (-B) B) = 2 * B := by
          rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
        calc
          |∫ z in Icc (-B) B, g.onReal z|
              ≤ ∫ z in Icc (-B) B, ‖g.onReal z‖ := abs_integral_le_integral_abs
          _ ≤ ∫ _z in Icc (-B) B, ‖g‖ :=
              setIntegral_mono_on (g.val.contDiff.continuous.norm.integrableOn_Icc)
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hBd
          _ = volume.real (Icc (-B) B) * ‖g‖ := by rw [setIntegral_const, smul_eq_mul]
          _ = (2 * B) * ‖g‖ := by rw [hVol])
  have heq : (zeroMeanLineSupportedSubmodule σ M : Set (LineSupportedHolderProfile 0 σ (M + 1))) =
      φ ⁻¹' {0} := by
    ext g
    change (∫ z : ℝ, g.onReal z) = 0 ↔ φ g = 0
    rw [hIntEq g]
    rfl
  rw [heq]
  exact isClosed_singleton.preimage φ.continuous

abbrev ZeroMeanLineSupportedHolder (σ M : ℝ) := ↥(zeroMeanLineSupportedSubmodule σ M)

instance : CompleteSpace (ZeroMeanLineSupportedHolder σ M) :=
  (isClosed_zeroMeanLineSupportedSubmodule σ M).completeSpace_coe

/-- The Banach space of linear Stokes data `(Φ, q, g_r, g_z)` on `Ω₁` supported in `|z| ≤ M + 1`. -/
abbrev Prop01DataSpace (σ M : ℝ) :=
  CylinderSupportedHolder σ M (Cartesian →L[ℝ] Cartesian) ×
  CylinderO2Scalar σ M ×
  LineSupportedHolderProfile 0 σ (M + 1) ×
  ZeroMeanLineSupportedHolder σ M

end Subspaces

/-! ## Coordinate profiles, line embeddings, and analytic power series -/

section CoordinatesAndLineEmbeddings

variable {σ M : ℝ}

/-- Transverse coordinate `x ↦ x i` (`i = 0, 1`) as a `CylinderHolder σ ℝ` of norm `≤ 3`. -/
def transverseCoord (i : Fin 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) : CylinderHolder σ ℝ :=
  let idx : Fin 3 := i.castSucc
  have hSup : ∀ x : ↥cylinderClosure, ‖x.1 idx‖ ≤ 1 := fun x => by
    have hx := (mem_cylinderClosure_iff x.1).mp x.2
    have hi : |x.1 idx| ≤ ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) i
      fin_cases i <;> simpa [idx, Real.norm_eq_abs] using h
    simpa [Real.norm_eq_abs] using hi.trans hx
  have hInc : ∀ x y : ↥cylinderClosure, ‖x.1 idx - y.1 idx‖ ≤ 2 * dist x.1 y.1 ^ σ := fun x y => by
    have hDiff : ‖x.1 idx - y.1 idx‖ ≤ dist x.1 y.1 := by
      rw [← PiLp.sub_apply, dist_eq_norm]
      exact PiLp.norm_apply_le (x.1 - y.1) idx
    have hB2 : ‖x.1 idx - y.1 idx‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hSup x, hSup y])
    by_cases hd : dist x.1 y.1 ≤ 1
    · have h1 := hDiff.trans (Real.self_le_rpow_of_le_one dist_nonneg hd hσ₁)
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num))
    · have h1 := Real.one_le_rpow (not_le.mp hd).le hσ₀
      exact hB2.trans (le_mul_of_one_le_right (by norm_num) h1)
  CylinderHolder.ofBounds ((EuclideanSpace.proj idx).continuous.comp continuous_subtype_val)
    1 2 zero_le_one (by norm_num) hSup hInc

@[simp] theorem transverseCoord_apply (i : Fin 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (x : ↥cylinderClosure) :
    transverseCoord i hσ₀ hσ₁ x = x.1 i.castSucc := rfl

theorem norm_transverseCoord_le (i : Fin 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖transverseCoord i hσ₀ hσ₁‖ ≤ 3 := by
  unfold transverseCoord
  exact (CylinderHolder.norm_ofBounds_le _ 1 2 zero_le_one (by norm_num) _ _).trans_eq (by norm_num)

private def lineToCylinderVal (hσ₀ : 0 ≤ σ) (f : LineHolderProfile 0 σ) : CylinderHolder σ ℝ :=
  CylinderHolder.ofBounds
    (f.contDiff.continuous.comp ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val))
    ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
    (fun x => by simpa [Real.norm_eq_abs] using f.abs_apply_le (x.1 2))
    (fun x y => by
      have hInc := f.abs_topJet_sub_le (x.1 2) (y.1 2)
      rw [iteratedDeriv_zero] at hInc
      have hDist : |x.1 2 - y.1 2| ≤ dist x.1 y.1 := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
        exact PiLp.norm_apply_le (x.1 - y.1) (2 : Fin 3)
      simpa [Real.norm_eq_abs] using hInc.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hDist hσ₀) (norm_nonneg f)))

/-- Pull back a `LineHolderProfile 0 σ` along the axial coordinate `x ↦ x 2`. -/
def lineToCylinder (hσ₀ : 0 ≤ σ) : LineHolderProfile 0 σ →L[ℝ] CylinderHolder σ ℝ :=
  LinearMap.mkContinuous
    { toFun := lineToCylinderVal hσ₀
      map_add' := fun f g => by ext x; simp [lineToCylinderVal]
      map_smul' := fun r f => by ext x; simp [lineToCylinderVal] }
    2 (fun f => by
      change ‖lineToCylinderVal hσ₀ f‖ ≤ 2 * ‖f‖
      exact (CylinderHolder.norm_ofBounds_le _ ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f) _ _).trans_eq
        (by ring))

@[simp] theorem lineToCylinder_apply (hσ₀ : 0 ≤ σ) (f : LineHolderProfile 0 σ)
    (x : ↥cylinderClosure) :
    lineToCylinder hσ₀ f x = f.onReal (x.1 2) := rfl

/-- Embed `LineSupportedHolderProfile 0 σ (M + 1)` into `CylinderSupportedHolder σ M ℝ`. -/
def lineSupportedToCylinder (hσ₀ : 0 ≤ σ) :
    LineSupportedHolderProfile 0 σ (M + 1) →L[ℝ] CylinderSupportedHolder σ M ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨lineToCylinder hσ₀ f.val, fun x hx => by
        change f.onReal (x.1 2) = 0
        exact f.zero_of_not_mem hx⟩
      map_add' := fun f g => by ext x; simp
      map_smul' := fun r f => by ext x; simp }
    2 (fun f => by
      change ‖lineToCylinder hσ₀ f.val‖ ≤ 2 * ‖f‖
      have h : ‖lineToCylinder hσ₀‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
      exact ((lineToCylinder hσ₀).le_opNorm f.val).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

@[simp] theorem lineSupportedToCylinder_apply (hσ₀ : 0 ≤ σ)
    (f : LineSupportedHolderProfile 0 σ (M + 1)) (x : ↥cylinderClosure) :
    (lineSupportedToCylinder hσ₀ f).val x = f.onReal (x.1 2) := rfl

end CoordinatesAndLineEmbeddings

/-! ## Binomial power series and inverse bounds in complete normed algebras -/

section PowerSeriesBounds

/-- Formal binomial series `∑ (a choose n) u^n` in a commutative normed algebra `A`. -/
noncomputable def algebraBinomialSeries (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    (a : ℝ) : FormalMultilinearSeries ℝ A A :=
  fun n => Ring.choose a n • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A

theorem norm_algebraBinomialSeries_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] (a : ℝ) (n : ℕ) :
    ‖algebraBinomialSeries A a n‖ ≤ |Ring.choose a n| := by
  rw [algebraBinomialSeries, norm_smul, Real.norm_eq_abs]
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A‖ ≤ 1 := by
    have hle := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℝ) (n := n) (A := A)
    simp only [norm_one, max_self] at hle
    exact hle
  exact mul_le_of_le_one_right (abs_nonneg _) hmk

private theorem norm_binomialSeries_real_le (a : ℝ) (n : ℕ) :
    ‖binomialSeries ℝ a n‖ ≤ |Ring.choose a n| := by
  have hEq : binomialSeries ℝ a n = algebraBinomialSeries ℝ a n := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [binomialSeries_apply]
    simp [algebraBinomialSeries, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [hEq]
  exact norm_algebraBinomialSeries_le a n

/-- Summability of `|Ring.choose a n| * r^n` for `0 ≤ r < 1`. -/
theorem summable_abs_ringChoose_mul_pow (a : ℝ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => |Ring.choose a n| * r ^ n) := by
  have hr_eq : ((‖r‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    calc
      ((‖r‖₊ : ℝ≥0) : ℝ≥0∞) = ‖r‖ₑ := rfl
      _ = ENNReal.ofReal r := by rw [← ofReal_norm, Real.norm_of_nonneg hr₀]
  have hRad : ((‖r‖₊ : ℝ≥0) : ℝ≥0∞) < (binomialSeries ℝ a).radius := by
    rw [hr_eq]
    exact (ENNReal.ofReal_lt_one.mpr hr₁).trans_le binomialSeries_radius_ge_one
  have hSum := (binomialSeries ℝ a).summable_norm_mul_pow hRad
  have hEq (n : ℕ) : ‖binomialSeries ℝ a n‖ = |Ring.choose a n| := by
    apply le_antisymm (norm_binomialSeries_real_le a n)
    have h1 := (binomialSeries ℝ a n).le_opNorm (fun _ => (1 : ℝ))
    rw [binomialSeries_apply] at h1
    simpa using h1
  refine hSum.congr fun n => ?_
  rw [hEq n, coe_nnnorm, Real.norm_of_nonneg hr₀]

/-- `1 ≤ radius` for `algebraBinomialSeries A a` on any complete `NormedCommRing`. -/
theorem one_le_radius_algebraBinomialSeries {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] (a : ℝ) :
    1 ≤ (algebraBinomialSeries A a).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr
  have hr₀_lt : r.toReal < 1 := (ENNReal.lt_ofReal_iff_toReal_lt hrtop).mp (by
    simpa [ENNReal.ofReal_one] using hr)
  have hSum := summable_abs_ringChoose_mul_pow a ENNReal.toReal_nonneg hr₀_lt
  obtain ⟨C, hC⟩ := hSum.tendsto_atTop_zero.bddAbove_range
  rw [← ENNReal.coe_toNNReal hrtop]
  refine FormalMultilinearSeries.le_radius_of_bound (algebraBinomialSeries A a) (r := r.toNNReal)
    C fun n => ?_
  have hn := (mul_le_mul_of_nonneg_right (norm_algebraBinomialSeries_le (A := A) a n)
    (pow_nonneg ENNReal.toReal_nonneg n)).trans (hC ⟨n, rfl⟩)
  exact hn

/-- Pointwise binomial power `(1 + u x)^a` inside `CylinderHolder σ ℝ` for `‖u‖ < 1`. -/
noncomputable def oneAddRpow {σ : ℝ} (a : ℝ) (u : CylinderHolder σ ℝ) : CylinderHolder σ ℝ :=
  (algebraBinomialSeries (CylinderHolder σ ℝ) a).sum u

theorem oneAddRpow_hasFPowerSeriesOnBall {σ : ℝ} (a : ℝ) :
    HasFPowerSeriesOnBall (oneAddRpow (σ := σ) a)
      (algebraBinomialSeries (CylinderHolder σ ℝ) a) 0 1 where
  r_le := one_le_radius_algebraBinomialSeries a
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [zero_add]
    exact (algebraBinomialSeries (CylinderHolder σ ℝ) a).hasSum (by
      exact (Metric.mem_eball.mp hy).trans_le (one_le_radius_algebraBinomialSeries a))

theorem oneAddRpow_analyticOnNhd {σ : ℝ} (a : ℝ) :
    AnalyticOnNhd ℝ (oneAddRpow (σ := σ) a) (Metric.ball 0 1) :=
  fun _ hx => (oneAddRpow_hasFPowerSeriesOnBall a).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact Metric.mem_ball.mp hx |> fun h => by simpa [dist_zero_right] using h)

theorem oneAddRpow_apply {σ : ℝ} (a : ℝ) {u : CylinderHolder σ ℝ} (hu : ‖u‖ < 1)
    (x : ↥cylinderClosure) :
    oneAddRpow a u x = (1 + u x) ^ a := by
  let ev : CylinderHolder σ ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun f => by
        change |f x| ≤ 1 * ‖f‖
        simpa [one_mul, Real.norm_eq_abs] using f.norm_apply_le x)
  have hev_pow (n : ℕ) :
      ev ((algebraBinomialSeries (CylinderHolder σ ℝ) a n) fun _ => u) =
        Ring.choose a n * (u x) ^ n := by
    change (Ring.choose a n • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n (CylinderHolder σ ℝ)
      fun _ => u)) x = _
    rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
    have hpow : ∀ k : ℕ, (u ^ k) x = (u x) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => simp [pow_succ, ih]
    change Ring.choose a n * (u ^ n) x = _
    rw [hpow n]
  have hu_eb : u ∈ Metric.eball (0 : CylinderHolder σ ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hu
  have hSumA : HasSum (fun n : ℕ => algebraBinomialSeries (CylinderHolder σ ℝ) a n fun _ => u)
      (oneAddRpow a u) := by
    simpa only [zero_add] using (oneAddRpow_hasFPowerSeriesOnBall a).hasSum hu_eb
  have hSumR1 : HasSum (fun n : ℕ => Ring.choose a n * (u x) ^ n) ((oneAddRpow a u) x) := by
    have hMap := hSumA.map ev ev.continuous
    refine hMap.congr_fun fun n => ?_
    exact (hev_pow n).symm
  have hux : u x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact (u.norm_apply_le x).trans_lt hu
  have hSumR2 : HasSum (fun n : ℕ => Ring.choose a n * (u x) ^ n) ((1 + u x) ^ a) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hux
    rw [zero_add] at h
    refine h.congr_fun fun n => ?_
    change Ring.choose a n * u x ^ n = (binomialSeries ℝ a n) (fun _ => u x)
    rw [binomialSeries_apply]
    simp
  exact hSumR1.unique hSumR2

/-- Majorant derivative bound on `closedBall 0 (1 / 2)` for any `HasFPowerSeriesOnBall f p 0 1`
in a complete space whose coefficient norms are dominated by `‖q n‖` for a scalar power series `q`
of radius `≥ 1`. The resulting bound depends only on `q` and `m`, NOT on `E` or `F`. -/
theorem norm_iteratedFDeriv_le_of_majorant
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    (hp : HasFPowerSeriesOnBall f p 0 1) (q : FormalMultilinearSeries ℝ ℝ ℝ) (hq : 1 ≤ q.radius)
    (hpq : ∀ n : ℕ, ‖p n‖ ≤ ‖q n‖) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖iteratedFDeriv ℝ m f u‖ ≤ C := by
  let S_idx := Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }
  have hlt : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < q.radius :=
    (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1).trans_le hq
  have hSummNN : Summable fun s : S_idx => ‖q (m + s.1)‖₊ * (1 / 2 : ℝ≥0) ^ s.1 :=
    q.changeOriginSeries_summable_aux₂ hlt m
  have hSumm : Summable fun s : S_idx => (‖q (m + s.1)‖₊ : ℝ) * (1 / 2 : ℝ) ^ s.1 :=
    (NNReal.summable_coe.mpr hSummNN).congr fun s => by push_cast; rfl
  let M_ser : ℝ := ∑' s : S_idx, (‖q (m + s.1)‖₊ : ℝ) * (1 / 2 : ℝ) ^ s.1
  have hM_ser : 0 ≤ M_ser := tsum_nonneg fun _ => by positivity
  refine ⟨(Nat.factorial m : ℝ) * M_ser, mul_nonneg (Nat.cast_nonneg _) hM_ser, ?_⟩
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
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM_ser)
  intro v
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
    _ ≤ ((Nat.factorial m : ℝ) * M_ser) * ∏ i, ‖v i‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hTermBound (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          (Nat.cast_nonneg _)

/-- Uniform derivative bound on `closedBall 0 (1 / 2)` for `oneAddRpow a`,
independent of `σ`. -/
theorem norm_iteratedFDeriv_oneAddRpow_le {σ : ℝ} (a : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Metric.closedBall (0 : CylinderHolder σ ℝ) (1 / 2),
      ‖iteratedFDeriv ℝ m (oneAddRpow a) u‖ ≤ C :=
  norm_iteratedFDeriv_le_of_majorant (oneAddRpow_hasFPowerSeriesOnBall a)
    (binomialSeries ℝ a) binomialSeries_radius_ge_one (fun n => by
      have h := norm_algebraBinomialSeries_le (A := CylinderHolder σ ℝ) a n
      have hq : |Ring.choose a n| ≤ ‖binomialSeries ℝ a n‖ := by
        have h1 := (binomialSeries ℝ a n).le_opNorm (fun _ => (1 : ℝ))
        rw [binomialSeries_apply] at h1
        simpa using h1
      exact h.trans hq) m

/-- Uniform derivative bound on `closedBall 0 (1 / 2)` for `T ↦ Ring.inverse (1 + T)`
in any nontrivial complete normed algebra `A` with `‖1‖ = 1` (e.g. `Y →L[ℝ] Y`). -/
theorem norm_iteratedFDeriv_ringInverse_one_add_le
    (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
    [Nontrivial A] (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Metric.closedBall (0 : A) (1 / 2),
      ‖iteratedFDeriv ℝ m (fun x : A => Ring.inverse (1 + x)) T‖ ≤ C :=
  norm_iteratedFDeriv_le_of_majorant (hasFPowerSeriesOnBall_inverse_one_add ℝ A)
    (formalMultilinearSeries_geometric ℝ ℝ)
    (one_le_formalMultilinearSeries_geometric_radius ℝ ℝ)
    (fun n => by
      rw [alternatingGeometricSeries_apply_norm]
      simp [formalMultilinearSeries_geometric_eq_ofScalars]) m

end PowerSeriesBounds

end

end DropFormation.Manuscript.AppC.Prop01CylinderHolder
