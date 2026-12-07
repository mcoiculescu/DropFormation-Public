import DropFormation.Manuscript.S01.Theorem01ExteriorSpaces
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma03HolderProduct
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01Perturbation
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Analytic Pulled-Back Stokes Operator for Exterior Smoothing

Constructs the pulled-back augmented Stokes operator and capillary load on the
fixed unit cylinder `Ω₁` for the diffeomorphism
`Φ_{a,v,ψ}(y, z) = (v(z) y⊥, z + a ψ(z))`, proves joint real-analyticity at
`(0, v₀, ψ₀)` (`v₀ > 0`) using `Theorem01ExteriorSpaces`, proves invertibility at
`(0, v₀, ψ₀)` from `S07.Lemma02Statement.statement` (`m = 0`), applies
`AppC.Prop01Perturbation.analyticAt_perturbedInverse`, and upgrades the resulting
conjugated kinematic velocity to an analytic map into `LittleHolder L 2 α`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.S01.Theorem01ExteriorOperator

open ContinuousLinearMap Filter MeasureTheory Metric Set
open DropFormation.Manuscript.AppC.Prop01CylinderHolder
open DropFormation.Manuscript.AppC.Prop01GraphBoundary (normalFactor wallParam)
open DropFormation.Manuscript.AppC.Prop01Perturbation
open DropFormation.Manuscript.S07.Lemma02Statement
open S07.Prop01AxialDerivative
open S07.Lemma03HolderProduct
open Theorem01ExteriorSpaces
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

abbrev Tensor := Cartesian →L[ℝ] Cartesian
abbrev Param (L α : ℝ) := ℝ × LittleHolder L 3 α × LittleHolder L 3 α

/-! ## Section 1: Analytic codomain restriction for operator-valued maps -/

/-- Closedness of the submodule of `X →L[ℝ] Y` mapping into a closed submodule `S ⊆ Y`. -/
theorem isClosed_clm_mapsInto {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ Y) (hS : IsClosed (S : Set Y)) :
    IsClosed ({T : X →L[ℝ] Y | ∀ x : X, T x ∈ S} : Set (X →L[ℝ] Y)) := by
  have hEq : ({T : X →L[ℝ] Y | ∀ x : X, T x ∈ S} : Set (X →L[ℝ] Y)) =
      ⋂ x : X, (fun T : X →L[ℝ] Y => T x) ⁻¹' (S : Set Y) := by
    ext T; simp
  rw [hEq]
  exact isClosed_iInter fun x => hS.preimage (ContinuousLinearMap.apply ℝ Y x).continuous

/-- Analyticity of codomain restriction for `CLM`-valued maps into a subspace embedded
isometrically into `Y`. -/
theorem analyticAt_clm_codRestrict_isometry {E X Y₀ Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (coeY : Y₀ →L[ℝ] Y) (hNorm : ∀ y : Y₀, ‖y‖ = ‖coeY y‖)
    (hInj : Function.Injective coeY)
    (S : Submodule ℝ Y) (hS : IsClosed (S : Set Y))
    (mkY : ∀ y : Y, y ∈ (S : Set Y) → Y₀)
    (hMkY : ∀ y hy, coeY (mkY y hy) = y)
    {G : E → (X →L[ℝ] Y)} {x₀ : E} (hG : AnalyticAt ℝ G x₀)
    (hMem : ∀ᶠ x in 𝓝 x₀, ∀ v : X, G x v ∈ (S : Set Y))
    {H : E → (X →L[ℝ] Y₀)} (hH : ∀ᶠ x in 𝓝 x₀, ∀ v : X, coeY (H x v) = G x v) :
    AnalyticAt ℝ H x₀ := by
  let S_op : Submodule ℝ (X →L[ℝ] Y) :=
    { carrier := {T : X →L[ℝ] Y | ∀ v : X, T v ∈ S}
      zero_mem' := fun _ => S.zero_mem
      add_mem' := fun {T₁ T₂} h1 h2 v => S.add_mem (h1 v) (h2 v)
      smul_mem' := fun r T hT v => S.smul_mem r (hT v) }
  have hS_op : IsClosed (S_op : Set (X →L[ℝ] Y)) := isClosed_clm_mapsInto S hS
  let coeOp : (X →L[ℝ] Y₀) →L[ℝ] (X →L[ℝ] Y) :=
    ({ toFun := fun T => coeY.comp T
       map_add' := fun _ _ => ContinuousLinearMap.ext fun v => map_add coeY _ _
       map_smul' := fun r _ => ContinuousLinearMap.ext fun v => map_smul coeY r _ } :
        (X →L[ℝ] Y₀) →ₗ[ℝ] (X →L[ℝ] Y)).mkContinuous 1 fun T => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖coeY (T v)‖ ≤ 1 * ‖T‖ * ‖v‖
      rw [← hNorm (T v), one_mul]
      exact T.le_opNorm v
  have hCoeNorm : ∀ T : X →L[ℝ] Y₀, ‖T‖ = ‖coeOp T‖ := fun T => by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      rw [hNorm (T v)]
      exact (coeOp T).le_opNorm v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      change ‖coeY (T v)‖ ≤ ‖T‖ * ‖v‖
      rw [← hNorm (T v)]
      exact T.le_opNorm v
  have hCoeInj : Function.Injective coeOp := fun T₁ T₂ hT =>
    ContinuousLinearMap.ext fun v => hInj (congrArg (fun f => f v) hT)
  let mkOp : ∀ T : X →L[ℝ] Y, T ∈ (S_op : Set (X →L[ℝ] Y)) → (X →L[ℝ] Y₀) := fun T hT =>
    { toFun := fun v => mkY (T v) (hT v)
      map_add' := fun v₁ v₂ => hInj (by simp only [hMkY, map_add])
      map_smul' := fun r v => hInj (by simp only [hMkY, map_smul, RingHom.id_apply])
      cont := by
        rw [Metric.continuous_iff]
        intro v ε hε
        obtain ⟨δ, hδ, hCont⟩ := Metric.continuous_iff.mp T.continuous v ε hε
        refine ⟨δ, hδ, fun {w} hw => ?_⟩
        rw [dist_eq_norm, hNorm, map_sub coeY, hMkY, hMkY]
        simpa only [dist_eq_norm] using hCont w hw }
  have hMkOp : ∀ T hT, coeOp (mkOp T hT) = T := fun T hT =>
    ContinuousLinearMap.ext fun v => hMkY (T v) (hT v)
  have hMkCont : ∀ {n : ℕ} {f : (Fin n → E) → (X →L[ℝ] Y)}
      (_hf : Continuous f) (hfMem : ∀ t, f t ∈ (S_op : Set (X →L[ℝ] Y))),
      Continuous fun t => mkOp (f t) (hfMem t) := by
    intro n f hf hfMem
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨δ, hδ, hCont⟩ := Metric.continuous_iff.mp hf t ε hε
    refine ⟨δ, hδ, fun {s} hs => ?_⟩
    rw [dist_eq_norm, hCoeNorm, map_sub coeOp, hMkOp, hMkOp]
    simpa only [dist_eq_norm] using hCont s hs
  exact analyticAt_codRestrict_closedSubmodule_via S_op hS_op coeOp hCoeNorm hCoeInj
    mkOp hMkOp hMkCont hG hMem (hH.mono fun x hx => ContinuousLinearMap.ext fun v => hx v)

/-! ## Section 2: Coordinate functions, `Cyl1` algebra, and inverse Jacobian entries -/

def fin2ToFin3 (i : Fin 2) : Fin 3 := ⟨i.1, by omega⟩

private theorem abs_coord_le_one {i : Fin 2} {x : ↥cylinderClosure} :
    |(x.1 (fin2ToFin3 i) : ℝ)| ≤ 1 := by
  have hx := x.2
  rw [mem_cylinderClosure_iff] at hx
  have hC : |(x.1 (fin2ToFin3 i) : ℝ)| ≤ ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
    have h1 := PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) i
    fin_cases i <;> simpa [fin2ToFin3, Real.norm_eq_abs] using h1
  exact hC.trans hx

/-- Transverse coordinate function `y ↦ y i` (`i = 0, 1`) in `Cyl1 L α ℝ`. -/
def yCoordCyl1 (L α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (i : Fin 2) : Cyl1 L α ℝ :=
  let pr : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (fin2ToFin3 i)
  let hPr : ‖pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, Real.norm_eq_abs]
    change |w (fin2ToFin3 i)| ≤ ‖w‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) w (fin2ToFin3 i)
  let v0 : PeriodicCyl0 L α ℝ :=
    ⟨CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => pr x.1)
      (pr.continuous.comp continuous_subtype_val) 1 2 zero_le_one (by norm_num)
      (fun x => by
        rw [Real.norm_eq_abs]
        exact abs_coord_le_one (i := i) (x := x))
      (fun x y => by
        rw [← map_sub]
        by_cases hd : dist x.1 y.1 ≤ 1
        · have hNorm : ‖pr (x.1 - y.1)‖ ≤ dist x.1 y.1 := by
            rw [dist_eq_norm]
            exact (pr.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hPr)
          have hPow : dist x.1 y.1 ≤ dist x.1 y.1 ^ α := by
            rcases eq_or_lt_of_le (dist_nonneg (x := x.1) (y := y.1)) with h0 | hPos
            · rw [← h0]; exact Real.rpow_nonneg le_rfl _
            · simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge hPos hd hα₁
          exact hNorm.trans (hPow.trans (le_mul_of_one_le_left
            (Real.rpow_nonneg dist_nonneg _) (by norm_num)))
        · have hNorm : ‖pr (x.1 - y.1)‖ ≤ 2 := by
            rw [map_sub]
            have hx1 : ‖pr x.1‖ ≤ 1 := by
              rw [Real.norm_eq_abs]; exact abs_coord_le_one (i := i) (x := x)
            have hy1 : ‖pr y.1‖ ≤ 1 := by
              rw [Real.norm_eq_abs]; exact abs_coord_le_one (i := i) (x := y)
            exact (norm_sub_le _ _).trans (by linarith)
          have hPow : (1 : ℝ) ≤ dist x.1 y.1 ^ α := Real.one_le_rpow (le_of_not_ge hd) hα₀
          nlinarith),
     fun x => by
      change (axialPeriodShift L x.1) (fin2ToFin3 i) = x.1 (fin2ToFin3 i)
      fin_cases i <;> simp [fin2ToFin3, axialPeriodShift_apply]⟩
  let d0 : PeriodicCyl0 L α (Cartesian →L[ℝ] ℝ) :=
    ⟨CylinderHolder.ofBounds (f := fun _ : ↥cylinderClosure => pr)
      continuous_const 1 0 zero_le_one le_rfl (fun _ => hPr) (fun _ _ => by simp),
     fun _ => rfl⟩
  ⟨⟨(v0, d0), fun x hx => by
    have hEq : v0.val.toCartesian =ᶠ[𝓝 x] (fun y : Cartesian => pr y) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
      rfl
    exact pr.hasFDerivAt.congr_of_eventuallyEq hEq⟩⟩

@[simp] theorem yCoordCyl1_val_apply {L α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (i : Fin 2)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (yCoordCyl1 L α hα₀ hα₁ i)).val x = x.1 (fin2ToFin3 i) := rfl

@[simp] theorem yCoordCyl1_0_val_apply {L α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (yCoordCyl1 L α hα₀ hα₁ 0)).val x = x.1 0 := rfl

@[simp] theorem yCoordCyl1_1_val_apply {L α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (yCoordCyl1 L α hα₀ hα₁ 1)).val x = x.1 1 := rfl

/-- Pointwise multiplication on `Cyl1 L α ℝ`. -/
def cyl1Mul (L α : ℝ) (f g : Cyl1 L α ℝ) : Cyl1 L α ℝ :=
  (SubspaceWrap.toSubLIE (periodicCyl1Submodule L α ℝ)).symm
    (cyl1Bilin L α (ContinuousLinearMap.mul ℝ ℝ) f.toSub g.toSub)

@[simp] theorem cyl1Mul_val_apply {L α : ℝ} (f g : Cyl1 L α ℝ) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (cyl1Mul L α f g)).val x =
      (cyl1Val L α ℝ f).val x * (cyl1Val L α ℝ g).val x := rfl

theorem analyticAt_cyl1Mul {L α : ℝ} (p₀ : Cyl1 L α ℝ × Cyl1 L α ℝ) :
    AnalyticAt ℝ (fun p : Cyl1 L α ℝ × Cyl1 L α ℝ => cyl1Mul L α p.1 p.2) p₀ :=
  analyticAt_bilinear (fun f g => cyl1Mul L α f g)
    (fun _ _ _ => SubspaceWrap.ext <| cyl1Bilin_add_left (ContinuousLinearMap.mul ℝ ℝ) _ _ _)
    (fun r _ _ => SubspaceWrap.ext <| cyl1Bilin_smul_left (ContinuousLinearMap.mul ℝ ℝ) r _ _)
    (fun _ _ _ => SubspaceWrap.ext <| cyl1Bilin_add_right (ContinuousLinearMap.mul ℝ ℝ) _ _ _)
    (fun r _ _ => SubspaceWrap.ext <| cyl1Bilin_smul_right (ContinuousLinearMap.mul ℝ ℝ) r _ _)
    (fun f g => cyl1Bilin_norm_le (ContinuousLinearMap.mul ℝ ℝ) f.toSub g.toSub) p₀

/-- Axial profile `v` lifted into `Cyl2 L α ℝ`. -/
def vCyl2 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl2 L α ℝ :=
  (axialCyl2CLM L α hL hα₀ hα₁).comp
    ((lowerAxialOrder (k := 2) hL hα₀ hα₁).comp
      ((ContinuousLinearMap.fst ℝ (LittleHolder L 3 α) (LittleHolder L 3 α)).comp
        (ContinuousLinearMap.snd ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α))))

/-- Axial profile `v` lifted into `Cyl1 L α ℝ`. -/
def vCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl1 L α ℝ :=
  (cyl2ToCyl1 L α ℝ).comp (vCyl2 L α hL hα₀ hα₁)

/-- First axial derivative `v'` lifted into `Cyl1 L α ℝ`. -/
def vpCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl1 L α ℝ :=
  (axialCyl1CLM L α hL hα₀ hα₁).comp
    ((lowerAxialOrder (k := 1) hL hα₀ hα₁).comp
      ((axialDerivative (k := 2)).comp
        ((ContinuousLinearMap.fst ℝ (LittleHolder L 3 α) (LittleHolder L 3 α)).comp
          (ContinuousLinearMap.snd ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α)))))

/-- Second axial derivative `v''` lifted into `Cyl1 L α ℝ`. -/
def vppCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl1 L α ℝ :=
  (axialCyl1CLM L α hL hα₀ hα₁).comp
    ((axialDerivative (k := 1)).comp
      ((axialDerivative (k := 2)).comp
        ((ContinuousLinearMap.fst ℝ (LittleHolder L 3 α) (LittleHolder L 3 α)).comp
          (ContinuousLinearMap.snd ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α)))))

/-- First derivative `ψ'` of the shift profile lifted into `Cyl1 L α ℝ`. -/
def psiDerivCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl1 L α ℝ :=
  (axialCyl1CLM L α hL hα₀ hα₁).comp
    ((lowerAxialOrder (k := 1) hL hα₀ hα₁).comp
      ((axialDerivative (k := 2)).comp
        ((ContinuousLinearMap.snd ℝ (LittleHolder L 3 α) (LittleHolder L 3 α)).comp
          (ContinuousLinearMap.snd ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α)))))

/-- Second derivative `ψ''` of the shift profile lifted into `Cyl1 L α ℝ`. -/
def psiDeriv2Cyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Param L α →L[ℝ] Cyl1 L α ℝ :=
  (axialCyl1CLM L α hL hα₀ hα₁).comp
    ((axialDerivative (k := 1)).comp
      ((axialDerivative (k := 2)).comp
        ((ContinuousLinearMap.snd ℝ (LittleHolder L 3 α) (LittleHolder L 3 α)).comp
          (ContinuousLinearMap.snd ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α)))))

/-- Axial Jacobian factor `Z'(z) = 1 + a ψ'(z)` in `Cyl1 L α ℝ`. -/
def zDerivCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    Cyl1 L α ℝ :=
  cyl1Const L α (1 : ℝ) + p.1 • psiDerivCyl1 L α hL hα₀ hα₁ p

@[simp] theorem vCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (vCyl1 L α hL hα₀ hα₁ p)).val x = liftCircle L p.2.1 (x.1 2) := rfl

@[simp] theorem vpCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (vpCyl1 L α hL hα₀ hα₁ p)).val x =
      deriv (liftCircle L p.2.1) (x.1 2) := by
  change liftCircle L (axialDerivative p.2.1) (x.1 2) = _
  rw [liftCircle_axialDerivative]

@[simp] theorem vppCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (vppCyl1 L α hL hα₀ hα₁ p)).val x =
      deriv (deriv (liftCircle L p.2.1)) (x.1 2) := by
  change liftCircle L (axialDerivative (axialDerivative p.2.1)) (x.1 2) = _
  rw [liftCircle_axialDerivative, liftCircle_axialDerivative]

@[simp] theorem zDerivCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (zDerivCyl1 L α hL hα₀ hα₁ p)).val x =
      1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2) := by
  change (1 : ℝ) + p.1 * liftCircle L (axialDerivative p.2.2) (x.1 2) = _
  rw [liftCircle_axialDerivative]

@[simp] theorem psiDeriv2Cyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (psiDeriv2Cyl1 L α hL hα₀ hα₁ p)).val x =
      deriv (deriv (liftCircle L p.2.2)) (x.1 2) := by
  change liftCircle L (axialDerivative (axialDerivative p.2.2)) (x.1 2) = _
  rw [liftCircle_axialDerivative, liftCircle_axialDerivative]

theorem analyticAt_zDerivCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p₀ : Param L α) : AnalyticAt ℝ (zDerivCyl1 L α hL hα₀ hα₁) p₀ :=
  analyticAt_const.add
    (((ContinuousLinearMap.fst ℝ ℝ (LittleHolder L 3 α × LittleHolder L 3 α)).analyticAt p₀).smul
      ((psiDerivCyl1 L α hL hα₀ hα₁).analyticAt p₀))

/-- Positive lower bound on `ℝ` for any positive continuous `L`-periodic profile. -/
theorem exists_pos_lower_bound_of_littleHolder {L α : ℝ} {k : ℕ} (hL : 0 < L)
    (v₀ : LittleHolder L k α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    ∃ c₀ > 0, ∀ z : ℝ, c₀ ≤ liftCircle L v₀ z := by
  obtain ⟨zmin, _, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
    v₀.val.property.1.continuous.continuousOn
  refine ⟨liftCircle L v₀ zmin, hv₀ (zmin : AddCircle L), fun z => ?_⟩
  let r := toIcoMod hL 0 z
  have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
  have hPer : liftCircle L v₀ z = liftCircle L v₀ r := by
    have hEq := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    conv_lhs => rw [← hEq]
    exact (liftCircle_periodic v₀.val.val).zsmul (toIcoDiv hL 0 z) r
  rw [hPer]
  exact hzmin hr

/-! ### `O(2)` symmetries on `cylinderClosure` and `Cyl1` derivatives -/

private def rotEquiv (θ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  AppB.Lemma01OrthogonalAction.rotation (θ : Real.Angle)

private def refEquiv : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  AppB.Lemma01OrthogonalAction.reflection

private theorem rotEquiv_apply (θ : ℝ) (x : Cartesian) :
    rotEquiv θ x = rotateCartesian θ x := by
  ext i; fin_cases i <;>
    simp [rotEquiv, AppB.Lemma01OrthogonalAction.rotation_real, rotateCartesian]

private theorem refEquiv_apply (x : Cartesian) :
    refEquiv x = WithLp.toLp 2 ![x 0, -x 1, x 2] := by
  ext i; fin_cases i <;> simp [refEquiv, AppB.Lemma01OrthogonalAction.reflection_apply]

private theorem rotEquiv_mem_tube {θ : ℝ} {x : Cartesian} (hx : x ∈ cylinderTube) :
    rotEquiv θ x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(rotEquiv θ x) 0, (rotEquiv θ x) 1] : Transverse)‖ < 1
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 at hx
  have hSq : ‖(WithLp.toLp 2 ![(rotEquiv θ x) 0, (rotEquiv θ x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp only [rotEquiv_apply, rotateCartesian, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hEq : ‖(WithLp.toLp 2 ![(rotEquiv θ x) 0, (rotEquiv θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hEq]

private theorem refEquiv_mem_tube {x : Cartesian} (hx : x ∈ cylinderTube) :
    refEquiv x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(refEquiv x) 0, (refEquiv x) 1] : Transverse)‖ < 1
  change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 at hx
  have hSq : ‖(WithLp.toLp 2 ![(refEquiv x) 0, (refEquiv x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp [refEquiv_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hEq : ‖(WithLp.toLp 2 ![(refEquiv x) 0, (refEquiv x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hEq]

private theorem rotEquiv_mem_closure (θ : ℝ) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    rotEquiv θ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hSq : ‖(WithLp.toLp 2 ![(rotEquiv θ x) 0, (rotEquiv θ x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp only [rotEquiv_apply, rotateCartesian, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hEq : ‖(WithLp.toLp 2 ![(rotEquiv θ x) 0, (rotEquiv θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hEq]

private theorem refEquiv_mem_closure {x : Cartesian} (hx : x ∈ cylinderClosure) :
    refEquiv x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hSq : ‖(WithLp.toLp 2 ![(refEquiv x) 0, (refEquiv x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    simp [refEquiv_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hEq : ‖(WithLp.toLp 2 ![(refEquiv x) 0, (refEquiv x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  rwa [hEq]

private theorem eqOn_cylinderClosure_of_eqOn_tube {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Cartesian → E}
    (hf : ContinuousOn f cylinderClosure) (hg : ContinuousOn g cylinderClosure)
    (hTube : EqOn f g cylinderTube) : EqOn f g cylinderClosure := by
  intro x hx
  have hxCl : x ∈ closure cylinderTube := hx
  have : (𝓝[cylinderTube] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxCl
  have hT1 : Tendsto f (𝓝[cylinderTube] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hT2 : Tendsto g (𝓝[cylinderTube] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact tendsto_nhds_unique_of_eventuallyEq hT1 hT2
    (eventually_of_mem self_mem_nhdsWithin fun y hy => hTube hy)

private theorem cyl1Deriv_equiv_of_isometry {L α : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Cartesian →L[ℝ] Cartesian) (S : F →L[ℝ] F)
    (hTube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hCl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (u : Cyl1 L α F)
    (hVal : ∀ x : ↥cylinderClosure, (cyl1Val L α F u).val ⟨T x.1, hCl x.1 x.2⟩ =
      S ((cyl1Val L α F u).val x)) :
    ∀ x : ↥cylinderClosure, ∀ v : Cartesian,
      (cyl1Deriv L α F u).val ⟨T x.1, hCl x.1 x.2⟩ (T v) =
        S ((cyl1Deriv L α F u).val x v) := by
  classical
  let Lhs : Cartesian → (Cartesian →L[ℝ] F) := fun x =>
    if hx : x ∈ cylinderClosure then
      ((cyl1Deriv L α F u).val ⟨T x, hCl x hx⟩).comp T
    else 0
  let Rhs : Cartesian → (Cartesian →L[ℝ] F) := fun x =>
    if hx : x ∈ cylinderClosure then
      S.comp ((cyl1Deriv L α F u).val ⟨x, hx⟩)
    else 0
  have hContL : ContinuousOn Lhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun x => ((cyl1Deriv L α F u).val.toCartesian (T x)).comp T) cylinderClosure :=
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian F).flip T).continuous.comp_continuousOn
        ((cyl1Deriv L α F u).val.continuousOn_toCartesian.comp T.continuous.continuousOn hCl)
    refine hPre.congr fun x hx => ?_
    dsimp only [Lhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ (hCl x hx)]
  have hContR : ContinuousOn Rhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun x => S.comp ((cyl1Deriv L α F u).val.toCartesian x)) cylinderClosure :=
      (ContinuousLinearMap.compL ℝ Cartesian F F S).continuous.comp_continuousOn
        (cyl1Deriv L α F u).val.continuousOn_toCartesian
    refine hPre.congr fun x hx => ?_
    dsimp only [Rhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ hx]
  have hTubeEq : EqOn Lhs Rhs cylinderTube := by
    intro x hx
    have hxCl := subset_cylinderClosure_of_mem_tube hx
    have hTx := hTube x hx
    have h1 : HasFDerivAt (fun y => (cyl1Val L α F u).val.toCartesian (T y))
        (((cyl1Deriv L α F u).val ⟨T x, hCl x hxCl⟩).comp T) x :=
      (u.toSub.property (T x) hTx).comp x T.hasFDerivAt
    have hEq : (fun y => S ((cyl1Val L α F u).val.toCartesian y)) =ᶠ[𝓝 x]
        (fun y => (cyl1Val L α F u).val.toCartesian (T y)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      have hyCl := subset_cylinderClosure_of_mem_tube hy
      rw [CylinderHolder.toCartesian_apply_mem _ (hCl y hyCl),
        CylinderHolder.toCartesian_apply_mem _ hyCl]
      exact (hVal ⟨y, hyCl⟩).symm
    have h2 : HasFDerivAt (fun y => S ((cyl1Val L α F u).val.toCartesian y))
        (S.comp ((cyl1Deriv L α F u).val ⟨x, hxCl⟩)) x :=
      S.hasFDerivAt.comp x (u.toSub.property x hx)
    have hDer := (h1.congr_of_eventuallyEq hEq).unique h2
    dsimp only [Lhs, Rhs]
    split_ifs
    exact hDer
  have hClEq := eqOn_cylinderClosure_of_eqOn_tube hContL hContR hTubeEq
  intro x v
  have hx := hClEq x.2
  dsimp only [Lhs, Rhs] at hx
  split_ifs at hx with h
  · exact congrArg (fun f : Cartesian →L[ℝ] F => f v) hx
  · exact absurd x.2 h

/-! ### Four scalar inverse-Jacobian entries `(invR, invZ, shear0, shear1)` in `Cyl1 L α ℝ` -/

/-- Inverse radial scale `v(y₂)⁻¹` in `Cyl1 L α ℝ`. -/
def invRCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1RingInverse L α (vCyl1 L α hL hα₀ hα₁ p)

/-- Inverse axial stretch `Z'(y₂)⁻¹` in `Cyl1 L α ℝ`. -/
def invZCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1RingInverse L α (zDerivCyl1 L α hL hα₀ hα₁ p)

/-- Axial-to-radial shear coefficient `-v'(y₂) / (v(y₂) Z'(y₂))` in `Cyl1 L α ℝ`. -/
def shearCoeffCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) : Cyl1 L α ℝ :=
  -(cyl1Mul L α (cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p) (invZCyl1 L α hL hα₀ hα₁ p))
    (vpCyl1 L α hL hα₀ hα₁ p))

/-- First shear entry `-y₀ v'(y₂) / (v(y₂) Z'(y₂))` in `Cyl1 L α ℝ`. -/
def shear0Cyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1Mul L α (shearCoeffCyl1 L α hL hα₀ hα₁ p) (yCoordCyl1 L α hα₀ hα₁ 0)

/-- Second shear entry `-y₁ v'(y₂) / (v(y₂) Z'(y₂))` in `Cyl1 L α ℝ`. -/
def shear1Cyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1Mul L α (shearCoeffCyl1 L α hL hα₀ hα₁ p) (yCoordCyl1 L α hα₀ hα₁ 1)

theorem analyticAt_invRCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (invRCyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_lower_bound_of_littleHolder hL v₀ hv₀
  exact (analyticAt_cyl1RingInverse_of_pos hc₀ hα₀ (vCyl1 L α hL hα₀ hα₁ p₀)
    fun x => hc₀_le (x.1 2)).comp ((vCyl1 L α hL hα₀ hα₁).analyticAt p₀)

theorem analyticAt_invZCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (invZCyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  exact (analyticAt_cyl1RingInverse_of_pos zero_lt_one hα₀ (zDerivCyl1 L α hL hα₀ hα₁ p₀)
    fun x => by
      rw [zDerivCyl1_val_apply]
      simp [p₀]).comp (analyticAt_zDerivCyl1 hL hα₀ hα₁ p₀)

theorem analyticAt_shearCoeffCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (shearCoeffCyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let p₀ : Param L α := ((0 : ℝ), v₀, ψ₀)
  have hInvR := analyticAt_invRCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀
  have hInvZ := analyticAt_invZCyl1 hL hα₀ hα₁ v₀ ψ₀
  have h1 : AnalyticAt ℝ
      (fun p => cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p) (invZCyl1 L α hL hα₀ hα₁ p)) p₀ :=
    (analyticAt_cyl1Mul _).comp (f := fun p =>
      (invRCyl1 L α hL hα₀ hα₁ p, invZCyl1 L α hL hα₀ hα₁ p)) (hInvR.prod hInvZ)
  have h2 : AnalyticAt ℝ
      (fun p => cyl1Mul L α
        (cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p) (invZCyl1 L α hL hα₀ hα₁ p))
        (vpCyl1 L α hL hα₀ hα₁ p)) p₀ :=
    (analyticAt_cyl1Mul _).comp (f := fun p =>
      (cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p) (invZCyl1 L α hL hα₀ hα₁ p),
        vpCyl1 L α hL hα₀ hα₁ p)) (h1.prod ((vpCyl1 L α hL hα₀ hα₁).analyticAt p₀))
  exact h2.neg

theorem analyticAt_shear0Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (shear0Cyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1Mul _).comp (f := fun p =>
    (shearCoeffCyl1 L α hL hα₀ hα₁ p, yCoordCyl1 L α hα₀ hα₁ 0))
    ((analyticAt_shearCoeffCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀).prod analyticAt_const)

theorem analyticAt_shear1Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (shear1Cyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1Mul _).comp (f := fun p =>
    (shearCoeffCyl1 L α hL hα₀ hα₁ p, yCoordCyl1 L α hα₀ hα₁ 1))
    ((analyticAt_shearCoeffCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀).prod analyticAt_const)

theorem invRCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {p : Param L α} {c : ℝ} (hc : 0 < c) (hv : ∀ z : ℝ, c ≤ liftCircle L p.2.1 z)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x =
      (liftCircle L p.2.1 (x.1 2))⁻¹ := by
  have hU : IsUnit (cyl1Val L α ℝ (vCyl1 L α hL hα₀ hα₁ p)) :=
    periodicCyl0_isUnit_of_pos hc hα₀ _ fun y => hv (y.1 2)
  have hEx : ∃ c₀ > 0, ∀ y : ↥cylinderClosure, c₀ ≤ (cyl1Val L α ℝ (vCyl1 L α hL hα₀ hα₁ p)).val y :=
    ⟨c, hc, fun y => hv (y.1 2)⟩
  unfold invRCyl1 cyl1RingInverse
  split_ifs with hEx'
  · exact ringInverse_periodicCyl0_apply hU x
  · exact absurd hEx hEx'

theorem invZCyl1_val_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {p : Param L α} {c : ℝ} (hc : 0 < c) (hz : ∀ z : ℝ, c ≤ 1 + p.1 * deriv (liftCircle L p.2.2) z)
    (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val x =
      (1 + p.1 * deriv (liftCircle L p.2.2) (x.1 2))⁻¹ := by
  have hU : IsUnit (cyl1Val L α ℝ (zDerivCyl1 L α hL hα₀ hα₁ p)) :=
    periodicCyl0_isUnit_of_pos hc hα₀ _ fun y => by
      simpa only [zDerivCyl1_val_apply] using hz (y.1 2)
  have hEx : ∃ c₀ > 0, ∀ y : ↥cylinderClosure,
      c₀ ≤ (cyl1Val L α ℝ (zDerivCyl1 L α hL hα₀ hα₁ p)).val y :=
    ⟨c, hc, fun y => by simpa only [zDerivCyl1_val_apply] using hz (y.1 2)⟩
  unfold invZCyl1 cyl1RingInverse
  split_ifs with hEx'
  · change (Ring.inverse (cyl1Val L α ℝ (zDerivCyl1 L α hL hα₀ hα₁ p))).val x = _
    simpa only [zDerivCyl1_val_apply] using ringInverse_periodicCyl0_apply hU x
  · exact absurd hEx hEx'

/-- Pointwise inverse Jacobian linear map `M(p)(x) w` evaluated from the four scalar entries. -/
def invJacApply (aR aZ s0 s1 : ℝ) (w : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![aR * w 0 + s0 * w 2, aR * w 1 + s1 * w 2, aZ * w 2]

/-- Column vectors `M(p)(y) e_j` of the inverse Jacobian in `PeriodicCyl0 L α Cartesian`. -/
def invJacCol0 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    PeriodicCyl0 L α Cartesian :=
  periodicCylSMulCLM L α Cartesian (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p))
    (periodicCyl0Const L α (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

def invJacCol1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    PeriodicCyl0 L α Cartesian :=
  periodicCylSMulCLM L α Cartesian (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p))
    (periodicCyl0Const L α (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))

def invJacCol2 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    PeriodicCyl0 L α Cartesian :=
  periodicCylSMulCLM L α Cartesian (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p))
      (periodicCyl0Const L α (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
    periodicCylSMulCLM L α Cartesian (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p))
      (periodicCyl0Const L α (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
    periodicCylSMulCLM L α Cartesian (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p))
      (periodicCyl0Const L α (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

/-! ## Section 3: Pulled-back augmented Stokes operator and `O(2)` equivariance -/

/-- Matrix entries `M_{ij}(p)` of `(DΦ_p)⁻¹` in `Cyl1 L α ℝ`. -/
def invJacEntry (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (p : Param L α) : Cyl1 L α ℝ :=
  match i, j with
  | 0, 0 => invRCyl1 L α hL hα₀ hα₁ p
  | 1, 1 => invRCyl1 L α hL hα₀ hα₁ p
  | 0, 2 => shear0Cyl1 L α hL hα₀ hα₁ p
  | 1, 2 => shear1Cyl1 L α hL hα₀ hα₁ p
  | 2, 2 => invZCyl1 L α hL hα₀ hα₁ p
  | _, _ => 0

theorem analyticAt_invJacEntry {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (invJacEntry L α hL hα₀ hα₁ i j) ((0 : ℝ), v₀, ψ₀) := by
  fin_cases i <;> fin_cases j <;> dsimp only [invJacEntry]
  · exact analyticAt_invRCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀
  · exact analyticAt_const
  · exact analyticAt_shear0Cyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀
  · exact analyticAt_const
  · exact analyticAt_invRCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀
  · exact analyticAt_shear1Cyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_invZCyl1 hL hα₀ hα₁ v₀ ψ₀

/-- Continuous bilinear lifting on the second argument:
`(a, g') ↦ B a (S g')` as a CLM `A →L[ℝ] (G' →L[ℝ] H)`. -/
def liftBilinLeft {A G G' H : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G) : A →L[ℝ] (G' →L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := fun a => (B a).comp S
      map_add' := fun a₁ a₂ => ContinuousLinearMap.ext fun g => by simp
      map_smul' := fun r a => ContinuousLinearMap.ext fun g => by simp }
    (‖B‖ * ‖S‖) fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => by
      calc ‖B a (S g)‖ ≤ ‖B a‖ * ‖S g‖ := (B a).le_opNorm _
        _ ≤ (‖B‖ * ‖a‖) * (‖S‖ * ‖g‖) :=
          mul_le_mul (B.le_opNorm a) (S.le_opNorm g) (norm_nonneg _) (by positivity)
        _ = (‖B‖ * ‖S‖) * ‖a‖ * ‖g‖ := by ring

theorem analyticAt_liftBilinLeft {E A G G' H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G)
    {f : E → A} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => liftBilinLeft B S (f x)) x₀ :=
  ((liftBilinLeft B S).analyticAt (f x₀)).comp hf

/-- Continuous bilinear lifting on both outer target and second argument:
`(a, g') ↦ R (B a (S g'))` as a CLM `A →L[ℝ] (G' →L[ℝ] K)`. -/
def liftBilinBoth {A G G' H K : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (R : H →L[ℝ] K) (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G) : A →L[ℝ] (G' →L[ℝ] K) :=
  (ContinuousLinearMap.compL ℝ G' H K R).comp (liftBilinLeft B S)

theorem analyticAt_liftBilinBoth {E A G G' H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (R : H →L[ℝ] K) (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G)
    {f : E → A} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => liftBilinBoth R B S (f x)) x₀ :=
  ((liftBilinBoth R B S).analyticAt (f x₀)).comp hf

@[simp] theorem liftBilinBoth_apply {A G G' H K : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (R : H →L[ℝ] K) (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G) (a : A) (g : G') :
    liftBilinBoth R B S a g = R (B a (S g)) := rfl

@[simp] theorem liftBilinLeft_apply {A G G' H : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] G →L[ℝ] H) (S : G' →L[ℝ] G) (a : A) (g : G') :
    liftBilinLeft B S a g = B a (S g) := rfl

private theorem cyl1Deriv_cyl1Comp {L α : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (u : Cyl1 L α E) (x : ↥cylinderClosure) :
    (cyl1Deriv L α F (cyl1Comp L α T u)).val x = T.comp ((cyl1Deriv L α E u).val x) := by
  classical
  let Lhs : Cartesian → (Cartesian →L[ℝ] F) := fun y =>
    if hy : y ∈ cylinderClosure then (cyl1Deriv L α F (cyl1Comp L α T u)).val ⟨y, hy⟩ else 0
  let Rhs : Cartesian → (Cartesian →L[ℝ] F) := fun y =>
    if hy : y ∈ cylinderClosure then T.comp ((cyl1Deriv L α E u).val ⟨y, hy⟩) else 0
  have hContL : ContinuousOn Lhs cylinderClosure := by
    refine (cyl1Deriv L α F (cyl1Comp L α T u)).val.continuousOn_toCartesian.congr fun y hy => ?_
    dsimp only [Lhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ hy]
  have hContR : ContinuousOn Rhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun y => T.comp ((cyl1Deriv L α E u).val.toCartesian y)) cylinderClosure :=
      (ContinuousLinearMap.compL ℝ Cartesian E F T).continuous.comp_continuousOn
        (cyl1Deriv L α E u).val.continuousOn_toCartesian
    refine hPre.congr fun y hy => ?_
    dsimp only [Rhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ hy]
  have hTubeEq : EqOn Lhs Rhs cylinderTube := by
    intro y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    have h1 : HasFDerivAt (cyl1Val L α F (cyl1Comp L α T u)).val.toCartesian
        ((cyl1Deriv L α F (cyl1Comp L α T u)).val ⟨y, hyCl⟩) y :=
      (cyl1Comp L α T u).toSub.property y hy
    have hEq : (fun z => T ((cyl1Val L α E u).val.toCartesian z)) =ᶠ[𝓝 y]
        (cyl1Val L α F (cyl1Comp L α T u)).val.toCartesian := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzCl := subset_cylinderClosure_of_mem_tube hz
      rw [CylinderHolder.toCartesian_apply_mem _ hzCl,
        CylinderHolder.toCartesian_apply_mem _ hzCl]
      rfl
    have h2 : HasFDerivAt (fun z => T ((cyl1Val L α E u).val.toCartesian z))
        (T.comp ((cyl1Deriv L α E u).val ⟨y, hyCl⟩)) y :=
      T.hasFDerivAt.comp y (u.toSub.property y hy)
    have hDer := h1.unique (h2.congr_of_eventuallyEq hEq.symm)
    dsimp only [Lhs, Rhs]
    split_ifs
    exact hDer
  have hx := eqOn_cylinderClosure_of_eqOn_tube hContL hContR hTubeEq x.2
  dsimp only [Lhs, Rhs] at hx
  split_ifs at hx with h
  · exact hx
  · exact absurd x.2 h

private def projBilin (k : Fin 3) (A : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k)).comp A

private theorem projBilin_norm_le (k : Fin 3)
    (A : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    ‖projBilin k A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change |(A v w) k| ≤ ‖A‖ * ‖v‖ * ‖w‖
  exact (PiLp.norm_apply_le (A v w) k).trans
    ((A v).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg w)))

private theorem projBilin_sub (k : Fin 3) (A B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    projBilin k (A - B) = projBilin k A - projBilin k B := by
  ext v w; simp [projBilin]

private def projBilin_ch (L α : ℝ) (k : Fin 3) (u : Cyl2 L α Cartesian) :
    CylinderHolder α (Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :=
  let ek : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  let d2 := cyl2D2 L α Cartesian u
  CylinderHolder.ofBounds (f := fun x : ↥cylinderClosure => projBilin k (d2.val x))
    ((ContinuousLinearMap.compL ℝ Cartesian (Cartesian →L[ℝ] Cartesian)
      (Cartesian →L[ℝ] ℝ) (ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ ek)).continuous.comp
      d2.val.continuous_toFun)
    ‖d2.val‖ ‖d2.val‖ (norm_nonneg _) (norm_nonneg _)
    (fun x => (projBilin_norm_le k (d2.val x)).trans (d2.val.norm_apply_le x))
    (fun x y => by
      rw [← projBilin_sub]
      exact (projBilin_norm_le k (d2.val x - d2.val y)).trans
        (d2.val.norm_sub_le_holder x y))

private theorem projBilin_ch_norm_le (L α : ℝ) (k : Fin 3) (u : Cyl2 L α Cartesian) :
    ‖projBilin_ch L α k u‖ ≤ 2 * ‖cyl2D2 L α Cartesian u‖ := by
  have hB : ‖projBilin_ch L α k u‖ ≤
      ‖(cyl2D2 L α Cartesian u).val‖ + ‖(cyl2D2 L α Cartesian u).val‖ := by
    unfold projBilin_ch
    dsimp only
    exact CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _
  have hEq2 : ‖(cyl2D2 L α Cartesian u).val‖ = ‖cyl2D2 L α Cartesian u‖ := rfl
  linarith

/-- Coordinate projection `Cyl2 L α Cartesian →L[ℝ] Cyl2 L α ℝ`. -/
def cyl2ProjCLM (L α : ℝ) (k : Fin 3) : Cyl2 L α Cartesian →L[ℝ] Cyl2 L α ℝ :=
  let ek : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  let mkD2 (u : Cyl2 L α Cartesian) :
      PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ) :=
    ⟨projBilin_ch L α k u, fun x => by
      change projBilin k ((cyl2D2 L α Cartesian u).val
          ⟨axialPeriodShift L x.1, axialPeriodShift_mem_cylinderClosure L x.2⟩) =
        projBilin k ((cyl2D2 L α Cartesian u).val x)
      rw [(cyl2D2 L α Cartesian u).property x]⟩
  LinearMap.mkContinuous
    { toFun := fun u => ⟨⟨(cyl1Comp L α ek (cyl2ToCyl1 L α Cartesian u), mkD2 u), by
        intro x hx
        have hxCl := subset_cylinderClosure_of_mem_tube hx
        have hBase : HasFDerivAt (cyl1Deriv L α Cartesian (cyl2ToCyl1 L α Cartesian u)).val.toCartesian
            ((cyl2D2 L α Cartesian u).val ⟨x, hxCl⟩) x := u.toSub.property x hx
        have hComp : HasFDerivAt
            (fun y => ek.comp ((cyl1Deriv L α Cartesian (cyl2ToCyl1 L α Cartesian u)).val.toCartesian y))
            (projBilin k ((cyl2D2 L α Cartesian u).val ⟨x, hxCl⟩)) x :=
          (ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ ek).hasFDerivAt.comp x hBase
        refine hComp.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        rw [CylinderHolder.toCartesian_apply_mem _ hyCl,
          CylinderHolder.toCartesian_apply_mem _ hyCl]
        exact (cyl1Deriv_cyl1Comp ek (cyl2ToCyl1 L α Cartesian u) ⟨y, hyCl⟩).symm⟩⟩
      map_add' := fun u₁ u₂ => by
        apply SubspaceWrap.ext; apply Subtype.ext; apply Prod.ext
        · exact (cyl1Comp L α ek).map_add _ _
        · apply Subtype.ext; apply CylinderHolder.ext; intro x
          ext v w
          change (cyl2D2 L α Cartesian (u₁ + u₂)).val x v w k =
            (cyl2D2 L α Cartesian u₁).val x v w k + (cyl2D2 L α Cartesian u₂).val x v w k
          rw [map_add]; rfl
      map_smul' := fun r u => by
        apply SubspaceWrap.ext; apply Subtype.ext; apply Prod.ext
        · exact (cyl1Comp L α ek).map_smul r _
        · apply Subtype.ext; apply CylinderHolder.ext; intro x
          ext v w
          change (cyl2D2 L α Cartesian (r • u)).val x v w k =
            r * (cyl2D2 L α Cartesian u).val x v w k
          rw [map_smul]; rfl }
    (max 2 ‖cyl1Comp L α ek‖) fun u => by
      have h1 : ‖cyl1Comp L α ek (cyl2ToCyl1 L α Cartesian u)‖ ≤
          max 2 ‖cyl1Comp L α ek‖ * ‖u‖ :=
        ((cyl1Comp L α ek).le_opNorm _).trans
          (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (by positivity))
      have h2 : ‖mkD2 u‖ ≤ max 2 ‖cyl1Comp L α ek‖ * ‖u‖ := by
        have hEqN : ‖mkD2 u‖ = ‖projBilin_ch L α k u‖ := rfl
        rw [hEqN]
        calc ‖projBilin_ch L α k u‖
            ≤ 2 * ‖cyl2D2 L α Cartesian u‖ := projBilin_ch_norm_le L α k u
          _ ≤ max 2 ‖cyl1Comp L α ek‖ * ‖u‖ :=
              mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
      exact max_le h1 h2

@[simp] theorem cyl2ProjCLM_val_apply {L α : ℝ} (k : Fin 3) (u : Cyl2 L α Cartesian)
    (x : ↥cylinderClosure) :
    (cyl2Val L α ℝ (cyl2ProjCLM L α k u)).val x = (cyl2Val L α Cartesian u).val x k := rfl

@[simp] theorem cyl2ProjCLM_d1_apply {L α : ℝ} (k : Fin 3) (u : Cyl2 L α Cartesian)
    (x : ↥cylinderClosure) (v : Cartesian) :
    (cyl2D1 L α ℝ (cyl2ProjCLM L α k u)).val x v = (cyl2D1 L α Cartesian u).val x v k := by
  change (cyl1Deriv L α ℝ (cyl1Comp L α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k)
      (cyl2ToCyl1 L α Cartesian u))).val x v = _
  rw [cyl1Deriv_cyl1Comp]
  rfl

@[simp] theorem cyl2ProjCLM_d2_apply {L α : ℝ} (k : Fin 3) (u : Cyl2 L α Cartesian)
    (x : ↥cylinderClosure) (v w : Cartesian) :
    ((cyl2D2 L α ℝ (cyl2ProjCLM L α k u)).val x v) w =
      (((cyl2D2 L α Cartesian u).val x v) w) k := rfl

/-- Evaluation `T ↦ T e_a e_b` as a continuous linear map. -/
def evalPairCLM (a b : Fin 3) :
    (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single b (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) (EuclideanSpace.single a (1 : ℝ)))

@[simp] theorem evalPairCLM_apply (a b : Fin 3)
    (T : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    evalPairCLM a b T = (T (EuclideanSpace.single a 1)) (EuclideanSpace.single b 1) := rfl

/-- Partial derivative `∂_{y_m} f` in `PeriodicCyl0 L α ℝ` for `f : Cyl1 L α ℝ`. -/
def partialCyl1CLM (L α : ℝ) (m : Fin 3) : Cyl1 L α ℝ →L[ℝ] PeriodicCyl0 L α ℝ :=
  (periodicCyl0CompCLM L α (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m 1))).comp
    (cyl1Deriv L α ℝ)

@[simp] theorem partialCyl1CLM_apply {L α : ℝ} (m : Fin 3) (f : Cyl1 L α ℝ)
    (x : ↥cylinderClosure) :
    (partialCyl1CLM L α m f).val x = (cyl1Deriv L α ℝ f).val x (EuclideanSpace.single m 1) := rfl

/-- Partial derivative `∂_{y_m} u_k` in `Cyl1 L α ℝ` for `u : Cyl2 L α Cartesian`. -/
def uPartialCyl1CLM (L α : ℝ) (k m : Fin 3) : Cyl2 L α Cartesian →L[ℝ] Cyl1 L α ℝ :=
  (cyl1Comp L α (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m 1))).comp
    ((cyl2Deriv1 L α ℝ).comp (cyl2ProjCLM L α k))

@[simp] theorem uPartialCyl1CLM_val_apply {L α : ℝ} (k m : Fin 3)
    (u : Cyl2 L α Cartesian) (x : ↥cylinderClosure) :
    (cyl1Val L α ℝ (uPartialCyl1CLM L α k m u)).val x =
      (cyl2D1 L α Cartesian u).val x (EuclideanSpace.single m 1) k :=
  cyl2ProjCLM_d1_apply k u x (EuclideanSpace.single m 1)

/-- Vector-valued first partial `∂_{y_m} u` in `PeriodicCyl0 L α Cartesian`. -/
def uD1VecCLM (L α : ℝ) (m : Fin 3) :
    Cyl2 L α Cartesian →L[ℝ] PeriodicCyl0 L α Cartesian :=
  (periodicCyl0CompCLM L α
      (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single m 1))).comp
    (cyl2D1 L α Cartesian)

@[simp] theorem uD1VecCLM_apply {L α : ℝ} (m : Fin 3) (u : Cyl2 L α Cartesian)
    (x : ↥cylinderClosure) :
    (uD1VecCLM L α m u).val x = (cyl2D1 L α Cartesian u).val x (EuclideanSpace.single m 1) := rfl

/-- Vector-valued second partial `∂_{y_a} ∂_{y_b} u` in `PeriodicCyl0 L α Cartesian`. -/
def uD2VecCLM (L α : ℝ) (a b : Fin 3) :
    Cyl2 L α Cartesian →L[ℝ] PeriodicCyl0 L α Cartesian :=
  (periodicCyl0CompCLM L α (evalPairCLM a b)).comp (cyl2D2 L α Cartesian)

@[simp] theorem uD2VecCLM_apply {L α : ℝ} (a b : Fin 3) (u : Cyl2 L α Cartesian)
    (x : ↥cylinderClosure) :
    (uD2VecCLM L α a b u).val x =
      ((cyl2D2 L α Cartesian u).val x (EuclideanSpace.single a 1)) (EuclideanSpace.single b 1) :=
  rfl

private theorem cyl2D2_equiv_of_isometry {L α : ℝ}
    (T S : Cartesian →L[ℝ] Cartesian)
    (hTube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hCl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (u : Cyl2 L α Cartesian)
    (hVal : ∀ x : ↥cylinderClosure, (cyl2Val L α Cartesian u).val ⟨T x.1, hCl x.1 x.2⟩ =
      S ((cyl2Val L α Cartesian u).val x)) :
    ∀ x : ↥cylinderClosure, ∀ v w : Cartesian,
      ((cyl2D2 L α Cartesian u).val ⟨T x.1, hCl x.1 x.2⟩ (T v)) (T w) =
        S (((cyl2D2 L α Cartesian u).val x v) w) := by
  classical
  have hD1 : ∀ x : ↥cylinderClosure, ∀ z : Cartesian,
      (cyl2D1 L α Cartesian u).val ⟨T x.1, hCl x.1 x.2⟩ (T z) =
        S ((cyl2D1 L α Cartesian u).val x z) :=
    cyl1Deriv_equiv_of_isometry T S hTube hCl (cyl2ToCyl1 L α Cartesian u) hVal
  intro x v w
  let Lhs : Cartesian → Cartesian := fun y =>
    if hy : y ∈ cylinderClosure then
      ((cyl2D2 L α Cartesian u).val ⟨T y, hCl y hy⟩ (T v)) (T w)
    else 0
  let Rhs : Cartesian → Cartesian := fun y =>
    if hy : y ∈ cylinderClosure then S (((cyl2D2 L α Cartesian u).val ⟨y, hy⟩ v) w) else 0
  have hContL : ContinuousOn Lhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun y => (((cyl2D2 L α Cartesian u).val.toCartesian (T y)) (T v)) (T w))
        cylinderClosure :=
      (ContinuousLinearMap.apply ℝ Cartesian (T w)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) (T v)).continuous.comp_continuousOn
          ((cyl2D2 L α Cartesian u).val.continuousOn_toCartesian.comp T.continuous.continuousOn hCl))
    refine hPre.congr fun y hy => ?_
    dsimp only [Lhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ (hCl y hy)]
  have hContR : ContinuousOn Rhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun y => S ((((cyl2D2 L α Cartesian u).val.toCartesian y) v) w)) cylinderClosure :=
      S.continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian w).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) v).continuous.comp_continuousOn
            (cyl2D2 L α Cartesian u).val.continuousOn_toCartesian))
    refine hPre.congr fun y hy => ?_
    dsimp only [Rhs]
    split_ifs
    rw [CylinderHolder.toCartesian_apply_mem _ hy]
  have hTubeEq : EqOn Lhs Rhs cylinderTube := by
    intro y hy
    have hyCl := subset_cylinderClosure_of_mem_tube hy
    have hTy := hTube y hy
    have hBase : HasFDerivAt
        (fun z => (cyl2D1 L α Cartesian u).val.toCartesian (T z) (T w))
        (((ContinuousLinearMap.apply ℝ Cartesian (T w)).comp
          ((cyl2D2 L α Cartesian u).val ⟨T y, hCl y hyCl⟩)).comp T) y :=
      (ContinuousLinearMap.apply ℝ Cartesian (T w)).hasFDerivAt.comp y
        ((u.toSub.property (T y) hTy).comp y T.hasFDerivAt)
    have hEq : (fun z => S ((cyl2D1 L α Cartesian u).val.toCartesian z w)) =ᶠ[𝓝 y]
        (fun z => (cyl2D1 L α Cartesian u).val.toCartesian (T z) (T w)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzCl := subset_cylinderClosure_of_mem_tube hz
      rw [CylinderHolder.toCartesian_apply_mem _ (hCl z hzCl),
        CylinderHolder.toCartesian_apply_mem _ hzCl]
      exact (hD1 ⟨z, hzCl⟩ w).symm
    have hRhsDer : HasFDerivAt (fun z => S ((cyl2D1 L α Cartesian u).val.toCartesian z w))
        (S.comp ((ContinuousLinearMap.apply ℝ Cartesian w).comp
          ((cyl2D2 L α Cartesian u).val ⟨y, hyCl⟩))) y :=
      S.hasFDerivAt.comp y
        ((ContinuousLinearMap.apply ℝ Cartesian w).hasFDerivAt.comp y (u.toSub.property y hy))
    have hDer := (hBase.congr_of_eventuallyEq hEq).unique hRhsDer
    have hEval := congrArg (fun f : Cartesian →L[ℝ] Cartesian => f v) hDer
    dsimp only [Lhs, Rhs]
    split_ifs
    exact hEval
  have hx := eqOn_cylinderClosure_of_eqOn_tube hContL hContR hTubeEq x.2
  dsimp only [Lhs, Rhs] at hx
  split_ifs at hx with h
  · exact hx
  · exact absurd x.2 h

/-- Scalar multiplication in `PeriodicCyl0 L α ℝ`. -/
def cyl0Mul (L α : ℝ) (f g : PeriodicCyl0 L α ℝ) : PeriodicCyl0 L α ℝ :=
  periodicCylSMulCLM L α ℝ f g

@[simp] theorem cyl0Mul_apply {L α : ℝ} (f g : PeriodicCyl0 L α ℝ) (x : ↥cylinderClosure) :
    (cyl0Mul L α f g).val x = f.val x * g.val x := by
  simp [cyl0Mul]

theorem analyticAt_cyl0Mul {L α : ℝ} (p₀ : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α ℝ) :
    AnalyticAt ℝ (fun p : PeriodicCyl0 L α ℝ × PeriodicCyl0 L α ℝ => cyl0Mul L α p.1 p.2) p₀ :=
  analyticAt_periodicCylSMulCLM_prod p₀

private theorem analyticAt_bilinCLM {A G H : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] G →L[ℝ] H) (p₀ : A × G) :
    AnalyticAt ℝ (fun p : A × G => B p.1 p.2) p₀ :=
  analyticAt_bilinear (fun a g => B a g)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun a g => (B a).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg g)))
    p₀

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

private theorem cyl1_sum_val {L α : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → Cyl1 L α ℝ) (y : ↥cylinderClosure) :
    (cyl1Val L α ℝ (∑ i ∈ s, f i)).val y = ∑ i ∈ s, (cyl1Val L α ℝ (f i)).val y := by
  rw [map_sum]
  exact periodicCyl0_sum_val s (fun i => cyl1Val L α ℝ (f i)) y

private theorem analyticAt_fin3_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Fin 3 → E → F} {x₀ : E}
    (hf : ∀ i : Fin 3, AnalyticAt ℝ (f i) x₀) :
    AnalyticAt ℝ (fun x => ∑ i : Fin 3, f i x) x₀ := by
  have h : (fun x => ∑ i : Fin 3, f i x) = fun x => f 0 x + f 1 x + f 2 x :=
    funext fun x => Fin.sum_univ_three _
  rw [h]
  exact ((hf 0).fun_add (hf 1)).fun_add (hf 2)

private theorem analyticAt_bilin_comp {E A G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] G →L[ℝ] H) {f : E → A} {g : E → G} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => B (f x) (g x)) x₀ :=
  (analyticAt_bilinCLM B (f x₀, g x₀)).comp (f := fun x => (f x, g x)) (hf.prod hg)

theorem analyticAt_cyl0Mul_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L α : ℝ} {f g : E → PeriodicCyl0 L α ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => cyl0Mul L α (f x) (g x)) x₀ :=
  (analyticAt_cyl0Mul (f x₀, g x₀)).comp (f := fun x => (f x, g x)) (hf.prod hg)

theorem analyticAt_cyl1Mul_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L α : ℝ} {f g : E → Cyl1 L α ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => cyl1Mul L α (f x) (g x)) x₀ :=
  (analyticAt_cyl1Mul (f x₀, g x₀)).comp (f := fun x => (f x, g x)) (hf.prod hg)

/-- Second-order Laplacian coefficient `∑ j, M_{aj} M_{bj}` in `PeriodicCyl0 L α ℝ`. -/
def lapCoeff2 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : Fin 3) (p : Param L α) : PeriodicCyl0 L α ℝ :=
  ∑ j : Fin 3, cyl0Mul L α (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ a j p))
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ b j p))

/-- First-order Laplacian drift coefficient `∑ j m, (∂_{y_m} M_{kj}) M_{mj}` in `PeriodicCyl0 L α ℝ`. -/
def lapCoeff1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (k : Fin 3) (p : Param L α) : PeriodicCyl0 L α ℝ :=
  ∑ j : Fin 3, ∑ m : Fin 3, cyl0Mul L α
    (partialCyl1CLM L α m (invJacEntry L α hL hα₀ hα₁ k j p))
    (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p))

theorem analyticAt_lapCoeff2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : Fin 3) (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (lapCoeff2 L α hL hα₀ hα₁ a b) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_fin3_sum fun j =>
    analyticAt_cyl0Mul_comp
      (((cyl1Val L α ℝ).analyticAt _).comp (analyticAt_invJacEntry hL hα₀ hα₁ a j v₀ ψ₀ hv₀))
      (((cyl1Val L α ℝ).analyticAt _).comp (analyticAt_invJacEntry hL hα₀ hα₁ b j v₀ ψ₀ hv₀))

theorem analyticAt_lapCoeff1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (k : Fin 3) (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (lapCoeff1 L α hL hα₀ hα₁ k) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_fin3_sum fun j => analyticAt_fin3_sum fun m =>
    analyticAt_cyl0Mul_comp
      (((partialCyl1CLM L α m).analyticAt _).comp (analyticAt_invJacEntry hL hα₀ hα₁ k j v₀ ψ₀ hv₀))
      (((cyl1Val L α ℝ).analyticAt _).comp (analyticAt_invJacEntry hL hα₀ hα₁ m j v₀ ψ₀ hv₀))

/-- Pulled-back momentum operator `(u, π, ℓ) ↦ -Δ_x ũ + ∇_x π̃ - ℓ e₂` into `PeriodicCyl0 L α Cartesian`. -/
def stokesMomRawOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : SolSpace L α →L[ℝ] PeriodicCyl0 L α Cartesian :=
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  let presCoe : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
    (SubspaceWrap.subtypeL (presO2Submodule L α)).comp
      ((ContinuousLinearMap.fst ℝ (PresO2Space L α) ℝ).comp
        (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))
  let ellCoe : SolSpace L α →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (PresO2Space L α) ℝ).comp
      (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  let lap2Term : SolSpace L α →L[ℝ] PeriodicCyl0 L α Cartesian :=
    ∑ a : Fin 3, ∑ b : Fin 3,
      liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD2VecCLM L α a b).comp velCoe)
        (lapCoeff2 L α hL hα₀ hα₁ a b p)
  let lap1Term : SolSpace L α →L[ℝ] PeriodicCyl0 L α Cartesian :=
    ∑ k : Fin 3,
      liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD1VecCLM L α k).comp velCoe)
        (lapCoeff1 L α hL hα₀ hα₁ k p)
  let basisAxis : Fin 3 → PeriodicCyl0 L α ℝ →L[ℝ] PeriodicCyl0 L α Cartesian := fun j =>
    (periodicCylSMulCLM L α Cartesian).flip
      (periodicCyl0Const L α (EuclideanSpace.single j (1 : ℝ)))
  let gradTerm : SolSpace L α →L[ℝ] PeriodicCyl0 L α Cartesian :=
    ∑ j : Fin 3, ∑ k : Fin 3,
      liftBilinBoth (basisAxis j) (periodicCylSMulCLM L α ℝ)
        ((partialCyl1CLM L α k).comp presCoe)
        (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p))
  let ellTerm : SolSpace L α →L[ℝ] PeriodicCyl0 L α Cartesian :=
    ContinuousLinearMap.smulRight ellCoe
      (periodicCyl0Const L α (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  (-lap2Term - lap1Term) + gradTerm - ellTerm

theorem analyticAt_stokesMomRawOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesMomRawOp L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  let presCoe : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
    (SubspaceWrap.subtypeL (presO2Submodule L α)).comp
      ((ContinuousLinearMap.fst ℝ (PresO2Space L α) ℝ).comp
        (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))
  let basisAxis : Fin 3 → PeriodicCyl0 L α ℝ →L[ℝ] PeriodicCyl0 L α Cartesian := fun j =>
    (periodicCylSMulCLM L α Cartesian).flip
      (periodicCyl0Const L α (EuclideanSpace.single j (1 : ℝ)))
  have hL2 := analyticAt_fin3_sum fun a => analyticAt_fin3_sum fun b =>
    analyticAt_liftBilinLeft (periodicCylSMulCLM L α Cartesian)
      ((uD2VecCLM L α a b).comp velCoe) (analyticAt_lapCoeff2 hL hα₀ hα₁ a b v₀ ψ₀ hv₀)
  have hL1 := analyticAt_fin3_sum fun k =>
    analyticAt_liftBilinLeft (periodicCylSMulCLM L α Cartesian)
      ((uD1VecCLM L α k).comp velCoe) (analyticAt_lapCoeff1 hL hα₀ hα₁ k v₀ ψ₀ hv₀)
  have hG := analyticAt_fin3_sum fun j => analyticAt_fin3_sum fun k =>
    analyticAt_liftBilinBoth (basisAxis j) (periodicCylSMulCLM L α ℝ)
      ((partialCyl1CLM L α k).comp presCoe)
      (((cyl1Val L α ℝ).analyticAt _).comp (analyticAt_invJacEntry hL hα₀ hα₁ k j v₀ ψ₀ hv₀))
  unfold stokesMomRawOp
  exact (((hL2.fun_neg).fun_sub hL1).fun_add hG).fun_sub analyticAt_const

/-- Continuous bilinear multiplication on `Cyl1 L α ℝ`. -/
def cyl1MulCLM (L α : ℝ) : Cyl1 L α ℝ →L[ℝ] Cyl1 L α ℝ →L[ℝ] Cyl1 L α ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => cyl1Mul L α u v
          map_add' := fun _ _ => SubspaceWrap.ext (cyl1Bilin_add_right _ _ _ _)
          map_smul' := fun _ _ => SubspaceWrap.ext (cyl1Bilin_smul_right _ _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => SubspaceWrap.ext (cyl1Bilin_add_left _ _ _ _)
      map_smul' := fun _ _ => LinearMap.ext fun _ => SubspaceWrap.ext (cyl1Bilin_smul_left _ _ _ _) }
    (9 * ‖ContinuousLinearMap.mul ℝ ℝ‖) (fun u v => cyl1Bilin_norm_le _ u.toSub v.toSub)

@[simp] theorem cyl1MulCLM_apply {L α : ℝ} (u v : Cyl1 L α ℝ) :
    cyl1MulCLM L α u v = cyl1Mul L α u v := rfl

/-- `stokesDivRawOp`: pulled-back divergence `div_x ũ` in `Cyl1 L α ℝ`. -/
def stokesDivRawOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  ∑ j : Fin 3, ∑ k : Fin 3,
    liftBilinLeft (cyl1MulCLM L α)
      ((uPartialCyl1CLM L α j k).comp velCoe)
      (invJacEntry L α hL hα₀ hα₁ k j p)

theorem analyticAt_stokesDivRawOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesDivRawOp L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  exact analyticAt_fin3_sum fun j => analyticAt_fin3_sum fun k =>
    analyticAt_liftBilinLeft (cyl1MulCLM L α) ((uPartialCyl1CLM L α j k).comp velCoe)
      (analyticAt_invJacEntry hL hα₀ hα₁ k j v₀ ψ₀ hv₀)

/-! ### `O(2)` equivariance of `stokesMomRawOp` and `O(2)` invariance of `stokesDivRawOp` -/

private theorem rot_bilin_cancel {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c s : ℝ) (hcs : c * c + s * s = 1) (e00 e01 e10 e11 : F) :
    ((c * c) • e00 + (c * s) • e10 + ((c * s) • e01 + (s * s) • e11)) +
      (((-s) * (-s)) • e00 + ((-s) * c) • e10 + ((c * (-s)) • e01 + (c * c) • e11)) =
    e00 + e11 := by
  have h1 : c * c + (-s) * (-s) = 1 := by linarith
  have h2 : s * s + c * c = 1 := by linarith
  have h3 : c * s + c * (-s) = 0 := by ring
  have h4 : c * s + (-s) * c = 0 := by ring
  calc
    ((c * c) • e00 + (c * s) • e10 + ((c * s) • e01 + (s * s) • e11)) +
        (((-s) * (-s)) • e00 + ((-s) * c) • e10 + ((c * (-s)) • e01 + (c * c) • e11))
      = (c * c + (-s) * (-s)) • e00 + (c * s + c * (-s)) • e01 +
          (c * s + (-s) * c) • e10 + (s * s + c * c) • e11 := by module
    _ = e00 + e11 := by rw [h1, h2, h3, h4]; simp

/-- Orthogonal invariance of bilinear trace `∑ j, B(T e_j, T e_j) = ∑ j, B(e_j, e_j)`
for rotations and horizontal reflections. -/
private theorem sum_bilin_diag_rot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (B : Cartesian →L[ℝ] Cartesian →L[ℝ] F) :
    (∑ j : Fin 3, B (rotEquiv θ (EuclideanSpace.single j 1))
        (rotEquiv θ (EuclideanSpace.single j 1))) =
      ∑ j : Fin 3, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have he0 : rotEquiv θ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [rotEquiv_apply, rotateCartesian]
  have he1 : rotEquiv θ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      (-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [rotEquiv_apply, rotateCartesian]
  have he2 : rotEquiv θ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [rotEquiv_apply, rotateCartesian]
  simp only [Fin.sum_univ_three, he0, he1, he2, map_add, map_smul, add_apply, smul_apply,
    smul_add, smul_smul]
  have hS : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  have hMain := rot_bilin_cancel (Real.cos θ) (Real.sin θ) hS
    (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
    (B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1))
    (B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))
  calc
    (Real.cos θ * Real.cos θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        (Real.cos θ * Real.sin θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
        ((Real.sin θ * Real.cos θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
          (Real.sin θ * Real.sin θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) +
        ((-Real.sin θ * -Real.sin θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          (-Real.sin θ * Real.cos θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
          ((Real.cos θ * -Real.sin θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
            (Real.cos θ * Real.cos θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) +
        B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)
      = ((Real.cos θ * Real.cos θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          (Real.cos θ * Real.sin θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
          ((Real.cos θ * Real.sin θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
            (Real.sin θ * Real.sin θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) +
        ((-Real.sin θ * -Real.sin θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          (-Real.sin θ * Real.cos θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
          ((Real.cos θ * -Real.sin θ) • B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
            (Real.cos θ * Real.cos θ) • B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) +
        B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
          rw [mul_comm (Real.sin θ) (Real.cos θ)]
    _ = B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
          B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
          rw [hMain]

private theorem sum_bilin_diag_ref {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Cartesian →L[ℝ] Cartesian →L[ℝ] F) :
    (∑ j : Fin 3, B (refEquiv (EuclideanSpace.single j 1))
        (refEquiv (EuclideanSpace.single j 1))) =
      ∑ j : Fin 3, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have he0 : refEquiv (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [refEquiv_apply]
  have he1 : refEquiv (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      (-1 : ℝ) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [refEquiv_apply]
  have he2 : refEquiv (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [refEquiv_apply]
  simp [Fin.sum_univ_three, he0, he1, he2]

/-- Coordinate expansion `T v = ∑ k, (T v k) e_k` on `Cartesian`. -/
private theorem cartesian_eq_sum_single (v : Cartesian) :
    v = ∑ k : Fin 3, (v k) • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Scalar `Cyl1` equivariance for `invRCyl1` and `invZCyl1`. -/
private theorem cyl1RingInverse_zOnly {L α : ℝ} (hα₀ : 0 ≤ α) (u : Cyl1 L α ℝ)
    (hu : ∀ (x y : ↥cylinderClosure), x.1 2 = y.1 2 →
      (cyl1Val L α ℝ u).val x = (cyl1Val L α ℝ u).val y)
    (x y : ↥cylinderClosure) (hxy : x.1 2 = y.1 2) :
    (cyl1Val L α ℝ (cyl1RingInverse L α u)).val x =
      (cyl1Val L α ℝ (cyl1RingInverse L α u)).val y := by
  unfold cyl1RingInverse
  split_ifs with hEx
  · obtain ⟨c, hc, hLow⟩ := hEx
    have hU := periodicCyl0_isUnit_of_pos hc hα₀ _ hLow
    change (Ring.inverse (cyl1Val L α ℝ u)).val x = (Ring.inverse (cyl1Val L α ℝ u)).val y
    rw [ringInverse_periodicCyl0_apply hU x, ringInverse_periodicCyl0_apply hU y, hu x y hxy]
  · rfl

/-- Pointwise inverse-Jacobian linear map `M(p)(x) ∈ Cartesian →L[ℝ] Cartesian`. -/
private def invJacLinMap (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) : Cartesian →L[ℝ] Cartesian :=
  ({ toFun := invJacApply
       ((cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x)
       ((cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val x)
       ((cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x)
       ((cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x)
     map_add' := fun u v => by
       ext i; fin_cases i <;> simp [invJacApply] <;> ring
     map_smul' := fun r u => by
       ext i; fin_cases i <;> simp [invJacApply] <;> ring } : Cartesian →ₗ[ℝ] Cartesian).toContinuousLinearMap

private theorem invJacLinMap_apply_0 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (w : Cartesian) :
    invJacLinMap L α hL hα₀ hα₁ p x w 0 =
      (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x * w 0 +
      (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x * w 2 := rfl

private theorem invJacLinMap_apply_1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (w : Cartesian) :
    invJacLinMap L α hL hα₀ hα₁ p x w 1 =
      (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val x * w 1 +
      (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x * w 2 := rfl

private theorem invJacLinMap_apply_2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (w : Cartesian) :
    invJacLinMap L α hL hα₀ hα₁ p x w 2 =
      (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val x * w 2 := rfl

private theorem invJacLinMap_single {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) (i j : Fin 3) :
    invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1) i =
      (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ i j p)).val x := by
  fin_cases i <;> fin_cases j <;>
    simp [invJacLinMap_apply_0, invJacLinMap_apply_1, invJacLinMap_apply_2, invJacEntry] <;> rfl

private theorem invJacLinMap_equiv {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    (∀ θ : ℝ, ∀ w : Cartesian,
      invJacLinMap L α hL hα₀ hα₁ p ⟨rotEquiv θ x.1, rotEquiv_mem_closure θ x.2⟩ (rotEquiv θ w) =
        rotEquiv θ (invJacLinMap L α hL hα₀ hα₁ p x w)) ∧
    (∀ w : Cartesian,
      invJacLinMap L α hL hα₀ hα₁ p ⟨refEquiv x.1, refEquiv_mem_closure x.2⟩ (refEquiv w) =
        refEquiv (invJacLinMap L α hL hα₀ hα₁ p x w)) := by
  have hInvR : ∀ (y₁ y₂ : ↥cylinderClosure), y₁.1 2 = y₂.1 2 →
      (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val y₁ =
        (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val y₂ :=
    fun y₁ y₂ h => cyl1RingInverse_zOnly hα₀ (vCyl1 L α hL hα₀ hα₁ p)
      (fun a b hab => by change liftCircle L p.2.1 (a.1 2) = liftCircle L p.2.1 (b.1 2); rw [hab])
      y₁ y₂ h
  have hInvZ : ∀ (y₁ y₂ : ↥cylinderClosure), y₁.1 2 = y₂.1 2 →
      (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val y₁ =
        (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val y₂ :=
    fun y₁ y₂ h => cyl1RingInverse_zOnly hα₀ (zDerivCyl1 L α hL hα₀ hα₁ p)
      (fun a b hab => by simp only [zDerivCyl1_val_apply, hab]) y₁ y₂ h
  have hShearC : ∀ (y₁ y₂ : ↥cylinderClosure), y₁.1 2 = y₂.1 2 →
      (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val y₁ =
        (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val y₂ := fun y₁ y₂ h => by
    change -(
      (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val y₁ *
      (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val y₁ *
      (cyl1Val L α ℝ (vpCyl1 L α hL hα₀ hα₁ p)).val y₁) = -(
      (cyl1Val L α ℝ (invRCyl1 L α hL hα₀ hα₁ p)).val y₂ *
      (cyl1Val L α ℝ (invZCyl1 L α hL hα₀ hα₁ p)).val y₂ *
      (cyl1Val L α ℝ (vpCyl1 L α hL hα₀ hα₁ p)).val y₂)
    rw [hInvR y₁ y₂ h, hInvZ y₁ y₂ h, vpCyl1_val_apply, vpCyl1_val_apply, h]
  have hShear0 : ∀ θ : ℝ,
      (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val
        ⟨rotEquiv θ x.1, rotEquiv_mem_closure θ x.2⟩ =
      Real.cos θ * (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x -
      Real.sin θ * (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x := fun θ => by
    change (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val
        ⟨rotEquiv θ x.1, rotEquiv_mem_closure θ x.2⟩ * (rotEquiv θ x.1) 0 = _
    rw [hShearC _ x (by simp [rotEquiv_apply, rotateCartesian])]
    change _ * (Real.cos θ * x.1 0 - Real.sin θ * x.1 1) =
      Real.cos θ * ((cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val x * x.1 0) -
      Real.sin θ * ((cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val x * x.1 1)
    ring
  have hShear1 : ∀ θ : ℝ,
      (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val
        ⟨rotEquiv θ x.1, rotEquiv_mem_closure θ x.2⟩ =
      Real.sin θ * (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x +
      Real.cos θ * (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x := fun θ => by
    change (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val
        ⟨rotEquiv θ x.1, rotEquiv_mem_closure θ x.2⟩ * (rotEquiv θ x.1) 1 = _
    rw [hShearC _ x (by simp [rotEquiv_apply, rotateCartesian])]
    change _ * (Real.sin θ * x.1 0 + Real.cos θ * x.1 1) =
      Real.sin θ * ((cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val x * x.1 0) +
      Real.cos θ * ((cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val x * x.1 1)
    ring
  refine ⟨fun θ w => ?_, fun w => ?_⟩
  · ext i; fin_cases i
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨rotEquiv θ x.1, _⟩ (rotEquiv θ w) 0 =
        Real.cos θ * invJacLinMap L α hL hα₀ hα₁ p x w 0 -
        Real.sin θ * invJacLinMap L α hL hα₀ hα₁ p x w 1
      rw [invJacLinMap_apply_0, invJacLinMap_apply_0, invJacLinMap_apply_1,
        hInvR _ x (by simp [rotEquiv_apply, rotateCartesian]), hShear0 θ]
      change _ * (Real.cos θ * w 0 - Real.sin θ * w 1) + _ * w 2 = _
      ring
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨rotEquiv θ x.1, _⟩ (rotEquiv θ w) 1 =
        Real.sin θ * invJacLinMap L α hL hα₀ hα₁ p x w 0 +
        Real.cos θ * invJacLinMap L α hL hα₀ hα₁ p x w 1
      rw [invJacLinMap_apply_1, invJacLinMap_apply_0, invJacLinMap_apply_1,
        hInvR _ x (by simp [rotEquiv_apply, rotateCartesian]), hShear1 θ]
      change _ * (Real.sin θ * w 0 + Real.cos θ * w 1) + _ * w 2 = _
      ring
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨rotEquiv θ x.1, _⟩ (rotEquiv θ w) 2 =
        invJacLinMap L α hL hα₀ hα₁ p x w 2
      rw [invJacLinMap_apply_2, invJacLinMap_apply_2,
        hInvZ _ x (by simp [rotEquiv_apply, rotateCartesian])]
      simp [rotEquiv_apply, rotateCartesian]
  · have hS0Ref : (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val
        ⟨refEquiv x.1, refEquiv_mem_closure x.2⟩ =
        (cyl1Val L α ℝ (shear0Cyl1 L α hL hα₀ hα₁ p)).val x := by
      change (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val
          ⟨refEquiv x.1, refEquiv_mem_closure x.2⟩ * (refEquiv x.1) 0 = _
      rw [hShearC _ x (by simp [refEquiv_apply])]
      simp [refEquiv_apply]
      rfl
    have hS1Ref : (cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val
        ⟨refEquiv x.1, refEquiv_mem_closure x.2⟩ =
        -(cyl1Val L α ℝ (shear1Cyl1 L α hL hα₀ hα₁ p)).val x := by
      change (cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val
          ⟨refEquiv x.1, refEquiv_mem_closure x.2⟩ * (refEquiv x.1) 1 = _
      rw [hShearC _ x (by simp [refEquiv_apply])]
      change _ * (-x.1 1) = -((cyl1Val L α ℝ (shearCoeffCyl1 L α hL hα₀ hα₁ p)).val x * x.1 1)
      ring
    ext i; fin_cases i
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨refEquiv x.1, _⟩ (refEquiv w) 0 =
        invJacLinMap L α hL hα₀ hα₁ p x w 0
      rw [invJacLinMap_apply_0, invJacLinMap_apply_0,
        hInvR _ x (by simp [refEquiv_apply]), hS0Ref]
      simp [refEquiv_apply]
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨refEquiv x.1, _⟩ (refEquiv w) 1 =
        -(invJacLinMap L α hL hα₀ hα₁ p x w 1)
      rw [invJacLinMap_apply_1, invJacLinMap_apply_1,
        hInvR _ x (by simp [refEquiv_apply]), hS1Ref]
      have hw1 : refEquiv w 1 = -w 1 := by simp [refEquiv_apply]
      have hw2 : refEquiv w 2 = w 2 := by simp [refEquiv_apply]
      rw [hw1, hw2]
      ring
    · change invJacLinMap L α hL hα₀ hα₁ p ⟨refEquiv x.1, _⟩ (refEquiv w) 2 =
        invJacLinMap L α hL hα₀ hα₁ p x w 2
      rw [invJacLinMap_apply_2, invJacLinMap_apply_2,
        hInvZ _ x (by simp [refEquiv_apply])]
      simp [refEquiv_apply]

private theorem clm_sum_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*} (s : Finset ι)
    (f : ι → X →L[ℝ] Y) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem inner_single_one (j : Fin 3) (v : Cartesian) :
    ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ = v j := by
  fin_cases j <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

private theorem fin3_sum_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : Fin 3 → ℝ) (v : M) : (∑ j : Fin 3, f j) • v = ∑ j : Fin 3, f j • v :=
  Finset.sum_smul

private def compBilinCLM (D : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (M : Cartesian →L[ℝ] Cartesian) : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian :=
  ({ toFun := fun v => (D (M v)).comp M
     map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun w => by
       simp [M.map_add, D.map_add]
     map_smul' := fun r v => ContinuousLinearMap.ext fun w => by
       simp [M.map_smul, D.map_smul] } :
    Cartesian →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian)).toContinuousLinearMap

private theorem compBilinCLM_apply (D : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (M : Cartesian →L[ℝ] Cartesian) (v w : Cartesian) :
    compBilinCLM D M v w = D (M v) (M w) := rfl

private theorem cyl1Deriv_equiv_of_eq {L α : ℝ} (T : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hT_cl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (f₁ f₂ : Cyl1 L α Cartesian)
    (hf : ∀ y : ↥cylinderClosure, (cyl1Val L α Cartesian f₁).val ⟨T y.1, hT_cl y.1 y.2⟩ =
      T ((cyl1Val L α Cartesian f₂).val y))
    (v : Cartesian) (y : ↥cylinderClosure) :
    (cyl1Deriv L α Cartesian f₁).val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
      T ((cyl1Deriv L α Cartesian f₂).val y v) := by
  classical
  let Lhs : Cartesian → Cartesian := fun z =>
    if hz : z ∈ cylinderClosure then
      (cyl1Deriv L α Cartesian f₁).val ⟨T z, hT_cl z hz⟩ (T v)
    else 0
  let Rhs : Cartesian → Cartesian := fun z =>
    if hz : z ∈ cylinderClosure then T ((cyl1Deriv L α Cartesian f₂).val ⟨z, hz⟩ v)
    else 0
  have hContL : ContinuousOn Lhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun z => (cyl1Deriv L α Cartesian f₁).val.toCartesian (T z) (T v))
        cylinderClosure :=
      (ContinuousLinearMap.apply ℝ Cartesian (T v)).continuous.comp_continuousOn
        ((cyl1Deriv L α Cartesian f₁).val.continuousOn_toCartesian.comp
          T.continuous.continuousOn hT_cl)
    refine hPre.congr fun z hz => ?_
    dsimp only [Lhs]
    simp [hz]
    rw [CylinderHolder.toCartesian_apply_mem _ (hT_cl z hz)]
  have hContR : ContinuousOn Rhs cylinderClosure := by
    have hPre : ContinuousOn
        (fun z => T ((cyl1Deriv L α Cartesian f₂).val.toCartesian z v))
        cylinderClosure :=
      T.continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian v).continuous.comp_continuousOn
          (cyl1Deriv L α Cartesian f₂).val.continuousOn_toCartesian)
    refine hPre.congr fun z hz => ?_
    dsimp only [Rhs]
    simp [hz]
    rw [CylinderHolder.toCartesian_apply_mem _ hz]
  have hTubeEq : EqOn Lhs Rhs cylinderTube := by
    intro z hz
    have hzCl := subset_cylinderClosure_of_mem_tube hz
    have hTz := hT_tube z hz
    have h1 : HasFDerivAt
        (fun q => (cyl1Val L α Cartesian f₁).val.toCartesian (T q))
        (((cyl1Deriv L α Cartesian f₁).val ⟨T z, hT_cl z hzCl⟩).comp T) z :=
      (f₁.toSub.property (T z) hTz).comp z T.hasFDerivAt
    have hEq : (fun q => T ((cyl1Val L α Cartesian f₂).val.toCartesian q)) =ᶠ[𝓝 z]
        (fun q => (cyl1Val L α Cartesian f₁).val.toCartesian (T q)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hz] with q hq
      have hqCl := subset_cylinderClosure_of_mem_tube hq
      rw [CylinderHolder.toCartesian_apply_mem _ (hT_cl q hqCl),
        CylinderHolder.toCartesian_apply_mem _ hqCl]
      exact (hf ⟨q, hqCl⟩).symm
    have h2 : HasFDerivAt
        (fun q => T ((cyl1Val L α Cartesian f₂).val.toCartesian q))
        (T.comp ((cyl1Deriv L α Cartesian f₂).val ⟨z, hzCl⟩)) z :=
      T.hasFDerivAt.comp z (f₂.toSub.property z hz)
    have hDer := congrArg (fun f : Cartesian →L[ℝ] Cartesian => f v)
      ((h1.congr_of_eventuallyEq hEq).unique h2)
    dsimp only [Lhs, Rhs]
    simp [hzCl]
    exact hDer
  have hy := eqOn_cylinderClosure_of_eqOn_tube hContL hContR hTubeEq y.2
  dsimp only [Lhs, Rhs] at hy
  simp [y.2] at hy
  exact hy

private def mwBasis (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : Fin 3 → Cyl1 L α Cartesian := fun j =>
  match j with
  | 0 => cyl1Comp L α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1)) (invRCyl1 L α hL hα₀ hα₁ p)
  | 1 => cyl1Comp L α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single 1 1)) (invRCyl1 L α hL hα₀ hα₁ p)
  | 2 =>
      cyl1Comp L α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single 0 1)) (shear0Cyl1 L α hL hα₀ hα₁ p) +
      cyl1Comp L α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single 1 1)) (shear1Cyl1 L α hL hα₀ hα₁ p) +
      cyl1Comp L α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single 2 1)) (invZCyl1 L α hL hα₀ hα₁ p)

private theorem mwBasis_val {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (j : Fin 3) (y : ↥cylinderClosure) :
    (cyl1Val L α Cartesian (mwBasis L α hL hα₀ hα₁ p j)).val y =
      invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1) := by
  have hCompV (f : Cyl1 L α ℝ) (vec : Cartesian) :
      (cyl1Val L α Cartesian (cyl1Comp L α
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vec) f)).val y =
        ((cyl1Val L α ℝ f).val y) • vec := rfl
  have hAddP (a b : PeriodicCyl0 L α Cartesian) : (a + b).val y = a.val y + b.val y := rfl
  fin_cases j
  · dsimp only [mwBasis]; rw [hCompV]
    ext i; fin_cases i <;>
      simp [invJacLinMap_apply_0, invJacLinMap_apply_1, invJacLinMap_apply_2]
  · dsimp only [mwBasis]; rw [hCompV]
    ext i; fin_cases i <;>
      simp [invJacLinMap_apply_0, invJacLinMap_apply_1, invJacLinMap_apply_2]
  · dsimp only [mwBasis]
    rw [map_add, map_add, hAddP, hAddP, hCompV, hCompV, hCompV]
    ext i; fin_cases i <;>
      simp [invJacLinMap_apply_0, invJacLinMap_apply_1, invJacLinMap_apply_2]

private theorem mwBasis_deriv {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (k : Fin 3) (v : Cartesian) (y : ↥cylinderClosure) :
    (cyl1Deriv L α Cartesian (mwBasis L α hL hα₀ hα₁ p k)).val y v =
      ∑ i : Fin 3,
        ((cyl1Deriv L α ℝ (invJacEntry L α hL hα₀ hα₁ i k p)).val y v) •
          EuclideanSpace.single i 1 := by
  have hCompD (f : Cyl1 L α ℝ) (vec : Cartesian) :
      (cyl1Deriv L α Cartesian (cyl1Comp L α
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vec) f)).val y v =
        ((cyl1Deriv L α ℝ f).val y v) • vec := by
    rw [cyl1Deriv_cyl1Comp]; rfl
  have hAddP (a b : PeriodicCyl0 L α (Cartesian →L[ℝ] Cartesian)) :
      (a + b).val y v = a.val y v + b.val y v := rfl
  fin_cases k
  · dsimp only [mwBasis]; rw [hCompD]
    ext i; fin_cases i <;> simp [invJacEntry, Fin.sum_univ_three] <;> rfl
  · dsimp only [mwBasis]; rw [hCompD]
    ext i; fin_cases i <;> simp [invJacEntry, Fin.sum_univ_three] <;> rfl
  · dsimp only [mwBasis]
    rw [map_add, map_add, hAddP, hAddP, hCompD, hCompD, hCompD]
    ext i; fin_cases i <;> simp [invJacEntry, Fin.sum_univ_three]

/-- Helper vector `d_M(p)(x) = ∑ j m, (∂_{y_m} M(p) e_j) M_{mj}(p)` in `Cartesian`. -/
private def invJacDriftVec (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) : Cartesian :=
  ∑ k : Fin 3, (lapCoeff1 L α hL hα₀ hα₁ k p).val x • EuclideanSpace.single k 1

/-- Equivariance of `invJacDriftVec` under any orthogonal transformation `T`
satisfying `invJacLinMap(T x)(T w) = T (invJacLinMap x w)`. -/
private theorem invJacDriftVec_equiv {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (T : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hT_cl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (hM : ∀ x : ↥cylinderClosure, ∀ w : Cartesian,
      invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T w) =
        T (invJacLinMap L α hL hα₀ hα₁ p x w))
    (hDiag : ∀ F : Type, ∀ [NormedAddCommGroup F], ∀ [NormedSpace ℝ F],
      ∀ B : Cartesian →L[ℝ] Cartesian →L[ℝ] F,
      (∑ j : Fin 3, B (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single j 1))) =
        ∑ j : Fin 3, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
    (x : ↥cylinderClosure) :
    invJacDriftVec L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ =
      T (invJacDriftVec L α hL hα₀ hα₁ p x) := by
  classical
  let mb := mwBasis L α hL hα₀ hα₁ p
  let MwCyl1 (w : Cartesian) : Cyl1 L α Cartesian := ∑ j : Fin 3, (w j) • mb j
  have hMw_val (w : Cartesian) (y : ↥cylinderClosure) :
      (cyl1Val L α Cartesian (MwCyl1 w)).val y = invJacLinMap L α hL hα₀ hα₁ p y w := by
    have hSum : w = ∑ j : Fin 3, (w j) • EuclideanSpace.single j (1 : ℝ) :=
      cartesian_eq_sum_single w
    conv_rhs => rw [hSum, map_sum]
    simp only [MwCyl1, map_sum, map_smul, periodicCyl0_sum_val]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w j • (cyl1Val L α Cartesian (mb j)).val y =
      w j • invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)
    rw [mwBasis_val hL hα₀ hα₁ p j y]
  have hMw_equiv (w : Cartesian) (y : ↥cylinderClosure) :
      (cyl1Val L α Cartesian (MwCyl1 (T w))).val ⟨T y.1, hT_cl y.1 y.2⟩ =
        T ((cyl1Val L α Cartesian (MwCyl1 w)).val y) := by
    rw [hMw_val, hMw_val, hM y w]
  have hDerivEq (w v : Cartesian) (y : ↥cylinderClosure) :
      (cyl1Deriv L α Cartesian (MwCyl1 (T w))).val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
        T ((cyl1Deriv L α Cartesian (MwCyl1 w)).val y v) :=
    cyl1Deriv_equiv_of_eq T hT_tube hT_cl (MwCyl1 (T w)) (MwCyl1 w) (hMw_equiv w) v y
  have hDriftEq (y : ↥cylinderClosure) :
      invJacDriftVec L α hL hα₀ hα₁ p y =
        ∑ j : Fin 3, (cyl1Deriv L α Cartesian (mb j)).val y
          (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)) := by
    have hRhs (j : Fin 3) :
        (cyl1Deriv L α Cartesian (mb j)).val y
          (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)) =
        ∑ m : Fin 3, ∑ i : Fin 3,
          ((partialCyl1CLM L α m (invJacEntry L α hL hα₀ hα₁ i j p)).val y *
            (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val y) •
              EuclideanSpace.single i 1 := by
      have hVec : invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1) =
          ∑ m : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ m j p)).val y •
            EuclideanSpace.single m 1 := by
        rw [cartesian_eq_sum_single (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [invJacLinMap_single]
      rw [hVec, map_sum ((cyl1Deriv L α Cartesian (mb j)).val y) _ _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [((cyl1Deriv L α Cartesian (mb j)).val y).map_smul,
        mwBasis_deriv hL hα₀ hα₁ p j (EuclideanSpace.single m 1) y, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]; rfl
    simp_rw [hRhs]
    conv_rhs =>
      arg 2; ext j; rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
    unfold invJacDriftVec lapCoeff1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [periodicCyl0_sum_val, fin3_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [periodicCyl0_sum_val, fin3_sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [cyl0Mul_apply]
  let B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    ({ toFun := fun w =>
        ({ toFun := fun u => ∑ j : Fin 3, (w j) •
            ((cyl1Deriv L α Cartesian (mb j)).val ⟨T x.1, hT_cl x.1 x.2⟩
              (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ u))
           map_add' := fun u₁ u₂ => by
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun j _ => ?_
             rw [(invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩).map_add,
               ((cyl1Deriv L α Cartesian (mb j)).val ⟨T x.1, hT_cl x.1 x.2⟩).map_add,
               smul_add]
           map_smul' := fun r u => by
             rw [Finset.smul_sum]
             refine Finset.sum_congr rfl fun j _ => ?_
             rw [(invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩).map_smul,
               ((cyl1Deriv L α Cartesian (mb j)).val ⟨T x.1, hT_cl x.1 x.2⟩).map_smul,
               smul_comm]
             rfl } :
            Cartesian →ₗ[ℝ] Cartesian).toContinuousLinearMap
       map_add' := fun w₁ w₂ => ContinuousLinearMap.ext fun u => by
         simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun r w => ContinuousLinearMap.ext fun u => by
         simp [mul_smul, Finset.smul_sum] } :
        Cartesian →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian)).toContinuousLinearMap
  have hB_eq (w u : Cartesian) :
      B w u = (cyl1Deriv L α Cartesian (MwCyl1 w)).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ u) := by
    change ∑ j : Fin 3, (w j) • ((cyl1Deriv L α Cartesian (mb j)).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ u)) = _
    simp only [MwCyl1, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => rfl
  have hB_single (j : Fin 3) :
      B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        (cyl1Deriv L α Cartesian (mb j)).val ⟨T x.1, hT_cl x.1 x.2⟩
          (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (EuclideanSpace.single j 1)) := by
    change ∑ k : Fin 3, (EuclideanSpace.single j (1 : ℝ) k) •
        ((cyl1Deriv L α Cartesian (mb k)).val ⟨T x.1, hT_cl x.1 x.2⟩
          (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (EuclideanSpace.single j 1))) = _
    fin_cases j <;> simp
  have hB_T (j : Fin 3) :
      B (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single j 1)) =
        T ((cyl1Deriv L α Cartesian (mb j)).val x
          (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))) := by
    rw [hB_eq, hM x (EuclideanSpace.single j 1)]
    have hEqMw : MwCyl1 (EuclideanSpace.single j 1) = mb j := by
      dsimp only [MwCyl1]
      fin_cases j <;> simp
    simpa only [hEqMw] using
      hDerivEq (EuclideanSpace.single j 1)
        (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1)) x
  rw [hDriftEq ⟨T x.1, hT_cl x.1 x.2⟩, hDriftEq x]
  simp_rw [← hB_single]
  rw [← hDiag Cartesian B, map_sum]
  exact Finset.sum_congr rfl fun j _ => hB_T j

private def stokesLap2At {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hu : Cyl2 L α Cartesian) (y : ↥cylinderClosure) : Cartesian :=
  ∑ j : Fin 3, ((cyl2D2 L α Cartesian hu).val y
    (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)))
    (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))

private theorem stokesLap2At_eq {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hu : Cyl2 L α Cartesian) (y : ↥cylinderClosure) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      (periodicCylSMulCLM L α Cartesian (lapCoeff2 L α hL hα₀ hα₁ a b p)
        (uD2VecCLM L α a b hu))).val y =
      stokesLap2At hL hα₀ hα₁ p hu y := by
  have hVec (j : Fin 3) :
      invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1) =
        ∑ a : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ a j p)).val y •
          EuclideanSpace.single a 1 := by
    rw [cartesian_eq_sum_single (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (· • EuclideanSpace.single a 1) (invJacLinMap_single hL hα₀ hα₁ p y a j)
  have hTerm (j : Fin 3) :
      ((cyl2D2 L α Cartesian hu).val y
        (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)))
        (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ a j p)).val y *
         (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ b j p)).val y) •
        (((cyl2D2 L α Cartesian hu).val y (EuclideanSpace.single a 1))
          (EuclideanSpace.single b 1)) := by
    conv_lhs => arg 1; rw [hVec j, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_apply, hVec j, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_smul]
  simp only [stokesLap2At]
  simp_rw [hTerm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext a; rw [Finset.sum_comm]
  rw [periodicCyl0_sum_val]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [periodicCyl0_sum_val]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [periodicCylSMulCLM_apply, uD2VecCLM_apply]
  unfold lapCoeff2
  rw [periodicCyl0_sum_val]
  exact (fin3_sum_smul
    (fun j => (cyl0Mul L α
      (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ a j p))
      (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ b j p))).val y) _).trans
    (Finset.sum_congr rfl fun j _ => congrArg (· • _) (cyl0Mul_apply _ _ y))

private theorem stokesLap1At_eq {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hu : Cyl2 L α Cartesian) (y : ↥cylinderClosure) :
    (∑ k : Fin 3, periodicCylSMulCLM L α Cartesian (lapCoeff1 L α hL hα₀ hα₁ k p)
      (uD1VecCLM L α k hu)).val y =
      (cyl2D1 L α Cartesian hu).val y (invJacDriftVec L α hL hα₀ hα₁ p y) := by
  unfold invJacDriftVec
  refine (periodicCyl0_sum_val Finset.univ _ y).trans ((Finset.sum_congr rfl fun k _ => ?_).trans
    (map_sum ((cyl2D1 L α Cartesian hu).val y)
      (fun k => (lapCoeff1 L α hL hα₀ hα₁ k p).val y • EuclideanSpace.single k 1)
      Finset.univ).symm)
  exact (periodicCylSMulCLM_apply (lapCoeff1 L α hL hα₀ hα₁ k p)
    (uD1VecCLM L α k hu) y).trans
    (((cyl2D1 L α Cartesian hu).val y).map_smul _ _).symm

private def stokesGradAt {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hπ : Cyl1 L α ℝ) (y : ↥cylinderClosure) : Cartesian :=
  ∑ j : Fin 3,
    ((cyl1Deriv L α ℝ hπ).val y (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))) •
      EuclideanSpace.single j 1

private theorem stokesGradAt_eq {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (hπ : Cyl1 L α ℝ) (y : ↥cylinderClosure) :
    (∑ j : Fin 3, ∑ k : Fin 3,
      periodicCylSMulCLM L α Cartesian
        (cyl0Mul L α (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p))
          (partialCyl1CLM L α k hπ))
        (periodicCyl0Const L α (EuclideanSpace.single j 1))).val y =
      stokesGradAt hL hα₀ hα₁ p hπ y := by
  simp only [stokesGradAt]
  rw [periodicCyl0_sum_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [periodicCyl0_sum_val]
  have hVec : invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1) =
      ∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
        EuclideanSpace.single k 1 := by
    rw [cartesian_eq_sum_single (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (· • EuclideanSpace.single k 1) (invJacLinMap_single hL hα₀ hα₁ p y k j)
  have hD1Sum : (cyl1Deriv L α ℝ hπ).val y
      (∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
        EuclideanSpace.single k 1) =
      ∑ k : Fin 3, (cyl1Deriv L α ℝ hπ).val y
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
          EuclideanSpace.single k 1) :=
    map_sum ((cyl1Deriv L α ℝ hπ).val y) _ _
  rw [hVec, hD1Sum, fin3_sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hConst : (periodicCyl0Const L α (EuclideanSpace.single j (1 : ℝ))).val y =
      EuclideanSpace.single j 1 := rfl
  rw [periodicCylSMulCLM_apply, cyl0Mul_apply, partialCyl1CLM_apply,
    hConst, ((cyl1Deriv L α ℝ hπ).val y).map_smul, smul_eq_mul]

private theorem stokesMomRawOp_eq_pointwise {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (u : VelO2Space L α) (π : PresO2Space L α) (ℓ : ℝ) (y : ↥cylinderClosure) :
    (stokesMomRawOp L α hL hα₀ hα₁ p (u, π, ℓ)).val y =
      (-(stokesLap2At hL hα₀ hα₁ p u.toSub.val y) -
          (cyl2D1 L α Cartesian u.toSub.val).val y (invJacDriftVec L α hL hα₀ hα₁ p y)) +
        stokesGradAt hL hα₀ hα₁ p π.toSub.val y - ℓ • EuclideanSpace.single 2 1 := by
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  let presCoe : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
    (SubspaceWrap.subtypeL (presO2Submodule L α)).comp
      ((ContinuousLinearMap.fst ℝ (PresO2Space L α) ℝ).comp
        (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))
  let ellCoe : SolSpace L α →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (PresO2Space L α) ℝ).comp
      (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  let basisAxis : Fin 3 → PeriodicCyl0 L α ℝ →L[ℝ] PeriodicCyl0 L α Cartesian := fun j =>
    (periodicCylSMulCLM L α Cartesian).flip
      (periodicCyl0Const L α (EuclideanSpace.single j (1 : ℝ)))
  have hl2 :
      ((∑ a : Fin 3, ∑ b : Fin 3,
          liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD2VecCLM L α a b).comp velCoe)
            (lapCoeff2 L α hL hα₀ hα₁ a b p)) (u, π, ℓ)).val y =
        stokesLap2At hL hα₀ hα₁ p u.toSub.val y := by
    have h1 :
        ((∑ a : Fin 3, ∑ b : Fin 3,
            liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD2VecCLM L α a b).comp velCoe)
              (lapCoeff2 L α hL hα₀ hα₁ a b p)) (u, π, ℓ)).val y =
          ∑ a : Fin 3, ∑ b : Fin 3,
            (periodicCylSMulCLM L α Cartesian (lapCoeff2 L α hL hα₀ hα₁ a b p)
              (uD2VecCLM L α a b u.toSub.val)).val y := by
      rw [clm_sum_apply Finset.univ _ (u, π, ℓ), periodicCyl0_sum_val Finset.univ _ y]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [clm_sum_apply Finset.univ _ (u, π, ℓ), periodicCyl0_sum_val Finset.univ _ y]
      refine Finset.sum_congr rfl fun b _ => rfl
    exact h1.trans (stokesLap2At_eq hL hα₀ hα₁ p u.toSub.val y)
  have hl1 :
      ((∑ k : Fin 3,
          liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD1VecCLM L α k).comp velCoe)
            (lapCoeff1 L α hL hα₀ hα₁ k p)) (u, π, ℓ)).val y =
        (cyl2D1 L α Cartesian u.toSub.val).val y (invJacDriftVec L α hL hα₀ hα₁ p y) := by
    have h1 :
        ((∑ k : Fin 3,
            liftBilinLeft (periodicCylSMulCLM L α Cartesian) ((uD1VecCLM L α k).comp velCoe)
              (lapCoeff1 L α hL hα₀ hα₁ k p)) (u, π, ℓ)).val y =
          ∑ k : Fin 3,
            (periodicCylSMulCLM L α Cartesian (lapCoeff1 L α hL hα₀ hα₁ k p)
              (uD1VecCLM L α k u.toSub.val)).val y := by
      rw [clm_sum_apply Finset.univ _ (u, π, ℓ), periodicCyl0_sum_val Finset.univ _ y]
      refine Finset.sum_congr rfl fun k _ => rfl
    exact h1.trans (stokesLap1At_eq hL hα₀ hα₁ p u.toSub.val y)
  have hgr :
      ((∑ j : Fin 3, ∑ k : Fin 3,
          liftBilinBoth (basisAxis j) (periodicCylSMulCLM L α ℝ)
            ((partialCyl1CLM L α k).comp presCoe)
            (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p))) (u, π, ℓ)).val y =
        stokesGradAt hL hα₀ hα₁ p π.toSub.val y := by
    have h1 :
        ((∑ j : Fin 3, ∑ k : Fin 3,
            liftBilinBoth (basisAxis j) (periodicCylSMulCLM L α ℝ)
              ((partialCyl1CLM L α k).comp presCoe)
              (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p))) (u, π, ℓ)).val y =
          ∑ j : Fin 3, ∑ k : Fin 3,
            (periodicCylSMulCLM L α Cartesian
              (cyl0Mul L α (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p))
                (partialCyl1CLM L α k π.toSub.val))
              (periodicCyl0Const L α (EuclideanSpace.single j 1))).val y := by
      rw [clm_sum_apply Finset.univ _ (u, π, ℓ), periodicCyl0_sum_val Finset.univ _ y]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [clm_sum_apply Finset.univ _ (u, π, ℓ), periodicCyl0_sum_val Finset.univ _ y]
      refine Finset.sum_congr rfl fun k _ => rfl
    exact h1.trans (stokesGradAt_eq hL hα₀ hα₁ p π.toSub.val y)
  have hell :
      ((ContinuousLinearMap.smulRight ellCoe
          (periodicCyl0Const L α (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) (u, π, ℓ)).val y =
        ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg Neg.neg hl2) hl1) hgr) hell

private theorem stokesMomRawOp_equiv_of_orth {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (sol : SolSpace L α)
    (T : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hT_cl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (hM : ∀ x : ↥cylinderClosure, ∀ w : Cartesian,
      invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T w) =
        T (invJacLinMap L α hL hα₀ hα₁ p x w))
    (hDiag : ∀ F : Type, ∀ [NormedAddCommGroup F], ∀ [NormedSpace ℝ F],
      ∀ B : Cartesian →L[ℝ] Cartesian →L[ℝ] F,
      (∑ j : Fin 3, B (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single j 1))) =
        ∑ j : Fin 3, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
    (hTe2 : T (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1)
    (huVal : ∀ x : ↥cylinderClosure,
      (cyl2Val L α Cartesian sol.1.toSub.val).val ⟨T x.1, hT_cl x.1 x.2⟩ =
        T ((cyl2Val L α Cartesian sol.1.toSub.val).val x))
    (hπVal : ∀ x : ↥cylinderClosure,
      (cyl1Val L α ℝ sol.2.1.toSub.val).val ⟨T x.1, hT_cl x.1 x.2⟩ =
        (cyl1Val L α ℝ sol.2.1.toSub.val).val x) :
    ∀ x : ↥cylinderClosure,
      (stokesMomRawOp L α hL hα₀ hα₁ p sol).val ⟨T x.1, hT_cl x.1 x.2⟩ =
        T ((stokesMomRawOp L α hL hα₀ hα₁ p sol).val x) := by
  rcases sol with ⟨u, π, ℓ⟩
  intro x
  let hu : Cyl2 L α Cartesian := u.toSub.val
  let hπ : Cyl1 L α ℝ := π.toSub.val
  have huD1 : ∀ y : ↥cylinderClosure, ∀ w : Cartesian,
      (cyl2D1 L α Cartesian hu).val ⟨T y.1, hT_cl y.1 y.2⟩ (T w) =
        T ((cyl2D1 L α Cartesian hu).val y w) :=
    cyl1Deriv_equiv_of_isometry T T hT_tube hT_cl (cyl2ToCyl1 L α Cartesian hu) huVal
  have huD2 : ∀ y : ↥cylinderClosure, ∀ v w : Cartesian,
      ((cyl2D2 L α Cartesian hu).val ⟨T y.1, hT_cl y.1 y.2⟩ (T v)) (T w) =
        T (((cyl2D2 L α Cartesian hu).val y v) w) :=
    cyl2D2_equiv_of_isometry T T hT_tube hT_cl hu huVal
  have hπD1 : ∀ y : ↥cylinderClosure, ∀ w : Cartesian,
      (cyl1Deriv L α ℝ hπ).val ⟨T y.1, hT_cl y.1 y.2⟩ (T w) =
        (cyl1Deriv L α ℝ hπ).val y w :=
    cyl1Deriv_equiv_of_isometry T (ContinuousLinearMap.id ℝ ℝ) hT_tube hT_cl hπ hπVal
  have hLap2_equiv : stokesLap2At hL hα₀ hα₁ p hu ⟨T x.1, hT_cl x.1 x.2⟩ =
      T (stokesLap2At hL hα₀ hα₁ p hu x) := by
    let B₂ : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian :=
      compBilinCLM ((cyl2D2 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩)
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩)
    change (∑ j : Fin 3, B₂ (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) =
      T (stokesLap2At hL hα₀ hα₁ p hu x)
    rw [← hDiag Cartesian B₂]
    unfold stokesLap2At
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hStep := compBilinCLM_apply ((cyl2D2 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩)
      (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩)
      (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single j 1))
    have hM1 := hM x (EuclideanSpace.single j 1)
    have hC1 : ((cyl2D2 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩
          (T (EuclideanSpace.single j 1))))
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩
          (T (EuclideanSpace.single j 1))) =
      ((cyl2D2 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩
        (T (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))))
        (T (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))) :=
      congrArg₂ (fun a b => ((cyl2D2 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩ a) b) hM1 hM1
    have hU2 := huD2 x (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))
      (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))
    exact (hStep.trans hC1).trans hU2
  have hLap1_equiv :
      (cyl2D1 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacDriftVec L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩) =
      T ((cyl2D1 L α Cartesian hu).val x (invJacDriftVec L α hL hα₀ hα₁ p x)) :=
    (congrArg ((cyl2D1 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩)
      (invJacDriftVec_equiv hL hα₀ hα₁ p T hT_tube hT_cl hM hDiag x)).trans
      (huD1 x (invJacDriftVec L α hL hα₀ hα₁ p x))
  have hGrad_equiv : stokesGradAt hL hα₀ hα₁ p hπ ⟨T x.1, hT_cl x.1 x.2⟩ =
      T (stokesGradAt hL hα₀ hα₁ p hπ x) := by
    let BG : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian :=
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian).comp
        (((cyl1Deriv L α ℝ hπ).val ⟨T x.1, hT_cl x.1 x.2⟩).comp
          (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩))
    change (∑ j : Fin 3, BG (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) =
      T (stokesGradAt hL hα₀ hα₁ p hπ x)
    rw [← hDiag Cartesian BG]
    unfold stokesGradAt
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((cyl1Deriv L α ℝ hπ).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T (EuclideanSpace.single j 1)))) •
        (T (EuclideanSpace.single j 1)) =
      T (((cyl1Deriv L α ℝ hπ).val x
        (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))) •
        EuclideanSpace.single j 1)
    have hM1 := hM x (EuclideanSpace.single j 1)
    have hP1 := hπD1 x (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))
    have hC1 : ((cyl1Deriv L α ℝ hπ).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T (EuclideanSpace.single j 1)))) •
        (T (EuclideanSpace.single j 1)) =
      ((cyl1Deriv L α ℝ hπ).val x
        (invJacLinMap L α hL hα₀ hα₁ p x (EuclideanSpace.single j 1))) •
        (T (EuclideanSpace.single j 1)) :=
      congrArg (· • T (EuclideanSpace.single j 1))
        ((congrArg ((cyl1Deriv L α ℝ hπ).val ⟨T x.1, hT_cl x.1 x.2⟩) hM1).trans hP1)
    exact hC1.trans (T.map_smul _ _).symm
  dsimp only [hu, hπ] at hLap2_equiv hLap1_equiv hGrad_equiv
  rw [stokesMomRawOp_eq_pointwise hL hα₀ hα₁ p u π ℓ ⟨T x.1, hT_cl x.1 x.2⟩,
    stokesMomRawOp_eq_pointwise hL hα₀ hα₁ p u π ℓ x,
    hLap2_equiv, hLap1_equiv, hGrad_equiv]
  simp only [map_sub, map_add, map_neg, map_smul, hTe2]

private theorem stokesMomRawOp_mem_o2Equiv {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (sol : SolSpace L α) :
    stokesMomRawOp L α hL hα₀ hα₁ p sol ∈ cylO2EquivSubmodule L α := by
  intro x
  refine ⟨fun θ => ?_, ?_⟩
  · exact stokesMomRawOp_equiv_of_orth hL hα₀ hα₁ p sol (rotEquiv θ)
      (fun y hy => rotEquiv_mem_tube hy) (fun y hy => rotEquiv_mem_closure θ hy)
      (fun y w => (invJacLinMap_equiv hL hα₀ hα₁ p y).1 θ w)
      (fun F _ _ B => sum_bilin_diag_rot θ B)
      (by ext i; fin_cases i <;> simp [rotEquiv_apply, rotateCartesian])
      (fun y => (sol.1.toSub.property y).1 θ)
      (fun y => (sol.2.1.toSub.property y).1 θ) x
  · exact stokesMomRawOp_equiv_of_orth hL hα₀ hα₁ p sol refEquiv
      (fun y hy => refEquiv_mem_tube hy) (fun y hy => refEquiv_mem_closure hy)
      (fun y w => (invJacLinMap_equiv hL hα₀ hα₁ p y).2 w)
      (fun F _ _ B => sum_bilin_diag_ref B)
      (by ext i; fin_cases i <;> simp [refEquiv_apply])
      (fun y => (sol.1.toSub.property y).2)
      (fun y => (sol.2.1.toSub.property y).2) x

/-- Pulled-back momentum operator into `ForceO2Space L α`. -/
def stokesMomOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : SolSpace L α →L[ℝ] ForceO2Space L α :=
  LinearMap.mkContinuous
    { toFun := fun sol => ⟨⟨stokesMomRawOp L α hL hα₀ hα₁ p sol,
        stokesMomRawOp_mem_o2Equiv hL hα₀ hα₁ p sol⟩⟩
      map_add' := fun s₁ s₂ => SubspaceWrap.ext <| Subtype.ext <| map_add _ s₁ s₂
      map_smul' := fun r s => SubspaceWrap.ext <| Subtype.ext <| map_smul _ r s }
    ‖stokesMomRawOp L α hL hα₀ hα₁ p‖ fun s =>
      (stokesMomRawOp L α hL hα₀ hα₁ p).le_opNorm s

theorem analyticAt_stokesMomOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesMomOp L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_clm_codRestrict_isometry
    (SubspaceWrap.subtypeL (cylO2EquivSubmodule L α)) (fun _ => rfl)
    (fun _ _ h => SubspaceWrap.ext (Subtype.ext h))
    (cylO2EquivSubmodule L α) (isClosed_cylO2EquivSubmodule L α)
    (fun y hy => ⟨⟨y, hy⟩⟩) (fun _ _ => rfl)
    (analyticAt_stokesMomRawOp hL hα₀ hα₁ v₀ ψ₀ hv₀)
    (Eventually.of_forall fun p sol => stokesMomRawOp_mem_o2Equiv hL hα₀ hα₁ p sol)
    (Eventually.of_forall fun _ _ => rfl)

private theorem rotEquiv_inner (θ : ℝ) (u v : Cartesian) :
    ⟪rotEquiv θ u, rotEquiv θ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    rotEquiv_apply, rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hS : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * v 0 - Real.sin θ * v 1) * (Real.cos θ * u 0 - Real.sin θ * u 1) +
        (Real.sin θ * v 0 + Real.cos θ * v 1) * (Real.sin θ * u 0 + Real.cos θ * u 1) +
        v 2 * u 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 * u 0 + v 1 * u 1) + v 2 * u 2 := by ring
    _ = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by rw [hS, one_mul]

private theorem refEquiv_inner (u v : Cartesian) :
    ⟪refEquiv u, refEquiv v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, refEquiv_apply]

private theorem stokesDivRawOp_equiv_of_orth {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (u : VelO2Space L α)
    (T : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hT_cl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (hM : ∀ x : ↥cylinderClosure, ∀ w : Cartesian,
      invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T w) =
        T (invJacLinMap L α hL hα₀ hα₁ p x w))
    (hDiag : ∀ F : Type, ∀ [NormedAddCommGroup F], ∀ [NormedSpace ℝ F],
      ∀ B : Cartesian →L[ℝ] Cartesian →L[ℝ] F,
      (∑ j : Fin 3, B (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single j 1))) =
        ∑ j : Fin 3, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
    (hInner : ∀ a b : Cartesian, ⟪T a, T b⟫_ℝ = ⟪a, b⟫_ℝ)
    (huVal : ∀ x : ↥cylinderClosure,
      (cyl2Val L α Cartesian u.toSub.val).val ⟨T x.1, hT_cl x.1 x.2⟩ =
        T ((cyl2Val L α Cartesian u.toSub.val).val x)) :
    ∀ x : ↥cylinderClosure,
      (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0))).val
          ⟨T x.1, hT_cl x.1 x.2⟩ =
        (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0))).val x := by
  intro x
  let hu : Cyl2 L α Cartesian := u.toSub.val
  have huD1 : ∀ y : ↥cylinderClosure, ∀ w : Cartesian,
      (cyl2D1 L α Cartesian hu).val ⟨T y.1, hT_cl y.1 y.2⟩ (T w) =
        T ((cyl2D1 L α Cartesian hu).val y w) :=
    cyl1Deriv_equiv_of_isometry T T hT_tube hT_cl (cyl2ToCyl1 L α Cartesian hu) huVal
  have hDivAt (y : ↥cylinderClosure) :
      (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0))).val y =
        ∑ j : Fin 3, ⟪EuclideanSpace.single j 1,
          (cyl2D1 L α Cartesian hu).val y (invJacLinMap L α hL hα₀ hα₁ p y
            (EuclideanSpace.single j 1))⟫_ℝ := by
    have hSum :
        (cyl1Val L α ℝ (stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0))).val y =
          ∑ j : Fin 3, ∑ k : Fin 3,
            (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y *
              ((cyl2D1 L α Cartesian hu).val y (EuclideanSpace.single k 1) j) := by
      change (cyl1Val L α ℝ (∑ j : Fin 3, ∑ k : Fin 3,
        liftBilinLeft (cyl1MulCLM L α)
          ((uPartialCyl1CLM L α j k).comp ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
            (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
          (invJacEntry L α hL hα₀ hα₁ k j p) (u, 0, 0))).val y = _
      rw [map_sum, periodicCyl0_sum_val]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, periodicCyl0_sum_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y *
          (cyl1Val L α ℝ (uPartialCyl1CLM L α j k hu)).val y = _
      exact congrArg ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y * ·)
        (uPartialCyl1CLM_val_apply j k hu y)
    rw [hSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hVec : invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1) =
        ∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
          EuclideanSpace.single k 1 := by
      rw [cartesian_eq_sum_single (invJacLinMap L α hL hα₀ hα₁ p y (EuclideanSpace.single j 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [invJacLinMap_single]
    have hD1Sum : (cyl2D1 L α Cartesian hu).val y
        (∑ k : Fin 3, (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
          EuclideanSpace.single k 1) =
        ∑ k : Fin 3, (cyl2D1 L α Cartesian hu).val y
          ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
            EuclideanSpace.single k 1) :=
      map_sum ((cyl2D1 L α Cartesian hu).val y) _ _
    rw [hVec, hD1Sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hD1Smul : (cyl2D1 L α Cartesian hu).val y
        ((cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
          EuclideanSpace.single k 1) =
        (cyl1Val L α ℝ (invJacEntry L α hL hα₀ hα₁ k j p)).val y •
          (cyl2D1 L α Cartesian hu).val y (EuclideanSpace.single k 1) :=
      ((cyl2D1 L α Cartesian hu).val y).map_smul _ _
    rw [hD1Smul, inner_smul_right, inner_single_one]
  rw [hDivAt ⟨T x.1, hT_cl x.1 x.2⟩, hDivAt x]
  let MT := invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩
  let D1 := (cyl2D1 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩
  let BD : Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ :=
    ({ toFun := fun v =>
        ({ toFun := fun w => ⟪w, D1 (MT v)⟫_ℝ
           map_add' := fun w₁ w₂ => inner_add_left _ _ _
           map_smul' := fun r w => inner_smul_left _ _ _ } : Cartesian →ₗ[ℝ] ℝ).toContinuousLinearMap
       map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun w => by
         change ⟪w, D1 (MT (v₁ + v₂))⟫_ℝ = ⟪w, D1 (MT v₁)⟫_ℝ + ⟪w, D1 (MT v₂)⟫_ℝ
         rw [MT.map_add, D1.map_add, inner_add_right]
       map_smul' := fun r v => ContinuousLinearMap.ext fun w => by
         change ⟪w, D1 (MT (r • v))⟫_ℝ = r • ⟪w, D1 (MT v)⟫_ℝ
         rw [MT.map_smul, D1.map_smul, inner_smul_right, smul_eq_mul] } :
        Cartesian →ₗ[ℝ] (Cartesian →L[ℝ] ℝ)).toContinuousLinearMap
  change (∑ j : Fin 3, BD (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = _
  rw [← hDiag ℝ BD]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪T (EuclideanSpace.single j 1),
      (cyl2D1 L α Cartesian hu).val ⟨T x.1, hT_cl x.1 x.2⟩
        (invJacLinMap L α hL hα₀ hα₁ p ⟨T x.1, hT_cl x.1 x.2⟩ (T (EuclideanSpace.single j 1)))⟫_ℝ = _
  rw [hM x (EuclideanSpace.single j 1), huD1 x, hInner]

private theorem stokesDivRawOp_mem_presO2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (sol : SolSpace L α) :
    stokesDivRawOp L α hL hα₀ hα₁ p sol ∈ presO2Submodule L α := by
  rcases sol with ⟨u, π, ℓ⟩
  have hLinear : stokesDivRawOp L α hL hα₀ hα₁ p (u, π, ℓ) =
      stokesDivRawOp L α hL hα₀ hα₁ p (u, 0, 0) := by
    simp [stokesDivRawOp, liftBilinLeft]
  rw [hLinear]
  intro x
  refine ⟨fun θ => ?_, ?_⟩
  · exact stokesDivRawOp_equiv_of_orth hL hα₀ hα₁ p u (rotEquiv θ)
      (fun y hy => rotEquiv_mem_tube hy) (fun y hy => rotEquiv_mem_closure θ hy)
      (fun y w => (invJacLinMap_equiv hL hα₀ hα₁ p y).1 θ w)
      (fun F _ _ B => sum_bilin_diag_rot θ B) (rotEquiv_inner θ)
      (fun y => (u.toSub.property y).1 θ) x
  · exact stokesDivRawOp_equiv_of_orth hL hα₀ hα₁ p u refEquiv
      (fun y hy => refEquiv_mem_tube hy) (fun y hy => refEquiv_mem_closure hy)
      (fun y w => (invJacLinMap_equiv hL hα₀ hα₁ p y).2 w)
      (fun F _ _ B => sum_bilin_diag_ref B) refEquiv_inner
      (fun y => (u.toSub.property y).2) x

/-- Pulled-back divergence operator into `DivO2Space L α`. -/
def stokesDivOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : SolSpace L α →L[ℝ] DivO2Space L α :=
  LinearMap.mkContinuous
    { toFun := fun sol => ⟨⟨stokesDivRawOp L α hL hα₀ hα₁ p sol,
        stokesDivRawOp_mem_presO2 hL hα₀ hα₁ p sol⟩⟩
      map_add' := fun s₁ s₂ => SubspaceWrap.ext <| Subtype.ext <| map_add _ s₁ s₂
      map_smul' := fun r s => SubspaceWrap.ext <| Subtype.ext <| map_smul _ r s }
    ‖stokesDivRawOp L α hL hα₀ hα₁ p‖ fun s =>
      (stokesDivRawOp L α hL hα₀ hα₁ p).le_opNorm s

theorem analyticAt_stokesDivOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesDivOp L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_clm_codRestrict_isometry
    (SubspaceWrap.subtypeL (presO2Submodule L α)) (fun _ => rfl)
    (fun _ _ h => SubspaceWrap.ext (Subtype.ext h))
    (presO2Submodule L α) (isClosed_presO2Submodule L α)
    (fun y hy => ⟨⟨y, hy⟩⟩) (fun _ _ => rfl)
    (analyticAt_stokesDivRawOp hL hα₀ hα₁ v₀ ψ₀ hv₀)
    (Eventually.of_forall fun p sol => stokesDivRawOp_mem_presO2 hL hα₀ hα₁ p sol)
    (Eventually.of_forall fun _ _ => rfl)

/-! ### Pulled-back wall traction operator `stokesWallOp` and axial integral `stokesAxOp` -/

/-- Pairing two operators `X →L[ℝ] A` and `X →L[ℝ] B` into `X →L[ℝ] A × B` as a CLM. -/
def prodOpCLM (X A B : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (X →L[ℝ] A) × (X →L[ℝ] B) →L[ℝ] (X →L[ℝ] A × B) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.prod p.2
      map_add' := fun p q => ContinuousLinearMap.ext fun x => rfl
      map_smul' := fun r p => ContinuousLinearMap.ext fun x => rfl } 1 fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      have h1 : ‖p.1 x‖ ≤ 1 * ‖p‖ * ‖x‖ := by
        rw [one_mul]; exact (p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
      have h2 : ‖p.2 x‖ ≤ 1 * ‖p‖ * ‖x‖ := by
        rw [one_mul]; exact (p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
      exact max_le h1 h2

@[simp] theorem prodOpCLM_apply {X A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T₁ : X →L[ℝ] A) (T₂ : X →L[ℝ] B) :
    prodOpCLM X A B (T₁, T₂) = T₁.prod T₂ := rfl

private theorem analyticAt_prodOp {E X A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → (X →L[ℝ] A)} {g : E → (X →L[ℝ] B)} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => (f x).prod (g x)) x₀ :=
  ((prodOpCLM X A B).analyticAt (f x₀, g x₀)).comp (f := fun x => (f x, g x)) (hf.prod hg)

/-- Slope `v' / Z'` in `Cyl1 L α ℝ`. -/
def slopeCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    Cyl1 L α ℝ :=
  cyl1Mul L α (vpCyl1 L α hL hα₀ hα₁ p) (invZCyl1 L α hL hα₀ hα₁ p)

theorem analyticAt_slopeCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (slopeCyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_cyl1Mul_comp ((vpCyl1 L α hL hα₀ hα₁).analyticAt ((0 : ℝ), v₀, ψ₀))
    (analyticAt_invZCyl1 hL hα₀ hα₁ v₀ ψ₀)

/-- Metric denominator `1 + (v'/Z')²` in `Cyl1 L α ℝ`. -/
def onePlusSlopeSqCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    Cyl1 L α ℝ :=
  cyl1Const L α (1 : ℝ) + cyl1Mul L α (slopeCyl1 L α hL hα₀ hα₁ p) (slopeCyl1 L α hL hα₀ hα₁ p)

theorem onePlusSlopeSqCyl1_ge_one {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) (x : ↥cylinderClosure) :
    1 ≤ (cyl1Val L α ℝ (onePlusSlopeSqCyl1 L α hL hα₀ hα₁ p)).val x := by
  change 1 ≤ (1 : ℝ) + ((cyl1Val L α ℝ (slopeCyl1 L α hL hα₀ hα₁ p)).val x) *
    ((cyl1Val L α ℝ (slopeCyl1 L α hL hα₀ hα₁ p)).val x)
  linarith [mul_self_nonneg ((cyl1Val L α ℝ (slopeCyl1 L α hL hα₀ hα₁ p)).val x)]

theorem analyticAt_onePlusSlopeSqCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (onePlusSlopeSqCyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_const.fun_add
    (analyticAt_cyl1Mul_comp (analyticAt_slopeCyl1 hL hα₀ hα₁ v₀ ψ₀)
      (analyticAt_slopeCyl1 hL hα₀ hα₁ v₀ ψ₀))

/-- Inverse normal factor `N_p⁻¹ = (1 + (v'/Z')²)^{-1/2}` near `(0, v₀, ψ₀)` in `Cyl1 L α ℝ`. -/
def invNormalCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1RpowAt zero_lt_one hα₀ (onePlusSlopeSqCyl1 L α hL hα₀ hα₁ ((0 : ℝ), v₀, ψ₀))
    (onePlusSlopeSqCyl1_ge_one hL hα₀ hα₁ ((0 : ℝ), v₀, ψ₀)) (-(1 / 2 : ℝ))
    (onePlusSlopeSqCyl1 L α hL hα₀ hα₁ p)

/-- Cubic inverse normal factor `N_p⁻³ = (1 + (v'/Z')²)^{-3/2}` near `(0, v₀, ψ₀)` in `Cyl1 L α ℝ`. -/
def invNormal3Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1RpowAt zero_lt_one hα₀ (onePlusSlopeSqCyl1 L α hL hα₀ hα₁ ((0 : ℝ), v₀, ψ₀))
    (onePlusSlopeSqCyl1_ge_one hL hα₀ hα₁ ((0 : ℝ), v₀, ψ₀)) (-(3 / 2 : ℝ))
    (onePlusSlopeSqCyl1 L α hL hα₀ hα₁ p)

theorem analyticAt_invNormalCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (invNormalCyl1 hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1RpowAt zero_lt_one hα₀ _ _ _).comp
    (analyticAt_onePlusSlopeSqCyl1 hL hα₀ hα₁ v₀ ψ₀)

theorem analyticAt_invNormal3Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (invNormal3Cyl1 hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1RpowAt zero_lt_one hα₀ _ _ _).comp
    (analyticAt_onePlusSlopeSqCyl1 hL hα₀ hα₁ v₀ ψ₀)

/-- Axial normal entry `n₂ = -(v'/Z') N_p⁻¹` at the meridian in `Cyl1 L α ℝ`. -/
def meridianNormal2Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : Cyl1 L α ℝ :=
  -cyl1Mul L α (slopeCyl1 L α hL hα₀ hα₁ p) (invNormalCyl1 hL hα₀ hα₁ v₀ ψ₀ p)

theorem analyticAt_meridianNormal2Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (meridianNormal2Cyl1 hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1Mul_comp (analyticAt_slopeCyl1 hL hα₀ hα₁ v₀ ψ₀)
    (analyticAt_invNormalCyl1 hL hα₀ hα₁ v₀ ψ₀)).fun_neg

/-- Physical velocity gradient entry `(D_x ũ e_j)_i` as a CLM `SolSpace →L[ℝ] Cyl1 L α ℝ`. -/
def physGradEntryOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (p : Param L α) : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  ∑ k : Fin 3,
    liftBilinLeft (cyl1MulCLM L α)
      ((uPartialCyl1CLM L α i k).comp velCoe)
      (invJacEntry L α hL hα₀ hα₁ k j p)

theorem analyticAt_physGradEntryOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (physGradEntryOp L α hL hα₀ hα₁ i j) ((0 : ℝ), v₀, ψ₀) := by
  let velCoe : SolSpace L α →L[ℝ] Cyl2 L α Cartesian :=
    (SubspaceWrap.subtypeL (velO2Submodule L α)).comp
      (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))
  exact analyticAt_fin3_sum fun k =>
    analyticAt_liftBilinLeft (cyl1MulCLM L α) ((uPartialCyl1CLM L α i k).comp velCoe)
      (analyticAt_invJacEntry hL hα₀ hα₁ k j v₀ ψ₀ hv₀)

/-- Physical stress entry `((stress 1 π (D_x ũ)) e_j)_i` as a CLM `SolSpace →L[ℝ] Cyl1 L α ℝ`. -/
def stressCompOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (p : Param L α) : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
  let presCoe : SolSpace L α →L[ℝ] Cyl1 L α ℝ :=
    (SubspaceWrap.subtypeL (presO2Submodule L α)).comp
      ((ContinuousLinearMap.fst ℝ (PresO2Space L α) ℝ).comp
        (ContinuousLinearMap.snd ℝ (VelO2Space L α) (PresO2Space L α × ℝ)))
  physGradEntryOp L α hL hα₀ hα₁ i j p + physGradEntryOp L α hL hα₀ hα₁ j i p -
    if i = j then presCoe else 0

theorem analyticAt_stressCompOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (i j : Fin 3) (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stressCompOp L α hL hα₀ hα₁ i j) ((0 : ℝ), v₀, ψ₀) := by
  unfold stressCompOp
  refine ((analyticAt_physGradEntryOp hL hα₀ hα₁ i j v₀ ψ₀ hv₀).fun_add
    (analyticAt_physGradEntryOp hL hα₀ hα₁ j i v₀ ψ₀ hv₀)).fun_sub ?_
  split_ifs <;> exact analyticAt_const

private theorem analyticAt_cyl1MulOp {L α : ℝ} {p₀ : Param L α}
    {c : Param L α → Cyl1 L α ℝ} (hc : AnalyticAt ℝ c p₀)
    {T : Param L α → SolSpace L α →L[ℝ] Cyl1 L α ℝ} (hT : AnalyticAt ℝ T p₀) :
    AnalyticAt ℝ (fun p => (cyl1MulCLM L α (c p)).comp (T p)) p₀ :=
  analyticAt_bilin_comp
    (ContinuousLinearMap.compL ℝ (SolSpace L α) (Cyl1 L α ℝ) (Cyl1 L α ℝ))
    (((cyl1MulCLM L α).analyticAt (c p₀)).comp hc) hT

/-- Pulled-back wall traction operator `(u, π, ℓ) ↦ (v⁻¹ (stress n)_0, (stress n)_2)` at the
meridian into `WallO2Space L α`. -/
def stokesWallOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : SolSpace L α →L[ℝ] WallO2Space L α :=
  let mul := cyl1MulCLM L α
  let tr := meridianTrace1CLM L α hα₀
  let s00 := (mul (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).comp
    (stressCompOp L α hL hα₀.le hα₁.le 0 0 p)
  let s02 := (mul (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).comp
    (stressCompOp L α hL hα₀.le hα₁.le 0 2 p)
  let w0 := tr.comp ((mul (invRCyl1 L α hL hα₀.le hα₁.le p)).comp (s00 + s02))
  let s20 := (mul (invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).comp
    (stressCompOp L α hL hα₀.le hα₁.le 2 0 p)
  let s22 := (mul (meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀ p)).comp
    (stressCompOp L α hL hα₀.le hα₁.le 2 2 p)
  let w2 := tr.comp (s20 + s22)
  w0.prod w2

theorem analyticAt_stokesWallOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) := by
  have hInvN := analyticAt_invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀
  have hN2 := analyticAt_meridianNormal2Cyl1 hL hα₀.le hα₁.le v₀ ψ₀
  have hInvR := analyticAt_invRCyl1 hL hα₀.le hα₁.le v₀ ψ₀ hv₀
  have hs00 := analyticAt_cyl1MulOp hInvN
    (analyticAt_stressCompOp hL hα₀.le hα₁.le 0 0 v₀ ψ₀ hv₀)
  have hs02 := analyticAt_cyl1MulOp hN2
    (analyticAt_stressCompOp hL hα₀.le hα₁.le 0 2 v₀ ψ₀ hv₀)
  have hs20 := analyticAt_cyl1MulOp hInvN
    (analyticAt_stressCompOp hL hα₀.le hα₁.le 2 0 v₀ ψ₀ hv₀)
  have hs22 := analyticAt_cyl1MulOp hN2
    (analyticAt_stressCompOp hL hα₀.le hα₁.le 2 2 v₀ ψ₀ hv₀)
  let compTr := ContinuousLinearMap.compL ℝ (SolSpace L α) (Cyl1 L α ℝ)
    (HolderProfile L 1 α) (meridianTrace1CLM L α hα₀)
  have hw0 := (compTr.analyticAt _).comp (analyticAt_cyl1MulOp hInvR (hs00.fun_add hs02))
  have hw2 := (compTr.analyticAt _).comp (hs20.fun_add hs22)
  exact analyticAt_prodOp hw0 hw2

/-- Jacobian determinant `v² Z'` of `Φ_p` in `Cyl1 L α ℝ`. -/
def jacDetCyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    Cyl1 L α ℝ :=
  cyl1Mul L α (cyl1Mul L α (vCyl1 L α hL hα₀ hα₁ p) (vCyl1 L α hL hα₀ hα₁ p))
    (zDerivCyl1 L α hL hα₀ hα₁ p)

theorem analyticAt_jacDetCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p₀ : Param L α) : AnalyticAt ℝ (jacDetCyl1 L α hL hα₀ hα₁) p₀ :=
  (analyticAt_cyl1Mul_comp
    (analyticAt_cyl1Mul_comp ((vCyl1 L α hL hα₀ hα₁).analyticAt p₀)
      ((vCyl1 L α hL hα₀ hα₁).analyticAt p₀))
    (analyticAt_zDerivCyl1 hL hα₀ hα₁ p₀))

private theorem fundamentalTube_one_subset_compact {L : ℝ} (hL : 0 < L) :
    fundamentalTube (fun _ : AddCircle L => (1 : ℝ)) ⊆
      Metric.closedBall (0 : Cartesian) (1 + L) ∩ cylinderClosure := by
  intro x hx
  have hx1 : ‖(periodicProjection L x).1‖ ≤ 1 := le_of_lt hx.1
  have hx0 : 0 ≤ x 2 := hx.2.1
  have hxL : x 2 ≤ L := hx.2.2.le
  have hxSq : ‖x‖ ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, periodicProjection]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by positivity), hxSq]
    have h1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hx1
    have h2 := (sq_le_sq₀ hx0 hL.le).2 hxL
    nlinarith [hL.le]
  · rw [mem_cylinderClosure_iff]
    exact hx1

private theorem integrableOn_periodicCyl0_unit {L α : ℝ} (hL : 0 < L) (f : PeriodicCyl0 L α ℝ) :
    IntegrableOn f.val.toCartesian (fundamentalTube (fun _ : AddCircle L => (1 : ℝ))) := by
  let K : Set Cartesian := Metric.closedBall (0 : Cartesian) (1 + L) ∩ cylinderClosure
  have hK : IsCompact K := (isCompact_closedBall 0 (1 + L)).inter_right isClosed_cylinderClosure
  have hMeas : MeasurableSet (fundamentalTube (fun _ : AddCircle L => (1 : ℝ))) :=
    measurableSet_fundamentalTube continuous_const
  have hSub := fundamentalTube_one_subset_compact hL
  have hCont : ContinuousOn f.val.toCartesian K :=
    f.val.continuousOn_toCartesian.mono (fun _ hx => hx.2)
  exact hCont.integrableOn_of_subset_isCompact hK hMeas hSub
    (ne_top_of_le_ne_top hK.measure_ne_top (measure_mono hSub))

/-- Integral over `fundamentalTube 1` as a continuous linear functional on `PeriodicCyl0 L α ℝ`. -/
def axIntegralCLM (L α : ℝ) (hL : 0 < L) : PeriodicCyl0 L α ℝ →L[ℝ] ℝ :=
  let ft1 := fundamentalTube (fun _ : AddCircle L => (1 : ℝ))
  let hK : IsCompact (Metric.closedBall (0 : Cartesian) (1 + L) ∩ cylinderClosure) :=
    (isCompact_closedBall 0 (1 + L)).inter_right isClosed_cylinderClosure
  let hVolFin : volume ft1 < ⊤ :=
    lt_of_le_of_lt (measure_mono (fundamentalTube_one_subset_compact hL)) hK.measure_lt_top
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in ft1, f.val.toCartesian x
      map_add' := fun f g => by
        have hint := integral_add (integrableOn_periodicCyl0_unit hL f)
          (integrableOn_periodicCyl0_unit hL g)
        change ∫ x in ft1, (f + g).val.toCartesian x =
          (∫ x in ft1, f.val.toCartesian x) + ∫ x in ft1, g.val.toCartesian x
        rw [← hint]
        refine setIntegral_congr_fun (measurableSet_fundamentalTube continuous_const) fun x hx => ?_
        have hxCl := (fundamentalTube_one_subset_compact hL hx).2
        rw [CylinderHolder.toCartesian_apply_mem _ hxCl,
          CylinderHolder.toCartesian_apply_mem _ hxCl,
          CylinderHolder.toCartesian_apply_mem _ hxCl]
        rfl
      map_smul' := fun r f => by
        change ∫ x in ft1, (r • f).val.toCartesian x = r * ∫ x in ft1, f.val.toCartesian x
        rw [← smul_eq_mul, ← integral_smul]
        refine setIntegral_congr_fun (measurableSet_fundamentalTube continuous_const) fun x hx => ?_
        have hxCl := (fundamentalTube_one_subset_compact hL hx).2
        rw [CylinderHolder.toCartesian_apply_mem _ hxCl,
          CylinderHolder.toCartesian_apply_mem _ hxCl]
        rfl } (volume ft1).toReal fun f => by
    have hBound : ∀ x ∈ ft1, ‖f.val.toCartesian x‖ ≤ ‖f‖ := fun x hx => by
      have hxCl := (fundamentalTube_one_subset_compact hL hx).2
      rw [CylinderHolder.toCartesian_apply_mem _ hxCl]
      exact f.val.norm_apply_le ⟨x, hxCl⟩
    have hInt := MeasureTheory.norm_setIntegral_le_of_norm_le_const hVolFin
      (f := fun x => f.val.toCartesian x) (C := ‖f‖) hBound
    rw [Measure.real_def] at hInt
    change |∫ x in ft1, f.val.toCartesian x| ≤ (volume ft1).toReal * ‖f‖
    simpa only [mul_comm, Real.norm_eq_abs] using hInt

/-- Pulled-back axial volume integral `SolSpace →L[ℝ] ℝ`. -/
def stokesAxOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : SolSpace L α →L[ℝ] ℝ :=
  let u2CLM : SolSpace L α →L[ℝ] PeriodicCyl0 L α ℝ :=
    (periodicCyl0CompCLM L α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
      ((cyl2Val L α Cartesian).comp
        ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
          (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
  liftBilinBoth (axIntegralCLM L α hL) (periodicCylSMulCLM L α ℝ) u2CLM
    (cyl1Val L α ℝ (jacDetCyl1 L α hL hα₀ hα₁ p))

theorem analyticAt_stokesAxOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p₀ : Param L α) : AnalyticAt ℝ (stokesAxOp L α hL hα₀ hα₁) p₀ := by
  let u2CLM : SolSpace L α →L[ℝ] PeriodicCyl0 L α ℝ :=
    (periodicCyl0CompCLM L α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).comp
      ((cyl2Val L α Cartesian).comp
        ((SubspaceWrap.subtypeL (velO2Submodule L α)).comp
          (ContinuousLinearMap.fst ℝ (VelO2Space L α) (PresO2Space L α × ℝ))))
  exact analyticAt_liftBilinBoth (axIntegralCLM L α hL) (periodicCylSMulCLM L α ℝ) u2CLM
    (((cyl1Val L α ℝ).analyticAt _).comp (analyticAt_jacDetCyl1 hL hα₀ hα₁ p₀))

/-- Full pulled-back augmented Stokes operator `SolSpace L α →L[ℝ] DataSpace L α`. -/
def stokesOp (L α : ℝ) (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : SolSpace L α →L[ℝ] DataSpace L α :=
  (stokesMomOp L α hL hα₀.le hα₁.le p).prod
    ((stokesDivOp L α hL hα₀.le hα₁.le p).prod
      ((stokesWallOp L α hL hα₀ hα₁ v₀ ψ₀ p).prod
        (stokesAxOp L α hL hα₀.le hα₁.le p)))

theorem analyticAt_stokesOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (stokesOp L α hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) :=
  analyticAt_prodOp (analyticAt_stokesMomOp hL hα₀.le hα₁.le v₀ ψ₀ hv₀)
    (analyticAt_prodOp (analyticAt_stokesDivOp hL hα₀.le hα₁.le v₀ ψ₀ hv₀)
      (analyticAt_prodOp (analyticAt_stokesWallOp hL hα₀ hα₁ v₀ ψ₀ hv₀)
        (analyticAt_stokesAxOp hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀))))

/-! ## Section 4: Pulled-back capillary load and kinematic velocity -/

/-- Pulled-back second derivative `h_p''(Z(y₂)) = v'' Z'⁻² - a v' ψ'' Z'⁻³` in `Cyl1 L α ℝ`. -/
def hpD2Cyl1 (L α : ℝ) (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : Param L α) :
    Cyl1 L α ℝ :=
  let aZ := invZCyl1 L α hL hα₀ hα₁ p
  let aZ2 := cyl1Mul L α aZ aZ
  let aZ3 := cyl1Mul L α aZ aZ2
  cyl1Mul L α (vppCyl1 L α hL hα₀ hα₁ p) aZ2 -
    p.1 • cyl1Mul L α (cyl1Mul L α (vpCyl1 L α hL hα₀ hα₁ p) (psiDeriv2Cyl1 L α hL hα₀ hα₁ p)) aZ3

theorem analyticAt_hpD2Cyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (hpD2Cyl1 L α hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  have haZ := analyticAt_invZCyl1 hL hα₀ hα₁ v₀ ψ₀
  have haZ2 := analyticAt_cyl1Mul_comp haZ haZ
  have haZ3 := analyticAt_cyl1Mul_comp haZ haZ2
  have ht1 := analyticAt_cyl1Mul_comp
    ((vppCyl1 L α hL hα₀ hα₁).analyticAt ((0 : ℝ), v₀, ψ₀)) haZ2
  have ht2a := analyticAt_cyl1Mul_comp
    ((vpCyl1 L α hL hα₀ hα₁).analyticAt ((0 : ℝ), v₀, ψ₀))
    ((psiDeriv2Cyl1 L α hL hα₀ hα₁).analyticAt ((0 : ℝ), v₀, ψ₀))
  have ht2 := ((ContinuousLinearMap.fst ℝ ℝ _).analyticAt ((0 : ℝ), v₀, ψ₀)).fun_smul
    (analyticAt_cyl1Mul_comp ht2a haZ3)
  exact ht1.fun_sub ht2

/-- Pulled-back mean curvature `κ_{h_p}(Z(y₂))` in `Cyl1 L α ℝ`. -/
def curvCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : Cyl1 L α ℝ :=
  cyl1Mul L α (invRCyl1 L α hL hα₀ hα₁ p) (invNormalCyl1 hL hα₀ hα₁ v₀ ψ₀ p) -
    cyl1Mul L α (hpD2Cyl1 L α hL hα₀ hα₁ p) (invNormal3Cyl1 hL hα₀ hα₁ v₀ ψ₀ p)

theorem analyticAt_curvCyl1 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (curvCyl1 hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) :=
  (analyticAt_cyl1Mul_comp (analyticAt_invRCyl1 hL hα₀ hα₁ v₀ ψ₀ hv₀)
    (analyticAt_invNormalCyl1 hL hα₀ hα₁ v₀ ψ₀)).fun_sub
    (analyticAt_cyl1Mul_comp (analyticAt_hpD2Cyl1 hL hα₀ hα₁ v₀ ψ₀)
      (analyticAt_invNormal3Cyl1 hL hα₀ hα₁ v₀ ψ₀))

/-- Pulled-back capillary wall datum `(-v⁻¹ κ N⁻¹ , κ (v'/Z') N⁻¹)` in `WallO2Space L α`. -/
def capillaryLoad {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (p : Param L α) : WallO2Space L α :=
  let tr := meridianTrace1CLM L α hα₀
  let κ := curvCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p
  let invN := invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀ p
  (tr (-cyl1Mul L α (invRCyl1 L α hL hα₀.le hα₁.le p) (cyl1Mul L α κ invN)),
   tr (cyl1Mul L α κ (cyl1Mul L α (slopeCyl1 L α hL hα₀.le hα₁.le p) invN)))

theorem analyticAt_capillaryLoad {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) (hv₀ : ∀ z : AddCircle L, 0 < v₀ z) :
    AnalyticAt ℝ (capillaryLoad hL hα₀ hα₁ v₀ ψ₀) ((0 : ℝ), v₀, ψ₀) := by
  have hκ := analyticAt_curvCyl1 hL hα₀.le hα₁.le v₀ ψ₀ hv₀
  have hInvN := analyticAt_invNormalCyl1 hL hα₀.le hα₁.le v₀ ψ₀
  have hInvR := analyticAt_invRCyl1 hL hα₀.le hα₁.le v₀ ψ₀ hv₀
  have hS := analyticAt_slopeCyl1 hL hα₀.le hα₁.le v₀ ψ₀
  have h1 := ((meridianTrace1CLM L α hα₀).analyticAt _).comp
    ((analyticAt_cyl1Mul_comp hInvR (analyticAt_cyl1Mul_comp hκ hInvN)).fun_neg)
  have h2 := ((meridianTrace1CLM L α hα₀).analyticAt _).comp
    (analyticAt_cyl1Mul_comp hκ (analyticAt_cyl1Mul_comp hS hInvN))
  exact h1.prod h2

/-- Slope `v' / (1 + a ψ')` in `LittleHolder L 2 α` via `AppC.Prop01Perturbation.perturbedInverse`. -/
def slopeLittle2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p : Param L α) : LittleHolder L 2 α :=
  letI : Fact (0 < L) := ⟨hL⟩
  let B : LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α :=
    littleHolderMul hα₀ hα₁ (p.1 • axialDerivative (k := 2) p.2.2)
  perturbedInverse (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) B
    (axialDerivative (k := 2) p.2.1)

theorem analyticAt_slopeLittle2 {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p₀ : Param L α) (hp₀ : p₀.1 = 0) :
    AnalyticAt ℝ (slopeLittle2 hL hα₀ hα₁) p₀ := by
  let _ : Fact (0 < L) := ⟨hL⟩
  let B : Param L α → LittleHolder L 2 α →L[ℝ] LittleHolder L 2 α := fun p =>
    littleHolderMul hα₀ hα₁ (p.1 • axialDerivative (k := 2) p.2.2)
  have hB : AnalyticAt ℝ B p₀ :=
    ((littleHolderMul hα₀ hα₁).analyticAt _).comp
      (((ContinuousLinearMap.fst ℝ ℝ _).analyticAt p₀).fun_smul
        (((axialDerivative (k := 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).analyticAt p₀))
  have hNorm : ‖neumannParameter (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B p₀)‖ < 1 := by
    have hB0 : B p₀ = 0 := by simp [B, hp₀]
    rw [neumannParameter, hB0, ContinuousLinearMap.comp_zero, norm_zero]
    exact zero_lt_one
  have hInv : AnalyticAt ℝ (fun p => perturbedInverse
      (ContinuousLinearEquiv.refl ℝ (LittleHolder L 2 α)) (B p)) p₀ :=
    analyticAt_perturbedInverse _ B p₀ hB hNorm
  have hVp : AnalyticAt ℝ (fun p : Param L α => axialDerivative (k := 2) p.2.1) p₀ :=
    ((axialDerivative (k := 2)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).analyticAt p₀
  exact analyticAt_bilin_comp (ContinuousLinearMap.id ℝ _) hInv hVp

/-- Pulled-back kinematic velocity operator `VelO2Space L α →L[ℝ] HolderProfile L 2 α`:
`u ↦ u₀(1, 0, ·) - (v' / (1 + a ψ')) u₂(1, 0, ·)`. -/
def kinematicVelOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : Param L α) : VelO2Space L α →L[ℝ] HolderProfile L 2 α :=
  let uTrace (k : Fin 3) : VelO2Space L α →L[ℝ] HolderProfile L 2 α :=
    (meridianTrace2CLM L α hα₀).comp
      ((cyl2ProjCLM L α k).comp (SubspaceWrap.subtypeL (velO2Submodule L α)))
  uTrace 0 - (holderProfileMul hα₀.le hα₁.le (slopeLittle2 hL hα₀.le hα₁.le p).val).comp (uTrace 2)

theorem analyticAt_kinematicVelOp {L α : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α < 1)
    (v₀ ψ₀ : LittleHolder L 3 α) :
    AnalyticAt ℝ (kinematicVelOp hL hα₀ hα₁) ((0 : ℝ), v₀, ψ₀) := by
  let uTrace (k : Fin 3) : VelO2Space L α →L[ℝ] HolderProfile L 2 α :=
    (meridianTrace2CLM L α hα₀).comp
      ((cyl2ProjCLM L α k).comp (SubspaceWrap.subtypeL (velO2Submodule L α)))
  have hSlope : AnalyticAt ℝ (fun p : Param L α =>
      (slopeLittle2 hL hα₀.le hα₁.le p).val) ((0 : ℝ), v₀, ψ₀) :=
    ((littleHolderSubtypeL L α 2).analyticAt _).comp
      (analyticAt_slopeLittle2 hL hα₀.le hα₁.le ((0 : ℝ), v₀, ψ₀) rfl)
  have hMul : AnalyticAt ℝ (fun p : Param L α =>
      liftBilinLeft (holderProfileMul hα₀.le hα₁.le) (uTrace 2)
        ((slopeLittle2 hL hα₀.le hα₁.le p).val)) ((0 : ℝ), v₀, ψ₀) :=
    analyticAt_liftBilinLeft (holderProfileMul hα₀.le hα₁.le) (uTrace 2) hSlope
  exact analyticAt_const.fun_sub hMul

end

end DropFormation.Manuscript.S01.Theorem01ExteriorOperator
