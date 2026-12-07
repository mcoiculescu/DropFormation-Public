import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppC.Prop01Perturbation
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01LinearOperators
import DropFormation.Manuscript.S07.Prop01PathAnalytic
import DropFormation.Manuscript.S07.Prop01PullbackStokesOp

/-!
# Analyticity of the Stokes graph velocity map for Proposition 7.1

Constructs the Stokes graph velocity map `stokesGraphVelocity : LittleHolder L 3 ν → LittleHolder L 2 ν`
directly from `S07.Lemma02` and `Prop01PullbackStokesOp` without importing `S07.Lemma03PeriodicCylinder`,
verifies `Lemma03Statement.RepresentsStokesGraphVelocity η γ ν stokesGraphVelocity`, and proves that
`stokesGraphVelocity` is real-analytic at every positive profile `h₀ : LittleHolder L 3 ν`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace DropFormation.Manuscript.S07.Prop01GraphVelocityAnalytic

open AppA.Lemma05ClosedPatchAlgebra
open AppA.Lemma05LittleHolderBridge
open AppA.Lemma05Statement
open AppC.Prop01CylinderHolder
open AppC.Prop01GraphChange
open AppC.Prop01Perturbation
open Lemma02HolderBridge
open Lemma02Statement
open Lemma03CylinderSpaces
open Lemma03HolderProduct
open Prop01AxialDerivative
open Prop01LinearOperators
open Prop01PathAnalytic
open Prop01PullbackSpaces
open Prop01PullbackStokesOp

local instance (priority := 2000) instProp01GraphTubeVelNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubeVel L k ν) :=
  Submodule.normedAddCommGroup (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01GraphTubeVelNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubeVel L k ν) :=
  Submodule.normedSpace (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01GraphTubePresNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubePres L k ν) :=
  Submodule.normedAddCommGroup (tubePresSubmodule L k ν)

local instance (priority := 2000) instProp01GraphTubePresNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubePres L k ν) :=
  Submodule.normedSpace (tubePresSubmodule L k ν)

private theorem analyticAt_evalCLM
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E →L[ℝ] F} {g : P → E} {p₀ : P}
    (hf : AnalyticAt ℝ f p₀) (hg : AnalyticAt ℝ g p₀) :
    AnalyticAt ℝ (fun p => f p (g p)) p₀ := by
  let idCLM : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  exact AnalyticAt.comp (f := fun p => (f p, g p))
    (idCLM.analyticAt_bilinear (f p₀, g p₀)) (hf.prod hg)

private theorem tendsto_evalCLM
    {α E F : Type*} {l : Filter α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → E →L[ℝ] F} {g : α → E} {f₀ : E →L[ℝ] F} {g₀ : E}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun x => f x (g x)) l (𝓝 (f₀ g₀)) :=
  ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto).comp (hf.prodMk_nhds hg)

private theorem eventually_neumannParameter_lt_one
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T₀ : E ≃L[ℝ] F) {B : P → E →L[ℝ] F} {p₀ : P}
    (hB : AnalyticAt ℝ B p₀) (hB0 : B p₀ = 0) :
    ∀ᶠ p in 𝓝 p₀, ‖neumannParameter T₀ (B p)‖ < 1 := by
  let N₀ : ℝ := ‖(T₀.symm : F →L[ℝ] E)‖
  have hN₀ : 0 ≤ N₀ := norm_nonneg _
  let MInv : ℝ := N₀ + 1
  have hMInv : 0 < MInv := by positivity
  have hBlt : ‖B p₀‖ < 1 / (2 * MInv) := by rw [hB0, norm_zero]; positivity
  have hEv : ∀ᶠ p in 𝓝 p₀, ‖B p‖ < 1 / (2 * MInv) :=
    hB.continuousAt.norm.eventually (gt_mem_nhds hBlt)
  filter_upwards [hEv] with p hBnorm
  have hBound : ‖neumannParameter T₀ (B p)‖ ≤ N₀ * ‖B p‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hLt1 : N₀ * ‖B p‖ < 1 := by
    calc
      N₀ * ‖B p‖ ≤ MInv * ‖B p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < MInv * (1 / (2 * MInv)) := mul_lt_mul_of_pos_left hBnorm hMInv
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  exact hBound.trans_lt hLt1

private lemma perturbedInverse_sub_eq_symm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T₀ T₁ : X ≃L[ℝ] Y) (A : X →L[ℝ] Y) (y : Y)
    (hA : A = T₁.toContinuousLinearMap)
    (hNeu : ‖neumannParameter T₀ (A - T₀.toContinuousLinearMap)‖ < 1) :
    perturbedInverse T₀ (A - T₀.toContinuousLinearMap) y = T₁.symm y := by
  have hLR := perturbedInverse_isInverse T₀ (A - T₀.toContinuousLinearMap) hNeu
  have hSum : (T₀ : X →L[ℝ] Y) + (A - T₀.toContinuousLinearMap) = A := add_sub_cancel _ _
  apply T₁.injective
  have hApp : T₁ (perturbedInverse T₀ (A - T₀.toContinuousLinearMap) y) = y := by
    calc
      T₁ (perturbedInverse T₀ (A - T₀.toContinuousLinearMap) y)
          = A (perturbedInverse T₀ (A - T₀.toContinuousLinearMap) y) := by rw [hA]; rfl
      _ = (((T₀ : X →L[ℝ] Y) + (A - T₀.toContinuousLinearMap)).comp
            (perturbedInverse T₀ (A - T₀.toContinuousLinearMap))) y := by rw [hSum]; rfl
      _ = (ContinuousLinearMap.id ℝ Y) y := by rw [hLR.2]; rfl
      _ = y := rfl
  exact hApp.trans (T₁.apply_symm_apply y).symm

private theorem analyticAt_inverse_near
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₀ : P} (T₀ : X ≃L[ℝ] Y)
    {A : P → X →L[ℝ] Y} {b : P → Y} {sol : P → X}
    (hA : AnalyticAt ℝ A x₀) (hb : AnalyticAt ℝ b x₀)
    (hA0 : A x₀ = T₀.toContinuousLinearMap)
    (hEq : ∀ᶠ x in 𝓝 x₀, ∃ T₁ : X ≃L[ℝ] Y,
      A x = T₁.toContinuousLinearMap ∧ sol x = T₁.symm (b x)) :
    AnalyticAt ℝ sol x₀ := by
  let B : P → X →L[ℝ] Y := fun x => A x - T₀.toContinuousLinearMap
  have hB : AnalyticAt ℝ B x₀ := hA.sub analyticAt_const
  have hB0 : B x₀ = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change A x₀ x - T₀.toContinuousLinearMap x = 0
    rw [hA0, sub_self]
  have hNeu0 : ‖neumannParameter T₀ (B x₀)‖ < 1 := by
    have hZ : neumannParameter T₀ (B x₀) = 0 := by
      refine ContinuousLinearMap.ext fun x => ?_
      change T₀.symm (B x₀ x) = 0
      rw [hB0]
      exact ContinuousLinearEquiv.map_zero T₀.symm
    rw [hZ, norm_zero]
    exact zero_lt_one
  have hInvAn : AnalyticAt ℝ (fun x => perturbedInverse T₀ (B x)) x₀ :=
    analyticAt_perturbedInverse T₀ B x₀ hB hNeu0
  have hSolAn : AnalyticAt ℝ (fun x => (perturbedInverse T₀ (B x)) (b x)) x₀ :=
    analyticAt_evalCLM hInvAn hb
  have hNeuEv : ∀ᶠ x in 𝓝 x₀, ‖neumannParameter T₀ (B x)‖ < 1 :=
    eventually_neumannParameter_lt_one T₀ hB hB0
  refine hSolAn.congr ?_
  filter_upwards [hEq, hNeuEv] with x ⟨T₁, hAx, hSolx⟩ hNeu
  rw [hSolx]
  exact perturbedInverse_sub_eq_symm T₀ T₁ (A x) (b x) hAx hNeu

private noncomputable def littleHolderSubmodule2 (L ν : ℝ) : Submodule ℝ (HolderProfile L 2 ν) where
  carrier := closure (smoothHolderProfiles L 2 ν)
  zero_mem' := (0 : LittleHolder L 2 ν).property
  add_mem' {a b} ha hb := by
    let a' : LittleHolder L 2 ν := ⟨a, ha⟩
    let b' : LittleHolder L 2 ν := ⟨b, hb⟩
    exact (a' + b').property
  smul_mem' r {a} ha := by
    let a' : LittleHolder L 2 ν := ⟨a, ha⟩
    exact (r • a').property

section KinematicWallMap

variable {L ν : ℝ} [Fact (0 < L)]

/-- Wall trace of the `i`-th coordinate of `u : TubeVel L 2 ν` along `z ↦ (1, 0, z)` in `HolderProfile L 2 ν`. -/
def wallVelCompCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (i : Fin 3) : TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν :=
  (tubeLineProfile2CLM L hν₀ hν₁).comp
    ((tubeJetCompLeftCLM L 2 ν (EuclideanSpace.proj i)).comp
      (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))

@[simp]
theorem liftCircle_wallVelCompCLM (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (i : Fin 3) (u : TubeVel L 2 ν) (z : ℝ) :
    liftCircle L (wallVelCompCLM L hν₀ hν₁ i u) z =
      (tubeVal u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩) i := by
  dsimp [wallVelCompCLM]
  change liftCircle L (tubeLineProfile2CLM L hν₀ hν₁
    (tubeJetCompLeftCLM L 2 ν (EuclideanSpace.proj i) u.1)) z = _
  rw [tubeLineProfile2CLM_apply]
  rw [tubeJetCompLeftCLM_val]
  rfl

private def kinematicConstCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν :=
  wallVelCompCLM L hν₀ hν₁ 0

private def kinematicSlopeBilin (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    LittleHolder L 3 ν →L[ℝ] TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν :=
  let dhCLM : LittleHolder L 3 ν →L[ℝ] HolderProfile L 2 ν :=
    (littleToHolderCLM L 2 ν).comp (axialDerivative (L := L) (k := 2) (α := ν))
  let u2CLM : TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν := wallVelCompCLM L hν₀ hν₁ 2
  let mul := holderProfileMul (L := L) (k := 2) (α := ν) hν₀ hν₁
  ((ContinuousLinearMap.compL ℝ (TubeVel L 2 ν) (HolderProfile L 2 ν)
    (HolderProfile L 2 ν)).flip u2CLM).comp (mul.comp dhCLM)

private lemma kinematicSlopeBilin_apply (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (u : TubeVel L 2 ν) :
    kinematicSlopeBilin L hν₀ hν₁ h u =
      holderProfileMul (L := L) (k := 2) (α := ν) hν₀ hν₁
        (littleToHolderCLM L 2 ν (axialDerivative (L := L) (k := 2) (α := ν) h))
        (wallVelCompCLM L hν₀ hν₁ 2 u) := rfl

/-- Kinematic wall velocity `u_r(1,0,z) - h'(z) u_z(1,0,z)` in `HolderProfile L 2 ν`. -/
def kinematicMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (s : SolSpace L ν) : HolderProfile L 2 ν :=
  kinematicConstCLM L hν₀ hν₁ s.1 - kinematicSlopeBilin L hν₀ hν₁ h s.1

private lemma kinematicVelocity_eq {L : ℝ} (h : AddCircle L → ℝ) (u : Velocity L)
    {z : ℝ} (hz : 0 < liftCircle L h z) :
    kinematicVelocity h u z =
      liftField L u (cylWallPt (liftCircle L h z) z) 0 -
        deriv (liftCircle L h) z * liftField L u (cylWallPt (liftCircle L h z) z) 2 := by
  have hWallEq : (WithLp.toLp 2 ![liftCircle L h z, 0], (z : AddCircle L)) =
      periodicProjection L (cylWallPt (liftCircle L h z) z) := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  have hNormSq : ‖!₂[liftCircle L h z, (0 : ℝ)]‖ ^ 2 = (liftCircle L h z) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hNorm : ‖!₂[liftCircle L h z, (0 : ℝ)]‖ = liftCircle L h z :=
    (sq_eq_sq₀ (norm_nonneg _) hz.le).mp hNormSq
  dsimp [kinematicVelocity, radialVelocity, axialVelocity]
  rw [hNorm, hWallEq]
  change (liftCircle L h z * liftField L u (cylWallPt (liftCircle L h z) z) 0 +
      0 * liftField L u (cylWallPt (liftCircle L h z) z) 1) / liftCircle L h z -
      deriv (liftCircle L h) z * liftField L u (cylWallPt (liftCircle L h z) z) 2 =
    liftField L u (cylWallPt (liftCircle L h z) z) 0 -
      deriv (liftCircle L h) z * liftField L u (cylWallPt (liftCircle L h z) z) 2
  rw [zero_mul, add_zero, mul_div_cancel_left₀ _ hz.ne']

theorem liftCircle_kinematicMap (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (hh : ∀ z : AddCircle L, 0 < h z) (s : SolSpace L ν) (z : ℝ) :
    liftCircle L (kinematicMap L hν₀ hν₁ h s) z =
      kinematicVelocity (fun q => h q)
        (pushPeriodicField L h.val h.val.property.1 hh s.1.1) z := by
  let y₀ : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
  let x₀ : Cartesian := cylWallPt (liftCircle L h.val z) z
  have hPCont : Continuous (liftCircle L h.val) := h.val.property.1.continuous
  have hx₀Cl : x₀ ∈ liftedClosedTube h.val := by
    have hMem : cylWallPt 1 z ∈ cylinderClosure := cylWallPt_mem_cylinderClosure zero_le_one le_rfl
    have hx₀Eq : x₀ = graphMap h.val hPCont hh (cylWallPt 1 z) := by
      ext i; fin_cases i <;> simp [x₀, graphMap, graphChart, radialMap, cylWallPt]
    rw [hx₀Eq]
    exact (graphMap_mem_liftedClosedTube_iff hPCont hh (cylWallPt 1 z)).mpr hMem
  have hy₀Eq : (graphMap h.val hPCont hh).symm x₀ = y₀.1 := by
    apply (graphMap h.val hPCont hh).injective
    simp only [Homeomorph.apply_symm_apply]
    ext i; fin_cases i <;> simp [x₀, y₀, graphMap, graphChart, radialMap, cylWallPt]
  have huVal : liftField L (pushPeriodicField L h.val h.val.property.1 hh s.1.1) x₀ =
      tubeVal s.1.1 y₀ := by
    rw [liftField_pushPeriodicField h.val.property.1 hh s.1.1 hx₀Cl]
    exact congrArg (tubeVal s.1.1) (Subtype.ext hy₀Eq)
  have hSub : ∀ a b : HolderProfile L 2 ν, liftCircle L (a - b) z =
      liftCircle L a z - liftCircle L b z := fun _ _ => rfl
  dsimp [kinematicMap]
  rw [hSub]
  have h1 : liftCircle L (kinematicConstCLM L hν₀ hν₁ s.1) z = (tubeVal s.1.1 y₀) 0 :=
    liftCircle_wallVelCompCLM hν₀ hν₁ 0 s.1 z
  have h2 : liftCircle L (kinematicSlopeBilin L hν₀ hν₁ h s.1) z =
      deriv (liftCircle L h.val) z * (tubeVal s.1.1 y₀) 2 := by
    rw [kinematicSlopeBilin_apply]
    change (liftCircle L (littleToHolderCLM L 2 ν (axialDerivative (L := L) (k := 2) (α := ν) h)) z) *
      liftCircle L (wallVelCompCLM L hν₀ hν₁ 2 s.1) z = _
    rw [liftCircle_wallVelCompCLM hν₀ hν₁ 2 s.1 z]
    congr 1
    change liftCircle L (axialDerivative (L := L) (k := 2) (α := ν) h) z = _
    rw [liftCircle_axialDerivative]
  rw [h1, h2, kinematicVelocity_eq (fun q => h q)
    (pushPeriodicField L h.val h.val.property.1 hh s.1.1) (hh _)]
  change (tubeVal s.1.1 y₀) 0 - deriv (liftCircle L h.val) z * (tubeVal s.1.1 y₀) 2 =
    liftField L (pushPeriodicField L h.val h.val.property.1 hh s.1.1) x₀ 0 -
      deriv (liftCircle L (fun q => h q)) z *
        liftField L (pushPeriodicField L h.val h.val.property.1 hh s.1.1) x₀ 2
  rw [huVal]

theorem analyticAt_kinematicMap (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (p₀ : LittleHolder L 3 ν × SolSpace L ν) :
    AnalyticAt ℝ (fun p : LittleHolder L 3 ν × SolSpace L ν => kinematicMap L hν₀ hν₁ p.1 p.2) p₀ := by
  let velCLM : SolSpace L ν →L[ℝ] TubeVel L 2 ν :=
    ContinuousLinearMap.fst ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ)
  let hProj : (LittleHolder L 3 ν × SolSpace L ν) →L[ℝ] LittleHolder L 3 ν :=
    ContinuousLinearMap.fst ℝ (LittleHolder L 3 ν) (SolSpace L ν)
  let vProj : (LittleHolder L 3 ν × SolSpace L ν) →L[ℝ] TubeVel L 2 ν :=
    velCLM.comp (ContinuousLinearMap.snd ℝ (LittleHolder L 3 ν) (SolSpace L ν))
  have h1 : AnalyticAt ℝ (fun p : LittleHolder L 3 ν × SolSpace L ν =>
      kinematicConstCLM L hν₀ hν₁ p.2.1) p₀ :=
    ((kinematicConstCLM L hν₀ hν₁).comp vProj).analyticAt p₀
  have hBilin : AnalyticAt ℝ (fun p : LittleHolder L 3 ν × SolSpace L ν =>
      (kinematicSlopeBilin L hν₀ hν₁).comp hProj p) p₀ :=
    ((kinematicSlopeBilin L hν₀ hν₁).comp hProj).analyticAt p₀
  have h2 : AnalyticAt ℝ (fun p : LittleHolder L 3 ν × SolSpace L ν =>
      kinematicSlopeBilin L hν₀ hν₁ p.1 p.2.1) p₀ :=
    AnalyticAt.comp (f := fun p : LittleHolder L 3 ν × SolSpace L ν =>
        ((kinematicSlopeBilin L hν₀ hν₁).comp hProj p, vProj p))
      ((ContinuousLinearMap.id ℝ (TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν)).analyticAt_bilinear _)
      (hBilin.prod (vProj.analyticAt p₀))
  exact h1.sub h2

end KinematicWallMap

section CanonicalInverse

variable {L η γ ν : ℝ} [Fact (0 < L)]

/-- Positivity on `AddCircle L` is an open condition in `LittleHolder L 3 ν`. -/
theorem eventually_pos_of_pos {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, ∀ z : AddCircle L, 0 < h z := by
  have hCont : Continuous fun z : AddCircle L => h₀ z :=
    continuous_coinduced_dom.mpr h₀.val.property.1.continuous
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  have hm : 0 < h₀ z₀ := hh₀ z₀
  filter_upwards [Metric.ball_mem_nhds h₀ hm] with h hh z
  have hDist : dist (h z) (h₀ z) ≤ dist h h₀ := by
    have hlip := (lipschitzWith_holderProfile_eval (L := L) (k := 3) (α := ν) z).dist_le_mul h.val h₀.val
    change dist (h z) (h₀ z) ≤ 1 * dist h h₀ at hlip
    simpa only [one_mul] using hlip
  have hSub : |h z - h₀ z| < h₀ z₀ := by
    rw [← Real.dist_eq]
    exact hDist.trans_lt (Metric.mem_ball.mp hh)
  have hLower : h₀ z₀ ≤ h₀ z := hz₀ (Set.mem_univ z)
  linarith [abs_sub_lt_iff.mp hSub]

/-- Canonical pullback Stokes solution `(u, p, λ)` for positive `h`, and `0` otherwise. -/
noncomputable def stokesSolutionHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) (h : LittleHolder L 3 ν) : SolSpace L ν := by
  classical
  exact if hh : ∀ z : AddCircle L, 0 < h z then
    (stokesOpEquiv hL2 hη hν₀ hν₁ h hh).symm (capillaryLoad L γ ν hν₀.le hν₁.le h hh)
  else 0

theorem analyticAt_stokesSolutionHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    AnalyticAt ℝ (stokesSolutionHolder hL2 hη hν₀ hν₁ γ) h₀ := by
  refine analyticAt_inverse_near (P := LittleHolder L 3 ν) (X := SolSpace L ν) (Y := DataSpace L ν)
    (stokesOpEquiv hL2 hη hν₀ hν₁ h₀ hh₀)
    (analyticAt_stokesOpNear hν₀.le hν₁.le h₀ hh₀)
    (analyticAt_capillaryLoadNear (γ := γ) hν₀.le hν₁.le h₀ hh₀)
    ((stokesOpNear_eventuallyEq hν₀.le hν₁.le h₀ hh₀).self_of_nhds hh₀)
    ?_
  filter_upwards [eventually_pos_of_pos hh₀,
    stokesOpNear_eventuallyEq hν₀.le hν₁.le h₀ hh₀,
    capillaryLoadNear_eventuallyEq hν₀.le hν₁.le h₀ hh₀] with h hh hAEq hbEq
  refine ⟨stokesOpEquiv hL2 hη hν₀ hν₁ h hh, hAEq hh, ?_⟩
  classical
  dsimp only [stokesSolutionHolder]
  rw [dite_eq_left hh, hbEq hh]

/-- Stokes graph velocity in the ambient space `HolderProfile L 2 ν`. -/
noncomputable def stokesGraphVelocityHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) (h : LittleHolder L 3 ν) : HolderProfile L 2 ν :=
  kinematicMap L hν₀.le hν₁.le h (stokesSolutionHolder hL2 hη hν₀ hν₁ γ h)

theorem analyticAt_stokesGraphVelocityHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    AnalyticAt ℝ (stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ) h₀ :=
  (analyticAt_kinematicMap hν₀.le hν₁.le
    (h₀, stokesSolutionHolder hL2 hη hν₀ hν₁ γ h₀)).comp₂
    analyticAt_id (analyticAt_stokesSolutionHolder hL2 hη hν₀ hν₁ γ hh₀)

end CanonicalInverse

section SmoothToLittleHolder

variable {L η γ ν : ℝ} [Fact (0 < L)]

private lemma shift_mem_compact_tube {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hh : Continuous h) (hp : ∀ z : AddCircle L, 0 < h z)
    {B : ℝ} (hB : ∀ z : ℝ, |liftCircle L h z| ≤ B)
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    ∃ n : ℤ,
      let x' : Cartesian := !₂[x 0, x 1, x 2 + (n : ℝ) * L]
      |x' 0| ≤ B ∧ |x' 1| ≤ B ∧ 0 ≤ x' 2 ∧ x' 2 ≤ L := by
  let n : ℤ := -⌊x 2 / L⌋
  have hx' : ‖(periodicProjection L x).1‖ ^ 2 ≤ liftCircle L h (x 2) ^ 2 := by
    rw [mem_liftedClosedTube_iff_definingFunction_le hh hp, tubeDefiningFunction, sub_nonpos] at hx
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact hx
  have hxSq : x 0 ^ 2 + x 1 ^ 2 ≤ (liftCircle L h (x 2)) ^ 2 := by
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hx'
  have hBound : (liftCircle L h (x 2)) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (liftCircle L h (x 2))]
    exact sq_le_sq' (by linarith [abs_nonneg (liftCircle L h (x 2)), hB (x 2)]) (hB (x 2))
  have hSq : x 0 ^ 2 + x 1 ^ 2 ≤ B ^ 2 := hxSq.trans hBound
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · have hx0' : (!₂[x 0, x 1, x 2 + (n : ℝ) * L] : Cartesian) 0 = x 0 := rfl
    have h0Sq : x 0 ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (x 1)]
    rw [hx0']
    exact abs_le.mpr (abs_le_of_sq_le_sq' h0Sq hBnn)
  · have hx1' : (!₂[x 0, x 1, x 2 + (n : ℝ) * L] : Cartesian) 1 = x 1 := rfl
    have h1Sq : x 1 ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (x 0)]
    rw [hx1']
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1Sq hBnn)
  · dsimp only
    have hfl : (⌊x 2 / L⌋ : ℝ) ≤ x 2 / L := Int.floor_le (x 2 / L)
    have h1 : 0 ≤ x 2 / L - (⌊x 2 / L⌋ : ℝ) := sub_nonneg.mpr hfl
    have h2 := mul_nonneg h1 hL.le
    dsimp [n]; push_cast
    nlinarith [div_mul_cancel₀ (x 2) hL.ne']
  · dsimp only
    have hfl : x 2 / L < (⌊x 2 / L⌋ : ℝ) + 1 := Int.lt_floor_add_one (x 2 / L)
    have h1 : x 2 / L - (⌊x 2 / L⌋ : ℝ) ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hL.le
    dsimp [n]; push_cast
    nlinarith [div_mul_cancel₀ (x 2) hL.ne']

/-- Any `C^{k+1}` function on `Cartesian` that is `L`-periodic in the axial coordinate `x 2`
satisfies `HasClosedTubeHolder L h k ν`. -/
private lemma hasClosedTubeHolder_of_periodic_contDiffSucc
    {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} (hh : Continuous h)
    (hp : ∀ z : AddCircle L, 0 < h z) {k : ℕ} {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (liftField L g)) :
    HasClosedTubeHolder L h k ν g := by
  let f : Cartesian → F := liftField L g
  have hPerAdd : ∀ (n : ℤ) (x : Cartesian), f (x + !₂[0, 0, (n : ℝ) * L]) = f x := by
    intro n x
    have hPrj : periodicProjection L (x + !₂[0, 0, (n : ℝ) * L]) = periodicProjection L x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection]
      · change ((x 2 : AddCircle L) + (((n : ℝ) * L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩)
        simp
    exact congrArg g hPrj
  have hPerDeriv : ∀ (j : ℕ) (n : ℤ) (x : Cartesian),
      iteratedFDeriv ℝ j f (x + !₂[0, 0, (n : ℝ) * L]) = iteratedFDeriv ℝ j f x := by
    intro j n x
    have hShift : (fun y : Cartesian => f (!₂[0, 0, (n : ℝ) * L] + y)) = f :=
      funext fun y => by rw [add_comm]; exact hPerAdd n y
    have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) x
    rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
    exact hEq
  have hContH : Continuous fun z : ℝ => liftCircle L h z := hh.comp (AddCircle.continuous_mk' L)
  have hPerH : Function.Periodic (liftCircle L h) L := liftCircle_periodic h
  obtain ⟨Bh, hBh⟩ := (hPerH.isBounded_of_continuous hL.ne' hContH).exists_norm_le
  let B₀ : ℝ := max 0 Bh
  have hBh' : ∀ z : ℝ, |liftCircle L h z| ≤ B₀ := fun z =>
    (hBh _ (mem_range_self z)).trans (le_max_right _ _)
  let Kprod : Set ((Fin 2 → ℝ) × ℝ) :=
    Metric.closedBall (0 : Fin 2 → ℝ) (B₀ + 1) ×ˢ Set.Icc (0 : ℝ) L
  have hKprodCompact : IsCompact Kprod :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (B₀ + 1)).prod isCompact_Icc
  let e : (Fin 2 → ℝ) × ℝ ≃ₜ Cartesian :=
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
      invFun := fun x => (![x 0, x 1], x 2)
      left_inv := fun p => by
        ext i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      continuous_toFun := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi; intro i; fin_cases i
        · exact (continuous_apply (0 : Fin 2)).comp (continuous_fst : Continuous fun p : (Fin 2 → ℝ) × ℝ => p.1)
        · exact (continuous_apply (1 : Fin 2)).comp (continuous_fst : Continuous fun p : (Fin 2 → ℝ) × ℝ => p.1)
        · exact continuous_snd
      continuous_invFun := by
        apply Continuous.prodMk
        · apply continuous_pi; intro i; fin_cases i <;>
            exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2 }
  let K : Set Cartesian := e '' Kprod
  have hKCompact : IsCompact K := hKprodCompact.image e.continuous
  have hShiftInK : ∀ {x : Cartesian},
      (∃ x₀ ∈ liftedClosedTube h, dist x x₀ ≤ 1) →
      ∃ n : ℤ, x + !₂[0, 0, (n : ℝ) * L] ∈ K := by
    rintro x ⟨x₀, hx₀, hdist⟩
    obtain ⟨n, hx0, hx1, _, _⟩ := shift_mem_compact_tube hL hh hp hBh' hx₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
    have hAbs0 : |x 0 - x₀ 0| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (x - x₀) (0 : Fin 3)).trans (by simpa [dist_eq_norm] using hdist)
    have hAbs1 : |x 1 - x₀ 1| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (x - x₀) (1 : Fin 3)).trans (by simpa [dist_eq_norm] using hdist)
    let m : ℤ := -⌊x 2 / L⌋
    have hm20 : 0 ≤ x 2 + (m : ℝ) * L := by
      have hfl : (⌊x 2 / L⌋ : ℝ) ≤ x 2 / L := Int.floor_le (x 2 / L)
      have h1 : 0 ≤ x 2 / L - (⌊x 2 / L⌋ : ℝ) := sub_nonneg.mpr hfl
      have h2 := mul_nonneg h1 hL.le
      dsimp [m]; push_cast
      nlinarith [div_mul_cancel₀ (x 2) hL.ne']
    have hm2L : x 2 + (m : ℝ) * L ≤ L := by
      have hfl : x 2 / L < (⌊x 2 / L⌋ : ℝ) + 1 := Int.lt_floor_add_one (x 2 / L)
      have h1 : x 2 / L - (⌊x 2 / L⌋ : ℝ) ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL.le
      dsimp [m]; push_cast
      nlinarith [div_mul_cancel₀ (x 2) hL.ne']
    refine ⟨m, ⟨(![x 0, x 1], x 2 + (m : ℝ) * L), ⟨?_, hm20, hm2L⟩, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (by linarith [le_max_left (0 : ℝ) Bh])]
      intro i; fin_cases i
      · dsimp
        have htri : |x 0| ≤ |x 0 - x₀ 0| + |x₀ 0| := by
          simpa [sub_add_cancel] using abs_add_le (x 0 - x₀ 0) (x₀ 0)
        linarith
      · dsimp
        have htri : |x 1| ≤ |x 1 - x₀ 1| + |x₀ 1| := by
          simpa [sub_add_cancel] using abs_add_le (x 1 - x₀ 1) (x₀ 1)
        linarith
    · ext i; fin_cases i <;> simp [e]
  have hBd : ∀ (j : ℕ), j ≤ k + 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ {x : Cartesian},
        (∃ x₀ ∈ liftedClosedTube h, dist x x₀ ≤ 1) →
        ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    intro j hj
    have hContJ : Continuous (iteratedFDeriv ℝ j f) :=
      hg.continuous_iteratedFDeriv (by exact_mod_cast hj)
    have hKNonempty : K.Nonempty := by
      refine ⟨e ((0 : Fin 2 → ℝ), 0), mem_image_of_mem e ⟨?_, le_rfl, hL.le⟩⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_zero]
      linarith [le_max_left (0 : ℝ) Bh]
    obtain ⟨xMax, _, hxMax⟩ := hKCompact.exists_isMaxOn hKNonempty hContJ.norm.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j f xMax‖, le_max_left _ _, fun {x} hx => ?_⟩
    obtain ⟨n, hxn⟩ := hShiftInK hx
    rw [← hPerDeriv j n x]
    exact (hxMax hxn).trans (le_max_right _ _)
  choose M hM₀ hM using fun j : Fin (k + 2) => hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ k + 1 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ k + 1
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ k + 1) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨x, hx, by simp⟩
  have hM'Ball (j : ℕ) (hj : j ≤ k + 1) {x x₀ : Cartesian}
      (hx₀ : x₀ ∈ liftedClosedTube h) (hdx : dist x x₀ ≤ 1) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨x₀, hx₀, hdx⟩
  have hOpen : IsOpen (liftedTube h) := isOpen_liftedTube hh
  have hClEq : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hh hp).symm
  let J : ClosedPatchJets (liftedTube h) f k :=
    { isOpen := hOpen
      contDiffOn := (hg.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j f
      agree := fun j _ x hx => by
        rw [iteratedFDerivWithin_of_isOpen j hOpen hx]
      continuous := fun j hj =>
        (hg.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k))).continuousOn }
  let H : ℝ := max (M' (k + 1)) (2 * M' k)
  have hH₀ : 0 ≤ H := le_max_of_le_left (hM'₀ (k + 1))
  have hInc : ∀ x ∈ closure (liftedTube h), ∀ y ∈ closure (liftedTube h),
      x ≠ y → ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ ν := by
    intro x hx y hy _hxy
    rw [hClEq] at hx hy
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ H * dist x y ^ ν
    by_cases hd : dist x y ≤ 1
    · have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
        hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hSlope : ∀ z ∈ Metric.closedBall x 1,
          ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ M' (k + 1) := by
        intro z hz
        have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ = ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [hNorm]
        exact hM'Ball (k + 1) le_rfl hx (Metric.mem_closedBall.mp hz)
      have hmv := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hDiffK z) hSlope (Metric.mem_closedBall.mpr (by rwa [dist_comm]))
        (Metric.mem_closedBall_self zero_le_one)
      rw [← dist_eq_norm x y] at hmv
      have hpow : dist x y ≤ dist x y ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      exact hmv.trans (mul_le_mul (le_max_left _ _) hpow dist_nonneg hH₀)
    · have h1 : 1 ≤ dist x y ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have h2 := (norm_sub_le _ _).trans (add_le_add (hM' k (Nat.le_succ k) hx)
        (hM' k (Nat.le_succ k) hy))
      calc
        ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ 2 * M' k := by linarith
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist x y ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  exact ⟨J, fun _ _ => rfl, M', H, ⟨fun j _ => hM'₀ j, hH₀, fun j hj x hx =>
    hM' j (Nat.le_succ_of_le hj) (hClEq ▸ hx), hInc⟩⟩

/-- Global smooth periodic extension of the capillary surface force `-γ κ n` to `PeriodicSpace L`. -/
private def capillarySmoothField (L γ : ℝ) (g : AddCircle L → ℝ) :
    PeriodicSpace L → Cartesian :=
  fun q => Quotient.liftOn q.2 (fun z => (-γ * curvature g z) • outwardNormal g q.1 z) (by
    intro a b hab
    have hEq : ∃ n : ℤ, b = a + n • L := by
      have hmem : -a + b ∈ AddSubgroup.zmultiples L := QuotientAddGroup.leftRel_apply.mp hab
      rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : k • L = -a + b := hk
      linarith
    rcases hEq with ⟨n, rfl⟩
    have hPerG : Function.Periodic (liftCircle L g) L := liftCircle_periodic g
    have hPerD1 : Function.Periodic (deriv (liftCircle L g)) L := by
      intro z
      have hShift : (fun w => liftCircle L g (w + L)) = liftCircle L g := funext hPerG
      have hEq1 := congrFun (congrArg deriv hShift) z
      simpa only [deriv_comp_add_const] using hEq1
    have hPerD2 : Function.Periodic (deriv (deriv (liftCircle L g))) L := by
      intro z
      have hShift : (fun w => deriv (liftCircle L g) (w + L)) = deriv (liftCircle L g) :=
        funext hPerD1
      have hEq2 := congrFun (congrArg deriv hShift) z
      simpa only [deriv_comp_add_const] using hEq2
    have hG : liftCircle L g (a + n • L) = liftCircle L g a := hPerG.zsmul n a
    have hD1 : deriv (liftCircle L g) (a + n • L) = deriv (liftCircle L g) a := hPerD1.zsmul n a
    have hD2 : deriv (deriv (liftCircle L g)) (a + n • L) = deriv (deriv (liftCircle L g)) a :=
      hPerD2.zsmul n a
    simp only [curvature, outwardNormal, hG, hD1, hD2])

private lemma liftField_capillarySmoothField {L γ : ℝ} (g : AddCircle L → ℝ) (x : Cartesian) :
    liftField L (capillarySmoothField L γ g) x =
      (-γ * curvature g (x 2)) • outwardNormal g (periodicProjection L x).1 (x 2) := rfl

private lemma contDiff_capillarySmoothField {L γ : ℝ} (g : AddCircle L → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g)) (hp : ∀ z : AddCircle L, 0 < g z) :
    ContDiff ℝ (⊤ : ℕ∞) (liftField L (capillarySmoothField L γ g)) := by
  have hFun : liftField L (capillarySmoothField L γ g) = fun x : Cartesian =>
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
        ![(-γ * curvature g (x 2)) * ((x 0 / liftCircle L g (x 2)) /
            Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2)),
          (-γ * curvature g (x 2)) * ((x 1 / liftCircle L g (x 2)) /
            Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2)),
          (-γ * curvature g (x 2)) * (-deriv (liftCircle L g) (x 2) /
            Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2))] := by
    ext x i
    rw [liftField_capillarySmoothField]
    fin_cases i <;>
      simp [outwardNormal, periodicProjection, PiLp.smul_apply, smul_eq_mul]
  rw [hFun]
  have hX0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => x 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff
  have hX1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => x 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).contDiff
  have hX2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => x 2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => liftCircle L g (x 2)) :=
    hg.comp hX2
  have hgD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (liftCircle L g)) :=
    (contDiff_infty_iff_deriv.mp hg).2
  have hgD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (liftCircle L g))) :=
    (contDiff_infty_iff_deriv.mp hgD1).2
  have hD1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => deriv (liftCircle L g) (x 2)) :=
    hgD1.comp hX2
  have hD2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => deriv (deriv (liftCircle L g)) (x 2)) :=
    hgD2.comp hX2
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian =>
      Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2)) := by
    refine ContDiff.sqrt (contDiff_const.add (hD1.pow 2)) fun x => ?_
    positivity
  have hCurv : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => curvature g (x 2)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian =>
      1 / (liftCircle L g (x 2) * Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2)) -
        deriv (deriv (liftCircle L g)) (x 2) /
          Real.sqrt (1 + deriv (liftCircle L g) (x 2) ^ 2) ^ 3)
    refine (contDiff_const.div (hG.mul hW) fun x => mul_ne_zero (hp _).ne' ?_).sub
      (hD2.div (hW.pow 3) fun x => pow_ne_zero 3 ?_)
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hScale : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian => -γ * curvature g (x 2)) :=
    contDiff_const.mul hCurv
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact hScale.mul ((hX0.div hG fun x => (hp _).ne').div hW fun x =>
      (Real.sqrt_pos.mpr (by positivity)).ne')
  · exact hScale.mul ((hX1.div hG fun x => (hp _).ne').div hW fun x =>
      (Real.sqrt_pos.mpr (by positivity)).ne')
  · exact hScale.mul (hD1.neg.div hW fun x =>
      (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma velocityO2EquivariantOn_capillarySmoothField {L γ : ℝ} (g : AddCircle L → ℝ) :
    VelocityO2EquivariantOn (surface g) (capillarySmoothField L γ g) := by
  rintro ⟨x1, x2⟩ _hx
  refine Quotient.inductionOn x2 fun z => ?_
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [capillarySmoothField, Quotient.liftOn_mk]
    ext i; fin_cases i <;>
      simp [outwardNormal, rotateTransverse, rotateCartesian, PiLp.smul_apply, smul_eq_mul] <;> ring
  · simp only [capillarySmoothField, Quotient.liftOn_mk]
    ext i; fin_cases i <;>
      (simp [outwardNormal, PiLp.smul_apply, smul_eq_mul]; try ring)

/-- From `HasClosedTubeHolder L g 3 ν u₂` for smooth positive `g`, the wall trace
`z ↦ liftField L u₂ (cylWallPt (liftCircle L g z) z)` is `ContDiff ℝ 2` with Lipschitz
second derivative. -/
private lemma wallTrace_contDiff2_lipschitz_of_holder3
    {L : ℝ} [Fact (0 < L)] (hL : 0 < L) {g : AddCircle L → ℝ}
    (hgSmooth : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g)) (hp : ∀ z : AddCircle L, 0 < g z)
    {ν : ℝ} {u₂ : Velocity L} (hu₂ : HasClosedTubeHolder L g 3 ν u₂) :
    ContDiff ℝ (2 : ℕ) (fun z : ℝ => liftField L u₂ (cylWallPt (liftCircle L g z) z)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ,
      ‖iteratedDeriv 2 (fun z : ℝ => liftField L u₂ (cylWallPt (liftCircle L g z) z)) z₁ -
        iteratedDeriv 2 (fun z : ℝ => liftField L u₂ (cylWallPt (liftCircle L g z) z)) z₂‖ ≤
        C * |z₁ - z₂| := by
  obtain ⟨Ju, hVal, M, H, hB⟩ := hu₂
  have hc0 : Continuous g := continuous_coinduced_dom.mpr hgSmooth.continuous
  have hOpen : IsOpen (liftedTube g) := isOpen_liftedTube hc0
  have hClEq : closure (liftedTube g) = liftedClosedTube g :=
    (liftedClosedTube_eq_closure hc0 hp).symm
  have hM1 : 0 ≤ M 1 := hB.M_nonneg 1 (by norm_num)
  have hM2 : 0 ≤ M 2 := hB.M_nonneg 2 (by norm_num)
  have hM3 : 0 ≤ M 3 := hB.M_nonneg 3 le_rfl
  let gLift : ℝ → ℝ := liftCircle L g
  have hPerG : Function.Periodic gLift L := liftCircle_periodic g
  have hPerD1 : Function.Periodic (deriv gLift) L := by
    intro z
    have hShift : (fun w => gLift (w + L)) = gLift := funext hPerG
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD2 : Function.Periodic (deriv (deriv gLift)) L := by
    intro z
    have hShift : (fun w => deriv gLift (w + L)) = deriv gLift := funext hPerD1
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD3 : Function.Periodic (deriv (deriv (deriv gLift))) L := by
    intro z
    have hShift : (fun w => deriv (deriv gLift) (w + L)) = deriv (deriv gLift) := funext hPerD2
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hgCD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv gLift) := (contDiff_infty_iff_deriv.mp hgSmooth).2
  have hgCD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv gLift)) := (contDiff_infty_iff_deriv.mp hgCD1).2
  have hgCD3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv gLift))) :=
    (contDiff_infty_iff_deriv.mp hgCD2).2
  obtain ⟨B1, hB1⟩ := (hPerD1.isBounded_of_continuous hL.ne' hgCD1.continuous).exists_norm_le
  obtain ⟨B2, hB2⟩ := (hPerD2.isBounded_of_continuous hL.ne' hgCD2.continuous).exists_norm_le
  obtain ⟨B3, hB3⟩ := (hPerD3.isBounded_of_continuous hL.ne' hgCD3.continuous).exists_norm_le
  let K1 : ℝ := max 0 B1 + 1
  let K2 : ℝ := max 0 B2
  let K3 : ℝ := max 0 B3
  have hK2 : ∀ z : ℝ, |deriv (deriv gLift) z| ≤ K2 := fun z =>
    (hB2 _ (mem_range_self z)).trans (le_max_right _ _)
  have hK3 : ∀ z : ℝ, |deriv (deriv (deriv gLift)) z| ≤ K3 := fun z =>
    (hB3 _ (mem_range_self z)).trans (le_max_right _ _)
  let γ : ℝ → ℝ → Cartesian := fun δ z => cylWallPt ((1 - δ) * gLift z) z
  let γ' : ℝ → ℝ → Cartesian := fun δ z => !₂[(1 - δ) * deriv gLift z, 0, 1]
  let γ'' : ℝ → ℝ → Cartesian := fun δ z => !₂[(1 - δ) * deriv (deriv gLift) z, 0, 0]
  let γ''' : ℝ → ℝ → Cartesian := fun δ z => !₂[(1 - δ) * deriv (deriv (deriv gLift)) z, 0, 0]
  have hγ_tube : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, γ δ z ∈ liftedTube g := by
    intro δ hδ0 hδ1 z
    have hPos : 0 < g (z : AddCircle L) := hp (z : AddCircle L)
    rw [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, sub_neg]
    dsimp [γ, cylWallPt, gLift]
    rw [zero_pow two_ne_zero, add_zero, mul_pow]
    have hSq : (1 - δ) ^ 2 < 1 := by nlinarith
    have hPos' : 0 < liftCircle L g z := hPos
    nlinarith [sq_pos_of_pos hPos']
  have hγ_cl : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, γ δ z ∈ liftedClosedTube g := by
    intro δ hδ0 hδ1 z
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos]
    dsimp [γ, cylWallPt]
    rw [zero_pow two_ne_zero, add_zero, mul_pow]
    have hSq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (gLift z)]
  have hγ_cont : ∀ z : ℝ, Continuous (fun δ : ℝ => γ δ z) := fun z => by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ'_cont : ∀ z : ℝ, Continuous (fun δ : ℝ => γ' δ z) := fun z => by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ''_cont : ∀ z : ℝ, Continuous (fun δ : ℝ => γ'' δ z) := fun z => by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ'_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ' δ z‖ ≤ K1 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ']
    rw [zero_pow two_ne_zero, add_zero, one_pow]
    have hAbs : |(1 - δ) * deriv gLift z| ≤ max 0 B1 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc
        (1 - δ) * |deriv gLift z| ≤ 1 * max 0 B1 :=
            mul_le_mul (by linarith) ((hB1 _ (mem_range_self z)).trans (le_max_right _ _))
              (abs_nonneg _) zero_le_one
        _ = max 0 B1 := one_mul _
    have hSq : ((1 - δ) * deriv gLift z) ^ 2 ≤ (max 0 B1) ^ 2 := by
      rw [← sq_abs ((1 - δ) * deriv gLift z)]
      exact sq_le_sq' (by linarith [abs_nonneg ((1 - δ) * deriv gLift z)]) hAbs
    dsimp [K1]
    nlinarith [le_max_left (0 : ℝ) B1]
  have hγ''_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ'' δ z‖ ≤ K2 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_left _ _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ'']
    rw [zero_pow two_ne_zero, add_zero, add_zero]
    rw [← sq_abs ((1 - δ) * deriv (deriv gLift) z)]
    refine sq_le_sq' ?_ ?_
    · linarith [abs_nonneg ((1 - δ) * deriv (deriv gLift) z), le_max_left (0 : ℝ) B2]
    · rw [abs_mul, abs_of_nonneg (by linarith)]
      calc
        (1 - δ) * |deriv (deriv gLift) z| ≤ 1 * K2 :=
            mul_le_mul (by linarith) (hK2 z) (abs_nonneg _) zero_le_one
        _ = K2 := one_mul _
  have hγ'''_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ''' δ z‖ ≤ K3 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_left _ _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ''']
    rw [zero_pow two_ne_zero, add_zero, add_zero]
    rw [← sq_abs ((1 - δ) * deriv (deriv (deriv gLift)) z)]
    refine sq_le_sq' ?_ ?_
    · linarith [abs_nonneg ((1 - δ) * deriv (deriv (deriv gLift)) z), le_max_left (0 : ℝ) B3]
    · rw [abs_mul, abs_of_nonneg (by linarith)]
      calc
        (1 - δ) * |deriv (deriv (deriv gLift)) z| ≤ 1 * K3 :=
            mul_le_mul (by linarith) (hK3 z) (abs_nonneg _) zero_le_one
        _ = K3 := one_mul _
  have hHasDeriv_γ : ∀ δ z, HasDerivAt (γ δ) (γ' δ z) z := by
    intro δ z
    have hPi : HasDerivAt (fun w => ![(1 - δ) * gLift w, (0 : ℝ), w])
        ![(1 - δ) * deriv gLift z, 0, 1] z := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact (hgSmooth.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_id z
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  have hHasDeriv_γ' : ∀ δ z, HasDerivAt (γ' δ) (γ'' δ z) z := by
    intro δ z
    have hPi : HasDerivAt (fun w => ![(1 - δ) * deriv gLift w, (0 : ℝ), 1])
        ![(1 - δ) * deriv (deriv gLift) z, 0, 0] z := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact (hgCD1.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 1
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  have hHasDeriv_γ'' : ∀ δ z, HasDerivAt (γ'' δ) (γ''' δ z) z := by
    intro δ z
    have hPi : HasDerivAt (fun w => ![(1 - δ) * deriv (deriv gLift) w, (0 : ℝ), 0])
        ![(1 - δ) * deriv (deriv (deriv gLift)) z, 0, 0] z := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact (hgCD2.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 0
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  let F₀ : ℝ → ℝ → Cartesian := fun δ z => Ju.value (γ δ z)
  let F₁ : ℝ → ℝ → Cartesian := fun δ z => Ju.jet 1 (γ δ z) ![γ' δ z]
  let F₂ : ℝ → ℝ → Cartesian := fun δ z =>
    Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z] + Ju.jet 1 (γ δ z) ![γ'' δ z]
  let F₃ : ℝ → ℝ → Cartesian := fun δ z =>
    Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] +
      Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z] +
      2 • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z] +
      Ju.jet 1 (γ δ z) ![γ''' δ z]
  let curry1 := (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
  let curry2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
  have hDF0 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₀ δ) (F₁ δ z) z := by
    intro δ hδ0 hδ1 z
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ0 := (hasFDerivWithinAt_jet Ju (by norm_num : 0 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hV0 : HasDerivAt (fun w => Ju.jet 0 (γ δ w))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) Cartesian
          (Ju.jet 1 (γ δ z))) (γ' δ z)) z :=
      hJ0.comp_hasDerivAt z (hHasDeriv_γ δ z)
    let curry0 : SpatialJet Cartesian Cartesian 0 →L[ℝ] Cartesian :=
      (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
    have hF0eq : (fun w => curry0 (Ju.jet 0 (γ δ w))) = F₀ δ := funext fun w => by
      change Ju.jet 0 (γ δ w) 0 = Ju.jet 0 (γ δ w) Fin.elim0
      congr 1; ext i; exact i.elim0
    rw [← hF0eq]
    refine ((hasDerivAt_const z curry0).clm_apply hV0).congr_deriv ?_
    ext i
    simp [F₁, curry0]
  have hHasDeriv_jet1_vec : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ (v : ℝ → Cartesian) (v' : Cartesian) (z : ℝ), HasDerivAt v v' z →
      HasDerivAt (fun w => Ju.jet 1 (γ δ w) ![v w])
        (Ju.jet 2 (γ δ z) ![γ' δ z, v z] + Ju.jet 1 (γ δ z) ![v']) z := by
    intro δ hδ0 hδ1 v v' z hv
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ1 := (hasFDerivWithinAt_jet Ju (by norm_num : 1 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hJetComp : HasDerivAt (fun w => Ju.jet 1 (γ δ w))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian
          (Ju.jet 2 (γ δ z)) (γ' δ z)) z :=
      hJ1.comp_hasDerivAt z (hHasDeriv_γ δ z)
    have hCLM : HasDerivAt (fun w => curry1 (Ju.jet 1 (γ δ w)))
        (curry1 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian
          (Ju.jet 2 (γ δ z)) (γ' δ z))) z :=
      (ContinuousLinearMap.hasFDerivAt curry1).comp_hasDerivAt z hJetComp
    have hApp : HasDerivAt (fun w => curry1 (Ju.jet 1 (γ δ w)) (v w))
        (curry1 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian
          (Ju.jet 2 (γ δ z)) (γ' δ z)) (v z) + curry1 (Ju.jet 1 (γ δ z)) v') z :=
      hCLM.clm_apply hv
    have hAppEq : (fun w => curry1 (Ju.jet 1 (γ δ w)) (v w)) =
        (fun w => Ju.jet 1 (γ δ w) ![v w]) := by
      funext w
      change Ju.jet 1 (γ δ w) (fun _ => v w) = Ju.jet 1 (γ δ w) ![v w]
      congr 1; ext j; fin_cases j; rfl
    rw [hAppEq] at hApp
    refine hApp.congr_deriv ?_
    change Ju.jet 2 (γ δ z) (Fin.cons (γ' δ z) (fun _ => v z)) + Ju.jet 1 (γ δ z) (fun _ => v') =
      Ju.jet 2 (γ δ z) ![γ' δ z, v z] + Ju.jet 1 (γ δ z) ![v']
    congr 1
    · congr 1; ext j; fin_cases j <;> rfl
    · congr 1; ext j; fin_cases j; rfl
  have hHasDeriv_jet2_vec : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ (v₁ v₂ : ℝ → Cartesian) (v₁' v₂' : Cartesian) (z : ℝ),
      HasDerivAt v₁ v₁' z → HasDerivAt v₂ v₂' z →
      HasDerivAt (fun w => Ju.jet 2 (γ δ w) ![v₁ w, v₂ w])
        (Ju.jet 3 (γ δ z) ![γ' δ z, v₁ z, v₂ z] +
          Ju.jet 2 (γ δ z) ![v₁', v₂ z] +
          Ju.jet 2 (γ δ z) ![v₁ z, v₂']) z := by
    intro δ hδ0 hδ1 v₁ v₂ v₁' v₂' z hv₁ hv₂
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ2 := (hasFDerivWithinAt_jet Ju (by norm_num : 2 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hJetComp : HasDerivAt (fun w => Ju.jet 2 (γ δ w))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z)) z :=
      hJ2.comp_hasDerivAt z (hHasDeriv_γ δ z)
    have hCurry2 : HasDerivAt (fun w => curry2 (Ju.jet 2 (γ δ w)))
        (curry2 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z))) z :=
      (ContinuousLinearMap.hasFDerivAt curry2).comp_hasDerivAt z hJetComp
    have hApp1 : HasDerivAt (fun w => curry2 (Ju.jet 2 (γ δ w)) (v₁ w))
        (curry2 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z)) (v₁ z) + curry2 (Ju.jet 2 (γ δ z)) v₁') z :=
      hCurry2.clm_apply hv₁
    have hCurry1 : HasDerivAt (fun w => curry1 (curry2 (Ju.jet 2 (γ δ w)) (v₁ w)))
        (curry1 (curry2 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z)) (v₁ z) + curry2 (Ju.jet 2 (γ δ z)) v₁')) z :=
      (ContinuousLinearMap.hasFDerivAt curry1).comp_hasDerivAt z hApp1
    have hApp2 : HasDerivAt (fun w => curry1 (curry2 (Ju.jet 2 (γ δ w)) (v₁ w)) (v₂ w))
        ((curry1 (curry2 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Cartesian) Cartesian
            (Ju.jet 3 (γ δ z)) (γ' δ z)) (v₁ z) + curry2 (Ju.jet 2 (γ δ z)) v₁')) (v₂ z) +
          curry1 (curry2 (Ju.jet 2 (γ δ z)) (v₁ z)) v₂') z :=
      hCurry1.clm_apply hv₂
    have hAppEq : (fun w => curry1 (curry2 (Ju.jet 2 (γ δ w)) (v₁ w)) (v₂ w)) =
        (fun w => Ju.jet 2 (γ δ w) ![v₁ w, v₂ w]) := by
      funext w
      change Ju.jet 2 (γ δ w) (Fin.cons (v₁ w) (fun _ => v₂ w)) = Ju.jet 2 (γ δ w) ![v₁ w, v₂ w]
      congr 1; ext j; fin_cases j <;> rfl
    rw [hAppEq] at hApp2
    refine hApp2.congr_deriv ?_
    rw [map_add, add_apply]
    change Ju.jet 3 (γ δ z) (Fin.cons (γ' δ z) (Fin.cons (v₁ z) (fun _ => v₂ z))) +
        Ju.jet 2 (γ δ z) (Fin.cons v₁' (fun _ => v₂ z)) +
        Ju.jet 2 (γ δ z) (Fin.cons (v₁ z) (fun _ => v₂')) =
      Ju.jet 3 (γ δ z) ![γ' δ z, v₁ z, v₂ z] +
        Ju.jet 2 (γ δ z) ![v₁', v₂ z] +
        Ju.jet 2 (γ δ z) ![v₁ z, v₂']
    congr 1
    · congr 1
      · congr 1; ext j; fin_cases j <;> rfl
      · congr 1; ext j; fin_cases j <;> rfl
    · congr 1; ext j; fin_cases j <;> rfl
  have hDF1 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₁ δ) (F₂ δ z) z := by
    intro δ hδ0 hδ1 z
    exact hHasDeriv_jet1_vec hδ0 hδ1 (γ' δ) (γ'' δ z) z (hHasDeriv_γ' δ z)
  have hDF2 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₂ δ) (F₃ δ z) z := by
    intro δ hδ0 hδ1 z
    have hA := hHasDeriv_jet2_vec hδ0 hδ1 (γ' δ) (γ' δ) (γ'' δ z) (γ'' δ z) z
      (hHasDeriv_γ' δ z) (hHasDeriv_γ' δ z)
    have hB := hHasDeriv_jet1_vec hδ0 hδ1 (γ'' δ) (γ''' δ z) z (hHasDeriv_γ'' δ z)
    refine (hA.add hB).congr_deriv ?_
    dsimp [F₃]
    rw [two_smul]
    abel
  let C₃ : ℝ := M 3 * K1 ^ 3 + 3 * M 2 * K2 * K1 + M 1 * K3
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hF3_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₃ δ z‖ ≤ C₃ := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    have h3 : ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖ ≤ M 3 * K1 ^ 3 := by
      calc
        ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖
            ≤ ‖Ju.jet 3 (γ δ z)‖ * ∏ i : Fin 3, ‖![γ' δ z, γ' δ z, γ' δ z] i‖ :=
              (Ju.jet 3 (γ δ z)).le_opNorm _
        _ ≤ M 3 * K1 ^ 3 := by
            have hj := hB.jet_le 3 le_rfl (γ δ z) hMemCl
            have hk : ‖γ' δ z‖ ≤ K1 := hγ'_norm hδ0 hδ1 z
            have hK1_nn : 0 ≤ K1 := (norm_nonneg _).trans hk
            have hp3 : ∏ i : Fin 3, ‖![γ' δ z, γ' δ z, γ' δ z] i‖ ≤ K1 ^ 3 := by
              rw [Fin.prod_univ_three]
              dsimp
              exact (mul_le_mul (mul_le_mul hk hk (norm_nonneg _) hK1_nn) hk
                (norm_nonneg _) (mul_nonneg hK1_nn hK1_nn)).trans_eq (by ring)
            exact mul_le_mul hj hp3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM3
    have h2a : ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ ≤ M 2 * K2 * K1 := by
      calc
        ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖
            ≤ ‖Ju.jet 2 (γ δ z)‖ * ∏ i : Fin 2, ‖![γ'' δ z, γ' δ z] i‖ :=
              (Ju.jet 2 (γ δ z)).le_opNorm _
        _ ≤ M 2 * (K2 * K1) := by
            have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
            have hp2 : ∏ i : Fin 2, ‖![γ'' δ z, γ' δ z] i‖ ≤ K2 * K1 := by
              rw [Fin.prod_univ_two]
              exact mul_le_mul (hγ''_norm hδ0 hδ1 z) (hγ'_norm hδ0 hδ1 z)
                (norm_nonneg _) (le_max_left _ _)
            exact mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM2
        _ = M 2 * K2 * K1 := by ring
    have h2b : ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ ≤ M 2 * K2 * K1 := by
      calc
        ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖
            ≤ ‖Ju.jet 2 (γ δ z)‖ * ∏ i : Fin 2, ‖![γ' δ z, γ'' δ z] i‖ :=
              (Ju.jet 2 (γ δ z)).le_opNorm _
        _ ≤ M 2 * (K1 * K2) := by
            have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
            have hp2 : ∏ i : Fin 2, ‖![γ' δ z, γ'' δ z] i‖ ≤ K1 * K2 := by
              rw [Fin.prod_univ_two]
              exact mul_le_mul (hγ'_norm hδ0 hδ1 z) (hγ''_norm hδ0 hδ1 z)
                (norm_nonneg _) (by positivity)
            exact mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM2
        _ = M 2 * K2 * K1 := by ring
    have h1 : ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ ≤ M 1 * K3 := by
      calc
        ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖
            ≤ ‖Ju.jet 1 (γ δ z)‖ * ∏ i : Fin 1, ‖![γ''' δ z] i‖ :=
              (Ju.jet 1 (γ δ z)).le_opNorm _
        _ ≤ M 1 * K3 := by
            have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
            have hp1 : ∏ i : Fin 1, ‖![γ''' δ z] i‖ ≤ K3 := by
              rw [Fin.prod_univ_one]
              exact hγ'''_norm hδ0 hδ1 z
            exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM1
    dsimp [F₃]
    have htri : ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] +
          Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z] +
          (2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z] +
          Ju.jet 1 (γ δ z) ![γ''' δ z]‖ ≤
        ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖ +
          ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ +
          ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ +
          ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have h2sm : ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ ≤ 2 * (M 2 * K2 * K1) := by
      rw [two_nsmul]
      exact (norm_add_le _ _).trans (by linarith [h2b])
    calc
      ‖F₃ δ z‖ ≤ M 3 * K1 ^ 3 + M 2 * K2 * K1 + 2 * (M 2 * K2 * K1) + M 1 * K3 := by
          linarith [htri, h3, h2a, h2sm, h1]
      _ = C₃ := by dsimp [C₃]; ring
  have hF1_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₁ δ z‖ ≤ M 1 * K1 := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    calc
      ‖Ju.jet 1 (γ δ z) ![γ' δ z]‖
          ≤ ‖Ju.jet 1 (γ δ z)‖ * ∏ i : Fin 1, ‖![γ' δ z] i‖ := (Ju.jet 1 (γ δ z)).le_opNorm _
      _ ≤ M 1 * K1 := by
          have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
          have hp1 : ∏ i : Fin 1, ‖![γ' δ z] i‖ ≤ K1 := by
            rw [Fin.prod_univ_one]; exact hγ'_norm hδ0 hδ1 z
          exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM1
  have hF2_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₂ δ z‖ ≤ M 2 * K1 ^ 2 + M 1 * K2 := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    have h2 : ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z]‖ ≤ M 2 * K1 ^ 2 := by
      calc
        ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z]‖
            ≤ ‖Ju.jet 2 (γ δ z)‖ * ∏ i : Fin 2, ‖![γ' δ z, γ' δ z] i‖ := (Ju.jet 2 (γ δ z)).le_opNorm _
        _ ≤ M 2 * K1 ^ 2 := by
            have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
            have hp2 : ∏ i : Fin 2, ‖![γ' δ z, γ' δ z] i‖ ≤ K1 ^ 2 := by
              rw [Fin.prod_univ_two, sq]
              exact mul_le_mul (hγ'_norm hδ0 hδ1 z) (hγ'_norm hδ0 hδ1 z)
                (norm_nonneg _) (by positivity)
            exact mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM2
    have h1 : ‖Ju.jet 1 (γ δ z) ![γ'' δ z]‖ ≤ M 1 * K2 := by
      calc
        ‖Ju.jet 1 (γ δ z) ![γ'' δ z]‖
            ≤ ‖Ju.jet 1 (γ δ z)‖ * ∏ i : Fin 1, ‖![γ'' δ z] i‖ := (Ju.jet 1 (γ δ z)).le_opNorm _
        _ ≤ M 1 * K2 := by
            have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
            have hp1 : ∏ i : Fin 1, ‖![γ'' δ z] i‖ ≤ K2 := by
              rw [Fin.prod_univ_one]; exact hγ''_norm hδ0 hδ1 z
            exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM1
    exact (norm_add_le _ _).trans (add_le_add h2 h1)
  have hTend_γ : ∀ z : ℝ, Tendsto (fun δ => γ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (γ 0 z)) :=
    fun z => (hγ_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTend_γ_within : ∀ z : ℝ,
      Tendsto (fun δ => γ δ z) (𝓝[>] (0 : ℝ)) (𝓝[liftedClosedTube g] (γ 0 z)) := by
    intro z
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hTend_γ z, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    exact hγ_cl hδ.1.le hδ.2 z
  have hContJ0 : ContinuousOn Ju.value (liftedClosedTube g) :=
    closedPatchJets_value_continuousOn Ju |>.mono hClEq.ge
  have hContJ1 : ContinuousOn (Ju.jet 1) (liftedClosedTube g) :=
    (Ju.continuous 1 (by norm_num)).mono hClEq.ge
  have hContJ2 : ContinuousOn (Ju.jet 2) (liftedClosedTube g) :=
    (Ju.continuous 2 (by norm_num)).mono hClEq.ge
  have hTend_F0 : ∀ z : ℝ, Tendsto (fun δ => F₀ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ 0 z)) :=
    fun z => (hContJ0.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
      (hTend_γ_within z)
  have hF1_eval : ∀ δ z, F₁ δ z = curry1 (Ju.jet 1 (γ δ z)) (γ' δ z) := fun δ z => by
    change Ju.jet 1 (γ δ z) ![γ' δ z] = Ju.jet 1 (γ δ z) (fun _ => γ' δ z)
    congr 1; ext j; fin_cases j; rfl
  have hF2_eval : ∀ δ z, F₂ δ z =
      curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (γ' δ z) + curry1 (Ju.jet 1 (γ δ z)) (γ'' δ z) :=
    fun δ z => by
      change Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z] + Ju.jet 1 (γ δ z) ![γ'' δ z] =
        Ju.jet 2 (γ δ z) (Fin.cons (γ' δ z) (fun _ => γ' δ z)) + Ju.jet 1 (γ δ z) (fun _ => γ'' δ z)
      congr 1
      · congr 1; ext j; fin_cases j <;> rfl
      · congr 1; ext j; fin_cases j; rfl
  let eval₁ := curry1
  let eval₂_1 : SpatialJet Cartesian Cartesian 2 →L[ℝ] Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ((ContinuousLinearMap.compL ℝ Cartesian (SpatialJet Cartesian Cartesian 1)
      (Cartesian →L[ℝ] Cartesian)) curry1).comp curry2
  have hTend_F1 : ∀ z : ℝ, Tendsto (fun δ => F₁ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₁ 0 z)) := by
    intro z
    simp_rw [hF1_eval]
    have hJ : Tendsto (fun δ => eval₁ (Ju.jet 1 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (eval₁ (Ju.jet 1 (γ 0 z)))) :=
      (eval₁.continuous.tendsto _).comp
        ((hContJ1.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    exact ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto).comp
      (hJ.prodMk_nhds ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hTend_F2 : ∀ z : ℝ, Tendsto (fun δ => F₂ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₂ 0 z)) := by
    intro z
    simp_rw [hF2_eval]
    have hJ2 : Tendsto (fun δ => curry2 (Ju.jet 2 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry2 (Ju.jet 2 (γ 0 z)))) :=
      (curry2.continuous.tendsto _).comp
        ((hContJ2.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    have hJ1 : Tendsto (fun δ => curry1 (Ju.jet 1 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (Ju.jet 1 (γ 0 z)))) :=
      (curry1.continuous.tendsto _).comp
        ((hContJ1.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    have hA1 : Tendsto (fun δ => curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z))) :=
      tendsto_evalCLM hJ2 ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hA2 : Tendsto (fun δ => curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z)))) :=
      (curry1.continuous.tendsto _).comp hA1
    have hA : Tendsto (fun δ => curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (γ' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z)) (γ' 0 z))) :=
      tendsto_evalCLM hA2 ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hB : Tendsto (fun δ => curry1 (Ju.jet 1 (γ δ z)) (γ'' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (Ju.jet 1 (γ 0 z)) (γ'' 0 z))) :=
      tendsto_evalCLM hJ1 ((hγ''_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact hA.add hB
  have hCont_γ0 : Continuous (γ 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgSmooth.continuous
    · exact continuous_const
    · exact continuous_id
  have hCont_γ'0 : Continuous (γ' 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgCD1.continuous
    · exact continuous_const
    · exact continuous_const
  have hCont_γ''0 : Continuous (γ'' 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgCD2.continuous
    · exact continuous_const
    · exact continuous_const
  have hCont_F1_0 : Continuous (F₁ 0) := by
    have hEq : F₁ 0 = fun z => eval₁ (Ju.jet 1 (γ 0 z)) (γ' 0 z) := funext (hF1_eval 0)
    rw [hEq]
    have hJ1 : Continuous (fun z => Ju.jet 1 (γ 0 z)) :=
      hContJ1.comp_continuous hCont_γ0 fun z => hγ_cl le_rfl (by norm_num) z
    exact (eval₁.continuous.comp hJ1).clm_apply hCont_γ'0
  have hCont_F2_0 : Continuous (F₂ 0) := by
    have hEq : F₂ 0 = fun z =>
        eval₂_1 (Ju.jet 2 (γ 0 z)) (γ' 0 z) (γ' 0 z) + eval₁ (Ju.jet 1 (γ 0 z)) (γ'' 0 z) :=
      funext (hF2_eval 0)
    rw [hEq]
    have hJ2 : Continuous (fun z => Ju.jet 2 (γ 0 z)) :=
      hContJ2.comp_continuous hCont_γ0 fun z => hγ_cl le_rfl (by norm_num) z
    have hJ1 : Continuous (fun z => Ju.jet 1 (γ 0 z)) :=
      hContJ1.comp_continuous hCont_γ0 fun z => hγ_cl le_rfl (by norm_num) z
    exact (((eval₂_1.continuous.comp hJ2).clm_apply hCont_γ'0).clm_apply hCont_γ'0).add
      ((eval₁.continuous.comp hJ1).clm_apply hCont_γ''0)
  have hCont_F1_δ : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → Continuous (F₁ δ) := fun hδ0 hδ1 =>
    continuous_iff_continuousAt.mpr fun z => (hDF1 hδ0 hδ1 z).continuousAt
  have hCont_F2_δ : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → Continuous (F₂ δ) := fun hδ0 hδ1 =>
    continuous_iff_continuousAt.mpr fun z => (hDF2 hδ0 hδ1 z).continuousAt
  have hFTC0 : ∀ a b : ℝ, ∫ t in a..b, F₁ 0 t = F₀ 0 b - F₀ 0 a := by
    intro a b
    have hMeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F₁ δ) (volume.restrict (Set.uIoc a b)) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact (hCont_F1_δ hδ.1 hδ.2).aestronglyMeasurable
    have hDom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        ‖F₁ δ t‖ ≤ M 1 * K1 := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact Eventually.of_forall fun t _ => hF1_bd hδ.1.le hδ.2 t
    have hTendInt : Tendsto (fun δ => ∫ t in a..b, F₁ δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in a..b, F₁ 0 t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => M 1 * K1) hMeas hDom intervalIntegrable_const
        (Eventually.of_forall fun t _ => hTend_F1 t)
    have hTendRHS : Tendsto (fun δ => F₀ δ b - F₀ δ a) (𝓝[>] (0 : ℝ))
        (𝓝 (F₀ 0 b - F₀ 0 a)) :=
      (hTend_F0 b).sub (hTend_F0 a)
    have hEq_ev : (fun δ => ∫ t in a..b, F₁ δ t) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ => F₀ δ b - F₀ δ a) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDF0 hδ.1 hδ.2 t)
        ((hCont_F1_δ hδ.1 hδ.2).intervalIntegrable a b)
    exact tendsto_nhds_unique (hTendInt.congr' hEq_ev) hTendRHS
  have hFTC1 : ∀ a b : ℝ, ∫ t in a..b, F₂ 0 t = F₁ 0 b - F₁ 0 a := by
    intro a b
    have hMeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F₂ δ) (volume.restrict (Set.uIoc a b)) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact (hCont_F2_δ hδ.1 hδ.2).aestronglyMeasurable
    have hDom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        ‖F₂ δ t‖ ≤ M 2 * K1 ^ 2 + M 1 * K2 := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact Eventually.of_forall fun t _ => hF2_bd hδ.1.le hδ.2 t
    have hTendInt : Tendsto (fun δ => ∫ t in a..b, F₂ δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in a..b, F₂ 0 t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => M 2 * K1 ^ 2 + M 1 * K2) hMeas hDom intervalIntegrable_const
        (Eventually.of_forall fun t _ => hTend_F2 t)
    have hTendRHS : Tendsto (fun δ => F₁ δ b - F₁ δ a) (𝓝[>] (0 : ℝ))
        (𝓝 (F₁ 0 b - F₁ 0 a)) :=
      (hTend_F1 b).sub (hTend_F1 a)
    have hEq_ev : (fun δ => ∫ t in a..b, F₂ δ t) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ => F₁ δ b - F₁ δ a) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDF1 hδ.1 hδ.2 t)
        ((hCont_F2_δ hδ.1 hδ.2).intervalIntegrable a b)
    exact tendsto_nhds_unique (hTendInt.congr' hEq_ev) hTendRHS
  have hD0_0 : ∀ z : ℝ, HasDerivAt (F₀ 0) (F₁ 0 z) z := fun z => by
    have hIntD := intervalIntegral.integral_hasDerivAt_right
      (hCont_F1_0.intervalIntegrable 0 z) (hCont_F1_0.stronglyMeasurableAtFilter _ _)
      hCont_F1_0.continuousAt
    have hEqFun : (fun b => ∫ t in (0 : ℝ)..b, F₁ 0 t) = fun b => F₀ 0 b - F₀ 0 0 :=
      funext (hFTC0 0)
    rw [hEqFun] at hIntD
    simpa only [sub_add_cancel] using hIntD.add_const (F₀ 0 0)
  have hD1_0 : ∀ z : ℝ, HasDerivAt (F₁ 0) (F₂ 0 z) z := fun z => by
    have hIntD := intervalIntegral.integral_hasDerivAt_right
      (hCont_F2_0.intervalIntegrable 0 z) (hCont_F2_0.stronglyMeasurableAtFilter _ _)
      hCont_F2_0.continuousAt
    have hEqFun : (fun b => ∫ t in (0 : ℝ)..b, F₂ 0 t) = fun b => F₁ 0 b - F₁ 0 0 :=
      funext (hFTC1 0)
    rw [hEqFun] at hIntD
    simpa only [sub_add_cancel] using hIntD.add_const (F₁ 0 0)
  have hF2_lip_0 : ∀ z₁ z₂ : ℝ, ‖F₂ 0 z₁ - F₂ 0 z₂‖ ≤ C₃ * |z₁ - z₂| := by
    intro z₁ z₂
    have hTendL : Tendsto (fun δ => ‖F₂ δ z₁ - F₂ δ z₂‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖F₂ 0 z₁ - F₂ 0 z₂‖) :=
      ((hTend_F2 z₁).sub (hTend_F2 z₂)).norm
    have hBound_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖F₂ δ z₁ - F₂ δ z₂‖ ≤ C₃ * |z₁ - z₂| := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun w _ => (hDF2 hδ.1 hδ.2 w).differentiableAt)
        (fun w _ => by
          rw [(hDF2 hδ.1 hδ.2 w).deriv]
          exact hF3_bd hδ.1.le hδ.2 w)
        (mem_univ z₂) (mem_univ z₁)
      simpa only [Real.norm_eq_abs] using hmv
    exact le_of_tendsto hTendL hBound_ev
  have hF0_eq : (fun z : ℝ => liftField L u₂ (cylWallPt (liftCircle L g z) z)) = F₀ 0 := by
    refine funext fun z => ?_
    have hMem := hγ_cl le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) z
    have hEq := hVal hMem
    simpa [F₀, γ, zero_sub, sub_zero, one_mul] using hEq.symm
  rw [hF0_eq]
  have hCD1 : ContDiff ℝ (1 : ℕ) (F₁ 0) :=
    contDiff_one_iff_deriv.mpr ⟨fun z => (hD1_0 z).differentiableAt,
      hCont_F2_0.congr fun z => (hD1_0 z).deriv.symm⟩
  have hCD2 : ContDiff ℝ (2 : ℕ) (F₀ 0) := by
    rw [show ((2 : ℕ) : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun z => (hD0_0 z).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hDer0 : deriv (F₀ 0) = F₁ 0 := funext fun z => (hD0_0 z).deriv
    rw [hDer0]
    exact hCD1
  have hIter2 : iteratedDeriv 2 (F₀ 0) = F₂ 0 := by
    ext z
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (F₀ 0) = F₁ 0 from funext fun w => (hD0_0 w).deriv,
      (hD1_0 z).deriv]
  refine ⟨hCD2, C₃, hC₃_nn, fun z₁ z₂ => ?_⟩
  rw [hIter2]
  exact hF2_lip_0 z₁ z₂

/-- A periodic `ContDiff ℝ 2` function `w : AddCircle L → ℝ` with Lipschitz second derivative
lies in `closure (smoothHolderProfiles L 2 ν)`. -/
private lemma mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {w : AddCircle L → ℝ} (hw : ContDiff ℝ (2 : ℕ) (liftCircle L w))
    {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z₁ z₂ : ℝ, |iteratedDeriv 2 (liftCircle L w) z₁ -
      iteratedDeriv 2 (liftCircle L w) z₂| ≤ C * |z₁ - z₂|) :
    ∃ (B : ℝ) (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L w) 2)
      (hJ : HolderBudget J ν B),
      holderProfileOfClosedPatchJets hν₀.le J hJ ∈ closure (smoothHolderProfiles L 2 ν) := by
  have hL : 0 < L := Fact.out
  let J : ClosedPatchJets (univ : Set ℝ) (liftCircle L w) 2 :=
    { isOpen := isOpen_univ
      contDiffOn := hw.contDiffOn
      jet := fun j => iteratedFDeriv ℝ j (liftCircle L w)
      agree := fun j _ x _ => congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j hj => (hw.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  have hPerW : Function.Periodic (liftCircle L w) L := liftCircle_periodic w
  have hPerDeriv (j : ℕ) : Function.Periodic (iteratedFDeriv ℝ j (liftCircle L w)) L := by
    intro x
    have hShift : (fun y => liftCircle L w (L + y)) = liftCircle L w :=
      funext fun y => by rw [add_comm]; exact hPerW y
    have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) x
    rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
    exact hEq
  have hBd (j : ℕ) (hj : j ≤ 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ j (liftCircle L w) x‖ ≤ M := by
    have hCont := hw.continuous_iteratedFDeriv (by exact_mod_cast hj)
    obtain ⟨M, hM⟩ := ((hPerDeriv j).isBounded_of_continuous hL.ne' hCont).exists_norm_le
    refine ⟨max 0 M, le_max_left _ _, fun x => (hM _ (mem_range_self x)).trans (le_max_right _ _)⟩
  choose M hM₀ hM using fun j : Fin 3 => hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ 2 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ 2
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ 2) (x : ℝ) : ‖iteratedFDeriv ℝ j (liftCircle L w) x‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ x
  let H : ℝ := max C (2 * M' 2)
  have hH₀ : 0 ≤ H := le_max_of_le_left hC
  have hNormJet2 : ∀ x y : ℝ,
      ‖J.jet 2 x - J.jet 2 y‖ =
        |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| := by
    intro x y
    have hEval1 : (J.jet 2 x - J.jet 2 y) (fun _ => 1) =
        iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y := by
      simp [J, iteratedDeriv]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m => ?_
      have hmEq : m = fun i : Fin 2 => m i • (1 : ℝ) := funext fun i => by simp
      have hMul : (J.jet 2 x - J.jet 2 y) m =
          (∏ i : Fin 2, m i) • (J.jet 2 x - J.jet 2 y) (fun _ => 1) := by
        conv_lhs => rw [hmEq]
        exact (J.jet 2 x - J.jet 2 y).map_smul_univ m (fun _ => 1)
      rw [hMul, hEval1, smul_eq_mul, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      simpa only [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left (le_refl (∏ i : Fin 2, |m i|))
          (abs_nonneg (iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y))
    · have h1 := (J.jet 2 x - J.jet 2 y).le_opNorm (fun _ => 1)
      simp only [norm_one, Finset.prod_const_one, mul_one, hEval1, Real.norm_eq_abs] at h1
      exact h1
  have hInc : ∀ x ∈ closure (univ : Set ℝ), ∀ y ∈ closure (univ : Set ℝ),
      x ≠ y → ‖J.jet 2 x - J.jet 2 y‖ ≤ H * dist x y ^ ν := by
    intro x _ y _ _
    rw [hNormJet2 x y]
    by_cases hd : dist x y ≤ 1
    · have h1 := hLip x y
      rw [← Real.dist_eq x y] at h1
      have hpow : dist x y ≤ dist x y ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁.le
      exact h1.trans (mul_le_mul (le_max_left _ _) hpow dist_nonneg hH₀)
    · have h1 : 1 ≤ dist x y ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀.le
      have hNx : |iteratedDeriv 2 (liftCircle L w) x| ≤ M' 2 := by
        have hm := hM' 2 le_rfl x
        have heq : ‖iteratedFDeriv ℝ 2 (liftCircle L w) x (fun _ => 1)‖ ≤
            ‖iteratedFDeriv ℝ 2 (liftCircle L w) x‖ * ∏ _i : Fin 2, ‖(1 : ℝ)‖ :=
          (iteratedFDeriv ℝ 2 (liftCircle L w) x).le_opNorm _
        simp only [norm_one, Finset.prod_const_one, mul_one] at heq
        change |iteratedFDeriv ℝ 2 (liftCircle L w) x (fun _ => 1)| ≤ M' 2
        exact (Real.norm_eq_abs _ ▸ heq).trans hm
      have hNy : |iteratedDeriv 2 (liftCircle L w) y| ≤ M' 2 := by
        have hm := hM' 2 le_rfl y
        have heq : ‖iteratedFDeriv ℝ 2 (liftCircle L w) y (fun _ => 1)‖ ≤
            ‖iteratedFDeriv ℝ 2 (liftCircle L w) y‖ * ∏ _i : Fin 2, ‖(1 : ℝ)‖ :=
          (iteratedFDeriv ℝ 2 (liftCircle L w) y).le_opNorm _
        simp only [norm_one, Finset.prod_const_one, mul_one] at heq
        change |iteratedFDeriv ℝ 2 (liftCircle L w) y (fun _ => 1)| ≤ M' 2
        exact (Real.norm_eq_abs _ ▸ heq).trans hm
      have htri : |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| ≤
          2 * M' 2 := by
        calc
          |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
              ≤ |iteratedDeriv 2 (liftCircle L w) x| + |iteratedDeriv 2 (liftCircle L w) y| :=
                abs_sub _ _
          _ ≤ M' 2 + M' 2 := add_le_add hNx hNy
          _ = 2 * M' 2 := by ring
      calc
        |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| ≤ 2 * M' 2 := htri
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist x y ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  let B : ℝ := (∑ j ∈ Finset.range 3, M' j) + H
  have hJ : HolderBudget J ν B := ⟨M', H, ⟨fun j _ => hM'₀ j, hH₀, fun j hj x _ =>
    hM' j hj x, hInc⟩, le_rfl⟩
  have hLittle : LittleTop J ν := by
    intro ε hε
    have h1ν : 0 < 1 - ν := sub_pos.mpr hν₁
    let δ : ℝ := (ε / (C + 1)) ^ (1 / (1 - ν))
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ, fun x _ y _ hdlt => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp [dist_self]; positivity
    rw [hNormJet2 x y]
    change |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| ≤
      ε * dist x y ^ ν
    have h1 := hLip x y
    rw [← Real.dist_eq x y] at h1
    have hdistpos : 0 < dist x y := dist_pos.mpr hxy
    have hPow : dist x y = dist x y ^ (1 - ν) * dist x y ^ ν := by
      rw [← Real.rpow_add hdistpos, sub_add_cancel, Real.rpow_one]
    have hRpow : dist x y ^ (1 - ν) ≤ δ ^ (1 - ν) :=
      Real.rpow_le_rpow dist_nonneg hdlt.le h1ν.le
    have hδeq : δ ^ (1 - ν) = ε / (C + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ν.ne', Real.rpow_one]
    calc
      |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
          ≤ C * dist x y := h1
      _ = (C * dist x y ^ (1 - ν)) * dist x y ^ ν := by nth_rw 1 [hPow]; ring
      _ ≤ (C * δ ^ (1 - ν)) * dist x y ^ ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow hC)
            (Real.rpow_nonneg dist_nonneg _)
      _ = (C * (ε / (C + 1))) * dist x y ^ ν := by rw [hδeq]
      _ ≤ ((C + 1) * (ε / (C + 1))) * dist x y ^ ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (Real.rpow_nonneg dist_nonneg _)
      _ = ε * dist x y ^ ν := by
          have hC1 : C + 1 ≠ 0 := by linarith
          field_simp [hC1]
  exact ⟨B, J, hJ, littleHolder_of_littleTop hν₀ hν₁ J hJ hLittle⟩

/-- Downgrade `HasClosedTubeHolder L g (k + 1) ν F` to `HasClosedTubeHolder L g k ν F`
for any `C^1` positive periodic profile `g`. -/
private lemma hasClosedTubeHolder_of_succ {L : ℝ} [Fact (0 < L)] (hL : 0 < L)
    {g : AddCircle L → ℝ}
    (hg : ContDiff ℝ (1 : ℕ) (liftCircle L g)) (hp : ∀ z : AddCircle L, 0 < g z)
    {k : ℕ} {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : PeriodicSpace L → F} (hu : HasClosedTubeHolder L g (k + 1) ν u) :
    HasClosedTubeHolder L g k ν u := by
  obtain ⟨J, hVal, M, H, hB⟩ := hu
  have hc0 : Continuous g := continuous_coinduced_dom.mpr hg.continuous
  have hOpen : IsOpen (liftedTube g) := isOpen_liftedTube hc0
  have hClEq : closure (liftedTube g) = liftedClosedTube g :=
    (liftedClosedTube_eq_closure hc0 hp).symm
  let gLift : ℝ → ℝ := liftCircle L g
  have hPerG : Function.Periodic gLift L := liftCircle_periodic g
  have hContG : Continuous gLift := hg.continuous
  obtain ⟨gMax0, hgMax0⟩ := (hPerG.isBounded_of_continuous hL.ne' hContG).exists_norm_le
  let gMax : ℝ := max 1 gMax0
  have hgMax : ∀ z : ℝ, gLift z ≤ gMax := fun z =>
    (le_abs_self (gLift z)).trans ((hgMax0 _ (mem_range_self z)).trans (le_max_right _ _))
  have hContC : Continuous (fun z : AddCircle L => g z) := hc0
  obtain ⟨zMin, _, hzMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hContC.continuousOn
  let gMin : ℝ := g zMin
  have hgMinPos : 0 < gMin := hp zMin
  have hgMin : ∀ z : ℝ, gMin ≤ gLift z := fun z => hzMin (Set.mem_univ (z : AddCircle L))
  have hPerD : Function.Periodic (deriv gLift) L := by
    intro z
    have hShift : (fun w => gLift (w + L)) = gLift := funext hPerG
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  obtain ⟨Lg0, hLg0⟩ :=
    (hPerD.isBounded_of_continuous hL.ne' (hg.continuous_deriv le_rfl)).exists_norm_le
  let Lg : ℝ := max 0 Lg0
  have hLg_nn : 0 ≤ Lg := le_max_left _ _
  have hLipG : ∀ z₁ z₂ : ℝ, |gLift z₁ - gLift z₂| ≤ Lg * |z₁ - z₂| := fun z₁ z₂ => by
    have hSlope : ∀ w ∈ (univ : Set ℝ), ‖deriv gLift w‖ ≤ Lg := fun w _ =>
      (hLg0 _ (mem_range_self w)).trans (le_max_right (0 : ℝ) Lg0)
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (hg.differentiable (by simp) w)) hSlope (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hSegMVT : ∀ {a b : Cartesian}, a ∈ liftedClosedTube g → b ∈ liftedClosedTube g →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • a + s • b ∈ liftedTube g) →
      ‖J.jet k b - J.jet k a‖ ≤ M (k + 1) * dist a b := by
    intro a b ha hb hSeg
    let γ : ℝ → SpatialJet Cartesian F k := fun s => J.jet k ((1 - s) • a + s • b)
    have hPathCl' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • a + s • b ∈ closure (liftedTube g) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa [hClEq] using ha
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · simpa [hClEq] using hb
        · exact subset_closure (hSeg s ⟨hs0, hs1⟩)
    have hContγ : ContinuousOn γ (Set.Icc 0 1) := by
      refine (J.continuous k (Nat.le_succ k)).comp ?_ (fun s hs => hPathCl' s hs)
      exact ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).continuousOn
    have hDerivγ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt γ
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) F
            (J.jet (k + 1) ((1 - s) • a + s • b))) (b - a)) s := by
      intro s hs
      have hMem := hSeg s hs
      have hJ := (hasFDerivWithinAt_jet J le_rfl hMem).hasFDerivAt (hOpen.mem_nhds hMem)
      have hLine : HasDerivAt (fun t : ℝ => (1 - t) • a + t • b) (b - a) s := by
        have h1 : HasDerivAt (fun t : ℝ => (1 - t) • a) ((-1 : ℝ) • a) s :=
          (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)).smul_const a
        have h2 : HasDerivAt (fun t : ℝ => t • b) ((1 : ℝ) • b) s :=
          (hasDerivAt_id s).smul_const b
        exact (h1.add h2).congr_deriv (by module)
      exact hJ.comp_hasDerivAt s hLine
    have hBoundγ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) F
            (J.jet (k + 1) ((1 - s) • a + s • b))) (b - a)‖ ≤ M (k + 1) * dist a b := by
      intro s hs
      have hMemCl := hPathCl' s (Set.Ioo_subset_Icc_self hs)
      have h1 : ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) F
            (J.jet (k + 1) ((1 - s) • a + s • b))) (b - a)‖ ≤
          ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) F
            (J.jet (k + 1) ((1 - s) • a + s • b))‖ * ‖b - a‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm b a, dist_comm b a] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hB.jet_le (k + 1) le_rfl _ hMemCl) dist_nonneg)
    have hTendLHS : Tendsto (fun ε : ℝ => ‖γ (1 - ε) - γ ε‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖γ 1 - γ 0‖) := by
      have h1 : Tendsto (fun ε : ℝ => γ (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (γ 1)) := by
        refine (hContγ.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp ?_
        have hLim1 : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hCA : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 0 :=
            continuousAt_const.sub continuousAt_id
          have hT : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
            hCA.tendsto
          rw [sub_zero] at hT
          exact hT.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hLim1, ?_⟩
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have h0 : Tendsto (fun ε : ℝ => γ ε) (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)) := by
        refine (hContγ.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact ⟨hε.1.le, hε.2.trans (by norm_num)⟩
      exact (h1.sub h0).norm
    have hBound_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖γ (1 - ε) - γ ε‖ ≤ M (k + 1) * dist a b := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hSub : Set.Icc ε (1 - ε) ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
        ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_le_of_lt hs.2 (by linarith [hε.1])⟩
      have hmv := (convex_Icc ε (1 - ε)).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hDerivγ s (hSub hs)).differentiableAt)
        (fun s hs => by
          rw [(hDerivγ s (hSub hs)).deriv]
          exact hBoundγ s (hSub hs))
        (Set.left_mem_Icc.mpr (by linarith [hε.2]))
        (Set.right_mem_Icc.mpr (by linarith [hε.2]))
      have hDist : ‖(1 - ε) - ε‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hε.2])]
        linarith [hε.1]
      have hMnn := hB.M_nonneg (k + 1) le_rfl
      calc
        ‖γ (1 - ε) - γ ε‖ ≤ (M (k + 1) * dist a b) * ‖(1 - ε) - ε‖ := hmv
        _ ≤ (M (k + 1) * dist a b) * 1 :=
            mul_le_mul_of_nonneg_left hDist (mul_nonneg hMnn dist_nonneg)
        _ = M (k + 1) * dist a b := mul_one _
    have hγ1 : γ 1 = J.jet k b := by simp [γ]
    have hγ0 : γ 0 = J.jet k a := by simp [γ]
    rw [hγ1, hγ0] at hTendLHS
    exact le_of_tendsto hTendLHS hBound_ev
  let δ₀ : ℝ := min 1 (gMin / (2 * (Lg + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  let Cseg : ℝ := M (k + 1) * (2 * ((Lg + 1) * gMax / gMin) + 1)
  have hCseg_nn : 0 ≤ Cseg := by
    have := hB.M_nonneg (k + 1) le_rfl
    positivity
  let H' : ℝ := max Cseg (2 * M k * δ₀ ^ (-ν))
  have hH'_nn : 0 ≤ H' := le_max_of_le_left hCseg_nn
  refine ⟨closedPatchJetsOfLe J (Nat.le_succ k), fun _ hx => hVal hx, fun j => M j, H',
    ⟨fun j hj => hB.M_nonneg j (hj.trans (Nat.le_succ k)), hH'_nn,
      fun j hj x hx => hB.jet_le j (hj.trans (Nat.le_succ k)) x hx, ?_⟩⟩
  intro x hx y hy hxy
  rw [hClEq] at hx hy
  change ‖J.jet k x - J.jet k y‖ ≤ H' * dist x y ^ ν
  have hxNormLe : ‖(periodicProjection L x).1‖ ≤ g (x 2 : AddCircle L) := by
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos] at hx
    rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact hx
  have hyNormLe : ‖(periodicProjection L y).1‖ ≤ g (y 2 : AddCircle L) := by
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos] at hy
    rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact hy
  by_cases hd : δ₀ ≤ dist x y
  · have hMk : 0 ≤ M k := hB.M_nonneg k (Nat.le_succ k)
    have h1 : 1 ≤ (dist x y / δ₀) ^ ν :=
      Real.one_le_rpow ((one_le_div hδ₀_pos).mpr hd) hν₀
    have hpow : 1 ≤ δ₀ ^ (-ν) * dist x y ^ ν := by
      calc
        1 ≤ (dist x y / δ₀) ^ ν := h1
        _ = (dist x y * δ₀⁻¹) ^ ν := by rw [div_eq_mul_inv]
        _ = dist x y ^ ν * (δ₀⁻¹) ^ ν := Real.mul_rpow dist_nonneg (inv_nonneg.mpr hδ₀_pos.le)
        _ = δ₀ ^ (-ν) * dist x y ^ ν := by rw [Real.rpow_neg hδ₀_pos.le, Real.inv_rpow hδ₀_pos.le]; ring
    have hNorm : ‖J.jet k x - J.jet k y‖ ≤ 2 * M k := by
      have hNx := hB.jet_le k (Nat.le_succ k) x (hClEq ▸ hx)
      have hNy := hB.jet_le k (Nat.le_succ k) y (hClEq ▸ hy)
      exact (norm_sub_le _ _).trans (by linarith)
    calc
      ‖J.jet k x - J.jet k y‖ ≤ (2 * M k) * 1 := by linarith
      _ ≤ (2 * M k) * (δ₀ ^ (-ν) * dist x y ^ ν) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * M k * δ₀ ^ (-ν)) * dist x y ^ ν := by ring
      _ ≤ H' * dist x y ^ ν :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  · have hdlt : dist x y < δ₀ := not_le.mp hd
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have hd1 : dist x y ≤ 1 := (hdlt.trans_le (min_le_left _ _)).le
    let t : ℝ := (Lg + 1) * dist x y / gMin
    have ht_pos : 0 < t := by positivity
    have ht_half : t ≤ 1 / 2 := by
      have hlt2 := hdlt.trans_le (min_le_right _ _)
      dsimp [t]
      rw [div_le_iff₀ hgMinPos]
      have : (Lg + 1) * dist x y < (Lg + 1) * (gMin / (2 * (Lg + 1))) :=
        mul_lt_mul_of_pos_left hlt2 (by positivity)
      have hEq : (Lg + 1) * (gMin / (2 * (Lg + 1))) = 1 / 2 * gMin := by
        have hL1 : Lg + 1 ≠ 0 := by positivity
        field_simp [hL1]
      linarith
    let x' : Cartesian := !₂[(1 - t) * x 0, (1 - t) * x 1, x 2]
    let y' : Cartesian := !₂[(1 - t) * y 0, (1 - t) * y 1, y 2]
    have hx'Cl : x' ∈ liftedClosedTube g := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos]
      have hx'n : ‖(periodicProjection L x').1‖ = (1 - t) * ‖(periodicProjection L x).1‖ := by
        have hNon : 0 ≤ 1 - t := by linarith
        rw [← Real.norm_of_nonneg hNon, ← norm_smul]
        congr 1; ext i; fin_cases i <;> simp [periodicProjection, x', PiLp.smul_apply, smul_eq_mul]
      have hSqX' : (x' 0) ^ 2 + (x' 1) ^ 2 = ‖(periodicProjection L x').1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      rw [hSqX']
      change ‖(periodicProjection L x').1‖ ^ 2 ≤ g (x' 2 : AddCircle L) ^ 2
      rw [hx'n, sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (hp _).le]
      calc
        (1 - t) * ‖(periodicProjection L x).1‖ ≤ 1 * g (x 2 : AddCircle L) :=
            mul_le_mul (by linarith) hxNormLe (norm_nonneg _) zero_le_one
        _ = g (x' 2 : AddCircle L) := by simp [x']
    have hy'Cl : y' ∈ liftedClosedTube g := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos]
      have hy'n : ‖(periodicProjection L y').1‖ = (1 - t) * ‖(periodicProjection L y).1‖ := by
        have hNon : 0 ≤ 1 - t := by linarith
        rw [← Real.norm_of_nonneg hNon, ← norm_smul]
        congr 1; ext i; fin_cases i <;> simp [periodicProjection, y', PiLp.smul_apply, smul_eq_mul]
      have hSqY' : (y' 0) ^ 2 + (y' 1) ^ 2 = ‖(periodicProjection L y').1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      rw [hSqY']
      change ‖(periodicProjection L y').1‖ ^ 2 ≤ g (y' 2 : AddCircle L) ^ 2
      rw [hy'n, sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (hp _).le]
      calc
        (1 - t) * ‖(periodicProjection L y).1‖ ≤ 1 * g (y 2 : AddCircle L) :=
            mul_le_mul (by linarith) hyNormLe (norm_nonneg _) zero_le_one
        _ = g (y' 2 : AddCircle L) := by simp [y']
    have hSeg1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • x + s • x' ∈ liftedTube g := by
      intro s hs
      have hz2 : ((1 - s) • x + s • x') 2 = x 2 := by
        simp [x', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, sub_neg, hz2]
      have hx01 : ((1 - s) • x + s • x') 0 = (1 - s * t) * x 0 ∧
          ((1 - s) • x + s • x') 1 = (1 - s * t) * x 1 := by
        constructor <;> (simp [x', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hx01.1, hx01.2, mul_pow, mul_pow, ← mul_add]
      have hxSq : x 0 ^ 2 + x 1 ^ 2 ≤ (liftCircle L g (x 2)) ^ 2 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hxNormLe
        exact hxNormLe
      have hst0 : 0 < s * t := mul_pos hs.1 ht_pos
      have hst1 : s * t ≤ 1 / 2 := (mul_le_mul hs.2.le ht_half ht_pos.le zero_le_one).trans (by norm_num)
      have hFactor : (1 - s * t) ^ 2 < 1 := by nlinarith
      calc
        (1 - s * t) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
            ≤ (1 - s * t) ^ 2 * (liftCircle L g (x 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hxSq (sq_nonneg _)
        _ < 1 * (liftCircle L g (x 2)) ^ 2 :=
              mul_lt_mul_of_pos_right hFactor (sq_pos_of_pos (hp (x 2 : AddCircle L)))
        _ = (liftCircle L g (x 2)) ^ 2 := one_mul _
    have hSeg3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • y' + s • y ∈ liftedTube g := by
      intro s hs
      have hz2 : ((1 - s) • y' + s • y) 2 = y 2 := by
        simp [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, sub_neg, hz2]
      have hy01 : ((1 - s) • y' + s • y) 0 = (1 - (1 - s) * t) * y 0 ∧
          ((1 - s) • y' + s • y) 1 = (1 - (1 - s) * t) * y 1 := by
        constructor <;> (simp [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hy01.1, hy01.2, mul_pow, mul_pow, ← mul_add]
      have hySq : y 0 ^ 2 + y 1 ^ 2 ≤ (liftCircle L g (y 2)) ^ 2 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hyNormLe
        exact hyNormLe
      have hst0 : 0 < (1 - s) * t := mul_pos (sub_pos.mpr hs.2) ht_pos
      have hst1 : (1 - s) * t ≤ 1 / 2 :=
        (mul_le_mul (by linarith [hs.1]) ht_half ht_pos.le zero_le_one).trans (by norm_num)
      have hFactor : (1 - (1 - s) * t) ^ 2 < 1 := by nlinarith
      calc
        (1 - (1 - s) * t) ^ 2 * (y 0 ^ 2 + y 1 ^ 2)
            ≤ (1 - (1 - s) * t) ^ 2 * (liftCircle L g (y 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hySq (sq_nonneg _)
        _ < 1 * (liftCircle L g (y 2)) ^ 2 :=
              mul_lt_mul_of_pos_right hFactor (sq_pos_of_pos (hp (y 2 : AddCircle L)))
        _ = (liftCircle L g (y 2)) ^ 2 := one_mul _
    have hSeg2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • x' + s • y' ∈ liftedTube g := by
      intro s hs
      let z := (1 - s) • x' + s • y'
      have hSqZ : z 0 ^ 2 + z 1 ^ 2 = ‖(periodicProjection L z).1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      rw [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, sub_neg, hSqZ]
      change ‖(periodicProjection L z).1‖ ^ 2 < g (z 2 : AddCircle L) ^ 2
      rw [sq_lt_sq₀ (norm_nonneg _) (hp (z 2 : AddCircle L)).le]
      have hTrans : (periodicProjection L z).1 =
          (1 - t) • ((1 - s) • (periodicProjection L x).1 + s • (periodicProjection L y).1) := by
        ext i; fin_cases i <;>
          (simp [z, x', y', periodicProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hNormZ : ‖(periodicProjection L z).1‖ ≤
          (1 - t) * ((1 - s) * gLift (x 2) + s * gLift (y 2)) := by
        rw [hTrans, norm_smul, Real.norm_of_nonneg (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc
          ‖(1 - s) • (periodicProjection L x).1 + s • (periodicProjection L y).1‖
              ≤ ‖(1 - s) • (periodicProjection L x).1‖ + ‖s • (periodicProjection L y).1‖ :=
                norm_add_le _ _
          _ = (1 - s) * ‖(periodicProjection L x).1‖ + s * ‖(periodicProjection L y).1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
                Real.norm_of_nonneg hs.1.le]
          _ ≤ (1 - s) * gLift (x 2) + s * gLift (y 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hxNormLe (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hyNormLe hs.1.le)
      have hz2 : z 2 = (1 - s) * x 2 + s * y 2 := by
        simp [z, x', y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hDifXY : |x 2 - y 2| ≤ dist x y := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
        exact PiLp.norm_apply_le (x - y) (2 : Fin 3)
      have hDifX : |x 2 - z 2| ≤ dist x y := by
        rw [hz2, show x 2 - ((1 - s) * x 2 + s * y 2) = s * (x 2 - y 2) by ring, abs_mul,
          abs_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans hDifXY
      have hDifY : |y 2 - z 2| ≤ dist x y := by
        rw [hz2, show y 2 - ((1 - s) * x 2 + s * y 2) = (1 - s) * (y 2 - x 2) by ring, abs_mul,
          abs_of_nonneg (by linarith [hs.2]), abs_sub_comm]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans hDifXY
      have hGx : gLift (x 2) ≤ gLift (z 2) + Lg * dist x y := by
        have h1 := (le_abs_self (gLift (x 2) - gLift (z 2))).trans (hLipG (x 2) (z 2))
        linarith [mul_le_mul_of_nonneg_left hDifX hLg_nn]
      have hGy : gLift (y 2) ≤ gLift (z 2) + Lg * dist x y := by
        have h1 := (le_abs_self (gLift (y 2) - gLift (z 2))).trans (hLipG (y 2) (z 2))
        linarith [mul_le_mul_of_nonneg_left hDifY hLg_nn]
      have hConvG : (1 - s) * gLift (x 2) + s * gLift (y 2) ≤ gLift (z 2) + Lg * dist x y := by
        calc
          (1 - s) * gLift (x 2) + s * gLift (y 2)
              ≤ (1 - s) * (gLift (z 2) + Lg * dist x y) + s * (gLift (z 2) + Lg * dist x y) :=
                add_le_add (mul_le_mul_of_nonneg_left hGx (by linarith [hs.2]))
                  (mul_le_mul_of_nonneg_left hGy hs.1.le)
          _ = gLift (z 2) + Lg * dist x y := by ring
      have hTg : t * gLift (z 2) ≥ (Lg + 1) * dist x y := by
        have hge : t * gMin = (Lg + 1) * dist x y := by
          dsimp [t]; field_simp [hgMinPos.ne']
        nlinarith [hgMin (z 2)]
      calc
        ‖(periodicProjection L z).1‖
            ≤ (1 - t) * (gLift (z 2) + Lg * dist x y) :=
              hNormZ.trans (mul_le_mul_of_nonneg_left hConvG (by linarith))
        _ = gLift (z 2) + (1 - t) * (Lg * dist x y) - t * gLift (z 2) := by ring
        _ ≤ gLift (z 2) + 1 * (Lg * dist x y) - (Lg + 1) * dist x y := by
              have : (1 - t) * (Lg * dist x y) ≤ 1 * (Lg * dist x y) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hLg_nn dist_nonneg)
              linarith
        _ = gLift (z 2) - dist x y := by ring
        _ < gLift (z 2) := by linarith
    have hDist1 : dist x x' ≤ ((Lg + 1) * gMax / gMin) * dist x y := by
      rw [dist_eq_norm]
      have hDiff : x - x' = !₂[t * x 0, t * x 1, 0] := by
        ext i; fin_cases i <;> simp [x'] <;> ring
      have hxNorm : ‖!₂[t * x 0, t * x 1, 0]‖ = t * ‖(periodicProjection L x).1‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht_pos.le (norm_nonneg _)),
          mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_two]
        simp [periodicProjection]
        ring
      rw [hDiff, hxNorm]
      have hxLe : ‖(periodicProjection L x).1‖ ≤ gMax := hxNormLe.trans (hgMax (x 2))
      calc
        t * ‖(periodicProjection L x).1‖ ≤ t * gMax := mul_le_mul_of_nonneg_left hxLe ht_pos.le
        _ = ((Lg + 1) * gMax / gMin) * dist x y := by dsimp [t]; ring
    have hDist3 : dist y' y ≤ ((Lg + 1) * gMax / gMin) * dist x y := by
      rw [dist_comm, dist_eq_norm]
      have hDiff : y - y' = !₂[t * y 0, t * y 1, 0] := by
        ext i; fin_cases i <;> simp [y'] <;> ring
      have hyNorm : ‖!₂[t * y 0, t * y 1, 0]‖ = t * ‖(periodicProjection L y).1‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht_pos.le (norm_nonneg _)),
          mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_two]
        simp [periodicProjection]
        ring
      rw [hDiff, hyNorm]
      have hyLe : ‖(periodicProjection L y).1‖ ≤ gMax := hyNormLe.trans (hgMax (y 2))
      calc
        t * ‖(periodicProjection L y).1‖ ≤ t * gMax := mul_le_mul_of_nonneg_left hyLe ht_pos.le
        _ = ((Lg + 1) * gMax / gMin) * dist x y := by dsimp [t]; ring
    have hDist2 : dist x' y' ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [x', y', PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      have h0 : ((1 - t) * x 0 - (1 - t) * y 0) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        rw [show (1 - t) * x 0 - (1 - t) * y 0 = (1 - t) * (x 0 - y 0) by ring, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      have h1 : ((1 - t) * x 1 - (1 - t) * y 1) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
        rw [show (1 - t) * x 1 - (1 - t) * y 1 = (1 - t) * (x 1 - y 1) by ring, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      change ((1 - t) * x 0 - (1 - t) * y 0) ^ 2 + ((1 - t) * x 1 - (1 - t) * y 1) ^ 2 + (x 2 - y 2) ^ 2 ≤
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2
      linarith
    have hJ1 : ‖J.jet k x' - J.jet k x‖ ≤ M (k + 1) * dist x x' := hSegMVT hx hx'Cl hSeg1
    have hJ2 : ‖J.jet k y' - J.jet k x'‖ ≤ M (k + 1) * dist x' y' := hSegMVT hx'Cl hy'Cl hSeg2
    have hJ3 : ‖J.jet k y - J.jet k y'‖ ≤ M (k + 1) * dist y' y := hSegMVT hy'Cl hy hSeg3
    have hTri : ‖J.jet k x - J.jet k y‖ ≤
        ‖J.jet k x' - J.jet k x‖ + ‖J.jet k y' - J.jet k x'‖ + ‖J.jet k y - J.jet k y'‖ := by
      have hEq : J.jet k x - J.jet k y =
          -(J.jet k x' - J.jet k x) - (J.jet k y' - J.jet k x') - (J.jet k y - J.jet k y') := by
        abel
      rw [hEq]
      calc
        ‖-(J.jet k x' - J.jet k x) - (J.jet k y' - J.jet k x') - (J.jet k y - J.jet k y')‖
            ≤ ‖-(J.jet k x' - J.jet k x) - (J.jet k y' - J.jet k x')‖ +
                ‖J.jet k y - J.jet k y'‖ := norm_sub_le _ _
        _ ≤ (‖-(J.jet k x' - J.jet k x)‖ + ‖J.jet k y' - J.jet k x'‖) +
                ‖J.jet k y - J.jet k y'‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖J.jet k x' - J.jet k x‖ + ‖J.jet k y' - J.jet k x'‖ + ‖J.jet k y - J.jet k y'‖ := by
              rw [norm_neg]
    have hpow : dist x y ≤ dist x y ^ ν := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hν₁
    calc
      ‖J.jet k x - J.jet k y‖
          ≤ M (k + 1) * dist x x' + M (k + 1) * dist x' y' + M (k + 1) * dist y' y := by
            linarith [hTri, hJ1, hJ2, hJ3]
      _ ≤ M (k + 1) * (((Lg + 1) * gMax / gMin) * dist x y) + M (k + 1) * dist x y +
            M (k + 1) * (((Lg + 1) * gMax / gMin) * dist x y) := by
            have hMnn := hB.M_nonneg (k + 1) le_rfl
            exact add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hDist1 hMnn)
              (mul_le_mul_of_nonneg_left hDist2 hMnn))
              (mul_le_mul_of_nonneg_left hDist3 hMnn)
      _ = Cseg * dist x y := by dsimp [Cseg]; ring
      _ ≤ H' * dist x y ^ ν := mul_le_mul (le_max_left _ _) hpow dist_nonneg hH'_nn

/-- Any `C^{k+1}` function on `Cartesian` that is `L`-periodic in `x 2` satisfies
`HasWallHolder L g k ν`. -/
private lemma hasWallHolder_of_periodic_contDiffSucc
    {L : ℝ} (hL : 0 < L) {g : AddCircle L → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g))
    {k : ℕ} {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {b : PeriodicSpace L → Cartesian}
    (hb : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (liftField L b)) :
    HasWallHolder L g k ν b := by
  let f : ℝ × ℝ → Cartesian := wallPullback L g b
  have hParamCD : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : ℝ × ℝ => AppC.Prop01GraphBoundary.wallParam (liftCircle L g) p.1 p.2) := by
    have hPi : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞)
        (fun p : ℝ × ℝ => ![liftCircle L g p.2 * Real.cos p.1,
          liftCircle L g p.2 * Real.sin p.1, p.2]) := by
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact ((hg.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((Real.contDiff_cos.comp contDiff_fst).of_le le_top)
      · exact ((hg.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((Real.contDiff_sin.comp contDiff_fst).of_le le_top)
      · exact contDiff_snd.of_le le_top
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.contDiff.of_le
      le_top).comp hPi
  have hfCD : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f := hb.comp hParamCD
  have hPerShift : ∀ (m n : ℤ) (p : ℝ × ℝ),
      f (p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L)) = f p := by
    intro m n p
    have hCos : Real.cos (p.1 + (m : ℝ) * (2 * Real.pi)) = Real.cos p.1 := by
      simpa [mul_comm] using Real.cos_periodic.int_mul m p.1
    have hSin : Real.sin (p.1 + (m : ℝ) * (2 * Real.pi)) = Real.sin p.1 := by
      simpa [mul_comm] using Real.sin_periodic.int_mul m p.1
    have hG : liftCircle L g (p.2 + (n : ℝ) * L) = liftCircle L g p.2 := by
      change g ((p.2 : AddCircle L) + (((n : ℝ) * L : ℝ) : AddCircle L)) = g (p.2 : AddCircle L)
      exact congrArg g (QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩))
    have hPrj : periodicProjection L
          (AppC.Prop01GraphBoundary.wallParam (liftCircle L g)
            (p.1 + (m : ℝ) * (2 * Real.pi)) (p.2 + (n : ℝ) * L)) =
        periodicProjection L (AppC.Prop01GraphBoundary.wallParam (liftCircle L g) p.1 p.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;>
          simp [AppC.Prop01GraphBoundary.wallParam, periodicProjection, hCos, hSin, hG]
      · change ((p.2 + (n : ℝ) * L : ℝ) : AddCircle L) = (p.2 : AddCircle L)
        exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
    exact congrArg b hPrj
  have hPerDeriv : ∀ (j : ℕ) (m n : ℤ) (p : ℝ × ℝ),
      iteratedFDeriv ℝ j f (p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L)) =
        iteratedFDeriv ℝ j f p := by
    intro j m n p
    have hShift : (fun q : ℝ × ℝ => f (((m : ℝ) * (2 * Real.pi), (n : ℝ) * L) + q)) = f :=
      funext fun q => by rw [add_comm]; exact hPerShift m n q
    have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) p
    rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
    exact hEq
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) L
  have hKCompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKNonempty : K.Nonempty := ⟨(0, 0), ⟨le_rfl, h2pi.le⟩, ⟨le_rfl, hL.le⟩⟩
  have hShiftInK : ∀ p : ℝ × ℝ, ∃ m n : ℤ, p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L) ∈ K := by
    intro p
    let m : ℤ := -⌊p.1 / (2 * Real.pi)⌋
    let n : ℤ := -⌊p.2 / L⌋
    have hm0 : 0 ≤ p.1 + (m : ℝ) * (2 * Real.pi) := by
      have h1 : 0 ≤ p.1 / (2 * Real.pi) - (⌊p.1 / (2 * Real.pi)⌋ : ℝ) :=
        sub_nonneg.mpr (Int.floor_le _)
      have h2 := mul_nonneg h1 h2pi.le
      dsimp [m]; push_cast
      nlinarith [div_mul_cancel₀ p.1 h2pi.ne']
    have hm1 : p.1 + (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
      have h1 : p.1 / (2 * Real.pi) - (⌊p.1 / (2 * Real.pi)⌋ : ℝ) ≤ 1 := by
        linarith [Int.lt_floor_add_one (p.1 / (2 * Real.pi))]
      have h2 := mul_le_mul_of_nonneg_right h1 h2pi.le
      dsimp [m]; push_cast
      nlinarith [div_mul_cancel₀ p.1 h2pi.ne']
    have hn0 : 0 ≤ p.2 + (n : ℝ) * L := by
      have h1 : 0 ≤ p.2 / L - (⌊p.2 / L⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have h2 := mul_nonneg h1 hL.le
      dsimp [n]; push_cast
      nlinarith [div_mul_cancel₀ p.2 hL.ne']
    have hn1 : p.2 + (n : ℝ) * L ≤ L := by
      have h1 : p.2 / L - (⌊p.2 / L⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (p.2 / L)]
      have h2 := mul_le_mul_of_nonneg_right h1 hL.le
      dsimp [n]; push_cast
      nlinarith [div_mul_cancel₀ p.2 hL.ne']
    exact ⟨m, n, ⟨hm0, hm1⟩, ⟨hn0, hn1⟩⟩
  have hBd : ∀ (j : ℕ), j ≤ k + 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j f p‖ ≤ M := by
    intro j hj
    have hContJ : Continuous (iteratedFDeriv ℝ j f) :=
      hfCD.continuous_iteratedFDeriv (by exact_mod_cast hj)
    obtain ⟨pMax, _, hpMax⟩ := hKCompact.exists_isMaxOn hKNonempty hContJ.norm.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j f pMax‖, le_max_left _ _, fun p => ?_⟩
    obtain ⟨m, n, hpn⟩ := hShiftInK p
    rw [← hPerDeriv j m n p]
    exact (hpMax hpn).trans (le_max_right _ _)
  choose M hM₀ hM using fun j : Fin (k + 2) => hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ k + 1 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ k + 1
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ k + 1) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ j f p‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ p
  let J : ClosedPatchJets (Set.univ : Set (ℝ × ℝ)) f k :=
    { isOpen := isOpen_univ
      contDiffOn := (hfCD.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j f
      agree := fun j _ x _ => by rw [iteratedFDerivWithin_of_isOpen j isOpen_univ (mem_univ x)]
      continuous := fun j hj =>
        (hfCD.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k))).continuousOn }
  let H : ℝ := max (M' (k + 1)) (2 * M' k)
  have hH₀ : 0 ≤ H := le_max_of_le_left (hM'₀ (k + 1))
  have hInc : ∀ x ∈ closure (univ : Set (ℝ × ℝ)), ∀ y ∈ closure (univ : Set (ℝ × ℝ)),
      x ≠ y → ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ ν := by
    intro x _ y _ _
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ H * dist x y ^ ν
    by_cases hd : dist x y ≤ 1
    · have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
        hfCD.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hSlope : ∀ z ∈ (univ : Set (ℝ × ℝ)),
          ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ M' (k + 1) := fun z _ => by
        have hEq := congrArg (fun g => ‖g z‖) (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := k))
        have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ = ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
          simpa [Function.comp_apply, LinearIsometryEquiv.norm_map] using hEq.symm
        rw [hNorm]
        exact hM' (k + 1) le_rfl z
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hDiffK z) hSlope (mem_univ y) (mem_univ x)
      rw [← dist_eq_norm x y] at hmv
      have hpow : dist x y ≤ dist x y ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      exact hmv.trans (mul_le_mul (le_max_left _ _) hpow dist_nonneg hH₀)
    · have h1 : 1 ≤ dist x y ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have h2 := (norm_sub_le _ _).trans (add_le_add (hM' k (Nat.le_succ k) x)
        (hM' k (Nat.le_succ k) y))
      calc
        ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ 2 * M' k := by linarith
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist x y ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  exact ⟨J, M', H, fun j _ => hM'₀ j, hH₀, fun j hj x _ => hM' j (Nat.le_succ_of_le hj) x, hInc⟩

/-- For any smooth positive `g : LittleHolder L 3 ν`, `stokesGraphVelocityHolder ... g`
belongs to `littleHolderSubmodule2 L ν`. -/
private theorem smooth_stokesGraphVelocityHolder_mem_littleHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {g : LittleHolder L 3 ν}
    (hgSmooth : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g.val))
    (hgPos : ∀ z : AddCircle L, 0 < g z) :
    stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ g ∈
      (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) := by
  have hL : 0 < L := Fact.out
  have hc0 : Continuous g.val := continuous_coinduced_dom.mpr hgSmooth.continuous
  let capW : PeriodicSpace L → Cartesian := capillarySmoothField L γ g.val
  have hCapCD : ContDiff ℝ (⊤ : ℕ∞) (liftField L capW) :=
    contDiff_capillarySmoothField g.val hgSmooth hgPos
  have hCapO2 : VelocityO2EquivariantOn (surface g.val) capW :=
    velocityO2EquivariantOn_capillarySmoothField g.val
  let g₄ : HolderProfile L 4 ν :=
    HolderProfile.ofContDiffSucc hL hν₀.le hν₁.le (hgSmooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hzV1 : HasClosedTubeHolder L g₄ 1 ν (0 : Velocity L) :=
    hasClosedTubeHolder_of_periodic_contDiffSucc hL hc0 hgPos hν₀.le hν₁.le
      (contDiff_const : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (liftField L (0 : Velocity L)))
  have hzP1 : HasClosedTubeHolder L g₄ 2 ν (0 : Pressure L) :=
    hasClosedTubeHolder_of_periodic_contDiffSucc hL hc0 hgPos hν₀.le hν₁.le
      (contDiff_const : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) (liftField L (0 : Pressure L)))
  have hzW1 : HasWallHolder L g₄ 2 ν capW :=
    hasWallHolder_of_periodic_contDiffSucc hL hgSmooth hν₀.le hν₁.le
      (hCapCD.of_le (WithTop.coe_le_coe.mpr le_top))
  have hzVO2 : VelocityO2EquivariantOn (closure (tube g.val)) (0 : Velocity L) := by
    intro _ _; refine ⟨fun θ => ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [rotateCartesian])
  have hzPO2 : ScalarO2InvariantOn (closure (tube g.val)) (0 : Pressure L) := by
    intro _ _; exact ⟨fun _ => rfl, rfl⟩
  obtain ⟨_, U1, P1, Λ1, _, hMain1, _, _⟩ := hL2 L η hη 1 ν hν₀ hν₁ g₄ hgPos
  let u₂ : Velocity L := U1 (0 : Velocity L) (0 : Pressure L) capW 0
  let p₂ : Pressure L := P1 (0 : Velocity L) (0 : Pressure L) capW 0
  let Λ₂ : ℝ := Λ1 (0 : Velocity L) (0 : Pressure L) capW 0
  obtain ⟨hu₂, hp₂, hAug2, _, _⟩ :=
    hMain1 (0 : Velocity L) (0 : Pressure L) capW 0 hzV1 hzVO2 hzP1 hzPO2 hzW1 hCapO2
  let s := stokesSolutionHolder hL2 hη hν₀ hν₁ γ g
  have hsEq : stokesOp L η ν hν₀.le hν₁.le g hgPos s =
      capillaryLoad L γ ν hν₀.le hν₁.le g hgPos := by
    classical
    dsimp [s, stokesSolutionHolder]
    rw [dite_eq_left hgPos]
    exact (stokesOpEquiv hL2 hη hν₀ hν₁ g hgPos).apply_symm_apply _
  let u₁ : Velocity L := pushPeriodicField L g.val g.val.property.1 hgPos s.1.1
  let p₁ : Pressure L := pushPeriodicField L g.val g.val.property.1 hgPos s.2.1.1
  obtain ⟨hu₁H, hp₁H, hCS₁⟩ := classicalStokes_with_closedTubeHolder hν₀.le hν₁.le hgPos s hsEq
  have hAugRaw := isAugmentedStokesSolution_of_stokesOp (L := L) (η := η) hν₀.le hν₁.le g hgPos s
  have hAug1 : IsAugmentedStokesSolution η g.val (0 : Velocity L) (0 : Pressure L) capW 0 u₁ p₁ 0 := by
    refine ⟨hCS₁.velocityInterior, hCS₁.velocityClosure, hCS₁.pressureInterior, hCS₁.pressureClosure,
      hAugRaw.velocityEquivariant, hAugRaw.pressureInvariant, ?_, hCS₁.incompressible, ?_,
      hCS₁.axialNormalization⟩
    · intro x hx
      dsimp [u₁, p₁]
      change (-η) • InnerProductSpace.laplacianWithin
          (liftField L (pushPeriodicField L g.val g.val.property.1 hgPos s.1.1)) (liftedTube g.val) x +
          gradientWithin
            (liftField L (pushPeriodicField L g.val g.val.property.1 hgPos s.2.1.1)) (liftedTube g.val) x =
        0 + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      rw [zero_smul, add_zero]
      exact hCS₁.momentum x hx
    · intro x hx
      dsimp [u₁, p₁]
      rw [hCS₁.traction x hx, liftField_capillarySmoothField]
  have hg₁ : ContDiff ℝ (1 : ℕ) (liftCircle L g.val) :=
    hgSmooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu₂_2 : HasClosedTubeHolder L g.val 2 ν u₂ :=
    hasClosedTubeHolder_of_succ hL hg₁ hgPos hν₀.le hν₁.le hu₂
  have hp₂_1 : HasClosedTubeHolder L g.val 1 ν p₂ :=
    hasClosedTubeHolder_of_succ hL hg₁ hgPos hν₀.le hν₁.le hp₂
  have hzV0 : HasClosedTubeHolder L g.val 0 ν (0 : Velocity L) :=
    hasClosedTubeHolder_of_periodic_contDiffSucc hL hc0 hgPos hν₀.le hν₁.le
      (contDiff_const : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) (liftField L (0 : Velocity L)))
  have hzP0 : HasClosedTubeHolder L g.val 1 ν (0 : Pressure L) :=
    hasClosedTubeHolder_of_periodic_contDiffSucc hL hc0 hgPos hν₀.le hν₁.le
      (contDiff_const : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (liftField L (0 : Pressure L)))
  have hzW0 : HasWallHolder L g.val 1 ν capW :=
    hasWallHolder_of_periodic_contDiffSucc hL hgSmooth hν₀.le hν₁.le
      (hCapCD.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨_, U0, P0, Λ0, _, hMain0, _, _⟩ := hL2 L η hη 0 ν hν₀ hν₁ g.val hgPos
  obtain ⟨_, _, _, _, hUniq0⟩ :=
    hMain0 (0 : Velocity L) (0 : Pressure L) capW 0 hzV0 hzVO2 hzP0 hzPO2 hzW0 hCapO2
  obtain ⟨⟨hU1, _⟩, _⟩ := hUniq0 u₁ p₁ 0 hu₁H hp₁H hAug1
  obtain ⟨⟨hU2, _⟩, _⟩ := hUniq0 u₂ p₂ Λ₂ hu₂_2 hp₂_1 hAug2
  have huEqWall : ∀ z : ℝ, liftField L u₁ (cylWallPt (liftCircle L g.val z) z) =
      liftField L u₂ (cylWallPt (liftCircle L g.val z) z) := by
    intro z
    have hzCl : cylWallPt (liftCircle L g.val z) z ∈ liftedClosedTube g.val := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hgPos, tubeDefiningFunction, sub_nonpos]
      simp [cylWallPt]
    exact (hU1 hzCl).trans (hU2 hzCl).symm
  let w := stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ g
  have hwEq : ∀ z : ℝ, liftCircle L w z =
      (liftField L u₂ (cylWallPt (liftCircle L g.val z) z)) 0 -
        deriv (liftCircle L g.val) z *
          (liftField L u₂ (cylWallPt (liftCircle L g.val z) z)) 2 := by
    intro z
    dsimp [w, stokesGraphVelocityHolder]
    have hKin := liftCircle_kinematicMap hν₀.le hν₁.le g hgPos s z
    change liftCircle L (kinematicMap L hν₀.le hν₁.le g s) z = _
    rw [hKin, kinematicVelocity_eq (fun q => g q) u₁ (hgPos _)]
    have hEqZ := huEqWall z
    have hE0 : liftField L u₁ (cylWallPt (liftCircle L g.val z) z) 0 =
        liftField L u₂ (cylWallPt (liftCircle L g.val z) z) 0 := congrArg (fun v => v 0) hEqZ
    have hE2 : liftField L u₁ (cylWallPt (liftCircle L g.val z) z) 2 =
        liftField L u₂ (cylWallPt (liftCircle L g.val z) z) 2 := congrArg (fun v => v 2) hEqZ
    change liftField L u₁ (cylWallPt (liftCircle L g.val z) z) 0 -
        deriv (liftCircle L g.val) z *
          liftField L u₁ (cylWallPt (liftCircle L g.val z) z) 2 = _
    rw [hE0, hE2]
  obtain ⟨hTraceCD2, Cφ, hCφ, hTraceLip⟩ :=
    wallTrace_contDiff2_lipschitz_of_holder3 hL hgSmooth hgPos hu₂
  let φ : ℝ → Cartesian := fun z => liftField L u₂ (cylWallPt (liftCircle L g.val z) z)
  let φ₀ : ℝ → ℝ := fun z => (φ z) 0
  let φ₂ : ℝ → ℝ := fun z => (φ z) 2
  let dg : ℝ → ℝ := deriv (liftCircle L g.val)
  have hdgCD : ContDiff ℝ (⊤ : ℕ∞) dg := (contDiff_infty_iff_deriv.mp hgSmooth).2
  have hφ₀CD : ContDiff ℝ (2 : ℕ) φ₀ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.of_le le_top).comp hTraceCD2
  have hφ₂CD : ContDiff ℝ (2 : ℕ) φ₂ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff.of_le le_top).comp hTraceCD2
  have hwLiftEq : liftCircle L w.val = fun z => φ₀ z - dg z * φ₂ z := funext hwEq
  have hwCD2 : ContDiff ℝ (2 : ℕ) (liftCircle L w.val) := by
    rw [hwLiftEq]
    exact hφ₀CD.sub ((hdgCD.of_le (WithTop.coe_le_coe.mpr le_top)).mul hφ₂CD)
  have hPerφ : Function.Periodic φ L := by
    intro z
    have hPerG : liftCircle L g.val (z + L) = liftCircle L g.val z := liftCircle_periodic g.val z
    have hPrj : periodicProjection L (cylWallPt (liftCircle L g.val (z + L)) (z + L)) =
        periodicProjection L (cylWallPt (liftCircle L g.val z) z) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [cylWallPt, periodicProjection, hPerG]
      · change ((z + L : ℝ) : AddCircle L) = (z : AddCircle L)
        exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩)
    exact congrArg u₂ hPrj
  have hPerD1φ : Function.Periodic (deriv φ) L := by
    intro z
    have hShift : (fun t => φ (t + L)) = φ := funext hPerφ
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD2φ : Function.Periodic (iteratedDeriv 2 φ) L := by
    intro z
    have hShift : (fun t => φ (t + L)) = φ := funext hPerφ
    simpa only [iteratedDeriv_comp_add_const] using congrFun (congrArg (iteratedDeriv 2) hShift) z
  have hPerDg : Function.Periodic dg L := by
    intro z
    have hShift : (fun t => liftCircle L g.val (t + L)) = liftCircle L g.val :=
      funext (liftCircle_periodic g.val)
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD1Dg : Function.Periodic (deriv dg) L := by
    intro z
    have hShift : (fun t => dg (t + L)) = dg := funext hPerDg
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD2Dg : Function.Periodic (iteratedDeriv 2 dg) L := by
    intro z
    have hShift : (fun t => dg (t + L)) = dg := funext hPerDg
    simpa only [iteratedDeriv_comp_add_const] using congrFun (congrArg (iteratedDeriv 2) hShift) z
  have hPerD3Dg : Function.Periodic (iteratedDeriv 3 dg) L := by
    intro z
    have hShift : (fun t => dg (t + L)) = dg := funext hPerDg
    simpa only [iteratedDeriv_comp_add_const] using congrFun (congrArg (iteratedDeriv 3) hShift) z
  obtain ⟨Mφ0, hMφ0⟩ := (hPerφ.isBounded_of_continuous hL.ne' hTraceCD2.continuous).exists_norm_le
  obtain ⟨Mφ1, hMφ1⟩ :=
    (hPerD1φ.isBounded_of_continuous hL.ne' (hTraceCD2.continuous_deriv (by norm_num))).exists_norm_le
  obtain ⟨Mφ2, hMφ2⟩ :=
    (hPerD2φ.isBounded_of_continuous hL.ne' (hTraceCD2.continuous_iteratedDeriv 2 (by simp))).exists_norm_le
  obtain ⟨Mg0, hMg0⟩ := (hPerDg.isBounded_of_continuous hL.ne' hdgCD.continuous).exists_norm_le
  obtain ⟨Mg1, hMg1⟩ :=
    (hPerD1Dg.isBounded_of_continuous hL.ne' (hdgCD.continuous_deriv (by simp))).exists_norm_le
  obtain ⟨Mg2, hMg2⟩ :=
    (hPerD2Dg.isBounded_of_continuous hL.ne' (hdgCD.continuous_iteratedDeriv 2 (by simp))).exists_norm_le
  obtain ⟨Mg3, hMg3⟩ :=
    (hPerD3Dg.isBounded_of_continuous hL.ne' (hdgCD.continuous_iteratedDeriv 3 (by simp))).exists_norm_le
  let A0 := max 0 Mφ0; let A1 := max 0 Mφ1; let A2 := max 0 Mφ2
  let G0 := max 0 Mg0; let G1 := max 0 Mg1; let G2 := max 0 Mg2; let G3 := max 0 Mg3
  have hA0 : ∀ z, ‖φ z‖ ≤ A0 := fun z => (hMφ0 _ (mem_range_self z)).trans (le_max_right _ _)
  have hA1 : ∀ z, ‖deriv φ z‖ ≤ A1 := fun z => (hMφ1 _ (mem_range_self z)).trans (le_max_right _ _)
  have hA2 : ∀ z, ‖iteratedDeriv 2 φ z‖ ≤ A2 := fun z =>
    (hMφ2 _ (mem_range_self z)).trans (le_max_right _ _)
  have hG0 : ∀ z, |dg z| ≤ G0 := fun z => (hMg0 _ (mem_range_self z)).trans (le_max_right _ _)
  have hG1 : ∀ z, |deriv dg z| ≤ G1 := fun z => (hMg1 _ (mem_range_self z)).trans (le_max_right _ _)
  have hG2 : ∀ z, |iteratedDeriv 2 dg z| ≤ G2 := fun z =>
    (hMg2 _ (mem_range_self z)).trans (le_max_right _ _)
  have hG3 : ∀ z, |iteratedDeriv 3 dg z| ≤ G3 := fun z =>
    (hMg3 _ (mem_range_self z)).trans (le_max_right _ _)
  have hProj0 : ∀ (j : ℕ) (hj : j ≤ 2) (z : ℝ),
      iteratedDeriv j φ₀ z = (iteratedDeriv j φ z) 0 := by
    intro j hj z
    let π0 : Cartesian →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0
    have hLe : ((j : ℕ) : ℕ∞ω) ≤ (2 : ℕ) := by exact_mod_cast hj
    have hEq := π0.iteratedFDeriv_comp_left ((hTraceCD2.of_le hLe).contDiffAt (x := z))
      (le_rfl : (j : ℕ∞ω) ≤ j)
    have hEval := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℝ =>
      A (fun _ => 1)) hEq
    exact hEval
  have hProj2 : ∀ (j : ℕ) (hj : j ≤ 2) (z : ℝ),
      iteratedDeriv j φ₂ z = (iteratedDeriv j φ z) 2 := by
    intro j hj z
    let π2 : Cartesian →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2
    have hLe : ((j : ℕ) : ℕ∞ω) ≤ (2 : ℕ) := by exact_mod_cast hj
    have hEq := π2.iteratedFDeriv_comp_left ((hTraceCD2.of_le hLe).contDiffAt (x := z))
      (le_rfl : (j : ℕ∞ω) ≤ j)
    have hEval := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℝ =>
      A (fun _ => 1)) hEq
    exact hEval
  have hLip_φ0 : ∀ z₁ z₂, |iteratedDeriv 2 φ₀ z₁ - iteratedDeriv 2 φ₀ z₂| ≤ Cφ * |z₁ - z₂| := by
    intro z₁ z₂
    rw [hProj0 2 le_rfl z₁, hProj0 2 le_rfl z₂, ← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (iteratedDeriv 2 φ z₁ - iteratedDeriv 2 φ z₂) (0 : Fin 3)).trans
      (hTraceLip z₁ z₂)
  have hLip_φ2 : ∀ z₁ z₂, |iteratedDeriv 2 φ₂ z₁ - iteratedDeriv 2 φ₂ z₂| ≤ Cφ * |z₁ - z₂| := by
    intro z₁ z₂
    rw [hProj2 2 le_rfl z₁, hProj2 2 le_rfl z₂, ← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (iteratedDeriv 2 φ z₁ - iteratedDeriv 2 φ z₂) (2 : Fin 3)).trans
      (hTraceLip z₁ z₂)
  have hφ₂CD1 : ContDiff ℝ (1 : ℕ) (deriv φ₂) := by
    have hTmp := hφ₂CD
    rw [show ((2 : ℕ) : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv] at hTmp
    exact hTmp.2.2
  have hdgCD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv dg) := (contDiff_infty_iff_deriv.mp hdgCD).2
  have hdgCD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv dg)) := (contDiff_infty_iff_deriv.mp hdgCD1).2
  have hLip1_φ2 : ∀ z₁ z₂, |deriv φ₂ z₁ - deriv φ₂ z₂| ≤ A2 * |z₁ - z₂| := by
    intro z₁ z₂
    have hDiff : Differentiable ℝ (deriv φ₂) := hφ₂CD1.differentiable (by norm_num)
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hDiff t)
      (fun t _ => by
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1) (f := φ₂),
          hProj2 2 le_rfl t, Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (iteratedDeriv 2 φ t) (2 : Fin 3)).trans (hA2 t))
      (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hLip0_φ2 : ∀ z₁ z₂, |φ₂ z₁ - φ₂ z₂| ≤ A1 * |z₁ - z₂| := by
    intro z₁ z₂
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hφ₂CD.differentiable (by norm_num) t))
      (fun t _ => by
        rw [← iteratedDeriv_one, hProj2 1 (by norm_num) t, Real.norm_eq_abs, iteratedDeriv_one]
        exact (PiLp.norm_apply_le (deriv φ t) (2 : Fin 3)).trans (hA1 t))
      (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hLip0_dg : ∀ z₁ z₂, |dg z₁ - dg z₂| ≤ G1 * |z₁ - z₂| := by
    intro z₁ z₂
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hdgCD.differentiable (by simp) t))
      (fun t _ => by rw [Real.norm_eq_abs]; exact hG1 t)
      (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hLip1_dg : ∀ z₁ z₂, |deriv dg z₁ - deriv dg z₂| ≤ G2 * |z₁ - z₂| := by
    intro z₁ z₂
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hdgCD1.differentiable (by simp) t))
      (fun t _ => by
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1) (f := dg), Real.norm_eq_abs]
        exact hG2 t)
      (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hLip2_dg : ∀ z₁ z₂, |iteratedDeriv 2 dg z₁ - iteratedDeriv 2 dg z₂| ≤ G3 * |z₁ - z₂| := by
    intro z₁ z₂
    have hEq2 : iteratedDeriv 2 dg = deriv (deriv dg) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hEq2]
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hdgCD2.differentiable (by simp) t))
      (fun t _ => by
        have h3 : deriv (deriv (deriv dg)) t = iteratedDeriv 3 dg t := by
          rw [← hEq2, ← iteratedDeriv_succ (n := 2) (f := dg)]
        rw [Real.norm_eq_abs, h3]
        exact hG3 t)
      (mem_univ z₂) (mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hBnd_φ2 : ∀ z, |φ₂ z| ≤ A0 := fun z =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ z) (2 : Fin 3)).trans (hA0 z)
  have hBnd1_φ2 : ∀ z, |deriv φ₂ z| ≤ A1 := fun z => by
    have heq : deriv φ₂ z = iteratedDeriv 1 φ₂ z := (congrFun (iteratedDeriv_one (f := φ₂)) z).symm
    rw [heq, hProj2 1 (by norm_num) z, iteratedDeriv_one]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (deriv φ z) (2 : Fin 3)).trans (hA1 z)
  have hBnd2_φ2 : ∀ z, |iteratedDeriv 2 φ₂ z| ≤ A2 := fun z => by
    rw [hProj2 2 le_rfl z]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (iteratedDeriv 2 φ z) (2 : Fin 3)).trans (hA2 z)
  have hA0nn : 0 ≤ A0 := le_max_left _ _
  have hA1nn : 0 ≤ A1 := le_max_left _ _
  have hA2nn : 0 ≤ A2 := le_max_left _ _
  have hG0nn : 0 ≤ G0 := le_max_left _ _
  have hG1nn : 0 ≤ G1 := le_max_left _ _
  have hG2nn : 0 ≤ G2 := le_max_left _ _
  have hG3nn : 0 ≤ G3 := le_max_left _ _
  have hProdLip : ∀ {f₁ f₂ : ℝ → ℝ} {M₁ M₂ L₁ L₂ : ℝ},
      0 ≤ L₁ → 0 ≤ L₂ →
      (∀ z, |f₁ z| ≤ M₁) → (∀ z, |f₂ z| ≤ M₂) →
      (∀ z₁ z₂, |f₁ z₁ - f₁ z₂| ≤ L₁ * |z₁ - z₂|) →
      (∀ z₁ z₂, |f₂ z₁ - f₂ z₂| ≤ L₂ * |z₁ - z₂|) →
      ∀ z₁ z₂, |f₁ z₁ * f₂ z₁ - f₁ z₂ * f₂ z₂| ≤ (M₁ * L₂ + L₁ * M₂) * |z₁ - z₂| := by
    intro f₁ f₂ M₁ M₂ L₁ L₂ hL1 hL2 hf₁ hf₂ hl₁ hl₂ z₁ z₂
    have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hf₁ z₁)
    have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans (hf₂ z₂)
    calc
      |f₁ z₁ * f₂ z₁ - f₁ z₂ * f₂ z₂|
          = |f₁ z₁ * (f₂ z₁ - f₂ z₂) + (f₁ z₁ - f₁ z₂) * f₂ z₂| := by ring_nf
      _ ≤ |f₁ z₁ * (f₂ z₁ - f₂ z₂)| + |(f₁ z₁ - f₁ z₂) * f₂ z₂| := abs_add_le _ _
      _ = |f₁ z₁| * |f₂ z₁ - f₂ z₂| + |f₁ z₁ - f₁ z₂| * |f₂ z₂| := by rw [abs_mul, abs_mul]
      _ ≤ M₁ * (L₂ * |z₁ - z₂|) + (L₁ * |z₁ - z₂|) * M₂ :=
          add_le_add (mul_le_mul (hf₁ z₁) (hl₂ z₁ z₂) (abs_nonneg _) hM1)
            (mul_le_mul (hl₁ z₁ z₂) (hf₂ z₂) (abs_nonneg _) (mul_nonneg hL1 (abs_nonneg _)))
      _ = (M₁ * L₂ + L₁ * M₂) * |z₁ - z₂| := by ring
  let Cprod : ℝ :=
    (G2 * A1 + G3 * A0) + 2 * (G1 * A2 + G2 * A1) + (G0 * Cφ + G1 * A2)
  have hCprod_nn : 0 ≤ Cprod := by positivity
  have hIterProd : iteratedDeriv 2 (fun z => dg z * φ₂ z) =
      fun z => iteratedDeriv 2 dg z * φ₂ z + 2 * (deriv dg z * deriv φ₂ z) +
        dg z * iteratedDeriv 2 φ₂ z := by
    ext z
    have h1 : deriv (fun t => dg t * φ₂ t) = fun t => deriv dg t * φ₂ t + dg t * deriv φ₂ t := by
      ext t
      exact deriv_mul (hdgCD.differentiable (by simp) t) (hφ₂CD.differentiable (by norm_num) t)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hD_term1 : HasDerivAt (fun t => deriv dg t * φ₂ t)
        (iteratedDeriv 2 dg z * φ₂ z + deriv dg z * deriv φ₂ z) z := by
      have ha : HasDerivAt (deriv dg) (iteratedDeriv 2 dg z) z := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdgCD1.differentiable (by simp) z).hasDerivAt
      have hb : HasDerivAt φ₂ (deriv φ₂ z) z :=
        (hφ₂CD.differentiable (by norm_num) z).hasDerivAt
      exact ha.mul hb
    have hD_term2 : HasDerivAt (fun t => dg t * deriv φ₂ t)
        (deriv dg z * deriv φ₂ z + dg z * iteratedDeriv 2 φ₂ z) z := by
      have ha : HasDerivAt dg (deriv dg z) z := (hdgCD.differentiable (by simp) z).hasDerivAt
      have hb : HasDerivAt (deriv φ₂) (iteratedDeriv 2 φ₂ z) z := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hφ₂CD1.differentiable (by norm_num) z).hasDerivAt
      exact ha.mul hb
    rw [show (fun t => deriv dg t * φ₂ t + dg t * deriv φ₂ t) =
        (fun t => deriv dg t * φ₂ t) + fun t => dg t * deriv φ₂ t from rfl,
      (hD_term1.add hD_term2).deriv]
    ring
  have hLipProd : ∀ z₁ z₂,
      |iteratedDeriv 2 (fun z => dg z * φ₂ z) z₁ -
        iteratedDeriv 2 (fun z => dg z * φ₂ z) z₂| ≤ Cprod * |z₁ - z₂| := by
    intro z₁ z₂
    rw [hIterProd]
    have hT1 := hProdLip hG3nn hA1nn hG2 hBnd_φ2 hLip2_dg hLip0_φ2 z₁ z₂
    have hT2 := hProdLip hG2nn hA2nn hG1 hBnd1_φ2 hLip1_dg hLip1_φ2 z₁ z₂
    have hT3 := hProdLip hG1nn hCφ hG0 hBnd2_φ2 hLip0_dg hLip_φ2 z₁ z₂
    calc
      |(iteratedDeriv 2 dg z₁ * φ₂ z₁ + 2 * (deriv dg z₁ * deriv φ₂ z₁) +
          dg z₁ * iteratedDeriv 2 φ₂ z₁) -
        (iteratedDeriv 2 dg z₂ * φ₂ z₂ + 2 * (deriv dg z₂ * deriv φ₂ z₂) +
          dg z₂ * iteratedDeriv 2 φ₂ z₂)|
          = |(iteratedDeriv 2 dg z₁ * φ₂ z₁ - iteratedDeriv 2 dg z₂ * φ₂ z₂) +
              2 * (deriv dg z₁ * deriv φ₂ z₁ - deriv dg z₂ * deriv φ₂ z₂) +
              (dg z₁ * iteratedDeriv 2 φ₂ z₁ - dg z₂ * iteratedDeriv 2 φ₂ z₂)| := by ring_nf
      _ ≤ |iteratedDeriv 2 dg z₁ * φ₂ z₁ - iteratedDeriv 2 dg z₂ * φ₂ z₂| +
            2 * |deriv dg z₁ * deriv φ₂ z₁ - deriv dg z₂ * deriv φ₂ z₂| +
            |dg z₁ * iteratedDeriv 2 φ₂ z₁ - dg z₂ * iteratedDeriv 2 φ₂ z₂| := by
            have h2m : |2 * (deriv dg z₁ * deriv φ₂ z₁ - deriv dg z₂ * deriv φ₂ z₂)| =
                2 * |deriv dg z₁ * deriv φ₂ z₁ - deriv dg z₂ * deriv φ₂ z₂| := by
              rw [abs_mul, abs_of_pos zero_lt_two]
            rw [← h2m]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (G2 * A1 + G3 * A0) * |z₁ - z₂| + 2 * ((G1 * A2 + G2 * A1) * |z₁ - z₂|) +
            (G0 * Cφ + G1 * A2) * |z₁ - z₂| := by
            linarith [hT1, hT2, hT3]
      _ = Cprod * |z₁ - z₂| := by dsimp [Cprod]; ring
  have hIterW : iteratedDeriv 2 (liftCircle L w.val) =
      fun z => iteratedDeriv 2 φ₀ z - iteratedDeriv 2 (fun t => dg t * φ₂ t) z := by
    ext z
    rw [hwLiftEq, show (fun z => φ₀ z - dg z * φ₂ z) = φ₀ - fun t => dg t * φ₂ t from rfl,
      iteratedDeriv_sub]
    · exact hφ₀CD.contDiffAt
    · exact ((hdgCD.of_le (WithTop.coe_le_coe.mpr le_top)).mul hφ₂CD).contDiffAt
  have hLipW : ∀ z₁ z₂,
      |iteratedDeriv 2 (liftCircle L w.val) z₁ - iteratedDeriv 2 (liftCircle L w.val) z₂| ≤
        (Cφ + Cprod) * |z₁ - z₂| := by
    intro z₁ z₂
    rw [hIterW]
    calc
      |(iteratedDeriv 2 φ₀ z₁ - iteratedDeriv 2 (fun t => dg t * φ₂ t) z₁) -
          (iteratedDeriv 2 φ₀ z₂ - iteratedDeriv 2 (fun t => dg t * φ₂ t) z₂)|
          = |(iteratedDeriv 2 φ₀ z₁ - iteratedDeriv 2 φ₀ z₂) -
              (iteratedDeriv 2 (fun t => dg t * φ₂ t) z₁ -
                iteratedDeriv 2 (fun t => dg t * φ₂ t) z₂)| := by ring_nf
      _ ≤ |iteratedDeriv 2 φ₀ z₁ - iteratedDeriv 2 φ₀ z₂| +
            |iteratedDeriv 2 (fun t => dg t * φ₂ t) z₁ -
              iteratedDeriv 2 (fun t => dg t * φ₂ t) z₂| := abs_sub _ _
      _ ≤ Cφ * |z₁ - z₂| + Cprod * |z₁ - z₂| := add_le_add (hLip_φ0 z₁ z₂) (hLipProd z₁ z₂)
      _ = (Cφ + Cprod) * |z₁ - z₂| := by ring
  obtain ⟨Bw, Jw, hJw, hMemW⟩ :=
    mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2 hν₀ hν₁ hwCD2
      (add_nonneg hCφ hCprod_nn) hLipW
  have hwEqProf : holderProfileOfClosedPatchJets hν₀.le Jw hJw = w := Subtype.ext rfl
  rw [hwEqProf] at hMemW
  exact hMemW

/-- Density extends `littleHolderSubmodule2 L ν` membership of `stokesGraphVelocityHolder`
to every positive `h : LittleHolder L 3 ν`. -/
theorem stokesGraphVelocityHolder_mem_littleHolder
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h₀ ∈
      (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) := by
  let F : LittleHolder L 3 ν → HolderProfile L 2 ν :=
    stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ
  have hCont : ContinuousAt F h₀ :=
    (analyticAt_stokesGraphVelocityHolder (L := L) hL2 hη hν₀ hν₁ γ hh₀).continuousAt
  have hClosed : IsClosed (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) := isClosed_closure
  rw [← hClosed.closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hPosBall⟩ := Metric.eventually_nhds_iff.mp (eventually_pos_of_pos hh₀)
  obtain ⟨δ₂, hδ₂, hContBall⟩ := Metric.continuousAt_iff.mp hCont ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hCl : h₀.val ∈ closure (smoothHolderProfiles L 3 ν) := h₀.property
  obtain ⟨gVal, hgSmooth, hgDist⟩ := Metric.mem_closure_iff.mp hCl δ hδ
  have hgMem : gVal ∈ closure (smoothHolderProfiles L 3 ν) := subset_closure hgSmooth
  let g : LittleHolder L 3 ν := ⟨gVal, hgMem⟩
  have hgDist3 : dist g h₀ < δ := by
    change dist gVal h₀.val < δ
    rw [dist_comm]
    exact hgDist
  have hgPos : ∀ z : AddCircle L, 0 < g z := hPosBall (hgDist3.trans_le (min_le_left _ _))
  have hgIn : F g ∈ (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) :=
    smooth_stokesGraphVelocityHolder_mem_littleHolder hL2 hη hν₀ hν₁ γ hgSmooth hgPos
  have hFDist : dist (F h₀) (F g) < ε := by
    rw [dist_comm]
    exact hContBall (hgDist3.trans_le (min_le_right _ _))
  exact ⟨F g, hgIn, hFDist⟩

end SmoothToLittleHolder

section MainExport

variable {L η γ ν : ℝ} [Fact (0 < L)]

private noncomputable def toLittleHolder2CLM (L ν : ℝ) :
    ↥(littleHolderSubmodule2 L ν) →L[ℝ] LittleHolder L 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1
    (fun x => by rw [one_mul]; exact le_rfl)

/-- The Stokes graph velocity map `G : LittleHolder L 3 ν → LittleHolder L 2 ν`. -/
noncomputable def stokesGraphVelocity
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) (h : LittleHolder L 3 ν) : LittleHolder L 2 ν := by
  classical
  exact if hm : stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h ∈
      (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) then
    ⟨stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h,
      show stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h ∈ closure (smoothHolderProfiles L 2 ν) from hm⟩
  else 0

theorem stokesGraphVelocity_val_of_pos
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {h : LittleHolder L 3 ν} (hh : ∀ z : AddCircle L, 0 < h z) :
    (stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ h).val =
      stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h := by
  classical
  simp only [stokesGraphVelocity,
    stokesGraphVelocityHolder_mem_littleHolder (L := L) hL2 hη hν₀ hν₁ γ hh, ↓reduceDIte]

/-- `stokesGraphVelocity` represents the Stokes graph velocity operator in the sense of `Lemma03Statement`. -/
theorem represents_stokesGraphVelocity
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1) (γ : ℝ) :
    Lemma03Statement.RepresentsStokesGraphVelocity η γ ν
      (stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ) := by
  intro h hh
  let s := stokesSolutionHolder hL2 hη hν₀ hν₁ γ h
  have hsEq : stokesOp L η ν hν₀.le hν₁.le h hh s =
      capillaryLoad L γ ν hν₀.le hν₁.le h hh := by
    classical
    dsimp [s, stokesSolutionHolder]
    rw [dite_eq_left hh]
    exact (stokesOpEquiv hL2 hη hν₀ hν₁ h hh).apply_symm_apply _
  refine ⟨pushPeriodicField L h.val h.val.property.1 hh s.1.1,
    pushPeriodicField L h.val h.val.property.1 hh s.2.1.1,
    classicalStokes_of_stokesOp (L := L) hν₀.le hν₁.le hh s hsEq, fun z => ?_⟩
  have hVal := stokesGraphVelocity_val_of_pos (L := L) hL2 hη hν₀ hν₁ γ hh
  have hEqLift : liftCircle L (fun a => stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ h a) z =
      liftCircle L (stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h) z :=
    congrArg (fun f : HolderProfile L 2 ν => liftCircle L f z) hVal
  rw [hEqLift]
  change liftCircle L (kinematicMap L hν₀.le hν₁.le h s) z = _
  exact liftCircle_kinematicMap hν₀.le hν₁.le h hh s z

/-- `stokesGraphVelocity : LittleHolder L 3 ν → LittleHolder L 2 ν` is real-analytic at every positive `h₀`. -/
theorem analyticAt_stokesGraphVelocity
    (hL2 : Lemma02Statement.statement) (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (γ : ℝ) {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    AnalyticAt ℝ (stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ) h₀ := by
  classical
  have hAn := analyticAt_stokesGraphVelocityHolder (L := L) hL2 hη hν₀ hν₁ γ hh₀
  have hClosed : IsClosed (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) := by
    change IsClosed (closure (smoothHolderProfiles L 2 ν))
    exact isClosed_closure
  have hRange : ∀ᶠ h in 𝓝 h₀,
      stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h ∈ littleHolderSubmodule2 L ν := by
    filter_upwards [eventually_pos_of_pos hh₀] with h hh
    exact stokesGraphVelocityHolder_mem_littleHolder (L := L) hL2 hη hν₀ hν₁ γ hh
  have hSub := analyticAt_codomain_of_isClosed_submodule (littleHolderSubmodule2 L ν) hClosed hAn hRange
  have hComp : AnalyticAt ℝ (fun h => toLittleHolder2CLM L ν
      (if hy : stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h ∈ littleHolderSubmodule2 L ν then
        ⟨stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h, hy⟩ else 0)) h₀ :=
    ((toLittleHolder2CLM L ν).analyticAt _).comp hSub
  refine hComp.congr ?_
  filter_upwards [hRange] with h hm
  have hmSet : stokesGraphVelocityHolder hL2 hη hν₀ hν₁ γ h ∈
      (littleHolderSubmodule2 L ν : Set (HolderProfile L 2 ν)) := hm
  simp only [hm, ↓reduceDIte]
  simp only [stokesGraphVelocity, hmSet, ↓reduceDIte]
  exact Subtype.ext rfl

end MainExport

end DropFormation.Manuscript.S07.Prop01GraphVelocityAnalytic
