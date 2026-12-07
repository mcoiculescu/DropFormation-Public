import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma02Statement

/-!
# Weak and classical Stokes estimates used in Lemma 7.2

Proves `Lemma02Statement.statement` and
`Lemma02Statement.classicalAgreementStatement` from `AppA.Lemma05Statement.statement`
using the Hilbert-space periodic weak inverse, the Hölder/weak-to-strong bridge,
and the uniqueness/regularity results in `Lemma02ClassicalWeak`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace DropFormation.Manuscript.S07.Lemma02

open AppA.Lemma01PeriodicFullInverse AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open AppA.Lemma01PeriodicAxialMode AppA.Lemma01PeriodicMeanField AppA.Lemma01Periodization
open AppA.Lemma03LocalMollify AppA.Lemma03WeakUniqueness
open AppA.Lemma05Statement
open AppB.Lemma01OrthogonalAction
open AppC.Lemma02Stress
open AppC.Prop01GraphBoundary (wallParam)
open Lemma02ActualPeriodicWeakInverse Lemma02ClassicalWeak Lemma02HolderBridge
open Lemma02PeriodicAveraging Lemma02PeriodicConstraint Lemma02PeriodicEquivariantKorn
open Lemma02PeriodicOrthogonalAveraging Lemma02PeriodicOrthogonalFields
open Lemma02PeriodicPhysicalWeakTraction Lemma02PeriodicTractionLoad
open Lemma02PeriodicWallAction Lemma02PeriodicWallMeasure Lemma02PeriodicWallRadialTrace
open Lemma02PeriodicWeakTraction Lemma02Statement

noncomputable section

section HelperLemmas

private lemma subset_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} :
    liftedTube h ⊆ liftedClosedTube h :=
  fun _ hx ↦ subset_closure hx

private lemma liftField_periodic_zsmul {α : Type*} {L : ℝ} (F : PeriodicSpace L → α)
    (n : ℤ) (x : Cartesian) :
    liftField L F (x + WithLp.toLp 2 ![0, 0, n • L]) = liftField L F x := by
  have hPrj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · change ((x 2 : AddCircle L) + ((n • L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
  exact congrArg F hPrj

private def constClosedPatchJets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (k : ℕ)
    (v : F) : ClosedPatchJets U (fun _ ↦ v) k where
  isOpen := hU
  contDiffOn := contDiffOn_const
  jet j _ := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm v
    | _ + 1 => 0
  agree := by
    intro j _ x hx
    cases j with
    | zero =>
      ext m
      change v = (iteratedFDerivWithin ℝ 0 (fun _ ↦ v) U x) m
      rw [iteratedFDerivWithin_zero_apply]
    | succ n =>
      change (0 : SpatialJet E F (n + 1)) = iteratedFDerivWithin ℝ (n + 1) (fun _ ↦ v) U x
      rw [iteratedFDerivWithin_of_isOpen _ hU hx,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      rfl
  continuous j _ := by
    cases j with
    | zero => exact continuousOn_const
    | succ n => exact continuousOn_const

private lemma constClosedPatchJets_value {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (k : ℕ)
    (v : F) (x : E) : (constClosedPatchJets hU k v).value x = v :=
  rfl

private lemma holderBudget_constClosedPatchJets {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (k : ℕ) {ν : ℝ} (v : F) :
    HolderBudget (constClosedPatchJets hU k v) ν ‖v‖ := by
  refine ⟨fun j ↦ match j with | 0 => ‖v‖ | _ + 1 => 0, 0,
    ⟨fun j _ ↦ by cases j <;> simp [norm_nonneg], le_rfl, ?_, ?_⟩, ?_⟩
  · intro j _ x _
    cases j with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ E F).symm v‖ ≤ ‖v‖
      simp
    | succ n => simp [constClosedPatchJets]
  · intro x _ y _ _
    cases k with
    | zero => simp [constClosedPatchJets]
    | succ n => simp [constClosedPatchJets]
  · have hSum : (∑ j ∈ Finset.range (k + 1),
        match j with | 0 => ‖v‖ | _ + 1 => (0 : ℝ)) = ‖v‖ := by
      rw [Finset.sum_range_succ']
      simp
    linarith

private lemma hasClosedTubeHolder_add_smul {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : PeriodicSpace L → F} (c : ℝ)
    (hf : HasClosedTubeHolder L h k ν f) (hg : HasClosedTubeHolder L h k ν g) :
    HasClosedTubeHolder L h k ν (f + c • g) ∧
    closedTubeHolderNorm L h k ν (f + c • g) ≤
      closedTubeHolderNorm L h k ν f + |c| * closedTubeHolderNorm L h k ν g := by
  obtain ⟨Jf, hJfVal, Mf, Hf, hJfBound⟩ := hf
  obtain ⟨Jg, hJgVal, Mg, Hg, hJgBound⟩ := hg
  have hBudF : HolderBudget Jf ν (closedTubeHolderNorm L h k ν f) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jf hJfVal]
    exact holderBudget_of_holderBound hJfBound
  have hBudG : HolderBudget Jg ν (closedTubeHolderNorm L h k ν g) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jg hJgVal]
    exact holderBudget_of_holderBound hJgBound
  let Jsum : ClosedPatchJets (liftedTube h) (liftField L (f + c • g)) k :=
    addClosedPatchJets Jf (smulClosedPatchJets c Jg)
  have hVal : EqOn Jsum.value (liftField L (f + c • g)) (liftedClosedTube h) := by
    intro x hx
    change Jf.value x + c • Jg.value x = liftField L f x + c • liftField L g x
    rw [hJfVal hx, hJgVal hx]
  have hBudSum : HolderBudget Jsum ν
      (closedTubeHolderNorm L h k ν f + |c| * closedTubeHolderNorm L h k ν g) :=
    holderBudget_addClosedPatchJets hBudF (holderBudget_smulClosedPatchJets c hBudG)
  rcases id hBudSum with ⟨M, H, hBound, _⟩
  exact ⟨⟨Jsum, hVal, M, H, hBound⟩, closedTubeHolderNorm_le_of_holderData Jsum hVal hBudSum⟩

private lemma hasClosedTubeHolder_smul {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : PeriodicSpace L → F}
    (hf : HasClosedTubeHolder L h k ν f) :
    HasClosedTubeHolder L h k ν (c • f) := by
  obtain ⟨Jf, hJfVal, Mf, Hf, hJfBound⟩ := hf
  have hBudF : HolderBudget Jf ν (closedTubeHolderNorm L h k ν f) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jf hJfVal]
    exact holderBudget_of_holderBound hJfBound
  let Jsm := smulClosedPatchJets c Jf
  have hVal : EqOn Jsm.value (liftField L (c • f)) (liftedClosedTube h) := by
    intro x hx
    change c • Jf.value x = c • liftField L f x
    rw [hJfVal hx]
  obtain ⟨M, H, hBound, _⟩ := holderBudget_smulClosedPatchJets c hBudF
  exact ⟨Jsm, hVal, M, H, hBound⟩

private lemma hasWallHolder_add {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {b₁ b₂ : PeriodicSpace L → Cartesian}
    (hb₁ : HasWallHolder L h k ν b₁) (hb₂ : HasWallHolder L h k ν b₂) :
    HasWallHolder L h k ν (b₁ + b₂) := by
  unfold HasWallHolder at hb₁ hb₂ ⊢
  obtain ⟨J1, M1, H1, hB1⟩ := hb₁
  obtain ⟨J2, M2, H2, hB2⟩ := hb₂
  have hBud1 := holderBudget_of_holderBound hB1
  have hBud2 := holderBudget_of_holderBound hB2
  have hWallEq : wallPullback L h (b₁ + b₂) = wallPullback L h b₁ + wallPullback L h b₂ := rfl
  rw [hWallEq]
  obtain ⟨M, H, hBound, _⟩ := holderBudget_addClosedPatchJets hBud1 hBud2
  exact ⟨addClosedPatchJets J1 J2, M, H, hBound⟩

private lemma hasWallHolder_smul {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    (r : ℝ) {b : PeriodicSpace L → Cartesian} (hb : HasWallHolder L h k ν b) :
    HasWallHolder L h k ν (r • b) := by
  unfold HasWallHolder at hb ⊢
  obtain ⟨J, M, H, hB⟩ := hb
  have hBud := holderBudget_of_holderBound hB
  have hWallEq : wallPullback L h (r • b) = r • wallPullback L h b := rfl
  rw [hWallEq]
  obtain ⟨M', H', hBound, _⟩ := holderBudget_smulClosedPatchJets r hBud
  exact ⟨smulClosedPatchJets r J, M', H', hBound⟩

private lemma hasClosedTubeHolder_add_const {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PeriodicSpace L → F} (v : F) (hf : HasClosedTubeHolder L h k ν f) :
    HasClosedTubeHolder L h k ν (fun q ↦ f q + v) ∧
    closedTubeHolderNorm L h k ν (fun q ↦ f q + v) ≤
      closedTubeHolderNorm L h k ν f + ‖v‖ := by
  obtain ⟨Jf, hJfVal, Mf, Hf, hJfBound⟩ := hf
  have hBudF : HolderBudget Jf ν (closedTubeHolderNorm L h k ν f) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jf hJfVal]
    exact holderBudget_of_holderBound hJfBound
  let Jc := constClosedPatchJets (isOpen_liftedTube hc) k v
  let Jsum : ClosedPatchJets (liftedTube h) (liftField L (fun q ↦ f q + v)) k :=
    addClosedPatchJets Jf Jc
  have hVal : EqOn Jsum.value (liftField L (fun q ↦ f q + v)) (liftedClosedTube h) := by
    intro x hx
    change Jf.value x + Jc.value x = liftField L f x + v
    rw [hJfVal hx, constClosedPatchJets_value]
  have hBudSum : HolderBudget Jsum ν (closedTubeHolderNorm L h k ν f + ‖v‖) :=
    holderBudget_addClosedPatchJets hBudF
      (holderBudget_constClosedPatchJets (isOpen_liftedTube hc) k v)
  rcases id hBudSum with ⟨M, H, hBound, _⟩
  exact ⟨⟨Jsum, hVal, M, H, hBound⟩, closedTubeHolderNorm_le_of_holderData Jsum hVal hBudSum⟩

private lemma velocityO2EquivariantOn_add_smul {L : ℝ} {s : Set (PeriodicSpace L)}
    {f g : Velocity L} (c : ℝ)
    (hf : VelocityO2EquivariantOn s f) (hg : VelocityO2EquivariantOn s g) :
    VelocityO2EquivariantOn s (f + c • g) := by
  intro x hx
  refine ⟨fun θ ↦ ?_, ?_⟩
  · change f (rotateTransverse θ x.1, x.2) + c • g (rotateTransverse θ x.1, x.2) =
      rotateCartesian θ (f x + c • g x)
    rw [(hf x hx).1 θ, (hg x hx).1 θ]
    ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  · change f (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) +
        c • g (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) =
      WithLp.toLp 2 ![(f x + c • g x) 0, -(f x + c • g x) 1, (f x + c • g x) 2]
    rw [(hf x hx).2, (hg x hx).2]
    ext i; fin_cases i <;> (simp; try ring)

private lemma periodicWallPoint_mem_surface {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (p : ℝ × ℝ) :
    periodicWallPoint h p ∈ surface h := by
  rw [surface_eq_radiusGraph hc hp]
  change ‖(periodicProjection L (wallParam (liftCircle L h) p.1 p.2)).1‖ =
    h (periodicProjection L (wallParam (liftCircle L h) p.1 p.2)).2
  have hHor : (periodicProjection L (wallParam (liftCircle L h) p.1 p.2)).1 =
      WithLp.toLp 2 ![liftCircle L h p.2 * Real.cos p.1, liftCircle L h p.2 * Real.sin p.1] := by
    ext i; fin_cases i <;> rfl
  have hAx : h (periodicProjection L (wallParam (liftCircle L h) p.1 p.2)).2 = liftCircle L h p.2 :=
    rfl
  have hPosRad : 0 ≤ liftCircle L h p.2 := (hp (p.2 : AddCircle L)).le
  rw [hHor, hAx, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hPosRad]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  calc (liftCircle L h p.2 * Real.cos p.1) ^ 2 + (liftCircle L h p.2 * Real.sin p.1) ^ 2
      = liftCircle L h p.2 ^ 2 * (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) := by ring
    _ = liftCircle L h p.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma wall_o2_ae_of_equivariant {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {b : PeriodicSpace L → Cartesian} {b_lp : PeriodicWallLp h}
    (hb : ⇑b_lp =ᵐ[periodicWallMeasure h] fun p ↦ b (periodicWallPoint h p))
    (hbEq : VelocityO2EquivariantOn (surface h) b) :
    (∀ θ : Real.Angle, (fun p ↦ b_lp (angularWallAction (rotationAngleAction θ) p))
      =ᵐ[periodicWallMeasure h] fun p ↦ rotation θ (b_lp p)) ∧
    ((fun p ↦ b_lp (angularWallAction Neg.neg p))
      =ᵐ[periodicWallMeasure h] fun p ↦ reflection (b_lp p)) := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hPres := measurePreserving_angularRotation_wall (r : Real.Angle) hh1 (fun z ↦ (hp z).le)
    have hComp := hPres.quasiMeasurePreserving.tendsto_ae.eventually hb
    filter_upwards [hb, hComp] with p hbp hbpA
    change b_lp (angularWallAction (rotationAngleAction (r : Real.Angle)) p) =
      rotation (r : Real.Angle) (b_lp p)
    rw [hbpA, hbp, wallPoint_angularRotation, rotation_real]
    have hSurf := periodicWallPoint_mem_surface hc hp p
    have hRot := (hbEq (periodicWallPoint h p) hSurf).1 r
    change b (periodicRotation L (r : Real.Angle) (periodicWallPoint h p)) = _
    rw [periodicRotation_real]
    exact hRot
  · have hPres := measurePreserving_angularReflection_wall hh1 (fun z ↦ (hp z).le)
    have hComp := hPres.quasiMeasurePreserving.tendsto_ae.eventually hb
    filter_upwards [hb, hComp] with p hbp hbpA
    rw [hbp, hbpA, wallPoint_angularReflection, reflection_apply]
    have hSurf := periodicWallPoint_mem_surface hc hp p
    have hRef := (hbEq (periodicWallPoint h p) hSurf).2
    have hRefP : periodicReflection L (periodicWallPoint h p) =
        (WithLp.toLp 2 ![(periodicWallPoint h p).1 0, -(periodicWallPoint h p).1 1],
          (periodicWallPoint h p).2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hRefP]
    exact hRef

private def openFundamentalTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  liftedTube h ∩ {x : Cartesian | x 2 ∈ Ioo 0 L}

private lemma isOpen_openFundamentalTube {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous h) :
    IsOpen (openFundamentalTube h) :=
  (isOpen_liftedTube hc).inter (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))

private lemma openFundamentalTube_subset_fundamentalTube {L : ℝ} {h : AddCircle L → ℝ} :
    openFundamentalTube h ⊆ fundamentalTube h :=
  fun _ hx ↦ ⟨hx.1, Ioo_subset_Ico_self hx.2⟩

private lemma fundamentalTube_ae_eq_openFundamentalTube {L : ℝ} {h : AddCircle L → ℝ} :
    (fundamentalTube h : Set Cartesian) =ᵐ[volume] openFundamentalTube h := by
  have hDiffSub : fundamentalTube h \ openFundamentalTube h ⊆
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).toLinearMap :
        Set Cartesian) := by
    intro x hx
    change x 2 = 0
    have hx1 : x ∈ liftedTube h := hx.1.1
    have hx2 : x 2 ∈ Ico 0 L := hx.1.2
    by_contra hne
    exact hx.2 ⟨hx1, lt_of_le_of_ne hx2.1 (Ne.symm hne), hx2.2⟩
  have hKerNeTop : LinearMap.ker
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).toLinearMap ≠ ⊤ := by
    intro hTop
    have hMem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).toLinearMap := by
      rw [hTop]; trivial
    change (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 at hMem
    simp at hMem
  have hNull : volume (fundamentalTube h \ openFundamentalTube h) = 0 :=
    measure_mono_null hDiffSub (Measure.addHaar_submodule volume _ hKerNeTop)
  have hSub : openFundamentalTube h ⊆ fundamentalTube h :=
    openFundamentalTube_subset_fundamentalTube
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(fundamentalTube h \ openFundamentalTube h)ᶜ, mem_ae_iff.mpr (by simpa using hNull),
      fun x hx ↦ propext ⟨fun hF ↦ by
        by_contra hO
        exact hx ⟨hF, hO⟩, fun hO ↦ hSub hO⟩⟩

private lemma fderivWithin_eq_ae_fundamentalTube_of_weakDerivative {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u_fn u_cls : Velocity L} {G_fn : PeriodicSpace L → Tensor}
    (huAE : liftField L u_cls =ᵐ[volume.restrict (liftedTube h)] liftField L u_fn)
    (hWeakFn : WeakDerivative volume (liftedTube h) (liftField L u_fn) (liftField L G_fn))
    (hMemG : MemLp (liftField L G_fn) 2 (volume.restrict (fundamentalTube h)))
    (huCls1 : ContDiffOn ℝ 1 (liftField L u_cls) (liftedClosedTube h)) :
    liftField L G_fn =ᵐ[volume.restrict (fundamentalTube h)]
      fderivWithin ℝ (liftField L u_cls) (liftedTube h) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hOpenF : IsOpen (openFundamentalTube h) := isOpen_openFundamentalTube hc
  have hSubU : openFundamentalTube h ⊆ liftedTube h := fun _ hx ↦ hx.1
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  have hWeakCls : WeakDerivative volume (liftedTube h) (liftField L u_cls)
      (fderivWithin ℝ (liftField L u_cls) (liftedTube h)) := by
    have hDiffOpen : ∀ x ∈ liftedTube h,
        HasFDerivAt (liftField L u_cls) (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x) x :=
      fun x hx ↦ (((huCls1.mono subset_liftedClosedTube).differentiableOn one_ne_zero x hx).hasFDerivWithinAt.hasFDerivAt
        (hOpenU.mem_nhds hx))
    have hContOpen : ContinuousOn (fderivWithin ℝ (liftField L u_cls) (liftedTube h)) (liftedTube h) := by
      refine (huCls1.continuousOn_fderivWithin hUniqueCl le_rfl).mono subset_liftedClosedTube |>.congr ?_
      intro x hx
      rw [fderivWithin_of_isOpen hOpenU hx]
      have hDiffAt : DifferentiableAt ℝ (liftField L u_cls) x :=
        ((huCls1.mono subset_liftedClosedTube).differentiableOn one_ne_zero x hx).differentiableAt
          (hOpenU.mem_nhds hx)
      exact (hDiffAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hUniqueCl x (subset_liftedClosedTube hx))).symm
    exact weakDerivative_of_contDiffOn hh1 hp hDiffOpen hContOpen
  have hWeakFnCls : WeakDerivative volume (liftedTube h) (liftField L u_cls) (liftField L G_fn) := by
    intro e ψ hψ hK hSupp
    have h1 := hWeakFn e ψ hψ hK hSupp
    have hL' : ∫ y in liftedTube h, fderiv ℝ ψ y e • liftField L u_cls y =
        ∫ y in liftedTube h, fderiv ℝ ψ y e • liftField L u_fn y := by
      refine integral_congr_ae ?_
      filter_upwards [huAE] with y hy
      rw [hy]
    rw [hL']
    exact h1
  have hRestr1 : WeakDerivative volume (openFundamentalTube h) (liftField L u_cls) (liftField L G_fn) := by
    intro e ψ hψ hK hSupp
    have hZeroOut : ∀ y ∈ liftedTube h \ openFundamentalTube h, ψ y = 0 ∧ fderiv ℝ ψ y = 0 := by
      intro y hy
      have hyNotK : y ∉ tsupport ψ := fun hIn ↦ hy.2 (hSupp hIn)
      have hEv : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNotK
      exact ⟨image_eq_zero_of_notMem_tsupport hyNotK, hEv.fderiv_eq.trans (by simp)⟩
    have hEq := hWeakFnCls e ψ hψ hK (hSupp.trans hSubU)
    have hL' : ∫ y in openFundamentalTube h, fderiv ℝ ψ y e • liftField L u_cls y =
        ∫ y in liftedTube h, fderiv ℝ ψ y e • liftField L u_cls y := by
      rw [← integral_indicator hOpenF.measurableSet, ← integral_indicator hOpenU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hyF : y ∈ openFundamentalTube h
      · simp [hyF, hSubU hyF]
      · by_cases hyU : y ∈ liftedTube h
        · simp [hyF, hyU, (hZeroOut y ⟨hyU, hyF⟩).2]
        · simp [hyF, hyU]
    have hR' : ∫ y in openFundamentalTube h, ψ y • liftField L G_fn y e =
        ∫ y in liftedTube h, ψ y • liftField L G_fn y e := by
      rw [← integral_indicator hOpenF.measurableSet, ← integral_indicator hOpenU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hyF : y ∈ openFundamentalTube h
      · simp [hyF, hSubU hyF]
      · by_cases hyU : y ∈ liftedTube h
        · simp [hyF, hyU, (hZeroOut y ⟨hyU, hyF⟩).1]
        · simp [hyF, hyU]
    rw [hL', hR']
    exact hEq
  have hRestr2 : WeakDerivative volume (openFundamentalTube h) (liftField L u_cls)
      (fderivWithin ℝ (liftField L u_cls) (liftedTube h)) := by
    intro e ψ hψ hK hSupp
    have hZeroOut : ∀ y ∈ liftedTube h \ openFundamentalTube h, ψ y = 0 ∧ fderiv ℝ ψ y = 0 := by
      intro y hy
      have hyNotK : y ∉ tsupport ψ := fun hIn ↦ hy.2 (hSupp hIn)
      have hEv : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNotK
      exact ⟨image_eq_zero_of_notMem_tsupport hyNotK, hEv.fderiv_eq.trans (by simp)⟩
    have hEq := hWeakCls e ψ hψ hK (hSupp.trans hSubU)
    have hL' : ∫ y in openFundamentalTube h, fderiv ℝ ψ y e • liftField L u_cls y =
        ∫ y in liftedTube h, fderiv ℝ ψ y e • liftField L u_cls y := by
      rw [← integral_indicator hOpenF.measurableSet, ← integral_indicator hOpenU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hyF : y ∈ openFundamentalTube h
      · simp [hyF, hSubU hyF]
      · by_cases hyU : y ∈ liftedTube h
        · simp [hyF, hyU, (hZeroOut y ⟨hyU, hyF⟩).2]
        · simp [hyF, hyU]
    have hR' : ∫ y in openFundamentalTube h, ψ y •
          fderivWithin ℝ (liftField L u_cls) (liftedTube h) y e =
        ∫ y in liftedTube h, ψ y • fderivWithin ℝ (liftField L u_cls) (liftedTube h) y e := by
      rw [← integral_indicator hOpenF.measurableSet, ← integral_indicator hOpenU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hyF : y ∈ openFundamentalTube h
      · simp [hyF, hSubU hyF]
      · by_cases hyU : y ∈ liftedTube h
        · simp [hyF, hyU, (hZeroOut y ⟨hyU, hyF⟩).1]
        · simp [hyF, hyU]
    rw [hL', hR']
    exact hEq
  have hMemG_open : MemLp (liftField L G_fn) 2 (volume.restrict (openFundamentalTube h)) :=
    hMemG.mono_measure (Measure.restrict_mono openFundamentalTube_subset_fundamentalTube le_rfl)
  have hMemD_open : MemLp (fderivWithin ℝ (liftField L u_cls) (liftedTube h)) 2
      (volume.restrict (openFundamentalTube h)) := by
    have hContClosed : ContinuousOn (fderivWithin ℝ (liftField L u_cls) (liftedClosedTube h))
        (liftedClosedTube h) :=
      huCls1.continuousOn_fderivWithin hUniqueCl le_rfl
    obtain ⟨h_max, hh_max⟩ := (AddCircle.compactSpace L).isCompact_univ.exists_bound_of_continuousOn
      hc.continuousOn
    let R : ℝ := max h_max 0 + L + 1
    have hOpenSubBall : openFundamentalTube h ⊆ Metric.closedBall (0 : Cartesian) R ∩ liftedClosedTube h := by
      intro x hx
      refine ⟨?_, subset_liftedClosedTube hx.1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hxHor : ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) := hx.1
      have hxH : liftCircle L h (x 2) ≤ max h_max 0 :=
        (le_abs_self _ |>.trans (hh_max (x 2 : AddCircle L) (mem_univ _))).trans (le_max_left _ _)
      have hxZ : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have hSq : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ (‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2|) ^ 2 := by
        have hHorSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        rw [add_sq, hHorSq, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1]), abs_nonneg (x 2)]
      have hNormLe : ‖x‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2| := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        exact ⟨add_nonneg (norm_nonneg _) (abs_nonneg _), hSq⟩
      linarith [hxHor, hxH, hxZ, hNormLe]
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Cartesian) R).inter_right
      (isClosed_closure.preimage (continuous_periodicProjection L))).exists_bound_of_continuousOn
      (hContClosed.mono inter_subset_right)
    have hFinOpen : IsFiniteMeasure (volume.restrict (openFundamentalTube h)) := by
      have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
      have hPres := measurePreserving_periodicProjection_tube hc
      have hFinFund : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := ⟨by
        have hF := (isFiniteMeasure_restrict_periodicTube hc).measure_univ_lt_top
        rwa [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ,
          Set.preimage_univ] at hF⟩
      exact ⟨lt_of_le_of_lt (Measure.restrict_mono openFundamentalTube_subset_fundamentalTube le_rfl
        univ) hFinFund.measure_univ_lt_top⟩
    have hAE_eq : fderivWithin ℝ (liftField L u_cls) (liftedClosedTube h) =ᵐ[volume.restrict (openFundamentalTube h)]
        fderivWithin ℝ (liftField L u_cls) (liftedTube h) := by
      filter_upwards [ae_restrict_mem hOpenF.measurableSet] with x hx
      rw [fderivWithin_of_isOpen hOpenU hx.1]
      have hDiffAt : DifferentiableAt ℝ (liftField L u_cls) x :=
        ((huCls1.mono subset_liftedClosedTube).differentiableOn one_ne_zero x hx.1).differentiableAt
          (hOpenU.mem_nhds hx.1)
      exact hDiffAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hUniqueCl x (subset_liftedClosedTube hx.1))
    have hAESM : AEStronglyMeasurable (fderivWithin ℝ (liftField L u_cls) (liftedClosedTube h))
        (volume.restrict (openFundamentalTube h)) :=
      (hContClosed.mono (fun x hx ↦ subset_liftedClosedTube hx.1)).aestronglyMeasurable
        hOpenF.measurableSet
    refine (MemLp.of_bound hAESM M ?_).ae_eq hAE_eq
    filter_upwards [ae_restrict_mem hOpenF.measurableSet] with x hx
    exact hM x (hOpenSubBall hx)
  have hAE_open := weakDerivative_unique hOpenF hRestr1 hRestr2 hMemG_open hMemD_open
  rwa [Measure.restrict_congr_set fundamentalTube_ae_eq_openFundamentalTube]

open Classical in
private lemma holderData_transport {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {k : ℕ} {ν B : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ur : Cartesian → E} {u_fn : PeriodicSpace L → E}
    (hurAE : ur =ᵐ[volume.restrict (liftedTube h)] liftField L u_fn)
    (hData : HolderData (liftedTube h) ur k ν B) :
    ∃ u_cls : PeriodicSpace L → E,
      HasClosedTubeHolder L h k ν u_cls ∧
      closedTubeHolderNorm L h k ν u_cls ≤ B ∧
      liftField L u_cls =ᵐ[volume.restrict (liftedTube h)] liftField L u_fn ∧
      Measurable u_cls ∧
      ∃ J_cls : ClosedPatchJets (liftedTube h) (liftField L u_cls) k,
        EqOn J_cls.value (liftField L u_cls) (liftedClosedTube h) := by
  obtain ⟨Ju, M, H, hBound, hSum⟩ := hData
  let u_cls : PeriodicSpace L → E :=
    periodize (L := L) (fun x ↦ if x ∈ liftedClosedTube h then Ju.value x else 0)
  have hCl : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hc hp).symm
  have hJuCont : ContinuousOn Ju.value (liftedClosedTube h) := by
    rw [← hCl]
    exact ((continuous_eval_const (Fin.elim0 : Fin 0 → Cartesian)).comp_continuousOn
      (Ju.continuous 0 (Nat.zero_le k)))
  have hJuEqUr : EqOn Ju.value ur (liftedTube h) := by
    intro x hx
    change Ju.jet 0 x Fin.elim0 = ur x
    rw [Ju.agree 0 (Nat.zero_le k) hx, iteratedFDerivWithin_zero_apply]
  have hJuAE : Ju.value =ᵐ[volume.restrict (liftedTube h)] liftField L u_fn :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_forall_mem (isOpen_liftedTube hc).measurableSet hJuEqUr) hurAE
  have hLiftVal : EqOn (liftField L u_cls) Ju.value (liftedClosedTube h) :=
    liftField_periodize_eqOn_of_ae_eq hc hp hJuCont hJuAE
  have hLiftUr : EqOn (liftField L u_cls) ur (liftedTube h) :=
    fun x hx ↦ (hLiftVal (subset_liftedClosedTube hx)).trans (hJuEqUr hx)
  let J_cls : ClosedPatchJets (liftedTube h) (liftField L u_cls) k :=
    { isOpen := Ju.isOpen
      contDiffOn := Ju.contDiffOn.congr hLiftUr
      jet := Ju.jet
      agree := fun j hj x hx ↦
        (Ju.agree j hj hx).trans (iteratedFDerivWithin_congr (𝕜 := ℝ) hLiftUr hx j).symm
      continuous := Ju.continuous }
  have hVal : EqOn J_cls.value (liftField L u_cls) (liftedClosedTube h) :=
    fun x hx ↦ (hLiftVal hx).symm
  have hBoundCls : J_cls.HolderBound ν M H :=
    ⟨hBound.M_nonneg, hBound.H_nonneg, hBound.jet_le, hBound.increment_le⟩
  have hBudCls : HolderBudget J_cls ν B := ⟨M, H, hBoundCls, hSum⟩
  have hMeasCut : Measurable (fun x ↦ if x ∈ liftedClosedTube h then Ju.value x else 0) :=
    ContinuousOn.measurable_piecewise hJuCont continuousOn_const
      ((isClosed_closure.preimage (continuous_periodicProjection L)).measurableSet)
  refine ⟨u_cls, ⟨J_cls, hVal, M, H, hBoundCls⟩,
    closedTubeHolderNorm_le_of_holderData J_cls hVal hBudCls, ?_,
    measurable_periodize hMeasCut, J_cls, hVal⟩
  exact Filter.EventuallyEq.trans
    (ae_restrict_of_forall_mem (isOpen_liftedTube hc).measurableSet fun x hx ↦ hLiftUr hx) hurAE

private lemma ae_tube_of_ae_liftedTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {u v : PeriodicSpace L → E} (hu : Measurable u) (hv : Measurable v)
    (hAE : liftField L u =ᵐ[volume.restrict (liftedTube h)] liftField L v) :
    u =ᵐ[volume.restrict (tube h)] v := by
  have hPres := measurePreserving_periodicProjection_tube hc
  have hFund : liftField L u =ᵐ[volume.restrict (fundamentalTube h)] liftField L v :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hAE
  have hMeasSet : MeasurableSet {q : PeriodicSpace L | u q = v q} :=
    measurableSet_eq_fun hu hv
  rw [← hPres.map_eq]
  exact (ae_map_iff hPres.measurable.aemeasurable hMeasSet).mpr hFund

private lemma integral_periodicProjection_tube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) {g : PeriodicSpace L → ℝ}
    (hg : Integrable g (volume.restrict (tube h))) :
    (∫ q in tube h, g q) = ∫ x in fundamentalTube h, g (periodicProjection L x) := by
  have hPres := measurePreserving_periodicProjection_tube hc
  rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable
    (by rw [hPres.map_eq]; exact hg.aestronglyMeasurable)]

private lemma divergence_of_ae_fundamentalTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (_hp : ∀ z, 0 < h z)
    {u_cls : Velocity L} {G_fn : PeriodicSpace L → Tensor} {d : Pressure L}
    (hu2 : ContDiffOn ℝ 2 (liftField L u_cls) (liftedTube h))
    (hdCont : ContinuousOn (liftField L d) (liftedTube h))
    (hG_ae : liftField L G_fn =ᵐ[volume.restrict (fundamentalTube h)]
      fderivWithin ℝ (liftField L u_cls) (liftedTube h))
    (hDiv : ∀ᵐ x ∂volume.restrict (liftedTube h),
      divergenceOf (liftField L G_fn x) = liftField L d x) :
    ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x) = liftField L d x := by
  have hL : (0 : ℝ) < L := Fact.out
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hOpenF : IsOpen (openFundamentalTube h) := isOpen_openFundamentalTube hc
  have hAE_open : (fun x ↦ divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
      =ᵐ[volume.restrict (openFundamentalTube h)] liftField L d := by
    have hDivOpen := ae_restrict_of_ae_restrict_of_subset
      (openFundamentalTube_subset_fundamentalTube.trans (fun _ hx ↦ hx.1)) hDiv
    have hGOpen := ae_restrict_of_ae_restrict_of_subset
      openFundamentalTube_subset_fundamentalTube hG_ae
    filter_upwards [hDivOpen, hGOpen] with x hxD hxG
    rw [← hxG]
    exact hxD
  have hContDiv : ContinuousOn
      (fun x ↦ divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
      (liftedTube h) := by
    have hF : ContinuousOn (fderivWithin ℝ (liftField L u_cls) (liftedTube h)) (liftedTube h) :=
      hu2.continuousOn_fderivWithin hOpenU.uniqueDiffOn (by norm_num)
    unfold divergenceOf
    exact continuousOn_finsetSum _ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp
        (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous).comp_continuousOn hF
  have hEqOpen : EqOn (fun x ↦ divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
      (liftField L d) (openFundamentalTube h) :=
    Measure.eqOn_open_of_ae_eq hAE_open hOpenF
      (hContDiv.mono fun _ hx ↦ hx.1) (hdCont.mono fun _ hx ↦ hx.1)
  have hEqFund : EqOn (fun x ↦ divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
      (liftField L d) (fundamentalTube h) := by
    intro x hx
    by_cases hx0 : 0 < x 2
    · exact hEqOpen ⟨hx.1, hx0, hx.2.2⟩
    · have hx20 : x 2 = 0 := le_antisymm (not_lt.mp hx0) hx.2.1
      let γ : ℝ → Cartesian := fun t ↦ x + WithLp.toLp 2 ![0, 0, t]
      have hγCont : Continuous γ :=
        continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id))
      have hγ0 : γ 0 = x := by
        ext i; fin_cases i <;> simp [γ]
      have hTendsto : Tendsto γ (𝓝[Ioi 0] 0) (𝓝 x) := by
        rw [← hγ0]
        exact hγCont.continuousAt.continuousWithinAt.tendsto
      have hEvIn : ∀ᶠ t in 𝓝[Ioi 0] 0, γ t ∈ openFundamentalTube h := by
        have hTubeNhd : γ ⁻¹' liftedTube h ∈ 𝓝 (0 : ℝ) :=
          hγCont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hOpenU.mem_nhds hx.1)
        have hIooNhd : Ioo (0 : ℝ) L ∈ 𝓝[Ioi 0] 0 :=
          inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hL))
        filter_upwards [nhdsWithin_le_nhds hTubeNhd, hIooNhd] with t htU htI
        refine ⟨htU, ?_⟩
        change (γ t) 2 ∈ Ioo 0 L
        have hCoord : (γ t) 2 = t := by simp [γ, hx20]
        rwa [hCoord]
      have hLHS : Tendsto (fun t ↦ divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) (γ t)))
          (𝓝[Ioi 0] 0) (𝓝 (divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))) :=
        (hContDiv x hx.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTendsto
          (hEvIn.mono fun _ ht ↦ ht.1))
      have hRHS : Tendsto (fun t ↦ liftField L d (γ t)) (𝓝[Ioi 0] 0) (𝓝 (liftField L d x)) :=
        (hdCont x hx.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTendsto
          (hEvIn.mono fun _ ht ↦ ht.1))
      exact tendsto_nhds_unique (hLHS.congr' (hEvIn.mono fun t ht ↦ hEqOpen ht)) hRHS
  intro x hx
  let q := periodicProjection L x
  let x_cell : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, (AddCircle.equivIco L 0 q.2 : ℝ)]
  have hPrjCell : periodicProjection L x_cell = q := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · change ((AddCircle.equivIco L 0 q.2 : ℝ) : AddCircle L) = q.2
      exact AddCircle.coe_equivIco
  have hCellMem : x_cell ∈ fundamentalTube h := by
    refine ⟨?_, ?_⟩
    · change periodicProjection L x_cell ∈ tube h
      rw [hPrjCell]
      exact hx
    · have hCell2 : x_cell 2 = (AddCircle.equivIco L 0 q.2 : ℝ) := rfl
      change x_cell 2 ∈ Ico 0 L
      rw [hCell2]
      simpa [zero_add] using (AddCircle.equivIco L 0 q.2).2
  have hEqMod : ((x_cell 2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := by
    change ((AddCircle.equivIco L 0 q.2 : ℝ) : AddCircle L) = q.2
    exact AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEqMod)
  have hxShift : x = x_cell + WithLp.toLp 2 ![0, 0, k • L] := by
    ext i; fin_cases i
    · simp [x_cell, q, periodicProjection]
    · simp [x_cell, q, periodicProjection]
    · have hk0 : (k : ℝ) * L = -(AddCircle.equivIco L 0 q.2 : ℝ) + x 2 := by
        simpa [x_cell, zsmul_eq_mul] using hk
      simp [x_cell, zsmul_eq_mul]
      linarith
  have hFderivShift : fderivWithin ℝ (liftField L u_cls) (liftedTube h) x =
      fderivWithin ℝ (liftField L u_cls) (liftedTube h) x_cell := by
    let T_sh : Cartesian → Cartesian := fun y ↦ y + WithLp.toLp 2 ![0, 0, k • L]
    have hEv : liftField L u_cls ∘ T_sh = liftField L u_cls := by
      funext y
      exact liftField_periodic_zsmul u_cls k y
    have hDiffAt : DifferentiableAt ℝ (liftField L u_cls) x :=
      (hu2.differentiableOn (by norm_num) x hx).differentiableAt (hOpenU.mem_nhds hx)
    rw [fderivWithin_of_isOpen hOpenU hx, fderivWithin_of_isOpen hOpenU hCellMem.1]
    have hChain : fderiv ℝ (liftField L u_cls ∘ T_sh) x_cell =
        (fderiv ℝ (liftField L u_cls) (T_sh x_cell)).comp (ContinuousLinearMap.id ℝ Cartesian) := by
      have hT : HasFDerivAt T_sh (ContinuousLinearMap.id ℝ Cartesian) x_cell :=
        (hasFDerivAt_id x_cell).add_const _
      have hU : HasFDerivAt (liftField L u_cls) (fderiv ℝ (liftField L u_cls) (T_sh x_cell))
          (T_sh x_cell) := by
        rw [show T_sh x_cell = x from hxShift.symm]
        exact hDiffAt.hasFDerivAt
      exact (hU.comp x_cell hT).fderiv
    rw [hEv, ContinuousLinearMap.comp_id, show T_sh x_cell = x from hxShift.symm] at hChain
    exact hChain.symm
  have hdShift : liftField L d x = liftField L d x_cell := by
    rw [hxShift]
    exact liftField_periodic_zsmul d k x_cell
  rw [hFderivShift, hdShift]
  exact hEqFund hCellMem

private lemma tube_real_measure_pos {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    0 < (volume.restrict (tube h)).real univ := by
  have hOpen : IsOpen (tube h) := isOpen_tube hc
  have hMem : ((0 : Transverse), (0 : AddCircle L)) ∈ tube h := by
    change ‖(0 : Transverse)‖ < h 0
    simpa using hp 0
  have hPos : 0 < volume (tube h) := hOpen.measure_pos volume ⟨_, hMem⟩
  have hFin : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hFinTop : volume (tube h) < ⊤ := by
    have hU := hFin.measure_univ_lt_top
    rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hU
  exact ENNReal.toReal_pos hPos.ne' hFinTop.ne

private lemma abs_integral_coord_le_lp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (f : Lp Cartesian 2 μ) :
    |∫ x, f x 2 ∂μ| ≤ (μ.real univ) ^ (1 / 2 : ℝ) * ‖f‖ := by
  let g : X → ℝ := fun x ↦ f x 2
  have hgMem : MemLp g 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp' (Lp.memLp f)
  have h1Mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 μ := memLp_const _
  calc |∫ x, f x 2 ∂μ|
      = |⟪h1Mem.toLp (fun _ ↦ (1 : ℝ)), hgMem.toLp g⟫_ℝ| := by
        congr 1
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1Mem.coeFn_toLp, hgMem.coeFn_toLp] with x h1 hx
        rw [h1, hx]
        simp [g]
    _ ≤ ‖h1Mem.toLp (fun _ ↦ (1 : ℝ))‖ * ‖hgMem.toLp g‖ := abs_real_inner_le_norm _ _
    _ ≤ (μ.real univ) ^ (1 / 2 : ℝ) * ‖f‖ := by
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · have hSq : ‖h1Mem.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = μ.real univ := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            calc ∫ x, ⟪h1Mem.toLp (fun _ ↦ (1 : ℝ)) x, h1Mem.toLp (fun _ ↦ (1 : ℝ)) x⟫_ℝ ∂μ
                = ∫ _x, (1 : ℝ) ∂μ := by
                  refine integral_congr_ae ?_
                  filter_upwards [h1Mem.coeFn_toLp] with x h1
                  rw [h1]; simp
              _ = μ.real univ := by simp [Measure.real_def]
          rw [← Real.sqrt_sq (norm_nonneg _), hSq, Real.sqrt_eq_rpow]
        · rw [Lp.norm_toLp]
          calc (eLpNorm g 2 μ).toReal
              ≤ (eLpNorm (⇑f) 2 μ).toReal := by
                refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (eLpNorm_mono_ae ?_)
                filter_upwards with x
                simpa [g] using PiLp.norm_apply_le (f x) 2
            _ = ‖f‖ := (Lp.norm_def f).symm

private lemma norm_fixedDatum_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc) (d : fixedPressure A) (c : ℝ) :
    ‖(WithLp.toLp 2 (d, c) : FixedDatum A)‖ ≤ ‖(d : PeriodicSourceLp h)‖ + |c| := by
  have hSq : ‖(WithLp.toLp 2 (d, c) : FixedDatum A)‖ ^ 2 ≤ (‖(d : PeriodicSourceLp h)‖ + |c|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(d : PeriodicSourceLp h)‖ ^ 2 + ‖c‖ ^ 2 ≤ (‖(d : PeriodicSourceLp h)‖ + |c|) ^ 2
    rw [Real.norm_eq_abs, add_sq]
    nlinarith [norm_nonneg (d : PeriodicSourceLp h), abs_nonneg c]
  have hR : 0 ≤ ‖(d : PeriodicSourceLp h)‖ + |c| := add_nonneg (norm_nonneg _) (abs_nonneg c)
  exact le_of_sq_le_sq hSq hR

private lemma norm_periodicSobolevJet_fst_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (w : PeriodicSobolevJet h) : ‖w.fst‖ ≤ ‖w‖ := by
  have hSq : ‖w.fst‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hSq (norm_nonneg w)

private lemma norm_fixedDatum_fst_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} {A : PeriodicAveraging hc} (w : FixedDatum A) :
    ‖(w.fst : PeriodicSourceLp h)‖ ≤ ‖w‖ := by
  have hSq : ‖(w.fst : PeriodicSourceLp h)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hSq (norm_nonneg w)

private lemma norm_bound_of_augmented {η : ℝ} (hη : 0 < η)
    (C5 C_ell C_x C_tot C_s Vt Vw nf nd nb c F_norm ℓ Bu Bp u_l2 p_l2
      F_lp_norm b_lp_norm d_lp_norm x_norm u_cls_norm p_cls_norm f_weak_norm : ℝ)
    (hC5 : 0 ≤ C5) (hVtPos : 0 < Vt) (_hVwNn : 0 ≤ Vw) (hCs : 0 ≤ C_s)
    (hnf : 0 ≤ nf) (hnd : 0 ≤ nd) (hnb : 0 ≤ nb)
    (hC_ell : C_ell = Vt⁻¹ * (Vt ^ (1 / 2 : ℝ) * Vt ^ (1 / 2 : ℝ) * (1 + η) +
      Vw ^ (1 / 2 : ℝ) * Vw ^ (1 / 2 : ℝ)))
    (hC_x : C_x = Vt ^ (1 / 2 : ℝ) * (1 + η) + Vw ^ (1 / 2 : ℝ) + Vt ^ (1 / 2 : ℝ) + 1)
    (hC_tot : C_tot = C5 * ((1 + η) + C_ell + 1 + 2 * C_s * C_x) + C_ell)
    (hF_norm : F_norm ≤ nf + η * nd)
    (hFlp : F_lp_norm ≤ Vt ^ (1 / 2 : ℝ) * F_norm)
    (hblp : b_lp_norm ≤ Vw ^ (1 / 2 : ℝ) * nb)
    (hdlp : d_lp_norm ≤ Vt ^ (1 / 2 : ℝ) * nd)
    (hEll : |ℓ| ≤ Vt⁻¹ * (Vt ^ (1 / 2 : ℝ) * F_lp_norm + Vw ^ (1 / 2 : ℝ) * b_lp_norm))
    (hx : x_norm ≤ (F_lp_norm + b_lp_norm) + (d_lp_norm + |c|))
    (hU : u_l2 ≤ C_s * x_norm) (hP : p_l2 ≤ C_s * x_norm)
    (hFw : f_weak_norm ≤ F_norm + |ℓ|)
    (hEst5 : Bu + Bp ≤ C5 * (f_weak_norm + 0 + nd + nb + u_l2 + p_l2))
    (huCls : u_cls_norm ≤ Bu) (hpCls : p_cls_norm ≤ Bp) :
    u_cls_norm + p_cls_norm + |ℓ| ≤ max C_tot 0 * (nf + nd + nb + |c|) := by
  let D_in := nf + nd + nb + |c|
  have hDin : 0 ≤ D_in := by positivity
  have hF_bd : F_norm ≤ (1 + η) * D_in := by
    calc F_norm ≤ nf + η * nd := hF_norm
      _ ≤ (1 + η) * D_in := by dsimp [D_in]; nlinarith [hη, hnb, abs_nonneg c]
  have hFlp_bd : F_lp_norm ≤ Vt ^ (1 / 2 : ℝ) * ((1 + η) * D_in) :=
    hFlp.trans (mul_le_mul_of_nonneg_left hF_bd (by positivity))
  have hblp_bd : b_lp_norm ≤ Vw ^ (1 / 2 : ℝ) * D_in :=
    hblp.trans (mul_le_mul_of_nonneg_left
      (by dsimp [D_in]; linarith [hnf, hnd, abs_nonneg c]) (by positivity))
  have hdlp_bd : d_lp_norm ≤ Vt ^ (1 / 2 : ℝ) * D_in :=
    hdlp.trans (mul_le_mul_of_nonneg_left
      (by dsimp [D_in]; linarith [hnf, hnb, abs_nonneg c]) (by positivity))
  have hEll_bd : |ℓ| ≤ C_ell * D_in := by
    refine hEll.trans ?_
    have hMul : Vt ^ (1 / 2 : ℝ) * F_lp_norm + Vw ^ (1 / 2 : ℝ) * b_lp_norm ≤
        (Vt ^ (1 / 2 : ℝ) * Vt ^ (1 / 2 : ℝ) * (1 + η) +
          Vw ^ (1 / 2 : ℝ) * Vw ^ (1 / 2 : ℝ)) * D_in := by
      calc Vt ^ (1 / 2 : ℝ) * F_lp_norm + Vw ^ (1 / 2 : ℝ) * b_lp_norm
          ≤ Vt ^ (1 / 2 : ℝ) * (Vt ^ (1 / 2 : ℝ) * ((1 + η) * D_in)) +
              Vw ^ (1 / 2 : ℝ) * (Vw ^ (1 / 2 : ℝ) * D_in) :=
            add_le_add (mul_le_mul_of_nonneg_left hFlp_bd (by positivity))
              (mul_le_mul_of_nonneg_left hblp_bd (by positivity))
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hMul (inv_nonneg.mpr hVtPos.le)).trans
      (by rw [hC_ell]; ring_nf; exact le_rfl)
  have hx_bd : x_norm ≤ C_x * D_in := by
    calc x_norm
        ≤ (F_lp_norm + b_lp_norm) + (d_lp_norm + |c|) := hx
      _ ≤ (Vt ^ (1 / 2 : ℝ) * ((1 + η) * D_in) + Vw ^ (1 / 2 : ℝ) * D_in) +
            (Vt ^ (1 / 2 : ℝ) * D_in + D_in) :=
          add_le_add (add_le_add hFlp_bd hblp_bd)
            (add_le_add hdlp_bd (by dsimp [D_in]; linarith [hnf, hnd, hnb]))
      _ = C_x * D_in := by rw [hC_x]; ring
  have hU_l2 : u_l2 ≤ C_s * (C_x * D_in) :=
    hU.trans (mul_le_mul_of_nonneg_left hx_bd hCs)
  have hP_l2 : p_l2 ≤ C_s * (C_x * D_in) :=
    hP.trans (mul_le_mul_of_nonneg_left hx_bd hCs)
  have hFweak_bd : f_weak_norm ≤ ((1 + η) + C_ell) * D_in := by
    calc f_weak_norm ≤ F_norm + |ℓ| := hFw
      _ ≤ (1 + η) * D_in + C_ell * D_in := add_le_add hF_bd hEll_bd
      _ = ((1 + η) + C_ell) * D_in := by ring
  have hBuBp : Bu + Bp ≤ C5 * (((1 + η) + C_ell + 1 + 2 * C_s * C_x) * D_in) := by
    refine hEst5.trans (mul_le_mul_of_nonneg_left ?_ hC5)
    calc f_weak_norm + 0 + nd + nb + u_l2 + p_l2
        ≤ ((1 + η) + C_ell) * D_in + 0 + D_in + 0 + (C_s * (C_x * D_in)) +
            (C_s * (C_x * D_in)) := by
          have hndnb : nd + nb ≤ D_in := by dsimp [D_in]; linarith [hnf, abs_nonneg c]
          linarith [hFweak_bd, hndnb, hU_l2, hP_l2]
      _ = ((1 + η) + C_ell + 1 + 2 * C_s * C_x) * D_in := by ring
  calc u_cls_norm + p_cls_norm + |ℓ|
      ≤ (Bu + Bp) + |ℓ| := add_le_add (add_le_add huCls hpCls) le_rfl
    _ ≤ C5 * (((1 + η) + C_ell + 1 + 2 * C_s * C_x) * D_in) + C_ell * D_in :=
        add_le_add hBuBp hEll_bd
    _ = C_tot * D_in := by rw [hC_tot]; ring
    _ ≤ max C_tot 0 * D_in := mul_le_mul_of_nonneg_right (le_max_left _ _) hDin

private lemma classical_of_tubeWeak_solution {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh2 : ContDiff ℝ 2 (liftCircle L h)) (hh1 : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) {η : ℝ}
    {f u_fn u_cls : Velocity L} {G_fn : PeriodicSpace L → Tensor}
    {p_fn p_cls d : Pressure L} {b : PeriodicSpace L → Cartesian} {c ℓ : ℝ}
    {gradD : Velocity L}
    (hGradEq : EqOn (liftField L gradD) (gradientWithin (liftField L d) (liftedTube h)) (liftedTube h))
    (hGradCont : ContinuousOn (liftField L gradD) (liftedClosedTube h))
    (hd1 : ContDiffOn ℝ 1 (liftField L d) (liftedTube h))
    (hdContTube : ContinuousOn (liftField L d) (liftedTube h))
    (hfContClosed : ContinuousOn (liftField L f) (liftedClosedTube h))
    (hbContWall : ContinuousOn (wallPullback L h b) univ)
    (hu2 : ContDiffOn ℝ 2 (liftField L u_cls) (liftedTube h))
    (hu1 : ContDiffOn ℝ 1 (liftField L u_cls) (liftedClosedTube h))
    (hp1 : ContDiffOn ℝ 1 (liftField L p_cls) (liftedTube h))
    (hp0 : ContinuousOn (liftField L p_cls) (liftedClosedTube h))
    (huEquiv : VelocityO2EquivariantOn (closure (tube h)) u_cls)
    (hpInv : ScalarO2InvariantOn (closure (tube h)) p_cls)
    (huAE : liftField L u_cls =ᵐ[volume.restrict (liftedTube h)] liftField L u_fn)
    (hpAE : liftField L p_cls =ᵐ[volume.restrict (liftedTube h)] liftField L p_fn)
    (hTubeWeak : TubeWeakSolution η h u_fn G_fn p_fn
      (fun q ↦ (f + (-η) • gradD) q + ℓ • EuclideanSpace.single 2 1) 0 d b)
    (hAxFn : (∫ x in fundamentalTube h, liftField L u_fn x 2) = c) :
    IsAugmentedStokesSolution η h f d b c u_cls p_cls ℓ := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  have hG_ae_fderiv : liftField L G_fn =ᵐ[volume.restrict (fundamentalTube h)]
      fderivWithin ℝ (liftField L u_cls) (liftedTube h) :=
    fderivWithin_eq_ae_fundamentalTube_of_weakDerivative hh1 hp huAE
      hTubeWeak.weakGradient hTubeWeak.gradient_memLp hu1
  have hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x) = liftField L d x :=
    divergence_of_ae_fundamentalTube hc hp hu2 hdContTube hG_ae_fderiv hTubeWeak.divergence
  let f_tot : Velocity L := fun q ↦ f q + ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hfTotCont : ContinuousOn (liftField L f_tot) (liftedClosedTube h) :=
    hfContClosed.add continuousOn_const
  let f_weak : Velocity L := fun q ↦ (f + (-η) • gradD) q + ℓ • EuclideanSpace.single 2 1
  have hfWeakEq : ∀ x ∈ liftedTube h,
      liftField L f_weak x = liftField L f_tot x - η • liftField L gradD x := by
    intro x _
    change (f (periodicProjection L x) + (-η) • gradD (periodicProjection L x)) +
        ℓ • EuclideanSpace.single 2 1 =
      (f (periodicProjection L x) + ℓ • EuclideanSpace.single 2 1) -
        η • gradD (periodicProjection L x)
    simp [neg_smul]
    abel
  have hWeakStrong : ∀ ψ : PeriodicSpace L → Cartesian, ContDiff ℝ ∞ (liftField L ψ) →
      (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p_cls x)
              (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
            (fderiv ℝ (liftField L ψ) x)) =
        (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • liftField L gradD x,
            liftField L ψ x⟫_ℝ) +
          tubeWallPairing L h (liftField L b) (liftField L ψ) := by
    intro ψ hψ
    have hM := hTubeWeak.momentum ψ hψ
    have hpAE_fund : liftField L p_cls =ᵐ[volume.restrict (fundamentalTube h)] liftField L p_fn :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hpAE
    have hLHS : (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p_cls x)
              (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
            (fderiv ℝ (liftField L ψ) x)) =
        ∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p_fn x) (liftField L G_fn x) + liftField L 0 x)
            (fderiv ℝ (liftField L ψ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hpAE_fund, hG_ae_fderiv] with x hxP hxG
      have h0 : liftField L (0 : PeriodicSpace L → Tensor) x = 0 := rfl
      rw [hxP, ← hxG, h0, add_zero]
    have hRHS : (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • liftField L gradD x,
          liftField L ψ x⟫_ℝ) =
        ∫ x in fundamentalTube h, ⟪liftField L f_weak x, liftField L ψ x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc)] with x hx
      rw [hfWeakEq x hx.1]
    rw [hLHS, hRHS]
    exact hM
  have hWeakMom : ∀ ψ : PeriodicSpace L → Cartesian, ContDiff ℝ ∞ (liftField L ψ) →
      (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p_cls x)
              (fderivWithin ℝ (liftField L u_cls) (liftedTube h) x))
            (fderiv ℝ (liftField L ψ) x)) =
        (∫ x in fundamentalTube h,
            ⟪liftField L f_tot x - η • gradientWithin (liftField L d) (liftedTube h) x,
              liftField L ψ x⟫_ℝ) +
          tubeWallPairing L h (liftField L b) (liftField L ψ) := by
    intro ψ hψ
    have hW := hWeakStrong ψ hψ
    have hRHS : (∫ x in fundamentalTube h,
          ⟪liftField L f_tot x - η • gradientWithin (liftField L d) (liftedTube h) x,
            liftField L ψ x⟫_ℝ) =
        ∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • liftField L gradD x,
          liftField L ψ x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc)] with x hx
      rw [hGradEq hx.1]
    rw [hRHS]
    exact hW
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u_cls) (liftedTube h) x +
        gradientWithin (liftField L p_cls) (liftedTube h) x = liftField L f_tot x :=
    momentum_of_weak hh2 hp η hu2 hp1 hd1 (hfTotCont.mono subset_liftedClosedTube) hIncomp hWeakMom
  have hTrac : ∀ x ∈ liftedSurface h,
      stress η (liftField L p_cls x) (fderivWithin ℝ (liftField L u_cls) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L b x :=
    traction_of_weak_and_momentum hh2 hp η hu2 hu1 hp1 hp0 hd1 hGradCont
      (fun x hx ↦ (hGradEq hx).symm) hfTotCont hMom hIncomp hbContWall hWeakStrong
  have hAx : (∫ x in fundamentalTube h, liftField L u_cls x 2) = c := by
    have hAE_fund := ae_restrict_of_ae_restrict_of_subset (fun _ (hx : _ ∈ fundamentalTube h) ↦ hx.1)
      huAE
    calc (∫ x in fundamentalTube h, liftField L u_cls x 2)
        = ∫ x in fundamentalTube h, liftField L u_fn x 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hAE_fund] with x hx
          rw [hx]
      _ = c := hAxFn
  exact ⟨hu2, hu1, hp1, hp0, huEquiv, hpInv, hMom, hIncomp, hTrac, hAx⟩

set_option synthInstance.maxHeartbeats 1000000 in
private lemma actualWeakInverse_norm_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (hh2 : ContDiff ℝ 2 (liftCircle L h))
    (S : (equivariantTractionLoads (actualOrthogonalAveraging hc).toPeriodicAveraging
            (periodicWallTrace hc (hh2.of_le (by norm_num)) hp) ×
          FixedDatum (actualOrthogonalAveraging hc).toPeriodicAveraging) →L[ℝ]
        (fixedVelocity (actualOrthogonalAveraging hc).toPeriodicAveraging ×
          FixedDatum (actualOrthogonalAveraging hc).toPeriodicAveraging))
    (x : equivariantTractionLoads (actualOrthogonalAveraging hc).toPeriodicAveraging
            (periodicWallTrace hc (hh2.of_le (by norm_num)) hp) ×
          FixedDatum (actualOrthogonalAveraging hc).toPeriodicAveraging) :
    ‖S x‖ ≤ ‖S‖ * ‖x‖ := by
  let instE : NormedSpace ℝ (equivariantTractionLoads (actualOrthogonalAveraging hc).toPeriodicAveraging
      (periodicWallTrace hc (hh2.of_le (by norm_num)) hp) ×
      FixedDatum (actualOrthogonalAveraging hc).toPeriodicAveraging) := inferInstance
  let instF : NormedSpace ℝ (↥(fixedVelocity (actualOrthogonalAveraging hc).toPeriodicAveraging) ×
      FixedDatum (actualOrthogonalAveraging hc).toPeriodicAveraging) := inferInstance
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ _ _ _ _ _ _ instE instF (RingHom.id ℝ) _ S x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 1000000 in
private lemma exists_augmentedStokesSolution_of_inputs
    (h5 : AppA.Lemma05Statement.statement)
    (L : ℝ) [Fact (0 < L)] (η : ℝ) (hη : 0 < η)
    (m : ℕ) (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1)
    (h : HolderProfile L (m + 3) ν) (hp : ∀ z, 0 < h z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Velocity L) (d : Pressure L) (b : PeriodicSpace L → Cartesian) (c : ℝ),
        HasClosedTubeHolder L h m ν f → VelocityO2EquivariantOn (closure (tube h)) f →
        HasClosedTubeHolder L h (m + 1) ν d → ScalarO2InvariantOn (closure (tube h)) d →
        HasWallHolder L h (m + 1) ν b → VelocityO2EquivariantOn (surface h) b →
        ∃ (u : Velocity L) (p : Pressure L) (ℓ : ℝ),
          HasClosedTubeHolder L h (m + 2) ν u ∧
          HasClosedTubeHolder L h (m + 1) ν p ∧
          IsAugmentedStokesSolution η h f d b c u p ℓ ∧
          closedTubeHolderNorm L h (m + 2) ν u +
            closedTubeHolderNorm L h (m + 1) ν p + |ℓ| ≤
            C * (closedTubeHolderNorm L h m ν f +
              closedTubeHolderNorm L h (m + 1) ν d +
              wallHolderNorm L h (m + 1) ν b + |c|) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hh3 : ContDiff ℝ (↑(m + 3)) (liftCircle L h.val) := h.property.1
  have hh2 : ContDiff ℝ 2 (liftCircle L h.val) :=
    hh3.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh2.of_le (by norm_num)
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  let A := (actualOrthogonalAveraging hc).toPeriodicAveraging
  let T := periodicWallTrace hc hh1 hp
  obtain ⟨S, hS⟩ := exists_actualPeriodicWeakInverse hc hη hp hh2
  obtain ⟨Jh, Kh, hBudH⟩ := exists_holderBudget_of_periodic_contDiffSucc hL hν0.le hν1.le
    (max 2 (m + 2)) (hh3.of_le (by
      have hMax : max 2 (m + 2) + 1 = m + 3 := by omega
      rw [← hMax]; rfl)) (liftCircle_periodic h.val)
  obtain ⟨C5, hC5_nn, hC5⟩ := h5.1 η ν hη hν0 hν1 (m + 1) L h Jh hp ⟨Kh, hBudH⟩
  have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  have : IsFiniteMeasure (periodicWallMeasure h) := isFiniteMeasure_periodicWallMeasure hh1 hp
  let Vt : ℝ := (volume.restrict (tube h)).real univ
  let Vw : ℝ := (periodicWallMeasure h).real univ
  have hVtPos : 0 < Vt := tube_real_measure_pos hc hp
  have hVwNn : 0 ≤ Vw := ENNReal.toReal_nonneg
  let C_ell : ℝ := Vt⁻¹ * (Vt ^ (1 / 2 : ℝ) * Vt ^ (1 / 2 : ℝ) * (1 + η) +
    Vw ^ (1 / 2 : ℝ) * Vw ^ (1 / 2 : ℝ))
  let C_x : ℝ := Vt ^ (1 / 2 : ℝ) * (1 + η) + Vw ^ (1 / 2 : ℝ) + Vt ^ (1 / 2 : ℝ) + 1
  let C_tot : ℝ := C5 * ((1 + η) + C_ell + 1 + 2 * ‖S‖ * C_x) + C_ell
  refine ⟨max C_tot 0, le_max_right _ _, ?_⟩
  intro f d b c hf hfEq hd hdInv hb hbEq
  obtain ⟨gradD, hGradEq, hGradCont, hGradHas, hGradNorm, hGradEquiv⟩ :=
    exists_gradD_of_hasClosedTubeHolder hc hp hd hdInv
  let F : Velocity L := f + (-η) • gradD
  obtain ⟨hFHas, hFNorm⟩ := hasClosedTubeHolder_add_smul (-η) hf hGradHas
  have hFEquiv : VelocityO2EquivariantOn (closure (tube h)) F :=
    velocityO2EquivariantOn_add_smul (-η) hfEq hGradEquiv
  obtain ⟨F_lp, hF_ae, hF_lp_norm⟩ := exists_bulkLp_of_hasClosedTubeHolder hc hp hFHas
  obtain ⟨b_lp, hb_ae, hb_lp_norm⟩ := exists_wallLp_of_hasWallHolder hh1 hp hb
  obtain ⟨d_lp, hd_ae, hd_lp_norm⟩ := exists_bulkLp_of_hasClosedTubeHolder hc hp hd
  have hFAE_equiv : VelocityEquivariantAE h F_lp :=
    (velocityEquivariantAE_of_o2 hc hFEquiv).congr hc hF_ae.symm
  obtain ⟨hbR, hbS⟩ := wall_o2_ae_of_equivariant hc hh1 hp hb_ae hbEq
  have hLoadMem : (F_lp, b_lp) ∈ equivariantTractionLoads A T :=
    mem_equivariantTractionLoads_of_geometric hc hh1 hp F_lp b_lp hFAE_equiv hbR hbS
  have hdMem : d_lp ∈ fixedPressure A :=
    (mem_fixedPressure_actualAveraging_iff hc d_lp).mpr
      ((scalarInvariantAE_of_o2 hc hdInv).congr hc hd_ae.symm)
  let x_dat : equivariantTractionLoads A T × FixedDatum A :=
    (⟨(F_lp, b_lp), hLoadMem⟩, WithLp.toLp 2 (⟨d_lp, hdMem⟩, c))
  obtain ⟨hw, hwVelAE, hwPresAE, hEllEq, _⟩ := hS x_dat
  let w := S x_dat
  have hW_bd : ‖w‖ ≤ ‖S‖ * ‖x_dat‖ := actualWeakInverse_norm_le hc hp hh2 S x_dat
  let u_fn : Velocity L := ((w.1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst
  let G_fn : PeriodicSpace L → Tensor := fun q ↦
    gradientOperator (((w.1 : periodicH1Graph hc) : PeriodicSobolevJet h).snd q)
  let p_fn : Pressure L := (w.2.fst : PeriodicSourceLp h)
  let ℓ : ℝ := w.2.snd
  let f_weak : Velocity L := fun q ↦ F q + ℓ • EuclideanSpace.single 2 1
  have hbContWall : ContinuousOn (wallPullback L h b) univ := by
    rcases id hb with ⟨Jb, _⟩
    have hCont : ContinuousOn Jb.value (closure univ) :=
      (continuous_eval_const Fin.elim0).comp_continuousOn (Jb.continuous 0 (Nat.zero_le _))
    exact (hCont.mono subset_closure).congr fun p hpU ↦ by
      change wallPullback L h b p = Jb.jet 0 p Fin.elim0
      rw [Jb.agree 0 (Nat.zero_le _) hpU, iteratedFDerivWithin_zero_apply]
  have hbContPull : ContinuousOn (fun p : ℝ × ℝ ↦ liftField L b (wallParam (liftCircle L h) p.1 p.2))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) := hbContWall.mono (subset_univ _)
  have hTubeWeak : TubeWeakSolution η h u_fn G_fn p_fn f_weak 0 d b :=
    tubeWeakSolution_of_periodicWeakTraction hc hh1 hp A T η hF_ae hb_ae hbContPull
      (d_dat := x_dat.2) hd_ae hw
  obtain ⟨hFweakHas, hFweakNorm⟩ :=
    hasClosedTubeHolder_add_const hc (ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) hFHas
  have hFweakHolder : HolderData (liftedTube h) (liftField L f_weak) m ν
      (closedTubeHolderNorm L h m ν f_weak) := holderData_of_hasClosedTubeHolder hFweakHas
  have hForce : ForceBound (liftedTube h) ν (liftField L f_weak)
      (closedTubeHolderNorm L h m ν f_weak) (m + 1) :=
    forceBound_of_holderData hFweakHolder
  have hZeroHolder : HolderData (liftedTube h) (liftField L (0 : PeriodicSpace L → Tensor))
      (m + 1) ν 0 := holderData_zero (isOpen_liftedTube hc) (m + 1) hν0
  have hdHolder : HolderData (liftedTube h) (liftField L d) (m + 1) ν
      (closedTubeHolderNorm L h (m + 1) ν d) := holderData_of_hasClosedTubeHolder hd
  have hbHolder : HolderData (univ : Set Transverse) (liftField L b ∘ tubeWallPoint L h)
      (m + 1) ν (wallHolderNorm L h (m + 1) ν b) := holderData_wall_of_hasWallHolder hν0.le hb
  obtain ⟨ur, pr, Bu, Bp, hurAE, hprAE, hurData, hprData, hEst5, _⟩ :=
    hC5 u_fn G_fn p_fn f_weak 0 d b (closedTubeHolderNorm L h m ν f_weak) 0
      (closedTubeHolderNorm L h (m + 1) ν d) (wallHolderNorm L h (m + 1) ν b)
      hTubeWeak hForce hZeroHolder hdHolder hbHolder
  obtain ⟨u_cls, huHas, huNorm, huAE, huMeas, Ju_cls, hJuVal⟩ :=
    holderData_transport hc hp hurAE hurData
  obtain ⟨p_cls, hpHas, hpNorm, hpAE, hpMeas, Jp_cls, hJpVal⟩ :=
    holderData_transport hc hp hprAE hprData
  have hu1 : ContDiffOn ℝ 1 (liftField L u_cls) (liftedClosedTube h) :=
    contDiffOn_one_of_closedPatchJets hc hh1 hp (by omega) Ju_cls hJuVal
  have hu2 : ContDiffOn ℝ 2 (liftField L u_cls) (liftedTube h) :=
    Ju_cls.contDiffOn.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hp1 : ContDiffOn ℝ 1 (liftField L p_cls) (liftedTube h) :=
    Jp_cls.contDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hp0 : ContinuousOn (liftField L p_cls) (liftedClosedTube h) :=
    continuousOn_liftedClosedTube_of_hasClosedTubeHolder hc hp hpHas
  have huEquiv : VelocityO2EquivariantOn (closure (tube h)) u_cls := by
    refine velocityO2EquivariantOn_of_ae_continuous hc hp hu1.continuousOn ?_
    have hEqTube := ae_tube_of_ae_liftedTube hc huMeas
      (Lp.stronglyMeasurable _).measurable huAE
    exact hwVelAE.congr hc hEqTube.symm
  have hpInv : ScalarO2InvariantOn (closure (tube h)) p_cls := by
    refine scalarO2InvariantOn_of_ae_continuous hc hp hp0 ?_
    have hEqTube := ae_tube_of_ae_liftedTube hc hpMeas
      (Lp.stronglyMeasurable _).measurable hpAE
    exact hwPresAE.congr hc hEqTube.symm
  have hAxFn : (∫ x in fundamentalTube h, liftField L u_fn x 2) = c := by
    have hAxCon : (∫ x in tube h, u_fn x 2) = c := by
      have hC := congrArg (fun d : FixedDatum A ↦ d.snd) hw.1
      rw [fixedConstraint_snd, periodicAxialIntegral_apply] at hC
      exact hC
    have hIntU : Integrable (fun q ↦ u_fn q 2) (volume.restrict (tube h)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
        (Lp.memLp ((w.1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst)).integrable
        one_le_two).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (integral_periodicProjection_tube hc hIntU).symm.trans hAxCon
  rcases id hd with ⟨Jd, _⟩
  have hd1 : ContDiffOn ℝ 1 (liftField L d) (liftedTube h) :=
    Jd.contDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hdContTube : ContinuousOn (liftField L d) (liftedTube h) :=
    (continuousOn_liftedClosedTube_of_hasClosedTubeHolder hc hp hd).mono subset_liftedClosedTube
  have hfContClosed : ContinuousOn (liftField L f) (liftedClosedTube h) :=
    continuousOn_liftedClosedTube_of_hasClosedTubeHolder hc hp hf
  have hSol : IsAugmentedStokesSolution η h f d b c u_cls p_cls ℓ :=
    classical_of_tubeWeak_solution hh2 hh1 hp hGradEq hGradCont hd1 hdContTube hfContClosed
      hbContWall hu2 hu1 hp1 hp0 huEquiv hpInv huAE hpAE hTubeWeak hAxFn
  refine ⟨u_cls, p_cls, ℓ, huHas, hpHas, hSol, ?_⟩
  have hU_eq : l2Norm (fundamentalTube h) (liftField L u_fn) =
      ‖((w.1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst‖ :=
    l2Norm_fundamentalTube_eq_lp hc ((w.1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst
  have hP_eq : l2Norm (fundamentalTube h) (liftField L p_fn) =
      ‖(w.2.fst : PeriodicSourceLp h)‖ :=
    l2Norm_fundamentalTube_eq_lp hc (w.2.fst : PeriodicSourceLp h)
  have hU_bd : l2Norm (fundamentalTube h) (liftField L u_fn) ≤ ‖S‖ * ‖x_dat‖ := by
    rw [hU_eq]
    exact (norm_periodicSobolevJet_fst_le _).trans ((le_max_left ‖w.1‖ ‖w.2‖).trans hW_bd)
  have hP_bd : l2Norm (fundamentalTube h) (liftField L p_fn) ≤ ‖S‖ * ‖x_dat‖ := by
    rw [hP_eq]
    exact (norm_fixedDatum_fst_le w.2).trans ((le_max_right ‖w.1‖ ‖w.2‖).trans hW_bd)
  have hF_norm' : closedTubeHolderNorm L h m ν F ≤
      closedTubeHolderNorm L h m ν f + η * closedTubeHolderNorm L h (m + 1) ν d := by
    calc closedTubeHolderNorm L h m ν F
        ≤ closedTubeHolderNorm L h m ν f + |-η| * closedTubeHolderNorm L h m ν gradD := hFNorm
      _ = closedTubeHolderNorm L h m ν f + η * closedTubeHolderNorm L h m ν gradD := by
          rw [abs_neg, abs_of_pos hη]
      _ ≤ closedTubeHolderNorm L h m ν f + η * closedTubeHolderNorm L h (m + 1) ν d :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hGradNorm hη.le)
  have hEll' : |ℓ| ≤ Vt⁻¹ * (Vt ^ (1 / 2 : ℝ) * ‖F_lp‖ + Vw ^ (1 / 2 : ℝ) * ‖b_lp‖) := by
    change |w.2.snd| ≤ _
    rw [hEllEq, abs_div, abs_neg, abs_of_pos hVtPos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (abs_integral_coord_le_lp F_lp)
        (abs_integral_coord_le_lp b_lp))) (inv_nonneg.mpr hVtPos.le)
  have hx' : ‖x_dat‖ ≤ (‖F_lp‖ + ‖b_lp‖) + (‖d_lp‖ + |c|) := by
    have h1 : ‖(x_dat.1 : PeriodicBulkLp h × PeriodicWallLp h)‖ ≤ ‖F_lp‖ + ‖b_lp‖ :=
      max_le_add_of_nonneg (norm_nonneg F_lp) (norm_nonneg b_lp)
    have h2 : ‖x_dat.2‖ ≤ ‖d_lp‖ + |c| := norm_fixedDatum_le A ⟨d_lp, hdMem⟩ c
    exact (max_le_add_of_nonneg (norm_nonneg x_dat.1) (norm_nonneg x_dat.2)).trans (add_le_add h1 h2)
  have hFw' : closedTubeHolderNorm L h m ν f_weak ≤ closedTubeHolderNorm L h m ν F + |ℓ| := by
    have hE2 : ‖ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = |ℓ| := by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    simpa only [hE2] using hFweakNorm
  exact norm_bound_of_augmented hη C5 C_ell C_x C_tot ‖S‖ Vt Vw
    (closedTubeHolderNorm L h m ν f) (closedTubeHolderNorm L h (m + 1) ν d)
    (wallHolderNorm L h (m + 1) ν b) c (closedTubeHolderNorm L h m ν F) ℓ Bu Bp
    (l2Norm (fundamentalTube h) (liftField L u_fn))
    (l2Norm (fundamentalTube h) (liftField L p_fn))
    ‖F_lp‖ ‖b_lp‖ ‖d_lp‖ ‖x_dat‖
    (closedTubeHolderNorm L h (m + 2) ν u_cls)
    (closedTubeHolderNorm L h (m + 1) ν p_cls)
    (closedTubeHolderNorm L h m ν f_weak)
    hC5_nn hVtPos hVwNn (norm_nonneg S)
    (closedTubeHolderNorm_nonneg f) (closedTubeHolderNorm_nonneg d) (wallHolderNorm_nonneg b)
    rfl rfl rfl hF_norm' hF_lp_norm hb_lp_norm hd_lp_norm hEll' hx' hU_bd hP_bd hFw' hEst5 huNorm hpNorm

private lemma integrableOn_coord_fundamentalTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {u : Velocity L}
    (huCont : ContinuousOn (liftField L u) (liftedClosedTube h)) :
    IntegrableOn (fun x ↦ liftField L u x 2) (fundamentalTube h) volume := by
  have hL : (0 : ℝ) < L := Fact.out
  obtain ⟨h_max, hh_max⟩ := (AddCircle.compactSpace L).isCompact_univ.exists_bound_of_continuousOn
    hc.continuousOn
  let R : ℝ := max h_max 0 + L + 1
  have hFundSub : fundamentalTube h ⊆ Metric.closedBall (0 : Cartesian) R ∩ liftedClosedTube h := by
    intro x hx
    refine ⟨?_, subset_liftedClosedTube hx.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxHor : ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) := hx.1
    have hxH : liftCircle L h (x 2) ≤ max h_max 0 :=
      (le_abs_self _ |>.trans (hh_max (x 2 : AddCircle L) (mem_univ _))).trans (le_max_left _ _)
    have hxZ : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hSq : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ (‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2|) ^ 2 := by
      have hHorSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [add_sq, hHorSq, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1]), abs_nonneg (x 2)]
    have hNormLe : ‖x‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      exact ⟨add_nonneg (norm_nonneg _) (abs_nonneg _), hSq⟩
    linarith [hxHor, hxH, hxZ, hNormLe]
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Cartesian) R).inter_right
    (isClosed_closure.preimage (continuous_periodicProjection L))).exists_bound_of_continuousOn
    (huCont.mono inter_subset_right)
  have hFin : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := by
    have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
    have hPres := measurePreserving_periodicProjection_tube hc
    exact ⟨by
      have hF := (isFiniteMeasure_restrict_periodicTube hc).measure_univ_lt_top
      rwa [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ,
        Set.preimage_univ] at hF⟩
  have hAESM : AEStronglyMeasurable (fun x ↦ liftField L u x 2)
      (volume.restrict (fundamentalTube h)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).continuous.comp_continuousOn
      (huCont.mono fun x hx ↦ subset_liftedClosedTube hx.1)).aestronglyMeasurable
      (measurableSet_fundamentalTube hc)
  refine (MemLp.of_bound hAESM M ?_).integrable one_le_two
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc)] with x hx
  exact (PiLp.norm_apply_le (liftField L u x) 2).trans (hM x (hFundSub hx))

private lemma isAugmentedStokesSolution_add {L : ℝ} [Fact (0 < L)] {η : ℝ}
    {h : AddCircle L → ℝ} (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {f₁ f₂ : Velocity L} {d₁ d₂ : Pressure L} {b₁ b₂ : PeriodicSpace L → Cartesian}
    {c₁ c₂ : ℝ} {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L} {ℓ₁ ℓ₂ : ℝ}
    (h1 : IsAugmentedStokesSolution η h f₁ d₁ b₁ c₁ u₁ p₁ ℓ₁)
    (h2 : IsAugmentedStokesSolution η h f₂ d₂ b₂ c₂ u₂ p₂ ℓ₂) :
    IsAugmentedStokesSolution η h (f₁ + f₂) (d₁ + d₂) (b₁ + b₂) (c₁ + c₂)
      (u₁ + u₂) (p₁ + p₂) (ℓ₁ + ℓ₂) := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  have hLiftU : liftField L (u₁ + u₂) = liftField L u₁ + liftField L u₂ := rfl
  have hLiftP : liftField L (p₁ + p₂) = liftField L p₁ + liftField L p₂ := rfl
  have huEquiv : VelocityO2EquivariantOn (closure (tube h)) (u₁ + u₂) := by
    have hE := velocityO2EquivariantOn_add_smul 1 h1.velocityEquivariant h2.velocityEquivariant
    rwa [one_smul] at hE
  have hpInv : ScalarO2InvariantOn (closure (tube h)) (p₁ + p₂) := by
    intro x hx
    refine ⟨fun θ ↦ ?_, ?_⟩
    · change p₁ (rotateTransverse θ x.1, x.2) + p₂ (rotateTransverse θ x.1, x.2) = p₁ x + p₂ x
      rw [(h1.pressureInvariant x hx).1 θ, (h2.pressureInvariant x hx).1 θ]
    · change p₁ (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) + p₂ (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) =
        p₁ x + p₂ x
      rw [(h1.pressureInvariant x hx).2, (h2.pressureInvariant x hx).2]
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L (u₁ + u₂)) (liftedTube h) x +
        gradientWithin (liftField L (p₁ + p₂)) (liftedTube h) x =
        liftField L (f₁ + f₂) x + (ℓ₁ + ℓ₂) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro x hx
    have hLapEq : InnerProductSpace.laplacianWithin (liftField L (u₁ + u₂)) (liftedTube h) x =
        InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x +
          InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x := by
      have h1At := h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)
      have h2At := h2.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)
      have hDiff (v : Cartesian → Cartesian) (hv : ContDiffAt ℝ 2 v x) :
          InnerProductSpace.laplacianWithin v (liftedTube h) x =
            ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) := by
        rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis v
          hOpenU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hx, EuclideanSpace.basisFun_apply]
        simp [iteratedFDeriv_two_apply]
      have h0 := hDiff (liftField L u₁ + liftField L u₂) (h1At.add h2At)
      have h1' := hDiff (liftField L u₁) h1At
      have h2' := hDiff (liftField L u₂) h2At
      rw [hLiftU, h0, h1', h2', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hD2 : fderiv ℝ (fderiv ℝ (liftField L u₁ + liftField L u₂)) x =
          fderiv ℝ (fderiv ℝ (liftField L u₁)) x + fderiv ℝ (fderiv ℝ (liftField L u₂)) x := by
        have hD1 : fderiv ℝ (liftField L u₁ + liftField L u₂) =ᶠ[𝓝 x]
            fderiv ℝ (liftField L u₁) + fderiv ℝ (liftField L u₂) := by
          filter_upwards [hOpenU.mem_nhds hx] with y hy
          have hA1 := (h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
          have hA2 := (h2.velocityInterior.contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
          exact fderiv_add hA1 hA2
        rw [hD1.fderiv_eq]
        exact fderiv_add ((h1At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
          ((h2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      rw [hD2]; simp
    have hGradEq : gradientWithin (liftField L (p₁ + p₂)) (liftedTube h) x =
        gradientWithin (liftField L p₁) (liftedTube h) x +
          gradientWithin (liftField L p₂) (liftedTube h) x := by
      unfold gradientWithin
      have hD1 : DifferentiableAt ℝ (liftField L p₁) x :=
        (h1.pressureInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
      have hD2 : DifferentiableAt ℝ (liftField L p₂) x :=
        (h2.pressureInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
      rw [hLiftP, fderivWithin_of_isOpen hOpenU hx, fderivWithin_of_isOpen hOpenU hx,
        fderivWithin_of_isOpen hOpenU hx, fderiv_add hD1 hD2, map_add]
    rw [hLapEq, hGradEq, smul_add]
    have hM1 := h1.momentum x hx
    have hM2 := h2.momentum x hx
    calc ((-η) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x +
            (-η) • InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x) +
            (gradientWithin (liftField L p₁) (liftedTube h) x +
              gradientWithin (liftField L p₂) (liftedTube h) x)
        = ((-η) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x +
            gradientWithin (liftField L p₁) (liftedTube h) x) +
          ((-η) • InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x +
            gradientWithin (liftField L p₂) (liftedTube h) x) := by module
      _ = (liftField L f₁ x + ℓ₁ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
          (liftField L f₂ x + ℓ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by rw [hM1, hM2]
      _ = liftField L (f₁ + f₂) x + (ℓ₁ + ℓ₂) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
          change (liftField L f₁ x + ℓ₁ • EuclideanSpace.single 2 1) +
            (liftField L f₂ x + ℓ₂ • EuclideanSpace.single 2 1) =
            (liftField L f₁ x + liftField L f₂ x) + (ℓ₁ + ℓ₂) • EuclideanSpace.single 2 1
          module
  have hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L (u₁ + u₂)) (liftedTube h) x) =
        liftField L (d₁ + d₂) x := by
    intro x hx
    have hD1 := (h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hD2 := (h2.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    rw [hLiftU, fderivWithin_of_isOpen hOpenU hx, fderiv_add hD1 hD2]
    have hDivAdd : divergenceOf (fderiv ℝ (liftField L u₁) x + fderiv ℝ (liftField L u₂) x) =
        divergenceOf (fderiv ℝ (liftField L u₁) x) + divergenceOf (fderiv ℝ (liftField L u₂) x) := by
      unfold divergenceOf; simp [Finset.sum_add_distrib]
    rw [hDivAdd, ← fderivWithin_of_isOpen hOpenU hx, ← fderivWithin_of_isOpen hOpenU hx,
      h1.incompressible x hx, h2.incompressible x hx]
    rfl
  have hTraction : ∀ x ∈ liftedSurface h,
      stress η (liftField L (p₁ + p₂) x)
        (fderivWithin ℝ (liftField L (u₁ + u₂)) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L (b₁ + b₂) x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h := frontier_subset_closure hx
    have hD1 := h1.velocityClosure.differentiableOn one_ne_zero x hxCl
    have hD2 := h2.velocityClosure.differentiableOn one_ne_zero x hxCl
    rw [hLiftU, fderivWithin_add (hUniqueCl x hxCl) hD1 hD2, hLiftP]
    have hStressAdd :
        stress η (liftField L p₁ x + liftField L p₂ x)
          (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x +
            fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x) =
        stress η (liftField L p₁ x) (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x) +
          stress η (liftField L p₂ x) (fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x) := by
      ext w i
      simp [stress, strain]
      ring
    change (stress η (liftField L p₁ x + liftField L p₂ x)
        (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x +
          fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x))
      (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L (b₁ + b₂) x
    rw [hStressAdd, add_apply, h1.traction x hx, h2.traction x hx]
    rfl
  have hAx : (∫ x in fundamentalTube h, liftField L (u₁ + u₂) x 2) = c₁ + c₂ := by
    have hInt1 := integrableOn_coord_fundamentalTube hc h1.velocityClosure.continuousOn
    have hInt2 := integrableOn_coord_fundamentalTube hc h2.velocityClosure.continuousOn
    change (∫ x in fundamentalTube h, liftField L u₁ x 2 + liftField L u₂ x 2) = c₁ + c₂
    rw [integral_add hInt1 hInt2, h1.axialIntegral, h2.axialIntegral]
  exact ⟨h1.velocityInterior.add h2.velocityInterior, h1.velocityClosure.add h2.velocityClosure,
    h1.pressureInterior.add h2.pressureInterior, h1.pressureClosure.add h2.pressureClosure,
    huEquiv, hpInv, hMom, hIncomp, hTraction, hAx⟩

private lemma velocityO2EquivariantOn_smul {L : ℝ} {s : Set (PeriodicSpace L)}
    (r : ℝ) {f : Velocity L} (hf : VelocityO2EquivariantOn s f) :
    VelocityO2EquivariantOn s (r • f) := by
  intro x hx
  refine ⟨fun θ ↦ ?_, ?_⟩
  · change r • f (rotateTransverse θ x.1, x.2) = rotateCartesian θ (r • f x)
    rw [(hf x hx).1 θ]
    ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  · change r • f (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) =
      WithLp.toLp 2 ![(r • f x) 0, -(r • f x) 1, (r • f x) 2]
    rw [(hf x hx).2]
    ext i; fin_cases i <;> simp

private lemma isAugmentedStokesSolution_smul {L : ℝ} [Fact (0 < L)] {η : ℝ}
    {h : AddCircle L → ℝ} (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (r : ℝ) {f : Velocity L} {d : Pressure L} {b : PeriodicSpace L → Cartesian}
    {c : ℝ} {u : Velocity L} {p : Pressure L} {ℓ : ℝ}
    (h1 : IsAugmentedStokesSolution η h f d b c u p ℓ) :
    IsAugmentedStokesSolution η h (r • f) (r • d) (r • b) (r * c)
      (r • u) (r • p) (r * ℓ) := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  have hLiftU : liftField L (r • u) = r • liftField L u := rfl
  have hLiftP : liftField L (r • p) = r • liftField L p := rfl
  have hpInv : ScalarO2InvariantOn (closure (tube h)) (r • p) := by
    intro x hx
    refine ⟨fun θ ↦ ?_, ?_⟩
    · change r * p (rotateTransverse θ x.1, x.2) = r * p x
      rw [(h1.pressureInvariant x hx).1 θ]
    · change r * p (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = r * p x
      rw [(h1.pressureInvariant x hx).2]
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L (r • u)) (liftedTube h) x +
        gradientWithin (liftField L (r • p)) (liftedTube h) x =
        liftField L (r • f) x + (r * ℓ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro x hx
    have hLapEq : InnerProductSpace.laplacianWithin (liftField L (r • u)) (liftedTube h) x =
        r • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x := by
      have h1At := h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)
      have hDiff (v : Cartesian → Cartesian) (hv : ContDiffAt ℝ 2 v x) :
          InnerProductSpace.laplacianWithin v (liftedTube h) x =
            ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) := by
        rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis v
          hOpenU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hx, EuclideanSpace.basisFun_apply]
        simp [iteratedFDeriv_two_apply]
      have h0 := hDiff (r • liftField L u) (h1At.const_smul r)
      have h1' := hDiff (liftField L u) h1At
      rw [hLiftU, h0, h1', Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hD2 : fderiv ℝ (fderiv ℝ (r • liftField L u)) x =
          r • fderiv ℝ (fderiv ℝ (liftField L u)) x := by
        have hD1 : fderiv ℝ (r • liftField L u) =ᶠ[𝓝 x] r • fderiv ℝ (liftField L u) := by
          filter_upwards [hOpenU.mem_nhds hx] with y hy
          have hA1 := (h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
          exact fderiv_const_smul hA1 r
        rw [hD1.fderiv_eq]
        exact fderiv_const_smul ((h1At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero) r
      rw [hD2]; simp
    have hGradEq : gradientWithin (liftField L (r • p)) (liftedTube h) x =
        r • gradientWithin (liftField L p) (liftedTube h) x := by
      unfold gradientWithin
      have hD1 : DifferentiableAt ℝ (liftField L p) x :=
        (h1.pressureInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
      rw [hLiftP, fderivWithin_of_isOpen hOpenU hx, fderivWithin_of_isOpen hOpenU hx,
        fderiv_const_smul hD1 r, map_smul]
    rw [hLapEq, hGradEq, smul_comm (-η) r]
    have hM1 := h1.momentum x hx
    calc r • (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
          r • gradientWithin (liftField L p) (liftedTube h) x
        = r • ((-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
            gradientWithin (liftField L p) (liftedTube h) x) := (smul_add _ _ _).symm
      _ = r • (liftField L f x + ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by rw [hM1]
      _ = liftField L (r • f) x + (r * ℓ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
          change r • (liftField L f x + ℓ • EuclideanSpace.single 2 1) =
            r • liftField L f x + (r * ℓ) • EuclideanSpace.single 2 1
          rw [smul_add, mul_smul]
  have hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L (r • u)) (liftedTube h) x) =
        liftField L (r • d) x := by
    intro x hx
    have hD1 := (h1.velocityInterior.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    rw [hLiftU, fderivWithin_of_isOpen hOpenU hx, fderiv_const_smul hD1 r]
    have hDivSmul : divergenceOf (r • fderiv ℝ (liftField L u) x) =
        r * divergenceOf (fderiv ℝ (liftField L u) x) := by
      unfold divergenceOf; simp [Finset.mul_sum]
    rw [hDivSmul, ← fderivWithin_of_isOpen hOpenU hx, h1.incompressible x hx]
    rfl
  have hTraction : ∀ x ∈ liftedSurface h,
      stress η (liftField L (r • p) x)
        (fderivWithin ℝ (liftField L (r • u)) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L (r • b) x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h := frontier_subset_closure hx
    have hD1 := h1.velocityClosure.differentiableOn one_ne_zero x hxCl
    rw [hLiftU, fderivWithin_const_smul (hUniqueCl x hxCl) hD1, hLiftP]
    have hStressSmul :
        stress η (r • liftField L p x)
          (r • fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) =
        r • stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) := by
      ext w i
      simp [stress, strain]
      ring
    change (stress η (r • liftField L p x)
        (r • fderivWithin ℝ (liftField L u) (liftedClosedTube h) x))
      (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L (r • b) x
    rw [hStressSmul, smul_apply, h1.traction x hx]
    rfl
  have hAx : (∫ x in fundamentalTube h, liftField L (r • u) x 2) = r * c := by
    change (∫ x in fundamentalTube h, r * liftField L u x 2) = r * c
    rw [integral_const_mul, h1.axialIntegral]
  exact ⟨h1.velocityInterior.const_smul r, h1.velocityClosure.const_smul r,
    h1.pressureInterior.const_smul r, h1.pressureClosure.const_smul r,
    velocityO2EquivariantOn_smul r h1.velocityEquivariant, hpInv, hMom, hIncomp, hTraction, hAx⟩

end HelperLemmas

theorem classicalAgreement_of_inputs : Lemma02Statement.classicalAgreementStatement := by
  intro L hL η γ hη _hγ m ν _hν0 _hν1 h hp u u' p p' _hu _hp hu1 hu2
  have hh2 : ContDiff ℝ 2 (liftCircle L h.val) :=
    h.property.1.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  exact sameStokesFields_of_classicalStokes_eq hh2 hp hη hu2 hu1

open Classical in
theorem of_inputs (h5 : AppA.Lemma05Statement.statement) : Lemma02Statement.statement := by
  intro L hL η hη m ν hν0 hν1 h hp
  have hh2 : ContDiff ℝ 2 (liftCircle L h.val) :=
    h.property.1.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh2.of_le (by norm_num)
  obtain ⟨C, hC_nn, hEx⟩ := exists_augmentedStokesSolution_of_inputs h5 L η hη m ν hν0 hν1 h hp
  let Valid (f : Velocity L) (d : Pressure L) (b : PeriodicSpace L → Cartesian) : Prop :=
    HasClosedTubeHolder L h m ν f ∧ VelocityO2EquivariantOn (closure (tube h)) f ∧
    HasClosedTubeHolder L h (m + 1) ν d ∧ ScalarO2InvariantOn (closure (tube h)) d ∧
    HasWallHolder L h (m + 1) ν b ∧ VelocityO2EquivariantOn (surface h) b
  let U : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → Velocity L :=
    fun f d b c ↦ if hV : Valid f d b then
      Classical.choose (hEx f d b c hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2)
    else 0
  let P : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → Pressure L :=
    fun f d b c ↦ if hV : Valid f d b then
      Classical.choose (Classical.choose_spec
        (hEx f d b c hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2))
    else 0
  let Λ : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → ℝ :=
    fun f d b c ↦ if hV : Valid f d b then
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hEx f d b c hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2)))
    else 0
  have hSpec {f d b c} (hV : Valid f d b) :
      HasClosedTubeHolder L h (m + 2) ν (U f d b c) ∧
      HasClosedTubeHolder L h (m + 1) ν (P f d b c) ∧
      IsAugmentedStokesSolution η h f d b c (U f d b c) (P f d b c) (Λ f d b c) ∧
      closedTubeHolderNorm L h (m + 2) ν (U f d b c) +
        closedTubeHolderNorm L h (m + 1) ν (P f d b c) + |Λ f d b c| ≤
        C * (closedTubeHolderNorm L h m ν f +
          closedTubeHolderNorm L h (m + 1) ν d +
          wallHolderNorm L h (m + 1) ν b + |c|) := by
    dsimp only [U, P, Λ]
    simp_rw [dite_eq_left hV]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hEx f d b c hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2)))
  refine ⟨C, U, P, Λ, hC_nn, ?_, ?_, ?_⟩
  · intro f d b c hf hfEq hd hdInv hb hbEq
    have hV : Valid f d b := ⟨hf, hfEq, hd, hdInv, hb, hbEq⟩
    obtain ⟨hU, hP, hSol, hBd⟩ := hSpec hV
    refine ⟨hU, hP, hSol, hBd, fun u' p' ℓ' _ _ hSol' ↦ ?_⟩
    exact sameStokesFields_of_isAugmentedStokesSolution_eq hh2 hp hη hSol' hSol
  · intro f₁ f₂ d₁ d₂ b₁ b₂ c₁ c₂ hf1 hf1Eq hf2 hf2Eq hd1 hd1Inv hd2 hd2Inv hb1 hb1Eq hb2 hb2Eq
    have hV1 : Valid f₁ d₁ b₁ := ⟨hf1, hf1Eq, hd1, hd1Inv, hb1, hb1Eq⟩
    have hV2 : Valid f₂ d₂ b₂ := ⟨hf2, hf2Eq, hd2, hd2Inv, hb2, hb2Eq⟩
    have hVS : Valid (f₁ + f₂) (d₁ + d₂) (b₁ + b₂) := by
      have hfS := (hasClosedTubeHolder_add_smul 1 hf1 hf2).1
      rw [one_smul] at hfS
      have hfSEq := velocityO2EquivariantOn_add_smul 1 hf1Eq hf2Eq
      rw [one_smul] at hfSEq
      have hdS := (hasClosedTubeHolder_add_smul 1 hd1 hd2).1
      rw [one_smul] at hdS
      have hbSEq := velocityO2EquivariantOn_add_smul 1 hb1Eq hb2Eq
      rw [one_smul] at hbSEq
      refine ⟨hfS, hfSEq, hdS, ?_, hasWallHolder_add hb1 hb2, hbSEq⟩
      intro x hx
      refine ⟨fun θ ↦ ?_, ?_⟩
      · change d₁ (rotateTransverse θ x.1, x.2) + d₂ (rotateTransverse θ x.1, x.2) = d₁ x + d₂ x
        rw [(hd1Inv x hx).1 θ, (hd2Inv x hx).1 θ]
      · change d₁ (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) +
            d₂ (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = d₁ x + d₂ x
        rw [(hd1Inv x hx).2, (hd2Inv x hx).2]
    obtain ⟨_, _, hSol1, _⟩ := hSpec hV1
    obtain ⟨_, _, hSol2, _⟩ := hSpec hV2
    obtain ⟨_, _, hSolS, _⟩ := hSpec hVS
    exact sameStokesFields_of_isAugmentedStokesSolution_eq hh2 hp hη hSolS
      (isAugmentedStokesSolution_add hh1 hp hSol1 hSol2)
  · intro r f d b c hf hfEq hd hdInv hb hbEq
    have hV1 : Valid f d b := ⟨hf, hfEq, hd, hdInv, hb, hbEq⟩
    have hVS : Valid (r • f) (r • d) (r • b) := by
      refine ⟨hasClosedTubeHolder_smul r hf, velocityO2EquivariantOn_smul r hfEq,
        hasClosedTubeHolder_smul r hd, ?_, hasWallHolder_smul r hb,
        velocityO2EquivariantOn_smul r hbEq⟩
      intro x hx
      refine ⟨fun θ ↦ ?_, ?_⟩
      · change r * d (rotateTransverse θ x.1, x.2) = r * d x
        rw [(hdInv x hx).1 θ]
      · change r * d (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = r * d x
        rw [(hdInv x hx).2]
    obtain ⟨_, _, hSol1, _⟩ := hSpec hV1
    obtain ⟨_, _, hSolS, _⟩ := hSpec hVS
    exact sameStokesFields_of_isAugmentedStokesSolution_eq hh2 hp hη hSolS
      (isAugmentedStokesSolution_smul hh1 hp r hSol1)


end

end DropFormation.Manuscript.S07.Lemma02
