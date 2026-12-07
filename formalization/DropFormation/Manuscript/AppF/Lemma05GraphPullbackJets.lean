import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01GraphCoefficients
import DropFormation.Manuscript.AppF.Lemma05StokesAgreement
import DropFormation.Manuscript.AppF.Lemma05TubeAlgebra
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma02HolderBridge

/-!
# Radial Graph-Change Pullback Jets, Symmetries, and Residual Identities for Lemma F.5

Provides:
1. Periodization `perField` via fundamental-cell representative `cellRep`, plus axial-shift
   and closed-tube derivative compatibility for `ClosedPatchJets`.
2. `O(2)` equivariance/invariance for `fderivWithin`, `laplacianWithin`, `divergenceOf`,
   `gradientWithin`, `outwardNormal`, and `stress`.
3. Fixed-fiber graph map `phiMap h₀ h` / `psiMap h₀ h` and exact chain-rule perturbation
   identities (`fderiv_comp_psiMap_at_phiMap`, `fderiv2_diag_comp_psiMap_at_phiMap`).
4. `HolderProfile L 10 ν` bounds and `ClosedPatchJets` algebra for `pertDiff`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppF.Lemma05GraphPullbackJets

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppC.Prop01GraphCoefficients
open DropFormation.Manuscript.S07.Lemma02Statement
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open Lemma05StokesAgreement Lemma05TubeAlgebra

noncomputable section

section PeriodicityAndClosedJets

/-- Integer axial period translation vector `(0, 0, n • L)`. -/
def e2z (L : ℝ) (n : ℤ) : Cartesian := WithLp.toLp 2 ![0, 0, n • L]

/-- Fundamental cell representative `[0, L)` in `x 2` for `q : PeriodicSpace L`. -/
def cellRep (L : ℝ) [Fact (0 < L)] (q : PeriodicSpace L) : Cartesian :=
  WithLp.toLp 2 ![q.1 0, q.1 1, (AddCircle.equivIco L 0 q.2 : ℝ)]

theorem periodicProjection_cellRep {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    periodicProjection L (cellRep L q) = q := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [cellRep, periodicProjection]
  · exact AddCircle.coe_equivIco

theorem periodicProjection_add_e2z (L : ℝ) (n : ℤ) (x : Cartesian) :
    periodicProjection L (x + e2z L n) = periodicProjection L x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [periodicProjection, e2z]
  · change ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
    exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)

theorem cellRep_periodicProjection_eq_add_e2z {L : ℝ} [Fact (0 < L)] (x : Cartesian) :
    ∃ n : ℤ, cellRep L (periodicProjection L x) = x + e2z L n := by
  have hMod : (((AddCircle.equivIco L 0 (x 2 : AddCircle L) : ℝ)) : AddCircle L) = (x 2 : AddCircle L) :=
    congrArg Prod.snd (periodicProjection_cellRep (periodicProjection L x))
  have hDiff : -x 2 + (AddCircle.equivIco L 0 (x 2 : AddCircle L) : ℝ) ∈ AddSubgroup.zmultiples L :=
    QuotientAddGroup.eq.mp hMod.symm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hDiff
  refine ⟨n, ?_⟩
  ext i
  fin_cases i
  · simp [cellRep, periodicProjection, e2z]
  · simp [cellRep, periodicProjection, e2z]
  · change (AddCircle.equivIco L 0 (x 2 : AddCircle L) : ℝ) = x 2 + n • L
    linarith [hn]

theorem mem_liftedTube_add_e2z {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) (x : Cartesian) :
    x + e2z L n ∈ liftedTube h ↔ x ∈ liftedTube h := by
  change periodicProjection L (x + e2z L n) ∈ tube h ↔ periodicProjection L x ∈ tube h
  rw [periodicProjection_add_e2z]

theorem mem_liftedClosedTube_add_e2z {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) (x : Cartesian) :
    x + e2z L n ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  change periodicProjection L (x + e2z L n) ∈ closure (tube h) ↔ periodicProjection L x ∈ closure (tube h)
  rw [periodicProjection_add_e2z]

theorem mem_liftedSurface_add_e2z {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) (x : Cartesian) :
    x + e2z L n ∈ liftedSurface h ↔ x ∈ liftedSurface h := by
  change periodicProjection L (x + e2z L n) ∈ surface h ↔ periodicProjection L x ∈ surface h
  rw [periodicProjection_add_e2z]

/-- Lift an axially periodic Cartesian function to `PeriodicSpace L` via `cellRep`. -/
def perField (L : ℝ) [Fact (0 < L)] {E : Type*} (g : Cartesian → E) (q : PeriodicSpace L) : E :=
  g (cellRep L q)

theorem liftField_perField_eqOn {L : ℝ} [Fact (0 < L)] {E : Type*} {g : Cartesian → E}
    {s : Set Cartesian} (hPer : ∀ x ∈ s, ∀ n : ℤ, g (x + e2z L n) = g x) :
    EqOn (liftField L (perField L g)) g s := by
  intro x hx
  obtain ⟨n, hn⟩ := cellRep_periodicProjection_eq_add_e2z (L := L) x
  change g (cellRep L (periodicProjection L x)) = g x
  rw [hn]
  exact hPer x hx n

private theorem iteratedFDeriv_comp_add_right_vec {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) : ∀ (j : ℕ) (x : E),
    iteratedFDeriv ℝ j (fun y => f (y + c)) x = iteratedFDeriv ℝ j f (x + c) := by
  intro j
  induction j with
  | zero =>
    intro x; ext v; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    have hEqFun : iteratedFDeriv ℝ j (fun y => f (y + c)) = fun y => iteratedFDeriv ℝ j f (y + c) :=
      funext (ih ·)
    rw [hEqFun]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
        (fderiv ℝ (fun y => iteratedFDeriv ℝ j f (y + c)) x) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
        (fderiv ℝ (iteratedFDeriv ℝ j f) (x + c))
    rw [fderiv_comp_add_right c]

theorem fderivWithin_liftedClosedTube_eq_derivative_value {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Cartesian → G} {k : ℕ}
    (J : ClosedPatchJets (liftedTube h) F (k + 1)) (hVal : EqOn J.value F (liftedClosedTube h))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    fderivWithin ℝ F (liftedClosedTube h) x = J.derivative.value x := by
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hCl : closure (liftedTube h) = liftedClosedTube h := (liftedClosedTube_eq_closure hc hp).symm
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh.differentiable one_ne_zero)
  have hCont1 := contDiffOn_one_of_closedPatchJets hc hh hp (Nat.succ_pos k) J hVal
  have hContFd : ContinuousOn (fderivWithin ℝ F (liftedClosedTube h)) (liftedClosedTube h) :=
    hCont1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hContJd : ContinuousOn J.derivative.value (liftedClosedTube h) := by
    rw [← hCl]
    exact (continuous_eval_const (Fin.elim0 : Fin 0 → Cartesian)).comp_continuousOn
      (J.derivative.continuous 0 (Nat.zero_le k))
  have hSubCl : liftedTube h ⊆ liftedClosedTube h := fun _ hy => hCl ▸ subset_closure hy
  have hEqOpen : EqOn (fderivWithin ℝ F (liftedClosedTube h)) J.derivative.value (liftedTube h) := by
    intro y hy
    have hDiffAt : DifferentiableAt ℝ F y :=
      ((J.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero y hy).differentiableAt
        (hOpenU.mem_nhds hy)
    have h1 : fderivWithin ℝ F (liftedClosedTube h) y = fderiv ℝ F y :=
      hDiffAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUniqueCl y (hSubCl hy))
    have h2 : fderiv ℝ F y = fderivWithin ℝ F (liftedTube h) y :=
      (fderivWithin_of_isOpen hOpenU hy).symm
    exact h1.trans (h2.trans (J.derivative.value_eq hy).symm)
  have hxCl : x ∈ closure (liftedTube h) := hCl.symm ▸ hx
  obtain ⟨xSeq, hxMem, hxTend⟩ := mem_closure_iff_seq_limit.mp hxCl
  have hTend1 : Tendsto (fun n => fderivWithin ℝ F (liftedClosedTube h) (xSeq n))
      atTop (𝓝 (fderivWithin ℝ F (liftedClosedTube h) x)) :=
    (hContFd.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
        (Eventually.of_forall fun n => hSubCl (hxMem n)))
  have hTend2 : Tendsto (fun n => J.derivative.value (xSeq n))
      atTop (𝓝 (J.derivative.value x)) :=
    (hContJd.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
        (Eventually.of_forall fun n => hSubCl (hxMem n)))
  exact tendsto_nhds_unique hTend1 (hTend2.congr fun n => (hEqOpen (hxMem n)).symm)

theorem jet_liftField_add_e2z {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : PeriodicSpace L → G} {k : ℕ}
    (J : ClosedPatchJets (liftedTube h) (liftField L g) k)
    {j : ℕ} (hj : j ≤ k) {x : Cartesian} (hx : x ∈ liftedClosedTube h) (n : ℤ) :
    J.jet j (x + e2z L n) = J.jet j x := by
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hCl : closure (liftedTube h) = liftedClosedTube h := (liftedClosedTube_eq_closure hc hp).symm
  have hOpenEq : ∀ y ∈ liftedTube h, J.jet j (y + e2z L n) = J.jet j y := by
    intro y hy
    have hyN : y + e2z L n ∈ liftedTube h := (mem_liftedTube_add_e2z n y).mpr hy
    rw [J.agree j hj hyN, J.agree j hj hy,
      iteratedFDerivWithin_of_isOpen j hOpenU hyN, iteratedFDerivWithin_of_isOpen j hOpenU hy,
      ← iteratedFDeriv_comp_add_right_vec (liftField L g) (e2z L n) j y]
    have hFun : (fun z => liftField L g (z + e2z L n)) = liftField L g := by
      funext z; exact congrArg g (periodicProjection_add_e2z L n z)
    rw [hFun]
  have hxCl : x ∈ closure (liftedTube h) := hCl.symm ▸ hx
  obtain ⟨xSeq, hxMem, hxTend⟩ := mem_closure_iff_seq_limit.mp hxCl
  have hxSeqN : ∀ m : ℕ, xSeq m + e2z L n ∈ closure (liftedTube h) := fun m =>
    subset_closure ((mem_liftedTube_add_e2z n (xSeq m)).mpr (hxMem m))
  have hxNCl : x + e2z L n ∈ closure (liftedTube h) :=
    hCl.symm ▸ ((mem_liftedClosedTube_add_e2z n x).mpr hx)
  have hTend1 : Tendsto (fun m => J.jet j (xSeq m + e2z L n)) atTop (𝓝 (J.jet j (x + e2z L n))) :=
    ((J.continuous j hj).continuousWithinAt hxNCl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hxTend.add tendsto_const_nhds) (Eventually.of_forall hxSeqN))
  have hTend2 : Tendsto (fun m => J.jet j (xSeq m)) atTop (𝓝 (J.jet j x)) :=
    ((J.continuous j hj).continuousWithinAt hxCl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
        (Eventually.of_forall fun m => subset_closure (hxMem m)))
  exact tendsto_nhds_unique hTend1 (hTend2.congr fun m => (hOpenEq (xSeq m) (hxMem m)).symm)

theorem derivative_value_liftField_add_e2z {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : PeriodicSpace L → G} {k : ℕ}
    (J : ClosedPatchJets (liftedTube h) (liftField L g) (k + 1))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) (n : ℤ) :
    J.derivative.value (x + e2z L n) = J.derivative.value x := by
  have hEq : J.jet 1 (x + e2z L n) = J.jet 1 x :=
    jet_liftField_add_e2z hc hp J (Nat.succ_pos k) hx n
  exact congrArg
    (fun M => (continuousMultilinearCurryRightEquiv' ℝ 0 Cartesian G M) (Fin.elim0 : Fin 0 → Cartesian)) hEq

theorem derivative2_value_liftField_add_e2z {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : PeriodicSpace L → G} {k : ℕ}
    (J : ClosedPatchJets (liftedTube h) (liftField L g) (k + 2))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) (n : ℤ) :
    J.derivative.derivative.value (x + e2z L n) = J.derivative.derivative.value x := by
  have hEq : J.jet 2 (x + e2z L n) = J.jet 2 x :=
    jet_liftField_add_e2z hc hp J (by omega) hx n
  exact congrArg
    (fun M => ((continuousMultilinearCurryRightEquiv' ℝ 0 Cartesian (Cartesian →L[ℝ] G))
      ((continuousMultilinearCurryRightEquiv' ℝ 1 Cartesian G) M)) (Fin.elim0 : Fin 0 → Cartesian))
    hEq

theorem derivative2_value_eq_fderiv2_open {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {f : E → G} {k : ℕ}
    (J : ClosedPatchJets U f (k + 2)) {x : E} (hx : x ∈ U) :
    J.derivative.derivative.value x = fderiv ℝ (fderiv ℝ f) x := by
  have hD1W : fderivWithin ℝ f U =ᶠ[𝓝 x] fderiv ℝ f :=
    Filter.eventually_of_mem (J.isOpen.mem_nhds hx) fun y hy =>
      fderivWithin_of_isOpen J.isOpen hy
  have hJder : J.derivative.derivative.value x = fderivWithin ℝ (fderivWithin ℝ f U) U x :=
    J.derivative.derivative.value_eq hx
  rw [hJder, fderivWithin_of_isOpen J.isOpen hx]
  exact hD1W.fderiv_eq

theorem laplacianWithin_eq_sum_single {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set Cartesian} (hU : IsOpen U) {f : Cartesian → G} {x : Cartesian} (hx : x ∈ U) :
    InnerProductSpace.laplacianWithin f U x =
      ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := by
  have hBase := InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    f hU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [hBase]
  have hFd1 : iteratedFDeriv ℝ 1 f = (continuousMultilinearCurryFin1 ℝ Cartesian G).symm ∘ fderiv ℝ f := by
    funext y; ext v; simp [iteratedFDeriv_one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen 2 hU hx, iteratedFDeriv_succ_eq_comp_left, hFd1]
  change ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) G).symm
      (fderiv ℝ (⇑(continuousMultilinearCurryFin1 ℝ Cartesian G).symm ∘ fderiv ℝ f) x))
        ![(EuclideanSpace.basisFun (Fin 3) ℝ) i, (EuclideanSpace.basisFun (Fin 3) ℝ) i] =
    (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  rw [LinearIsometryEquiv.comp_fderiv, continuousMultilinearCurryLeftEquiv_symm_apply]
  simp [continuousMultilinearCurryFin1_symm_apply, EuclideanSpace.basisFun_apply]

end PeriodicityAndClosedJets

section O2DifferentialOperators

theorem mem_liftedClosedTube_rotation {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (θ : Real.Angle) {x : Cartesian} :
    rotation θ x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  have h1 : ∀ (φ : Real.Angle) (y : Cartesian), y ∈ liftedClosedTube h → rotation φ y ∈ liftedClosedTube h := by
    intro φ y hy
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective φ
    have hr' : (r : Real.Angle) = φ := hr
    rw [← hr', rotation_real]
    exact (mem_liftedClosedTube_iff_definingFunction_le hc hp).mpr (by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc hp] at hy
      have hEq : tubeDefiningFunction h (rotateCartesian r y) = tubeDefiningFunction h y := by
        change (Real.cos r * y 0 - Real.sin r * y 1) ^ 2 +
            (Real.sin r * y 0 + Real.cos r * y 1) ^ 2 - liftCircle L h (y 2) ^ 2 =
          y 0 ^ 2 + y 1 ^ 2 - liftCircle L h (y 2) ^ 2
        ring_nf
        nlinarith [Real.cos_sq_add_sin_sq r]
      rwa [hEq])
  refine ⟨fun hAx => ?_, fun hx => h1 θ x hx⟩
  have h2 := h1 (-θ) (rotation θ x) hAx
  rw [← rotation_add (-θ) θ x, neg_add_cancel, rotation_zero] at h2
  exact h2

theorem mem_liftedClosedTube_reflection {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {x : Cartesian} :
    reflection x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  simp only [mem_liftedClosedTube_iff_definingFunction_le hc hp, tubeDefiningFunction,
    reflection_apply]
  constructor <;> (intro hx; simpa using hx)

theorem mem_liftedTube_rotation {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) (θ : Real.Angle) {x : Cartesian} :
    rotation θ x ∈ liftedTube h ↔ x ∈ liftedTube h := by
  have h1 : ∀ (φ : Real.Angle) (y : Cartesian), y ∈ liftedTube h → rotation φ y ∈ liftedTube h := by
    intro φ y hy
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective φ
    have hr' : (r : Real.Angle) = φ := hr
    rw [← hr', rotation_real, mem_liftedTube_iff_definingFunction_lt hp]
    rw [mem_liftedTube_iff_definingFunction_lt hp] at hy
    have hEq : tubeDefiningFunction h (rotateCartesian r y) = tubeDefiningFunction h y := by
      change (Real.cos r * y 0 - Real.sin r * y 1) ^ 2 +
          (Real.sin r * y 0 + Real.cos r * y 1) ^ 2 - liftCircle L h (y 2) ^ 2 =
        y 0 ^ 2 + y 1 ^ 2 - liftCircle L h (y 2) ^ 2
      ring_nf
      nlinarith [Real.cos_sq_add_sin_sq r]
    rwa [hEq]
  refine ⟨fun hAx => ?_, fun hx => h1 θ x hx⟩
  have h2 := h1 (-θ) (rotation θ x) hAx
  rw [← rotation_add (-θ) θ x, neg_add_cancel, rotation_zero] at h2
  exact h2

theorem mem_liftedTube_reflection {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {x : Cartesian} :
    reflection x ∈ liftedTube h ↔ x ∈ liftedTube h := by
  simp only [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, reflection_apply]
  constructor <;> (intro hx; simpa using hx)

theorem mem_liftedSurface_rotation {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (θ : Real.Angle) {x : Cartesian} :
    rotation θ x ∈ liftedSurface h ↔ x ∈ liftedSurface h := by
  change periodicProjection L (rotation θ x) ∈ surface h ↔ periodicProjection L x ∈ surface h
  simp only [surface_eq_radiusGraph hc hp]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective θ
  have hr' : (r : Real.Angle) = θ := hr
  rw [← hr', rotation_real]
  change ‖(periodicProjection L (rotateCartesian r x)).1‖ = h (x 2 : AddCircle L) ↔
    ‖(periodicProjection L x).1‖ = h (x 2 : AddCircle L)
  have hNormSq : ‖(periodicProjection L (rotateCartesian r x)).1‖ ^ 2 =
      ‖(periodicProjection L x).1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (Real.cos r * x 0 - Real.sin r * x 1) ^ 2 +
        (Real.sin r * x 0 + Real.cos r * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring_nf
    nlinarith [Real.cos_sq_add_sin_sq r]
  have hNorm : ‖(periodicProjection L (rotateCartesian r x)).1‖ =
      ‖(periodicProjection L x).1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNormSq
  rw [hNorm]

theorem mem_liftedSurface_reflection {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {x : Cartesian} :
    reflection x ∈ liftedSurface h ↔ x ∈ liftedSurface h := by
  change periodicProjection L (reflection x) ∈ surface h ↔ periodicProjection L x ∈ surface h
  simp only [surface_eq_radiusGraph hc hp]
  change ‖(periodicProjection L (reflection x)).1‖ = h (x 2 : AddCircle L) ↔
    ‖(periodicProjection L x).1‖ = h (x 2 : AddCircle L)
  have hNormSq : ‖(periodicProjection L (reflection x)).1‖ ^ 2 =
      ‖(periodicProjection L x).1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change x 0 ^ 2 + (-x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring
  have hNorm : ‖(periodicProjection L (reflection x)).1‖ = ‖(periodicProjection L x).1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNormSq
  rw [hNorm]

theorem fderivWithin_comp_isometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (B : G ≃ₗᵢ[ℝ] G)
    {s : Set Cartesian} (hs : UniqueDiffOn ℝ s)
    (hMap : MapsTo A s s)
    {f : Cartesian → G} (hf : ContDiffOn ℝ 1 f s)
    (hEquiv : ∀ y ∈ s, f (A y) = B (f y)) {x : Cartesian} (hx : x ∈ s) :
    fderivWithin ℝ f s (A x) =
      B.toLinearIsometry.toContinuousLinearMap.comp
        ((fderivWithin ℝ f s x).comp A.symm.toLinearIsometry.toContinuousLinearMap) := by
  have hDiffX := (hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hDiffAx := (hf.differentiableOn one_ne_zero (A x) (hMap hx)).hasFDerivWithinAt
  have hL : HasFDerivWithinAt (fun y => f (A y))
      ((fderivWithin ℝ f s (A x)).comp A.toLinearIsometry.toContinuousLinearMap) s x :=
    hDiffAx.comp x A.toLinearIsometry.toContinuousLinearMap.hasFDerivWithinAt hMap
  have hR : HasFDerivWithinAt (fun y => B (f y))
      (B.toLinearIsometry.toContinuousLinearMap.comp (fderivWithin ℝ f s x)) s x :=
    B.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x hDiffX
  have hL' : HasFDerivWithinAt (fun y => B (f y))
      ((fderivWithin ℝ f s (A x)).comp A.toLinearIsometry.toContinuousLinearMap) s x :=
    hL.congr (fun y hy => (hEquiv y hy).symm) (hEquiv x hx).symm
  have hEq : (fderivWithin ℝ f s (A x)).comp A.toLinearIsometry.toContinuousLinearMap =
      B.toLinearIsometry.toContinuousLinearMap.comp (fderivWithin ℝ f s x) :=
    (hL'.fderivWithin (hs x hx)).symm.trans (hR.fderivWithin (hs x hx))
  ext v
  have hv := congrArg (fun T : Cartesian →L[ℝ] G => T (A.symm v)) hEq
  simpa using hv

theorem laplacianWithin_comp_isometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (B : G ≃ₗᵢ[ℝ] G)
    {U : Set Cartesian} (hU : IsOpen U) (hMap : MapsTo A U U)
    {f : Cartesian → G} (hf : ContDiffOn ℝ 2 f U)
    (hEquiv : ∀ y ∈ U, f (A y) = B (f y)) {x : Cartesian} (hx : x ∈ U) :
    InnerProductSpace.laplacianWithin f U (A x) = B (InnerProductSpace.laplacianWithin f U x) := by
  have hIterEq : iteratedFDeriv ℝ 2 (fun y => f (A y)) x = iteratedFDeriv ℝ 2 (fun y => B (f y)) x := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hU hx, ← iteratedFDerivWithin_of_isOpen 2 hU hx]
    exact iteratedFDerivWithin_congr (fun y hy => hEquiv y hy) hx 2
  have hOpenPre : IsOpen (A.toLinearIsometry.toContinuousLinearMap ⁻¹' U) :=
    hU.preimage A.toLinearIsometry.toContinuousLinearMap.continuous
  have hAxPre : A.toLinearIsometry.toContinuousLinearMap x ∈ U := hMap hx
  have hXPre : x ∈ A.toLinearIsometry.toContinuousLinearMap ⁻¹' U := hAxPre
  have hRight : iteratedFDerivWithin ℝ 2 (fun y => f (A y))
      (A.toLinearIsometry.toContinuousLinearMap ⁻¹' U) x =
      (iteratedFDerivWithin ℝ 2 f U (A.toLinearIsometry.toContinuousLinearMap x)).compContinuousLinearMap
        (fun _ => A.toLinearIsometry.toContinuousLinearMap) :=
    A.toLinearIsometry.toContinuousLinearMap.iteratedFDerivWithin_comp_right hf
      hU.uniqueDiffOn hOpenPre.uniqueDiffOn hAxPre le_rfl
  have hRightOpen : iteratedFDeriv ℝ 2 (fun y => f (A y)) x =
      (iteratedFDeriv ℝ 2 f (A x)).compContinuousLinearMap
        (fun _ => A.toLinearIsometry.toContinuousLinearMap) := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hOpenPre hXPre, hRight,
      iteratedFDerivWithin_of_isOpen 2 hU hAxPre]
    rfl
  have hLeft : iteratedFDeriv ℝ 2 (fun y => B (f y)) x =
      B.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 f x) :=
    B.toContinuousLinearEquiv.iteratedFDeriv_comp_left
  have hBilin : ∀ v : Fin 2 → Cartesian,
      iteratedFDeriv ℝ 2 f (A x) (fun i => A (v i)) = B (iteratedFDeriv ℝ 2 f x v) := by
    intro v
    have h := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Cartesian) G => T v)
      (hRightOpen.symm.trans (hIterEq.trans hLeft))
    simpa using h
  let b₀ := EuclideanSpace.basisFun (Fin 3) ℝ
  have hL := InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    f hU.uniqueDiffOn (hMap hx) (b₀.map A)
  have hR := InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    f hU.uniqueDiffOn hx b₀
  rw [hL, hR, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen 2 hU (hMap hx), iteratedFDerivWithin_of_isOpen 2 hU hx]
  have hArg : (![(b₀.map A) i, (b₀.map A) i] : Fin 2 → Cartesian) = fun j => A (![b₀ i, b₀ i] j) := by
    ext j; fin_cases j <;> simp [b₀]
  rw [hArg, hBilin]

theorem gradientWithin_comp_isometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {U : Set Cartesian} (hU : IsOpen U) (hMap : MapsTo A U U)
    {p : Cartesian → ℝ} (hp : ContDiffOn ℝ 1 p U)
    (hInv : ∀ y ∈ U, p (A y) = p y) {x : Cartesian} (hx : x ∈ U) :
    gradientWithin p U (A x) = A (gradientWithin p U x) := by
  have hFd := fderivWithin_comp_isometry A (LinearIsometryEquiv.refl ℝ ℝ) hU.uniqueDiffOn
    hMap hp (fun y hy => hInv y hy) hx
  apply ext_inner_right ℝ
  intro w
  rw [gradientWithin, gradientWithin]
  have hInn : ⟪A ((InnerProductSpace.toDual ℝ Cartesian).symm (fderivWithin ℝ p U x)), w⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ Cartesian).symm (fderivWithin ℝ p U x), A.symm w⟫_ℝ := by
    calc ⟪A ((InnerProductSpace.toDual ℝ Cartesian).symm (fderivWithin ℝ p U x)), w⟫_ℝ
        = ⟪A ((InnerProductSpace.toDual ℝ Cartesian).symm (fderivWithin ℝ p U x)), A (A.symm w)⟫_ℝ := by simp
      _ = ⟪(InnerProductSpace.toDual ℝ Cartesian).symm (fderivWithin ℝ p U x), A.symm w⟫_ℝ :=
          A.inner_map_map _ _
  rw [InnerProductSpace.toDual_symm_apply, hInn, InnerProductSpace.toDual_symm_apply, hFd]
  rfl

theorem divergenceOf_conj_rotation (θ : Real.Angle) (D : Cartesian →L[ℝ] Cartesian) :
    divergenceOf ((rotation θ).toLinearIsometry.toContinuousLinearMap.comp
      (D.comp (rotation (-θ)).toLinearIsometry.toContinuousLinearMap)) = divergenceOf D := by
  unfold divergenceOf
  simp only [Fin.sum_univ_three, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have hNeg := Real.Angle.cos_neg θ
  have hNegS := Real.Angle.sin_neg θ
  have hDe0 : rotation (-θ) (EuclideanSpace.single 0 (1 : ℝ)) =
      θ.cos • EuclideanSpace.single (0 : Fin 3) 1 - θ.sin • EuclideanSpace.single (1 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [rotation_apply, hNeg, hNegS]
  have hDe1 : rotation (-θ) (EuclideanSpace.single 1 (1 : ℝ)) =
      θ.sin • EuclideanSpace.single (0 : Fin 3) 1 + θ.cos • EuclideanSpace.single (1 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [rotation_apply, hNeg, hNegS]
  have he2 : rotation (-θ) (EuclideanSpace.single 2 (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [rotation_apply]
  rw [hDe0, hDe1, he2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    rotation_apply, rotation_apply, rotation_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hCS := Real.Angle.cos_sq_add_sin_sq θ
  linear_combination
    ((D (EuclideanSpace.single 0 1)).ofLp 0 + (D (EuclideanSpace.single 1 1)).ofLp 1) * hCS

theorem divergenceOf_conj_reflection (D : Cartesian →L[ℝ] Cartesian) :
    divergenceOf (reflection.toLinearIsometry.toContinuousLinearMap.comp
      (D.comp reflection.toLinearIsometry.toContinuousLinearMap)) = divergenceOf D := by
  unfold divergenceOf
  simp only [Fin.sum_univ_three, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have he0 : reflection (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [reflection_apply]
  have he1 : reflection (EuclideanSpace.single 1 (1 : ℝ)) = -EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [reflection_apply]
  have he2 : reflection (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [reflection_apply]
  rw [he0, he1, he2, map_neg, reflection_apply, reflection_apply, reflection_apply]
  simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

theorem outwardNormal_rotation {L : ℝ} (h : AddCircle L → ℝ) (θ : ℝ) (x : Transverse) (z : ℝ) :
    outwardNormal h (rotateTransverse θ x) z = rotateCartesian θ (outwardNormal h x z) := by
  ext i
  fin_cases i
  · change (Real.cos θ * x 0 - Real.sin θ * x 1) / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2) =
      Real.cos θ * (x 0 / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2)) -
      Real.sin θ * (x 1 / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2))
    ring
  · change (Real.sin θ * x 0 + Real.cos θ * x 1) / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2) =
      Real.sin θ * (x 0 / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2)) +
      Real.cos θ * (x 1 / liftCircle L h z / √(1 + deriv (liftCircle L h) z ^ 2))
    ring
  · rfl

theorem outwardNormal_reflection {L : ℝ} (h : AddCircle L → ℝ) (x : Transverse) (z : ℝ) :
    outwardNormal h (WithLp.toLp 2 ![x 0, -x 1]) z = reflection (outwardNormal h x z) := by
  ext i
  fin_cases i <;> simp [outwardNormal, reflection_apply, neg_div]

theorem stress_conj_isometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (η p : ℝ)
    (D : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
    stress η p (A.toLinearIsometry.toContinuousLinearMap.comp
      (D.comp A.symm.toLinearIsometry.toContinuousLinearMap)) (A n) =
      A (stress η p D n) := by
  have hAdj : (A.toLinearIsometry.toContinuousLinearMap.comp
      (D.comp A.symm.toLinearIsometry.toContinuousLinearMap)).adjoint =
      A.toLinearIsometry.toContinuousLinearMap.comp
        (D.adjoint.comp A.symm.toLinearIsometry.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    calc ⟪A (D (A.symm u)), v⟫_ℝ
        = ⟪A (D (A.symm u)), A (A.symm v)⟫_ℝ := by simp
      _ = ⟪D (A.symm u), A.symm v⟫_ℝ := A.inner_map_map _ _
      _ = ⟪A.symm u, D.adjoint (A.symm v)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right D _ _).symm
      _ = ⟪A (A.symm u), A (D.adjoint (A.symm v))⟫_ℝ := (A.inner_map_map _ _).symm
      _ = ⟪u, A (D.adjoint (A.symm v))⟫_ℝ := by simp
  unfold stress strain
  rw [hAdj]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply, map_add, map_smul]

end O2DifferentialOperators

section RadialFiberMapAndIdentities

/-- Radial profile quotient `a(z) = h(z) / h₀(z)` on `ℝ`. -/
def ratioFn {L : ℝ} (h₀ h : AddCircle L → ℝ) : ℝ → ℝ :=
  fun z => liftCircle L h z / liftCircle L h₀ z

/-- Inverse radial profile quotient `h₀(z) / h(z)` on `ℝ`. -/
def invRatioFn {L : ℝ} (h₀ h : AddCircle L → ℝ) : ℝ → ℝ :=
  fun z => liftCircle L h₀ z / liftCircle L h z

/-- Radial graph diffeomorphism `Φ : Cartesian → Cartesian` mapping `h₀`-tube to `h`-tube. -/
def phiMap {L : ℝ} (h₀ h : AddCircle L → ℝ) : Cartesian → Cartesian :=
  radialMap (ratioFn h₀ h)

/-- Inverse radial graph diffeomorphism `Ψ : Cartesian → Cartesian` mapping `h`-tube to `h₀`-tube. -/
def psiMap {L : ℝ} (h₀ h : AddCircle L → ℝ) : Cartesian → Cartesian :=
  radialMap (invRatioFn h₀ h)

/-- Fiber diffeomorphism on `PeriodicSpace L` mapping `h₀`-tube to `h`-tube. -/
def fiberMap {L : ℝ} (h₀ h : AddCircle L → ℝ) (q : PeriodicSpace L) : PeriodicSpace L :=
  ((h q.2 / h₀ q.2) • q.1, q.2)

theorem periodicProjection_phiMap {L : ℝ} (h₀ h : AddCircle L → ℝ) (x : Cartesian) :
    periodicProjection L (phiMap h₀ h x) = fiberMap h₀ h (periodicProjection L x) := by
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  · rfl

theorem periodicProjection_psiMap {L : ℝ} (h₀ h : AddCircle L → ℝ) (y : Cartesian) :
    periodicProjection L (psiMap h₀ h y) = fiberMap h h₀ (periodicProjection L y) := by
  dsimp [psiMap, invRatioFn, fiberMap]
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  · rfl

theorem phiMap_psiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z) (y : Cartesian) :
    phiMap h₀ h (psiMap h₀ h y) = y := by
  ext i
  have h0ne : liftCircle L h₀ (y 2) ≠ 0 := (hp₀ _).ne'
  have h1ne : liftCircle L h (y 2) ≠ 0 := (hp _).ne'
  fin_cases i
  · change ratioFn h₀ h (y 2) * (invRatioFn h₀ h (y 2) * y 0) = y 0
    dsimp [ratioFn, invRatioFn]; field_simp [h0ne, h1ne]
  · change ratioFn h₀ h (y 2) * (invRatioFn h₀ h (y 2) * y 1) = y 1
    dsimp [ratioFn, invRatioFn]; field_simp [h0ne, h1ne]
  · rfl

theorem psiMap_phiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    psiMap h₀ h (phiMap h₀ h x) = x :=
  phiMap_psiMap hp hp₀ x

theorem phiMap_add_e2z {L : ℝ} (h₀ h : AddCircle L → ℝ) (n : ℤ) (x : Cartesian) :
    phiMap h₀ h (x + e2z L n) = phiMap h₀ h x + e2z L n := by
  have hRat : ratioFn h₀ h (x 2 + n • L) = ratioFn h₀ h (x 2) := by
    have hZ : ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L) :=
      QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
    change h ((x 2 + n • L : ℝ) : AddCircle L) / h₀ ((x 2 + n • L : ℝ) : AddCircle L) =
      h (x 2 : AddCircle L) / h₀ (x 2 : AddCircle L)
    rw [hZ]
  ext i
  fin_cases i
  · change ratioFn h₀ h (x 2 + n • L) * (x 0 + 0) = ratioFn h₀ h (x 2) * x 0 + 0
    rw [hRat, add_zero, add_zero]
  · change ratioFn h₀ h (x 2 + n • L) * (x 1 + 0) = ratioFn h₀ h (x 2) * x 1 + 0
    rw [hRat, add_zero, add_zero]
  · rfl

theorem phiMap_wallParam {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hp₀ : ∀ z, 0 < h₀ z) (θ z : ℝ) :
    phiMap h₀ h (wallParam (liftCircle L h₀) θ z) = wallParam (liftCircle L h) θ z := by
  have hne : liftCircle L h₀ z ≠ 0 := (hp₀ _).ne'
  ext i
  fin_cases i
  · change (liftCircle L h z / liftCircle L h₀ z) * (liftCircle L h₀ z * Real.cos θ) =
      liftCircle L h z * Real.cos θ
    field_simp [hne]
  · change (liftCircle L h z / liftCircle L h₀ z) * (liftCircle L h₀ z * Real.sin θ) =
      liftCircle L h z * Real.sin θ
    field_simp [hne]
  · rfl

theorem mapsTo_phiMap_liftedTube {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z) :
    MapsTo (phiMap h₀ h) (liftedTube h₀) (liftedTube h) := by
  intro x hx
  change ‖(periodicProjection L (phiMap h₀ h x)).1‖ < liftCircle L h (x 2)
  change ‖(periodicProjection L x).1‖ < liftCircle L h₀ (x 2) at hx
  have hEq : (periodicProjection L (phiMap h₀ h x)).1 =
      ratioFn h₀ h (x 2) • (periodicProjection L x).1 := by
    ext i; fin_cases i <;> rfl
  have hPos : 0 < ratioFn h₀ h (x 2) := div_pos (hp _) (hp₀ _)
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hPos]
  calc ratioFn h₀ h (x 2) * ‖(periodicProjection L x).1‖
      < ratioFn h₀ h (x 2) * liftCircle L h₀ (x 2) := mul_lt_mul_of_pos_left hx hPos
    _ = liftCircle L h (x 2) := by
        dsimp [ratioFn]; exact div_mul_cancel₀ _ (hp₀ _).ne'

theorem mapsTo_phiMap_liftedClosedTube {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    MapsTo (phiMap h₀ h) (liftedClosedTube h₀) (liftedClosedTube h) := by
  intro x hx
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp, tubeDefiningFunction, sub_nonpos]
  rw [mem_liftedClosedTube_iff_definingFunction_le hc₀ hp₀, tubeDefiningFunction, sub_nonpos] at hx
  have hne : liftCircle L h₀ (x 2) ≠ 0 := (hp₀ _).ne'
  have hEq : (phiMap h₀ h x 0) ^ 2 + (phiMap h₀ h x 1) ^ 2 =
      ratioFn h₀ h (x 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    change (ratioFn h₀ h (x 2) * x 0) ^ 2 + (ratioFn h₀ h (x 2) * x 1) ^ 2 = _
    ring
  rw [hEq]
  calc ratioFn h₀ h (x 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
      ≤ ratioFn h₀ h (x 2) ^ 2 * liftCircle L h₀ (x 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = liftCircle L h (x 2) ^ 2 := by
        dsimp [ratioFn]; field_simp [hne]

theorem mapsTo_fiberMap_closure_tube {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    MapsTo (fiberMap h₀ h) (closure (tube h₀)) (closure (tube h)) := by
  intro q hq
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective q.2
  let x : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, z]
  have hPx : periodicProjection L x = q := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · exact hz
  have hxCl : x ∈ liftedClosedTube h₀ := by
    change periodicProjection L x ∈ closure (tube h₀); rwa [hPx]
  have hPhi := mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp hxCl
  change periodicProjection L (phiMap h₀ h x) ∈ closure (tube h) at hPhi
  rwa [periodicProjection_phiMap, hPx] at hPhi

theorem velocityO2EquivariantOn_comp_fiberMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u) :
    VelocityO2EquivariantOn (closure (tube h₀)) (fun q => u (fiberMap h₀ h q)) := by
  intro q hq
  have hFq : fiberMap h₀ h q ∈ closure (tube h) :=
    mapsTo_fiberMap_closure_tube hc₀ hp₀ hc hp hq
  refine ⟨fun θ => ?_, ?_⟩
  · have hRot : fiberMap h₀ h (rotateTransverse θ q.1, q.2) =
        (rotateTransverse θ (fiberMap h₀ h q).1, (fiberMap h₀ h q).2) := by
      apply Prod.ext
      · change (h q.2 / h₀ q.2) • rotateTransverse θ q.1 =
          rotateTransverse θ ((h q.2 / h₀ q.2) • q.1)
        ext i; fin_cases i <;> simp [rotateTransverse, PiLp.smul_apply, smul_eq_mul] <;> ring
      · rfl
    change u (fiberMap h₀ h (rotateTransverse θ q.1, q.2)) = _
    rw [hRot]
    exact (hu (fiberMap h₀ h q) hFq).1 θ
  · have hRef : fiberMap h₀ h (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) =
        (WithLp.toLp 2 ![(fiberMap h₀ h q).1 0, -(fiberMap h₀ h q).1 1], (fiberMap h₀ h q).2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [fiberMap, PiLp.smul_apply, smul_eq_mul]
      · rfl
    change u (fiberMap h₀ h (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)) = _
    rw [hRef]
    exact (hu (fiberMap h₀ h q) hFq).2

theorem scalarO2InvariantOn_comp_fiberMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {p : Pressure L} (hpInv : ScalarO2InvariantOn (closure (tube h)) p) :
    ScalarO2InvariantOn (closure (tube h₀)) (fun q => p (fiberMap h₀ h q)) := by
  intro q hq
  have hFq : fiberMap h₀ h q ∈ closure (tube h) :=
    mapsTo_fiberMap_closure_tube hc₀ hp₀ hc hp hq
  refine ⟨fun θ => ?_, ?_⟩
  · have hRot : fiberMap h₀ h (rotateTransverse θ q.1, q.2) =
        (rotateTransverse θ (fiberMap h₀ h q).1, (fiberMap h₀ h q).2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [fiberMap, rotateTransverse, PiLp.smul_apply, smul_eq_mul] <;> ring
      · rfl
    change p (fiberMap h₀ h (rotateTransverse θ q.1, q.2)) = _
    rw [hRot]
    exact (hpInv (fiberMap h₀ h q) hFq).1 θ
  · have hRef : fiberMap h₀ h (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) =
        (WithLp.toLp 2 ![(fiberMap h₀ h q).1 0, -(fiberMap h₀ h q).1 1], (fiberMap h₀ h q).2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [fiberMap, PiLp.smul_apply, smul_eq_mul]
      · rfl
    change p (fiberMap h₀ h (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)) = _
    rw [hRef]
    exact (hpInv (fiberMap h₀ h q) hFq).2

/-- Rank-2 transverse coordinate projection `(v₀, v₁, v₂) ↦ (v₀, v₁, 0)` on `Cartesian`. -/
def trProjCLM : Cartesian →L[ℝ] Cartesian :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))).comp
    (EuclideanSpace.proj (0 : Fin 3)) +
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))).comp
    (EuclideanSpace.proj (1 : Fin 3))

theorem trProjCLM_apply (v : Cartesian) : trProjCLM v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  ext i; fin_cases i <;> simp [trProjCLM]

theorem norm_trProjCLM_le : ‖trProjCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [trProjCLM_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  change v 0 ^ 2 + v 1 ^ 2 + 0 ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  nlinarith [sq_nonneg (v 2)]

/-- Linear perturbation differential operator `v ↦ α(x₂) • trProj v + β(x₂) • v₂ • trProj x`. -/
def pertDiff (α β : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  α (x 2) • trProjCLM + β (x 2) • ((EuclideanSpace.proj (2 : Fin 3)).smulRight (trProjCLM x))

theorem pertDiff_apply (α β : ℝ → ℝ) (x v : Cartesian) :
    pertDiff α β x v =
      WithLp.toLp 2 ![α (x 2) * v 0 + β (x 2) * x 0 * v 2,
        α (x 2) * v 1 + β (x 2) * x 1 * v 2, 0] := by
  ext i
  fin_cases i <;> simp [pertDiff, trProjCLM_apply, smul_eq_mul] <;> ring

theorem radialDifferential_sub_id (a b : ℝ) (x : Cartesian) :
    radialDifferential a b x - ContinuousLinearMap.id ℝ Cartesian =
      (a - 1) • trProjCLM + b • ((EuclideanSpace.proj (2 : Fin 3)).smulRight (trProjCLM x)) := by
  ext v i
  simp only [sub_apply, add_apply, smul_apply, id_apply, smulRight_apply, trProjCLM_apply]
  fin_cases i <;> dsimp
  · change (a * v 0 + b * x 0 * v 2) - v 0 = (a - 1) * v 0 + b * (v 2 * x 0); ring
  · change (a * v 1 + b * x 1 * v 2) - v 1 = (a - 1) * v 1 + b * (v 2 * x 1); ring
  · change v 2 - v 2 = (a - 1) * 0 + b * (v 2 * 0); ring

theorem fderiv_phiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp₀ : ∀ z, 0 < h₀ z) (x : Cartesian) :
    fderiv ℝ (phiMap h₀ h) x =
      radialDifferential (ratioFn h₀ h (x 2)) (deriv (ratioFn h₀ h) (x 2)) x := by
  have hDiff : Differentiable ℝ (ratioFn h₀ h) :=
    (hh.differentiable one_ne_zero).div (hh₀.differentiable one_ne_zero) fun z => (hp₀ _).ne'
  exact (hasFDerivAt_radialMap (hDiff (x 2)).hasDerivAt).fderiv

theorem fderiv_psiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) (y : Cartesian) :
    fderiv ℝ (psiMap h₀ h) y =
      radialDifferential (invRatioFn h₀ h (y 2)) (deriv (invRatioFn h₀ h) (y 2)) y := by
  have hDiff : Differentiable ℝ (invRatioFn h₀ h) :=
    (hh₀.differentiable one_ne_zero).div (hh.differentiable one_ne_zero) fun z => (hp _).ne'
  exact (hasFDerivAt_radialMap (hDiff (y 2)).hasDerivAt).fderiv

theorem fderiv_psiMap_at_phiMap_comp_phiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)).comp (fderiv ℝ (phiMap h₀ h) x) =
      ContinuousLinearMap.id ℝ Cartesian := by
  have hDphi : HasFDerivAt (phiMap h₀ h) (fderiv ℝ (phiMap h₀ h) x) x := by
    have hDiff : ContDiff ℝ 1 (phiMap h₀ h) :=
      contDiff_radialMap (hh.div hh₀ fun z => (hp₀ _).ne')
    exact (hDiff.differentiable one_ne_zero x).hasFDerivAt
  have hDpsi : HasFDerivAt (psiMap h₀ h) (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) (phiMap h₀ h x) := by
    have hDiff : ContDiff ℝ 1 (psiMap h₀ h) :=
      contDiff_radialMap (hh₀.div hh fun z => (hp _).ne')
    exact (hDiff.differentiable one_ne_zero _).hasFDerivAt
  have hComp := hDpsi.comp x hDphi
  have hId : (psiMap h₀ h ∘ phiMap h₀ h) = id := funext (psiMap_phiMap hp₀ hp)
  rw [hId] at hComp
  exact hComp.unique (hasFDerivAt_id x)

theorem fderiv_psiMap_at_phiMap_sub_id {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x) - ContinuousLinearMap.id ℝ Cartesian =
      pertDiff (fun z => invRatioFn h₀ h z - 1)
        (fun z => -(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z) x := by
  have hRatDiff : Differentiable ℝ (ratioFn h₀ h) :=
    (hh.differentiable one_ne_zero).div (hh₀.differentiable one_ne_zero) fun z => (hp₀ _).ne'
  have hInvEq : invRatioFn h₀ h = fun z => (ratioFn h₀ h z)⁻¹ := by
    funext z; dsimp [invRatioFn, ratioFn]; rw [inv_div]
  have hRatNe : ratioFn h₀ h (x 2) ≠ 0 := (div_pos (hp _) (hp₀ _)).ne'
  have hInvDeriv : deriv (invRatioFn h₀ h) (x 2) =
      -(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) ^ 2 := by
    rw [hInvEq]
    have hD : HasDerivAt (fun z => (ratioFn h₀ h z)⁻¹)
        (-(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) ^ 2) (x 2) :=
      ((hRatDiff (x 2)).hasDerivAt.inv hRatNe).congr_deriv (by simp [neg_div])
    exact hD.deriv
  rw [fderiv_psiMap hh₀ hh hp (phiMap h₀ h x)]
  change radialDifferential (invRatioFn h₀ h (x 2)) (deriv (invRatioFn h₀ h) (x 2))
      (phiMap h₀ h x) - ContinuousLinearMap.id ℝ Cartesian = _
  rw [radialDifferential_sub_id, hInvDeriv]
  ext v i
  simp only [add_apply, smul_apply, smulRight_apply, trProjCLM_apply, pertDiff_apply]
  fin_cases i <;> dsimp
  · change (invRatioFn h₀ h (x 2) - 1) * v 0 +
        (-(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) ^ 2) *
          (v 2 * (ratioFn h₀ h (x 2) * x 0)) =
      (invRatioFn h₀ h (x 2) - 1) * v 0 +
        -(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) * x 0 * v 2
    field_simp [hRatNe]
  · change (invRatioFn h₀ h (x 2) - 1) * v 1 +
        (-(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) ^ 2) *
          (v 2 * (ratioFn h₀ h (x 2) * x 1)) =
      (invRatioFn h₀ h (x 2) - 1) * v 1 +
        -(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) * x 1 * v 2
    field_simp [hRatNe]
  · change (invRatioFn h₀ h (x 2) - 1) * 0 +
        (-(deriv (ratioFn h₀ h) (x 2)) / ratioFn h₀ h (x 2) ^ 2) * (v 2 * 0) = 0
    ring

theorem fderiv_comp_psiMap_at_phiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (_hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (_hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : PeriodicSpace L → G} (hu : ContDiffOn ℝ 1 (liftField L u) (liftedTube h))
    {x : Cartesian} (hx : x ∈ liftedTube h₀) :
    fderiv ℝ (liftField L u) (phiMap h₀ h x) =
      (fderiv ℝ (liftField L (fun q => u (fiberMap h₀ h q))) x).comp
        (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) := by
  have hOpenU₀ : IsOpen (liftedTube h₀) := isOpen_liftedTube (continuous_coinduced_dom.mpr hh₀.continuous)
  have hVeq : liftField L (fun q => u (fiberMap h₀ h q)) = fun z => liftField L u (phiMap h₀ h z) := by
    funext z; exact congrArg u (periodicProjection_phiMap h₀ h z).symm
  have hPhiDiff : ContDiff ℝ 1 (phiMap h₀ h) := contDiff_radialMap (hh.div hh₀ fun z => (hp₀ _).ne')
  have hVcont : ContDiffOn ℝ 1 (liftField L (fun q => u (fiberMap h₀ h q))) (liftedTube h₀) := by
    rw [hVeq]; exact hu.comp hPhiDiff.contDiffOn (mapsTo_phiMap_liftedTube hp₀ hp)
  have hDiffV : DifferentiableAt ℝ (liftField L (fun q => u (fiberMap h₀ h q))) x :=
    (hVcont.differentiableOn one_ne_zero x hx).differentiableAt (hOpenU₀.mem_nhds hx)
  have hDiffPsi : DifferentiableAt ℝ (psiMap h₀ h) (phiMap h₀ h x) :=
    (contDiff_radialMap (hh₀.div hh fun z => (hp _).ne')).differentiable one_ne_zero _
  have hUeq : liftField L u = liftField L (fun q => u (fiberMap h₀ h q)) ∘ psiMap h₀ h := by
    funext y; rw [Function.comp_apply, hVeq]; dsimp only; rw [phiMap_psiMap hp₀ hp y]
  have hDiffV' : DifferentiableAt ℝ (liftField L (fun q => u (fiberMap h₀ h q)))
      (psiMap h₀ h (phiMap h₀ h x)) := by
    rwa [psiMap_phiMap hp₀ hp x]
  have hComp : HasFDerivAt (liftField L (fun q => u (fiberMap h₀ h q)) ∘ psiMap h₀ h)
      ((fderiv ℝ (liftField L (fun q => u (fiberMap h₀ h q))) x).comp
        (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x))) (phiMap h₀ h x) := by
    simpa [psiMap_phiMap hp₀ hp x] using hDiffV'.hasFDerivAt.comp (phiMap h₀ h x) hDiffPsi.hasFDerivAt
  rw [hUeq]
  exact hComp.fderiv

theorem fderiv2_diag_comp_psiMap_at_phiMap {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hp₀ : ∀ z, 0 < h₀ z) (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh : ContDiff ℝ 2 (liftCircle L h))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : PeriodicSpace L → G} (hu : ContDiffOn ℝ 2 (liftField L u) (liftedTube h))
    {x : Cartesian} (hx : x ∈ liftedTube h₀) (w : Cartesian) :
    let v := liftField L (fun q => u (fiberMap h₀ h q))
    let B := fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)
    let F := fderiv ℝ (fun y => fderiv ℝ (psiMap h₀ h) y - ContinuousLinearMap.id ℝ Cartesian) (phiMap h₀ h x)
    (fderiv ℝ (fderiv ℝ (liftField L u)) (phiMap h₀ h x) w) w =
      (fderiv ℝ (fderiv ℝ v) x (B w)) (B w) + (fderiv ℝ v x) ((F w) w) := by
  intro v B F
  have hOpenU₀ : IsOpen (liftedTube h₀) := isOpen_liftedTube (continuous_coinduced_dom.mpr hh₀.continuous)
  have hOpenUh : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hPhiX : phiMap h₀ h x ∈ liftedTube h := mapsTo_phiMap_liftedTube hp₀ hp hx
  have hPsiDiff : ContDiff ℝ 2 (psiMap h₀ h) :=
    contDiff_radialMap (hh₀.div hh fun z => (hp _).ne')
  have hPsiDiff1 : ContDiff ℝ 1 (fderiv ℝ (psiMap h₀ h)) :=
    hPsiDiff.fderiv_right (by norm_num)
  have hVeq : ∀ z, v z = liftField L u (phiMap h₀ h z) := fun z =>
    congrArg u (periodicProjection_phiMap h₀ h z).symm
  have hVcont2 : ContDiffOn ℝ 2 v (liftedTube h₀) := by
    have hPhiDiff2 : ContDiff ℝ 2 (phiMap h₀ h) :=
      contDiff_radialMap (hh.div hh₀ fun z => (hp₀ _).ne')
    have hEqV : v = liftField L u ∘ phiMap h₀ h := funext hVeq
    rw [hEqV]
    exact hu.comp hPhiDiff2.contDiffOn (mapsTo_phiMap_liftedTube hp₀ hp)
  have hVDiffAt : ContDiffAt ℝ 2 v x :=
    (hVcont2.contDiffWithinAt hx).contDiffAt (hOpenU₀.mem_nhds hx)
  have hDvDiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hVDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hUeq : (liftField L u) = fun y => v (psiMap h₀ h y) := by
    funext y; rw [hVeq (psiMap h₀ h y), phiMap_psiMap hp₀ hp y]
  have hUeqNhds : fderiv ℝ (liftField L u) =ᶠ[𝓝 (phiMap h₀ h x)]
      fun y => (fderiv ℝ v (psiMap h₀ h y)).comp (fderiv ℝ (psiMap h₀ h) y) := by
    refine Filter.eventually_of_mem (hOpenUh.mem_nhds hPhiX) fun y hy => ?_
    have hPsiY : psiMap h₀ h y ∈ liftedTube h₀ := mapsTo_phiMap_liftedTube hp hp₀ hy
    have hVy : DifferentiableAt ℝ v (psiMap h₀ h y) :=
      (hVcont2.differentiableOn (by norm_num) _ hPsiY).differentiableAt (hOpenU₀.mem_nhds hPsiY)
    have hPsiAt : DifferentiableAt ℝ (psiMap h₀ h) y :=
      hPsiDiff.differentiable (by norm_num) y
    have hComp := hVy.hasFDerivAt.comp y hPsiAt.hasFDerivAt
    rw [hUeq]
    exact hComp.fderiv
  have h1 : HasFDerivAt (fun y => fderiv ℝ v (psiMap h₀ h y))
      ((fderiv ℝ (fderiv ℝ v) x).comp B) (phiMap h₀ h x) := by
    have hPsiAt : HasFDerivAt (psiMap h₀ h) B (phiMap h₀ h x) :=
      (hPsiDiff.differentiable (by norm_num) (phiMap h₀ h x)).hasFDerivAt
    have hDvAt : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x)
        (psiMap h₀ h (phiMap h₀ h x)) := by
      rw [psiMap_phiMap hp₀ hp x]; exact hDvDiff.hasFDerivAt
    exact hDvAt.comp (phiMap h₀ h x) hPsiAt
  have h2 : HasFDerivAt (fderiv ℝ (psiMap h₀ h))
      (fderiv ℝ (fderiv ℝ (psiMap h₀ h)) (phiMap h₀ h x)) (phiMap h₀ h x) :=
    (hPsiDiff1.differentiable one_ne_zero (phiMap h₀ h x)).hasFDerivAt
  have hBilin : HasFDerivAt
      (fun p : (Cartesian →L[ℝ] G) × (Cartesian →L[ℝ] Cartesian) => p.1.comp p.2)
      ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Cartesian) (F := Cartesian) (G := G)).deriv
        (fderiv ℝ v x, B))
      (fderiv ℝ v (psiMap h₀ h (phiMap h₀ h x)), fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) := by
    rw [psiMap_phiMap hp₀ hp x]
    exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Cartesian) (F := Cartesian) (G := G)).hasFDerivAt
      (fderiv ℝ v x, B)
  have hProd : HasFDerivAt (fun y => (fderiv ℝ v (psiMap h₀ h y), fderiv ℝ (psiMap h₀ h) y))
      (((fderiv ℝ (fderiv ℝ v) x).comp B).prod
        (fderiv ℝ (fderiv ℝ (psiMap h₀ h)) (phiMap h₀ h x))) (phiMap h₀ h x) :=
    h1.prodMk h2
  have hCompAt := hBilin.comp (phiMap h₀ h x) hProd
  have hFd2 := (hCompAt.congr_of_eventuallyEq hUeqNhds).fderiv
  have hSubConst : F = fderiv ℝ (fderiv ℝ (psiMap h₀ h)) (phiMap h₀ h x) := by
    have hFdDiff := (hPsiDiff1.differentiable one_ne_zero (phiMap h₀ h x)).hasFDerivAt
    have hCDiff : HasFDerivAt (fun _ : Cartesian => ContinuousLinearMap.id ℝ Cartesian)
        (0 : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)) (phiMap h₀ h x) :=
      hasFDerivAt_const _ _
    exact (hFdDiff.sub hCDiff).fderiv.trans (by simp)
  rw [hFd2, ← hSubConst]
  change ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Cartesian) (F := Cartesian) (G := G)).deriv
      (fderiv ℝ v x, B)
      ((fderiv ℝ (fderiv ℝ v) x) (B w), F w)) w = _
  rw [IsBoundedBilinearMap.deriv_apply]
  dsimp only
  exact add_comm _ _

end RadialFiberMapAndIdentities

section PerturbationJetEstimates

/-- `HolderBudget` of the profile difference `closedPatchJets_of_holderProfile hν₀ (h - h₀)`. -/
theorem closedPatchJets_holderProfile_sub {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (h₀ h : HolderProfile L 10 ν) :
    HolderBudget (closedPatchJets_of_holderProfile hν₀ (h - h₀)) ν (12 * ‖h - h₀‖) := by
  rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
  exact holderBudget_closedPatchJets_of_holderProfile hν₀ (h - h₀)

/-- Uniform pointwise value bound for `liftCircle L f.val` from `HolderProfile L 10 ν`. -/
theorem abs_liftCircle_le_twelve_norm {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (f : HolderProfile L 10 ν) (z : ℝ) :
    |liftCircle L f.val z| ≤ 12 * ‖f‖ := by
  let J := closedPatchJets_of_holderProfile hν₀ f
  have hB := closedPatchJets_holderProfile_sub hν₀ 0 f
  rw [sub_zero] at hB
  obtain ⟨M, H, hBd, hSum⟩ := hB
  have hM0 : M 0 ≤ 12 * ‖f‖ := by
    have h1 := Finset.single_le_sum
      (fun j hj => hBd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ 10))
    linarith [hBd.H_nonneg]
  have hValJet0 : J.value z = (continuousMultilinearCurryFin0 ℝ ℝ ℝ) (J.jet 0 z) :=
    congrArg (J.jet 0 z) (Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0)
  have hPt : ‖J.value z‖ ≤ M 0 := by
    rw [hValJet0, LinearIsometryEquiv.norm_map]
    exact hBd.jet_le 0 (Nat.zero_le 10) z (subset_closure (mem_univ z))
  change ‖liftCircle L f.val z‖ ≤ _ at hPt
  rw [Real.norm_eq_abs] at hPt
  exact hPt.trans hM0

theorem closedPatchJets_pertDiff {R ν : ℝ} (hR : 0 < R) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) :
    ∃ C_pd ≥ 0, ∀ {α β : ℝ → ℝ}
      (Jα : ClosedPatchJets (univ : Set ℝ) α k) (Jβ : ClosedPatchJets (univ : Set ℝ) β k)
      {Bα Bβ : ℝ}, HolderBudget Jα ν Bα → HolderBudget Jβ ν Bβ →
      ∃ J : ClosedPatchJets (openStrip R) (pertDiff α β) k,
        HolderBudget J ν (C_pd * (Bα + Bβ)) := by
  let zProj : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hzNorm : ‖zProj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le v 2
  let smulTr : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight trProjCLM
  have hSmulTr : ‖smulTr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • trProjCLM‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg r) norm_trProjCLM_le
  let smulRightProj : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    { toFun := fun w => (EuclideanSpace.proj (2 : Fin 3)).smulRight w
      map_add' := fun w₁ w₂ => by ext v i; simp [add_apply]
      map_smul' := fun c w => by ext v i; simp [smul_apply, smul_eq_mul]; ring
      cont := by
        let lm : Cartesian →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian) :=
          { toFun := fun w => (EuclideanSpace.proj (2 : Fin 3)).smulRight w
            map_add' := fun w₁ w₂ => by ext v i; simp [add_apply]
            map_smul' := fun c w => by ext v i; simp [smul_apply, smul_eq_mul]; ring }
        exact (lm.mkContinuous 1 fun w => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖v 2 • w‖ ≤ 1 * ‖w‖ * ‖v‖
          rw [one_mul, norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 2) (norm_nonneg w)).continuous }
  have hSmulRightProj : ‖smulRightProj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖v 2 • w‖ ≤ 1 * ‖w‖ * ‖v‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 2) (norm_nonneg w)
  let scaleBilin : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hScaleNorm : ∀ b : ℝ, ∀ w : Cartesian, ‖scaleBilin b w‖ ≤ 1 * ‖b‖ * ‖w‖ := fun b w => by
    change ‖b • w‖ ≤ 1 * ‖b‖ * ‖w‖
    rw [one_mul, norm_smul]
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := Cartesian) k
  let e0 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let e1 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have he0 : ‖e0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have he1 : ‖e1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  let C_out := 1 + 2 * C_bil * 1 * (3 * R + 2)
  refine ⟨C_out, by positivity, ?_⟩
  intro α β Jα Jβ Bα Bβ hBα hBβ
  have hBα_nn := holderBudget_nonneg hBα
  have hBβ_nn := holderBudget_nonneg hBβ
  let JαZ := closedPatchJetsCompLinear (isOpen_openStrip R) zProj (fun _ _ => mem_univ _) Jα
  have hJαZ := holderBudget_closedPatchJetsCompLinear (isOpen_openStrip R) zProj hzNorm
    (fun _ _ => mem_univ _) hν₀ hBα
  let Jt0 := closedPatchJetsCompCLM smulTr JαZ
  have hJt0 : HolderBudget Jt0 ν Bα :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM smulTr hJαZ)
      (mul_le_of_le_one_left hBα_nn hSmulTr)
  let JβZ := closedPatchJetsCompLinear (isOpen_openStrip R) zProj (fun _ _ => mem_univ _) Jβ
  have hJβZ := holderBudget_closedPatchJetsCompLinear (isOpen_openStrip R) zProj hzNorm
    (fun _ _ => mem_univ _) hν₀ hBβ
  let Jx0 := closedPatchJets_transverseCoord hR 0 k
  let Jx1 := closedPatchJets_transverseCoord hR 1 k
  have hJx0 := holderBudget_closedPatchJets_transverseCoord hR hν₀ hν₁ 0 k
  have hJx1 := holderBudget_closedPatchJets_transverseCoord hR hν₀ hν₁ 1 k
  let Je0 := closedPatchJetsCompCLM e0 Jx0
  let Je1 := closedPatchJetsCompCLM e1 Jx1
  have hJe0 : HolderBudget Je0 ν (3 * R + 2) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e0 hJx0) (mul_le_of_le_one_left (by positivity) he0)
  have hJe1 : HolderBudget Je1 ν (3 * R + 2) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e1 hJx1) (mul_le_of_le_one_left (by positivity) he1)
  let Jtr := closedPatchJetsAdd Je0 Je1
  have hJtr : HolderBudget Jtr ν (2 * (3 * R + 2)) := by
    have hA := holderBudget_closedPatchJetsAdd hJe0 hJe1
    exact holderBudget_mono hA (by ring_nf; rfl)
  obtain ⟨Jbw, hJbw⟩ := hBil scaleBilin 1 zero_le_one hScaleNorm (convex_openStrip R) JβZ Jtr hν₀ hν₁ hJβZ hJtr
  let Jt1 := closedPatchJetsCompCLM smulRightProj Jbw
  have hJt1 : HolderBudget Jt1 ν (1 * (C_bil * 1 * Bβ * (2 * (3 * R + 2)))) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM smulRightProj hJbw)
      (mul_le_mul_of_nonneg_right hSmulRightProj (holderBudget_nonneg hJbw))
  let Jsum := closedPatchJetsAdd Jt0 Jt1
  have hJsum : HolderBudget Jsum ν (C_out * (Bα + Bβ)) := by
    have hA := holderBudget_closedPatchJetsAdd hJt0 hJt1
    refine holderBudget_mono hA ?_
    calc Bα + 1 * (C_bil * 1 * Bβ * (2 * (3 * R + 2)))
        ≤ (Bα + Bβ) + 2 * C_bil * 1 * (3 * R + 2) * (Bα + Bβ) := by
          have hNonneg : 0 ≤ 2 * C_bil * 1 * (3 * R + 2) * Bα := by positivity
          linarith
      _ = C_out * (Bα + Bβ) := by dsimp [C_out]; ring
  have hSrp : ∀ w v : Cartesian, smulRightProj w v = v 2 • w := fun _ _ => rfl
  have hEqOn : EqOn (fun x => smulTr (α (zProj x)) + smulRightProj (scaleBilin (β (zProj x)) (e0 (x 0) + e1 (x 1))))
      (pertDiff α β) (openStrip R) := by
    intro x _
    ext v i
    simp only [add_apply, hSrp, pertDiff_apply]
    fin_cases i <;>
      simp [smulTr, scaleBilin, e0, e1, zProj, trProjCLM_apply, smul_eq_mul] <;>
      ring
  obtain ⟨M, H, hB, hSum⟩ := hJsum
  exact ⟨Jsum.transfer hEqOn, ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩⟩

/-- Pointwise radial graph pullback preserves `HasClosedTubeHolder` for orders `k ≤ 9`. -/
theorem pullback_hasClosedTubeHolder {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ h : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z) (hp : ∀ z, 0 < h z)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (hk : k ≤ 9) {g : PeriodicSpace L → G}
    (hg : HasClosedTubeHolder L h.val k ν g) :
    HasClosedTubeHolder L h₀.val k ν (fun q => g (fiberMap h₀ h q)) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  obtain ⟨h_min₀, h_min₀_pos, hMin₀⟩ := exists_pos_min_liftCircle (Fact.out : 0 < L) hc₀ hp₀
  let h_max₀ : ℝ := max (12 * ‖h₀‖) h_min₀
  have h_le₀ : h_min₀ ≤ h_max₀ := le_max_right _ _
  have hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀ := fun z =>
    ((le_abs_self _).trans (abs_liftCircle_le_twelve_norm hν₀ h₀ z)).trans (le_max_left _ _)
  let R₀ : ℝ := h_max₀ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hh₀_jets : ContDiff ℝ 10 (liftCircle L h₀.val) := h₀.property.1
  have hh_jets : ContDiff ℝ 10 (liftCircle L h.val) := h.property.1
  -- Construct `QuasiconvexMVT` on `liftedTube h₀`
  let D₀ : ℝ := 12 * ‖h₀‖
  let Jh₀ := closedPatchJets_of_holderProfile hν₀ h₀
  have hJh₀ : HolderBudget Jh₀ ν (12 * ‖h₀‖) := by
    rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
    exact holderBudget_closedPatchJets_of_holderProfile hν₀ h₀
  have hD₀ : ∀ z : ℝ, |deriv (liftCircle L h₀.val) z| ≤ D₀ := fun z => by
    obtain ⟨M, H, hB, hSum⟩ := hJh₀
    have hM1 : M 1 ≤ D₀ := by
      have h1 := Finset.single_le_sum
        (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (by omega : 1 < 10 + 1))
      dsimp [D₀]
      linarith [hB.H_nonneg]
    have h1 := hB.jet_le 1 (by omega) z (subset_closure (mem_univ z))
    have hDerivEq : |deriv (liftCircle L h₀.val) z| ≤ ‖Jh₀.jet 1 z‖ := by
      change |deriv (liftCircle L h₀.val) z| ≤ ‖iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z‖
      have hOp := (iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z).le_opNorm (fun _ => (1 : ℝ))
      have hVal : (iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z) (fun _ => (1 : ℝ)) =
          deriv (liftCircle L h₀.val) z := by
        rw [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]
        simp
      rw [hVal] at hOp
      simpa [Real.norm_eq_abs] using hOp
    exact hDerivEq.trans (h1.trans hM1)
  have hMVT₀ := quasiconvexMVT_liftedTube_of_bounds (hh₀_jets.of_le (by norm_num)) hp₀
    h_min₀_pos h_le₀ (by dsimp [D₀]; positivity) hMin₀ hMax₀ hD₀
  -- Jets for `ratioFn h₀ h` on `ℝ`
  let Jh := closedPatchJets_of_holderProfile hν₀ h
  have hJh := holderBudget_closedPatchJets_of_holderProfile hν₀ h
  obtain ⟨Binv₀, hBinv₀_nn, hInv₀⟩ :=
    exists_closedPatchJets_inv (E := ℝ) 10 ν h_min₀ (12 * ‖h₀‖) hν₀ hν₁ h_min₀_pos (by positivity)
  obtain ⟨Jinv₀, hJinv₀⟩ := hInv₀ convex_univ Jh₀
    (fun z _ => hMin₀ z) hJh₀
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ) 10
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  obtain ⟨Ja, hJa⟩ := hBil Bmul 1 zero_le_one hBmul convex_univ Jh Jinv₀ hν₀ hν₁
    (by simpa [Nat.cast_ofNat] using hJh) hJinv₀
  let Ja_ratio := Ja.transfer (g := ratioFn h₀ h) (fun z _ => rfl)
  have hJa_ratio : HolderBudget Ja_ratio ν (C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) := by
    obtain ⟨M, H, hB, hSum⟩ := hJa
    exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hEval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul]; simpa [eval1] using T.le_opNorm (1 : ℝ)
  let Jda_clean := closedPatchJetsCompCLM eval1 Ja_ratio.derivative
  have hDaEq : EqOn (eval1 ∘ fderivWithin ℝ (ratioFn h₀ h) univ) (deriv (ratioFn h₀ h)) univ := fun z _ => by
    change fderivWithin ℝ (ratioFn h₀ h) univ z 1 = deriv (ratioFn h₀ h) z
    rw [fderivWithin_univ, fderiv_eq_smul_deriv]
    simp
  let Jda := Jda_clean.transfer hDaEq
  have hJda_bud : HolderBudget Jda ν (C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) := by
    obtain ⟨M, H, hB, hSum⟩ := hJa_ratio
    have hD : HolderBudget Ja_ratio.derivative ν (C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) := by
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hC := holderBudget_mono (holderBudget_closedPatchJetsCompCLM eval1 hD)
      (mul_le_of_le_one_left (by positivity) hEval1)
    obtain ⟨M', H', hB', hSum'⟩ := hC
    exact ⟨M', H', ⟨hB'.M_nonneg, hB'.H_nonneg, hB'.jet_le, hB'.increment_le⟩, hSum'⟩
  let Ja9_raw : ClosedPatchJets (univ : Set ℝ) (fun z => ratioFn h₀ h z + (-1 : ℝ)) 9 :=
    closedPatchJetsAdd (closedPatchJetsOfLe Ja_ratio (by omega : 9 ≤ 10))
      (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst isOpen_univ (-1 : ℝ) 9)
  have hJa9_eq : EqOn (fun z => ratioFn h₀ h z + (-1 : ℝ)) (fun z => ratioFn h₀ h z - 1) univ :=
    fun z _ => (sub_eq_add_neg _ _).symm
  let Ja9 := Ja9_raw.transfer hJa9_eq
  have hJa9_bud : HolderBudget Ja9 ν (4 * (C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) + ‖(-1 : ℝ)‖) := by
    have h1 := holderBudget_ofLe_univ hν₀ hν₁ Ja_ratio hJa_ratio (by omega : 9 ≤ 10)
    have h2 := AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst
      (E := ℝ) (F₁ := ℝ) isOpen_univ (-1 : ℝ) 9 (β := ν)
    have hA := holderBudget_closedPatchJetsAdd h1 h2
    obtain ⟨M, H, hB, hSum⟩ := hA
    exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩
  obtain ⟨C_pd1, hCpd1_nn, hPd1⟩ := closedPatchJets_pertDiff (show 0 < R₀ + 1 by linarith) hν₀ hν₁ 9
  obtain ⟨J_pd1, hJpd1⟩ := hPd1 Ja9 Jda hJa9_bud hJda_bud
  let J_dphi_strip1 := closedPatchJetsAdd J_pd1
    (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst (isOpen_openStrip (R₀ + 1)) (ContinuousLinearMap.id ℝ Cartesian) 9)
  have hDphiEq_strip1 : EqOn (fun x => pertDiff (fun z => ratioFn h₀ h z - 1) (deriv (ratioFn h₀ h)) x +
      ContinuousLinearMap.id ℝ Cartesian) (fderiv ℝ (phiMap h₀ h)) (openStrip (R₀ + 1)) := fun x _ => by
    rw [fderiv_phiMap (hh₀_jets.of_le (by norm_num)) (hh_jets.of_le (by norm_num)) hp₀ x]
    rw [← sub_add_cancel (radialDifferential (ratioFn h₀ h (x 2)) (deriv (ratioFn h₀ h) (x 2)) x)
      (ContinuousLinearMap.id ℝ Cartesian), radialDifferential_sub_id]
    rfl
  let J_dphi_full1 := J_dphi_strip1.transfer hDphiEq_strip1
  let B_dphi1 := C_pd1 * (4 * (C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) + ‖(-1 : ℝ)‖ +
      C_bil * 1 * ((10 + 2) * ‖h‖) * Binv₀) + ‖ContinuousLinearMap.id ℝ Cartesian‖
  have hJ_dphi_full1 : HolderBudget J_dphi_full1 ν B_dphi1 := by
    have hBud := holderBudget_closedPatchJetsAdd hJpd1
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst
        (E := Cartesian) (F₁ := Cartesian →L[ℝ] Cartesian) (isOpen_openStrip (R₀ + 1))
        (ContinuousLinearMap.id ℝ Cartesian) 9 (β := ν))
    obtain ⟨M, H, hB, hSum⟩ := hBud
    exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩
  let J_dphi_k1 := closedPatchJetsOfLe J_dphi_full1 hk
  have hJ_dphi_k1 := holderBudget_ofLe_mvt (quasiconvexMVT_of_convex (convex_openStrip (R₀ + 1)))
    J_dphi_full1 hν₀ hν₁ hJ_dphi_full1 hk
  have hSubStrip1 : liftedTube h₀.val ⊆ openStrip (R₀ + 1) := fun x hx =>
    liftedClosedTube_subset_openStrip hc₀ hp₀
      (fun z => (hMax₀ z).trans_lt (by dsimp [R₀]; linarith))
      ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx)
  have hClSubStrip1 : closure (liftedTube h₀.val) ⊆ openStrip (R₀ + 1) := fun x hx =>
    liftedClosedTube_subset_openStrip hc₀ hp₀
      (fun z => (hMax₀ z).trans_lt (by dsimp [R₀]; linarith))
      ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx)
  let J_dphi_tube : ClosedPatchJets (liftedTube h₀.val) (fderiv ℝ (phiMap h₀ h)) k :=
    { isOpen := isOpen_liftedTube hc₀
      contDiffOn := J_dphi_k1.contDiffOn.mono hSubStrip1
      jet := J_dphi_k1.jet
      agree := fun j hj x hx => by
        rw [J_dphi_k1.agree j hj (hSubStrip1 hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_openStrip (R₀ + 1)) (hSubStrip1 hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_liftedTube hc₀) hx]
      continuous := fun j hj => (J_dphi_k1.continuous j hj).mono (closure_mono hSubStrip1) }
  have hJ_dphi_tube_bud : HolderBudget J_dphi_tube ν ((3 + 1) * B_dphi1) := by
    obtain ⟨M, H, hB, hSum⟩ := hJ_dphi_k1
    refine ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg,
      fun j hj x hx => hB.jet_le j hj x (closure_mono hSubStrip1 hx),
      fun x hx y hy hxy => hB.increment_le x (closure_mono hSubStrip1 hx) y
        (closure_mono hSubStrip1 hy) hxy⟩, hSum⟩
  have hDphiBound : ∀ x ∈ openStrip (R₀ + 1), ‖fderiv ℝ (phiMap h₀ h) x‖ ≤ (3 + 1) * B_dphi1 := by
    intro x hx
    obtain ⟨M, H, hB, hSum⟩ := hJ_dphi_k1
    have hM0 : M 0 ≤ (3 + 1) * B_dphi1 := by
      have h1 := Finset.single_le_sum
        (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ k))
      linarith [hB.H_nonneg]
    have hJet := hB.jet_le 0 (Nat.zero_le k) x (subset_closure hx)
    have hVal0 : J_dphi_k1.value x = (continuousMultilinearCurryFin0 ℝ Cartesian (Cartesian →L[ℝ] Cartesian))
        (J_dphi_k1.jet 0 x) := congrArg (J_dphi_k1.jet 0 x) (Subsingleton.elim (Fin.elim0 : Fin 0 → Cartesian) 0)
    rw [← J_dphi_k1.value_eq hx, hVal0, LinearIsometryEquiv.norm_map]
    exact hJet.trans hM0
  have hPhiLip : ∀ x ∈ closure (liftedTube h₀.val), ∀ y ∈ closure (liftedTube h₀.val),
      ‖phiMap h₀ h x - phiMap h₀ h y‖ ≤ ((3 + 1) * B_dphi1) * dist x y := by
    intro x hx y hy
    have hDiffOn : DifferentiableOn ℝ (phiMap h₀ h) (openStrip (R₀ + 1)) :=
      ((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (hp₀ _).ne')).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 10)).differentiable one_ne_zero |>.differentiableOn
    simpa [dist_eq_norm] using (convex_openStrip (R₀ + 1)).norm_image_sub_le_of_norm_fderivWithin_le
      (fun z hz => (hDiffOn z hz))
      (fun z hz => by rw [fderivWithin_of_isOpen (isOpen_openStrip (R₀ + 1)) hz]; exact hDphiBound z hz)
      (hClSubStrip1 hy) (hClSubStrip1 hx)
  have hPhiCont : ContinuousOn (phiMap h₀ h) (closure (liftedTube h₀.val)) :=
    ((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (hp₀ _).ne')).continuous).continuousOn
  have hPhiDiff : ∀ x ∈ liftedTube h₀.val, HasFDerivAt (phiMap h₀ h) (fderiv ℝ (phiMap h₀ h) x) x :=
    fun x _ => ((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (hp₀ _).ne')).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 10)).differentiable one_ne_zero x |>.hasFDerivAt
  rcases id hg with ⟨Jg, hgVal, Mg, Hg, hBg⟩
  have hBudG : HolderBudget Jg ν (closedTubeHolderNorm L h.val k ν g) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jg hgVal]
    exact holderBudget_of_holderBound hBg
  obtain ⟨C_comp, hCcomp_nn, hComp⟩ := exists_closedPatchJets_comp_of_derivBudget
    (E := Cartesian) (V := Cartesian) k ν
    (4 * (h_max₀ + D₀ + 1) * (h_min₀⁻¹ + (h_max₀ + 1) * D₀ * h_min₀⁻¹ ^ 2 + 1))
    ((3 + 1) * B_dphi1) ((3 + 1) * B_dphi1) hν₀ hν₁ hMVT₀.nonneg
    (holderBudget_nonneg hJ_dphi_tube_bud)
    (holderBudget_nonneg hJ_dphi_tube_bud)
  obtain ⟨J_comp, hJcomp⟩ := hComp hMVT₀ (mapsTo_phiMap_liftedTube hp₀ hp)
    hPhiCont hPhiLip hPhiDiff J_dphi_tube Jg hJ_dphi_tube_bud hBudG
  have hEqOpen : EqOn (fun x => liftField L g (phiMap h₀ h x))
      (liftField L (fun q => g (fiberMap h₀ h q))) (liftedTube h₀.val) := fun x _ =>
    congrArg g (periodicProjection_phiMap h₀ h x)
  let J_out := J_comp.transfer hEqOpen
  have hValOut : EqOn J_out.value (liftField L (fun q => g (fiberMap h₀ h q))) (liftedClosedTube h₀.val) := by
    intro x hx
    have hCl : closure (liftedTube h₀.val) = liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm
    have hCont1 : ContinuousOn J_out.value (liftedClosedTube h₀.val) := by
      rw [← hCl]; exact closedPatchJets_value_continuousOn J_out
    have hCont2 : ContinuousOn (liftField L (fun q => g (fiberMap h₀ h q))) (liftedClosedTube h₀.val) := by
      have hEqCl : EqOn (liftField L (fun q => g (fiberMap h₀ h q)))
          (liftField L g ∘ phiMap h₀ h) (liftedClosedTube h₀.val) := fun y _ =>
        congrArg g (periodicProjection_phiMap h₀ h y).symm
      refine ContinuousOn.congr ?_ hEqCl
      exact (continuousOn_liftedClosedTube_of_hasClosedTubeHolder hc hp hg).comp
        (hCl ▸ hPhiCont) (mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp)
    have hxCl : x ∈ closure (liftedTube h₀.val) := hCl.symm ▸ hx
    obtain ⟨xSeq, hxMem, hxTend⟩ := mem_closure_iff_seq_limit.mp hxCl
    have hSubCl : liftedTube h₀.val ⊆ liftedClosedTube h₀.val := fun _ hy => hCl ▸ subset_closure hy
    have hT1 : Tendsto (fun n => J_out.value (xSeq n)) atTop (𝓝 (J_out.value x)) :=
      (hCont1.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
          (Eventually.of_forall fun n => hSubCl (hxMem n)))
    have hT2 : Tendsto (fun n => liftField L (fun q => g (fiberMap h₀ h q)) (xSeq n))
        atTop (𝓝 (liftField L (fun q => g (fiberMap h₀ h q)) x)) :=
      (hCont2.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
          (Eventually.of_forall fun n => hSubCl (hxMem n)))
    exact tendsto_nhds_unique hT1 (hT2.congr fun n => (J_out.value_eq (hxMem n)).symm)
  obtain ⟨M_out, H_out, hB_out, _⟩ := hJcomp
  exact ⟨J_out, hValOut, M_out, H_out, ⟨hB_out.M_nonneg, hB_out.H_nonneg, hB_out.jet_le, hB_out.increment_le⟩⟩

private theorem abs_iteratedDeriv_cos_sin_le_one :
    ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n Real.cos x| ≤ 1 ∧ |iteratedDeriv n Real.sin x| ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro x
    simpa [iteratedDeriv_zero] using ⟨Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  | succ n ih =>
    intro x
    have hDcos : deriv Real.cos = -Real.sin := funext fun y => by simp
    have hDsin : deriv Real.sin = Real.cos := funext fun y => by simp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hDcos, hDsin, iteratedDeriv_neg, abs_neg]
    exact ⟨(ih x).2, (ih x).1⟩

private theorem holderBudget_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} (hfg : EqOn f g U) {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget (J.transfer hfg) β B :=
  let ⟨M, H, hB, hSum⟩ := hJ
  ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

private theorem holderBudget_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f (k + 1)} {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget J.derivative β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
  have hS : ∑ i ∈ Finset.range (k + 1), M (i + 1) ≤ ∑ i ∈ Finset.range (k + 1 + 1), M i := by
    conv_rhs => rw [Finset.sum_range_succ']
    linarith [hB.M_nonneg 0 (Nat.zero_le _)]
  linarith

private theorem closedPatchJets_trig_aux {ν : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hBd : ∀ j x, |iteratedDeriv j f x| ≤ 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) :
    ∃ J : ClosedPatchJets (univ : Set ℝ) f k, HolderBudget J ν ((k + 1 : ℝ) + 2) := by
  let J : ClosedPatchJets (univ : Set ℝ) f k :=
    { isOpen := isOpen_univ
      contDiffOn := (hf.of_le le_top).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j f
      agree := fun j _ x _ => (iteratedFDerivWithin_of_isOpen j isOpen_univ (mem_univ x)).symm
      continuous := fun j _ => (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn }
  refine ⟨J, fun _ => 1, 2, ⟨fun _ _ => zero_le_one, by positivity, ?_, ?_⟩, ?_⟩
  · intro j _ x _
    change ‖iteratedFDeriv ℝ j f x‖ ≤ 1
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hBd j x
  · intro x _ y _ _
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ 2 * dist x y ^ ν
    have hN : ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ 1 * dist x y := by
      rw [one_mul, Real.dist_eq, ← Real.norm_eq_abs]
      refine le_trans ?_ (le_of_eq (one_mul _))
      exact convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
        (fun z _ => ((hf.differentiable_iteratedFDeriv (by simp)) z).differentiableWithinAt)
        (fun z _ => by
          rw [fderivWithin_univ, norm_fderiv_iteratedFDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            Real.norm_eq_abs]
          exact hBd (k + 1) z)
        (mem_univ y) (mem_univ x)
    have hN2 : ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ 2 := by
      have hx1 : ‖iteratedFDeriv ℝ k f x‖ ≤ 1 := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; exact hBd k x
      have hy1 : ‖iteratedFDeriv ℝ k f y‖ ≤ 1 := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; exact hBd k y
      calc ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖
          ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k f y‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hx1 hy1
        _ = 2 := by norm_num
    rcases le_or_gt (dist x y) 1 with hLe | hGt
    · calc ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖
          ≤ dist x y := by linarith
        _ ≤ dist x y ^ ν := Real.self_le_rpow_of_le_one dist_nonneg hLe hν₁
        _ ≤ 2 * dist x y ^ ν := le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg ν) (by norm_num)
    · calc ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖
          ≤ 2 * 1 := by linarith
        _ ≤ 2 * dist x y ^ ν :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hGt.le hν₀) (by positivity)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith

theorem closedPatchJets_cos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) :
    ∃ J : ClosedPatchJets (univ : Set ℝ) Real.cos k, HolderBudget J ν ((k + 1 : ℝ) + 2) :=
  closedPatchJets_trig_aux Real.cos Real.contDiff_cos
    (fun j x => (abs_iteratedDeriv_cos_sin_le_one j x).1) hν₀ hν₁ k

theorem closedPatchJets_sin {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) :
    ∃ J : ClosedPatchJets (univ : Set ℝ) Real.sin k, HolderBudget J ν ((k + 1 : ℝ) + 2) :=
  closedPatchJets_trig_aux Real.sin Real.contDiff_sin
    (fun j x => (abs_iteratedDeriv_cos_sin_le_one j x).2) hν₀ hν₁ k

private theorem closedPatchJets_Ioo_of_contDiff {R ν : ℝ} (hR : 0 < R)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) :
    ∃ (J : ClosedPatchJets (Ioo (-R) R) ψ k) (B : ℝ), 0 ≤ B ∧ HolderBudget J ν B := by
  have hSubOpen : Icc (-R) R ⊆ Ioo (-R - 1) (R + 1) := fun z hz => by
    constructor <;> linarith [hz.1, hz.2]
  have hSubC : Icc (-R) R ⊆ Icc (-R - 1) (R + 1) := fun z hz =>
    ⟨(hSubOpen hz).1.le, (hSubOpen hz).2.le⟩
  have hBd : ∀ j : ℕ, ∃ C ≥ 0, j ≤ k + 1 → ∀ x ∈ Icc (-R - 1) (R + 1), ‖iteratedFDeriv ℝ j ψ x‖ ≤ C := by
    intro j
    by_cases hj : j ≤ k + 1
    · have hCont : ContinuousOn (iteratedFDeriv ℝ j ψ) (Icc (-R - 1) (R + 1)) :=
        (hψ.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
      exact ⟨max C 0, le_max_right _ _, fun _ x hx => (hC x hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun hContra => absurd hContra hj⟩
  let M : ℕ → ℝ := fun j => (hBd j).choose
  have hM_nn : ∀ j, 0 ≤ M j := fun j => (hBd j).choose_spec.1
  have hM_bd : ∀ j ≤ k + 1, ∀ x ∈ Icc (-R - 1) (R + 1), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M j :=
    fun j hj => (hBd j).choose_spec.2 hj
  have hCl : closure (Ioo (-R) R) = Icc (-R) R := closure_Ioo (by linarith : -R ≠ R)
  let H : ℝ := M (k + 1) + 2 * M k
  let J : ClosedPatchJets (Ioo (-R) R) ψ k :=
    { isOpen := isOpen_Ioo
      contDiffOn := (hψ.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j ψ
      agree := fun j _ x hx => (iteratedFDerivWithin_of_isOpen j isOpen_Ioo hx).symm
      continuous := fun j hj =>
        (hψ.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_trans hj (Nat.le_succ k))).continuousOn }
  refine ⟨J, (∑ j ∈ Finset.range (k + 1), M j) + H, by
      refine add_nonneg (Finset.sum_nonneg fun j _ => hM_nn j) ?_
      dsimp [H]; exact add_nonneg (hM_nn _) (mul_nonneg (by norm_num) (hM_nn _)),
    ⟨M, H, ⟨fun j _ => hM_nn j, by dsimp [H]; exact add_nonneg (hM_nn _) (mul_nonneg (by norm_num) (hM_nn _)),
      ?_, ?_⟩, le_rfl⟩⟩
  · intro j hj x hx
    rw [hCl] at hx
    exact hM_bd j (Nat.le_trans hj (Nat.le_succ k)) x (hSubC hx)
  · intro x hx y hy _
    rw [hCl] at hx hy
    change ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖ ≤ H * dist x y ^ ν
    have hDiff : Differentiable ℝ (iteratedFDeriv ℝ k ψ) :=
      hψ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hLip : ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖ ≤ M (k + 1) * dist x y := by
      simpa [dist_eq_norm] using (convex_Ioo (-R - 1) (R + 1)).norm_image_sub_le_of_norm_fderivWithin_le
        (fun z _ => (hDiff z).differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hz, norm_fderiv_iteratedFDeriv]
          exact hM_bd (k + 1) le_rfl z ⟨hz.1.le, hz.2.le⟩)
        (hSubOpen hy) (hSubOpen hx)
    have hDiam : ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖ ≤ 2 * M k := by
      calc ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖
          ≤ ‖iteratedFDeriv ℝ k ψ x‖ + ‖iteratedFDeriv ℝ k ψ y‖ := norm_sub_le _ _
        _ ≤ M k + M k := add_le_add (hM_bd k (Nat.le_succ k) x (hSubC hx))
            (hM_bd k (Nat.le_succ k) y (hSubC hy))
        _ = 2 * M k := by ring
    rcases le_or_gt (dist x y) 1 with hLe | hGt
    · calc ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖
          ≤ M (k + 1) * dist x y := hLip
        _ ≤ M (k + 1) * dist x y ^ ν :=
          mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one dist_nonneg hLe hν₁) (hM_nn (k + 1))
        _ ≤ H * dist x y ^ ν := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg ν)
          dsimp [H]; linarith [hM_nn k]
    · calc ‖iteratedFDeriv ℝ k ψ x - iteratedFDeriv ℝ k ψ y‖
          ≤ (2 * M k) * 1 := by linarith
        _ ≤ (2 * M k) * dist x y ^ ν :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hGt.le hν₀) (mul_nonneg (by norm_num) (hM_nn k))
        _ ≤ H * dist x y ^ ν := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg ν)
          dsimp [H]; linarith [hM_nn (k + 1)]

/-- Restrict a `ClosedPatchJets` from `openStrip R` (`R > h_max₀`) to `liftedTube h₀`,
preserving `HolderBudget` and extending `value_eq` onto `liftedClosedTube h₀`. -/
theorem closedPatchJets_mono_openStrip {L R ν : ℝ} {h₀ : AddCircle L → ℝ}
    (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z) (hMax : ∀ z, liftCircle L h₀ z < R)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cartesian → F} {k : ℕ}
    (J : ClosedPatchJets (openStrip R) f k) {B : ℝ} (hB : HolderBudget J ν B) :
    ∃ Jt : ClosedPatchJets (liftedTube h₀) f k,
      EqOn Jt.value f (liftedClosedTube h₀) ∧ HolderBudget Jt ν B := by
  have hSub : liftedTube h₀ ⊆ openStrip R := fun x hx =>
    liftedClosedTube_subset_openStrip hc₀ hp₀ hMax
      ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx)
  have hClSub : liftedClosedTube h₀ ⊆ openStrip R :=
    liftedClosedTube_subset_openStrip hc₀ hp₀ hMax
  let Jt : ClosedPatchJets (liftedTube h₀) f k :=
    { isOpen := isOpen_liftedTube hc₀
      contDiffOn := J.contDiffOn.mono hSub
      jet := J.jet
      agree := fun j hj x hx => by
        rw [J.agree j hj (hSub hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_openStrip R) (hSub hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_liftedTube hc₀) hx]
      continuous := fun j hj => (J.continuous j hj).mono (closure_mono hSub) }
  obtain ⟨M, H, hBd, hSum⟩ := hB
  refine ⟨Jt, fun x hx => J.value_eq (hClSub hx), M, H, ⟨hBd.M_nonneg, hBd.H_nonneg,
    fun j hj x hx => hBd.jet_le j hj x (closure_mono hSub hx),
    fun x hx y hy hxy => hBd.increment_le x (closure_mono hSub hx) y (closure_mono hSub hy) hxy⟩, hSum⟩

private theorem exists_ratio_perturbation_jets {L ν h_min₀ h_max₀ : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_min₀_pos : 0 < h_min₀) (h_le₀ : h_min₀ ≤ h_max₀)
    (h₀ : HolderProfile L 10 ν)
    (hMin₀ : ∀ z : ℝ, h_min₀ ≤ liftCircle L h₀.val z)
    (hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀) :
    ∃ (C_rat C_b9 C_dinv9 C_binv9 C_a2_8 : ℝ),
      0 ≤ C_rat ∧ 0 ≤ C_b9 ∧ 0 ≤ C_dinv9 ∧ 0 ≤ C_binv9 ∧ 0 ≤ C_a2_8 ∧
      ∀ h : HolderProfile L 10 ν, ‖h - h₀‖ ≤ min 1 (h_min₀ / 24) →
        (∀ z, 0 < h z) ∧
        (∀ z, h_min₀ / 2 ≤ liftCircle L h.val z ∧ liftCircle L h.val z ≤ 2 * h_max₀) ∧
        ‖h‖ ≤ ‖h₀‖ + 1 ∧
        (∀ z : ℝ, ratioFn h₀ h z ≤ 3 / 2) ∧
        (∃ Ja_sub : ClosedPatchJets (univ : Set ℝ) (fun z => ratioFn h₀ h z - 1) 10,
          HolderBudget Ja_sub ν (C_rat * ‖h - h₀‖)) ∧
        (∃ Jda : ClosedPatchJets (univ : Set ℝ) (deriv (ratioFn h₀ h)) 9,
          HolderBudget Jda ν (C_rat * ‖h - h₀‖)) ∧
        (∃ Jb9 : ClosedPatchJets (univ : Set ℝ) (fun z => invRatioFn h₀ h z - 1) 9,
          HolderBudget Jb9 ν (C_b9 * ‖h - h₀‖)) ∧
        (∃ JdInv : ClosedPatchJets (univ : Set ℝ) (deriv (invRatioFn h₀ h)) 9,
          HolderBudget JdInv ν (C_dinv9 * ‖h - h₀‖)) ∧
        (∃ Jbinv : ClosedPatchJets (univ : Set ℝ)
            (fun z => -(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z) 9,
          HolderBudget Jbinv ν (C_binv9 * ‖h - h₀‖)) ∧
        (∃ Ja2_1d : ClosedPatchJets (univ : Set ℝ) (fun z => ratioFn h₀ h z ^ 2 - 1) 8,
          HolderBudget Ja2_1d ν (C_a2_8 * ‖h - h₀‖)) := by
  have hh₀_jets : ContDiff ℝ 10 (liftCircle L h₀.val) := h₀.property.1
  let Jh₀ : ClosedPatchJets (univ : Set ℝ) (liftCircle L h₀.val) 10 :=
    closedPatchJets_of_holderProfile hν₀ h₀
  have hJh₀ : HolderBudget Jh₀ ν (12 * ‖h₀‖) := by
    rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
    exact holderBudget_closedPatchJets_of_holderProfile hν₀ h₀
  obtain ⟨Binv₀, hBinv₀_nn, hInv₀⟩ := exists_closedPatchJets_inv (E := ℝ) 10 ν h_min₀ (12 * ‖h₀‖)
    hν₀ hν₁ h_min₀_pos (by positivity)
  obtain ⟨Jinv₀, hJinv₀⟩ := hInv₀ convex_univ Jh₀
    (fun z _ => by rw [Jh₀.value_eq (mem_univ z)]; exact hMin₀ z) hJh₀
  obtain ⟨C_bil1, hC_bil1, hBil1_10⟩ := exists_closedPatchJets_bilinear (E := ℝ) 10
  obtain ⟨C_bil1_9, hC_bil1_9, hBil1_9⟩ := exists_closedPatchJets_bilinear (E := ℝ) 9
  obtain ⟨C_bil1_8, hC_bil1_8, hBil1_8⟩ := exists_closedPatchJets_bilinear (E := ℝ) 8
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hEval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    change ‖L 1‖ ≤ 1 * ‖L‖
    simpa [one_mul, norm_one, mul_one] using L.le_opNorm 1
  let C_rat : ℝ := C_bil1 * 1 * 12 * Binv₀
  have hCrat_nn : 0 ≤ C_rat := mul_nonneg (mul_nonneg (mul_nonneg hC_bil1 zero_le_one) (by norm_num)) hBinv₀_nn
  let B_rat_unif : ℝ := 4 * C_rat + 1
  obtain ⟨B_invRat, hBinvRat_nn, hInvRat⟩ := exists_closedPatchJets_inv (E := ℝ) 10 ν (1 / 2 : ℝ) B_rat_unif
    hν₀ hν₁ (by norm_num) (by positivity)
  let C_b9 : ℝ := C_bil1_9 * 1 * (4 * C_rat) * (4 * B_invRat)
  let B_inv9Sq : ℝ := C_bil1_9 * 1 * (4 * B_invRat) * (4 * B_invRat)
  let C_dinv9 : ℝ := C_bil1_9 * 1 * C_rat * B_inv9Sq
  let C_binv9 : ℝ := C_bil1_9 * 1 * C_rat * (4 * B_invRat)
  let B_ap1 : ℝ := 4 * C_rat + 2
  let C_a2_8 : ℝ := C_bil1_8 * 1 * (4 * C_rat) * (4 * B_ap1)
  refine ⟨C_rat, C_b9, C_dinv9, C_binv9, C_a2_8,
    hCrat_nn, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro h hh_dist
  have hDiffLe1 : ‖h - h₀‖ ≤ 1 := hh_dist.trans (min_le_left _ _)
  have hDiffLeHmin : ‖h - h₀‖ ≤ h_min₀ / 24 := hh_dist.trans (min_le_right _ _)
  have hh_jets : ContDiff ℝ 10 (liftCircle L h.val) := h.property.1
  have hNormH : ‖h‖ ≤ ‖h₀‖ + 1 := by
    have hN := norm_add_le (h - h₀) h₀
    rw [sub_add_cancel] at hN
    linarith
  have hDiffPt : ∀ z : ℝ, |liftCircle L h.val z - liftCircle L h₀.val z| ≤ h_min₀ / 2 := fun z => by
    have hSubEq : liftCircle L h.val z - liftCircle L h₀.val z = liftCircle L (h - h₀).val z := rfl
    rw [hSubEq]
    calc |liftCircle L (h - h₀).val z| ≤ 12 * ‖h - h₀‖ := abs_liftCircle_le_twelve_norm hν₀ (h - h₀) z
      _ ≤ 12 * (h_min₀ / 24) := mul_le_mul_of_nonneg_left hDiffLeHmin (by norm_num)
      _ = h_min₀ / 2 := by ring
  have hBdH : ∀ z : ℝ, h_min₀ / 2 ≤ liftCircle L h.val z ∧ liftCircle L h.val z ≤ 2 * h_max₀ := fun z => by
    have hD := abs_le.mp (hDiffPt z)
    constructor
    · linarith [hMin₀ z]
    · linarith [hMax₀ z, h_le₀]
  have hp : ∀ z : AddCircle L, 0 < h z := fun z => by
    obtain ⟨zr, rfl⟩ := QuotientAddGroup.mk_surjective z
    change 0 < liftCircle L h.val zr
    linarith [(hBdH zr).1]
  let Jsub := closedPatchJets_of_holderProfile hν₀ (h - h₀)
  have hJsub : HolderBudget Jsub ν (12 * ‖h - h₀‖) := closedPatchJets_holderProfile_sub hν₀ h₀ h
  obtain ⟨Ja_sub_mul, hJa_sub_mul⟩ := hBil1_10 Bmul 1 zero_le_one hBmul convex_univ Jsub Jinv₀
    hν₀ hν₁ hJsub hJinv₀
  have hEqRatSub : EqOn (fun z => Bmul (liftCircle L (h - h₀).val z) (liftCircle L h₀.val z)⁻¹)
      (fun z => ratioFn h₀ h z - 1) univ := fun z _ => by
    change (liftCircle L h.val z - liftCircle L h₀.val z) * (liftCircle L h₀.val z)⁻¹ =
      liftCircle L h.val z / liftCircle L h₀.val z - 1
    have hne : liftCircle L h₀.val z ≠ 0 := (h_min₀_pos.trans_le (hMin₀ z)).ne'
    field_simp [hne]
  let Ja_sub : ClosedPatchJets (univ : Set ℝ) (fun z => ratioFn h₀ h z - 1) 10 :=
    Ja_sub_mul.transfer hEqRatSub
  have hJa_sub : HolderBudget Ja_sub ν (C_rat * ‖h - h₀‖) :=
    holderBudget_transfer hEqRatSub (holderBudget_mono hJa_sub_mul (le_of_eq (by dsimp [C_rat]; ring)))
  have hRatDiff : Differentiable ℝ (ratioFn h₀ h) :=
    (hh_jets.differentiable (by norm_num)).div (hh₀_jets.differentiable (by norm_num))
      fun z => (h_min₀_pos.trans_le (hMin₀ z)).ne'
  have hDaEq : EqOn (eval1 ∘ fderivWithin ℝ (fun z => ratioFn h₀ h z - 1) univ)
      (deriv (ratioFn h₀ h)) univ := fun z _ => by
    rw [Function.comp_apply, fderivWithin_univ]
    have hD : HasDerivAt (fun w => ratioFn h₀ h w - 1) (deriv (ratioFn h₀ h) z) z :=
      (hRatDiff z).hasDerivAt.sub_const 1
    simp only [eval1, ContinuousLinearMap.apply_apply]
    rw [hD.hasFDerivAt.fderiv]
    simp
  let Jda : ClosedPatchJets (univ : Set ℝ) (deriv (ratioFn h₀ h)) 9 :=
    (closedPatchJetsCompCLM eval1 Ja_sub.derivative).transfer hDaEq
  have hJda : HolderBudget Jda ν (C_rat * ‖h - h₀‖) :=
    holderBudget_transfer hDaEq (holderBudget_mono
      (holderBudget_closedPatchJetsCompCLM eval1 (holderBudget_derivative hJa_sub))
      (mul_le_of_le_one_left (by positivity) hEval1))
  have hEqRat : EqOn (fun z => (ratioFn h₀ h z - 1) + (1 : ℝ)) (ratioFn h₀ h) univ := fun z _ => by ring
  let Ja : ClosedPatchJets (univ : Set ℝ) (ratioFn h₀ h) 10 :=
    (closedPatchJetsAdd Ja_sub (closedPatchJetsConst isOpen_univ (1 : ℝ) 10)).transfer hEqRat
  have hJa : HolderBudget Ja ν B_rat_unif := by
    have h1 := holderBudget_transfer hEqRat
      (holderBudget_closedPatchJetsAdd hJa_sub (holderBudget_closedPatchJetsConst isOpen_univ (1 : ℝ) 10))
    refine holderBudget_mono h1 ?_
    dsimp [B_rat_unif]
    have hLe : C_rat * ‖h - h₀‖ ≤ C_rat * 1 := mul_le_mul_of_nonneg_left hDiffLe1 hCrat_nn
    rw [abs_one]
    linarith only [hCrat_nn, hLe]
  have hRatHalf : ∀ z ∈ closure (univ : Set ℝ), (1 / 2 : ℝ) ≤ Ja.value z := fun z _ => by
    rw [Ja.value_eq (mem_univ z)]
    have hne : liftCircle L h₀.val z ≠ 0 := (h_min₀_pos.trans_le (hMin₀ z)).ne'
    have hA : |ratioFn h₀ h z - 1| ≤ 1 / 2 := by
      have : ratioFn h₀ h z - 1 = (liftCircle L h.val z - liftCircle L h₀.val z) / liftCircle L h₀.val z := by
        dsimp [ratioFn]; field_simp [hne]
      rw [this, abs_div, abs_of_pos (h_min₀_pos.trans_le (hMin₀ z))]
      exact (div_le_div₀ (by positivity) (hDiffPt z) h_min₀_pos (hMin₀ z)).trans_eq
        (by field_simp [h_min₀_pos.ne'])
    linarith [(abs_le.mp hA).1]
  have hRatUp : ∀ z : ℝ, ratioFn h₀ h z ≤ 3 / 2 := fun z => by
    have hne : liftCircle L h₀.val z ≠ 0 := (h_min₀_pos.trans_le (hMin₀ z)).ne'
    have hA : |ratioFn h₀ h z - 1| ≤ 1 / 2 := by
      have : ratioFn h₀ h z - 1 = (liftCircle L h.val z - liftCircle L h₀.val z) / liftCircle L h₀.val z := by
        dsimp [ratioFn]; field_simp [hne]
      rw [this, abs_div, abs_of_pos (h_min₀_pos.trans_le (hMin₀ z))]
      exact (div_le_div₀ (by positivity) (hDiffPt z) h_min₀_pos (hMin₀ z)).trans_eq
        (by field_simp [h_min₀_pos.ne'])
    linarith [(abs_le.mp hA).2]
  obtain ⟨JinvRat_raw, hJinvRat_raw⟩ := hInvRat convex_univ Ja hRatHalf hJa
  have hEqInvRat : EqOn (fun z => (ratioFn h₀ h z)⁻¹) (invRatioFn h₀ h) univ := fun z _ => by
    dsimp [invRatioFn, ratioFn]; rw [inv_div]
  let JinvRat : ClosedPatchJets (univ : Set ℝ) (invRatioFn h₀ h) 10 :=
    JinvRat_raw.transfer hEqInvRat
  let Ja_sub9 := closedPatchJetsOfLe Ja_sub (by omega : 9 ≤ 10)
  have hJa_sub9 : HolderBudget Ja_sub9 ν (4 * C_rat * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Ja_sub hJa_sub (by omega)) (by ring_nf; rfl)
  let JinvRat9 := closedPatchJetsOfLe JinvRat (by omega : 9 ≤ 10)
  have hJinvRat9 : HolderBudget JinvRat9 ν (4 * B_invRat) :=
    holderBudget_ofLe_univ hν₀ hν₁ JinvRat (holderBudget_transfer hEqInvRat hJinvRat_raw) (by omega : 9 ≤ 10)
  let JnegSub9 := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Ja_sub9
  have hJnegSub9 : HolderBudget JnegSub9 ν (4 * C_rat * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJa_sub9)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨Jb_raw, hJb_raw⟩ := hBil1_9 Bmul 1 zero_le_one hBmul convex_univ JnegSub9 JinvRat9
    hν₀ hν₁ hJnegSub9 hJinvRat9
  have hEqInvSub : EqOn (fun z => Bmul (-(ratioFn h₀ h z - 1)) (invRatioFn h₀ h z))
      (fun z => invRatioFn h₀ h z - 1) univ := fun z _ => by
    have hRatPos : 0 < ratioFn h₀ h z := by
      have : (1 / 2 : ℝ) ≤ Ja.value z := hRatHalf z (subset_closure (mem_univ z))
      rw [Ja.value_eq (mem_univ z)] at this
      linarith
    have hInv : invRatioFn h₀ h z = (ratioFn h₀ h z)⁻¹ := by
      dsimp [invRatioFn, ratioFn]; rw [inv_div]
    change -(ratioFn h₀ h z - 1) * invRatioFn h₀ h z = invRatioFn h₀ h z - 1
    rw [hInv]; field_simp [hRatPos.ne']; ring
  let Jb9 : ClosedPatchJets (univ : Set ℝ) (fun z => invRatioFn h₀ h z - 1) 9 :=
    Jb_raw.transfer hEqInvSub
  have hJb9 : HolderBudget Jb9 ν (C_b9 * ‖h - h₀‖) :=
    holderBudget_transfer hEqInvSub (holderBudget_mono hJb_raw (le_of_eq (by dsimp [C_b9]; ring)))
  obtain ⟨JinvSq, hJinvSq⟩ := hBil1_9 Bmul 1 zero_le_one hBmul convex_univ JinvRat9 JinvRat9
    hν₀ hν₁ hJinvRat9 hJinvRat9
  have hJinvSq_u : HolderBudget JinvSq ν B_inv9Sq :=
    holderBudget_mono hJinvSq (by dsimp [B_inv9Sq]; rfl)
  let JnegDa := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jda
  have hJnegDa : HolderBudget JnegDa ν (C_rat * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJda)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨JdInv_raw, hJdInv_raw⟩ := hBil1_9 Bmul 1 zero_le_one hBmul convex_univ JnegDa JinvSq
    hν₀ hν₁ hJnegDa hJinvSq_u
  have hEqDinv : EqOn (fun z => Bmul (-(deriv (ratioFn h₀ h) z)) (Bmul (invRatioFn h₀ h z) (invRatioFn h₀ h z)))
      (deriv (invRatioFn h₀ h)) univ := fun z _ => by
    have hRatPos : 0 < ratioFn h₀ h z := by
      have : (1 / 2 : ℝ) ≤ Ja.value z := hRatHalf z (subset_closure (mem_univ z))
      rw [Ja.value_eq (mem_univ z)] at this
      linarith
    have hInvEq : invRatioFn h₀ h = fun w => (ratioFn h₀ h w)⁻¹ := by
      funext w; dsimp [invRatioFn, ratioFn]; rw [inv_div]
    rw [hInvEq]
    have hD : HasDerivAt (fun w => (ratioFn h₀ h w)⁻¹)
        (-(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z ^ 2) z :=
      ((hRatDiff z).hasDerivAt.inv hRatPos.ne').congr_deriv (by simp [neg_div])
    rw [hD.deriv]
    change -(deriv (ratioFn h₀ h) z) * ((ratioFn h₀ h z)⁻¹ * (ratioFn h₀ h z)⁻¹) = _
    ring
  let JdInv : ClosedPatchJets (univ : Set ℝ) (deriv (invRatioFn h₀ h)) 9 :=
    JdInv_raw.transfer hEqDinv
  have hJdInv : HolderBudget JdInv ν (C_dinv9 * ‖h - h₀‖) :=
    holderBudget_transfer hEqDinv (holderBudget_mono hJdInv_raw (le_of_eq (by dsimp [C_dinv9]; ring)))
  obtain ⟨Jbinv_raw, hJbinv_raw⟩ := hBil1_9 Bmul 1 zero_le_one hBmul convex_univ JnegDa JinvRat9
    hν₀ hν₁ hJnegDa hJinvRat9
  have hEqBinv : EqOn (fun z => Bmul (-(deriv (ratioFn h₀ h) z)) (invRatioFn h₀ h z))
      (fun z => -(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z) univ := fun z _ => by
    have hInvEq : invRatioFn h₀ h z = (ratioFn h₀ h z)⁻¹ := by
      dsimp [invRatioFn, ratioFn]; rw [inv_div]
    change -(deriv (ratioFn h₀ h) z) * invRatioFn h₀ h z = _
    dsimp only; rw [hInvEq, div_eq_mul_inv]
  let Jbinv : ClosedPatchJets (univ : Set ℝ) (fun z => -(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z) 9 :=
    Jbinv_raw.transfer hEqBinv
  have hJbinv : HolderBudget Jbinv ν (C_binv9 * ‖h - h₀‖) :=
    holderBudget_transfer hEqBinv (holderBudget_mono hJbinv_raw (le_of_eq (by dsimp [C_binv9]; ring)))
  let Ja_sub8 := closedPatchJetsOfLe Ja_sub (by omega : 8 ≤ 10)
  have hJa_sub8 : HolderBudget Ja_sub8 ν (4 * C_rat * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Ja_sub hJa_sub (by omega)) (by ring_nf; rfl)
  have hEqAp1 : EqOn (fun z => (ratioFn h₀ h z - 1) + (2 : ℝ)) (fun z => ratioFn h₀ h z + 1) univ := fun z _ => by ring
  let Jap1 : ClosedPatchJets (univ : Set ℝ) (fun z => ratioFn h₀ h z + 1) 10 :=
    (closedPatchJetsAdd Ja_sub (closedPatchJetsConst isOpen_univ (2 : ℝ) 10)).transfer hEqAp1
  have hJap1 : HolderBudget Jap1 ν B_ap1 := by
    have h1 := holderBudget_transfer hEqAp1
      (holderBudget_closedPatchJetsAdd hJa_sub (holderBudget_closedPatchJetsConst isOpen_univ (2 : ℝ) 10))
    refine holderBudget_mono h1 ?_
    dsimp [B_ap1]
    have hLe : C_rat * ‖h - h₀‖ ≤ C_rat * 1 := mul_le_mul_of_nonneg_left hDiffLe1 hCrat_nn
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hCrat_nn, hLe]
  let Jap1_8 := closedPatchJetsOfLe Jap1 (by omega : 8 ≤ 10)
  have hJap1_8 : HolderBudget Jap1_8 ν (4 * B_ap1) :=
    holderBudget_ofLe_univ hν₀ hν₁ Jap1 hJap1 (by omega : 8 ≤ 10)
  obtain ⟨Ja2_1d_raw, hJa2_1d_raw⟩ := hBil1_8 Bmul 1 zero_le_one hBmul convex_univ Ja_sub8 Jap1_8
    hν₀ hν₁ hJa_sub8 hJap1_8
  have hEqA2 : EqOn (fun z => Bmul (ratioFn h₀ h z - 1) (ratioFn h₀ h z + 1))
      (fun z => ratioFn h₀ h z ^ 2 - 1) univ := fun z _ => by
    change (ratioFn h₀ h z - 1) * (ratioFn h₀ h z + 1) = ratioFn h₀ h z ^ 2 - 1; ring
  let Ja2_1d := Ja2_1d_raw.transfer hEqA2
  have hJa2_1d : HolderBudget Ja2_1d ν (C_a2_8 * ‖h - h₀‖) :=
    holderBudget_transfer hEqA2 (holderBudget_mono hJa2_1d_raw (le_of_eq (by dsimp [C_a2_8]; ring)))
  exact ⟨hp, hBdH, hNormH, hRatUp, ⟨Ja_sub, hJa_sub⟩, ⟨Jda, hJda⟩, ⟨Jb9, hJb9⟩, ⟨JdInv, hJdInv⟩,
    ⟨Jbinv, hJbinv⟩, ⟨Ja2_1d, hJa2_1d⟩⟩

/-- Uniform bulk perturbation jets for `‖h - h₀‖ ≤ δ₀` in `HolderProfile L 10 ν`. -/
theorem exists_bulk_perturbation_jets {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z) :
    ∃ (δ₀ h_min₀ h_max₀ K_lip C_mvt C_pert : ℝ),
      0 < δ₀ ∧ 0 < h_min₀ ∧ h_min₀ ≤ h_max₀ ∧ 0 ≤ K_lip ∧ 0 ≤ C_mvt ∧ 0 ≤ C_pert ∧
      (∀ z : ℝ, h_min₀ ≤ liftCircle L h₀.val z ∧ liftCircle L h₀.val z ≤ h_max₀) ∧
      QuasiconvexMVT (liftedTube h₀.val) C_mvt ∧
      ∀ h : HolderProfile L 10 ν, ‖h - h₀‖ ≤ δ₀ →
        (∀ z, 0 < h z) ∧
        (∀ z, h_min₀ / 2 ≤ liftCircle L h.val z ∧ liftCircle L h.val z ≤ 2 * h_max₀) ∧
        ‖h‖ ≤ ‖h₀‖ + 1 ∧
        (∀ x ∈ closure (openStrip (h_max₀ + 1)), ∀ y ∈ closure (openStrip (h_max₀ + 1)),
          ‖phiMap h₀ h x - phiMap h₀ h y‖ ≤ K_lip * dist x y) ∧
        (∃ J_E : ClosedPatchJets (openStrip (h_max₀ + 1))
            (fun x => fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x) - ContinuousLinearMap.id ℝ Cartesian) 9,
          HolderBudget J_E ν (C_pert * ‖h - h₀‖)) ∧
        (∃ J_B : ClosedPatchJets (openStrip (h_max₀ + 1))
            (fun x => fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) 9,
          HolderBudget J_B ν C_pert) ∧
        (∃ J_F : ClosedPatchJets (openStrip (h_max₀ + 1))
            (fun x => fderiv ℝ (fun y => fderiv ℝ (psiMap h₀ h) y - ContinuousLinearMap.id ℝ Cartesian)
              (phiMap h₀ h x)) 8,
          HolderBudget J_F ν (C_pert * ‖h - h₀‖)) ∧
        (∃ J_a2 : ClosedPatchJets (openStrip (h_max₀ + 1))
            (fun x => ratioFn h₀ h (x 2) ^ 2 - 1) 8,
          HolderBudget J_a2 ν (C_pert * ‖h - h₀‖)) ∧
        (∀ z : ℝ, |ratioFn h₀ h z ^ 2 - 1| ≤ C_pert * ‖h - h₀‖) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨h_min₀, h_min₀_pos, hMin₀⟩ := exists_pos_min_liftCircle (Fact.out : 0 < L) hc₀ hp₀
  let h_max₀ : ℝ := max (12 * ‖h₀‖) h_min₀
  have h_le₀ : h_min₀ ≤ h_max₀ := le_max_right _ _
  have hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀ := fun z =>
    ((le_abs_self _).trans (abs_liftCircle_le_twelve_norm hν₀ h₀ z)).trans (le_max_left _ _)
  let R₀ : ℝ := h_max₀ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  let R_hi : ℝ := 2 * R₀ + 2
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; linarith
  let D₀ : ℝ := 12 * ‖h₀‖
  have hh₀_jets : ContDiff ℝ 10 (liftCircle L h₀.val) := h₀.property.1
  let Jh₀ : ClosedPatchJets (univ : Set ℝ) (liftCircle L h₀.val) 10 :=
    closedPatchJets_of_holderProfile hν₀ h₀
  have hJh₀ : HolderBudget Jh₀ ν (12 * ‖h₀‖) := by
    rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
    exact holderBudget_closedPatchJets_of_holderProfile hν₀ h₀
  have hD₀ : ∀ z : ℝ, |deriv (liftCircle L h₀.val) z| ≤ D₀ := fun z => by
    obtain ⟨M, H, hB, hSum⟩ := hJh₀
    have hM1 : M 1 ≤ D₀ := by
      have h1 := Finset.single_le_sum
        (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (by omega : 1 < 10 + 1))
      dsimp [D₀]
      linarith [hB.H_nonneg]
    have h1 := hB.jet_le 1 (by omega) z (subset_closure (mem_univ z))
    have hDerivEq : |deriv (liftCircle L h₀.val) z| ≤ ‖Jh₀.jet 1 z‖ := by
      change |deriv (liftCircle L h₀.val) z| ≤ ‖iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z‖
      have hOp := (iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z).le_opNorm (fun _ => (1 : ℝ))
      have hVal : (iteratedFDeriv ℝ 1 (liftCircle L h₀.val) z) (fun _ => (1 : ℝ)) =
          deriv (liftCircle L h₀.val) z := by
        rw [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]
        simp
      rw [hVal] at hOp
      simpa [Real.norm_eq_abs] using hOp
    exact hDerivEq.trans (h1.trans hM1)
  let C_mvt : ℝ := 4 * (h_max₀ + D₀ + 1) * (h_min₀⁻¹ + (h_max₀ + 1) * D₀ * h_min₀⁻¹ ^ 2 + 1)
  have hMVT₀ : QuasiconvexMVT (liftedTube h₀.val) C_mvt :=
    quasiconvexMVT_liftedTube_of_bounds (hh₀_jets.of_le (by norm_num)) hp₀ h_min₀_pos h_le₀
      (by dsimp [D₀]; positivity) hMin₀ hMax₀ hD₀
  obtain ⟨C_rat, C_b9, C_dinv9, C_binv9, C_a2_8,
      hCrat_nn, hCb9_nn, hCdinv9_nn, hCbinv9_nn, hCa2_nn, hRatAll⟩ :=
    exists_ratio_perturbation_jets hν₀ hν₁ h_min₀_pos h_le₀ h₀ hMin₀ hMax₀
  obtain ⟨C_pd9, hCpd9, hPd9⟩ := closedPatchJets_pertDiff (R := R₀) hR₀_pos hν₀ hν₁ 9
  obtain ⟨C_pd9_hi, hCpd9_hi, hPd9_hi⟩ := closedPatchJets_pertDiff (R := R_hi) hR_hi_pos hν₀ hν₁ 9
  let zProj : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hzNorm : ‖zProj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le v 2
  let C_E_raw : ℝ := C_pd9 * (C_b9 + C_binv9)
  let B_dphi_unif : ℝ := C_pd9_hi * ((4 * C_rat + 1) + C_rat) + ‖ContinuousLinearMap.id ℝ Cartesian‖
  let K_lip : ℝ := B_dphi_unif
  let C_G_raw : ℝ := C_pd9_hi * (C_b9 + C_dinv9)
  obtain ⟨C_comp8, hCcomp8, hComp8⟩ := exists_closedPatchJets_comp_of_derivBudget (E := Cartesian) (V := Cartesian)
    8 ν 1 K_lip (4 * B_dphi_unif) hν₀ hν₁ zero_le_one (by positivity) (by positivity)
  let C_F_8 : ℝ := C_comp8 * C_G_raw
  let C_pert : ℝ := max (max C_E_raw (4 * C_E_raw + ‖ContinuousLinearMap.id ℝ Cartesian‖))
    (max C_F_8 C_a2_8)
  let δ₀ : ℝ := min 1 (h_min₀ / 24)
  refine ⟨δ₀, h_min₀, h_max₀, K_lip, C_mvt, C_pert, ?_, h_min₀_pos, h_le₀, ?_, hMVT₀.nonneg, ?_,
    fun z => ⟨hMin₀ z, hMax₀ z⟩, hMVT₀, ?_⟩
  · positivity
  · positivity
  · positivity
  intro h hh_dist
  have hDiffLe1 : ‖h - h₀‖ ≤ 1 := hh_dist.trans (min_le_left _ _)
  have hh_jets : ContDiff ℝ 10 (liftCircle L h.val) := h.property.1
  obtain ⟨hp, hBdH, hNormH, hRatUp, ⟨Ja_sub, hJa_sub⟩, ⟨Jda, hJda⟩, ⟨Jb9, hJb9⟩, ⟨JdInv, hJdInv⟩,
    ⟨Jbinv, hJbinv⟩, ⟨Ja2_1d, hJa2_1d⟩⟩ := hRatAll h hh_dist
  -- `J_E` on `openStrip R₀`
  obtain ⟨J_E_raw, hJE_raw⟩ := hPd9 Jb9 Jbinv hJb9 hJbinv
  have hEqE : EqOn (pertDiff (fun z => invRatioFn h₀ h z - 1)
      (fun z => -(deriv (ratioFn h₀ h) z) / ratioFn h₀ h z))
      (fun x => fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x) - ContinuousLinearMap.id ℝ Cartesian)
      (openStrip R₀) := fun x _ =>
    (fderiv_psiMap_at_phiMap_sub_id (hh₀_jets.of_le (by norm_num)) (hh_jets.of_le (by norm_num))
      hp₀ hp x).symm
  let J_E := J_E_raw.transfer hEqE
  have hJE_bud : HolderBudget J_E ν (C_E_raw * ‖h - h₀‖) :=
    holderBudget_transfer hEqE (holderBudget_mono hJE_raw (le_of_eq (by dsimp [C_E_raw]; ring)))
  -- `J_B` on `openStrip R₀`
  have hEqB : EqOn (fun x => (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x) - ContinuousLinearMap.id ℝ Cartesian) +
      ContinuousLinearMap.id ℝ Cartesian)
      (fun x => fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) (openStrip R₀) := fun x _ => by
    simp
  let J_B := (closedPatchJetsAdd J_E
    (closedPatchJetsConst (isOpen_openStrip R₀) (ContinuousLinearMap.id ℝ Cartesian) 9)).transfer hEqB
  have hJB_bud : HolderBudget J_B ν (4 * C_E_raw + ‖ContinuousLinearMap.id ℝ Cartesian‖) := by
    have h1 := holderBudget_transfer hEqB (holderBudget_closedPatchJetsAdd hJE_bud
      (holderBudget_closedPatchJetsConst (isOpen_openStrip R₀) (ContinuousLinearMap.id ℝ Cartesian) 9))
    refine holderBudget_mono h1 ?_
    have hCe : 0 ≤ C_E_raw := mul_nonneg hCpd9 (add_nonneg hCb9_nn hCbinv9_nn)
    have hLe : C_E_raw * ‖h - h₀‖ ≤ C_E_raw * 1 := mul_le_mul_of_nonneg_left hDiffLe1 hCe
    linarith only [hCe, hLe]
  -- `K_lip` bound and `J_dphi` on `openStrip R_hi`
  let Ja_sub_9 := closedPatchJetsOfLe Ja_sub (by omega : 9 ≤ 10)
  have hJa_sub_9 : HolderBudget Ja_sub_9 ν (4 * C_rat + 1) :=
    holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Ja_sub hJa_sub (by omega)) (by
      have hLe : C_rat * ‖h - h₀‖ ≤ C_rat * 1 := mul_le_mul_of_nonneg_left hDiffLe1 hCrat_nn
      linarith only [hCrat_nn, hLe])
  have hJda_u : HolderBudget Jda ν C_rat :=
    holderBudget_mono hJda (by
      have hLe : C_rat * ‖h - h₀‖ ≤ C_rat * 1 := mul_le_mul_of_nonneg_left hDiffLe1 hCrat_nn
      linarith only [hCrat_nn, hLe])
  obtain ⟨Jpd_dphi, hJpd_dphi⟩ := hPd9_hi Ja_sub_9 Jda hJa_sub_9 hJda_u
  have hEqDphi : EqOn (fun x => pertDiff (fun z => ratioFn h₀ h z - 1) (deriv (ratioFn h₀ h)) x +
      ContinuousLinearMap.id ℝ Cartesian) (fderiv ℝ (phiMap h₀ h)) (openStrip R_hi) := fun x _ => by
    dsimp only
    rw [fderiv_phiMap (hh₀_jets.of_le (by norm_num)) (hh_jets.of_le (by norm_num)) hp₀ x]
    dsimp only [pertDiff]
    rw [← radialDifferential_sub_id (ratioFn h₀ h (x 2)) (deriv (ratioFn h₀ h) (x 2)) x, sub_add_cancel]
  let Jdphi_hi := (closedPatchJetsAdd Jpd_dphi
    (closedPatchJetsConst (isOpen_openStrip R_hi) (ContinuousLinearMap.id ℝ Cartesian) 9)).transfer hEqDphi
  have hJdphi_hi : HolderBudget Jdphi_hi ν B_dphi_unif := by
    have h1 := holderBudget_transfer hEqDphi (holderBudget_closedPatchJetsAdd hJpd_dphi
      (holderBudget_closedPatchJetsConst (isOpen_openStrip R_hi) (ContinuousLinearMap.id ℝ Cartesian) 9))
    exact holderBudget_mono h1 (by dsimp [B_dphi_unif]; linarith only)
  have hClSubHi : closure (openStrip R₀) ⊆ openStrip R_hi := by
    have hContT : Continuous (fun x : Cartesian => ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖) := by
      refine Continuous.norm ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
    have hClLe : closure (openStrip R₀) ⊆
        {x : Cartesian | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R₀} :=
      closure_minimal (fun x (hx : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R₀) => hx.le)
        (isClosed_le hContT continuous_const)
    intro x hx
    change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R_hi
    exact lt_of_le_of_lt (hClLe hx) (by dsimp [R_hi]; linarith only [hR₀_pos])
  have hPhiLip : ∀ x ∈ closure (openStrip R₀), ∀ y ∈ closure (openStrip R₀),
      ‖phiMap h₀ h x - phiMap h₀ h y‖ ≤ K_lip * dist x y := by
    intro x hx y hy
    have hPhiDiff : Differentiable ℝ (phiMap h₀ h) :=
      ((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (h_min₀_pos.trans_le (hMin₀ z)).ne')).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 10)).differentiable one_ne_zero
    have hBd : ∀ z ∈ openStrip R_hi, ‖fderivWithin ℝ (phiMap h₀ h) (openStrip R_hi) z‖ ≤ K_lip := by
      intro z hz
      rw [fderivWithin_of_isOpen (isOpen_openStrip R_hi) hz]
      obtain ⟨M, H, hB, hSum⟩ := hJdphi_hi
      have hM0 : M 0 ≤ K_lip := by
        have h1 := Finset.single_le_sum
          (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ 9))
        dsimp [K_lip]; linarith only [hB.H_nonneg, hSum, h1]
      have hVal0 : Jdphi_hi.value z =
          (continuousMultilinearCurryFin0 ℝ Cartesian (Cartesian →L[ℝ] Cartesian)) (Jdphi_hi.jet 0 z) :=
        congrArg (Jdphi_hi.jet 0 z) (Subsingleton.elim (Fin.elim0 : Fin 0 → Cartesian) 0)
      rw [← Jdphi_hi.value_eq hz, hVal0, LinearIsometryEquiv.norm_map]
      exact (hB.jet_le 0 (Nat.zero_le 9) z (subset_closure hz)).trans hM0
    simpa [dist_eq_norm] using (convex_openStrip R_hi).norm_image_sub_le_of_norm_fderivWithin_le
      (fun z _ => (hPhiDiff z).differentiableWithinAt) hBd (hClSubHi hy) (hClSubHi hx)
  -- `J_F` (order 8) on `openStrip R₀`
  have hSub0Hi : openStrip R₀ ⊆ openStrip R_hi := fun x (hx : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R₀) =>
    show ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R_hi from lt_trans hx (by dsimp [R_hi]; linarith only [hR₀_pos])
  let Jdphi_8 : ClosedPatchJets (openStrip R₀) (fderiv ℝ (phiMap h₀ h)) 8 :=
    { isOpen := isOpen_openStrip R₀
      contDiffOn := (Jdphi_hi.contDiffOn.of_le (by norm_num)).mono hSub0Hi
      jet := Jdphi_hi.jet
      agree := fun j hj x hx => by
        rw [Jdphi_hi.agree j (Nat.le_trans hj (Nat.le_succ 8)) (hSub0Hi hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_openStrip R_hi) (hSub0Hi hx),
          iteratedFDerivWithin_of_isOpen j (isOpen_openStrip R₀) hx]
      continuous := fun j hj =>
        (Jdphi_hi.continuous j (Nat.le_trans hj (Nat.le_succ 8))).mono (closure_mono hSub0Hi) }
  have hJdphi_8 : HolderBudget Jdphi_8 ν (4 * B_dphi_unif) := by
    let Jdphi_8_hi := closedPatchJetsOfLe Jdphi_hi (by omega : 8 ≤ 9)
    have hBudHi : HolderBudget Jdphi_8_hi ν (4 * B_dphi_unif) :=
      holderBudget_mono (holderBudget_ofLe_convex (convex_openStrip R_hi) Jdphi_hi hν₀ hν₁ hJdphi_hi (by omega))
        (by ring_nf; rfl)
    obtain ⟨M, H, hB, hSum⟩ := hBudHi
    refine ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg,
      fun j hj x hx => hB.jet_le j hj x (closure_mono hSub0Hi hx),
      fun x hx y hy hxy => hB.increment_le x (closure_mono hSub0Hi hx) y (closure_mono hSub0Hi hy) hxy⟩, hSum⟩
  obtain ⟨J_G_raw, hJG_raw⟩ := hPd9_hi Jb9 JdInv hJb9 hJdInv
  have hEqG : EqOn (pertDiff (fun z => invRatioFn h₀ h z - 1) (deriv (invRatioFn h₀ h)))
      (fun y => fderiv ℝ (psiMap h₀ h) y - ContinuousLinearMap.id ℝ Cartesian) (openStrip R_hi) := fun y _ => by
    dsimp only [pertDiff]
    rw [fderiv_psiMap (hh₀_jets.of_le (by norm_num)) (hh_jets.of_le (by norm_num)) hp y]
    exact (radialDifferential_sub_id (invRatioFn h₀ h (y 2)) (deriv (invRatioFn h₀ h) (y 2)) y).symm
  let J_G := J_G_raw.transfer hEqG
  have hJG_bud : HolderBudget J_G ν (C_G_raw * ‖h - h₀‖) :=
    holderBudget_transfer hEqG (holderBudget_mono hJG_raw (le_of_eq (by dsimp [C_G_raw]; ring)))
  have hEqdG : EqOn (fderivWithin ℝ (fun y => fderiv ℝ (psiMap h₀ h) y - ContinuousLinearMap.id ℝ Cartesian)
      (openStrip R_hi))
      (fderiv ℝ (fun y => fderiv ℝ (psiMap h₀ h) y - ContinuousLinearMap.id ℝ Cartesian))
      (openStrip R_hi) := fun y hy => fderivWithin_of_isOpen (isOpen_openStrip R_hi) hy
  let J_dG := J_G.derivative.transfer hEqdG
  have hJdG : HolderBudget J_dG ν (C_G_raw * ‖h - h₀‖) :=
    holderBudget_transfer hEqdG (holderBudget_derivative hJG_bud)
  have hMap0Hi : MapsTo (phiMap h₀ h) (openStrip R₀) (openStrip R_hi) := fun x hx => by
    have hEqTr : (WithLp.toLp 2 ![(phiMap h₀ h x).ofLp 0, (phiMap h₀ h x).ofLp 1] : Transverse) =
        ratioFn h₀ h (x 2) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
      ext i; fin_cases i <;> rfl
    have hRatPos : 0 < ratioFn h₀ h (x 2) := div_pos (hp _) (h_min₀_pos.trans_le (hMin₀ _))
    have hRatLe : ratioFn h₀ h (x 2) ≤ 3 / 2 := hRatUp _
    change ‖(WithLp.toLp 2 ![(phiMap h₀ h x).ofLp 0, (phiMap h₀ h x).ofLp 1] : Transverse)‖ < R_hi
    rw [hEqTr, norm_smul, Real.norm_eq_abs, abs_of_pos hRatPos]
    calc ratioFn h₀ h (x 2) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
        ≤ (3 / 2) * R₀ := mul_le_mul hRatLe hx.le (norm_nonneg _) (by positivity)
      _ < R_hi := by dsimp [R_hi]; linarith only [hR₀_pos]
  have hPhiCont0 : ContinuousOn (phiMap h₀ h) (closure (openStrip R₀)) :=
    ((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (h_min₀_pos.trans_le (hMin₀ z)).ne')).continuous).continuousOn
  have hPhiDiff0 : ∀ x ∈ openStrip R₀, HasFDerivAt (phiMap h₀ h) (fderiv ℝ (phiMap h₀ h) x) x :=
    fun x _ => (((contDiff_radialMap (hh_jets.div hh₀_jets fun z => (h_min₀_pos.trans_le (hMin₀ z)).ne')).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 10)).differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨J_F, hJF⟩ := hComp8 (quasiconvexMVT_of_convex (convex_openStrip R₀))
    hMap0Hi hPhiCont0 hPhiLip hPhiDiff0 Jdphi_8 J_dG hJdphi_8 hJdG
  let J_a2 := closedPatchJetsCompLinear (isOpen_openStrip R₀) zProj (fun _ _ => mem_univ _) Ja2_1d
  have hJ_a2 : HolderBudget J_a2 ν (C_a2_8 * ‖h - h₀‖) :=
    holderBudget_closedPatchJetsCompLinear (isOpen_openStrip R₀) zProj hzNorm
      (fun _ _ => mem_univ _) hν₀ hJa2_1d
  have hA2Pt : ∀ z : ℝ, |ratioFn h₀ h z ^ 2 - 1| ≤ C_pert * ‖h - h₀‖ := fun z => by
    obtain ⟨M, H, hB, hSum⟩ := hJa2_1d
    have hM0 : M 0 ≤ C_a2_8 * ‖h - h₀‖ := by
      have h1 := Finset.single_le_sum
        (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ 8))
      linarith only [hB.H_nonneg, hSum, h1]
    have hJet := hB.jet_le 0 (Nat.zero_le 8) z (subset_closure (mem_univ z))
    have hVal0 : Ja2_1d.value z = (continuousMultilinearCurryFin0 ℝ ℝ ℝ) (Ja2_1d.jet 0 z) :=
      congrArg (Ja2_1d.jet 0 z) (Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0)
    rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ ℝ ℝ),
      ← hVal0, Ja2_1d.value_eq (mem_univ z), Real.norm_eq_abs] at hJet
    exact hJet.trans (hM0.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
  refine ⟨hp, hBdH, hNormH, hPhiLip,
    ⟨J_E, holderBudget_mono hJE_bud (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))⟩,
    ⟨J_B, holderBudget_mono hJB_bud ((le_max_right _ _).trans (le_max_left _ _))⟩,
    ⟨J_F, holderBudget_mono hJF ((mul_assoc C_comp8 C_G_raw ‖h - h₀‖).symm.trans_le
      (mul_le_mul_of_nonneg_right
        ((le_max_left C_F_8 C_a2_8).trans (le_max_right _ _)) (norm_nonneg _)))⟩,
    ⟨J_a2, holderBudget_mono hJ_a2 (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩,
    hA2Pt⟩

/-- Wall normal evaluated on `(θ, z) ∈ ℝ × ℝ`. -/
def wallNormalProd {L : ℝ} (h : AddCircle L → ℝ) (p : ℝ × ℝ) : Cartesian :=
  wallNormal (liftCircle L h) p.1 p.2

/-- Mean-curvature capillary load evaluated on `(θ, z) ∈ ℝ × ℝ` via `wallNormalProd`. -/
def capillaryWall {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) (p : ℝ × ℝ) : Cartesian :=
  (-γ * curvature h p.2) • wallNormalProd h p

private theorem abs_deriv_le_and_jets {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (_hν₁ : ν ≤ 1) (h : HolderProfile L 10 ν) :
    (∀ z : ℝ, |deriv (liftCircle L h.val) z| ≤ 12 * ‖h‖) ∧
    (∀ x y : ℝ, |deriv (liftCircle L h.val) x - deriv (liftCircle L h.val) y| ≤
      (12 * ‖h‖) * dist x y) ∧
    (∃ Jd : ClosedPatchJets (univ : Set ℝ) (deriv (liftCircle L h.val)) 9,
      HolderBudget Jd ν (12 * ‖h‖)) ∧
    (∃ Jdd : ClosedPatchJets (univ : Set ℝ) (deriv (deriv (liftCircle L h.val))) 8,
      HolderBudget Jdd ν (12 * ‖h‖)) := by
  let Jh := closedPatchJets_of_holderProfile hν₀ h
  have hJh : HolderBudget Jh ν (12 * ‖h‖) := by
    rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
    exact holderBudget_closedPatchJets_of_holderProfile hν₀ h
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hEval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    change ‖T 1‖ ≤ 1 * ‖T‖
    simpa [one_mul, norm_one, mul_one] using T.le_opNorm 1
  have hEqD : EqOn (eval1 ∘ fderivWithin ℝ (liftCircle L h.val) univ)
      (deriv (liftCircle L h.val)) univ := fun z _ => by
    rw [Function.comp_apply, fderivWithin_univ]; rfl
  let Jd : ClosedPatchJets (univ : Set ℝ) (deriv (liftCircle L h.val)) 9 :=
    (closedPatchJetsCompCLM eval1 Jh.derivative).transfer hEqD
  have hJd : HolderBudget Jd ν (12 * ‖h‖) :=
    holderBudget_transfer hEqD (holderBudget_mono (holderBudget_closedPatchJetsCompCLM eval1 (holderBudget_derivative hJh))
      (mul_le_of_le_one_left (by positivity) hEval1))
  have hEqDD : EqOn (eval1 ∘ fderivWithin ℝ (deriv (liftCircle L h.val)) univ)
      (deriv (deriv (liftCircle L h.val))) univ := fun z _ => by
    rw [Function.comp_apply, fderivWithin_univ]; rfl
  let Jdd : ClosedPatchJets (univ : Set ℝ) (deriv (deriv (liftCircle L h.val))) 8 :=
    (closedPatchJetsCompCLM eval1 Jd.derivative).transfer hEqDD
  have hJdd : HolderBudget Jdd ν (12 * ‖h‖) :=
    holderBudget_transfer hEqDD (holderBudget_mono (holderBudget_closedPatchJetsCompCLM eval1 (holderBudget_derivative hJd))
      (mul_le_of_le_one_left (by positivity) hEval1))
  have hPtD : ∀ z : ℝ, |deriv (liftCircle L h.val) z| ≤ 12 * ‖h‖ := fun z => by
    obtain ⟨M, H, hB, hSum⟩ := hJd
    have hM0 : M 0 ≤ 12 * ‖h‖ := by
      have h1 := Finset.single_le_sum
        (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ 9))
      linarith [hB.H_nonneg]
    have hJet := hB.jet_le 0 (Nat.zero_le 9) z (subset_closure (mem_univ z))
    have hVal0 : Jd.value z = (continuousMultilinearCurryFin0 ℝ ℝ ℝ) (Jd.jet 0 z) :=
      congrArg (Jd.jet 0 z) (Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0)
    rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ ℝ ℝ),
      ← hVal0, Jd.value_eq (mem_univ z), Real.norm_eq_abs] at hJet
    exact hJet.trans hM0
  have hLipD : ∀ x y : ℝ, |deriv (liftCircle L h.val) x - deriv (liftCircle L h.val) y| ≤
      (12 * ‖h‖) * dist x y := fun x y => by
    have hDiff : Differentiable ℝ (deriv (liftCircle L h.val)) :=
      (contDiffOn_univ.mp (Jd.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 9))).differentiable one_ne_zero
    have hBd : ∀ z ∈ (univ : Set ℝ), ‖fderivWithin ℝ (deriv (liftCircle L h.val)) univ z‖ ≤ 12 * ‖h‖ := by
      intro z _
      obtain ⟨M, H, hB, hSum⟩ := hJdd
      have hM0 : M 0 ≤ 12 * ‖h‖ := by
        have h1 := Finset.single_le_sum
          (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ 8))
        linarith [hB.H_nonneg]
      have hJet := hB.jet_le 0 (Nat.zero_le 8) z (subset_closure (mem_univ z))
      have hVal0 : Jdd.value z = (continuousMultilinearCurryFin0 ℝ ℝ ℝ) (Jdd.jet 0 z) :=
        congrArg (Jdd.jet 0 z) (Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0)
      rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ ℝ ℝ),
        ← hVal0, Jdd.value_eq (mem_univ z), Real.norm_eq_abs] at hJet
      rw [fderivWithin_univ]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [fderiv_eq_smul_deriv, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hJet.trans hM0) (abs_nonneg v)
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
        (fun z _ => (hDiff z).differentiableWithinAt) hBd (mem_univ y) (mem_univ x)
  exact ⟨hPtD, hLipD, ⟨Jd, hJd⟩, ⟨Jdd, hJdd⟩⟩

private theorem exists_invNf_and_nf_jets {L ν R_d : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hRd_pos : 0 < R_d) :
    ∃ B_nf ≥ 0, ∀ (h : HolderProfile L 10 ν), 12 * ‖h‖ < R_d →
      (∃ J_nf : ClosedPatchJets (univ : Set ℝ) (normalFactor (liftCircle L h.val)) 8,
        HolderBudget J_nf ν B_nf) ∧
      (∃ J_nfInv : ClosedPatchJets (univ : Set ℝ) (fun z => (normalFactor (liftCircle L h.val) z)⁻¹) 8,
        HolderBudget J_nfInv ν B_nf) := by
  let ψ_nf : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2)
  let ψ_inv : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2))⁻¹
  have hPos : ∀ t : ℝ, (1 : ℝ) + t ^ 2 ≠ 0 := fun t => by positivity
  have hContNf : ContDiff ℝ (8 + 1 : ℕ) ψ_nf :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt hPos).of_le le_top
  have hContInv : ContDiff ℝ (8 + 1 : ℕ) ψ_inv :=
    hContNf.inv fun t => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne'
  obtain ⟨J_nf0, B_nf0, hBnf0, hJnf0⟩ := closedPatchJets_Ioo_of_contDiff hRd_pos hν₀ hν₁ 8 hContNf
  obtain ⟨J_inv0, B_inv0, hBinv0, hJinv0⟩ := closedPatchJets_Ioo_of_contDiff hRd_pos hν₀ hν₁ 8 hContInv
  obtain ⟨C_comp, hCcomp, hComp⟩ := exists_closedPatchJets_comp_of_derivBudget (E := ℝ) (V := ℝ)
    8 ν 1 R_d R_d hν₀ hν₁ zero_le_one hRd_pos.le hRd_pos.le
  let B_out := C_comp * max B_nf0 B_inv0
  refine ⟨B_out, by positivity, ?_⟩
  intro h hNormLt
  obtain ⟨hPtD, hLipD, ⟨Jd, hJd⟩, ⟨Jdd, hJdd⟩⟩ := abs_deriv_le_and_jets hν₀ hν₁ h
  have hMap : MapsTo (deriv (liftCircle L h.val)) univ (Ioo (-R_d) R_d) := fun z _ => by
    have hz : |deriv (liftCircle L h.val) z| < R_d := (hPtD z).trans_lt hNormLt
    exact abs_lt.mp hz
  have hContD : ContinuousOn (deriv (liftCircle L h.val)) (closure (univ : Set ℝ)) := by
    simpa using Jd.contDiffOn.continuousOn
  have hLipD' : ∀ x ∈ closure (univ : Set ℝ), ∀ y ∈ closure (univ : Set ℝ),
      ‖deriv (liftCircle L h.val) x - deriv (liftCircle L h.val) y‖ ≤ R_d * dist x y := fun x _ y _ => by
    rw [Real.norm_eq_abs]
    exact (hLipD x y).trans (mul_le_mul_of_nonneg_right hNormLt.le dist_nonneg)
  have hDiffD : ∀ x ∈ (univ : Set ℝ),
      HasFDerivAt (deriv (liftCircle L h.val)) (fderiv ℝ (deriv (liftCircle L h.val)) x) x := fun x _ =>
    (((contDiffOn_univ.mp (Jd.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 9))).differentiable one_ne_zero) x).hasFDerivAt
  have hEqdD : EqOn (fderivWithin ℝ (deriv (liftCircle L h.val)) univ)
      (fderiv ℝ (deriv (liftCircle L h.val))) univ := fun z _ => by rw [fderivWithin_univ]
  let Jdf := Jd.derivative.transfer hEqdD
  have hJdf : HolderBudget Jdf ν R_d :=
    holderBudget_transfer hEqdD (holderBudget_mono (holderBudget_derivative hJd) hNormLt.le)
  have hMVT_univ : QuasiconvexMVT (univ : Set ℝ) 1 := quasiconvexMVT_of_convex (convex_univ : Convex ℝ univ)
  obtain ⟨J1, hJ1⟩ := hComp hMVT_univ hMap hContD hLipD' hDiffD Jdf J_nf0 hJdf
    (holderBudget_mono hJnf0 (le_max_left _ _))
  obtain ⟨J2, hJ2⟩ := hComp hMVT_univ hMap hContD hLipD' hDiffD Jdf J_inv0 hJdf
    (holderBudget_mono hJinv0 (le_max_right _ _))
  exact ⟨⟨J1, hJ1⟩, ⟨J2, hJ2⟩⟩

private theorem exists_ds_and_dn2_jets {L ν R_d : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hRd_pos : 0 < R_d)
    (h₀ : HolderProfile L 10 ν) (hLtRd₀ : 12 * ‖h₀‖ < R_d) :
    ∃ B_nf B_n2 C_ds C_dn2 : ℝ, 0 ≤ B_nf ∧ 0 ≤ B_n2 ∧ 0 ≤ C_ds ∧ 0 ≤ C_dn2 ∧
      ∀ h : HolderProfile L 10 ν, 12 * ‖h‖ < R_d →
        (∃ Js : ClosedPatchJets (univ : Set ℝ) (fun z => (normalFactor (liftCircle L h.val) z)⁻¹) 8,
          HolderBudget Js ν B_nf) ∧
        (∃ Jds : ClosedPatchJets (univ : Set ℝ)
            (fun z => (normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹) 8,
          HolderBudget Jds ν (C_ds * ‖h - h₀‖)) ∧
        (∃ Jn2 : ClosedPatchJets (univ : Set ℝ)
            (fun z => -deriv (liftCircle L h.val) z / normalFactor (liftCircle L h.val) z) 8,
          HolderBudget Jn2 ν B_n2) ∧
        (∃ Jdn2 : ClosedPatchJets (univ : Set ℝ)
            (fun z => -deriv (liftCircle L h.val) z / normalFactor (liftCircle L h.val) z -
              -deriv (liftCircle L h₀.val) z / normalFactor (liftCircle L h₀.val) z) 8,
          HolderBudget Jdn2 ν (C_dn2 * ‖h - h₀‖)) := by
  obtain ⟨B_nf, hBnf_nn, hNfAll⟩ := exists_invNf_and_nf_jets (L := L) hν₀ hν₁ hRd_pos
  obtain ⟨C_bil1, hCbil1, hBil1⟩ := exists_closedPatchJets_bilinear (E := ℝ) 8
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  obtain ⟨B_sumInv, hBsumInv, hInvSum⟩ := exists_closedPatchJets_inv (E := ℝ) 8 ν (2 : ℝ) (B_nf + B_nf)
    hν₀ hν₁ (by norm_num) (by positivity)
  let B_d8 : ℝ := 4 * R_d
  let B_d_diff8 : ℝ := 4 * 12
  let B_d_sum8 : ℝ := B_d8 + B_d8
  let C_ds_1 : ℝ := C_bil1 * 1 * B_d_diff8 * B_d_sum8
  let C_ds_2 : ℝ := C_bil1 * 1 * C_ds_1 * B_nf
  let C_ds_3 : ℝ := C_bil1 * 1 * C_ds_2 * B_nf
  let C_ds : ℝ := C_bil1 * 1 * C_ds_3 * B_sumInv
  let C_dn2 : ℝ := C_bil1 * 1 * B_d_diff8 * B_nf + C_bil1 * 1 * B_d8 * C_ds
  let B_n2 : ℝ := C_bil1 * 1 * B_d8 * B_nf
  refine ⟨B_nf, B_n2, C_ds, C_dn2, hBnf_nn, by positivity, by positivity, by positivity, ?_⟩
  intro h hLtRd
  obtain ⟨⟨Jr, hJr⟩, ⟨Js, hJs⟩⟩ := hNfAll h hLtRd
  obtain ⟨⟨Jr₀, hJr₀⟩, ⟨Js₀, hJs₀⟩⟩ := hNfAll h₀ hLtRd₀
  obtain ⟨_, _, ⟨Jd9, hJd9⟩, _⟩ := abs_deriv_le_and_jets hν₀ hν₁ h
  obtain ⟨_, _, ⟨Jd9₀, hJd9₀⟩, _⟩ := abs_deriv_le_and_jets hν₀ hν₁ h₀
  obtain ⟨_, _, ⟨Jd9_diff, hJd9_diff⟩, _⟩ := abs_deriv_le_and_jets hν₀ hν₁ (h - h₀)
  let Jd := closedPatchJetsOfLe Jd9 (by omega : 8 ≤ 9)
  have hJd : HolderBudget Jd ν B_d8 :=
    holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Jd9 hJd9 (by omega))
      (by dsimp [B_d8]; nlinarith [hLtRd])
  let Jd₀ := closedPatchJetsOfLe Jd9₀ (by omega : 8 ≤ 9)
  have hJd₀ : HolderBudget Jd₀ ν B_d8 :=
    holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Jd9₀ hJd9₀ (by omega))
      (by dsimp [B_d8]; nlinarith [hLtRd₀])
  have hEqDd : EqOn (deriv (liftCircle L (h - h₀).val))
      (fun z => deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z) univ := fun z _ => by
    have hD : liftCircle L (h - h₀).val = fun w => liftCircle L h.val w - liftCircle L h₀.val w := rfl
    change deriv (liftCircle L (h - h₀).val) z = _
    rw [hD]
    exact (((h.property.1.differentiable (by norm_num) z).hasDerivAt).sub
      ((h₀.property.1.differentiable (by norm_num) z).hasDerivAt)).deriv
  let Jd_diff := (closedPatchJetsOfLe Jd9_diff (by omega : 8 ≤ 9)).transfer hEqDd
  have hJd_diff : HolderBudget Jd_diff ν (B_d_diff8 * ‖h - h₀‖) :=
    holderBudget_transfer hEqDd (holderBudget_mono (holderBudget_ofLe_univ hν₀ hν₁ Jd9_diff hJd9_diff (by omega : 8 ≤ 9))
      (le_of_eq (by dsimp [B_d_diff8]; ring)))
  let Jr_sum := closedPatchJetsAdd Jr Jr₀
  have hJr_sum : HolderBudget Jr_sum ν (B_nf + B_nf) := holderBudget_closedPatchJetsAdd hJr hJr₀
  have hRsumGe2 : ∀ z ∈ closure (univ : Set ℝ), (2 : ℝ) ≤ Jr_sum.value z := fun z _ => by
    rw [Jr_sum.value_eq (mem_univ z)]
    have h1 : (1 : ℝ) ≤ normalFactor (liftCircle L h.val) z := by
      change 1 ≤ √(1 + deriv (liftCircle L h.val) z ^ 2)
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (deriv (liftCircle L h.val) z)])
    have h2 : (1 : ℝ) ≤ normalFactor (liftCircle L h₀.val) z := by
      change 1 ≤ √(1 + deriv (liftCircle L h₀.val) z ^ 2)
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (deriv (liftCircle L h₀.val) z)])
    linarith
  obtain ⟨Jr_sumInv, hJr_sumInv⟩ := hInvSum convex_univ Jr_sum hRsumGe2 hJr_sum
  let Jneg_dd := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jd_diff
  have hJneg_dd : HolderBudget Jneg_dd ν (B_d_diff8 * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJd_diff)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  let Jd_sum := closedPatchJetsAdd Jd Jd₀
  have hJd_sum : HolderBudget Jd_sum ν B_d_sum8 := holderBudget_closedPatchJetsAdd hJd hJd₀
  obtain ⟨Jds1, hJds1⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jneg_dd Jd_sum hν₀ hν₁ hJneg_dd hJd_sum
  have hJds1' : HolderBudget Jds1 ν (C_ds_1 * ‖h - h₀‖) :=
    holderBudget_mono hJds1 (le_of_eq (by dsimp [C_ds_1]; ring))
  obtain ⟨Jds2, hJds2⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jds1 Js hν₀ hν₁ hJds1' hJs
  have hJds2' : HolderBudget Jds2 ν (C_ds_2 * ‖h - h₀‖) :=
    holderBudget_mono hJds2 (le_of_eq (by dsimp [C_ds_2]; ring))
  obtain ⟨Jds3, hJds3⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jds2 Js₀ hν₀ hν₁ hJds2' hJs₀
  have hJds3' : HolderBudget Jds3 ν (C_ds_3 * ‖h - h₀‖) :=
    holderBudget_mono hJds3 (le_of_eq (by dsimp [C_ds_3]; ring))
  obtain ⟨Jds_raw, hJds_raw⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jds3 Jr_sumInv
    hν₀ hν₁ hJds3' hJr_sumInv
  have hEqDs : EqOn (fun z => Bmul (Bmul (Bmul (Bmul (-(deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z))
        (deriv (liftCircle L h.val) z + deriv (liftCircle L h₀.val) z))
        (normalFactor (liftCircle L h.val) z)⁻¹) (normalFactor (liftCircle L h₀.val) z)⁻¹)
        (normalFactor (liftCircle L h.val) z + normalFactor (liftCircle L h₀.val) z)⁻¹)
      (fun z => (normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹) univ :=
    fun z _ => by
      change -(deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z) *
          (deriv (liftCircle L h.val) z + deriv (liftCircle L h₀.val) z) *
          (normalFactor (liftCircle L h.val) z)⁻¹ * (normalFactor (liftCircle L h₀.val) z)⁻¹ *
          (normalFactor (liftCircle L h.val) z + normalFactor (liftCircle L h₀.val) z)⁻¹ = _
      have hrPos : 0 < normalFactor (liftCircle L h.val) z := by
        change 0 < √(1 + deriv (liftCircle L h.val) z ^ 2); positivity
      have hr₀Pos : 0 < normalFactor (liftCircle L h₀.val) z := by
        change 0 < √(1 + deriv (liftCircle L h₀.val) z ^ 2); positivity
      have hSq : normalFactor (liftCircle L h₀.val) z ^ 2 - normalFactor (liftCircle L h.val) z ^ 2 =
          -(deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z) *
            (deriv (liftCircle L h.val) z + deriv (liftCircle L h₀.val) z) := by
        change √(1 + deriv (liftCircle L h₀.val) z ^ 2) ^ 2 - √(1 + deriv (liftCircle L h.val) z ^ 2) ^ 2 = _
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      have hSumNe : normalFactor (liftCircle L h.val) z + normalFactor (liftCircle L h₀.val) z ≠ 0 := by linarith
      rw [← hSq]; field_simp [hrPos.ne', hr₀Pos.ne', hSumNe]; ring
  let Jds := Jds_raw.transfer hEqDs
  have hJds : HolderBudget Jds ν (C_ds * ‖h - h₀‖) :=
    holderBudget_transfer hEqDs (holderBudget_mono hJds_raw (le_of_eq (by dsimp [C_ds]; ring)))
  obtain ⟨Jn2_raw, hJn2_raw⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jd Js hν₀ hν₁ hJd hJs
  have hEqN2 : EqOn (fun z => -(Bmul (deriv (liftCircle L h.val) z) (normalFactor (liftCircle L h.val) z)⁻¹))
      (fun z => -deriv (liftCircle L h.val) z / normalFactor (liftCircle L h.val) z) univ := fun z _ => by
    change -(deriv (liftCircle L h.val) z * (normalFactor (liftCircle L h.val) z)⁻¹) = _
    dsimp only; rw [div_eq_mul_inv]; ring
  let Jn2 := (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jn2_raw).transfer hEqN2
  have hJn2 : HolderBudget Jn2 ν B_n2 :=
    holderBudget_transfer hEqN2 (holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJn2_raw)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)))
  obtain ⟨Jdn2_a, hJdn2_a⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jd_diff Js hν₀ hν₁ hJd_diff hJs
  obtain ⟨Jdn2_b, hJdn2_b⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jd₀ Jds hν₀ hν₁ hJd₀ hJds
  have hEqDn2 : EqOn (fun z => -(Bmul (deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z)
        (normalFactor (liftCircle L h.val) z)⁻¹ +
        Bmul (deriv (liftCircle L h₀.val) z)
          ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹)))
      (fun z => -deriv (liftCircle L h.val) z / normalFactor (liftCircle L h.val) z -
        -deriv (liftCircle L h₀.val) z / normalFactor (liftCircle L h₀.val) z) univ := fun z _ => by
    change -((deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z) *
        (normalFactor (liftCircle L h.val) z)⁻¹ +
        deriv (liftCircle L h₀.val) z *
          ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹)) = _
    simp only [div_eq_mul_inv]; ring
  let Jdn2 := (closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) (closedPatchJetsAdd Jdn2_a Jdn2_b)).transfer hEqDn2
  have hJdn2 : HolderBudget Jdn2 ν (C_dn2 * ‖h - h₀‖) := by
    have h1 := holderBudget_closedPatchJetsAdd hJdn2_a hJdn2_b
    have h2 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) h1)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
    exact holderBudget_transfer hEqDn2 (holderBudget_mono h2 (le_of_eq (by dsimp [C_dn2]; ring)))
  exact ⟨⟨Js, hJs⟩, ⟨Jds, hJds⟩, ⟨Jn2, hJn2⟩, ⟨Jdn2, hJdn2⟩⟩

private theorem exists_curvature_diff_jets {L ν h_min₀ R_d B_nf C_ds : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hMin₀_pos : 0 < h_min₀) (hRd_pos : 0 < R_d)
    (hBnf_nn : 0 ≤ B_nf) (hCds_nn : 0 ≤ C_ds)
    (h₀ : HolderProfile L 10 ν) (hLtRd₀ : 12 * ‖h₀‖ < R_d) (hMin₀_h : ∀ z : ℝ, h_min₀ / 2 ≤ liftCircle L h₀.val z)
    (hS_all : ∀ h : HolderProfile L 10 ν, 12 * ‖h‖ < R_d →
      (∃ Js : ClosedPatchJets (univ : Set ℝ) (fun z => (normalFactor (liftCircle L h.val) z)⁻¹) 8,
        HolderBudget Js ν B_nf) ∧
      (∃ Jds : ClosedPatchJets (univ : Set ℝ)
          (fun z => (normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹) 8,
        HolderBudget Jds ν (C_ds * ‖h - h₀‖))) :
    ∃ B_k C_dk : ℝ, 0 ≤ B_k ∧ 0 ≤ C_dk ∧
      (∃ Jk₀ : ClosedPatchJets (univ : Set ℝ) (curvature h₀.val) 8, HolderBudget Jk₀ ν B_k) ∧
      ∀ h : HolderProfile L 10 ν, 12 * ‖h‖ < R_d → (∀ z : ℝ, h_min₀ / 2 ≤ liftCircle L h.val z) →
        ∃ Jdk : ClosedPatchJets (univ : Set ℝ) (fun z => curvature h.val z - curvature h₀.val z) 8,
          HolderBudget Jdk ν (C_dk * ‖h - h₀‖) := by
  obtain ⟨C_bil1, hCbil1, hBil1⟩ := exists_closedPatchJets_bilinear (E := ℝ) 8
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  obtain ⟨B_hinv, hBhinv, hInvH⟩ := exists_closedPatchJets_inv (E := ℝ) 10 ν (h_min₀ / 2) R_d
    hν₀ hν₁ (by positivity) hRd_pos.le
  let B_hinv8 : ℝ := 4 * B_hinv
  let C_dhinv : ℝ := C_bil1 * 1 * (4 * 12) * (C_bil1 * 1 * B_hinv8 * B_hinv8)
  let B_s2 : ℝ := C_bil1 * 1 * B_nf * B_nf
  let B_s3 : ℝ := C_bil1 * 1 * B_s2 * B_nf
  let C_ds3 : ℝ := C_bil1 * 1 * C_ds * (B_s2 + B_s2 + B_s2)
  let C_dk : ℝ := (C_bil1 * 1 * C_dhinv * B_nf + C_bil1 * 1 * B_hinv8 * C_ds) +
    (C_bil1 * 1 * 12 * B_s3 + C_bil1 * 1 * R_d * C_ds3)
  let B_k : ℝ := C_bil1 * 1 * B_hinv8 * B_nf + C_bil1 * 1 * R_d * B_s3
  obtain ⟨Js₀, hJs₀⟩ := (hS_all h₀ hLtRd₀).1
  obtain ⟨_, _, _, ⟨Jdd₀, hJdd₀⟩⟩ := abs_deriv_le_and_jets hν₀ hν₁ h₀
  have hJdd₀_u : HolderBudget Jdd₀ ν R_d := holderBudget_mono hJdd₀ hLtRd₀.le
  let Jh₀ := closedPatchJets_of_holderProfile hν₀ h₀
  have hJh₀_u : HolderBudget Jh₀ ν R_d := by
    have : HolderBudget Jh₀ ν (12 * ‖h₀‖) := by
      rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
      exact holderBudget_closedPatchJets_of_holderProfile hν₀ h₀
    exact holderBudget_mono this hLtRd₀.le
  obtain ⟨Jhinv10₀, hJhinv10₀⟩ := hInvH convex_univ Jh₀
    (fun z _ => by rw [Jh₀.value_eq (mem_univ z)]; exact hMin₀_h z) hJh₀_u
  let Jhinv₀ := closedPatchJetsOfLe Jhinv10₀ (by omega : 8 ≤ 10)
  have hJhinv₀ : HolderBudget Jhinv₀ ν B_hinv8 := holderBudget_ofLe_univ hν₀ hν₁ Jhinv10₀ hJhinv10₀ (by omega)
  obtain ⟨Js₀2, hJs₀2⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Js₀ Js₀ hν₀ hν₁ hJs₀ hJs₀
  obtain ⟨Js₀3, hJs₀3⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Js₀2 Js₀ hν₀ hν₁ hJs₀2 hJs₀
  obtain ⟨Jk₀1, hJk₀1⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jhinv₀ Js₀ hν₀ hν₁ hJhinv₀ hJs₀
  obtain ⟨Jk₀2, hJk₀2⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jdd₀ Js₀3 hν₀ hν₁ hJdd₀_u hJs₀3
  let Jk₀_neg2 := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jk₀2
  have hEqK₀ : EqOn (fun z => Bmul (liftCircle L h₀.val z)⁻¹ (normalFactor (liftCircle L h₀.val) z)⁻¹ +
      -(Bmul (deriv (deriv (liftCircle L h₀.val)) z)
        (Bmul (Bmul (normalFactor (liftCircle L h₀.val) z)⁻¹ (normalFactor (liftCircle L h₀.val) z)⁻¹)
          (normalFactor (liftCircle L h₀.val) z)⁻¹)))
      (curvature h₀.val) univ := fun z _ => by
    change (liftCircle L h₀.val z)⁻¹ * (normalFactor (liftCircle L h₀.val) z)⁻¹ +
      -(deriv (deriv (liftCircle L h₀.val)) z * (((normalFactor (liftCircle L h₀.val) z)⁻¹ *
        (normalFactor (liftCircle L h₀.val) z)⁻¹) * (normalFactor (liftCircle L h₀.val) z)⁻¹)) = _
    have hne₀ : liftCircle L h₀.val z ≠ 0 := ((half_pos hMin₀_pos).trans_le (hMin₀_h z)).ne'
    have hsq₀ : √(1 + deriv (liftCircle L h₀.val) z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [curvature, normalFactor]; field_simp [hne₀, hsq₀]; ring
  let Jk₀ := (closedPatchJetsAdd Jk₀1 Jk₀_neg2).transfer hEqK₀
  have hJk₀ : HolderBudget Jk₀ ν B_k := by
    have hNeg := holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJk₀2)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
    exact holderBudget_transfer hEqK₀ (holderBudget_closedPatchJetsAdd hJk₀1 hNeg)
  refine ⟨B_k, C_dk, by positivity, by positivity, ⟨Jk₀, hJk₀⟩, ?_⟩
  intro h hLtRd hBdH
  obtain ⟨⟨Js, hJs⟩, ⟨Jds, hJds⟩⟩ := hS_all h hLtRd
  obtain ⟨_, _, ⟨Jd9, _⟩, _⟩ := abs_deriv_le_and_jets hν₀ hν₁ h
  obtain ⟨_, _, ⟨Jd9₀, _⟩, _⟩ := abs_deriv_le_and_jets hν₀ hν₁ h₀
  obtain ⟨_, _, ⟨Jd9_diff, _⟩, ⟨Jdd_diff_raw, hJdd_diff_raw⟩⟩ := abs_deriv_le_and_jets hν₀ hν₁ (h - h₀)
  have hEqDd : EqOn (deriv (liftCircle L (h - h₀).val))
      (fun z => deriv (liftCircle L h.val) z - deriv (liftCircle L h₀.val) z) univ := fun z _ => by
    have hD : liftCircle L (h - h₀).val = fun w => liftCircle L h.val w - liftCircle L h₀.val w := rfl
    change deriv (liftCircle L (h - h₀).val) z = _
    rw [hD]
    exact (((h.property.1.differentiable (by norm_num) z).hasDerivAt).sub
      ((h₀.property.1.differentiable (by norm_num) z).hasDerivAt)).deriv
  have hEqDdd : EqOn (deriv (deriv (liftCircle L (h - h₀).val)))
      (fun z => deriv (deriv (liftCircle L h.val)) z - deriv (deriv (liftCircle L h₀.val)) z) univ :=
    fun z _ => by
      have hSubFn : deriv (liftCircle L (h - h₀).val) =
          fun w => deriv (liftCircle L h.val) w - deriv (liftCircle L h₀.val) w :=
        funext fun w => hEqDd (mem_univ w)
      have hDh : DifferentiableAt ℝ (deriv (liftCircle L h.val)) z :=
        ((contDiffOn_univ.mp (Jd9.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 9))).differentiable one_ne_zero) z
      have hDh₀ : DifferentiableAt ℝ (deriv (liftCircle L h₀.val)) z :=
        ((contDiffOn_univ.mp (Jd9₀.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 9))).differentiable one_ne_zero) z
      change deriv (deriv (liftCircle L (h - h₀).val)) z = _
      rw [hSubFn]
      exact (hDh.hasDerivAt.sub hDh₀.hasDerivAt).deriv
  let Jdd_diff := Jdd_diff_raw.transfer hEqDdd
  have hJdd_diff : HolderBudget Jdd_diff ν (12 * ‖h - h₀‖) := holderBudget_transfer hEqDdd hJdd_diff_raw
  let Jh := closedPatchJets_of_holderProfile hν₀ h
  have hJh_u : HolderBudget Jh ν R_d := by
    have : HolderBudget Jh ν (12 * ‖h‖) := by
      rw [show (12 : ℝ) = ((10 : ℕ) : ℝ) + 2 by norm_num]
      exact holderBudget_closedPatchJets_of_holderProfile hν₀ h
    exact holderBudget_mono this hLtRd.le
  obtain ⟨Jhinv10, hJhinv10⟩ := hInvH convex_univ Jh
    (fun z _ => by rw [Jh.value_eq (mem_univ z)]; exact hBdH z) hJh_u
  let Jhinv := closedPatchJetsOfLe Jhinv10 (by omega : 8 ≤ 10)
  have hJhinv : HolderBudget Jhinv ν B_hinv8 := holderBudget_ofLe_univ hν₀ hν₁ Jhinv10 hJhinv10 (by omega)
  let Jh_diff8 := closedPatchJetsOfLe (closedPatchJets_of_holderProfile hν₀ (h - h₀)) (by omega : 8 ≤ 10)
  have hJh_diff8 : HolderBudget Jh_diff8 ν (4 * (12 * ‖h - h₀‖)) :=
    holderBudget_ofLe_univ hν₀ hν₁ _ (closedPatchJets_holderProfile_sub hν₀ h₀ h) (by omega)
  let Jneg_hdiff := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jh_diff8
  have hJneg_hdiff : HolderBudget Jneg_hdiff ν (4 * 12 * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJh_diff8)
      ((mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)).trans_eq (by ring))
  obtain ⟨JhinvSq, hJhinvSq⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jhinv Jhinv₀ hν₀ hν₁ hJhinv hJhinv₀
  obtain ⟨Jdhinv_raw, hJdhinv_raw⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jneg_hdiff JhinvSq
    hν₀ hν₁ hJneg_hdiff hJhinvSq
  have hEqDhinv : EqOn (fun z => Bmul (-liftCircle L (h - h₀).val z) (Bmul (liftCircle L h.val z)⁻¹ (liftCircle L h₀.val z)⁻¹))
      (fun z => (liftCircle L h.val z)⁻¹ - (liftCircle L h₀.val z)⁻¹) univ := fun z _ => by
    change -(liftCircle L h.val z - liftCircle L h₀.val z) * ((liftCircle L h.val z)⁻¹ * (liftCircle L h₀.val z)⁻¹) = _
    have h1 : liftCircle L h.val z ≠ 0 := by linarith [hBdH z]
    have h2 : liftCircle L h₀.val z ≠ 0 := by linarith [hMin₀_h z]
    field_simp [h1, h2]; ring
  let Jdhinv := Jdhinv_raw.transfer hEqDhinv
  have hJdhinv : HolderBudget Jdhinv ν (C_dhinv * ‖h - h₀‖) :=
    holderBudget_transfer hEqDhinv (holderBudget_mono hJdhinv_raw (le_of_eq (by dsimp [C_dhinv]; ring)))
  obtain ⟨Js2, hJs2⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Js Js hν₀ hν₁ hJs hJs
  obtain ⟨Js_s₀, hJs_s₀⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Js Js₀ hν₀ hν₁ hJs hJs₀
  obtain ⟨Js3, hJs3⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Js2 Js hν₀ hν₁ hJs2 hJs
  let Jquad := closedPatchJetsAdd (closedPatchJetsAdd Js2 Js_s₀) Js₀2
  have hJquad : HolderBudget Jquad ν (B_s2 + B_s2 + B_s2) :=
    holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJs2 hJs_s₀) hJs₀2
  obtain ⟨Jds3_raw, hJds3_raw⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jds Jquad
    hν₀ hν₁ hJds hJquad
  have hEqDs3 : EqOn (fun z => Bmul ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹)
        (Bmul (normalFactor (liftCircle L h.val) z)⁻¹ (normalFactor (liftCircle L h.val) z)⁻¹ +
          Bmul (normalFactor (liftCircle L h.val) z)⁻¹ (normalFactor (liftCircle L h₀.val) z)⁻¹ +
          Bmul (normalFactor (liftCircle L h₀.val) z)⁻¹ (normalFactor (liftCircle L h₀.val) z)⁻¹))
      (fun z => (normalFactor (liftCircle L h.val) z)⁻¹ ^ 3 - (normalFactor (liftCircle L h₀.val) z)⁻¹ ^ 3) univ :=
    fun z _ => by
      change ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹) * _ = _
      dsimp [Bmul]; ring
  let Jds3 := Jds3_raw.transfer hEqDs3
  have hJds3 : HolderBudget Jds3 ν (C_ds3 * ‖h - h₀‖) :=
    holderBudget_transfer hEqDs3 (holderBudget_mono hJds3_raw (le_of_eq (by dsimp [C_ds3]; ring)))
  obtain ⟨Jdk_1a, hJdk_1a⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jdhinv Js hν₀ hν₁ hJdhinv hJs
  obtain ⟨Jdk_1b, hJdk_1b⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jhinv₀ Jds hν₀ hν₁ hJhinv₀ hJds
  obtain ⟨Jdk_2a, hJdk_2a⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jdd_diff Js3 hν₀ hν₁ hJdd_diff hJs3
  obtain ⟨Jdk_2b, hJdk_2b⟩ := hBil1 Bmul 1 zero_le_one hBmul convex_univ Jdd₀ Jds3 hν₀ hν₁ hJdd₀_u hJds3
  let Jdk_1 := closedPatchJetsAdd Jdk_1a Jdk_1b
  let Jdk_2 := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) (closedPatchJetsAdd Jdk_2a Jdk_2b)
  have hEqDk : EqOn (fun z => (Bmul ((liftCircle L h.val z)⁻¹ - (liftCircle L h₀.val z)⁻¹)
          (normalFactor (liftCircle L h.val) z)⁻¹ +
        Bmul (liftCircle L h₀.val z)⁻¹
          ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹)) +
      -(Bmul (deriv (deriv (liftCircle L h.val)) z - deriv (deriv (liftCircle L h₀.val)) z)
          (Bmul (Bmul (normalFactor (liftCircle L h.val) z)⁻¹ (normalFactor (liftCircle L h.val) z)⁻¹)
            (normalFactor (liftCircle L h.val) z)⁻¹) +
        Bmul (deriv (deriv (liftCircle L h₀.val)) z)
          ((normalFactor (liftCircle L h.val) z)⁻¹ ^ 3 - (normalFactor (liftCircle L h₀.val) z)⁻¹ ^ 3)))
      (fun z => curvature h.val z - curvature h₀.val z) univ := fun z _ => by
    change ((liftCircle L h.val z)⁻¹ - (liftCircle L h₀.val z)⁻¹) * (normalFactor (liftCircle L h.val) z)⁻¹ +
        (liftCircle L h₀.val z)⁻¹ * ((normalFactor (liftCircle L h.val) z)⁻¹ - (normalFactor (liftCircle L h₀.val) z)⁻¹) +
      -((deriv (deriv (liftCircle L h.val)) z - deriv (deriv (liftCircle L h₀.val)) z) *
          (((normalFactor (liftCircle L h.val) z)⁻¹ * (normalFactor (liftCircle L h.val) z)⁻¹) *
            (normalFactor (liftCircle L h.val) z)⁻¹) +
        deriv (deriv (liftCircle L h₀.val)) z *
          ((normalFactor (liftCircle L h.val) z)⁻¹ ^ 3 - (normalFactor (liftCircle L h₀.val) z)⁻¹ ^ 3)) = _
    have hne : liftCircle L h.val z ≠ 0 := by linarith [hBdH z]
    have hne₀ : liftCircle L h₀.val z ≠ 0 := ((half_pos hMin₀_pos).trans_le (hMin₀_h z)).ne'
    have hsq : √(1 + deriv (liftCircle L h.val) z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq₀ : √(1 + deriv (liftCircle L h₀.val) z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [curvature, normalFactor]; field_simp [hne, hne₀, hsq, hsq₀]; ring
  let Jdk := (closedPatchJetsAdd Jdk_1 Jdk_2).transfer hEqDk
  have hJdk : HolderBudget Jdk ν (C_dk * ‖h - h₀‖) := by
    have h1 := holderBudget_closedPatchJetsAdd hJdk_1a hJdk_1b
    have h2pos := holderBudget_closedPatchJetsAdd hJdk_2a hJdk_2b
    have h2 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) h2pos)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
    exact holderBudget_transfer hEqDk (holderBudget_mono (holderBudget_closedPatchJetsAdd h1 h2)
      (le_of_eq (by dsimp [C_dk]; ring)))
  exact ⟨Jdk, hJdk⟩

/-- Uniform wall perturbation jets at order `8` on `univ : Set (ℝ × ℝ)` for `‖h - h₀‖ ≤ δ₁`. -/
theorem exists_wall_perturbation_jets {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z) :
    ∃ (δ₁ C_w : ℝ), 0 < δ₁ ∧ 0 ≤ C_w ∧
      ∀ h : HolderProfile L 10 ν, ‖h - h₀‖ ≤ δ₁ →
        (∀ z, 0 < h z) ∧
        (∃ J_n : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallNormalProd h) 8,
          HolderBudget J_n ν C_w) ∧
        (∃ J_dn : ClosedPatchJets (univ : Set (ℝ × ℝ))
            (fun p => wallNormalProd h p - wallNormalProd h₀ p) 8,
          HolderBudget J_dn ν (C_w * ‖h - h₀‖)) ∧
        (∃ J_dc : ClosedPatchJets (univ : Set (ℝ × ℝ))
            (fun p => capillaryWall 1 h p - capillaryWall 1 h₀ p) 8,
          HolderBudget J_dc ν (C_w * ‖h - h₀‖)) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨h_min₀, h_min₀_pos, hMin₀⟩ := exists_pos_min_liftCircle (Fact.out : 0 < L) hc₀ hp₀
  let δ₁ : ℝ := min 1 (h_min₀ / 24)
  let R_d : ℝ := 12 * (‖h₀‖ + 1) + 1
  have hRd_pos : 0 < R_d := by dsimp [R_d]; positivity
  have hLtRd₀ : 12 * ‖h₀‖ < R_d := by dsimp [R_d]; linarith
  have hMin₀_half : ∀ z : ℝ, h_min₀ / 2 ≤ liftCircle L h₀.val z := fun z => by
    linarith [hMin₀ z, h_min₀_pos]
  obtain ⟨B_nf, B_n2, C_ds, C_dn2, hBnf_nn, hBn2_nn, hCds_nn, hCdn2_nn, hDsAll⟩ :=
    exists_ds_and_dn2_jets (L := L) hν₀ hν₁ hRd_pos h₀ hLtRd₀
  obtain ⟨B_k, C_dk, hBk_nn, hCdk_nn, ⟨Jk₀, hJk₀⟩, hKAll⟩ :=
    exists_curvature_diff_jets (L := L) hν₀ hν₁ h_min₀_pos hRd_pos hBnf_nn hCds_nn h₀ hLtRd₀ hMin₀_half
      (fun h hLt => ⟨(hDsAll h hLt).1, (hDsAll h hLt).2.1⟩)
  obtain ⟨C_bil2, hCbil2, hBil2⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) 8
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  let lsmulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hLsmulCart : ∀ a : ℝ, ∀ v : Cartesian, ‖lsmulCart a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    change ‖a • v‖ ≤ 1 * ‖a‖ * ‖v‖; rw [one_mul, norm_smul]
  let fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hFst : ‖fst‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    change ‖p.1‖ ≤ 1 * ‖p‖; rw [one_mul]; exact norm_fst_le p
  have hSnd : ‖snd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    change ‖p.2‖ ≤ 1 * ‖p‖; rw [one_mul]; exact norm_snd_le p
  let e₀ : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let e₁ : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  let e₂ : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 2 1)
  have he₀ : ‖e₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have he₁ : ‖e₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have he₂ : ‖e₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  obtain ⟨Jcos, hJcos⟩ := closedPatchJets_cos hν₀ hν₁ 8
  obtain ⟨Jsin, hJsin⟩ := closedPatchJets_sin hν₀ hν₁ 8
  let JcosP := closedPatchJetsCompLinear isOpen_univ fst (fun _ _ => mem_univ _) Jcos
  let JsinP := closedPatchJetsCompLinear isOpen_univ fst (fun _ _ => mem_univ _) Jsin
  let B_trig : ℝ := (8 + 1 : ℝ) + 2
  have hJcosP : HolderBudget JcosP ν B_trig :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ fst hFst (fun _ _ => mem_univ _) hν₀ hJcos
  have hJsinP : HolderBudget JsinP ν B_trig :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ fst hFst (fun _ _ => mem_univ _) hν₀ hJsin
  let Jk₀P := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Jk₀
  have hJk₀P : HolderBudget Jk₀P ν B_k :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJk₀
  let Jk₀P_neg := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jk₀P
  have hJk₀P_neg : HolderBudget Jk₀P_neg ν B_k :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJk₀P)
      (mul_le_of_le_one_left hBk_nn (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  let B_wn0 : ℝ := C_bil2 * 1 * B_nf * B_trig
  let B_wn : ℝ := B_wn0 + B_wn0 + B_n2
  let C_dwn0 : ℝ := C_bil2 * 1 * C_ds * B_trig
  let C_dwn : ℝ := C_dwn0 + C_dwn0 + C_dn2
  let C_dc : ℝ := C_bil2 * 1 * C_dk * B_wn + C_bil2 * 1 * B_k * C_dwn
  let C_w : ℝ := max B_wn (max C_dwn C_dc)
  refine ⟨δ₁, C_w, by dsimp [δ₁]; positivity, by dsimp [C_w]; positivity, ?_⟩
  intro h hh_dist
  have hDiffLe1 : ‖h - h₀‖ ≤ 1 := hh_dist.trans (min_le_left _ _)
  have hDiffLeHmin : ‖h - h₀‖ ≤ h_min₀ / 24 := hh_dist.trans (min_le_right _ _)
  have hNormH : ‖h‖ ≤ ‖h₀‖ + 1 := by
    have hN := norm_add_le (h - h₀) h₀
    rw [sub_add_cancel] at hN
    linarith
  have hLtRd : 12 * ‖h‖ < R_d := by dsimp [R_d]; linarith
  have hBdH : ∀ z : ℝ, h_min₀ / 2 ≤ liftCircle L h.val z := fun z => by
    have hSub : |liftCircle L h.val z - liftCircle L h₀.val z| ≤ h_min₀ / 2 := by
      have : liftCircle L h.val z - liftCircle L h₀.val z = liftCircle L (h - h₀).val z := rfl
      rw [this]
      calc |liftCircle L (h - h₀).val z| ≤ 12 * ‖h - h₀‖ := abs_liftCircle_le_twelve_norm hν₀ (h - h₀) z
        _ ≤ 12 * (h_min₀ / 24) := mul_le_mul_of_nonneg_left hDiffLeHmin (by norm_num)
        _ = h_min₀ / 2 := by ring
    linarith [(abs_le.mp hSub).1, hMin₀ z]
  have hp : ∀ z : AddCircle L, 0 < h z := fun z => by
    obtain ⟨zr, rfl⟩ := QuotientAddGroup.mk_surjective z
    change 0 < liftCircle L h.val zr
    linarith [hBdH zr]
  obtain ⟨⟨Js, hJs⟩, ⟨Jds, hJds⟩, ⟨Jn2, hJn2⟩, ⟨Jdn2, hJdn2⟩⟩ := hDsAll h hLtRd
  obtain ⟨Jdk, hJdk⟩ := hKAll h hLtRd hBdH
  let JsP := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Js
  have hJsP : HolderBudget JsP ν B_nf :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJs
  let JdsP := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Jds
  have hJdsP : HolderBudget JdsP ν (C_ds * ‖h - h₀‖) :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJds
  let Jn2P := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Jn2
  have hJn2P : HolderBudget Jn2P ν B_n2 :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJn2
  let Jdn2P := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Jdn2
  have hJdn2P : HolderBudget Jdn2P ν (C_dn2 * ‖h - h₀‖) :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJdn2
  -- `J_n`
  obtain ⟨Jwn0_s, hJwn0_s⟩ := hBil2 Bmul 1 zero_le_one hBmul convex_univ JsP JcosP hν₀ hν₁ hJsP hJcosP
  obtain ⟨Jwn1_s, hJwn1_s⟩ := hBil2 Bmul 1 zero_le_one hBmul convex_univ JsP JsinP hν₀ hν₁ hJsP hJsinP
  let Jwn0 := closedPatchJetsCompCLM e₀ Jwn0_s
  let Jwn1 := closedPatchJetsCompCLM e₁ Jwn1_s
  let Jwn2 := closedPatchJetsCompCLM e₂ Jn2P
  have hJwn0 : HolderBudget Jwn0 ν B_wn0 :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₀ hJwn0_s) (mul_le_of_le_one_left (by positivity) he₀)
  have hJwn1 : HolderBudget Jwn1 ν B_wn0 :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₁ hJwn1_s) (mul_le_of_le_one_left (by positivity) he₁)
  have hJwn2 : HolderBudget Jwn2 ν B_n2 :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₂ hJn2P) (mul_le_of_le_one_left hBn2_nn he₂)
  have hEqWn : EqOn (fun p : ℝ × ℝ => e₀ (Bmul (normalFactor (liftCircle L h.val) p.2)⁻¹ (Real.cos p.1)) +
      e₁ (Bmul (normalFactor (liftCircle L h.val) p.2)⁻¹ (Real.sin p.1)) +
      e₂ (-deriv (liftCircle L h.val) p.2 / normalFactor (liftCircle L h.val) p.2))
      (wallNormalProd h.val) univ := fun p _ => by
    ext i; fin_cases i <;>
      simp [wallNormalProd, wallNormal, e₀, e₁, e₂, Bmul, div_eq_mul_inv, mul_comm]
  let J_n := (closedPatchJetsAdd (closedPatchJetsAdd Jwn0 Jwn1) Jwn2).transfer hEqWn
  have hJn_bud : HolderBudget J_n ν B_wn :=
    holderBudget_transfer hEqWn
      (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJwn0 hJwn1) hJwn2)
  -- `J_dn`
  obtain ⟨Jdwn0_s, hJdwn0_s⟩ := hBil2 Bmul 1 zero_le_one hBmul convex_univ JdsP JcosP hν₀ hν₁ hJdsP hJcosP
  obtain ⟨Jdwn1_s, hJdwn1_s⟩ := hBil2 Bmul 1 zero_le_one hBmul convex_univ JdsP JsinP hν₀ hν₁ hJdsP hJsinP
  let Jdwn0 := closedPatchJetsCompCLM e₀ Jdwn0_s
  let Jdwn1 := closedPatchJetsCompCLM e₁ Jdwn1_s
  let Jdwn2 := closedPatchJetsCompCLM e₂ Jdn2P
  have hJdwn0 : HolderBudget Jdwn0 ν (C_dwn0 * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₀ hJdwn0_s)
      ((mul_le_of_le_one_left (by positivity) he₀).trans_eq (by dsimp [C_dwn0]; ring))
  have hJdwn1 : HolderBudget Jdwn1 ν (C_dwn0 * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₁ hJdwn1_s)
      ((mul_le_of_le_one_left (by positivity) he₁).trans_eq (by dsimp [C_dwn0]; ring))
  have hJdwn2 : HolderBudget Jdwn2 ν (C_dn2 * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₂ hJdn2P) (mul_le_of_le_one_left (by positivity) he₂)
  have hEqDwn : EqOn (fun p : ℝ × ℝ =>
      e₀ (Bmul ((normalFactor (liftCircle L h.val) p.2)⁻¹ - (normalFactor (liftCircle L h₀.val) p.2)⁻¹)
        (Real.cos p.1)) +
      e₁ (Bmul ((normalFactor (liftCircle L h.val) p.2)⁻¹ - (normalFactor (liftCircle L h₀.val) p.2)⁻¹)
        (Real.sin p.1)) +
      e₂ (-deriv (liftCircle L h.val) p.2 / normalFactor (liftCircle L h.val) p.2 -
        -deriv (liftCircle L h₀.val) p.2 / normalFactor (liftCircle L h₀.val) p.2))
      (fun p => wallNormalProd h.val p - wallNormalProd h₀.val p) univ := fun p _ => by
    ext i; fin_cases i <;>
      simp [wallNormalProd, wallNormal, e₀, e₁, e₂, Bmul, div_eq_mul_inv] <;> ring
  let J_dn := (closedPatchJetsAdd (closedPatchJetsAdd Jdwn0 Jdwn1) Jdwn2).transfer hEqDwn
  have hJdn_bud : HolderBudget J_dn ν (C_dwn * ‖h - h₀‖) :=
    holderBudget_transfer hEqDwn (holderBudget_mono
      (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJdwn0 hJdwn1) hJdwn2)
      (le_of_eq (by dsimp [C_dwn]; ring)))
  -- `J_dc`
  let JdkP := closedPatchJetsCompLinear isOpen_univ snd (fun _ _ => mem_univ _) Jdk
  have hJdkP : HolderBudget JdkP ν (C_dk * ‖h - h₀‖) :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ snd hSnd (fun _ _ => mem_univ _) hν₀ hJdk
  let JdkP_neg := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) JdkP
  have hJdkP_neg : HolderBudget JdkP_neg ν (C_dk * ‖h - h₀‖) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJdkP)
      (mul_le_of_le_one_left (by positivity) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨Jdc1, hJdc1⟩ := hBil2 lsmulCart 1 zero_le_one hLsmulCart convex_univ JdkP_neg J_n
    hν₀ hν₁ hJdkP_neg hJn_bud
  obtain ⟨Jdc2, hJdc2⟩ := hBil2 lsmulCart 1 zero_le_one hLsmulCart convex_univ Jk₀P_neg J_dn
    hν₀ hν₁ hJk₀P_neg hJdn_bud
  have hEqDc : EqOn (fun p : ℝ × ℝ =>
      lsmulCart (-(curvature h.val p.2 - curvature h₀.val p.2)) (wallNormalProd h.val p) +
      lsmulCart (-curvature h₀.val p.2) (wallNormalProd h.val p - wallNormalProd h₀.val p))
      (fun p => capillaryWall 1 h.val p - capillaryWall 1 h₀.val p) univ := fun p _ => by
    change (-(curvature h.val p.2 - curvature h₀.val p.2)) • wallNormalProd h.val p +
      (-curvature h₀.val p.2) • (wallNormalProd h.val p - wallNormalProd h₀.val p) =
      (-1 * curvature h.val p.2) • wallNormalProd h.val p -
        (-1 * curvature h₀.val p.2) • wallNormalProd h₀.val p
    rw [neg_smul, sub_smul, smul_sub, neg_smul, neg_one_mul, neg_one_mul, neg_smul, neg_smul]; abel
  let J_dc := (closedPatchJetsAdd Jdc1 Jdc2).transfer hEqDc
  have hJdc_bud : HolderBudget J_dc ν (C_dc * ‖h - h₀‖) :=
    holderBudget_transfer hEqDc (holderBudget_mono (holderBudget_closedPatchJetsAdd hJdc1 hJdc2)
      (le_of_eq (by dsimp [C_dc]; ring)))
  refine ⟨hp,
    ⟨J_n, holderBudget_mono hJn_bud (le_max_left _ _)⟩,
    ⟨J_dn, holderBudget_mono hJdn_bud (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩,
    ⟨J_dc, holderBudget_mono hJdc_bud (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩⟩

end PerturbationJetEstimates

end
end DropFormation.Manuscript.AppF.Lemma05GraphPullbackJets
