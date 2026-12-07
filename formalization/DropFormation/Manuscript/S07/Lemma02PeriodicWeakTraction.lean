import DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
import DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete
import DropFormation.Manuscript.S07.Lemma02PeriodicStrain
import DropFormation.Manuscript.S07.Lemma02Variational

/-!
# The periodic weak traction inverse in Lemma 7.2

The divergence and axial integral are prescribed by the averaged periodic
lift. The strain estimate on zero-axial equivariant fields gives coercivity
on the kernel. The weak equation for arbitrary tests follows by averaging.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction

open ContinuousLinearMap InnerProductSpace MeasureTheory
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02Variational
open scoped InnerProductSpace

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {hc : Continuous h}

local instance fixedVelocityNormedSpace (A : PeriodicAveraging hc) :
    NormedSpace ℝ (fixedVelocity A) :=
  Submodule.normedSpace (𝕜 := ℝ) (fixedVelocity A)

local instance fixedVelocityInnerProductSpace (A : PeriodicAveraging hc) :
    InnerProductSpace ℝ (fixedVelocity A) :=
  Submodule.innerProductSpace (fixedVelocity A)

local instance fixedPressureInnerProductSpace (A : PeriodicAveraging hc) :
    InnerProductSpace ℝ (fixedPressure A) :=
  Submodule.innerProductSpace (fixedPressure A)

private def precomposeDual {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) :
    (Y →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
  (compL ℝ X Y ℝ).flip P

/-- Loads invariant under the same orthogonal averaging as the velocity. -/
def invariantLoad (A : PeriodicAveraging hc) :
    Submodule ℝ (periodicH1Graph hc →L[ℝ] ℝ) :=
  (precomposeDual A.velocity - ContinuousLinearMap.id ℝ _).ker

theorem invariantLoad_apply_average (A : PeriodicAveraging hc) (F : invariantLoad A)
    (v : periodicH1Graph hc) :
    (F : periodicH1Graph hc →L[ℝ] ℝ) (A.velocity v) = (F : periodicH1Graph hc →L[ℝ] ℝ) v := by
  have hF := F.property
  change (F : periodicH1Graph hc →L[ℝ] ℝ).comp A.velocity - F = 0 at hF
  exact congrArg (fun P : periodicH1Graph hc →L[ℝ] ℝ ↦ P v) (sub_eq_zero.mp hF)

private def restrictDual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) : (V →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] ℝ :=
  (compL ℝ S V ℝ).flip S.subtypeL

private def restrictBilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (S : Submodule ℝ V) : S →L[ℝ] S →L[ℝ] ℝ :=
  ((restrictDual S).comp a).comp S.subtypeL

private def fixedViscousForm (A : PeriodicAveraging hc) (η : ℝ) :
    fixedVelocity A →L[ℝ] fixedVelocity A →L[ℝ] ℝ :=
  restrictBilinear (periodicViscousForm hc η) (fixedVelocity A)

private theorem fixedViscousForm_apply (A : PeriodicAveraging hc) (η : ℝ)
    (u v : fixedVelocity A) :
    fixedViscousForm A η u v =
      periodicViscousForm hc η (u : periodicH1Graph hc) (v : periodicH1Graph hc) :=
  rfl

/-- The estimate from Korn's inequality for equivariant fields with zero axial integral. -/
def PeriodicKorn (A : PeriodicAveraging hc) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : fixedVelocity A,
    periodicAxialIntegral hc u = 0 → ‖u‖ ≤ C * ‖periodicStrain hc u‖

set_option maxHeartbeats 700000 in
private theorem coerciveOfKorn (A : PeriodicAveraging hc) {η : ℝ} (hη : 0 < η)
    (hK : PeriodicKorn A) : CoerciveOnKernel (V := fixedVelocity A) (Q := FixedDatum A)
      (fixedViscousForm A η) (fixedConstraint A) := by
  obtain ⟨C, hC, hK⟩ := hK
  have hC₂ : 0 < C ^ 2 := sq_pos_of_pos hC
  have hη₂ : 0 < 2 * η := by positivity
  refine ⟨2 * η / C ^ 2, div_pos hη₂ hC₂, ?_⟩
  intro u hu
  have hM : periodicAxialIntegral hc (u : periodicH1Graph hc) = 0 :=
    congrArg WithLp.snd hu
  have huK := hK u hM
  have hS : ‖u‖ ^ 2 ≤ C ^ 2 * ‖periodicStrain hc (u : periodicH1Graph hc)‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).2 huK
  change (2 * η / C ^ 2) * ‖u‖ * ‖u‖ ≤
    periodicViscousForm hc η (u : periodicH1Graph hc) (u : periodicH1Graph hc)
  rw [periodicViscousForm_self]
  calc
    _ = (2 * η) * (‖u‖ ^ 2 / C ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hC₂).2 (by simpa only [mul_comm] using hS)) hη₂.le

set_option maxHeartbeats 700000 in
private theorem inner_fixedConstraint (A : PeriodicAveraging hc) (p : FixedDatum A)
    (u : fixedVelocity A) :
    ⟪p, fixedConstraint A u⟫_ℝ =
      ⟪(p.fst : PeriodicSourceLp h), periodicDivergence h (u : periodicH1Graph hc)⟫_ℝ +
        p.snd * periodicAxialIntegral hc (u : periodicH1Graph hc) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(p.fst : PeriodicSourceLp h), ((fixedConstraint A u).fst : PeriodicSourceLp h)⟫_ℝ +
    ⟪p.snd, (fixedConstraint A u).snd⟫_ℝ = _
  rw [fixedConstraint_fst A u, fixedConstraint_snd A u, Real.inner_apply]

/-- The stress equation on every periodic H¹ test, together with the divergence
and axial-integral data. The pressure and axial multiplier occupy the two
components of the second output. -/
def IsPeriodicWeakTraction (A : PeriodicAveraging hc) (η : ℝ)
    (F : periodicH1Graph hc →L[ℝ] ℝ) (d : FixedDatum A)
    (w : fixedVelocity A × FixedDatum A) : Prop :=
  fixedConstraint A w.1 = d ∧
    ∀ v : periodicH1Graph hc,
      periodicViscousForm hc η (w.1 : periodicH1Graph hc) v -
        ⟪(w.2.fst : PeriodicSourceLp h), periodicDivergence h v⟫_ℝ -
          w.2.snd * periodicAxialIntegral hc v = F v

private def restrictedLoad (A : PeriodicAveraging hc) :
    invariantLoad A →L[ℝ] fixedVelocity A →L[ℝ] ℝ :=
  (restrictDual (fixedVelocity A)).comp (invariantLoad A).subtypeL

private theorem restrictedLoad_apply (A : PeriodicAveraging hc) (F : invariantLoad A)
    (v : fixedVelocity A) :
    restrictedLoad A F v = (F : periodicH1Graph hc →L[ℝ] ℝ) (v : periodicH1Graph hc) :=
  rfl

private def restrictedData (A : PeriodicAveraging hc) :
    (invariantLoad A × FixedDatum A) →L[ℝ] ((fixedVelocity A →L[ℝ] ℝ) × FixedDatum A) :=
  ((restrictedLoad A).comp (fst ℝ _ _)).prod (snd ℝ _ _)

private def FixedTestEquation (A : PeriodicAveraging hc) (η : ℝ)
    (F : invariantLoad A) (w : fixedVelocity A × FixedDatum A) : Prop :=
  ∀ v : fixedVelocity A,
    fixedViscousForm A η w.1 v - ⟪w.2, fixedConstraint A v⟫_ℝ = restrictedLoad A F v

set_option maxHeartbeats 1050000 in
private theorem weak_eq_on_all_tests (A : PeriodicAveraging hc) (η : ℝ)
    (F : invariantLoad A) (w : fixedVelocity A × FixedDatum A)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v))
    (hFixed : FixedTestEquation A η F w) (v : periodicH1Graph hc) :
    periodicViscousForm hc η (w.1 : periodicH1Graph hc) v -
      ⟪(w.2.fst : PeriodicSourceLp h), periodicDivergence h v⟫_ℝ -
        w.2.snd * periodicAxialIntegral hc v =
          (F : periodicH1Graph hc →L[ℝ] ℝ) v := by
  let v₀ := averagedVelocity A v
  let u : periodicH1Graph hc := w.1
  let p : PeriodicSourceLp h := w.2.fst
  let d := periodicDivergence h v
  have hA : fixedViscousForm A η w.1 v₀ = periodicViscousForm hc η u v :=
    (fixedViscousForm_apply A η w.1 v₀).trans ((hSym u v).symm.trans
      (congrArg (fun z ↦ periodicViscousForm hc η z v) (velocity_fixed A w.1)))
  have hD : ⟪p, periodicDivergence h (v₀ : periodicH1Graph hc)⟫_ℝ = ⟪p, d⟫_ℝ :=
    (congrArg (fun z : PeriodicSourceLp h ↦ ⟪p, z⟫_ℝ) (A.divergence_avg v)).trans
      ((A.pressure_adjoint p d).symm.trans
        (congrArg (fun z : PeriodicSourceLp h ↦ ⟪z, d⟫_ℝ) (pressure_fixed A w.2.fst)))
  have hP : ⟪w.2, fixedConstraint A v₀⟫_ℝ =
      ⟪p, d⟫_ℝ + w.2.snd * periodicAxialIntegral hc v :=
    (inner_fixedConstraint A w.2 v₀).trans
      (congrArg₂ (· + ·) hD (congrArg (w.2.snd * ·) (A.axial_avg v)))
  have hF : restrictedLoad A F v₀ = (F : periodicH1Graph hc →L[ℝ] ℝ) v :=
    (restrictedLoad_apply A F v₀).trans (invariantLoad_apply_average A F v)
  exact (sub_sub _ _ _).trans
    ((congrArg₂ (· - ·) hA hP).symm.trans ((hFixed v₀).trans hF))

set_option maxHeartbeats 850000 in
private theorem fixed_tests_of_weak (A : PeriodicAveraging hc) (η : ℝ)
    (F : invariantLoad A) {d : FixedDatum A} {w : fixedVelocity A × FixedDatum A}
    (hw : IsPeriodicWeakTraction A η F d w) : FixedTestEquation A η F w := by
  intro v
  exact (congrArg₂ (· - ·) (fixedViscousForm_apply A η w.1 v)
    (inner_fixedConstraint A w.2 v)).trans ((sub_sub _ _ _).symm.trans
      ((hw.2 (v : periodicH1Graph hc)).trans (restrictedLoad_apply A F v).symm))

private theorem exists_precomposedSolve
    {V Q X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E B) (ha : CoerciveOnKernel a B)
    (J : X →L[ℝ] (V →L[ℝ] ℝ) × Q) :
    ∃ S : X →L[ℝ] V × Q, ∀ x,
      (B (S x).1 = (J x).2 ∧ ∀ v, a (S x).1 v - ⟪(S x).2, B v⟫_ℝ = (J x).1 v) ∧
        ∀ w : V × Q, B w.1 = (J x).2 →
          (∀ v, a w.1 v - ⟪w.2, B v⟫_ℝ = (J x).1 v) → w = S x := by
  refine ⟨(solve a B E ha).comp J, fun x ↦ ⟨solve_spec a B E hE ha (J x), ?_⟩⟩
  rintro ⟨u, p⟩ hu hp
  exact solve_unique a B E hE ha (J x) hu hp

set_option maxHeartbeats 3000000 in
private theorem exists_periodicWeakTractionInverse_of_lift
    (A : PeriodicAveraging hc) {η : ℝ} (hη : 0 < η) (hK : PeriodicKorn A)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v))
    (E : FixedDatum A →L[ℝ] fixedVelocity A) (hE : Function.RightInverse E (fixedConstraint A)) :
    ∃ S : (invariantLoad A × FixedDatum A) →L[ℝ] (fixedVelocity A × FixedDatum A),
      ∀ x, IsPeriodicWeakTraction A η x.1 x.2 (S x) ∧
        ∀ w, IsPeriodicWeakTraction A η x.1 x.2 w → w = S x := by
  let : CompleteSpace (fixedVelocity A) := (isClosed_fixedVelocity A).completeSpace_coe
  let : CompleteSpace (fixedPressure A) := (isClosed_fixedPressure A).completeSpace_coe
  let V := ↥(fixedVelocity A)
  let Q := FixedDatum A
  let X := ↥(invariantLoad A) × Q
  let a : V →L[ℝ] V →L[ℝ] ℝ := fixedViscousForm A η
  let B : V →L[ℝ] Q := fixedConstraint A
  let J : X →L[ℝ] ((V →L[ℝ] ℝ) × Q) := restrictedData A
  have hCoercive : CoerciveOnKernel (V := V) (Q := Q) a B := coerciveOfKorn A hη hK
  let hSolve := @exists_precomposedSolve V Q X inferInstance
    (fixedVelocityInnerProductSpace A) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance a B E hE hCoercive J
  refine Exists.elim hSolve (fun S hS ↦ ⟨S, ?_⟩)
  intro x
  obtain ⟨⟨hB, hW⟩, hUnique⟩ := hS x
  have hFixed : FixedTestEquation A η x.1 (S x) := hW
  refine ⟨⟨hB, weak_eq_on_all_tests A η x.1 (S x) hSym hFixed⟩, ?_⟩
  intro w hw
  exact hUnique w hw.1 (fixed_tests_of_weak A η x.1 hw)

set_option maxHeartbeats 1100000 in
/-- The fixed-tube bounded weak inverse from Korn coercivity and
orthogonal averaging. -/
theorem exists_periodicWeakTractionInverse (A : PeriodicAveraging hc) {η : ℝ} (hη : 0 < η)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) (hK : PeriodicKorn A)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v)) :
    ∃ S : (invariantLoad A × FixedDatum A) →L[ℝ] (fixedVelocity A × FixedDatum A),
      ∀ x, IsPeriodicWeakTraction A η x.1 x.2 (S x) ∧
        ∀ w, IsPeriodicWeakTraction A η x.1 x.2 w → w = S x := by
  exact Exists.elim (@exists_fixedConstraintRightInverse L ‹Fact (0 < L)› h hc A hp h₂)
    (fun E hE ↦ exists_periodicWeakTractionInverse_of_lift A hη hK hSym E hE)

/-- The unit axial test fixes the multiplier. -/
theorem periodicWeakTraction_axialMultiplier (A : PeriodicAveraging hc) (η : ℝ)
    (hp : ∀ z, 0 < h z) (F : periodicH1Graph hc →L[ℝ] ℝ) {d : FixedDatum A}
    {w : fixedVelocity A × FixedDatum A} (hw : IsPeriodicWeakTraction A η F d w) :
    w.2.snd = -F (periodicAxialTranslation hc) / (volume.restrict (tube h)).real Set.univ := by
  let e := periodicAxialTranslation hc
  let D := (periodicDivergence h).comp (periodicH1Graph hc).subtypeL
  have hD : D e = 0 := by
    change (gradientTrace.compLpL 2 (volume.restrict (tube h)))
      ((e : periodicH1Graph hc) : PeriodicSobolevJet h).snd = 0
    rw [periodicAxialTranslation_snd, map_zero]
  have hM : periodicAxialIntegral hc e ≠ 0 := by
    rw [periodicAxialIntegral_periodicAxialTranslation]
    let : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) :=
      isFiniteMeasure_restrict_periodicTube hc
    exact (periodicTubeVolume_pos hc hp).ne'
  rw [← periodicAxialIntegral_periodicAxialTranslation hc]
  exact axialMultiplier_eq (periodicViscousForm hc η) D (periodicAxialIntegral hc) F
    (w.1 : periodicH1Graph hc) e (w.2.fst : PeriodicSourceLp h) w.2.snd
    (periodicViscousForm_axialTranslation_right hc η w.1) hD hM hw.2

set_option maxHeartbeats 650000 in
/-- On the zero-axial divergence lift, the pressure pairing represents
the weak residual. -/
theorem periodicWeakTraction_pressureResidual (A : PeriodicAveraging hc) (η : ℝ)
    (F : periodicH1Graph hc →L[ℝ] ℝ)
    (E : FixedDatum A →L[ℝ] fixedVelocity A) (hE : Function.RightInverse E (fixedConstraint A))
    {d : FixedDatum A} {w : fixedVelocity A × FixedDatum A}
    (hw : IsPeriodicWeakTraction A η F d w) (q : fixedPressure A) :
    let v := (E (WithLp.toLp 2 (q, 0)) : periodicH1Graph hc)
    ⟪(w.2.fst : PeriodicSourceLp h), (q : PeriodicSourceLp h)⟫_ℝ =
      periodicViscousForm hc η (w.1 : periodicH1Graph hc) v - F v := by
  let v := E (WithLp.toLp 2 (q, 0))
  have hv : fixedConstraint A v = WithLp.toLp 2 (q, 0) := hE _
  have hq : periodicDivergence h (v : periodicH1Graph hc) = (q : PeriodicSourceLp h) :=
    (fixedConstraint_fst A v).symm.trans
      (congrArg (fun y : FixedDatum A ↦ (y.fst : PeriodicSourceLp h)) hv)
  have hm : periodicAxialIntegral hc (v : periodicH1Graph hc) = 0 :=
    (fixedConstraint_snd A v).symm.trans (congrArg WithLp.snd hv)
  have hW := hw.2 (v : periodicH1Graph hc)
  rw [hq, hm, mul_zero, sub_zero] at hW
  change _ = periodicViscousForm hc η (w.1 : periodicH1Graph hc) (v : periodicH1Graph hc) -
    F (v : periodicH1Graph hc)
  linarith only [hW]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction
