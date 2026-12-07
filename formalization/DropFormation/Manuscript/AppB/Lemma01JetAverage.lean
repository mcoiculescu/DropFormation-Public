import DropFormation.Definitions.ClosedPatchHolder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Probability averages of the closed Hölder jets in Lemma B.1

Integrating the extensions coefficient by coefficient preserves their common
supremum and Hölder bounds. On the open patch, differentiation under the
parameter integral identifies each coefficient as the appropriate derivative.
-/

namespace DropFormation.Manuscript.AppB.Lemma01JetAverage

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace P]
  [TopologicalSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P]
  {μ : Measure P} [IsProbabilityMeasure μ] {U : Set E} {k : ℕ} {f : P → E → F}

/-- The spatial field obtained by averaging with respect to a parameter. -/
def fieldAverage (μ : Measure P) (f : P → E → F) (x : E) : F :=
  ∫ θ, f θ x ∂μ

/-- The coefficient of the averaged jet at a given spatial order. -/
def jetAverage (μ : Measure P) (J : ∀ θ, ClosedPatchJets U (f θ) k) (j : ℕ) (x : E) :
    SpatialJet E F j :=
  ∫ θ, (J θ).jet j x ∂μ

variable (J : ∀ θ, ClosedPatchJets U (f θ) k)
  (hJ : ∀ j ≤ k, ContinuousOn (fun p : E × P => (J p.2).jet j p.1)
    (closure U ×ˢ (univ : Set P)))
  {M : ℕ → ℝ} (hM : ∀ θ j, j ≤ k → ∀ x ∈ closure U, ‖(J θ).jet j x‖ ≤ M j)

include hJ in
theorem stronglyMeasurable_closedJet_uncurry [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {j : ℕ} (hj : j ≤ k) :
    StronglyMeasurable (fun p : ↥(closure U) × P => (J p.2).jet j p.1) := by
  let lift (p : ↥(closure U) × P) : E × P := (p.1, p.2)
  have hlift : Continuous lift := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hCont := (hJ j hj).comp' (s := (univ : Set (↥(closure U) × P))) hlift.continuousOn
    (fun p _ => show lift p ∈ closure U ×ˢ (univ : Set P) from ⟨p.1.property, mem_univ p.2⟩)
  exact (continuousOn_univ.mp hCont).stronglyMeasurable

include hJ in
omit [MeasurableSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P] in
theorem continuous_jet_parameter {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ closure U) :
    Continuous (fun θ => (J θ).jet j x) := by
  let lift (θ : P) : E × P := (x, θ)
  have hlift : Continuous lift := continuous_const.prodMk continuous_id
  have hCont := (hJ j hj).comp' (s := (univ : Set P)) hlift.continuousOn
    (fun θ _ => show lift θ ∈ closure U ×ˢ (univ : Set P) from ⟨hx, mem_univ θ⟩)
  exact continuousOn_univ.mp hCont

include hJ hM in
theorem integrable_jet_parameter {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ closure U) :
    Integrable (fun θ => (J θ).jet j x) μ :=
  (integrable_const (M j)).mono' (continuous_jet_parameter J hJ hj hx).aestronglyMeasurable
    (.of_forall fun θ => hM θ j hj x hx)

include hJ hM in
theorem continuousOn_jetAverage {j : ℕ} (hj : j ≤ k) :
    ContinuousOn (jetAverage μ J j) (closure U) := by
  change ContinuousOn (fun x => ∫ θ, (J θ).jet j x ∂μ) (closure U)
  apply continuousOn_of_dominated (bound := fun _ : P => M j)
  · exact fun x hx => (continuous_jet_parameter J hJ hj hx).aestronglyMeasurable
  · exact fun x hx => .of_forall fun θ => hM θ j hj x hx
  · exact integrable_const (M j)
  · exact .of_forall fun θ => (J θ).continuous j hj

def curryJet (j : ℕ) : SpatialJet E F (j + 1) ≃ₗᵢ[ℝ] (E →L[ℝ] SpatialJet E F j) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F

omit [MeasurableSpace P] [TopologicalSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P] in
private theorem hasFDerivAt_closedJet {j : ℕ} (hj : j < k) (θ : P) {x : E} (hx : x ∈ U) :
    HasFDerivAt ((J θ).jet j) (curryJet (E := E) (F := F) j ((J θ).jet (j + 1) x)) x := by
  have hU := (J θ).isOpen
  have hDiff := (J θ).contDiffOn.differentiableOn_iteratedFDerivWithin (m := j)
    (by exact_mod_cast hj) hU.uniqueDiffOn x hx
  have hDeriv := hDiff.hasFDerivWithinAt
  rw [fderivWithin_iteratedFDerivWithin, Function.comp_apply,
    ← (J θ).agree (j + 1) (Nat.succ_le_of_lt hj) hx] at hDeriv
  exact (hDeriv.congr' ((J θ).agree j hj.le) hx).hasFDerivAt (hU.mem_nhds hx)

include hJ hM in
set_option maxHeartbeats 600000 in
/-- The derivative of each averaged jet comes from the next averaged jet. -/
theorem hasFDerivAt_jetAverage (hU : IsOpen U) {j : ℕ} (hj : j < k) {x : E} (hx : x ∈ U) :
    HasFDerivAt (jetAverage μ J j) (curryJet (E := E) (F := F) j (jetAverage μ J (j + 1) x)) x := by
  have hNext : j + 1 ≤ k := Nat.succ_le_of_lt hj
  have hx' : x ∈ closure U := subset_closure hx
  let C := curryJet (E := E) (F := F) j
  let a (y : E) (θ : P) := (J θ).jet j y
  let da (y : E) (θ : P) := C ((J θ).jet (j + 1) y)
  have hMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (a y) μ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (continuous_jet_parameter J hJ hj.le (subset_closure hy)).aestronglyMeasurable
  have hDMeas : AEStronglyMeasurable (da x) μ :=
    C.continuous.comp_aestronglyMeasurable (continuous_jet_parameter J hJ hNext hx').aestronglyMeasurable
  have hDeriv : HasFDerivAt (jetAverage μ J j) (∫ θ, da x θ ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := a) (F' := da) (bound := fun _ => M (j + 1)) (hU.mem_nhds hx)
      hMeas
      (integrable_jet_parameter (μ := μ) J hJ hM hj.le hx')
      hDMeas
      (.of_forall fun θ y hy => (C.norm_map _).trans_le (hM θ (j + 1) hNext y (subset_closure hy)))
      (integrable_const (M (j + 1)))
      (.of_forall fun θ y hy => hasFDerivAt_closedJet J hj θ hy)
  have hInt : (∫ θ, da x θ ∂μ) = C (jetAverage μ J (j + 1) x) :=
    ContinuousLinearEquiv.integral_comp_comm
      { toFun := C
        map_add' := fun a b => map_add C a b
        map_smul' := fun r a => map_smul C r a
        invFun := C.symm
        left_inv := C.symm_apply_apply
        right_inv := C.apply_symm_apply
        continuous_toFun := C.continuous
        continuous_invFun := C.symm.continuous }
      (fun θ : P => (J θ).jet (j + 1) x)
  exact hInt ▸ hDeriv

include hJ hM in
theorem jetAverage_agree (hU : IsOpen U) {j : ℕ} (hj : j ≤ k) :
    EqOn (jetAverage μ J j) (iteratedFDerivWithin ℝ j (fieldAverage μ f) U) U := by
  induction j with
  | zero =>
    intro x hx
    let C := (continuousMultilinearCurryFin0 ℝ E F).symm
    change (∫ θ, (J θ).jet 0 x ∂μ) = C (∫ θ, f θ x ∂μ)
    calc
      _ = ∫ θ, C (f θ x) ∂μ :=
        integral_congr_ae (.of_forall fun θ => (J θ).agree 0 (Nat.zero_le k) hx)
      _ = _ := C.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (fun θ : P => f θ x)
  | succ j ih =>
    intro x hx
    have hj' : j < k := Nat.lt_of_succ_le hj
    have hDeriv := (hasFDerivAt_jetAverage (μ := μ) J hJ hM hU hj' hx).hasFDerivWithinAt (s := U)
    have hEq := (hDeriv.congr' (ih hj'.le).symm hx).fderivWithin (hU.uniqueDiffWithinAt hx)
    rw [fderivWithin_iteratedFDerivWithin, Function.comp_apply] at hEq
    exact (curryJet (E := E) (F := F) j).injective hEq.symm

/-- The derivatives of the average extend continuously to the closed patch. -/
def closedPatchJetsAverage (hU : IsOpen U) : ClosedPatchJets U (fieldAverage μ f) k where
  isOpen := hU
  contDiffOn := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    constructor
    · intro j hj
      exact ((continuousOn_jetAverage (μ := μ) J hJ hM hj).mono subset_closure).congr
        (jetAverage_agree (μ := μ) J hJ hM hU hj).symm
    · intro j hj x hx
      exact ((hasFDerivAt_jetAverage (μ := μ) J hJ hM hU hj hx).hasFDerivWithinAt.congr'
        (jetAverage_agree (μ := μ) J hJ hM hU hj.le).symm hx).differentiableWithinAt
  jet := jetAverage μ J
  agree := fun _ hj => jetAverage_agree J hJ hM hU hj
  continuous := fun _ hj => continuousOn_jetAverage J hJ hM hj

theorem holderBound_closedPatchJetsAverage (hU : IsOpen U) {β H : ℝ}
    (hM0 : ∀ j ≤ k, 0 ≤ M j) (hH0 : 0 ≤ H)
    (hInc : ∀ θ x, x ∈ closure U → ∀ y, y ∈ closure U → x ≠ y →
      ‖(J θ).jet k x - (J θ).jet k y‖ ≤ H * dist x y ^ β) :
    (closedPatchJetsAverage (μ := μ) J hJ hM hU).HolderBound β M H := by
  refine ⟨hM0, hH0, ?_, ?_⟩
  · intro j hj x hx
    change ‖∫ θ, (J θ).jet j x ∂μ‖ ≤ M j
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun θ => hM θ j hj x hx))
  · intro x hx y hy hxy
    have hX := integrable_jet_parameter (μ := μ) J hJ hM (le_refl k) hx
    have hY := integrable_jet_parameter (μ := μ) J hJ hM (le_refl k) hy
    change ‖(∫ θ, (J θ).jet k x ∂μ) - (∫ θ, (J θ).jet k y ∂μ)‖ ≤ H * dist x y ^ β
    rw [← integral_sub hX hY]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun θ => hInc θ x hx y hy hxy))

end

end DropFormation.Manuscript.AppB.Lemma01JetAverage
