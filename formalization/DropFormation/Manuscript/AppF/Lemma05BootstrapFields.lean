import DropFormation.Manuscript.AppF.Lemma05BootstrapClock
import DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
import DropFormation.Manuscript.AppF.Lemma05BootstrapModulation
import DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
import DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
import DropFormation.Manuscript.AppF.Lemma05MeanVelocityJets
import DropFormation.Manuscript.AppF.Lemma05StressTime
import DropFormation.Manuscript.S08.BootstrapContinuationAssembly

/-!
# The literal bootstrap fields from the positive evolution

The physical tension and closure fields remain available alongside the
continuation record. The scalar modulation recorded for its integral is
expressed in the logarithmic clock. The period metric is that of the
fixed volume-label circle.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapFields

open Function Set Filter
open scoped ContDiff Topology
open DropFormation.Manuscript.S02.Prop01
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open DropFormation.Manuscript.AppC.Prop01GraphChange (radialMap)
open DropFormation.Manuscript.AppF.Lemma05LabelJets
open DropFormation.Manuscript.AppF.Lemma05BootstrapClock
open DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
open DropFormation.Manuscript.AppF.Lemma05BootstrapModulation
open DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
open DropFormation.Manuscript.S08.BootstrapContinuation (lifespan)
open DropFormation.Manuscript.S08.BootstrapContinuationAssembly (Bounds Fields Parameters pairExcess)
open DropFormation.Manuscript.S08.BootstrapContinuationNeck (neckResidual)
open DropFormation.Manuscript.S08.BootstrapContinuationPeriod (jetResidual continuousOn_jetResidual)
open DropFormation.Manuscript.S08.BootstrapContinuationScalar (scalarResidual)
open DropFormation.Manuscript.S08.TerminalMass (logarithmicTime)

/-- The exact fixed-cylinder consequences of the level-seven positive
graph evolution needed in F.5. -/
structure FixedCylinderData {L : ℝ} (D : Set ℝ) (h : ℝ → AddCircle L → ℝ)
    (u : ℝ → Velocity L) (π : ℝ → Pressure L) : Prop where
  positive : ∀ t ∈ D, ∀ z, 0 < h t z
  stokes : ∀ t ∈ D, ClassicalStokes 1 1 (h t) (u t) (π t)
  heightJets : JointSpatialJets 10 (fun (t : D) => liftCircle L (h t))
  velocityJets : JointSpatialJets 9 (fun (p : D × Icc (0 : ℝ) 1) z =>
    liftField L (u p.1) (radialMap (liftCircle L (h p.1)) (meridianPoint p.2 z)) 2)
  pressureAtSection : ContinuousOn (fun q : D × Transverse =>
    liftField L (π q.1) (radialMap (liftCircle L (h q.1)) (sectionPoint q.2 0)))
    (univ ×ˢ Metric.closedBall (0 : Transverse) 1)
  gradientAtSection : ContinuousOn (fun q : D × Transverse =>
    fderivWithin ℝ (liftField L (u q.1) ∘ radialMap (liftCircle L (h q.1)))
      (liftedClosedTube (fun _ : AddCircle L => 1)) (sectionPoint q.2 0))
    (univ ×ˢ Metric.closedBall (0 : Transverse) 1)

theorem physicalLabelJets {L : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 D t₀ h u π A Z) (hFixed : FixedCylinderData D h u π) :
    Continuous (fun t : D => tension 1 1 h u π t) ∧
      JointSpatialJets 11 (fun (t : D) s => Z s t) ∧
      JointSpatialJets 10 (fun (t : D) => labelHeight h Z t) ∧
      JointSpatialJets 8 (fun (t : D) => labelError 1 1 h u π Z t) ∧
      JointSpatialJets 8 (fun (t : D) => labelRemainder h u π Z t) := by
  have hRadius (t : ℝ) (ht : t ∈ D) : Continuous (h t) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (hFixed.heightJets.slices ⟨t, ht⟩).continuous
  have hDiff (t : ℝ) (ht : t ∈ D) : Differentiable ℝ (liftCircle L (h t)) :=
    (hFixed.heightJets.slices ⟨t, ht⟩).differentiable (by norm_num)
  have hRadius₀ : Continuous (fun t : D => liftCircle L (h t) 0) :=
    hFixed.heightJets.continuous.comp' (continuous_id.prodMk continuous_const)
  have hSlope₀ : Continuous (fun t : D => deriv (liftCircle L (h t)) 0) := by
    simpa only [iteratedDeriv_one, id_eq] using
      (hFixed.heightJets.joint 1 (by decide)).comp' (continuous_id.prodMk continuous_const)
  have hT := Lemma05StressTime.continuous_tension_of_fixedCylinder_data hFixed.positive hRadius hDiff
    hFixed.stokes hRadius₀ hSlope₀ hFixed.pressureAtSection hFixed.gradientAtSection
  have hV := Lemma05MeanVelocityJets.meanVelocity_jets hFixed.positive
    (fun t ht => (hFixed.stokes t ht).axisymmetric) hFixed.velocityJets
  obtain ⟨hZ, hH, _, hE, _, _⟩ :=
    labelEvolution_jets hRed zero_lt_one hFixed.positive hFixed.heightJets hV hT
  exact ⟨hT, hZ, hH, hE, labelRemainder_jets hFixed.heightJets (hZ.of_le (by decide)) hE hT⟩

noncomputable def minimumHeight {L : ℝ} (h : ℝ → AddCircle L → ℝ) (Z : ℝ → ℝ → ℝ)
    (center : ℝ → ℝ) (t : ℝ) : ℝ := labelHeight h Z t (center t)

/-- The fields used by §8 and the additional physical quantities used
for the forcing and Stokes estimates. -/
structure PhysicalFields (S : ℝ) where
  tension : ℝ → ℝ
  error : ℝ → AddCircle S → ℝ
  remainder : ℝ → AddCircle S → ℝ
  centerError : ℝ → ℝ
  M₀ : ℝ → ℝ
  physicalM₁ : ℝ → ℝ
  toFields : Fields (AddCircle S)

/-- The bootstrap fields in the normalization `η = γ = 1`. The time zero
anchor fixes the same volume period throughout the construction. -/
noncomputable def physicalFields {L : ℝ} {endTime : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan endTime) 0 h u π A Z)
    (P : Parameters) (hδ : 2 < P.δ) (a b : ℝ) (center : ℝ → ℝ) :
    PhysicalFields (volumePeriod h 0) :=
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let R := labelRemainder h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let length := curvatureLength P.δ hδ H center m
  let Zneck := rawNeckInverse P.δ H center m a b
  let S := normalizedNeckInverse P.δ H center m length a b
  let M₀ := modulationZero P.δ hδ E m Zneck S
  let M₁ := modulationOne P.δ hδ E m Zneck S
  let Hcircle := circleField H (fun _ ht => labelHeight_periodic hRed ht)
  let Ecircle := circleField E (fun _ ht => labelError_periodic hRed ht)
  let Rcircle := circleField R (fun _ ht => labelRemainder_periodic hRed ht)
  ⟨Tc, Ecircle, Rcircle, (fun t => E t (center t)), M₀, M₁,
    { σ := logarithmicTime m
      p := fun t => (Tc t - E t (center t)) / m t - Similarity.qOfDelta P.δ
      e := fun t s => Ecircle t s / Hcircle t s
      M₁ := modulationInLogTime endTime m M₁
      H := Hcircle
      a := fun t j s => circleField (fun v => labelJet h Z v j)
        (fun _ hv => labelJet_periodic hRed hv j) t s
      left := signedLeft P.δ H center m a
      right := signedRight P.δ H center m b
      Sjet := signedInverseJet P.δ H center m length a b
      Xjet := normalizedHeightJet H center m length }⟩

/-- The fixed-label fields and the two-period constraints are continuous
throughout the positive lifespan. -/
structure PeriodContinuity {S : ℝ} [Fact (0 < S)] (P : Parameters) (C : PhysicalFields S)
    (D : Set ℝ) : Prop where
  tension : ContinuousOn C.tension D
  height : ContinuousOn (fun z : ℝ × AddCircle S => C.toFields.H z.1 z.2) (D ×ˢ univ)
  heightPositive : ∀ t ∈ D, ∀ s, 0 < C.toFields.H t s
  error : ContinuousOn (fun z : ℝ × AddCircle S => C.error z.1 z.2) (D ×ˢ univ)
  remainder : ContinuousOn (fun z : ℝ × AddCircle S => C.remainder z.1 z.2) (D ×ˢ univ)
  relativeError : ContinuousOn (fun z : ℝ × AddCircle S => C.toFields.e z.1 z.2) (D ×ˢ univ)
  jets : ∀ j ∈ Icc (1 : ℕ) 4,
    ContinuousOn (fun z : ℝ × AddCircle S => C.toFields.a z.1 j z.2) (D ×ˢ univ)
  pair : ContinuousOn (fun z : ℝ × (AddCircle S × AddCircle S) => pairExcess P C.toFields z.1 z.2)
    (D ×ˢ univ)

theorem periodContinuity_physicalFields {L : ℝ} {endTime : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    [Fact (0 < volumePeriod h 0)]
    (hRed : VolumeLabelReduction 1 1 (lifespan endTime) 0 h u π A Z)
    (hFixed : FixedCylinderData (lifespan endTime) h u π) {P : Parameters}
    (hε : 0 < P.ε) (hδ : 2 < P.δ) (a b : ℝ) (center : ℝ → ℝ) :
    PeriodContinuity P (physicalFields hRed P hδ a b center) (lifespan endTime) := by
  let D := lifespan endTime
  let C := physicalFields hRed P hδ a b center
  obtain ⟨hT, hZ, hH, hE, hR⟩ := physicalLabelJets hRed hFixed
  have hHp (t : ℝ) (ht : t ∈ D) (s : ℝ) : 0 < labelHeight h Z t s :=
    hFixed.positive t ht (Z s t : AddCircle L)
  have hHC : ContinuousOn (fun z : ℝ × AddCircle (volumePeriod h 0) => C.toFields.H z.1 z.2)
      (D ×ˢ univ) :=
    continuousOn_circleField (fun _ ht => labelHeight_periodic hRed ht) hH.continuous
  have hEC : ContinuousOn (fun z : ℝ × AddCircle (volumePeriod h 0) => C.error z.1 z.2)
      (D ×ˢ univ) :=
    continuousOn_circleField (fun _ ht => labelError_periodic hRed ht) hE.continuous
  have hRC : ContinuousOn (fun z : ℝ × AddCircle (volumePeriod h 0) => C.remainder z.1 z.2)
      (D ×ˢ univ) :=
    continuousOn_circleField (fun _ ht => labelRemainder_periodic hRed ht) hR.continuous
  have hCirclePos (t : ℝ) (ht : t ∈ D) (s : AddCircle (volumePeriod h 0)) : 0 < C.toFields.H t s := by
    induction s using Quotient.inductionOn with
    | _ x =>
      change 0 < circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv)
        t (x : AddCircle (volumePeriod h 0))
      rw [circleField_coe _ _ ht]
      exact hHp t ht x
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr hT, hHC, hCirclePos, hEC, hRC,
    hEC.div hHC (fun z hz => (hCirclePos z.1 hz.1 z.2).ne'), ?_, ?_⟩
  · intro j hj
    have hA := jointSpatialJets_labelJet hFixed.heightJets (hZ.of_le (by decide)) hFixed.positive
      (show j ≤ 9 from hj.2.trans (by decide))
    exact continuousOn_circleField (fun _ ht => labelJet_periodic hRed ht j) hA.continuous
  · have hA₄ := jointSpatialJets_labelJet hFixed.heightJets (hZ.of_le (by decide)) hFixed.positive
      (show 4 ≤ 9 by decide)
    have hPair := continuousOn_circlePairQuotient (κ := (9 / 2 : ℝ))
      (q := 4 * (3 - P.δ) - P.δ / 2) (α := (1 / 2 : ℝ)) hε (by norm_num) (by norm_num)
      (fun _ ht => labelHeight_periodic hRed ht) (fun _ ht => labelJet_periodic hRed ht 4)
      hH.continuous hHp hA₄
    exact hPair.sub continuousOn_const

/-- A minimizing label can be chosen on the same fundamental lift at all
positive times, including slices at which it is not unique. -/
theorem exists_minimizingLabel_on_lift {L : ℝ} {D : Set ℝ} {t₀ origin : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    [Fact (0 < volumePeriod h t₀)] (hRed : VolumeLabelReduction 1 1 D t₀ h u π A Z)
    (hH : JointSpatialJets 10 (fun (t : D) => labelHeight h Z t)) :
    ∃ center : ℝ → ℝ, ∀ t ∈ D,
      center t ∈ Icc origin (origin + volumePeriod h t₀) ∧
      ∀ s, labelHeight h Z t (center t) ≤ labelHeight h Z t s := by
  classical
  let K := Icc origin (origin + volumePeriod h t₀)
  have hK : origin ∈ K := ⟨le_rfl, le_add_of_nonneg_right (Fact.out : 0 < volumePeriod h t₀).le⟩
  have hMin (t : ℝ) (ht : t ∈ D) : ∃ x ∈ K, IsMinOn (labelHeight h Z t) K x :=
    isCompact_Icc.exists_isMinOn ⟨origin, hK⟩ (hH.slices ⟨t, ht⟩).continuous.continuousOn
  let center (t : ℝ) := if ht : t ∈ D then (hMin t ht).choose else origin
  refine ⟨center, fun t ht => ?_⟩
  have hCenter : center t ∈ K ∧ IsMinOn (labelHeight h Z t) K (center t) := by
    simpa only [center, dite_eq_left ht] using (hMin t ht).choose_spec
  refine ⟨hCenter.1, fun s => ?_⟩
  let x := AddCircle.equivIco (volumePeriod h t₀) origin (s : AddCircle (volumePeriod h t₀))
  have hX : (x : ℝ) ∈ K := Ico_subset_Icc_self x.2
  have hEq : labelHeight h Z t (x : ℝ) = labelHeight h Z t s := by
    have hCircle : (x : AddCircle (volumePeriod h t₀)) = (s : AddCircle (volumePeriod h t₀)) :=
      AddCircle.coe_equivIco
    have e := congrArg (circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t)
      hCircle
    simpa only [circleField_coe _ _ ht] using e
  exact (hCenter.2 hX).trans_eq hEq

theorem continuousOn_minimumHeight {L : ℝ} {endTime : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    [Fact (0 < volumePeriod h 0)]
    (hRed : VolumeLabelReduction 1 1 (lifespan endTime) 0 h u π A Z) {P : Parameters}
    (hδ : 2 < P.δ) (a b : ℝ) {center : ℝ → ℝ}
    (hC : PeriodContinuity P (physicalFields hRed P hδ a b center) (lifespan endTime))
    (hMin : ∀ t ∈ lifespan endTime, ∀ s, minimumHeight h Z center t ≤ labelHeight h Z t s) :
    ContinuousOn (minimumHeight h Z center) (lifespan endTime) := by
  let D := lifespan endTime
  let F := (physicalFields hRed P hδ a b center).toFields.H
  have hF : Continuous (fun z : D × AddCircle (volumePeriod h 0) => F z.1 z.2) :=
    hC.height.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.2, mem_univ _⟩)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_compactMinimum (F := fun (t : D) s => F t.1 s) hF
  intro t
  refine ⟨(center t : AddCircle (volumePeriod h 0)), ?_, ?_⟩
  · exact circleField_coe (labelHeight h Z) (fun _ ht => labelHeight_periodic hRed ht) t.2 (center t)
  · intro s
    induction s using Quotient.inductionOn with
    | _ x =>
      change minimumHeight h Z center t ≤
        circleField (labelHeight h Z) (fun _ ht => labelHeight_periodic hRed ht) t
          (x : AddCircle (volumePeriod h 0))
      rw [circleField_coe _ _ t.2]
      exact hMin t t.2 x

/-- The minimum and fixed neck conditions on a regular time set. The
chosen fundamental lift contains the full closed neck. -/
structure RegularNeckOn (D : Set ℝ) (H : ℝ → ℝ → ℝ) (center : ℝ → ℝ)
    (origin period a b : ℝ) : Prop where
  centerInterior : ∀ t ∈ D, center t ∈ Ioo a b
  strictMinimum : ∀ t ∈ D, ∀ s ∈ Icc origin (origin + period),
    s ≠ center t → H t (center t) < H t s
  curvaturePositive : ∀ t ∈ D, 0 < deriv (deriv (H t)) (center t)
  noncritical : ∀ t ∈ D, ∀ s ∈ Icc a b, s ≠ center t → deriv (H t) s ≠ 0

private theorem jointSpatialJets_timeSubset {n : ℕ} {D U : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : JointSpatialJets n (fun (t : D) => F t)) (hUD : U ⊆ D) :
    JointSpatialJets n (fun (t : U) => F t) := by
  let lift (t : U) : D := ⟨t, hUD t.2⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  exact ⟨fun t => hF.slices (lift t), fun j hj => (hF.joint j hj).comp
    ((hLift.comp continuous_fst).prodMk continuous_snd)⟩

theorem physicalNeckGeometry_on {D : Set ℝ} {H : ℝ → ℝ → ℝ} {center : ℝ → ℝ}
    {δ origin period a b : ℝ} (hδ : 2 < δ) (hNeckInLift : Icc a b ⊆ Icc origin (origin + period))
    (hH : JointSpatialJets 10 (fun (t : D) => H t)) (hPos : ∀ t ∈ D, ∀ s, 0 < H t s)
    (hMin : ∀ t ∈ D, ∀ s, H t (center t) ≤ H t s)
    (hReg : RegularNeckOn D H center origin period a b) :
    let m (t : ℝ) := H t (center t)
    PhysicalNeckGeometry D a b H center m (curvatureLength δ hδ H center m) := by
  let K := Icc origin (origin + period)
  let m (t : ℝ) := H t (center t)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let c (t : D) : K := ⟨center t, hNeckInLift (Ioo_subset_Icc_self (hReg.centerInterior t t.2))⟩
  have hK : Continuous (fun q : D × K => H q.1 q.2) :=
    hH.continuous.comp' (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hCk : Continuous c := continuous_unique_minimizer (F := fun (t : D) (s : K) => H t.1 s.1) hK
    (fun t s => hMin t t.2 s)
    (fun t s hs => hReg.strictMinimum t t.2 s s.2 (fun e => hs (Subtype.ext e)))
  have hC : Continuous (fun t : D => center t) := continuous_subtype_val.comp hCk
  have hm : Continuous (fun t : D => m t) := hH.continuous.comp' (continuous_id.prodMk hC)
  have hmp (t : ℝ) (ht : t ∈ D) : 0 < m t := hPos t ht (center t)
  have hCurv : ∀ t ∈ D, 0 < Lemma05Minimizer.labelCurvature H t (center t) := hReg.curvaturePositive
  obtain ⟨hℓ, hℓp⟩ := continuous_positive_curvatureLength hδ (hH.of_le (by decide)) hC hm hmp hCurv
  refine ⟨hH.of_le (by decide), continuousOn_iff_continuous_domRestrict.mpr hC,
    continuousOn_iff_continuous_domRestrict.mpr hℓ, hReg.centerInterior, fun _ _ => rfl,
    hmp, hℓp, hMin, fun t ht s hs hne => hReg.strictMinimum t ht s (hNeckInLift hs) hne,
    ?_, hReg.curvaturePositive, hReg.noncritical⟩
  intro t ht
  have hLocal : IsLocalMin (H t) (center t) := Eventually.of_forall (hMin t ht)
  exact hLocal.deriv_eq_zero

/-- The four exact continuity families consumed by the §8 assembly. -/
structure PrefixContinuity {S : ℝ} [Fact (0 < S)] (P : Parameters) (C : PhysicalFields S)
    (D : Set ℝ) : Prop where
  centerError : ContinuousOn C.centerError D
  relativeTension : ContinuousOn C.toFields.p D
  modulationZero : ContinuousOn C.M₀ D
  modulationOne : ContinuousOn C.physicalM₁ D
  scalar : ContinuousOn (fun z : ℝ × AddCircle S =>
    scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
      C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ z.1 z.2) (D ×ˢ univ)
  neck : ContinuousOn (fun z : ℝ × ℝ => neckResidual C.toFields.left C.toFields.right
    (C.toFields.Sjet 1) C.toFields.Sjet C.toFields.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2)
    (D ×ˢ Icc 0 1)
  jet : ContinuousOn (fun z : ℝ × (Fin 4 × AddCircle S) =>
    jetResidual C.toFields.a P.B P.ε z.1 z.2) (D ×ˢ univ)
  pair : ContinuousOn (fun z : ℝ × (AddCircle S × AddCircle S) => pairExcess P C.toFields z.1 z.2)
    (D ×ˢ univ)

theorem prefixContinuity_physicalFields {L : ℝ} {endTime : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    [Fact (0 < volumePeriod h 0)]
    (hRed : VolumeLabelReduction 1 1 (lifespan endTime) 0 h u π A Z)
    (hFixed : FixedCylinderData (lifespan endTime) h u π) {P : Parameters} (hδ : 2 < P.δ)
    {origin a b bTime : ℝ} (hab : a < b) (hbTime : bTime ∈ lifespan endTime) {center : ℝ → ℝ}
    (hNeckInLift : Icc a b ⊆ Icc origin (origin + volumePeriod h 0))
    (hMin : ∀ t ∈ lifespan endTime, ∀ s, minimumHeight h Z center t ≤ labelHeight h Z t s)
    (hPeriod : PeriodContinuity P (physicalFields hRed P hδ a b center) (lifespan endTime))
    (hReg : RegularNeckOn (Icc 0 bTime) (labelHeight h Z) center origin (volumePeriod h 0) a b)
    (hCover : ∀ t ∈ Icc 0 bTime,
      (physicalFields hRed P hδ a b center).toFields.left t ≤ -P.cutoff ∧ -P.cutoff ≤ P.cutoff ∧
        P.cutoff ≤ (physicalFields hRed P hδ a b center).toFields.right t)
    (hRadius : 0 ≤ P.radius) :
    PrefixContinuity P (physicalFields hRed P hδ a b center) (Icc 0 bTime) := by
  let D := lifespan endTime
  let U := Icc (0 : ℝ) bTime
  let C := physicalFields hRed P hδ a b center
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength P.δ hδ H center m
  have hUD : U ⊆ D := fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt hbTime.2⟩
  have hHpos (t : ℝ) (ht : t ∈ D) (s : ℝ) : 0 < H t s :=
    hFixed.positive t ht (Z s t : AddCircle L)
  have hm : ContinuousOn m D := continuousOn_minimumHeight hRed hδ a b hPeriod hMin
  have hmPos (t : ℝ) (ht : t ∈ D) : 0 < m t := hHpos t ht (center t)
  obtain ⟨_, _, hH, hE, _⟩ := physicalLabelJets hRed hFixed
  have hH_U := jointSpatialJets_timeSubset hH hUD
  have hE_U := jointSpatialJets_timeSubset hE hUD
  have hGeometry : PhysicalNeckGeometry U a b H center m ℓ :=
    physicalNeckGeometry_on hδ hNeckInLift hH_U (fun t ht => hHpos t (hUD ht))
      (fun t ht => hMin t (hUD ht)) hReg
  have hNeck := continuous_physicalNeckJets isCompact_Icc hδ hab hGeometry
  have hMod := continuousOn_modulation_of_neck hδ hGeometry hNeck
    (hE_U.of_le (by decide)) (hm.mono hUD)
  have hCenter : ContinuousOn C.centerError U ∧ ContinuousOn C.toFields.p U := by
    obtain ⟨hEc, hP⟩ := Lemma05ModulationTime.continuous_centerError_tensionQuotient
      (E := fun t : U => E t) (qInfinity := Similarity.qOfDelta P.δ) hE_U.continuous
        hGeometry.centerContinuous.domRestrict
        (hPeriod.tension.mono hUD).domRestrict (hm.mono hUD).domRestrict
        (fun t : U => hmPos t (hUD t.2))
    exact ⟨continuousOn_iff_continuous_domRestrict.mpr hEc,
      continuousOn_iff_continuous_domRestrict.mpr hP⟩
  have hHat : ContinuousOn C.toFields.Λhat U :=
    S08.BootstrapContinuationAssembly.continuousOn_Λhat hNeck.leftContinuous hNeck.rightContinuous
  obtain ⟨hσ, _, hImage⟩ := clock_on_prefix hbTime.1 (hm.mono hUD) (fun t ht => hmPos t (hUD ht))
  have hσRange : MapsTo C.toFields.σ U (Icc 0 (C.toFields.σ bTime)) := by
    intro t ht
    change logarithmicTime m t ∈ Icc 0 (logarithmicTime m bTime)
    rw [← hImage]
    exact mem_image_of_mem _ ht
  have hMax : 0 ≤ C.toFields.σ bTime := (hσRange ⟨hbTime.1, le_rfl⟩).1
  obtain ⟨hInverse, hInverseRange⟩ := inverseMinimumClock_on_prefix hbTime hm hmPos
  have hLogM : ContinuousOn C.toFields.M₁ (Icc 0 (C.toFields.σ bTime)) :=
    hMod.2.comp hInverse hInverseRange
  refine ⟨hCenter.1, hCenter.2, hMod.1, hMod.2, ?_, hNeck.continuousOn_neckResidual hCover hRadius, ?_,
    hPeriod.pair.mono (prod_mono_left hUD)⟩
  · exact continuousOn_scalarResidual_reached P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
      hMax hσ hσRange hCenter.2 (hPeriod.relativeError.mono (prod_mono_left hUD)) hHat hLogM
  · simpa only [univ_prod_univ] using
      (continuousOn_jetResidual (B := P.B) (ε := P.ε)
        (fun j hj => (hPeriod.jets j hj).mono (prod_mono_left hUD)))

/-- A closed prefix with a right time collar gives the four pointwise
within-lifespan hypotheses in the first-exit argument. -/
theorem PrefixContinuity.within_lifespan {S : ℝ} [Fact (0 < S)] {P : Parameters}
    {C : PhysicalFields S} {T : WithTop ℝ} {b t : ℝ}
    (hC : PrefixContinuity P C (Icc 0 b)) (ht : t ∈ lifespan T) (hlt : t < b) :
    (∀ s : AddCircle S, ContinuousWithinAt (fun z : ℝ × AddCircle S =>
      scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
        C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ z.1 z.2)
      (lifespan T ×ˢ univ) (t, s)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ContinuousWithinAt (fun z : ℝ × ℝ =>
      neckResidual C.toFields.left C.toFields.right (C.toFields.Sjet 1) C.toFields.Sjet
        C.toFields.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2) (lifespan T ×ˢ Icc 0 1) (t, u)) ∧
    (∀ s : Fin 4 × AddCircle S, ContinuousWithinAt (fun z : ℝ × (Fin 4 × AddCircle S) =>
      jetResidual C.toFields.a P.B P.ε z.1 z.2) (lifespan T ×ˢ univ) (t, s)) ∧
    ∀ s : AddCircle S × AddCircle S, ContinuousWithinAt
      (fun z : ℝ × (AddCircle S × AddCircle S) => pairExcess P C.toFields z.1 z.2)
      (lifespan T ×ˢ univ) (t, s) := by
  have hNear : Icc 0 b ∈ 𝓝[lifespan T] t := by
    have hBefore : Iio b ∈ 𝓝[lifespan T] t := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
    exact mem_of_superset (inter_mem self_mem_nhdsWithin hBefore)
      (fun _ hz => ⟨hz.1.1, hz.2.le⟩)
  have hTime : t ∈ Icc 0 b := ⟨ht.1, hlt.le⟩
  exact ⟨fun s => continuousWithinAt_of_timeNeighborhood hC.scalar hTime (mem_univ s) hNear,
    fun _ hu => continuousWithinAt_of_timeNeighborhood hC.neck hTime hu hNear,
    fun s => continuousWithinAt_of_timeNeighborhood hC.jet hTime (mem_univ s) hNear,
    fun s => continuousWithinAt_of_timeNeighborhood hC.pair hTime (mem_univ s) hNear⟩

private theorem exists_later_in_lifespan {T : WithTop ℝ} {t : ℝ} (ht : t ∈ lifespan T) :
    ∃ b ∈ lifespan T, t < b := by
  cases T using WithTop.recTopCoe
  · exact ⟨t + 1, ⟨ht.1.trans (lt_add_one t).le, WithTop.coe_lt_top _⟩, lt_add_one t⟩
  · rename_i e
    obtain ⟨b, htb, hbe⟩ := exists_between (WithTop.coe_lt_coe.mp ht.2)
    exact ⟨b, ⟨ht.1.trans htb.le, WithTop.coe_lt_coe.mpr hbe⟩, htb⟩

/-- The existing first-exit argument consumes continuity on regular
physical prefixes. Its openness hypothesis provides the right collar. -/
theorem continuation_of_prefixContinuity {S : ℝ} [Fact (0 < S)] {T : WithTop ℝ}
    (P : Parameters) (C : PhysicalFields S) {Regular : ℝ → Prop}
    (hInitial : Regular 0 ∧ Bounds (· < ·) P C.toFields 0)
    (hRecover : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Ico 0 t, Regular u ∧ Bounds (· < ·) P C.toFields u) → Regular t)
    (hRegOpen : ∀ t ∈ lifespan T, Regular t → ∀ᶠ u in 𝓝[lifespan T] t, Regular u)
    (hCover : ∀ t, Regular t → C.toFields.left t ≤ -P.cutoff ∧ -P.cutoff ≤ P.cutoff ∧
      P.cutoff ≤ C.toFields.right t) (hRadius : 0 ≤ P.radius)
    (hPrefix : ∀ b ∈ lifespan T, Regular b → PrefixContinuity P C (Icc 0 b))
    (hImprove : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Icc 0 t, Regular u ∧ Bounds (· ≤ ·) P C.toFields u) → Bounds (· < ·) P C.toFields t) :
    ∀ t ∈ lifespan T, Regular t ∧ Bounds (· < ·) P C.toFields t := by
  have hCollar (t : ℝ) (ht : t ∈ lifespan T) (hReg : Regular t) :
      ∃ b > t, PrefixContinuity P C (Icc 0 b) := by
    obtain ⟨v, hv, htv⟩ := exists_later_in_lifespan ht
    obtain ⟨U, hU, hInside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hRegOpen t ht hReg)
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
    let b := min v (t + r / 2)
    have htb : t < b := lt_min htv (lt_add_of_pos_right _ (half_pos hr))
    have hb : b ∈ lifespan T :=
      ⟨ht.1.trans htb.le, (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans_lt hv.2⟩
    have hbBall : b ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htb.le)]
      have hBound : b ≤ t + r / 2 := min_le_right _ _
      linarith
    exact ⟨b, htb, hPrefix b hb (hInside ⟨hBall hbBall, hb⟩)⟩
  apply S08.BootstrapContinuationAssembly.result P C.toFields hInitial hRecover hRegOpen hCover hRadius
  · intro t ht hReg
    obtain ⟨b, htb, hB⟩ := hCollar t ht hReg
    exact (hB.within_lifespan ht htb).1
  · intro t ht hReg
    obtain ⟨b, htb, hB⟩ := hCollar t ht hReg
    exact (hB.within_lifespan ht htb).2.1
  · intro t ht hReg
    obtain ⟨b, htb, hB⟩ := hCollar t ht hReg
    exact (hB.within_lifespan ht htb).2.2.1
  · intro t ht hReg
    obtain ⟨b, htb, hB⟩ := hCollar t ht hReg
    exact (hB.within_lifespan ht htb).2.2.2
  · exact hImprove

/-- The supremum of a continuous family over a fixed compact parameter set. -/
theorem continuousOn_compact_supremum {X : Type*} [TopologicalSpace X]
    {D : Set ℝ} {K : Set X} {F : ℝ × X → ℝ} (hK : IsCompact K) (hNonempty : K.Nonempty)
    (hF : ContinuousOn F (D ×ˢ K)) :
    ContinuousOn (fun t => sSup (F '' ({t} ×ˢ K))) D := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : Nonempty K := hNonempty.to_subtype
  let f (t : D) (x : K) := F (t, x)
  have hf : Continuous (fun z : D × K => f z.1 z.2) :=
    hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.2, z.2.2⟩)
  have hRange (t : D) : range (f t) = F '' ({(t : ℝ)} ×ˢ K) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(t, x), ⟨rfl, x.2⟩, rfl⟩
    · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      have hs' : s = (t : ℝ) := mem_singleton_iff.mp hs
      subst s
      exact ⟨⟨x, hx⟩, rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun t : D => sSup (F '' ({(t : ℝ)} ×ˢ K)))
  simp_rw [← hRange]
  exact Lemma05Suprema.continuous_sSup_range_of_compact (F := f) hf

/-- Taking the supremum over the fixed neck parametrization preserves continuity. -/
theorem PrefixContinuity.neckSupremum {S : ℝ} [Fact (0 < S)] {P : Parameters}
    {C : PhysicalFields S} {D : Set ℝ} (hC : PrefixContinuity P C D) :
    ContinuousOn (fun t => sSup ((fun z : ℝ × ℝ => neckResidual C.toFields.left C.toFields.right
      (C.toFields.Sjet 1) C.toFields.Sjet C.toFields.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2) ''
      ({t} ×ˢ Icc 0 1))) D :=
  continuousOn_compact_supremum isCompact_Icc ⟨0, le_rfl, zero_le_one⟩ hC.neck

/-- The pair bound takes its supremum on the two copies of the volume circle. -/
theorem PrefixContinuity.pairSupremum {S : ℝ} [Fact (0 < S)] {P : Parameters}
    {C : PhysicalFields S} {D : Set ℝ} (hC : PrefixContinuity P C D) :
    ContinuousOn (fun t => sSup ((fun z : ℝ × (AddCircle S × AddCircle S) =>
      pairExcess P C.toFields z.1 z.2) '' ({t} ×ˢ univ))) D :=
  continuousOn_compact_supremum isCompact_univ univ_nonempty hC.pair

end DropFormation.Manuscript.AppF.Lemma05BootstrapFields
