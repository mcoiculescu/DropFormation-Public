import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.AppF.Lemma05BootstrapFields
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S07.Prop01Statement

/-!
# Statement of Lemma F.5 (Continuity at the bootstrap endpoints)

Reference manuscript: `reference/manuscript/proof-bootstrap-support.tex`, lines 227–235
(`\label{boot:tc}`).

This file provides `RegularNeck`, `Setting`, `MinimumPersistence`, `PrefixConclusion`,
`conclusion`, and `statement` in normalized units `η = γ = 1` without importing
`S08/Prop01Bootstrap` or `S08/Prop01Statement`.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Statement

open Filter Set
open scoped Topology
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction tension)
open DropFormation.Manuscript.S07.Prop01Statement (HasHigherGraphTimeRegularity)
open DropFormation.Manuscript.AppF.Lemma05BootstrapFields
  (FixedCylinderData PhysicalFields physicalFields PeriodContinuity PrefixContinuity
    minimumHeight)
open DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum (curvatureLength)
open DropFormation.Manuscript.AppF.Lemma05BootstrapNeck (signedForward PhysicalNeckJets)
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
  (volumePeriod labelHeight labelError labelRemainder)
open DropFormation.Manuscript.AppF (JointSpatialJets)
open DropFormation.Manuscript.AppF.Lemma05SpatialJets (ContinuousSpatialJetsOn)
open DropFormation.Manuscript.S08.BootstrapContinuation (lifespan)
open DropFormation.Manuscript.S08.BootstrapContinuationAssembly (Parameters pairExcess)
open DropFormation.Manuscript.S08.BootstrapContinuationNeck (neckResidual)
open DropFormation.Manuscript.S08.BootstrapContinuationPeriod (jetResidual)
open DropFormation.Manuscript.S08.BootstrapContinuationScalar (scalarResidual)

noncomputable section

/-- The neck on a bootstrap time set: a unique, interior, nondegenerate minimum
at the label `center t`, with `H_s` of strict sign on either side
(`proof-bootstrap.tex`, lines 13–14). -/
structure RegularNeck (D : Set ℝ) (H : ℝ → ℝ → ℝ) (center : ℝ → ℝ) (a b : ℝ) : Prop where
  interior : ∀ t ∈ D, center t ∈ Ioo a b
  uniqueMinimum : ∀ t ∈ D, ∀ s ∈ Icc a b, s ≠ center t → H t (center t) < H t s
  nondegenerate : ∀ t ∈ D, 0 < deriv (deriv (H t)) (center t)
  decreasing : ∀ t ∈ D, ∀ s ∈ Ico a (center t), deriv (H t) s < 0
  increasing : ∀ t ∈ D, ∀ s ∈ Ioc (center t) b, 0 < deriv (H t) s

/-- Standing data of Lemma F.5 (`boot:tc`, `proof-bootstrap-support.tex` lines 227–235):
a positive classical periodic Stokes evolution (`η = γ = 1`) with volume-label reduction
and level-seven regularity `C_t c^{10, ν} ∩ C_t^1 c^{9, ν}` on `[0, T)`. -/
structure Setting (L : ℝ) [Fact (0 < L)] where
  T : WithTop ℝ
  T_pos : (0 : WithTop ℝ) < T
  ν : ℝ
  hν₀ : 0 < ν
  hν₁ : ν < 1
  h : ℝ → AddCircle L → ℝ
  u : ℝ → Velocity L
  π : ℝ → Pressure L
  A : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  positive : ∀ t ∈ lifespan T, ∀ z : AddCircle L, 0 < h t z
  regularity : HasHigherGraphTimeRegularity (lifespan T) 7 ν h
  stokes : ∀ t ∈ lifespan T, ClassicalStokes 1 1 (h t) (u t) (π t)
  kinematic : KinematicOn (lifespan T) h u
  hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z

private theorem volumePeriod_pos_of_setting {L : ℝ} [Fact (0 < L)] (S : Setting L) :
    0 < volumePeriod S.h 0 := by
  rcases S.regularity with ⟨valuesHi, _, _, _, _, _, hEq, _⟩
  have h0 : (0 : ℝ) ∈ lifespan S.T := ⟨le_rfl, S.T_pos⟩
  have hC : Continuous (liftCircle L (S.h 0)) := by
    rw [← (hEq 0 h0).1]
    exact (valuesHi 0).val.property.1.continuous
  exact Lemma05BootstrapPeriod.volumePeriod_pos Fact.out hC (S.positive 0 h0)

/-- Sentence 2 of Lemma F.5 (`proof-bootstrap-support.tex`, line 231):
any nondegenerate strict minimum of `H(t₀, ·)` on a compact set `K` persists locally
within `lifespan S.T` as a unique minimizer `s` on `K` with `s, m, l ∈ C^1`
(one-sided at `t₀ = 0`). -/
def MinimumPersistence {L : ℝ} [Fact (0 < L)] (S : Setting L) (t₀ s₀ : ℝ)
    (K : Set ℝ) : Prop :=
  let H := labelHeight S.h S.Z
  let D := lifespan S.T
  t₀ ∈ D → IsCompact K → s₀ ∈ interior K →
    (∀ s ∈ K, s ≠ s₀ → H t₀ s₀ < H t₀ s) →
    0 < deriv (deriv (H t₀)) s₀ →
    ∀ {δ : ℝ} (hδ : 2 < δ),
      ∃ s : ℝ → ℝ,
        s t₀ = s₀ ∧
        ContinuousWithinAt s D t₀ ∧
        (∀ᶠ t in 𝓝[D] t₀,
          s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
          ∀ x ∈ K, IsMinOn (H t) K x → x = s t) ∧
        let m (t : ℝ) := H t (s t)
        let l (t : ℝ) := curvatureLength δ hδ H s m t
        (∃ U ∈ 𝓝[D] t₀, ∃ ds dm dl : ℝ → ℝ,
          ContinuousOn ds U ∧ ContinuousOn dm U ∧ ContinuousOn dl U ∧
          ∀ t ∈ U,
            HasDerivWithinAt s (ds t) D t ∧
            HasDerivWithinAt m (dm t) D t ∧
            HasDerivWithinAt l (dl t) D t) ∧
        (0 < t₀ → ContDiffAt ℝ 1 s t₀ ∧ ContDiffAt ℝ 1 m t₀ ∧ ContDiffAt ℝ 1 l t₀)

/-- Sentences 2–4 of Lemma F.5 on a closed prefix `[0, tb] ⊂ [0, S.T)` carrying a
regular neck `center`: `C^1` regularity of `center, m, l` on `[0, tb]`, continuous `C^4`
variation of the signed chart and inverse, continuity of `E_c, p, M₀, M₁`, and
(when `center` minimizes globally on the lifespan and covers `[-cutoff, cutoff]`)
`PrefixContinuity` together with continuity of the four bootstrap suprema. -/
def PrefixConclusion {L : ℝ} [Fact (0 < L)] (S : Setting L) (P : Parameters) (hδ : 2 < P.δ)
    (a b' tb : ℝ) (center : ℝ → ℝ) : Prop :=
  let H := labelHeight S.h S.Z
  let D := lifespan S.T
  let U := Icc (0 : ℝ) tb
  let m := minimumHeight S.h S.Z center
  let l := curvatureLength P.δ hδ H center m
  let C := physicalFields S.hRed P hδ a b' center
  tb ∈ D →
    RegularNeck U H center a b' →
    (∀ t ∈ U, ∀ s : ℝ, m t ≤ H t s) →
    (∃ dc dm dl : ℝ → ℝ,
      ContinuousOn dc U ∧ ContinuousOn dm U ∧ ContinuousOn dl U ∧
      ∀ t ∈ U,
        HasDerivWithinAt center (dc t) U t ∧
        HasDerivWithinAt m (dm t) U t ∧
        HasDerivWithinAt l (dl t) U t) ∧
    (∀ t ∈ Ioo 0 tb,
      ContDiffAt ℝ 1 center t ∧ ContDiffAt ℝ 1 m t ∧ ContDiffAt ℝ 1 l t) ∧
    ContinuousSpatialJetsOn 4 (fun (t : U) => signedForward P.δ H center m t)
      (univ ×ˢ Icc a b') ∧
    PhysicalNeckJets U P.δ a b' H center m l ∧
    ContinuousOn C.centerError U ∧
    ContinuousOn C.toFields.p U ∧
    ContinuousOn C.M₀ U ∧
    ContinuousOn C.physicalM₁ U ∧
    ((∀ t ∈ D, ∀ s : ℝ, m t ≤ H t s) →
      (∀ t ∈ U, C.toFields.left t ≤ -P.cutoff ∧ -P.cutoff ≤ P.cutoff ∧
        P.cutoff ≤ C.toFields.right t) →
      0 ≤ P.radius →
      letI : Fact (0 < volumePeriod S.h 0) := ⟨volumePeriod_pos_of_setting S⟩
      PrefixContinuity P C U ∧
      ContinuousOn C.toFields.Λhat U ∧
      ContinuousOn (fun t => sSup ((fun z : ℝ × AddCircle (volumePeriod S.h 0) =>
        scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
          C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ z.1 z.2) ''
          ({t} ×ˢ univ))) U ∧
      ContinuousOn (fun t => sSup ((fun z : ℝ × ℝ =>
        neckResidual C.toFields.left C.toFields.right (C.toFields.Sjet 1) C.toFields.Sjet
          C.toFields.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2) '' ({t} ×ˢ Icc 0 1))) U ∧
      ContinuousOn (fun t => sSup ((fun z : ℝ × (Fin 4 × AddCircle (volumePeriod S.h 0)) =>
        jetResidual C.toFields.a P.B P.ε z.1 z.2) '' ({t} ×ˢ univ))) U ∧
      ContinuousOn (fun t => sSup ((fun z : ℝ × (AddCircle (volumePeriod S.h 0) ×
        AddCircle (volumePeriod S.h 0)) => pairExcess P C.toFields z.1 z.2) '' ({t} ×ˢ univ))) U)

/-- Complete conclusion of Lemma F.5 (`boot:tc`, `proof-bootstrap-support.tex` lines 227–235):
1. Fixed-cylinder regularity (`FixedCylinderData`) and label regularity `T ∈ C_t`,
   `Ê, R̂ ∈ C_t C_s^8`, `H ∈ C_t C_s^{10} ∩ C_t^1 C_s^8` (including `t = 0`), plus
   `PeriodContinuity` on `lifespan S.T`;
2. Local persistence with `s_c, m, l ∈ C^1`;
3–4. `PrefixConclusion` (regularity of `center, m, l`, `C^4` signed chart & inverse,
   continuity of `E_c, p, M₀, M₁`, `PrefixContinuity`, and bootstrap suprema). -/
structure conclusion {L : ℝ} [Fact (0 < L)] (S : Setting L) : Prop where
  fixedCylinder : FixedCylinderData (lifespan S.T) S.h S.u S.π
  tension_cont : Continuous (fun t : lifespan S.T => tension 1 1 S.h S.u S.π t)
  labelZ_jets : JointSpatialJets 11 (fun (t : lifespan S.T) s => S.Z s t)
  height_jets : JointSpatialJets 10 (fun (t : lifespan S.T) => labelHeight S.h S.Z t)
  error_jets : JointSpatialJets 8 (fun (t : lifespan S.T) => labelError 1 1 S.h S.u S.π S.Z t)
  remainder_jets : JointSpatialJets 8 (fun (t : lifespan S.T) => labelRemainder S.h S.u S.π S.Z t)
  height_time_jets : ∀ (n : ℕ), n ≤ 8 → ∀ a b : ℝ, a ≤ b →
    let H := labelHeight S.h S.Z
    let Ht (t s : ℝ) := (1 / 6 : ℝ) *
      (1 - (tension 1 1 S.h S.u S.π t - labelError 1 1 S.h S.u S.π S.Z t s) / H t s)
    ∃ f g : ℝ → C(Icc a b, ℝ),
      ContinuousOn f (lifespan S.T) ∧ ContinuousOn g (lifespan S.T) ∧
      (∀ t ∈ lifespan S.T, ∀ s : Icc a b,
        f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
      ∀ t ∈ lifespan S.T, HasDerivWithinAt f (g t) (lifespan S.T) t
  periodContinuity : ∀ (P : Parameters), 0 < P.ε → ∀ (hδ : 2 < P.δ) (a b : ℝ) (center : ℝ → ℝ),
    letI : Fact (0 < volumePeriod S.h 0) := ⟨volumePeriod_pos_of_setting S⟩
    PeriodContinuity P (physicalFields S.hRed P hδ a b center) (lifespan S.T)
  persistence : ∀ t₀ s₀ K, MinimumPersistence S t₀ s₀ K
  prefixConclusion : ∀ (P : Parameters) (hδ : 2 < P.δ) (a b' tb : ℝ) (center : ℝ → ℝ),
    PrefixConclusion S P hδ a b' tb center

/-- Lemma F.5 (`boot:tc`, `reference/manuscript/proof-bootstrap-support.tex`,
lines 227–235). -/
def statement : Prop :=
  ∀ {L : ℝ} (hL : 0 < L),
    letI : Fact (0 < L) := ⟨hL⟩
    ∀ (S : Setting L), conclusion S

end

end DropFormation.Manuscript.AppF.Lemma05Statement
