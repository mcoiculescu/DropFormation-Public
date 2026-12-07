import DropFormation.Manuscript.AppD.Lemma02PhysicalFrame
import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma05LabelJets
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S04.Lemma01
import DropFormation.Manuscript.S08.TerminalMass

/-!
# Statement of Lemma E.1 (`far:lemma`)

Formal statement of Lemma E.1 (`reference/manuscript/proof-far.tex`, lines 44--53),
using the standing scalar-time and parameter conventions of lines 3--13 and 31--42
and the bootstrap estimates of `reference/manuscript/proof-bootstrap.tex`,
lines 10--78 (`\label{boot:improvement}`).
-/

namespace DropFormation.Manuscript.AppE.Lemma01Statement

open Set
open scoped ContDiff
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction sectionError tension)
open DropFormation.Manuscript.S02.Prop01Labels (labelPeriod labelPeriod_pos)
open DropFormation.Manuscript.S03.Prop01 (deltaZero)
open DropFormation.Manuscript.AppD.Lemma02PhysicalFrame (labelDerivative)
open DropFormation.Manuscript.AppE.Lemma01PairQuotient (pairScale)
open DropFormation.Manuscript.AppF (JointSpatialJets)
open DropFormation.Manuscript.AppF.Lemma03 (envelope jet naturalDistance)
open DropFormation.Manuscript.S08.TerminalMass (logarithmicTime)

noncomputable section

/-- Selected exponent `δ₀` from Proposition 3.1. -/
def delta : ℝ := deltaZero

/-- Envelope height exponent `ω = 3 - δ₀`. -/
def omega : ℝ := 3 - delta

/-- Selected Hölder exponent `α_* = 1/2` in §8 and Appendix E. -/
def alpha : ℝ := 1 / 2

/-- Fourth-jet scale exponent `κ = 4 + α_* = 9/2`. -/
def kappa : ℝ := 9 / 2

/-- Mean-height exponent `q = 4ω - δ₀ α_*` in `N₁₂`. -/
def meanExponent : ℝ := 4 * (3 - delta) - delta / 2

/-- Selected similarity tension `q_∞ = q(δ₀)`. -/
def qInf : ℝ := Similarity.qOfDelta delta

/-- The conserved volume period `S = ∫₀ᴸ h(z, t₀)² dz` at `t₀ = 0`. -/
def volumePeriod {L : ℝ} (h : ℝ → AddCircle L → ℝ) (t₀ : ℝ) : ℝ :=
  labelPeriod (fun z t => liftCircle L (h t) z) L t₀

theorem volumePeriod_pos {L : ℝ} (hL : 0 < L) {h : ℝ → AddCircle L → ℝ} {t₀ : ℝ}
    (hC : Continuous (liftCircle L (h t₀))) (hPos : ∀ z, 0 < h t₀ z) :
    0 < volumePeriod h t₀ :=
  labelPeriod_pos hL hC (fun z => hPos (z : AddCircle L))

private theorem inverse_add_volumePeriod {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) (s : ℝ) : Z (s + volumePeriod h t₀) t = Z s t + L := by
  have hs : A (Z s t + L) t = s + volumePeriod h t₀ :=
    (hRed.labelShift (Z s t) t ht).trans
      (congrArg (fun x => x + volumePeriod h t₀) (hRed.inverseRight s t ht))
  rw [← hs]
  exact hRed.inverseLeft (Z s t + L) t ht

private theorem labelHeight_periodic {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) :
    Function.Periodic (fun s => liftCircle L (h t) (Z s t)) (volumePeriod h t₀) := by
  intro s
  simp only [inverse_add_volumePeriod hRed ht s, liftCircle_periodic (h t) (Z s t)]

private theorem labelJet_periodic {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) (j : ℕ) :
    Function.Periodic (fun s => jet (liftCircle L (h t)) j (Z s t)) (volumePeriod h t₀) := by
  intro s
  simp only [jet, inverse_add_volumePeriod hRed ht s, liftCircle_periodic (h t) (Z s t)]
  congr 1
  have hShift := iteratedDeriv_comp_add_const j (liftCircle L (h t)) L
  rw [show (fun z => liftCircle L (h t) (z + L)) = liftCircle L (h t) from
    funext (liftCircle_periodic (h t))] at hShift
  exact (congrFun hShift (Z s t)).symm

/-- The volume-label height descended to the fixed volume circle `𝕋_S`. -/
def heightOnCircle {L tEnd : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (Icc 0 tEnd) 0 h u π A Z)
    (t : ℝ) (s : AddCircle (volumePeriod h 0)) : ℝ := by
  classical
  exact if ht : t ∈ Icc 0 tEnd then (labelHeight_periodic hRed ht).lift s else 0

@[simp] theorem heightOnCircle_coe {L tEnd : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (Icc 0 tEnd) 0 h u π A Z)
    {t : ℝ} (ht : t ∈ Icc 0 tEnd) (s : ℝ) :
    heightOnCircle hRed t (s : AddCircle (volumePeriod h 0)) = liftCircle L (h t) (Z s t) := by
  simp only [heightOnCircle, dite_eq_left ht, Function.Periodic.lift_coe]

/-- The dimensionless jet `a_j = H^{j-1} ∂_z^j h ∘ Z` descended to `𝕋_S`. -/
def jetOnCircle {L tEnd : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (Icc 0 tEnd) 0 h u π A Z)
    (j : ℕ) (t : ℝ) (s : AddCircle (volumePeriod h 0)) : ℝ := by
  classical
  exact if ht : t ∈ Icc 0 tEnd then (labelJet_periodic hRed ht j).lift s else 0

@[simp] theorem jetOnCircle_coe {L tEnd : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (Icc 0 tEnd) 0 h u π A Z)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 tEnd) (s : ℝ) :
    jetOnCircle hRed j t (s : AddCircle (volumePeriod h 0)) =
      jet (liftCircle L (h t)) j (Z s t) := by
  simp only [jetOnCircle, dite_eq_left ht, Function.Periodic.lift_coe]

/-- Bootstrap and higher-derivative parameters fixed before `ε₀` in `boot:order`
(as opposed to `Kinit` and `U`, which determine `K`). -/
structure Constants : Type where
  Hout : ℝ
  Hout_pos : 0 < Hout
  BdInit : ℝ
  BdInit_nonneg : 0 ≤ BdInit
  ηp : ℝ
  μ : ℝ
  μ_pos : 0 < μ
  μ_le : μ ≤ 1 / 100
  ηp_pos : 0 < ηp
  ηp_le : ηp ≤ 3 * μ / 20
  Cσ : ℝ
  one_le_Cσ : 1 ≤ Cσ
  C₄ : ℝ
  C₄_nonneg : 0 ≤ C₄
  C₅ : ℝ
  one_le_C₅ : 1 ≤ C₅
  Ce : ℝ
  Ce_nonneg : 0 ≤ Ce

/-- A normalized (`η = γ = 1`) positive periodic Stokes evolution on `[0, tEnd]`
satisfying the bootstrap estimates, the level-seven regularity of Lemma F.5,
the closure-recovery bounds of Lemma F.4, the envelope bounds of Lemma F.2,
and the initial/pointwise fourth-order hypotheses of Lemma E.1. -/
structure Setting (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) where
  L : ℝ
  hL : 0 < L
  tEnd : ℝ
  htEnd : 0 ≤ tEnd
  ε : ℝ
  hε : 0 < ε
  h : ℝ → AddCircle L → ℝ
  u : ℝ → Velocity L
  π : ℝ → Pressure L
  A : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  hRed : VolumeLabelReduction 1 1 (Icc 0 tEnd) 0 h u π A Z
  hPos : ∀ t ∈ Icc 0 tEnd, ∀ z : AddCircle L, 0 < h t z
  hStokes : ∀ t ∈ Icc 0 tEnd, ClassicalStokes 1 1 (h t) (u t) (π t)
  hSmooth : ∀ t ∈ Ioc 0 tEnd, ContDiff ℝ ∞ (liftCircle L (h t))
  hEulerianJets : JointSpatialJets 10 (fun t : Icc 0 tEnd => liftCircle L (h t))
  hErrorJets :
    JointSpatialJets 8 (fun t : Icc 0 tEnd => fun s => sectionError 1 1 h u π (Z s t) t)
  hTensionCont : ContinuousOn (tension 1 1 h u π) (Icc 0 tEnd)
  center : ℝ → ℝ
  m : ℝ → ℝ
  m_eq : ∀ t ∈ Icc 0 tEnd, m t = liftCircle L (h t) (Z (center t) t)
  m_min : ∀ t ∈ Icc 0 tEnd, ∀ s : ℝ, m t ≤ liftCircle L (h t) (Z s t)
  m_deriv : ∀ t ∈ Icc 0 tEnd,
    HasDerivWithinAt m
      ((1 - (tension 1 1 h u π t - sectionError 1 1 h u π (Z (center t) t) t) / m t) / 6)
      (Icc 0 tEnd) t
  height_upper : ∀ t ∈ Icc 0 tEnd, ∀ s : ℝ, liftCircle L (h t) (Z s t) ≤ C.Hout
  tension_ratio : ∀ t ∈ Icc 0 tEnd, ∀ s : ℝ,
    0 < tension 1 1 h u π t / liftCircle L (h t) (Z s t) ∧
      tension 1 1 h u π t / liftCircle L (h t) (Z s t) < 3 / 2
  min_tension_ratio : ∀ t ∈ Icc 0 tEnd,
    1 ≤ tension 1 1 h u π t / m t ∧ tension 1 1 h u π t / m t < 3 / 2
  tension_decay : ∀ t ∈ Icc 0 tEnd,
    |((tension 1 1 h u π t - sectionError 1 1 h u π (Z (center t) t) t) / m t) - qInf| ≤
      C.ηp * Real.exp (-C.μ * logarithmicTime m t)
  error_small : ∀ t ∈ Icc 0 tEnd, ∀ s : ℝ,
    |sectionError 1 1 h u π (Z s t) t / liftCircle L (h t) (Z s t)| ≤ 1 / 400
  closure_jets : ∀ t ∈ Icc 0 tEnd, ∀ s : ℝ, ∀ i : ℕ, i ≤ 4 →
    |(((labelDerivative (fun x => liftCircle L (h t) (Z x t)))^[i])
        (fun x => sectionError 1 1 h u π (Z x t) t / liftCircle L (h t) (Z x t))) s| ≤
      C.Ce * (envelope (C.Cσ * ε) omega (liftCircle L (h t) (Z s t))) ^ min (2 + (i : ℝ)) kappa
  graded_jets : ∀ t ∈ Icc 0 tEnd, ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 7,
    |jet (liftCircle L (h t)) j z| ≤
      (C.C₅ * envelope (C.Cσ * ε) omega (liftCircle L (h t) z)) ^ min (j : ℝ) kappa
  envelope_jets : ∀ t ∈ Icc 0 tEnd, ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 4,
    |jet (liftCircle L (h t)) j z| ≤ envelope (C.Cσ * ε) omega (liftCircle L (h t) z) ^ j
  envelope_holder : ∀ t ∈ Icc 0 tEnd, ∀ x y : ℝ,
    naturalDistance (liftCircle L (h t)) x y ≤ 1 →
    |jet (liftCircle L (h t)) 4 x - jet (liftCircle L (h t)) 4 y| ≤
      C.C₄ * envelope (C.Cσ * ε) omega (liftCircle L (h t) x) ^ kappa *
        naturalDistance (liftCircle L (h t)) x y ^ alpha
  initial_fifth_jet : ∀ z : ℝ,
    |jet (liftCircle L (h 0)) 5 z| ≤
      C.BdInit * (envelope ε omega (liftCircle L (h 0) z)) ^ (5 : ℕ)
  initial_pair_modulus : ∀ x y : AddCircle (volumePeriod h 0),
    |jetOnCircle hRed 4 0 x - jetOnCircle hRed 4 0 y| ≤
      Kinit * pairScale ε kappa meanExponent alpha
        (heightOnCircle hRed 0 x) (heightOnCircle hRed 0 y) (dist x y)
  pointwise_jets : ∀ t ∈ Icc 0 tEnd, ∀ s : AddCircle (volumePeriod h 0),
    ∀ j ∈ Icc (1 : ℕ) 4,
      |jetOnCircle hRed j t s| ≤ U j * (ε * heightOnCircle hRed t s ^ omega) ^ j

/-- Conclusion `\eqref{far:conclusion}` of Lemma E.1 on `[0, tEnd]`. -/
def conclusion {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (K : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S.tEnd, ∀ s₁ s₂ : AddCircle (volumePeriod S.h 0),
    |jetOnCircle S.hRed 4 t s₁ - jetOnCircle S.hRed 4 t s₂| ≤
      K * pairScale S.ε kappa meanExponent alpha
        (heightOnCircle S.hRed t s₁) (heightOnCircle S.hRed t s₂) (dist s₁ s₂)

/-- Lemma E.1 (`far:lemma`, `reference/manuscript/proof-far.tex`, lines 44--53):
under the bootstrap estimates, for sufficiently small `ε`, the fourth-jet pair
modulus is bounded by `K N₁₂`, where `K` depends only on `Kinit` and `U₁..U₄`. -/
def statement : Prop :=
  ∀ {Kinit : ℝ} {U : ℕ → ℝ}, 0 ≤ Kinit → (∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) →
    ∃ K : ℝ, 0 < K ∧
      ∀ (C : Constants), ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (S : Setting Kinit U C), S.ε ≤ ε₀ → conclusion S K

end

end DropFormation.Manuscript.AppE.Lemma01Statement
