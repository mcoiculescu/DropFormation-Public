import DropFormation.Manuscript.S08.BootstrapPointwiseJets
import DropFormation.Manuscript.S08.BootstrapExteriorJets
import DropFormation.Manuscript.S08.BootstrapContinuationAssembly

/-!
# Initial stage and whole-period jet improvement

The pointwise coefficients are fixed before the pair target. The exterior
material constant is chosen after the window bounds, and enters only in
the upper cap on the initial minimum. The exterior closure input and the
fourth-jet pair estimate have the forms supplied by C.5 and E.1.
-/

open Set

namespace DropFormation.Manuscript.S08.BootstrapJetStages

open Similarity
open AppE.Lemma01ExteriorMaterial (materialJet)
open AppE.Lemma01PairQuotient (pairScale)
open AppF.Lemma03 (envelope)
open BootstrapPointwiseJets (neckJetTarget pairJetCoefficient whole_period_jet_bounds)
open BootstrapContinuationPair (naturalPairQuotient forall_naturalPairQuotient_le_iff)

/-- The fixed-label exterior hypotheses on a closed interval in scalar time.
The C.5 closure estimate enters through the recovered natural derivatives
of the relative closure, including order zero. -/
structure ExteriorJetPrefix {X : Type*} (B Bd C Cσ δ c₀ t ε : ℝ) (neck : Set X)
    (H : ℝ → X → ℝ) (T : ℝ → ℝ) (a aTime E : ℕ → ℝ → X → ℝ) : Prop where
  height : ∀ x ∉ neck, ∀ u ∈ Icc 0 t, c₀ ≤ H u x
  tension : ∀ x ∉ neck, ∀ u ∈ Icc 0 t, 0 < T u / H u x ∧ T u / H u x < 3 / 2
  closure_recovery : ∀ x ∉ neck, ∀ u ∈ Icc 0 t, ∀ i : ℕ, i ≤ 4 →
    |E i u x| ≤ C * (envelope (Cσ * ε) (3 - δ) (H u x)) ^ min (2 + (i : ℝ)) (9 / 2)
  provisional : ∀ x ∉ neck, ∀ u ∈ Icc 0 t, ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
    |a i u x| ≤ 2 * B * ε ^ i
  material : ∀ x ∉ neck, ∀ u ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    H u x * aTime j u x = materialJet (T u / H u x) (fun i => E i u x) (fun i => a i u x) j
  initial : ∀ x ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    |a j 0 x| ≤ Bd * (envelope ε (3 - δ) (H 0 x)) ^ j
  derivative : ∀ x ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t,
    HasDerivWithinAt (fun r => a j r x) (aTime j u x) (Icc 0 t) u

/-- After the window coefficients are fixed, choose a positive initial-height
cap that enforces both stage inequalities. The exterior material estimate
then combines with the neck bounds to give the undoubled whole-period
jets and the pointwise coefficients for the pair estimate. -/
theorem exists_stage_and_whole_period_jet_improvement
    {δ N F Hout B Bd c₀ η₀ C Cσ : ℝ}
    (hδ : 2 < δ) (hδ₃ : δ ≤ 3) (hc₀ : 0 < c₀) (hBd : 0 ≤ Bd)
    (hB : neckJetTarget δ N F Hout ≤ B) (hBExterior : Bd + 1 ≤ B)
    (hη : η₀ < qOfDelta δ - 1) (hC : 0 ≤ C) (hCσ : 1 ≤ Cσ) :
    ∃ Pout > (0 : ℝ), ∃ stage > (0 : ℝ),
      stage ≤ chiMin δ * c₀ / 4 ∧ stage * Pout ≤ c₀ * ((qOfDelta δ - 1) - η₀) ∧
      ∀ (X : Type*) (neck : Set X) (H : ℝ → X → ℝ) (T m p : ℝ → ℝ)
        (a aTime E : ℕ → ℝ → X → ℝ) (t ε : ℝ),
        0 ≤ t → 0 < ε → Cσ * ε ≤ 1 → m 0 ≤ stage → 0 < m t →
        ContinuousOn m (Icc 0 t) →
        (∀ u ∈ Ioo 0 t, HasDerivAt m (-((qOfDelta δ - 1) + p u)) u) →
        (∀ u ∈ Ioo 0 t, -η₀ ≤ p u) →
        (∀ x, 0 < H t x) →
        (∀ x ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          |a j t x| ≤ (N * F ^ j) * (ε * H t x ^ (3 - δ)) ^ j ∧
          |a j t x| ≤ neckJetTarget δ N F Hout * ε ^ j) →
        ExteriorJetPrefix B Bd C Cσ δ c₀ t ε neck H T a aTime E →
        ∀ x j, 1 ≤ j → j ≤ 4 → |a j t x| ≤ B * ε ^ j ∧
          |a j t x| ≤ pairJetCoefficient δ N F c₀ Bd j * (ε * H t x ^ (3 - δ)) ^ j := by
  obtain ⟨Pout, hPout, hExterior⟩ := BootstrapExteriorJets.exists_exterior_jet_improvement
    (B := B) hBd hC hCσ (sub_nonneg.mpr hδ₃) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let χ := qOfDelta δ - 1
  let stage := min (chiMin δ * c₀ / 4) (c₀ * (χ - η₀) / Pout)
  have hχm : 0 < chiMin δ := by
    unfold chiMin
    exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [hδ]))
  have hGap : 0 < χ - η₀ := sub_pos.mpr hη
  have hStageTime : stage ≤ chiMin δ * c₀ / 4 := min_le_left _ _
  have hStageJets : stage * Pout ≤ c₀ * (χ - η₀) :=
    (le_div_iff₀ hPout).1 (min_le_right _ _)
  refine ⟨Pout, hPout, stage, lt_min (div_pos (mul_pos hχm hc₀) (by norm_num))
    (div_pos (mul_pos hc₀ hGap) hPout),
    hStageTime, hStageJets, ?_⟩
  intro X neck H T m p a aTime E t ε ht hε hWindow hm₀ hmEnd hmCont hmLaw hp hPositive hNeck hExt
  have hOuter (x : X) (hx : x ∉ neck) (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) :
      |a j t x| ≤ (Bd + 1) * ε ^ j := by
    have hClosure : ∀ u ∈ Icc 0 t, ∀ i : ℕ, i ≤ 4 →
        |E i u x| ≤ C * (envelope (Cσ * ε) (3 - δ) (H u x)) ^ min (2 + (i : ℝ)) (4 + 1 / 2) := by
      rw [show (4 + 1 / 2 : ℝ) = 9 / 2 by norm_num]
      exact hExt.closure_recovery x hx
    have hSmall := (mul_le_mul_of_nonneg_right hm₀ hPout.le).trans hStageJets
    exact hExterior (fun u => H u x) T m p (fun j u => a j u x)
      (fun j u => aTime j u x) (fun i u => E i u x) t c₀ χ η₀ ε ht hc₀ hε hWindow hη
      (hExt.height x hx) (hExt.tension x hx) hClosure (hExt.provisional x hx) (hExt.material x hx)
      (hExt.initial x hx) (hExt.derivative x hx) hmEnd hmCont hmLaw hp hSmall j hj hj₄
  exact whole_period_jet_bounds hδ₃ hε hc₀ hBd hPositive hB hBExterior hNeck
    (fun x hx => hExt.height x hx t ⟨ht, le_rfl⟩) hOuter

/-- At the selected targets, the undoubled pointwise and pair estimates
imply the two strict whole-period inequalities used by continuation.
The pair estimate is supplied by Lemma E.1. -/
theorem strict_period_bounds_of_improvements {X : Type*} [MetricSpace X]
    {P : BootstrapContinuationAssembly.Parameters} {C : BootstrapContinuationAssembly.Fields X}
    {t : ℝ} (hB : 0 < P.B) (hε : 0 < P.ε) (hK : 0 < P.pairTarget)
    (hHeight : ∀ x, 0 < C.H t x)
    (pointwise_estimate : ∀ j ∈ Icc (1 : ℕ) 4, ∀ x, |C.a t j x| ≤ P.B * P.ε ^ j)
    (pair_estimate : ∀ x y, |C.a t 4 x - C.a t 4 y| ≤ P.pairTarget *
      pairScale P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2) (C.H t x) (C.H t y) (dist x y)) :
    (∀ j ∈ Icc (1 : ℕ) 4, ∀ x, |C.a t j x| < 2 * P.B * P.ε ^ j) ∧
    ∀ x y, naturalPairQuotient P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
      (C.H t) (C.a t 4) x y < 2 * P.pairTarget := by
  constructor
  · intro j hj x
    exact (pointwise_estimate j hj x).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hB]) (pow_pos hε j))
  · have hPair := (forall_naturalPairQuotient_le_iff hε (by norm_num : (0 : ℝ) < 1 / 2)
      hHeight hK.le).mpr pair_estimate
    intro x y
    exact (hPair x y).trans_lt (by linarith only [hK])

end DropFormation.Manuscript.S08.BootstrapJetStages
