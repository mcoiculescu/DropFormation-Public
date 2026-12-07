import DropFormation.Manuscript.S04.Prop02

/-!
# Proposition 4.2 with the weight selected by Lemma 4.1

The signed response fixes the time weight before the forcing exponents and
the chart data are chosen.
-/

open MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02Selected

open Similarity
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero)
open DropFormation.Manuscript.S04.Prop02 (Parameters Chart InitialHypotheses ChartHypotheses)

/-- The weight supplied by Lemma 4.1 for the selected profile. -/
def weight : ℝ := Classical.choose Lemma01.exists_integrable_weighted_gain_lt_one

/-- The gain of the signed response at the selected weight. -/
def gain : ℝ := weightedResponseGain (signedResponse deltaZero two_lt_deltaZero) weight

theorem weight_spec : 0 < weight ∧ weight ≤ 1 / 100 ∧ gain < 1 ∧
    IntegrableOn (fun v => Real.exp (weight * v) * |signedResponse deltaZero two_lt_deltaZero v|)
      (Ioi 0) :=
  Classical.choose_spec Lemma01.exists_integrable_weighted_gain_lt_one

/-- The fixed-profile scalar stability estimate with the weight and gain
already chosen. -/
theorem result :
    ∃ η ∈ Ioc (0 : ℝ) (3 * weight / 20), ∀ P : Parameters weight, ∃ dStar > 0,
      ∀ (C : Chart) (times : Set ℝ), InitialHypotheses (μ := weight) C → ChartHypotheses C P times →
        C.εM ≤ P.κ / 2 → C.endpointBudget P < 1 → C.smallness weight < dStar →
        (∀ σ ∈ times, |C.tension σ| ≤ ((1 + gain) / 2) * η * Real.exp (-weight * σ)) ∧
        (times = Ici (0 : ℝ) → C.Limits P.κ) :=
  Prop02.result weight weight_spec.1 weight_spec.2.1 weight_spec.2.2.1 weight_spec.2.2.2

end DropFormation.Manuscript.S04.Prop02Selected
