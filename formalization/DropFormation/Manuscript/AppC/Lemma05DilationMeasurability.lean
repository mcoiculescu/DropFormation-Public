import DropFormation.Manuscript.AppC.Lemma05Dilation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the strain dilation

The oriented primitive is a difference of two section integrals of
measurable sets in the endpoint and integration variables.
-/

namespace DropFormation.Manuscript.AppC.Lemma05Dilation

open Filter MeasureTheory Set

private theorem measurable_strainSection {e : ℝ → ℝ} (he : Measurable e)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    Measurable (fun t : ℝ => ∫ r in {q : ℝ | (t, q) ∈ D}, e r) := by
  let G (p : ℝ × ℝ) := e p.2
  have hG : Measurable G := he.comp measurable_snd
  have hMeas : Measurable (fun t : ℝ => ∫ r : ℝ, D.indicator G (t, r)) :=
    ((hG.indicator hD).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hMeas using 1
  funext t
  have hSection : MeasurableSet {q : ℝ | (t, q) ∈ D} := measurable_prodMk_left hD
  rw [← integral_indicator hSection]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    by_cases h : (t, r) ∈ D <;> simp [G, h]

private theorem measurable_strainPrimitive {e : ℝ → ℝ} (he : Measurable e) :
    Measurable (fun t : ℝ => ∫ r in 0..t, e r) := by
  let forward : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  let backward : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ 0}
  have hForward : MeasurableSet forward :=
    (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hBackward : MeasurableSet backward :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)))
  exact (measurable_strainSection he hForward).sub (measurable_strainSection he hBackward)

/-- The actual exponential strain primitive is measurable for measurable strain. -/
theorem measurable_dilation {e : ℝ → ℝ} (he : Measurable e) : Measurable (dilation e) :=
  Real.continuous_exp.measurable.comp (measurable_strainPrimitive he)

end DropFormation.Manuscript.AppC.Lemma05Dilation
