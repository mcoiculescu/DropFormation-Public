import DropFormation.Manuscript.S03.Prop01Continuity
import DropFormation.Manuscript.S03.Prop01MomentSeries
import DropFormation.Manuscript.S03.Prop01Uniqueness

/-!
# Selection on the introductory range in Proposition 3.1

The consistency equation has one selected exponent. The analytic half-moment
identity turns the rational series checks into opposite endpoint signs,
and the strict tilt of the moment ratio gives uniqueness.
-/

namespace DropFormation.Manuscript.S03.Prop01

noncomputable section

open Set Similarity
open Prop01Tail (delta)
open Prop01Arithmetic (qLower qUpper)

/-- The tension ratio \(q\) corresponding to the exponent \(\delta\). -/
def tensionParameter (δ : ℝ) : ℝ := (2 * δ - 1) / (2 * (δ - 1))

private theorem tensionParameter_delta {q : ℝ} (hq : 1 < q) :
    tensionParameter (delta q) = q :=
  (Prop01MomentSeries.tension_eq_delta hq).symm

private theorem tensionParameter_strictAnti : StrictAntiOn tensionParameter (Ioi 2) := by
  intro a ha b hb hab
  have ha₀ : 0 < 2 * (a - 1) := by have : 2 < a := ha; linarith
  have hb₀ : 0 < 2 * (b - 1) := by have : 2 < b := hb; linarith
  unfold tensionParameter
  exact (div_lt_div_iff₀ hb₀ ha₀).mpr (by nlinarith)

private theorem residual_eq {q : ℝ} (hq : 1 < q) (hδ : 2 < delta q)
    (hδ' : delta q < 3) :
    selectionResidual (delta q) =
      (∫ y in Ioi (0 : ℝ), (profile (delta q) hδ y ^ (3 : ℕ))⁻¹) -
        q * (∫ y in Ioi (0 : ℝ), (profile (delta q) hδ y ^ (4 : ℕ))⁻¹) := by
  have h3 : delta q < ((3 : ℕ) : ℝ) := by simpa using hδ'
  have h4 : delta q < ((4 : ℕ) : ℝ) := by norm_num; linarith
  unfold selectionResidual
  rw [← half_moment_eq_heightMoment _ hδ 3 h3, ← half_moment_eq_heightMoment _ hδ 4 h4,
    ← Prop01MomentSeries.tension_eq_delta hq]

/-- The unique solution of the consistency equation and both printed brackets. -/
theorem result_on_similarity_range :
    ∃ δ₀ : ℝ, ∃ hδ₀ : 2 < δ₀, IsSelectedExponent δ₀ hδ₀ ∧
      (∀ (δ : ℝ) (hδ : 2 < δ), IsSelectedExponent δ hδ → δ = δ₀) ∧
      1.42557838419 < tensionParameter δ₀ ∧ tensionParameter δ₀ < 1.42557838420 ∧
      2.1748717006384 < δ₀ ∧ δ₀ < 2.1748717006661 := by
  have hl₂ : 2 < delta (qUpper : ℝ) := by norm_num [delta, qUpper]
  have hu₂ : 2 < delta (qLower : ℝ) := by norm_num [delta, qLower]
  have hl₃ : delta (qUpper : ℝ) < 3 := by norm_num [delta, qUpper]
  have hu₃ : delta (qLower : ℝ) < 3 := by norm_num [delta, qLower]
  have hqlo : (1 : ℝ) < (qLower : ℝ) := by norm_num [qLower]
  have hqhi : (1 : ℝ) < (qUpper : ℝ) := by norm_num [qUpper]
  obtain ⟨hδlo, hδord, hδhi⟩ := Prop01Tail.exponentEndpointBounds
  have hneg : selectionResidual (delta (qUpper : ℝ)) < 0 := by
    rw [residual_eq hqhi hl₂ hl₃]
    exact Prop01MomentSeries.upper_halfMomentDifference_neg hl₂
  have hpos : 0 < selectionResidual (delta (qLower : ℝ)) := by
    rw [residual_eq hqlo hu₂ hu₃]
    exact Prop01MomentSeries.lower_halfMomentDifference_pos hu₂
  obtain ⟨δ, hδInterval, hδ, hδsel⟩ :=
    exists_selectedExponent_of_signs hl₂ hu₃ hδord.le hneg hpos
  have hqLower : (qLower : ℝ) < tensionParameter δ := by
    simpa only [tensionParameter_delta hqlo] using
      tensionParameter_strictAnti hδ hu₂ hδInterval.2
  have hqUpper : tensionParameter δ < (qUpper : ℝ) := by
    simpa only [tensionParameter_delta hqhi] using
      tensionParameter_strictAnti hl₂ hδ hδInterval.1
  refine ⟨δ, hδ, hδsel, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hdsel
    exact selected_exponent_unique hd hδ hdsel.1 hδsel.1 hdsel.2.2.2 hδsel.2.2.2
  · rw [show (1.42557838419 : ℝ) = (qLower : ℝ) by norm_num [qLower]]
    exact hqLower
  · rw [show (1.42557838420 : ℝ) = (qUpper : ℝ) by norm_num [qUpper]]
    exact hqUpper
  · rw [show (2.1748717006384 : ℝ) = 21748717006384 / 10000000000000 by norm_num]
    exact hδlo.trans hδInterval.1
  · rw [show (2.1748717006661 : ℝ) = 21748717006661 / 10000000000000 by norm_num]
    exact hδInterval.2.trans hδhi

end

end DropFormation.Manuscript.S03.Prop01
