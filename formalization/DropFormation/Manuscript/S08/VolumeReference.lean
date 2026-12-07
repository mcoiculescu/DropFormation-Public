import DropFormation.Manuscript.S02.Prop01Labels

/-!
# Changing the reference time of the transported volume label
-/

namespace DropFormation.Manuscript.S08.VolumeReference

open MeasureTheory S02.Prop01Labels

theorem volumeLabel_reference_time_shift {h Q : ℝ → ℝ → ℝ} {z₀ t₀ t₁ t : ℝ}
    (h01 : IntervalIntegrable (Q z₀) volume t₀ t₁)
    (h1t : IntervalIntegrable (Q z₀) volume t₁ t) (z : ℝ) :
    volumeLabel h Q z₀ t₁ z t = volumeLabel h Q z₀ t₀ z t +
      (1 / Real.pi) * ∫ τ in t₀..t₁, Q z₀ τ := by
  have hInt := intervalIntegral.integral_add_adjacent_intervals h01 h1t
  unfold volumeLabel
  rw [← hInt]
  ring

theorem inverseVolumeLabel_reference_time_shift {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ t₁ t : ℝ}
    (hL : 0 < L) (hCont : Continuous (fun z => h z t)) (hPos : ∀ z, 0 < h z t)
    (hPeriod : Function.Periodic (fun z => h z t) L)
    (h01 : IntervalIntegrable (Q z₀) volume t₀ t₁)
    (h1t : IntervalIntegrable (Q z₀) volume t₁ t) (s : ℝ) :
    (volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₁) hL hCont hPos hPeriod).symm
      (s + (1 / Real.pi) * ∫ τ in t₀..t₁, Q z₀ τ) =
      (volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL hCont hPos hPeriod).symm s := by
  let A := volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL hCont hPos hPeriod
  let B := volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₁) hL hCont hPos hPeriod
  apply B.injective
  change B (B.symm (s + _)) = B (A.symm s)
  rw [B.apply_symm_apply]
  change s + _ = volumeLabel h Q z₀ t₁ (A.symm s) t
  rw [volumeLabel_reference_time_shift h01 h1t]
  change s + _ = A (A.symm s) + _
  rw [A.apply_symm_apply]

end DropFormation.Manuscript.S08.VolumeReference
