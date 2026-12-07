import DropFormation.Manuscript.AppC.Lemma02TubeDecay

/-!
# Vanishing pressure after decay on expanding tubes
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02PressureUniqueness

open Lemma02RampCancellation Lemma02EnergyGeometry Lemma02Stress Lemma02TubeDecay

/-- Half-unit centres give a countable cover by physical radius slabs. -/
theorem iUnion_radiusSlab_halfInteger {h : ℝ → ℝ} (hh : ∀ z, (9 / 10 : ℝ) ≤ h z) :
    (⋃ n : ℤ, radiusSlab h ((n : ℝ) / 2)) = rampSlab h univ := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨mem_univ _, hn.2⟩
  · intro hx
    let n := ⌊2 * x 2⌋
    let c : ℝ := (n : ℝ) / 2
    have hLo : (n : ℝ) ≤ 2 * x 2 := Int.floor_le _
    have hHi : 2 * x 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hc : c - h c < x 2 ∧ x 2 < c + h c := by
      dsimp only [c]
      exact ⟨by linarith only [hLo, hh c], by linarith only [hHi, hh c]⟩
    exact mem_iUnion.mpr ⟨n, ⟨hc, hx.2⟩⟩

/-- Once strain vanishes, the local pressure estimates force zero pressure on the whole tube. -/
theorem ae_pressure_zero_of_strain_zero {h : ℝ → ℝ}
    (hh : ∀ z, (9 / 10 : ℝ) ≤ h z) {K : ℝ}
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hLocal : HasRadiusSlabEstimates h (rampSlab h univ) w p A K)
    (hp : IntegrableOn (fun x => p x ^ 2) (rampSlab h univ))
    (hZero : ∀ᵐ x ∂volume.restrict (rampSlab h univ), strainDensity (A x) = 0) :
    ∀ᵐ x ∂volume.restrict (rampSlab h univ), p x = 0 := by
  rw [← iUnion_radiusSlab_halfInteger hh]
  apply (ae_restrict_iUnion_iff (fun n : ℤ => radiusSlab h ((n : ℝ) / 2)) _).mpr
  intro n
  let c := (n : ℝ) / 2
  let S := radiusSlab h c
  have hS : S ⊆ rampSlab h univ := rampSlab_mono h (subset_univ _)
  obtain ⟨_, _, hP, _⟩ := hLocal c hS
  have hE : (∫ x in S, strainDensity (A x)) = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hS hZero), integral_zero]
  have hIntZero : (∫ x in S, p x ^ 2) = 0 := by
    rw [hE, mul_zero] at hP
    exact le_antisymm hP (integral_nonneg fun _ => sq_nonneg _)
  have hAez := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (p x))
    (hp.mono_set hS)).mp hIntZero
  exact hAez.mono fun _ hx => sq_eq_zero_iff.mp hx

end DropFormation.Manuscript.AppC.Lemma02PressureUniqueness
