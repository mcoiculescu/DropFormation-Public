import DropFormation.Manuscript.AppC.Lemma02Ramp
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nested slab integrals for Lemma C.2
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02EnergyGeometry

open Lemma02Ramp Lemma02RampCancellation

noncomputable def energy (h : ℝ → ℝ) (f : Cartesian → ℝ) (a b d : ℝ) : ℝ :=
  ∫ x in rampSlab h (Icc (a + d) (b - d)), f x

theorem rampSlab_mono (h : ℝ → ℝ) {J K : Set ℝ} (hJK : J ⊆ K) :
    rampSlab h J ⊆ rampSlab h K := fun _ hx => ⟨hJK hx.1, hx.2⟩

/-- The radius-sized slab used for the local Korn and pressure estimates. -/
def radiusSlab (h : ℝ → ℝ) (c : ℝ) : Set Cartesian :=
  rampSlab h (Ioo (c - h c) (c + h c))

theorem ramp_subset_radiusSlab {h : ℝ → ℝ} {u : ℝ} (hRadius : 1 / 2 ≤ h (u + 1 / 2)) :
    rampSlab h (Ioo u (u + 1)) ⊆ radiusSlab h (u + 1 / 2) := by
  apply rampSlab_mono
  intro x hx
  exact ⟨by linarith only [hRadius, hx.1], by linarith only [hRadius, hx.2]⟩

theorem radiusSlab_subset_enlargedRamp {h : ℝ → ℝ} {u : ℝ} (hRadius : h (u + 1 / 2) ≤ 3 / 2) :
    radiusSlab h (u + 1 / 2) ⊆ rampSlab h (Ioo (u - 1) (u + 2)) := by
  apply rampSlab_mono
  intro x hx
  exact ⟨by linarith only [hRadius, hx.1], by linarith only [hRadius, hx.2]⟩

private theorem trim_mono (a b : ℝ) {c d : ℝ} (hcd : c ≤ d) :
    Icc (a + d) (b - d) ⊆ Icc (a + c) (b - c) := by
  intro z hz
  exact ⟨by linarith only [hcd, hz.1], by linarith only [hcd, hz.2]⟩

theorem energy_antitoneOn {h : ℝ → ℝ} {f : Cartesian → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (rampSlab h (Icc a b))) (hf₀ : ∀ x, 0 ≤ f x) :
    AntitoneOn (energy h f a b) (Ici 0) := by
  intro c hc d _ hcd
  have hSub : rampSlab h (Icc (a + c) (b - c)) ⊆ rampSlab h (Icc a b) :=
    rampSlab_mono h (by simpa only [add_zero, sub_zero] using trim_mono a b hc)
  exact setIntegral_mono_set (hf.mono_set hSub) (Eventually.of_forall hf₀)
    (LE.le.eventuallyLE (rampSlab_mono h (trim_mono a b hcd)))

theorem inner_energy_le_cutoffIntegral {h : ℝ → ℝ} (hh : Measurable h)
    {f : Cartesian → ℝ} {a b r : ℝ} (hr : 0 ≤ r)
    (hf : IntegrableOn f (rampSlab h (Icc a b))) (hf₀ : ∀ x, 0 ≤ f x) :
    energy h f a b (r + 2) ≤
      ∫ x in rampSlab h (Icc a b), cutoff (a + r) (b - r) (x 2) * f x := by
  let A := rampSlab h (Icc a b)
  let B := rampSlab h (Icc (a + (r + 2)) (b - (r + 2)))
  let g : Cartesian → ℝ := fun x => cutoff (a + r) (b - r) (x 2) * f x
  have hB : MeasurableSet B := measurableSet_rampSlab hh measurableSet_Icc
  have hBA : B ⊆ A := rampSlab_mono h (by
    simpa only [add_zero, sub_zero] using trim_mono a b (show 0 ≤ r + 2 by linarith))
  have hAxial := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).measurable
  have hCutoff : Measurable (fun x : Cartesian => cutoff (a + r) (b - r) (x 2)) :=
    (continuous_cutoff (a + r) (b - r)).measurable.comp hAxial
  have hg : IntegrableOn g A := hf.bdd_mul hCutoff.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg ..)]
      exact cutoff_le_one ..)
  have hWeighted : 0 ≤ᵐ[volume.restrict A] g := Eventually.of_forall fun x =>
    mul_nonneg (cutoff_nonneg ..) (hf₀ x)
  calc
    energy h f a b (r + 2) = ∫ x in B, g x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB] with x hx
      have hAxialMem : x 2 ∈ Icc (a + (r + 2)) (b - (r + 2)) := hx.1
      have hLeft : a + r + 1 ≤ x 2 := by linarith only [hAxialMem.1]
      have hRight : x 2 ≤ b - r - 1 := by linarith only [hAxialMem.2]
      simp only [g, cutoff_eq_one hLeft hRight, one_mul]
    _ ≤ _ := setIntegral_mono_set hg hWeighted (LE.le.eventuallyLE hBA)

theorem enlarged_ramps_energy_le_shell {h : ℝ → ℝ} (hh : Measurable h)
    {f : Cartesian → ℝ} {a b r : ℝ} (hr : 1 ≤ r) (hGap : r + 2 ≤ (b - a) / 2)
    (hf : IntegrableOn f (rampSlab h (Icc a b))) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x in rampSlab h (Ioo (a + r - 1) (a + r + 2)), f x) +
      (∫ x in rampSlab h (Ioo (b - r - 2) (b - r + 1)), f x) ≤
      energy h f a b (r - 1) - energy h f a b (r + 2) := by
  let A := rampSlab h (Icc a b)
  let L := rampSlab h (Ioo (a + r - 1) (a + r + 2))
  let R := rampSlab h (Ioo (b - r - 2) (b - r + 1))
  let U := rampSlab h (Icc (a + (r - 1)) (b - (r - 1)))
  let V := rampSlab h (Icc (a + (r + 2)) (b - (r + 2)))
  have hGap' : a + r + 2 ≤ b - r - 2 := by linarith only [hGap]
  have hUA : U ⊆ A := rampSlab_mono h (by
    simpa only [add_zero, sub_zero] using trim_mono a b (show 0 ≤ r - 1 from sub_nonneg.mpr hr))
  have hVU : V ⊆ U := rampSlab_mono h (trim_mono a b (by linarith : r - 1 ≤ r + 2))
  have hL : L ⊆ U \ V := by
    intro x hx
    have hAxial : x 2 ∈ Ioo (a + r - 1) (a + r + 2) := hx.1
    refine ⟨⟨⟨by linarith only [hAxial.1], by linarith only [hAxial.2, hGap']⟩, hx.2⟩, ?_⟩
    intro hxV
    have hInside : x 2 ∈ Icc (a + (r + 2)) (b - (r + 2)) := hxV.1
    linarith only [hAxial.2, hInside.1]
  have hR : R ⊆ U \ V := by
    intro x hx
    have hAxial : x 2 ∈ Ioo (b - r - 2) (b - r + 1) := hx.1
    refine ⟨⟨⟨by linarith only [hAxial.1, hGap'], by linarith only [hAxial.2]⟩, hx.2⟩, ?_⟩
    intro hxV
    have hInside : x 2 ∈ Icc (a + (r + 2)) (b - (r + 2)) := hxV.1
    linarith only [hAxial.1, hInside.2]
  have hDisjoint : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    have hx₁ : x 2 ∈ Ioo (a + r - 1) (a + r + 2) := hxL.1
    have hx₂ : x 2 ∈ Ioo (b - r - 2) (b - r + 1) := hxR.1
    linarith only [hx₁.2, hx₂.1, hGap']
  have hMeasR : MeasurableSet R := measurableSet_rampSlab hh measurableSet_Ioo
  have hMeasV : MeasurableSet V := measurableSet_rampSlab hh measurableSet_Icc
  have hfU : IntegrableOn f U := hf.mono_set hUA
  have hfL : IntegrableOn f L := hfU.mono_set (hL.trans sdiff_subset)
  have hfR : IntegrableOn f R := hfU.mono_set (hR.trans sdiff_subset)
  calc
    _ = ∫ x in L ∪ R, f x := (setIntegral_union hDisjoint hMeasR hfL hfR).symm
    _ ≤ ∫ x in U \ V, f x := setIntegral_mono_set (hfU.mono_set sdiff_subset)
      (Eventually.of_forall hf₀) (LE.le.eventuallyLE (union_subset hL hR))
    _ = _ := setIntegral_sdiff hMeasV hfU hVU

/-- The signed cutoff term is the left-ramp integral minus the right-ramp integral. -/
theorem integral_cutoffSlope_eq_ramps {h : ℝ → ℝ} (hh : Measurable h)
    {f : Cartesian → ℝ} {a b u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b) (hGap : u + 2 ≤ v)
    (hf : IntegrableOn f (rampSlab h (Icc a b))) :
    (∫ x in rampSlab h (Icc a b), cutoffSlope u v (x 2) * f x) =
      (∫ x in rampSlab h (Ioo u (u + 1)), f x) -
        (∫ x in rampSlab h (Ioo (v - 1) v), f x) := by
  let B := rampSlab h (Icc a b)
  let L := rampSlab h (Ioo u (u + 1))
  let R := rampSlab h (Ioo (v - 1) v)
  have hBL : L ⊆ B := rampSlab_mono h fun _ hz =>
    ⟨hau.trans hz.1.le, by linarith only [hz.2, hGap, hvb]⟩
  have hBR : R ⊆ B := rampSlab_mono h fun _ hz =>
    ⟨by linarith only [hau, hGap, hz.1], hz.2.le.trans hvb⟩
  have hB : MeasurableSet B := measurableSet_rampSlab hh measurableSet_Icc
  have hL : MeasurableSet L := measurableSet_rampSlab hh measurableSet_Ioo
  have hR : MeasurableSet R := measurableSet_rampSlab hh measurableSet_Ioo
  have hfL : Integrable (L.indicator f) (volume.restrict B) := by
    apply (integrable_indicator_iff hL).mpr
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hBL]
    exact hf.mono_set hBL
  have hfR : Integrable (R.indicator f) (volume.restrict B) := by
    apply (integrable_indicator_iff hR).mpr
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hBR]
    exact hf.mono_set hBR
  calc
    _ = ∫ x in B, L.indicator f x - R.indicator f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB] with x hx
      by_cases hleft : x 2 ∈ Ioo u (u + 1)
      · have hLeft : x ∈ L := ⟨hleft, hx.2⟩
        have hRight : x ∉ R := fun hr => by
          have hr' : x 2 ∈ Ioo (v - 1) v := hr.1
          linarith only [hleft.2, hr'.1, hGap]
        rw [cutoffSlope, ite_eq_left hleft, indicator_of_mem hLeft, indicator_of_notMem hRight,
          one_mul, sub_zero]
      · have hLeft : x ∉ L := fun hxl => hleft hxl.1
        rw [cutoffSlope, ite_eq_right hleft, indicator_of_notMem hLeft]
        by_cases hright : x 2 ∈ Ioo (v - 1) v
        · have hRight : x ∈ R := ⟨hright, hx.2⟩
          rw [ite_eq_left hright, indicator_of_mem hRight, zero_sub, neg_one_mul]
        · have hRight : x ∉ R := fun hxr => hright hxr.1
          rw [ite_eq_right hright, indicator_of_notMem hRight, zero_sub, neg_zero, zero_mul]
    _ = _ := by
      rw [integral_sub hfL hfR, integral_indicator hL, integral_indicator hR,
        Measure.restrict_restrict_of_subset hBL, Measure.restrict_restrict_of_subset hBR]

end DropFormation.Manuscript.AppC.Lemma02EnergyGeometry
