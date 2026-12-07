import DropFormation.Definitions.MainStatement
import DropFormation.Manuscript.S08.PhysicalEvolutionDilation
import DropFormation.Manuscript.S08.SobolevDilation

/-!
# Passage from the normalized to the physical pinch-off statement

For each Sobolev order the normalized result may use its own source period.
The dilation sends its positive open data to the physical period and sends the
single graph and singular time to a single graph and time for all Hölder orders.
-/

namespace DropFormation.Manuscript.S08.PhysicalPinchOff

open Filter Set
open scoped Topology
open ParameterDilation AsymptoticDilation LittleHolderDilation PhysicalEvolutionDilation SobolevDilation

/-- The open-data conclusion of Theorem 1.1 at one Sobolev exponent. -/
def PinchOffAtRegularity {L : ℝ} [Fact (0 < L)] (η γ δ : ℝ) (Φ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ U : Set (PeriodicSobolev L s), IsOpen U ∧ U.Nonempty ∧
    ∀ f ∈ U,
      (∀ z, 0 < f.continuousProfile z) ∧
      ∃ (T : ℝ) (h : ℝ → AddCircle L → ℝ), 0 < T ∧
        (∀ α ∈ Ioo (0 : ℝ) 1,
          IsPositiveStokesEvolution η γ α T f.continuousProfile h ∧
          IsUniqueMaximalStokesEvolution η γ α T f.continuousProfile h) ∧
        IsSmoothPositiveTime h T ∧ HasPinchRate h δ γ η T ∧
        ∃ (zStar : AddCircle L) (scale : ℝ), 0 < scale ∧
          HasSimilarityLimit h Φ δ γ η T zStar scale ∧
          HasSmoothExteriorLimit h T zStar

private theorem pinchOffAtRegularity_period_congr {P Q : ℝ} [Fact (0 < P)] [Fact (0 < Q)]
    {η γ δ s : ℝ} {Φ : ℝ → ℝ} (e : P = Q) (h : @PinchOffAtRegularity P _ η γ δ Φ s) :
    @PinchOffAtRegularity Q _ η γ δ Φ s := by
  cases e
  exact h

/-- The positive, open set and all conclusions at one Sobolev order dilate to
positive physical viscosity and surface tension. -/
theorem pinchOffAtRegularity_scaled {a L η γ δ s : ℝ} [Fact (0 < L)] [Fact (0 < a * L)]
    (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ) (hs : 1 ≤ s) {Φ : ℝ → ℝ}
    (hn : @PinchOffAtRegularity L _ 1 1 δ Φ s) :
    @PinchOffAtRegularity (a * L) _ η γ δ Φ s := by
  obtain ⟨U, hOpen, hNonempty, hU⟩ := hn
  have hL : 0 < L := Fact.out
  let E := sobolevDilation ha (rfl : a * L = a * L) (zero_le_one.trans hs)
  have hImage := sobolevDilation_preserves_positive_open ha (rfl : a * L = a * L) hs
    hOpen hNonempty (fun f hf ↦ (hU f hf).1)
  change IsOpen (E '' U) ∧ (E '' U).Nonempty ∧ ∀ g ∈ E '' U, ∀ x, 0 < g.continuousProfile x at hImage
  refine ⟨E '' U, hImage.1, hImage.2.1, ?_⟩
  rintro g ⟨f, hf, rfl⟩
  obtain ⟨_, T, h, hT, hEvolution, hSmooth, hRate, z, scale, hscale, hProfile, hExterior⟩ := hU f hf
  have hfScaled : ((E f).continuousProfile : AddCircle (a * L) → ℝ) =
      scaledRadius ha hL f.continuousProfile := sobolevDilation_profile_eq_scaledRadius ha hs f
  let ν := γ / η
  have hν : 0 < ν := div_pos hγ hη
  refine ⟨hImage.2.2 (E f) (mem_image_of_mem E hf), physicalPinchTime a ν T,
    scaledEvolution ha hL ν h, mul_pos (div_pos ha hν) hT, ?_,
    isSmoothPositiveTime_scaled ha hL hν hSmooth, ?_, ?_⟩
  · intro α hα
    rw [hfScaled]
    obtain ⟨he, hu⟩ := hEvolution α hα
    exact ⟨isPositiveStokesEvolution_scaled ha hL hη hγ he,
      isUniqueMaximalStokesEvolution_scaled ha hL hη hγ hu⟩
  · have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨v, _, _, _, _, _, hv, _⟩ := (hEvolution _ hhalf).1.2.2.1
    refine hasPinchRate_scaled ha hL hη hγ ?_ hRate
    have hgt : ∀ᶠ t : ℝ in 𝓝[<] T, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds hT)
    filter_upwards [hgt, self_mem_nhdsWithin (s := Iio T)] with t ht0 htT
    rw [← (hv t ⟨ht0.le, htT⟩).1]
    exact isQuotientMap_quotient_mk'.continuous_iff.mpr (v t).val.property.1.continuous
  · exact ⟨(contractCircle ha hL).symm z, physicalSimilarityScale a ν (Similarity.beta δ) scale,
      mul_pos (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hν _)) hscale,
      hasSimilarityLimit_scaled ha hL hη hγ hProfile,
      hasSmoothExteriorLimit_scaled ha hL hη hγ hExterior⟩

/-- The physical conclusion at a prescribed period follows even when the
normalized source period depends on the Sobolev order. -/
theorem pinchOffConclusion_of_normalizedAt {L η γ δ : ℝ} [Fact (0 < L)]
    (hη : 0 < η) (hγ : 0 < γ) {Φ : ℝ → ℝ}
    (hn : ∀ s : ℝ, 12 ≤ s → ∃ (P : ℝ) (hP : 0 < P),
      @PinchOffAtRegularity P ⟨hP⟩ 1 1 δ Φ s) : PinchOffConclusion (L := L) η γ δ Φ := by
  intro s hs
  obtain ⟨P, hP, hdata⟩ := hn s hs
  have hL : 0 < L := Fact.out
  let a := L / P
  have ha : 0 < a := div_pos hL hP
  let : Fact (0 < P) := ⟨hP⟩
  let : Fact (0 < a * P) := ⟨mul_pos ha hP⟩
  have e : a * P = L := div_mul_cancel₀ L hP.ne'
  have hScaled := pinchOffAtRegularity_scaled ha hη hγ ((by norm_num : (1 : ℝ) ≤ 12).trans hs) hdata
  exact pinchOffAtRegularity_period_congr e hScaled

end DropFormation.Manuscript.S08.PhysicalPinchOff
