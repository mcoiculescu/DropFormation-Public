import DropFormation.Manuscript.AppF.Lemma02RawChart
import DropFormation.Manuscript.AppF.Lemma02Periodic

/-!
# Lemma F.2

The radius envelope on the periodic tube, with natural arc length and
shorter volume-label separation.
-/

namespace DropFormation.Manuscript.AppF.Lemma02

open Set MeasureTheory Lemma03 Lemma02RawChart Lemma02Periodic

noncomputable section

/-- The provisional core, signed-branch and whole-period bounds give the
envelope and its increment estimates uniformly in the stage and tube scales. -/
theorem result {δ χ ζc xstar V cLow cHigh B b U K : ℝ}
    (hδ : 2 < δ) (hδHigh : δ < 9/4)
    (hζc : 0 < ζc) (hζc₁ : ζc ≤ 1) (hxstar : 0 ≤ xstar) (hV : 0 ≤ V)
    (hcLow : 0 < cLow) (hcHigh : 0 < cHigh)
    (hB : 1 ≤ 2 * B) (hb : 0 < b) (hU : 1 ≤ U) (hK : 0 ≤ K) :
    let ω := 3 - δ
    let α := (1/2 : ℝ)
    let κ := 4 + α
    let q := 4 * ω - δ * α
    ∃ Cσ ≥ (1 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ C₄ ≥ (0 : ℝ),
      ∀ {L S : ℝ} (hL : 0 < L) (h X ζ m l p M₁ label : ℝ → ℝ) (neck : Set ℝ) (σ ε : ℝ),
      let w := fun z => envelope (Cσ * ε) ω (h z)
      let d := circleNaturalDistance hL h
      let sep := fun x y => dist (label x : AddCircle S) (label y : AddCircle S)
      ContDiff ℝ 4 h → Function.Periodic h L → (∀ z, 0 < h z ∧ h z ≤ U) →
      (∀ z, HasDerivAt label (h z ^ 2) z) →
      0 < ε → ε ≤ ε₀ → 0 ≤ σ →
      (∀ t ∈ Icc 0 σ, 0 < m t) → (∀ t ∈ Icc 0 σ, 0 < l t) →
      ContinuousOn m (Icc 0 σ) → ContinuousOn l (Icc 0 σ) →
      (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t) →
      (∀ t ∈ Ioo 0 σ,
        HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t) →
      IntervalIntegrable p volume 0 σ → IntervalIntegrable M₁ volume 0 σ →
      (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3/20 →
      (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1/2 →
      (cLow * ε ≤ m 0 ^ δ / l 0 ∧ m 0 ^ δ / l 0 ≤ cHigh * ε) →
      ProvisionalNeckChart δ hδ ζc xstar V (m σ) (l σ) h X ζ neck →
      (∀ z ∉ neck, b ≤ h z) →
      (∀ z ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ 2 * B * ε ^ j) →
      (∀ x y, |jet h 4 x - jet h 4 y| ≤
        2*K * ε^κ * ((h x + h y)/2)^q * (sep x y)^α) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z)^j) ∧
      (∀ x y, |(w x)⁻¹ - (w y)⁻¹| ≤ ω * d x y) ∧
      (∀ x y, d x y ≤ 2 → |jet h 4 x - jet h 4 y| ≤ C₄ * (w x)^κ * (d x y)^α) ∧
      (∀ z ∈ neck, (cLow * Real.exp (-((δ-1)*(3/20)+1/2))) * ε * (h z)^ω ≤
          (m σ ^ 3 / l σ) * (X z)^ω ∧
        (m σ ^ 3 / l σ) * (X z)^ω ≤
          (cHigh * Real.exp ((δ-1)*(3/20)+1/2)) * ε * (h z)^ω ∧
        w z ≤ (Cσ / (cLow * Real.exp (-((δ-1)*(3/20)+1/2)))) * ((m σ ^ 3 / l σ) * (X z)^ω)) ∧
      (∀ μ r : ℝ, 20 * ω * Cσ * ε ≤ μ → 0 < r → r ≤ 5 →
        ∀ x y, Real.exp (-μ * d x y / 4) * (w x)^r ≤ (w y)^r) := by
  obtain ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, hLift⟩ := result_on_lift (χ := χ)
    hδ hδHigh hζc hζc₁ hxstar hV hcLow hcHigh hB hb hU hK
  refine ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, ?_⟩
  intro L S hL h X ζ m l p M₁ label neck σ ε
  dsimp only
  intro hh hPer hPos hLabel hε hεHi hσ hm hl hmc hlc hmlog hllog hp hM₁ hPB hMB hi
    hChart hEx hJetEx hPair
  let sep := fun x y => dist (label x : AddCircle S) (label y : AddCircle S)
  obtain ⟨hJet, hSlow, hHolder, hNeck⟩ := hLift h X ζ m l p M₁ neck sep σ ε hh hPos
    hε hεHi hσ hm hl hmc hlc hmlog hllog hp hM₁ hPB hMB hi hChart hEx hJetEx
    (labelDistance_bounds hh.continuous hLabel) hPair
  obtain ⟨hCircleSlow, hCircleHolder⟩ := circle_envelope_bounds hL hPer hSlow hHolder
  refine ⟨hJet, hCircleSlow, hCircleHolder, hNeck, ?_⟩
  intro μ r hμ hr hr₅ x y
  apply screened_circle_envelope (ω := 3 - δ) (μ := μ) (r := r)
    hL (hh.of_le (by norm_num)) hPer (fun z => (hPos z).1)
    (mul_nonneg (zero_le_one.trans hCσ) hε.le) (by linarith only [hδHigh])
    (by simpa only [mul_assoc] using hμ) hr hr₅ _ x y
  intro z
  simpa [jet] using hJet z 1 (by norm_num) (by norm_num)

end

end DropFormation.Manuscript.AppF.Lemma02
