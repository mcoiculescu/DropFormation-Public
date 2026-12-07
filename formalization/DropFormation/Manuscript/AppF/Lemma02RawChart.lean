import DropFormation.Manuscript.AppF.Lemma02ChartBridge
import DropFormation.Manuscript.AppF.Lemma02CoreShape
import DropFormation.Manuscript.AppF.Lemma02OuterShape

/-!
# The provisional neck hypotheses for the F.2 estimates

The cutoff in the signed coordinate overlaps the fixed normalized core.
The normalized shape estimate uses the core bounds in this overlap and the
weighted inverse-chart bounds on the remaining two branches.
-/

namespace DropFormation.Manuscript.AppF.Lemma02RawChart

open Set Filter Similarity Lemma02ChartBridge
open scoped Interval Topology

noncomputable section

/-- The core and signed-branch hypotheses of the bootstrap, in the coordinates
of a single time slice. The raw normalized profile and signed inverse chart
agree with the selected scalar profile where the latter is used. -/
structure ProvisionalNeckChart (δ : ℝ) (hδ : 2 < δ) (ζc xstar V m l : ℝ)
    (h X ζ : ℝ → ℝ) (neck : Set ℝ) where
  axial : ℝ → ℝ
  shape : ℝ → ℝ
  signed : ℝ → ℝ
  inverse : ℝ → ℝ
  domain : Set ℝ
  open_domain : IsOpen domain
  shape_smooth : ContDiff ℝ 4 shape
  shape_positive : ∀ s ∈ domain, 0 < shape s
  graph : ∀ s ∈ domain, h (axial s) = m * shape s
  axial_jacobian : ∀ s ∈ domain, HasDerivAt axial (l / (m * shape s)^2) s
  inverse_center : inverse 0 = 0
  normalized_in_domain : ∀ z ∈ neck, ζ z ∈ domain
  axial_label : ∀ z ∈ neck, axial (ζ z) = z
  normalized_shape : ∀ z ∈ neck, shape (ζ z) = X z
  signed_label : ∀ z ∈ neck, inverse (signed z) = ζ z
  signed_profile : ∀ z ∈ neck, (shape ∘ inverse) =ᶠ[𝓝 (signed z)] profile δ hδ
  inverse_smooth : ∀ z ∈ neck, ∀ r ∈ [[0, signed z]], ContDiffAt ℝ 4 inverse r
  inverse_slope : ∀ z ∈ neck, ∀ r ∈ [[0, signed z]], (1/4 : ℝ) ≤ deriv inverse r ∧ deriv inverse r ≤ 4
  inverse_jet_bounds : ∀ z ∈ neck, ζc / 16 ≤ |signed z| → ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    |iteratedDeriv j inverse (signed z)| ≤ 2*V / (Real.sqrt (1+(signed z)^2))^(j-1)
  shape_center_first : iteratedDeriv 1 shape 0 = 0
  shape_center_second : iteratedDeriv 2 shape 0 = iteratedDeriv 2 (profile δ hδ) 0
  core_bounds : ∀ s, |s| ≤ ζc →
    |iteratedDeriv 3 shape s| ≤ 2*xstar ∧ |iteratedDeriv 4 shape s| ≤ 2*xstar

/-- Derive the ordinary shape bounds used by the F.2 chart bridge directly
from the two provisional derivative estimates in the bootstrap. -/
theorem shape_chart_of_provisional_bounds (δ : ℝ) (hδ : 2 < δ)
    {ζc xstar V : ℝ} (hζc : 0 < ζc) (hζc₁ : ζc ≤ 1) (hxstar : 0 ≤ xstar) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
      ProvisionalNeckChart δ hδ ζc xstar V m l h X ζ neck →
      Nonempty (NeckShapeChart δ hδ C m l h X ζ neck) := by
  obtain ⟨Cout, hCout, hOuter⟩ := Lemma02OuterShape.outer_shape_of_signed_bounds δ hδ V hV
  let K := |iteratedDeriv 2 (profile δ hδ) 0| + 2*xstar
  let C := max (16*K) Cout
  have hKC : 16*K ≤ C := le_max_left _ _
  have hOutC : Cout ≤ C := le_max_right _ _
  refine ⟨C, hCout.trans_le hOutC, ?_⟩
  intro h X ζ neck m l U
  have hCtd (z : ℝ) (hz : z ∈ neck) :
      ContinuousOn U.inverse [[0,U.signed z]] :=
    fun r hr => (U.inverse_smooth z hz r hr).continuousAt.continuousWithinAt
  have hDiff (z : ℝ) (hz : z ∈ neck) :
      ∀ r ∈ [[0,U.signed z]], DifferentiableAt ℝ U.inverse r :=
    fun r hr => (U.inverse_smooth z hz r hr).differentiableAt (by norm_num)
  have hYF (z : ℝ) (hz : z ∈ neck) :
      U.shape (ζ z) = profile δ hδ (U.signed z) := by
    have hEq := (U.signed_profile z hz).eq_of_nhds
    change U.shape (U.inverse (U.signed z)) = profile δ hδ (U.signed z) at hEq
    simpa only [U.signed_label z hz] using hEq
  refine ⟨{
    axial := U.axial
    shape := U.shape
    signed := U.signed
    inverse := U.inverse
    domain := U.domain
    open_domain := U.open_domain
    shape_smooth := U.shape_smooth
    shape_positive := U.shape_positive
    graph := U.graph
    axial_jacobian := U.axial_jacobian
    inverse_center := U.inverse_center
    normalized_in_domain := U.normalized_in_domain
    axial_label := U.axial_label
    normalized_shape := U.normalized_shape
    signed_label := U.signed_label
    signed_profile := fun z hz => (U.normalized_shape z hz).symm.trans (hYF z hz)
    inverse_continuity := hCtd
    inverse_slope := fun z hz r hr => ⟨hDiff z hz r hr, (U.inverse_slope z hz r hr).1⟩
    shape_bounds := ?_
  }⟩
  intro z hz j
  have hj : 1 ≤ j.val+1 := by omega
  have hj₄ : j.val+1 ≤ 4 := j.isLt
  have hY₁ : 1 ≤ U.shape (ζ z) := by
    rw [hYF z hz]
    exact one_le_profile δ hδ _
  have hY₀ : 0 ≤ U.shape (ζ z) := zero_le_one.trans hY₁
  have hW : 0 < Real.sqrt (1+(ζ z)^2) := Real.sqrt_pos.mpr (by positivity)
  by_cases hCore : |ζ z| ≤ ζc
  · have hCenter : |iteratedDeriv 2 U.shape 0| + 2*xstar ≤ K := by
      exact le_of_eq (by rw [U.shape_center_second])
    have hBd := Lemma02CoreShape.core_shape_derivatives U.shape_smooth hζc.le hζc₁
      (by positivity : 0 ≤ 2*xstar) hCenter U.shape_center_first U.core_bounds
      (ζ z) hCore hY₁ (j.val+1) hj hj₄
    exact hBd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hY₀)
      (pow_nonneg hW.le _))
  · have hScope : U.signed z ∈ [[0,U.signed z]] := right_mem_uIcc
    have hLoc := U.inverse_smooth z hz _ hScope
    have hYL : ContDiffAt ℝ 4 U.shape (U.inverse (U.signed z)) := U.shape_smooth.contDiffAt
    have hSlopeCut := U.inverse_slope z hz (U.signed z) hScope
    have hAbs := Lemma02OuterShape.inverse_slope_label_bound U.inverse_center (hCtd z hz)
      (fun r hr => ⟨hDiff z hz r hr,
        (by norm_num : (0 : ℝ) ≤ 1/4).trans (U.inverse_slope z hz r hr).1,
        (U.inverse_slope z hz r hr).2⟩)
    have hCut : ζc/16 ≤ |U.signed z| := by
      by_contra! hBad
      rw [U.signed_label z hz] at hAbs
      exact hCore (by linarith)
    have hBd := hOuter hYL hLoc (U.signed_profile z hz) hSlopeCut.1 hSlopeCut.2 hAbs
      (U.inverse_jet_bounds z hz hCut) (j.val+1) hj hj₄
    rw [U.signed_label z hz] at hBd
    exact hBd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hOutC hY₀)
      (pow_nonneg hW.le _))

end

end DropFormation.Manuscript.AppF.Lemma02RawChart

namespace DropFormation.Manuscript.AppF.Lemma02

open Set MeasureTheory Lemma03 Lemma02RawChart
open scoped Interval

noncomputable section

set_option maxHeartbeats 800000 in
/-- The F.2 envelope bounds from the provisional core, signed-branch,
and whole-period bootstrap inequalities. -/
theorem result_on_lift {δ χ ζc xstar V cLow cHigh B b U K : ℝ}
    (hδ : 2 < δ) (hδHigh : δ < 9/4)
    (hζc : 0 < ζc) (hζc₁ : ζc ≤ 1) (hxstar : 0 ≤ xstar) (hV : 0 ≤ V)
    (hcLow : 0 < cLow) (hcHigh : 0 < cHigh)
    (hB : 1 ≤ 2 * B) (hb : 0 < b) (hU : 1 ≤ U) (hK : 0 ≤ K) :
    let ω := 3 - δ
    let α := (1/2 : ℝ)
    let κ := 4 + α
    let q := 4 * ω - δ * α
    ∃ Cσ ≥ (1 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ C₄ ≥ (0 : ℝ),
      ∀ (h X ζ m l p M₁ : ℝ → ℝ) (neck : Set ℝ) (sep : ℝ → ℝ → ℝ) (σ ε : ℝ),
      let w := fun z => envelope (Cσ * ε) ω (h z)
      ContDiff ℝ 4 h → (∀ z, 0 < h z ∧ h z ≤ U) →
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
      (∀ x y, 0 ≤ sep x y ∧ sep x y ≤ Lemma02.labelLength h x y) →
      (∀ x y, |jet h 4 x - jet h 4 y| ≤
        2*K * ε^κ * ((h x + h y)/2)^q * (sep x y)^α) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z)^j) ∧
      (∀ x y, |(w x)⁻¹ - (w y)⁻¹| ≤ ω * naturalDistance h x y) ∧
      (∀ x y, naturalDistance h x y ≤ 2 → |jet h 4 x - jet h 4 y| ≤
        C₄ * (w x)^κ * (naturalDistance h x y)^α) ∧
      (∀ z ∈ neck, (cLow * Real.exp (-((δ-1)*(3/20)+1/2))) * ε * (h z)^ω ≤
          (m σ ^ 3 / l σ) * (X z)^ω ∧
        (m σ ^ 3 / l σ) * (X z)^ω ≤
          (cHigh * Real.exp ((δ-1)*(3/20)+1/2)) * ε * (h z)^ω ∧
        w z ≤ (Cσ / (cLow * Real.exp (-((δ-1)*(3/20)+1/2)))) * ((m σ ^ 3 / l σ) * (X z)^ω)) := by
  obtain ⟨D, _, hOrdinary⟩ := shape_chart_of_provisional_bounds δ hδ hζc hζc₁ hxstar hV
  obtain ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, hF2⟩ :=
    Lemma02ChartBridge.result_of_bootstrapShape (χ := χ) (D := D)
      hδ hδHigh hcLow hcHigh hB hb hU hK
  refine ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, ?_⟩
  intro h X ζ m l p M₁ neck sep σ ε
  dsimp only
  intro hh hpos hε hεHi hσ hm hl hmc hlc hmlog hllog hp hM₁ hPB hMB hi
    hProvisional hEx hJetEx hSep hPair
  obtain ⟨hChart⟩ := hOrdinary h X ζ neck (m σ) (l σ) hProvisional
  exact hF2 h X ζ m l p M₁ neck sep σ ε hh hpos hε hεHi hσ hm hl hmc hlc hmlog hllog
    hp hM₁ hPB hMB hi hChart hEx hJetEx hSep hPair

end

end DropFormation.Manuscript.AppF.Lemma02
