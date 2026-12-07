import DropFormation.Manuscript.AppF.Lemma02Envelope
import DropFormation.Manuscript.AppF.Lemma02ChartGrowth
import DropFormation.Manuscript.AppF.Lemma02LabelExpansion

/-!
# Using the bootstrap shape bounds in Lemma F.2

The signed inverse chart supplies the profile-height comparison. The
ordinary shape jets and the axial Jacobian supply the normalized Eulerian
jets. The remaining part of Lemma F.2 is the time and envelope calculation.
-/

namespace DropFormation.Manuscript.AppF.Lemma02ChartBridge

open Set MeasureTheory Similarity Lemma03
open scoped Interval

noncomputable section

/-- Chart data and the four ordinary shape bounds used in the proof of F.2.
Here `X` and `ζ` are evaluated at Eulerian points, while `shape` is a
function of the normalized label and `inverse` is a function of the signed label. -/
structure NeckShapeChart (δ : ℝ) (hδ : 2 < δ) (D m l : ℝ)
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
  signed_profile : ∀ z ∈ neck, X z = profile δ hδ (signed z)
  inverse_continuity : ∀ z ∈ neck, ContinuousOn inverse [[0, signed z]]
  inverse_slope : ∀ z ∈ neck, ∀ r ∈ [[0, signed z]],
    DifferentiableAt ℝ inverse r ∧ (1/4 : ℝ) ≤ deriv inverse r
  shape_bounds : ∀ z ∈ neck, ∀ i : Fin 4,
    |iteratedDeriv (i.val+1) shape (ζ z)| ≤
      D * shape (ζ z) / (Real.sqrt (1 + (ζ z)^2))^(i.val+1)

/-- Profile growth and actual Eulerian jets from the shape inequalities. -/
theorem neck_estimates_of_chart (δ : ℝ) (hδ : 2 < δ) (D : ℝ) :
    ∃ P > (0 : ℝ), ∃ N ≥ (1 : ℝ),
      ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
      ContDiff ℝ 4 h → 0 < m → 0 < l → NeckShapeChart δ hδ D m l h X ζ neck →
      (∀ z ∈ neck, 0 < X z ∧ h z = m * X z ∧
        (X z)^δ ≤ P * Real.sqrt (1 + (ζ z)^2)) ∧
      (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet h j z| ≤ N * (h z ^ 3 / (l * Real.sqrt (1 + (ζ z)^2))) ^ j) := by
  obtain ⟨P, hP, hProfile⟩ := Lemma02ChartGrowth.profile_height_of_signed_slope δ hδ
  obtain ⟨N, hN, hJet⟩ := Lemma02LabelExpansion.neck_bound_of_shapeDerivatives D
  refine ⟨P, hP, N, hN, ?_⟩
  intro h X ζ neck m l hh hm hl C
  constructor
  · intro z hz
    have hs := C.normalized_in_domain z hz
    have hGraph := C.graph (ζ z) hs
    have hPos := C.shape_positive (ζ z) hs
    rw [C.axial_label z hz, C.normalized_shape z hz] at hGraph
    rw [C.normalized_shape z hz] at hPos
    refine ⟨hPos, hGraph, ?_⟩
    rw [C.signed_profile z hz, ← C.signed_label z hz]
    exact hProfile C.inverse (C.signed z) C.inverse_center (C.inverse_continuity z hz)
      (C.inverse_slope z hz)
  · intro z hz j hj hj₄
    have hs := C.normalized_in_domain z hz
    have hW : 0 < Real.sqrt (1 + (ζ z)^2) := Real.sqrt_pos.mpr (by positivity)
    have h := hJet C.open_domain hh C.shape_smooth hm hl C.shape_positive C.graph
      C.axial_jacobian j (ζ z) (Real.sqrt (1 + (ζ z)^2)) hj hj₄ hs hW (C.shape_bounds z hz)
    simpa only [C.axial_label z hz] using h

set_option maxHeartbeats 800000 in
/-- All three numbered envelope estimates and the neck comparison in F.2.
The ordinary shape bounds are the chart bounds established upstream in
Appendix F. -/
theorem result_of_bootstrapShape {δ χ D cLow cHigh B b U K : ℝ}
    (hδ : 2 < δ) (hδHigh : δ < 9/4)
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
      NeckShapeChart δ hδ D (m σ) (l σ) h X ζ neck →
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
  obtain ⟨P, hP, N, hN, hNeck⟩ := neck_estimates_of_chart δ hδ D
  obtain ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, hF2⟩ :=
    Lemma02.result_of_normalizedNeckJets (χ := χ) hδ hδHigh hcLow hcHigh hP hN hB hb hU hK
  refine ⟨Cσ, hCσ, ε₀, hε₀, C₄, hC₄, ?_⟩
  intro h X ζ m l p M₁ neck sep σ ε
  dsimp only
  intro hh hpos hε hεHi hσ hm hl hmc hlc hmlog hllog hp hM₁ hPB hMB hi
    hChart hEx hJetEx hSep hPair
  have hs : σ ∈ Icc (0 : ℝ) σ := ⟨hσ, le_rfl⟩
  obtain ⟨hShape, hJet⟩ := hNeck h X ζ neck (m σ) (l σ) hh (hm σ hs) (hl σ hs) hChart
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  exact hF2 h X ζ m l p M₁ neck sep σ ε hh1 hpos hε hεHi hσ hm hl hmc hlc hmlog hllog
    hp hM₁ hPB hMB hi hShape hJet hEx hJetEx hSep hPair

/-- The screened estimate (boot:weighted) derived from the first-jet bound,
with the full exponent range used in the Stokes closure. -/
theorem screened_envelope_weight {h : ℝ → ℝ} {A ω μ r : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (hA : 0 ≤ A) (hω : 0 ≤ ω)
    (hμ : 20 * ω * A ≤ μ) (hr : 0 < r) (hr₅ : r ≤ 5)
    (hslope : ∀ x, |deriv h x| ≤ envelope A ω (h x)) (x y : ℝ) :
    Real.exp (-μ * naturalDistance h x y / 4) * (envelope A ω (h x)) ^ r ≤
      (envelope A ω (h y)) ^ r := by
  let w := fun z => envelope A ω (h z)
  let d := naturalDistance h x y
  have hW0 (z : ℝ) : 0 ≤ w z :=
    mul_nonneg hA (Real.rpow_nonneg (le_min zero_le_one (hpos z).le) _)
  have hAω : 0 ≤ ω * A := mul_nonneg hω hA
  have hDeriv (z : ℝ) : |deriv h z| ≤ A :=
    (hslope z).trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one (le_min zero_le_one (hpos z).le) (min_le_left _ _) hω))
  have hμ' : 8 * ω * A ≤ 2 * μ / r := by
    apply (le_div_iff₀ hr).2
    nlinarith [mul_le_mul_of_nonneg_left hr₅ hAω]
  have h := FrameWeight.screened_envelope (ρ := 1) hh hpos hDeriv
    zero_lt_one hω hA hμ' x y
  dsimp only at h
  simp only [one_mul] at h
  change Real.exp (-(2 * μ / r) * d / 4) * w x ^ 2 ≤ w y ^ 2 at h
  have hPow (z : ℝ) : (w z ^ (2 : ℕ)) ^ (r/2) = w z ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hW0 z), Nat.cast_ofNat]
    congr 1
    ring
  have hRaised := Real.rpow_le_rpow
    (mul_nonneg (Real.exp_nonneg _) (sq_nonneg (w x))) h (by positivity : 0 ≤ r/2)
  rw [Real.mul_rpow (Real.exp_nonneg _) (sq_nonneg _), ← Real.exp_mul, hPow x, hPow y] at hRaised
  have hExp : -(2 * μ / r) * d / 4 * (r/2) = -μ * d / 4 := by
    field_simp [hr.ne']
  rw [hExp] at hRaised
  exact hRaised


end

end DropFormation.Manuscript.AppF.Lemma02ChartBridge
