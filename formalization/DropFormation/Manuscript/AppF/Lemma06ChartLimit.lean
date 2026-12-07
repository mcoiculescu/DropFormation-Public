import DropFormation.Manuscript.AppF.Lemma05Minimizer
import DropFormation.Manuscript.S03.ProfileRegularity

/-!
# Limits in the signed chart in Lemma F.6

The height gap places the limiting minimum in the interior of the neck.
The signed chart converges on the whole closed neck, and both normalized
secant bounds survive the limit.
-/

namespace DropFormation.Manuscript.AppF.Lemma06ChartLimit

open Filter Set Similarity
open scoped Topology
open DropFormation.Manuscript.AppF.Lemma05Minimizer (labelCurvature)

/-- The signed height coordinate about the current minimum. -/
noncomputable def signedChart (δ center normalizedHeight s : ℝ) : ℝ :=
  if s < center then -heightCoordinate δ normalizedHeight else heightCoordinate δ normalizedHeight

theorem signedChart_at_minimum (δ center : ℝ) : signedChart δ center 1 center = 0 := by
  simp [signedChart, heightCoordinate_one]

theorem tendsto_signedChart {δ : ℝ} (hδ : 2 < δ) {l : Filter ℝ} {center x : ℝ → ℝ}
    {center₀ x₀ s : ℝ} (hc : Tendsto center l (𝓝 center₀)) (hx : Tendsto x l (𝓝 x₀))
    (hCenter : s = center₀ → x₀ = 1)
    (hNonneg : ∀ᶠ t in l, 1 ≤ x t) :
    Tendsto (fun t => signedChart δ (center t) (x t) s) l (𝓝 (signedChart δ center₀ x₀ s)) := by
  have hHeight := ((continuous_heightCoordinate hδ).tendsto x₀).comp hx
  rcases lt_trichotomy s center₀ with hs | hs | hs
  · have hLt : ∀ᶠ t in l, s < center t := tendsto_const_nhds.eventually_lt hc hs
    rw [signedChart, ite_eq_left hs]
    exact hHeight.neg.congr' (hLt.mono (fun t ht => by simp [signedChart, ht]))
  · subst s
    have hxOne := hCenter rfl
    rw [hxOne, heightCoordinate_one] at hHeight
    rw [hxOne, signedChart_at_minimum]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hHeight.congr' ?_
    filter_upwards [hNonneg] with t ht
    by_cases h : center₀ < center t <;>
      simp [signedChart, h, Real.norm_eq_abs, abs_of_nonneg (heightCoordinate_nonneg_wide
        (one_lt_two.trans hδ) ht)]
  · have hLt : ∀ᶠ t in l, center t < s := hc.eventually_lt tendsto_const_nhds hs
    rw [signedChart, ite_eq_right hs.not_gt]
    exact hHeight.congr' (hLt.mono (fun t ht => by simp [signedChart, ht.not_gt]))

/-- The limiting height is the minimum and the exterior gap stays positive. -/
theorem limit_minimum_inside {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    {t₀ center₀ m₀ gap : ℝ} {P K : Set ℝ} (hP : IsClosed P) (hCenters : ∀ᶠ t in l, center t ∈ P)
    (ht : Tendsto id l (𝓝 t₀)) (hc : Tendsto center l (𝓝 center₀)) (hm : Tendsto m l (𝓝 m₀))
    (hHeight : ContinuousAt (fun p : ℝ × ℝ => H p.1 p.2) (t₀, center₀))
    (hFixed : ∀ s ∈ P, Tendsto (fun t => H t s) l (𝓝 (H t₀ s)))
    (hMinimum : ∀ᶠ t in l, H t (center t) = m t ∧ ∀ s ∈ P, m t ≤ H t s)
    (hGap : 0 < gap) (hExterior : ∀ᶠ t in l, ∀ s ∈ P \ interior K, m t + gap ≤ H t s) :
    H t₀ center₀ = m₀ ∧ center₀ ∈ interior K ∧
      (∀ s ∈ P, m₀ ≤ H t₀ s) ∧ ∀ s ∈ P \ interior K, m₀ + gap ≤ H t₀ s := by
  have hComposed := hHeight.tendsto.comp (ht.prodMk_nhds hc)
  have hCenterEq : H t₀ center₀ = m₀ :=
    tendsto_nhds_unique (hComposed.congr' (hMinimum.mono (fun _ h => h.1))) hm
  have hOutside (s : ℝ) (hs : s ∈ P \ interior K) : m₀ + gap ≤ H t₀ s :=
    le_of_tendsto_of_tendsto (hm.add tendsto_const_nhds) (hFixed s hs.1)
      (hExterior.mono fun _ h => h s hs)
  have hInterior : center₀ ∈ interior K := by
    by_contra hc'
    have h := hOutside center₀ ⟨hP.mem_of_tendsto hc hCenters, hc'⟩
    linarith
  exact ⟨hCenterEq, hInterior,
    fun s hs => le_of_tendsto_of_tendsto hm (hFixed s hs) (hMinimum.mono fun _ h => h.2 s hs),
    hOutside⟩

/-- The inverse chart bounds imply the slope bounds for its signed chart,
and those bounds pass pointwise to the limit. -/
theorem limit_chart_secants {Λ : ℝ → ℝ → ℝ} {Λ₀ : ℝ → ℝ} {length : ℝ → ℝ}
    {l : Filter ℝ} [NeBot l] {K : Set ℝ} {a A l₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hl₀ : 0 < l₀) (hl : Tendsto length l (𝓝 l₀))
    (hChart : ∀ s ∈ K, Tendsto (Λ · s) l (𝓝 (Λ₀ s)))
    (hSec : ∀ᶠ t in l, ∀ s ∈ K, ∀ s' ∈ K, s < s' →
      (s' - s) / (A * length t) ≤ Λ t s' - Λ t s ∧
        Λ t s' - Λ t s ≤ (s' - s) / (a * length t)) :
    StrictMonoOn Λ₀ K ∧ ∀ s ∈ K, ∀ s' ∈ K, s < s' →
      (s' - s) / (A * l₀) ≤ Λ₀ s' - Λ₀ s ∧ Λ₀ s' - Λ₀ s ≤ (s' - s) / (a * l₀) := by
  have hBounds (s : ℝ) (hs : s ∈ K) (s' : ℝ) (hs' : s' ∈ K) (hlt : s < s') :
      (s' - s) / (A * l₀) ≤ Λ₀ s' - Λ₀ s ∧ Λ₀ s' - Λ₀ s ≤ (s' - s) / (a * l₀) := by
    have hD := (hChart s' hs').sub (hChart s hs)
    have hUpper : Tendsto (fun t => (s' - s) / (a * length t)) l (𝓝 ((s' - s) / (a * l₀))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hl) (mul_pos ha hl₀).ne'
    have hLower : Tendsto (fun t => (s' - s) / (A * length t)) l (𝓝 ((s' - s) / (A * l₀))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hl) (mul_pos hA hl₀).ne'
    exact ⟨le_of_tendsto_of_tendsto hLower hD (hSec.mono (fun _ h => (h s hs s' hs' hlt).1)),
      le_of_tendsto_of_tendsto hD hUpper (hSec.mono (fun _ h => (h s hs s' hs' hlt).2))⟩
  refine ⟨?_, hBounds⟩
  intro s hs s' hs' hlt
  have hPos : 0 < (s' - s) / (A * l₀) := div_pos (sub_pos.mpr hlt) (mul_pos hA hl₀)
  exact sub_pos.mp (hPos.trans_le (hBounds s hs s' hs' hlt).1)

/-- Passing the normalization of `l` to the limit gives the exact positive
curvature at the limiting minimum. -/
theorem limit_labelCurvature {H : ℝ → ℝ → ℝ} {center m length : ℝ → ℝ}
    {l : Filter ℝ} [NeBot l] {δ t₀ center₀ m₀ l₀ : ℝ} (hδ : 2 < δ)
    (ht : Tendsto id l (𝓝 t₀)) (hc : Tendsto center l (𝓝 center₀))
    (hm : Tendsto m l (𝓝 m₀)) (hl : Tendsto length l (𝓝 l₀))
    (hm₀ : 0 < m₀) (hl₀ : 0 < l₀)
    (hCurvature : ContinuousAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (t₀, center₀))
    (hNorm : ∀ᶠ t in l, 0 < labelCurvature H t (center t) ∧
      length t ^ 2 = m t * deriv (deriv (profile δ hδ)) 0 / labelCurvature H t (center t)) :
    labelCurvature H t₀ center₀ = m₀ * deriv (deriv (profile δ hδ)) 0 / l₀ ^ 2 ∧
      0 < labelCurvature H t₀ center₀ := by
  let κ := deriv (deriv (profile δ hδ)) 0
  have hκ : 0 < κ := by
    dsimp [κ]
    rw [profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hC := hCurvature.tendsto.comp (ht.prodMk_nhds hc)
  have hLaw : ∀ᶠ t in l, labelCurvature H t (center t) * length t ^ 2 = m t * κ := by
    filter_upwards [hNorm] with t h
    rw [mul_comm]
    exact (eq_div_iff h.1.ne').mp h.2
  have hEqual := tendsto_nhds_unique ((hC.mul (hl.pow 2)).congr' hLaw) (hm.mul_const κ)
  have hCurv := (eq_div_iff (pow_ne_zero 2 hl₀.ne')).mpr hEqual
  exact ⟨hCurv, by rw [hCurv]; exact div_pos (mul_pos hm₀ hκ) (pow_pos hl₀ 2)⟩

end DropFormation.Manuscript.AppF.Lemma06ChartLimit
