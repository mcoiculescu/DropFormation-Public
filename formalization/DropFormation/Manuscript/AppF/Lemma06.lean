import DropFormation.Manuscript.AppF.Lemma06Inverse
import DropFormation.Manuscript.AppF.Lemma06Regularity

/-!
# Lemma F.6

The endpoint height supplies the new signed chart. The limiting secant
inequalities and the Taylor factor at the critical label give the
normalized inverse with both slope bounds.
-/

namespace DropFormation.Manuscript.AppF.Lemma06

open Filter Function Set Similarity
open scoped Topology
open DropFormation.Manuscript.AppF.Lemma05Minimizer (labelCurvature)
open DropFormation.Manuscript.AppF.Lemma06ChartLimit

noncomputable section

/-- The signed chart, its normalized inverse, and the two slope bounds
extend to the positive endpoint of evolution. -/
theorem result {H : ℝ → ℝ → ℝ} {center length : ℝ → ℝ}
    {δ t₀ periodLeft period left right center₀ length₀ a A gap : ℝ} (hδ : 2 < δ)
    (hLR : left < right) (ha : 0 < a) (hA : 0 < A) (hGap : 0 < gap)
    (hNeckPeriod : Icc left right ⊆ Icc periodLeft (periodLeft + period))
    (hCenters : ∀ᶠ t in 𝓝[<] t₀, center t ∈ Icc left right)
    (hCenter : Tendsto center (𝓝[<] t₀) (𝓝 center₀))
    (hLength : Tendsto length (𝓝[<] t₀) (𝓝 length₀)) (hLength₀ : 0 < length₀)
    (hHeight : ∀ s : ℝ, ContinuousAt (fun p : ℝ × ℝ => H p.1 p.2) (t₀, s))
    (hPos₀ : 0 < H t₀ center₀) (hSlice : ContDiff ℝ 6 (H t₀))
    (hCurvature : ContinuousAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (t₀, center₀))
    (hMinimum : ∀ᶠ t in 𝓝[<] t₀, 0 < H t (center t) ∧
      ∀ s ∈ Icc periodLeft (periodLeft + period), H t (center t) ≤ H t s)
    (hExterior : ∀ᶠ t in 𝓝[<] t₀, ∀ s ∈ Icc periodLeft (periodLeft + period) \ interior (Icc left right),
      H t (center t) + gap ≤ H t s)
    (hNormalization : ∀ᶠ t in 𝓝[<] t₀, 0 < labelCurvature H t (center t) ∧
      length t ^ 2 = H t (center t) * deriv (deriv (profile δ hδ)) 0 /
        labelCurvature H t (center t))
    (hInverse : let K := Icc left right
      let Λ (t s : ℝ) := signedChart δ (center t) (H t s / H t (center t)) s
      ∀ᶠ t in 𝓝[<] t₀, StrictMonoOn (Λ t) K ∧ ContinuousOn (Λ t) K ∧
        ∃ S : ℝ → ℝ, (∀ s ∈ K, S (Λ t s) = (s - center t) / length t) ∧
          ∀ y ∈ Λ t '' K, ∃ d : ℝ, a ≤ d ∧ d ≤ A ∧ HasDerivWithinAt S d (Λ t '' K) y) :
    let K := Icc left right
    let Λ₀ (s : ℝ) := signedChart δ center₀ (H t₀ s / H t₀ center₀) s
    let J := Λ₀ '' K
    center₀ ∈ interior K ∧
    (∀ s ∈ Icc periodLeft (periodLeft + period), s ≠ center₀ → H t₀ center₀ < H t₀ s) ∧
    labelCurvature H t₀ center₀ = H t₀ center₀ * deriv (deriv (profile δ hδ)) 0 / length₀ ^ 2 ∧
    0 < labelCurvature H t₀ center₀ ∧
    (∀ s ∈ K, Tendsto (fun t => signedChart δ (center t) (H t s / H t (center t)) s)
      (𝓝[<] t₀) (𝓝 (Λ₀ s))) ∧
    (∀ s ∈ K, H t₀ s = H t₀ center₀ * profile δ hδ (Λ₀ s)) ∧
    StrictMonoOn Λ₀ K ∧
    HasDerivAt Λ₀ length₀⁻¹ center₀ ∧
    ∃ Z : ℝ → ℝ, MapsTo Z J K ∧ LeftInvOn Z Λ₀ K ∧ RightInvOn Z Λ₀ J ∧ ContinuousOn Z J ∧
      ContDiffOn ℝ 4 (fun v => (Z v - center₀) / length₀) J ∧
      Z 0 = center₀ ∧ ∀ y ∈ J, ∃ d : ℝ, a ≤ d ∧ d ≤ A ∧
        HasDerivWithinAt (fun v => (Z v - center₀) / length₀) d J y := by
  let K := Icc left right
  let P := Icc periodLeft (periodLeft + period)
  let m (t : ℝ) := H t (center t)
  let m₀ := H t₀ center₀
  let X (s : ℝ) := H t₀ s / m₀
  let Λ (t s : ℝ) := signedChart δ (center t) (H t s / m t) s
  let Λ₀ (s : ℝ) := signedChart δ center₀ (X s) s
  let J := Λ₀ '' K
  have ht : Tendsto id (𝓝[<] t₀) (𝓝 t₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hM : Tendsto m (𝓝[<] t₀) (𝓝 m₀) := (hHeight center₀).tendsto.comp (ht.prodMk_nhds hCenter)
  have hFixed (s : ℝ) : Tendsto (fun t => H t s) (𝓝[<] t₀) (𝓝 (H t₀ s)) :=
    (hHeight s).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hCentersP : ∀ᶠ t in 𝓝[<] t₀, center t ∈ P := hCenters.mono (fun _ ht' => hNeckPeriod ht')
  obtain ⟨_, hc₀, hMin, hOff⟩ := limit_minimum_inside isClosed_Icc hCentersP ht hCenter hM
    (hHeight center₀) (fun s _ => hFixed s) (hMinimum.mono (fun _ ht' => ⟨rfl, ht'.2⟩)) hGap hExterior
  have hCenterK : center₀ ∈ K := interior_subset hc₀
  have hX₀ : X center₀ = 1 := div_self hPos₀.ne'
  have hChart (s : ℝ) (hs : s ∈ K) : Tendsto (Λ · s) (𝓝[<] t₀) (𝓝 (Λ₀ s)) := by
    refine tendsto_signedChart hδ hCenter ((hFixed s).div hM hPos₀.ne') ?_ ?_
    · intro hs₀
      simpa only [X, hs₀] using hX₀
    · exact hMinimum.mono (fun _ h => (le_div_iff₀ h.1).mpr
        (by simpa only [one_mul] using h.2 s (hNeckPeriod hs)))
  have hSec : ∀ᶠ t in 𝓝[<] t₀, ∀ y ∈ K, ∀ z ∈ K, y < z →
      (z - y) / (A * length t) ≤ Λ t z - Λ t y ∧ Λ t z - Λ t y ≤ (z - y) / (a * length t) := by
    filter_upwards [hInverse, hLength.eventually (Ioi_mem_nhds hLength₀)] with t ht' hPosL
    obtain ⟨hMono, hCont, S, hLeft, hDeriv⟩ := ht'
    exact secants_of_normalizedInverse ha hA hPosL hMono hCont hLeft hDeriv
  obtain ⟨hMono, hSec₀⟩ := limit_chart_secants ha hA hLength₀ hLength hChart hSec
  have hΛ₀ : Λ₀ center₀ = 0 := by simp only [Λ₀, hX₀, signedChart_at_minimum]
  have hStrict (s : ℝ) (hsP : s ∈ P) (hs : s ≠ center₀) : H t₀ center₀ < H t₀ s := by
    by_cases hMem : s ∈ K
    · refine lt_of_le_of_ne (hMin s hsP) ?_
      intro heq
      have hOne : X s = 1 := by simp only [X, ← heq, m₀, div_self hPos₀.ne']
      have hZero : Λ₀ s = 0 := by simp [Λ₀, signedChart, hOne, heightCoordinate_one]
      exact hs (hMono.injOn hMem hCenterK (hZero.trans hΛ₀.symm))
    · have h := hOff s ⟨hsP, fun h => hMem (interior_subset h)⟩
      linarith
  have hModel (s : ℝ) (hs : s ∈ K) : H t₀ s = m₀ * profile δ hδ (Λ₀ s) := by
    have hX : 1 ≤ X s := (le_div_iff₀ hPos₀).mpr (by simpa only [one_mul] using hMin s (hNeckPeriod hs))
    have hPos : 0 ≤ heightCoordinate δ (X s) := heightCoordinate_nonneg_wide (one_lt_two.trans hδ) hX
    have hAbs : heightCoordinate δ (X s) = |Λ₀ s| := by
      by_cases hs : s < center₀ <;> simp [Λ₀, signedChart, hs, abs_of_nonneg hPos]
    have hEq := eq_profile_of_heightCoordinate_eq hδ hX hAbs
    exact ((div_eq_iff hPos₀.ne').mp hEq).trans (mul_comm _ _)
  have hCurv := limit_labelCurvature hδ ht hCenter hM hLength hPos₀ hLength₀ hCurvature hNormalization
  have hLocalMin : IsLocalMin (H t₀) center₀ := by
    have hMinP : IsMinOn (H t₀) P center₀ := by
      intro s hs
      exact hMin s hs
    exact hMinP.isLocalMin (mem_of_superset (mem_interior_iff_mem_nhds.mp hc₀) hNeckPeriod)
  have hCritical : deriv X center₀ = 0 := by
    rw [show X = fun s => H t₀ s / m₀ from rfl, deriv_div_const, hLocalMin.deriv_eq_zero, zero_div]
  have hFirst : deriv X = fun s => deriv (H t₀) s / m₀ := funext fun _ => deriv_div_const _
  have hSecond : deriv (deriv X) center₀ = labelCurvature H t₀ center₀ / m₀ := by
    rw [hFirst, deriv_div_const]
    rfl
  have hXX : 0 < deriv (deriv X) center₀ := hSecond.symm ▸ div_pos hCurv.2 hPos₀
  have hXCD : ContDiff ℝ 6 X := hSlice.div_const _
  have hNorm : deriv (deriv X) center₀ = deriv (deriv (profile δ hδ)) 0 / length₀ ^ 2 := by
    rw [hSecond, hCurv.1]
    field_simp [show m₀ ≠ 0 from hPos₀.ne', hLength₀.ne']
  have hCenterDeriv : HasDerivAt Λ₀ length₀⁻¹ center₀ :=
    hasDerivAt_signedChart_normalized_at_minimum hδ (hXCD.of_le (by norm_num))
      hX₀ hCritical hLength₀ hNorm
  have hReg (s : ℝ) (hs : s ∈ K) : ContDiffAt ℝ 4 Λ₀ s := by
    by_cases hs₀ : s = center₀
    · subst s
      exact contDiffAt_signedChart_at_minimum hδ hXCD hX₀ hCritical hXX
    · have hAbove : 1 < X s := (lt_div_iff₀ hPos₀).mpr (by simpa only [one_mul] using hStrict s (hNeckPeriod hs) hs₀)
      exact contDiffAt_signedChart_of_one_lt hδ ((hXCD.of_le (by norm_num)).contDiffAt) hs₀ hAbove
  have hDiff (s : ℝ) (hs : s ∈ K) : DifferentiableAt ℝ Λ₀ s := (hReg s hs).differentiableAt (by norm_num)
  have hNe (s : ℝ) (hs : s ∈ K) : deriv Λ₀ s ≠ 0 := by
    have hLB := (derivative_bounds_of_secants hLR hs (hDiff s hs).hasDerivAt hSec₀).1
    exact ((inv_pos.mpr (mul_pos hA hLength₀)).trans_le hLB).ne'
  obtain ⟨Z, hMap, hLeft, hRight, hCont, hDeriv⟩ :=
    exists_normalizedInverse_of_secants (center := center₀) hLR ha hA hLength₀ hDiff hSec₀
  have hZ₀ : Z 0 = center₀ := by rw [← hΛ₀]; exact hLeft hCenterK
  have hInvReg : ContDiffOn ℝ 4 Z J :=
    contDiffOn_chartInverse (by norm_num) hMap hRight hCont (fun s hs => ⟨hReg s hs, hNe s hs⟩)
  have hNormalized : ContDiffOn ℝ 4 (fun v => (Z v - center₀) / length₀) J :=
    (hInvReg.sub contDiffOn_const).div_const length₀
  exact ⟨hc₀, hStrict, hCurv.1, hCurv.2, hChart, hModel, hMono, hCenterDeriv,
    Z, hMap, hLeft, hRight, hCont, hNormalized, hZ₀, hDeriv⟩

end

end DropFormation.Manuscript.AppF.Lemma06
