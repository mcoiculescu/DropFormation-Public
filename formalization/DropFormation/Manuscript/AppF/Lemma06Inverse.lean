import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Inverting the limiting chart of Lemma F.6

The secant bounds determine the derivative bounds on the closed neck,
and give a continuous inverse. The derivative within the inverse chart's
closed domain is the reciprocal derivative with the length normalization.
-/

namespace DropFormation.Manuscript.AppF.Lemma06ChartLimit

open Filter Function Set
open scoped Topology

/-- Integrating the two derivative bounds on the normalized inverse gives
the two secant bounds for the signed chart on the closed neck. -/
theorem secants_of_normalizedInverse {Λ N : ℝ → ℝ} {left right a A scale center : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hScale : 0 < scale)
    (hMono : StrictMonoOn Λ (Icc left right)) (hCont : ContinuousOn Λ (Icc left right))
    (hLeft : ∀ x ∈ Icc left right, N (Λ x) = (x - center) / scale)
    (hDiff : ∀ y ∈ Λ '' Icc left right, ∃ d : ℝ, a ≤ d ∧ d ≤ A ∧
      HasDerivWithinAt N d (Λ '' Icc left right) y) :
    ∀ y ∈ Icc left right, ∀ z ∈ Icc left right, y < z →
      (z - y) / (A * scale) ≤ Λ z - Λ y ∧ Λ z - Λ y ≤ (z - y) / (a * scale) := by
  intro y hy z hz hyz
  let J := Λ '' Icc left right
  have hΛOrder := hMono hy hz hyz
  have hSub : Icc y z ⊆ Icc left right := Icc_subset_Icc hy.1 hz.2
  have hImage : Icc (Λ y) (Λ z) ⊆ J :=
    (intermediate_value_Icc hyz.le (hCont.mono hSub)).trans (image_mono hSub)
  have hN : ContinuousOn N (Icc (Λ y) (Λ z)) := by
    intro ξ hξ
    obtain ⟨d, _, _, hD⟩ := hDiff ξ (hImage hξ)
    exact (hD.mono hImage).continuousWithinAt
  have hND : DifferentiableOn ℝ N (Ioo (Λ y) (Λ z)) := by
    intro ξ hξ
    obtain ⟨d, _, _, hD⟩ := hDiff ξ (hImage (Ioo_subset_Icc_self hξ))
    exact ((hD.hasDerivAt (mem_of_superset (Icc_mem_nhds hξ.1 hξ.2) hImage)).differentiableAt).differentiableWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope N hΛOrder hN hND
  obtain ⟨d, hdA, hdB, hD⟩ := hDiff ξ (hImage (Ioo_subset_Icc_self hξ))
  have hD' := (hD.hasDerivAt (mem_of_superset (Icc_mem_nhds hξ.1 hξ.2) hImage)).deriv
  rw [hD', hLeft y hy, hLeft z hz] at heq
  have hSlope : d = ((z - y) / scale) / (Λ z - Λ y) := by
    rw [heq]
    congr 1
    rw [← sub_div]
    congr 1
    ring
  rw [hSlope] at hdA hdB
  have hPos : 0 < Λ z - Λ y := sub_pos.mpr hΛOrder
  have hOne := (le_div_iff₀ hScale).mp ((le_div_iff₀ hPos).mp hdA)
  have hTwo := (div_le_iff₀ hScale).mp ((div_le_iff₀ hPos).mp hdB)
  refine ⟨(div_le_iff₀ (mul_pos hA hScale)).mpr ?_, (le_div_iff₀ (mul_pos ha hScale)).mpr ?_⟩
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using hTwo
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using hOne

theorem derivative_bounds_of_secants {Λ : ℝ → ℝ} {left right a A scale x d : ℝ}
    (hLR : left < right) (hx : x ∈ Icc left right) (hD : HasDerivAt Λ d x)
    (hSec : ∀ y ∈ Icc left right, ∀ z ∈ Icc left right, y < z →
      (z - y) / (A * scale) ≤ Λ z - Λ y ∧ Λ z - Λ y ≤ (z - y) / (a * scale)) :
    (A * scale)⁻¹ ≤ d ∧ d ≤ (a * scale)⁻¹ := by
  let K := Icc left right
  let l := 𝓝[K \ {x}] x
  have : l.NeBot := accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc hLR x hx).accPt)
  have hSlope : Tendsto (slope Λ x) l (𝓝 d) := hasDerivWithinAt_iff_tendsto_slope.mp hD.hasDerivWithinAt
  have hOrdered (y : ℝ) (hy : y ∈ K) (z : ℝ) (hz : z ∈ K) (hl : y < z) :
      (A * scale)⁻¹ ≤ slope Λ y z ∧ slope Λ y z ≤ (a * scale)⁻¹ := by
    have h := hSec y hy z hz hl
    have hPos := sub_pos.mpr hl
    rw [slope_def_field]
    refine ⟨(le_div_iff₀ hPos).mpr ?_, (div_le_iff₀ hPos).mpr ?_⟩
    · simpa only [div_eq_mul_inv, mul_comm] using h.1
    · simpa only [div_eq_mul_inv, mul_comm] using h.2
  have hBoth : ∀ᶠ y in l, (A * scale)⁻¹ ≤ slope Λ x y ∧ slope Λ x y ≤ (a * scale)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin (s := K \ {x}) (a := x)] with y hy
    rcases lt_or_gt_of_ne (show y ≠ x from fun he => hy.2 (mem_singleton_iff.mpr he)) with h | h
    · rw [slope_comm Λ x y]
      exact hOrdered y hy.1 x hx h
    · exact hOrdered x hx y hy.1 h
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hSlope (hBoth.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hSlope tendsto_const_nhds (hBoth.mono fun _ h => h.2)⟩

/-- The normalized inverse is continuous and differentiable within the
image of the closed neck, with both original bounds on its derivative. -/
theorem exists_normalizedInverse_of_secants {Λ : ℝ → ℝ} {left right a A scale center : ℝ}
    (hLR : left < right) (ha : 0 < a) (hA : 0 < A) (hScale : 0 < scale)
    (hDiff : ∀ x ∈ Icc left right, DifferentiableAt ℝ Λ x)
    (hSec : ∀ y ∈ Icc left right, ∀ z ∈ Icc left right, y < z →
      (z - y) / (A * scale) ≤ Λ z - Λ y ∧ Λ z - Λ y ≤ (z - y) / (a * scale)) :
    let K := Icc left right
    let J := Λ '' K
    ∃ Z : ℝ → ℝ, MapsTo Z J K ∧ LeftInvOn Z Λ K ∧ RightInvOn Z Λ J ∧ ContinuousOn Z J ∧
      ∀ y ∈ J, ∃ d : ℝ, a ≤ d ∧ d ≤ A ∧
        HasDerivWithinAt (fun v => (Z v - center) / scale) d J y := by
  let K := Icc left right
  let J := Λ '' K
  let Z := invFunOn Λ K
  have hMono : StrictMonoOn Λ K := by
    intro y hy z hz hyz
    have hPos : 0 < (z - y) / (A * scale) := div_pos (sub_pos.mpr hyz) (mul_pos hA hScale)
    exact sub_pos.mp (hPos.trans_le (hSec y hy z hz hyz).1)
  have hMaps : MapsTo Z J K := by
    rintro _ ⟨s, hs, rfl⟩
    exact invFunOn_apply_mem hs
  have hRight : RightInvOn Z Λ J := by
    rintro _ ⟨s, hs, rfl⟩
    exact invFunOn_apply_eq hs
  have hDist (y : ℝ) (hy : y ∈ K) (z : ℝ) (hz : z ∈ K) (h : y ≤ z) :
      dist y z ≤ (A * scale) * dist (Λ y) (Λ z) := by
    rcases h.eq_or_lt with rfl | h
    · simp
    have hDiffPos : Λ y < Λ z := hMono hy hz h
    rw [dist_comm y z, dist_comm (Λ y) (Λ z), Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr hDiffPos)]
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hA hScale)).mp (hSec y hy z hz h).1
  have hLip : LipschitzOnWith ⟨A * scale, (mul_pos hA hScale).le⟩ Z J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have h : dist (Z y) (Z z) ≤ (A * scale) * dist (Λ (Z y)) (Λ (Z z)) := by
      rcases le_total (Z y) (Z z) with h | h
      · exact hDist (Z y) (hMaps hy) (Z z) (hMaps hz) h
      · simpa only [dist_comm] using hDist (Z z) (hMaps hz) (Z y) (hMaps hy) h
    rwa [hRight hy, hRight hz] at h
  have hCont := hLip.continuousOn
  refine ⟨Z, hMaps, hMono.injOn.leftInvOn_invFunOn, hRight, hCont, ?_⟩
  intro y hy
  let d := deriv Λ (Z y)
  have hd : HasDerivAt Λ d (Z y) := (hDiff (Z y) (hMaps hy)).hasDerivAt
  have hBounds := derivative_bounds_of_secants hLR (hMaps hy) hd hSec
  have hdPos : 0 < d := (inv_pos.mpr (mul_pos hA hScale)).trans_le hBounds.1
  have hMem : ∀ᶠ z in 𝓝[J] y, z ∈ J := self_mem_nhdsWithin
  have hT : Tendsto Z (𝓝[J] y) (𝓝[K] (Z y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hCont y hy, hMem.mono (fun _ hx => hMaps hx)⟩
  have hInvD : HasDerivWithinAt Z d⁻¹ J y := by
    have hDeriv := HasFDerivWithinAt.of_local_left_inverse hT
      (hd.hasFDerivAt_equiv hdPos.ne').hasFDerivWithinAt hy
      (hMem.mono (fun _ hx => hRight hx))
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
      Units.val_inv_eq_inv_val, Units.val_mk0, one_mul] using hDeriv.hasDerivWithinAt
  have hMin : a * scale * d ≤ 1 := by
    have hDiv : d ≤ 1 / (a * scale) := by simpa only [one_div] using hBounds.2
    have h := (le_div_iff₀ (mul_pos ha hScale)).mp hDiv
    simpa only [mul_comm] using h
  have hMax : 1 ≤ A * scale * d := by
    have hDiv : 1 / (A * scale) ≤ d := by simpa only [one_div] using hBounds.1
    have h := (div_le_iff₀ (mul_pos hA hScale)).mp hDiv
    simpa only [mul_comm] using h
  refine ⟨d⁻¹ / scale, (le_div_iff₀ hScale).mpr ?_, (div_le_iff₀ hScale).mpr ?_,
    (hInvD.sub_const center).div_const scale⟩
  · rw [← one_div]
    exact (le_div_iff₀ hdPos).mpr hMin
  · rw [← one_div]
    exact (div_le_iff₀ hdPos).mpr hMax

end DropFormation.Manuscript.AppF.Lemma06ChartLimit
