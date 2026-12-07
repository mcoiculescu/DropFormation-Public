import DropFormation.Manuscript.S08.BootstrapScalarBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First exit from the exterior height threshold
-/

namespace DropFormation.Manuscript.S08.BootstrapExteriorGrowth

open Filter Set
open scoped Topology

theorem le_height_of_rate_on_superlevel {T b k : ℝ} {H Ht : ℝ → ℝ}
    (hT : 0 < T) (hk : 0 < k) (hInitial : b ≤ H 0) (hCont : ContinuousOn H (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (Ht t) (Icc 0 T) t)
    (hRate : ∀ t ∈ Icc 0 T, b ≤ H t → k ≤ Ht t) :
    ∀ t ∈ Icc 0 T, b + k * t ≤ H t := by
  have hSuper : ∀ t ∈ Icc 0 T, b ≤ H t := by
    intro t ht
    by_contra! hBad
    let A := Icc 0 t ∩ H ⁻¹' Ici b
    have hA : A ⊆ Icc 0 T := fun _ hx => ⟨hx.1.1, hx.1.2.trans ht.2⟩
    have hAclosed : IsClosed A :=
      (hCont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hAcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hAclosed inter_subset_left
    have hA0 : 0 ∈ A := ⟨⟨le_rfl, ht.1⟩, hInitial⟩
    obtain ⟨r, hr, hMax⟩ := hAcompact.exists_isMaxOn ⟨0, hA0⟩ continuous_id.continuousOn
    have hrt : r < t := lt_of_le_of_ne hr.1.2 fun hEq => hBad.not_ge (hEq ▸ hr.2)
    have hRatePos : 0 < Ht r := hk.trans_le (hRate r (hA hr) hr.2)
    have hNear : Icc (0 : ℝ) T \ {r} ∈ 𝓝[>] r := by
      apply mem_of_superset (Ioo_mem_nhdsGT hrt)
      intro u hu
      exact ⟨⟨hr.1.1.trans hu.1.le, hu.2.le.trans ht.2⟩, hu.1.ne'⟩
    have hSlope := (hasDerivWithinAt_iff_tendsto_slope.mp (hDeriv r (hA hr))).mono_left
      (nhdsWithin_le_of_mem hNear)
    have hIncrease := hSlope.eventually (Ioi_mem_nhds hRatePos)
    have hWindow : ∀ᶠ u in 𝓝[>] r, u ∈ Ioo r t := Ioo_mem_nhdsGT hrt
    obtain ⟨u, hu, huSlope⟩ := (hWindow.and hIncrease).exists
    have huHeight : H r < H u := (slope_pos_iff_of_le hu.1.le).mp huSlope
    have huA : u ∈ A := ⟨⟨hr.1.1.trans hu.1.le, hu.2.le⟩, hr.2.trans huHeight.le⟩
    exact (not_le_of_gt hu.1) (hMax huA)
  let F := fun t => H t - k * t
  have hF : ContinuousOn F (Icc 0 T) :=
    hCont.sub (continuous_const.mul continuous_id).continuousOn
  have hD (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivWithinAt F (Ht t - k) (interior (Icc 0 T)) t :=
    (((hDeriv t (interior_subset ht)).mono interior_subset).sub
      ((hasDerivAt_id t).const_mul k).hasDerivWithinAt).congr_deriv (by simp)
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hF hD
    (fun t ht => sub_nonneg.mpr (hRate t (interior_subset ht) (hSuper t (interior_subset ht))))
  intro t ht
  have h := hMono ⟨le_rfl, hT.le⟩ ht ht.1
  dsimp [F] at h
  linarith only [h, hInitial]

theorem exterior_height_growth {T b : ℝ} {H Ht τm q e : ℝ → ℝ}
    (hT : 0 < T) (hb : 0 < b) (hInitial : b ≤ H 0) (hCont : ContinuousOn H (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (Ht t) (Icc 0 T) t)
    (hStage : ∀ t ∈ Icc 0 T, τm t ≤ b / 4 ∧ q t ≤ 0.10325 * τm t ∧ |e t| ≤ 3 / 200)
    (hLaw : ∀ t ∈ Icc 0 T, Ht t = (1 / 6 : ℝ) * (1 - q t / H t + e t)) :
    ∀ t ∈ Icc 0 T, b + (5 / 48 : ℝ) * t ≤ H t :=
  le_height_of_rate_on_superlevel hT (by norm_num) hInitial hCont hDeriv <| fun t ht hH =>
    (BootstrapScalarBounds.exterior_heightTime_lower hb (hStage t ht).1 hH
      (hStage t ht).2.1 (hStage t ht).2.2 (hLaw t ht)).2

end DropFormation.Manuscript.S08.BootstrapExteriorGrowth
