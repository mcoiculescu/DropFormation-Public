import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.AppG.ExteriorCircleLimit

/-!
# Upgrading the periodic exterior limit after the local smoothing estimates
-/

namespace DropFormation.Manuscript.S08.ExteriorFromBounds

open Filter Set
open scoped ContDiff Topology
open AppG.Prop01InverseLift

theorem hasSmoothExteriorLimit_of_bounds {L T zStar : ℝ} (hT : 0 < T)
    {h : ℝ → AddCircle L → ℝ} {Hlim : ℝ → ℝ}
    (hSmooth : IsSmoothPositiveTime h T) (hPer : Function.Periodic Hlim L)
    (hPos : ∀ x ∈ (periodicOrbit L zStar)ᶜ, 0 < Hlim x)
    (hLim : TendstoLocallyUniformlyOn (fun t => liftCircle L (h t)) Hlim
      (𝓝[<] T) (periodicOrbit L zStar)ᶜ)
    (hBounds : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit L zStar)ᶜ → ∀ k : ℕ,
      ∃ M ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ J, ∀ j, 1 ≤ j → j ≤ k →
        |iteratedDeriv j (liftCircle L (h t)) x| ≤ M) :
    HasSmoothExteriorLimit h T (zStar : AddCircle L) := by
  let U := (periodicOrbit L zStar)ᶜ
  have hU : IsOpen U := (isClosed_periodicOrbit L zStar).isOpen_compl
  have hLate : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  have hSlice : ∀ᶠ t in 𝓝[<] T, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (h t)) := by
    filter_upwards [hLate] with t ht
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hDom : Ioo 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
    exact (hSmooth.contDiffAt hDom).comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hContDiff, hConv⟩ := AppG.ExteriorSmoothLimit.smooth_limit_of_exterior_bounds hU
    (fun _ _ _ _ _ => hSlice.mono fun t ht x _ j _ => by
      exact (ht.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))).differentiableAt)
    (fun a b _ hab k => hBounds (Icc a b) isCompact_Icc hab (k + 1)) hLim
  exact AppG.ExteriorCircleLimit.of_periodic_smooth_limit hPer hPos hContDiff hConv

end DropFormation.Manuscript.S08.ExteriorFromBounds
