import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.AppG.ExteriorSmoothLimit
import DropFormation.Manuscript.AppG.Prop01InverseLift

/-!
# Smooth exterior convergence on the axial circle
-/

namespace DropFormation.Manuscript.AppG.ExteriorCircleLimit

open Filter Function Set Prop01InverseLift
open scoped Topology

theorem exteriorLift_eq_compl_periodicOrbit (L zStar : ℝ) :
    exteriorLift (zStar : AddCircle L) = (periodicOrbit L zStar)ᶜ := by
  ext z
  change ((z : AddCircle L) ≠ (zStar : AddCircle L)) ↔ z ∉ periodicOrbit L zStar
  have hOrbit : (z : AddCircle L) = (zStar : AddCircle L) ↔ z ∈ periodicOrbit L zStar := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by linarith only [hn]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by change zStar + n • L = z at hn; linarith only [hn]⟩
  exact not_congr hOrbit

theorem of_periodic_smooth_limit {L T zStar : ℝ} {h : ℝ → AddCircle L → ℝ} {H : ℝ → ℝ}
    (hH : Periodic H L) (hPos : ∀ x ∈ (periodicOrbit L zStar)ᶜ, 0 < H x)
    (hSmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) H (periodicOrbit L zStar)ᶜ)
    (hLimit : ∀ j : ℕ, ∀ K : Set ℝ, IsCompact K → K ⊆ (periodicOrbit L zStar)ᶜ →
      TendstoUniformlyOn (fun t => iteratedDeriv j (liftCircle L (h t)))
        (iteratedDeriv j H) (𝓝[<] T) K) : HasSmoothExteriorLimit h T (zStar : AddCircle L) := by
  have hLift : liftCircle L hH.lift = H := funext hH.lift_coe
  refine ⟨hH.lift, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hH.lift_coe]
    apply hPos
    rw [← exteriorLift_eq_compl_periodicOrbit]
    exact hz
  · rw [hLift, exteriorLift_eq_compl_periodicOrbit]
    exact hSmooth
  · rw [hLift, exteriorLift_eq_compl_periodicOrbit]
    exact hLimit

end DropFormation.Manuscript.AppG.ExteriorCircleLimit
