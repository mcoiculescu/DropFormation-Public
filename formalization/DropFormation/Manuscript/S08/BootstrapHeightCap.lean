import DropFormation.Manuscript.S08.BootstrapGlobalMinimum
import DropFormation.Manuscript.S08.BootstrapHeightBound

/-!
# The uniform height cap from the initial periodic slope and the minimum law
-/

namespace DropFormation.Manuscript.S08.BootstrapHeightCap

open Set Similarity
open S03.Prop01 (deltaZero)
open TerminalMass

/-- The uniform upper radius used by F.2 and the exterior force budget. -/
theorem height_cap_of_bootstrap_prefix {X : Type*} {T b B L L₁ ε z₀ : ℝ}
    {h₀ m p q : ℝ → ℝ} {Z₀ : X → ℝ} {H Ht e : ℝ → X → ℝ}
    (hT : 0 < T) (hL : 0 < L) (hPeriod : ε * L = L₁) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hb : b ≤ 1) (hStage : tauMin deltaZero m 0 ≤ b / 4)
    (hPer : Function.Periodic h₀ L) (hDiff : Differentiable ℝ h₀)
    (hInitialSlope : ∀ z, |deriv h₀ z| ≤ B * ε) (hEdge : h₀ z₀ ≤ b)
    (hGraph₀ : ∀ s, H 0 s = h₀ (Z₀ s))
    (hm : ∀ t ∈ Icc 0 T, 0 < m t) (hmc : ContinuousOn m (Icc 0 T))
    (hMd : ∀ t ∈ Ioo 0 T, HasDerivAt m ((1 - (qOfDelta deltaZero + p t)) / 6) t)
    (hSlope : ∀ t ∈ Icc 0 T, 0.9647 ≤ normalizedSlope deltaZero p t ∧
      normalizedSlope deltaZero p t ≤ 1.0353)
    (hHc : ∀ s, ContinuousOn (fun t => H t s) (Icc 0 T))
    (hHd : ∀ s, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => H t s) (Ht t s) (Icc 0 T) t)
    (hPos : ∀ t ∈ Icc 0 T, 0 ≤ q t ∧ ∀ s, 0 < H t s)
    (hError : ∀ t ∈ Icc 0 T, ∀ s, |e t s| ≤ 3 / 200)
    (hLaw : ∀ t ∈ Icc 0 T, ∀ s, 6 * Ht t s = 1 - q t / H t s + e t s) :
    ∀ t ∈ Icc 0 T, ∀ s, H t s ≤ b + B * L₁ / 2 + 1 := by
  have hTBound := BootstrapGlobalMinimum.time_le_initial_tau_mul hT hm hmc hMd hSlope
  intro t ht s
  have hInitial : H 0 s ≤ b + B * L₁ / 2 := by
    rw [hGraph₀ s]
    exact BootstrapHeightBound.initial_height_upper hL hPeriod hB hε hPer hDiff hInitialSlope hEdge (Z₀ s)
  exact BootstrapHeightBound.bootstrap_height_upper hTBound hStage hb (η := 3 / 200) le_rfl
    hInitial (hHc s) (hHd s) (fun r hr => ⟨(hPos r hr).2 s, (hPos r hr).1⟩)
    (fun r hr => hError r hr s) (fun r hr => hLaw r hr s) t ht

end DropFormation.Manuscript.S08.BootstrapHeightCap
