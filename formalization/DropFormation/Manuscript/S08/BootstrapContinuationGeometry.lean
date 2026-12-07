import DropFormation.Manuscript.S08.BootstrapExteriorGrowth

/-!
# The exterior gap at a positive bootstrap endpoint

The exterior height growth and decrease of the minimum give a single
positive gap on the full fixed exterior. This is the gap passed to the
endpoint chart lemma.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuationGeometry

/-- The exterior grows away from the decreasing minimum by a positive
gap, uniformly over all labels outside the fixed neck interior. -/
theorem exterior_gap_near_endpoint {X : Type*} {exterior : Set X} {T b : ℝ}
    {H Ht e : ℝ → X → ℝ} {m τm q : ℝ → ℝ} (hT : 0 < T) (hb : 0 < b)
    (hInitialGap : m 0 < b) (hMin : ∀ t ∈ Icc 0 T, m t ≤ m 0)
    (hInitial : ∀ s ∈ exterior, b ≤ H 0 s)
    (hCont : ∀ s ∈ exterior, ContinuousOn (fun t => H t s) (Icc 0 T))
    (hDeriv : ∀ s ∈ exterior, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun r => H r s) (Ht t s) (Icc 0 T) t)
    (hStage : ∀ t ∈ Icc 0 T, τm t ≤ b / 4 ∧ q t ≤ 0.10325 * τm t ∧
      ∀ s ∈ exterior, |e t s| ≤ 3 / 200)
    (hLaw : ∀ s ∈ exterior, ∀ t ∈ Icc 0 T,
      Ht t s = (1 / 6 : ℝ) * (1 - q t / H t s + e t s)) :
    0 < b - m 0 ∧ ∀ᶠ t in 𝓝[<] T, ∀ s ∈ exterior,
      m t + (b - m 0) ≤ H t s := by
  refine ⟨sub_pos.mpr hInitialGap, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  intro s hs
  have hUpper := BootstrapExteriorGrowth.exterior_height_growth hT hb
    (hInitial s hs) (hCont s hs) (hDeriv s hs)
    (fun r hr => ⟨(hStage r hr).1, (hStage r hr).2.1, (hStage r hr).2.2 s hs⟩)
    (hLaw s hs) t ht'
  linarith only [hMin t ht', hUpper, ht.1.le]

end DropFormation.Manuscript.S08.BootstrapContinuationGeometry
