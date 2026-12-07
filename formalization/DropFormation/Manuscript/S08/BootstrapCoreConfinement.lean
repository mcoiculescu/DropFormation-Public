import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Backward confinement in the central neck

At a first arrival from outside the core, the one-sided derivative cannot
point outward. The derivative is taken within the closed time interval so
this argument includes a first arrival at its terminal time.
-/

open Set

namespace DropFormation.Manuscript.S08.BootstrapCoreConfinement

private theorem le_of_terminal_le_of_outward {T c : ℝ} {z v : ℝ → ℝ}
    (hCont : ContinuousOn z (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hOut : ∀ t ∈ Icc 0 T, z t = c → 0 < v t) (hEnd : z T ≤ c) :
    ∀ s ∈ Icc 0 T, z s ≤ c := by
  intro s hs
  by_contra hsBound
  have hsAbove : c < z s := lt_of_not_ge hsBound
  let A := Icc s T ∩ z ⁻¹' Iic c
  have hSub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have hAClosed : IsClosed A :=
    (hCont.mono hSub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hACompact : IsCompact A := isCompact_Icc.of_isClosed_subset hAClosed inter_subset_left
  obtain ⟨r, hr, hFirst⟩ := hACompact.exists_isLeast ⟨T, ⟨hs.2, le_rfl⟩, hEnd⟩
  have hrTime : r ∈ Icc 0 T := hSub hr.1
  have hsr : s < r := by
    refine lt_of_le_of_ne hr.1.1 fun hEq => hsAbove.not_ge ?_
    rw [hEq]
    exact hr.2
  have hSub' : Icc s r ⊆ Icc 0 T := fun _ ht => ⟨hs.1.trans ht.1, ht.2.trans hrTime.2⟩
  have hrLevel : z r = c := by
    obtain ⟨u, hu, huLevel⟩ := intermediate_value_Icc' hsr.le (hCont.mono hSub')
      (show c ∈ Icc (z r) (z s) from ⟨hr.2, hsAbove.le⟩)
    have huA : u ∈ A := ⟨⟨hu.1, hu.2.trans hrTime.2⟩, huLevel.le⟩
    have hur : u = r := hu.2.antisymm (hFirst huA)
    simpa only [hur] using huLevel
  have hMin : IsMinOn z (Icc s r) r := by
    intro u hu
    change z r ≤ z u
    by_contra hBad
    have huA : u ∈ A :=
      ⟨⟨hu.1, hu.2.trans hrTime.2⟩, (lt_of_not_ge hBad).le.trans hrLevel.le⟩
    have hur : u = r := hu.2.antisymm (hFirst huA)
    exact hBad (by rw [hur])
  have hCone : s - r ∈ posTangentConeAt (Icc s r) r :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hsr.le])
  have hLeft : 0 ≤ (s - r) * v r := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      hMin.localize.hasFDerivWithinAt_nonneg ((hDeriv r hrTime).mono hSub').hasFDerivWithinAt hCone
  exact (not_lt_of_ge hLeft) (mul_neg_of_neg_of_pos (sub_neg.mpr hsr) (hOut r hrTime hrLevel))

/-- A curve that ends in the core stays there backward in time if its forward
velocity points outward whenever it reaches either edge. -/
theorem abs_le_of_outward_velocity {T c : ℝ} {z v : ℝ → ℝ}
    (hCont : ContinuousOn z (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hUpper : ∀ t ∈ Icc 0 T, z t = c → 0 < v t)
    (hLower : ∀ t ∈ Icc 0 T, z t = -c → v t < 0)
    (hEnd : |z T| ≤ c) : ∀ s ∈ Icc 0 T, |z s| ≤ c := by
  have hTop := le_of_terminal_le_of_outward hCont hDeriv hUpper (abs_le.mp hEnd).2
  have hBottom : ∀ s ∈ Icc 0 T, -z s ≤ c := by
    refine le_of_terminal_le_of_outward (z := fun t => -z t) (v := fun t => -v t)
      hCont.neg (fun t ht => (hDeriv t ht).neg) ?_ (neg_le.mp (abs_le.mp hEnd).1)
    intro t ht hEdge
    exact neg_pos.mpr (hLower t ht (neg_eq_iff_eq_neg.mp hEdge))
  intro s hs
  exact abs_le.mpr ⟨neg_le.mp (hBottom s hs), hTop s hs⟩

/-- The core characteristic with velocity `a * z + M₀` satisfies backward
confinement when the drift is smaller than `a * c` at radius `c`. -/
theorem abs_le_of_affine_characteristic {T c : ℝ} {z a M₀ : ℝ → ℝ}
    (hCont : ContinuousOn z (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (a t * z t + M₀ t) (Icc 0 T) t)
    (hDrift : ∀ t ∈ Icc 0 T, |M₀ t| < a t * c) (hEnd : |z T| ≤ c) :
    ∀ s ∈ Icc 0 T, |z s| ≤ c := by
  refine abs_le_of_outward_velocity hCont hDeriv ?_ ?_ hEnd
  · intro t ht hEdge
    rw [hEdge]
    linarith only [(abs_lt.mp (hDrift t ht)).1]
  · intro t ht hEdge
    rw [hEdge, mul_neg, neg_add_eq_sub]
    exact sub_neg.mpr (abs_lt.mp (hDrift t ht)).2

end DropFormation.Manuscript.S08.BootstrapCoreConfinement
