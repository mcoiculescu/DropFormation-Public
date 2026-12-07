import DropFormation.Manuscript.AppG.Prop01HeightRegularity

/-!
# Passing exterior estimates to the smooth limit

The higher-order exterior estimates furnish a bound at every finite order
on a slightly larger interval. Apply the same compactness argument as in
Proposition G.1 to each order.
-/

namespace DropFormation.Manuscript.AppG.ExteriorSmoothLimit

open Filter Set
open scoped ContDiff Topology
open Prop01HeightRegularity

/-- Uniform exterior bounds at every order upgrade local height convergence to smooth convergence. -/
theorem smooth_limit_of_exterior_bounds {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ → ℝ} {H : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hReg : ∀ a b : ℝ, a < b → Icc a b ⊆ U → ∀ k : ℕ,
      ∀ᶠ t in l, ∀ y ∈ Icc a b, ∀ j : ℕ, j < k + 1 →
        DifferentiableAt ℝ (iteratedDeriv j (h t)) y)
    (hBounds : ∀ a b : ℝ, a < b → Icc a b ⊆ U → ∀ k : ℕ,
      ∃ M ≥ 0, ∀ᶠ t in l, ∀ y ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
        |iteratedDeriv j (h t) y| ≤ M)
    (hLim : TendstoLocallyUniformlyOn h H l U) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) H U ∧
      ∀ j : ℕ, ∀ K : Set ℝ, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun t => iteratedDeriv j (h t)) (iteratedDeriv j H) l K := by
  have hLocal (k : ℕ) (x : ℝ) (hx : x ∈ U) :
      ∃ W ∈ 𝓝 x, ContDiffAt ℝ (k : ℕ∞ω) H x ∧
        TendstoUniformlyOn (fun t => iteratedDeriv k (h t)) (iteratedDeriv k H) l W := by
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let a := x - ε / 2
    let b := x + ε / 2
    have hab : a < b := by dsimp only [a, b]; linarith
    have hAB : Icc a b ⊆ U := by
      intro y hy
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h₁ : x - ε / 2 ≤ y := hy.1
      have h₂ : y ≤ x + ε / 2 := hy.2
      constructor <;> linarith only [hε, h₁, h₂]
    have hConvAB := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hLim
      (Icc a b) hAB isCompact_Icc
    obtain ⟨M, hM, hB⟩ := hBounds a b hab hAB k
    obtain ⟨hCD, hConv, _⟩ := compactness_iterated_derivatives (k := k) hab hM
      (hReg a b hab hAB k) hB (hConvAB.mono Ioo_subset_Icc_self)
    have hN : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds (by dsimp only [a]; linarith)
      (by dsimp only [b]; linarith)
    exact ⟨Ioo a b, hN, hCD.contDiffAt hN, hConv k le_rfl⟩
  refine ⟨contDiffOn_infty.mpr ?_, ?_⟩
  · intro k x hx
    obtain ⟨_, _, hCD, _⟩ := hLocal k x hx
    exact hCD.contDiffWithinAt
  · intro j K hK hKU
    have hConv : TendstoLocallyUniformlyOn (fun t => iteratedDeriv j (h t))
        (iteratedDeriv j H) l U := by
      apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
      intro x hx
      obtain ⟨W, hW, _, hLimit⟩ := hLocal j x hx
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, hLimit⟩
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hConv K hKU hK

end DropFormation.Manuscript.AppG.ExteriorSmoothLimit
