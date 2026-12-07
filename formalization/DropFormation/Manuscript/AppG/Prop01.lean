import DropFormation.Manuscript.AppG.Prop01Assembly
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Proposition G.1

The lifts converge uniformly, and the Eulerian height converges through
order four on compact subsets away from the limiting singular point.
-/

namespace DropFormation.Manuscript.AppG.Prop01

open Filter Function MeasureTheory Set
open scoped NNReal Topology
open Prop01Assembly Prop01InverseLift

noncomputable section

private def VolumeEvolution.recenter {S L a T : ℝ} (F : VolumeEvolution S L a T)
    (sStar : ℝ) : VolumeEvolution S L a T where
  H := fun t s => F.H t (sStar + s)
  Ht := fun t s => F.Ht t (sStar + s)
  Z := fun t s => F.Z t (sStar + s)
  V := fun t s => F.V t (sStar + s)
  h := F.h
  Q := F.Q
  jets := fun t j s => F.jets t j (sStar + s)
  H_joint := F.H_joint.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  Ht_joint := F.Ht_joint.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  Z_joint := F.Z_joint.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  V_joint := F.V_joint.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  H_pos := fun t ht s => F.H_pos t ht (sStar + s)
  H_time := fun t ht s => F.H_time t ht (sStar + s)
  Z_space := fun t ht s => (F.Z_space t ht (sStar + s)).comp_const_add sStar s
  Z_time := fun t ht s => F.Z_time t ht (sStar + s)
  Z_shift := fun t ht s => by rw [← add_assoc, F.Z_shift t ht]
  H_period := fun t ht s => by
    change F.H t (sStar + (s + S)) = F.H t (sStar + s)
    rw [← add_assoc, F.H_period t ht]
  V_period := fun t ht s => by
    change F.V t (sStar + (s + S)) = F.V t (sStar + s)
    rw [← add_assoc, F.V_period t ht]
  Q_cont := F.Q_cont
  Q_period := F.Q_period
  Q_mean := F.Q_mean
  graph := fun t ht s => F.graph t ht (sStar + s)
  V_eq := fun t ht s => F.V_eq t ht (sStar + s)
  jet_id := fun t ht s j h₁ h₅ => F.jet_id t ht (sStar + s) j h₁ h₅
  jet_exists := F.jet_exists

set_option maxHeartbeats 900000 in
/-- Exterior convergence and bounded mean velocity for the normalized volume evolution. -/
theorem result {S L a T C c p : ℝ} [Fact (0 < S)]
    (hL : 0 < L) (haT : a < T) (hC : 0 < C) (hc : 0 < c) (hp : 2 < p)
    (F : VolumeEvolution S L a T) (sStar : ℝ)
    (hBound : ∀ t ∈ Ioo a T, ∀ s, |F.Ht t s| + F.H t s ≤ C)
    (hHeight : ∀ t ∈ Ioo a T, ∀ s : ℝ,
      c * dist (s : AddCircle S) (sStar : AddCircle S) ^ (1 / p : ℝ) ≤ F.H t s)
    (hJets : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit S sStar)ᶜ →
      ∃ B ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ s ∈ J, ∀ j, 1 ≤ j → j ≤ 5 → |F.jets t j s| ≤ B) :
    ∃ Z hlim : ℝ → ℝ,
      let U := (periodicOrbit L (Z sStar))ᶜ
      StrictMono Z ∧ Continuous Z ∧ (∀ s, Z (s + S) = Z s + L) ∧
      TendstoUniformly F.Z Z (𝓝[<] T) ∧
      Function.Periodic hlim L ∧ (∀ x ∈ U, 0 < hlim x) ∧ ContDiffOn ℝ 4 hlim U ∧
      (∀ j : ℕ, j ≤ 4 → ∀ K : Set ℝ, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun t => iteratedDeriv j (F.h t)) (iteratedDeriv j hlim) (𝓝[<] T) K) ∧
      (∀ α : ℝ≥0, 0 < α → α < 1 → ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧
        ∃ M : ℝ≥0, HolderOnWith M α (iteratedDeriv 4 hlim) W) ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ U →
        ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, |F.Q t x / (Real.pi * F.h t x ^ 2)| ≤ B) := by
  let G := VolumeEvolution.recenter F sStar
  have hLower : ∀ t ∈ Ioo a T, ∀ s : ℝ,
      c * dist (s : AddCircle S) 0 ^ (1 / p : ℝ) ≤ G.H t s := by
    intro t ht s
    have hEq : dist ((sStar + s : ℝ) : AddCircle S) (sStar : AddCircle S) =
        dist (s : AddCircle S) 0 := by
      rw [dist_eq_norm, AddCircle.coe_add, add_sub_cancel_left, dist_zero_right]
    change c * dist (s : AddCircle S) 0 ^ (1 / p : ℝ) ≤ F.H t (sStar + s)
    simpa only [hEq] using hHeight t ht (sStar + s)
  have hJ : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit S 0)ᶜ →
      ∃ B ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ s ∈ J, ∀ j, 1 ≤ j → j ≤ 5 → |G.jets t j s| ≤ B := by
    intro J hCompact hOff
    let J' := (fun s : ℝ => sStar + s) '' J
    have hJc : IsCompact J' := hCompact.image (continuous_const.add continuous_id)
    have hOff' : J' ⊆ (periodicOrbit S sStar)ᶜ := by
      rintro y ⟨s, hs, rfl⟩ ⟨n, hn⟩
      apply hOff hs
      refine ⟨n, ?_⟩
      change sStar + n • S = sStar + s at hn
      simpa only [zero_add] using add_left_cancel hn
    obtain ⟨B, hB, h⟩ := hJets J' hJc hOff'
    refine ⟨B, hB, h.mono fun t ht s hs j h₁ h₅ => ?_⟩
    exact ht (sStar + s) ⟨s, hs, rfl⟩ j h₁ h₅
  obtain ⟨Zc, hlim, hZM, hZC, hZP, hZlim, hPer, hPos, hC4, hConv, hHolder, hVel⟩ :=
    exterior_limit_centered hL haT hC hc hp G (fun t ht s => hBound t ht (sStar + s)) hLower hJ
  let Z (s : ℝ) := Zc (s - sStar)
  have hZStar : Z sStar = Zc 0 := by simp [Z]
  refine ⟨Z, hlim, ?_, ?_, ?_, ?_, hPer, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hZM (sub_lt_sub_right hxy sStar)
  · exact hZC.comp (continuous_id.sub continuous_const)
  · intro s
    change Zc (s + S - sStar) = Zc (s - sStar) + L
    rw [show s + S - sStar = (s - sStar) + S by ring, hZP]
  · rw [Metric.tendstoUniformly_iff] at hZlim ⊢
    intro ε hε
    exact (hZlim ε hε).mono fun t ht s => by
      simpa only [Z, G, VolumeEvolution.recenter, show sStar + (s - sStar) = s by ring] using
        ht (s - sStar)
  · simpa only [hZStar] using hPos
  · simpa only [hZStar] using hC4
  · simpa only [hZStar, G, VolumeEvolution.recenter] using hConv
  · simpa only [hZStar] using hHolder
  · simpa only [hZStar, G, VolumeEvolution.recenter] using hVel

end

end DropFormation.Manuscript.AppG.Prop01
