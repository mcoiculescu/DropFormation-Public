import DropFormation.Manuscript.AppA.Lemma01Dilation
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.MetricSpace.Dilation
import Mathlib.Tactic.Abel

/-!
# Geometry of the unit-ball normalization
-/

namespace DropFormation.Manuscript.AppA.Lemma01Dilation

open Bornology Metric Set
open DropFormation.Manuscript.AppA.Lemma01Piola
open scoped NNReal

noncomputable section

theorem dist_dilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (x y : Cartesian) :
    dist (dilation c ρ hρ.ne' x) (dilation c ρ hρ.ne' y) = ρ * dist x y := by
  simp only [dilation_apply, dist_eq_norm]
  have h : (ρ • x + c) - (ρ • y + c) = ρ • (x - y) := by
    rw [smul_sub]
    abel
  rw [h, norm_smul, Real.norm_of_nonneg hρ.le]

theorem diam_image_dilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (U : Set Cartesian) :
    diam (dilation c ρ hρ.ne' '' U) = ρ * diam U := by
  let F : Cartesian →ᵈ Cartesian := Dilation.mkOfDistEq (dilation c ρ hρ.ne')
    ⟨⟨ρ, hρ.le⟩, NNReal.coe_ne_zero.mp hρ.ne', dist_dilation c hρ⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Cartesian
  have hRatio : (⟨ρ, hρ.le⟩ : ℝ≥0) = Dilation.ratio F :=
    Dilation.ratio_unique_of_dist_ne_zero (dist_ne_zero.mpr hxy)
      (show dist (F x) (F y) = ρ * dist x y from dist_dilation c hρ x y)
  change diam ((F : Cartesian → Cartesian) '' U) = _
  rw [Dilation.diam_image, ← hRatio]
  rfl

theorem diam_normalizedDomain (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (U : Set Cartesian) :
    diam (normalizedDomain c ρ hρ.ne' U) = diam U / ρ := by
  have h := diam_image_dilation c hρ (normalizedDomain c ρ hρ.ne' U)
  rw [dilation_image_normalizedDomain, mul_comm] at h
  exact (eq_div_iff hρ.ne').mpr h.symm

theorem normalizedDomain_ball (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    normalizedDomain c ρ hρ.ne' (ball c ρ) = ball 0 1 := by
  ext y
  change dist (dilation c ρ hρ.ne' y) c < ρ ↔ dist y 0 < 1
  have hc : dilation c ρ hρ.ne' 0 = c := by simp
  have hd := dist_dilation c hρ y 0
  rw [hc] at hd
  rw [hd]
  simpa only [mul_one] using
    (show ρ * dist y 0 < ρ * 1 ↔ dist y 0 < 1 from mul_lt_mul_iff_right₀ hρ)

theorem isOpen_normalizedDomain (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} (hU : IsOpen U) : IsOpen (normalizedDomain c ρ hρ.ne' U) :=
  hU.preimage (dilation c ρ hρ.ne').continuous

theorem isBounded_normalizedDomain (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} (hU : IsBounded U) : IsBounded (normalizedDomain c ρ hρ.ne' U) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall c
  apply (isBounded_closedBall (x := (0 : Cartesian)) (r := R / ρ)).subset
  intro y hy
  change dist y 0 ≤ R / ρ
  have hd := dist_dilation c hρ y 0
  rw [show dilation c ρ hρ.ne' 0 = c by simp] at hd
  have hb := mem_closedBall.mp (hR (show dilation c ρ hρ.ne' y ∈ U from hy))
  rw [hd] at hb
  exact (le_div_iff₀ hρ).2 (by simpa only [mul_comm] using hb)

theorem nonempty_normalizedDomain (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} (hU : U.Nonempty) : (normalizedDomain c ρ hρ.ne' U).Nonempty := by
  obtain ⟨x, hx⟩ := hU
  refine ⟨(dilation c ρ hρ.ne').symm x, ?_⟩
  change dilation c ρ hρ.ne' ((dilation c ρ hρ.ne').symm x) ∈ U
  rwa [Homeomorph.apply_symm_apply]

theorem starConvex_normalizedDomain (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} {y : Cartesian} (h : StarConvex ℝ (dilation c ρ hρ.ne' y) U) :
    StarConvex ℝ y (normalizedDomain c ρ hρ.ne' U) := by
  have h' : StarConvex ℝ (ρ • y + c) U := h
  exact h'.preimage_add_left.preimage_smul

theorem starConvex_normalizedDomain_of_mem_ball (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} (hU : ∀ x ∈ ball c ρ, StarConvex ℝ x U)
    {y : Cartesian} (hy : y ∈ ball 0 1) :
    StarConvex ℝ y (normalizedDomain c ρ hρ.ne' U) := by
  apply starConvex_normalizedDomain c hρ
  apply hU
  change y ∈ normalizedDomain c ρ hρ.ne' (ball c ρ)
  rwa [normalizedDomain_ball c hρ]

end

end DropFormation.Manuscript.AppA.Lemma01Dilation
