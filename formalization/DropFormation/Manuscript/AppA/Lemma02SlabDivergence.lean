import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppB.ScreenedPressureSlab

/-!
# A common zero-trace inverse bound on normalized slabs

The slope bound gives one star ball and the outer cylinder bounds the
diameter. The scaled divergence inverse then has a common gradient bound.
-/

open MeasureTheory Metric Set

namespace DropFormation.Manuscript.AppA.Lemma02SlabDivergence

open Lemma02DivergenceAdapter Lemma02WeakKorn
open AppB.ScreenedPressureSlab

theorem exists_uniform_KornDivergenceLift_unitSlab : ∃ B ≥ (0 : ℝ),
    ∀ (h : ℝ → ℝ), Differentiable ℝ h →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, h z ≤ (11 / 10 : ℝ)) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 40) →
      ∀ [IsFiniteMeasure (volume.restrict (unitSlab h 1))], HasZeroTraceDivergenceLift (unitSlab h 1) B := by
  obtain ⟨K, hK, hLift⟩ := exists_KornDivergenceLift
  let W := unitSlab (fun _ => 11 / 10) 1
  have hW : Bornology.IsBounded W := isBounded_unitSlab (by norm_num) fun _ _ => le_rfl
  let B := K * (diam W / (1 / 4 : ℝ)) ^ (5 / 2 : ℝ)
  have hB : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg (div_nonneg diam_nonneg (by norm_num)) _)
  refine ⟨B, hB, ?_⟩
  intro h hDiff hLower hUpper hSlope hFinite
  let Ω := unitSlab h 1
  have hΩ : IsOpen Ω := isOpen_unitSlab fun _ _ => hDiff.continuous.continuousAt
  have hSub : Ω ⊆ W := fun x hx => ⟨hx.1, hx.2.trans_le (hUpper _ (abs_lt.mp hx.1))⟩
  have hBdd : Bornology.IsBounded Ω := hW.subset hSub
  have hNonempty : Ω.Nonempty := ⟨0, closedBall_subset_unitSlab (by norm_num) hLower
    (mem_closedBall_self (by norm_num))⟩
  have hStar (x : Cartesian) (hx : x ∈ ball 0 (1 / 4)) : StarConvex ℝ x Ω :=
    starConvex_unitSlab_of_deriv (by norm_num) (by norm_num) hLower (fun z _ => hDiff z)
      hSlope (ball_subset_closedBall hx)
  have hKorn := hLift hΩ hBdd hNonempty 0 (by norm_num : (0 : ℝ) < 1 / 4) hStar
  have hDiam : diam Ω / (1 / 4 : ℝ) ≤ diam W / (1 / 4 : ℝ) :=
    div_le_div_of_nonneg_right (diam_mono hSub hW) (by norm_num)
  have hBound : K * (diam Ω / (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) ≤ B :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg diam_nonneg (by norm_num)) hDiam (by norm_num)) hK
  intro q hq
  obtain ⟨G, hG, hDiv, hGrad⟩ := hKorn q hq
  exact ⟨G, hG, hDiv, hGrad.trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))⟩

end DropFormation.Manuscript.AppA.Lemma02SlabDivergence
