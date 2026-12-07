import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The first-label clock and its inverse

The first height is extended constantly at the physical endpoints. The
integral of its reciprocal gives the clock with terminal value zero and
an increasing inverse through both endpoints.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairClockConstruction

open Filter Set MeasureTheory
open scoped Topology

/-- The physical first-label clock is the integral of the reciprocal
height. Its inverse has derivative equal to the first height on the
closed clock interval. -/
theorem exists_firstLabelClock_orderIso {T : ℝ} {H : ℝ → ℝ}
    (hT : 0 < T) (hH : ContinuousOn H (Icc 0 T)) (hPos : ∀ t ∈ Icc 0 T, 0 < H t) :
    ∃ e : ℝ ≃o ℝ, e T = 0 ∧
      (∀ t ∈ Icc 0 T, e t = ∫ u in T..t, (H u)⁻¹) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (e : ℝ → ℝ) (H t)⁻¹ t) ∧
      ∀ τ ∈ Icc (e 0) 0, HasDerivAt (e.symm : ℝ → ℝ) (H (e.symm τ)) τ := by
  let U (t : ℝ) := min T (max 0 t)
  let J (t : ℝ) := (H (U t))⁻¹
  let F (t : ℝ) := ∫ u in T..t, J u
  have hU (t : ℝ) : U t ∈ Icc 0 T := ⟨le_min hT.le (le_max_left _ _), min_le_left _ _⟩
  have hUs (t : ℝ) (ht : t ∈ Icc 0 T) : U t = t := by
    simp only [U, max_eq_right ht.1, min_eq_right ht.2]
  have hUC : Continuous U := continuous_const.min (continuous_const.max continuous_id)
  have hHC : Continuous (H ∘ U) := continuousOn_univ.mp
    (hH.comp hUC.continuousOn (fun t _ => hU t))
  have hHP (t : ℝ) : 0 < H (U t) := hPos _ (hU t)
  have hJC : Continuous J := hHC.inv₀ fun t => (hHP t).ne'
  have hFD (t : ℝ) : HasDerivAt F (J t) t :=
    intervalIntegral.integral_hasDerivAt_right (hJC.intervalIntegrable T t)
      (hJC.stronglyMeasurableAtFilter volume (𝓝 t)) hJC.continuousAt
  have hFC : Continuous F := continuous_iff_continuousAt.mpr fun t => (hFD t).continuousAt
  have hMono : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(hFD t).deriv]
    exact inv_pos.mpr (hHP t)
  have hFT : F T = 0 := intervalIntegral.integral_same
  have hUpper (t : ℝ) (ht : T ≤ t) : F t = (t - T) * (H T)⁻¹ := by
    calc
      _ = ∫ u in T..t, (H T)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ht] at hu
        have hU' : U u = T := by
          simp only [U, max_eq_right (hT.le.trans hu.1), min_eq_left hu.1]
        simp only [J, hU']
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hLower (t : ℝ) (ht : t ≤ 0) : F t = F 0 + t * (H 0)⁻¹ := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hJC.intervalIntegrable (μ := volume) T 0) (hJC.intervalIntegrable (μ := volume) 0 t)
    have hI : (∫ u in 0..t, J u) = t * (H 0)⁻¹ := by
      calc
        _ = ∫ u in 0..t, (H 0)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_ge ht] at hu
          have hU' : U u = 0 := by simp only [U, max_eq_left hu.2, min_eq_right hT.le]
          simp only [J, hU']
        _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hI] at hAdd
    exact hAdd.symm
  have hSurj : Function.Surjective F := by
    intro y
    by_cases hTop : 0 ≤ y
    · have hHT := hPos T ⟨hT.le, le_rfl⟩
      refine ⟨T + y * H T, ?_⟩
      rw [hUpper _ (le_add_of_nonneg_right (mul_nonneg hTop hHT.le)), add_sub_cancel_left,
        mul_assoc, mul_inv_cancel₀ hHT.ne', mul_one]
    · by_cases hBottom : y ≤ F 0
      · have hH0 := hPos 0 ⟨le_rfl, hT.le⟩
        refine ⟨(y - F 0) * H 0, ?_⟩
        rw [hLower _ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBottom) hH0.le),
          mul_assoc, mul_inv_cancel₀ hH0.ne', mul_one]
        ring
      · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT.le hFC.continuousOn
          (show y ∈ Icc (F 0) (F T) from ⟨le_of_not_ge hBottom, by rw [hFT]; exact le_of_not_ge hTop⟩)
        exact ⟨t, ht⟩
  let e := hMono.orderIsoOfSurjective F hSurj
  have he : (e : ℝ → ℝ) = F := StrictMono.coe_orderIsoOfSurjective F hMono hSurj
  refine ⟨e, by rw [he]; exact hFT, ?_, ?_, ?_⟩
  · intro t ht
    rw [he]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_ge ht.2] at hu
    simp only [J, hUs u ⟨ht.1.trans hu.1, hu.2⟩]
  · intro t ht
    rw [he]
    simpa only [J, hUs t ht] using hFD t
  · intro τ hτ
    have hPhys : e.symm τ ∈ Icc 0 T := by
      refine ⟨e.le_iff_le.mp ?_, e.le_iff_le.mp ?_⟩
      · simpa only [OrderIso.apply_symm_apply] using hτ.1
      · rw [e.apply_symm_apply, he]
        exact hFT ▸ hτ.2
    have hD : HasDerivAt (e : ℝ → ℝ) (H (e.symm τ))⁻¹ (e.symm τ) := by
      rw [he]
      simpa only [J, hUs _ hPhys] using hFD (e.symm τ)
    have hInv := HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt (x := τ))
      hD (inv_ne_zero (hPos _ hPhys).ne') (Eventually.of_forall e.apply_symm_apply)
    simpa only [inv_inv] using hInv

/-- A physical derivative acquires the first height in the reparametrized
clock. The one-sided statement applies at both ends of the original
interval and on every shorter backward history. -/
theorem hasDerivWithinAt_comp_firstLabelClock {e : ℝ ≃o ℝ} {T a : ℝ} {H f rate : ℝ → ℝ}
    (hEnd : e T = 0) (hPast : e 0 ≤ a)
    (hClock : ∀ u ∈ Icc (e 0) 0, HasDerivAt (e.symm : ℝ → ℝ) (H (e.symm u)) u)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (rate t) (Icc 0 T) t)
    (u : ℝ) (hu : u ∈ Icc a 0) :
    HasDerivWithinAt (f ∘ e.symm) (rate (e.symm u) * H (e.symm u)) (Icc a 0) u := by
  have hCover : MapsTo (e.symm : ℝ → ℝ) (Icc a 0) (Icc 0 T) := by
    intro v hv
    change 0 ≤ e.symm v ∧ e.symm v ≤ T
    refine ⟨e.le_iff_le.mp ?_, e.le_iff_le.mp ?_⟩
    · rw [e.apply_symm_apply]
      exact hPast.trans hv.1
    · rw [e.apply_symm_apply, hEnd]
      exact hv.2
  exact (hf (e.symm u) (hCover hu)).comp u
    (hClock u ⟨hPast.trans hu.1, hu.2⟩).hasDerivWithinAt hCover

/-- Truncating the backward clock at the fixed length either reaches the
physical initial time or gives the full history length. -/
theorem firstLabelHistory_time_cases {e : ℝ ≃o ℝ} {T T₀ : ℝ}
    (hT : 0 < T) (hT₀ : 0 < T₀) (hEnd : e T = 0) :
    let a := max (e 0) (-T₀)
    a ∈ Ico (-T₀) 0 ∧ e 0 ≤ a ∧ (e.symm a = 0 ∨ a = -T₀) := by
  intro a
  have hZero : e 0 < 0 := (e.strictMono hT).trans_eq hEnd
  refine ⟨⟨le_max_right _ _, max_lt_iff.mpr ⟨hZero, neg_lt_zero.mpr hT₀⟩⟩,
    le_max_left _ _, ?_⟩
  rcases le_total (-T₀) (e 0) with h | h
  · left
    change e.symm (max (e 0) (-T₀)) = 0
    rw [max_eq_left h, e.symm_apply_apply]
  · exact Or.inr (max_eq_right h)

end DropFormation.Manuscript.AppE.Lemma01PairClockConstruction
