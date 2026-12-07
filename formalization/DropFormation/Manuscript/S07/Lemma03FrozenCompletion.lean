import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Completion of the frozen evolution in Lemma 7.3

The difference estimate makes the approximate paths Cauchy in the uniform
norm with values in (Y). Applying the frozen operator then gives uniform
convergence of the right-hand sides in (X). Integrating the approximate
equations identifies the derivative of the limit in (X) on the closed
time interval.
-/

namespace DropFormation.Manuscript.S07.Lemma03FrozenCompletion

open Filter MeasureTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem cauchySeq_of_difference_estimate {T C : ℝ}
    {xₙ : ℕ → Y} {fₙ : ℕ → C(Icc (0 : ℝ) T, X)}
    {vₙ : ℕ → C(Icc (0 : ℝ) T, Y)}
    (hC : 0 ≤ C) (hx : CauchySeq xₙ) (hf : CauchySeq fₙ)
    (hEstimate : ∀ m n,
      ‖vₙ m - vₙ n‖ ≤ C * (‖xₙ m - xₙ n‖ + ‖fₙ m - fₙ n‖)) :
    CauchySeq vₙ := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := (ε / (C + 1)) / 2
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hδ : 0 < δ := half_pos (div_pos hε hC1)
  obtain ⟨Nx, hNx⟩ := Metric.cauchySeq_iff.mp hx δ hδ
  obtain ⟨Nf, hNf⟩ := Metric.cauchySeq_iff.mp hf δ hδ
  refine ⟨max Nx Nf, fun m hm n hn ↦ ?_⟩
  have hxd : ‖xₙ m - xₙ n‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hNx m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)).le
  have hfd : ‖fₙ m - fₙ n‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hNf m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)).le
  calc
    dist (vₙ m) (vₙ n) = ‖vₙ m - vₙ n‖ := dist_eq_norm _ _
    _ ≤ C * (‖xₙ m - xₙ n‖ + ‖fₙ m - fₙ n‖) := hEstimate m n
    _ ≤ C * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hxd hfd) hC
    _ < (C + 1) * (δ + δ) :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right C zero_lt_one) (add_pos hδ hδ)
    _ = ε := by
      dsimp [δ]
      rw [add_halves, mul_div_cancel₀ ε hC1.ne']

private theorem continuous_intervalIntegral_extend [CompleteSpace X] {T : ℝ} (hT : 0 ≤ T)
    (t : Icc (0 : ℝ) T) :
    Continuous (fun F : C(Icc (0 : ℝ) T, X) ↦
      ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT F r) := by
  have hlip : LipschitzWith ⟨(t : ℝ), t.property.1⟩
      (fun F : C(Icc (0 : ℝ) T, X) ↦
        ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT F r) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro F G
    have hF : Continuous (IccExtend hT F) := F.continuous.Icc_extend'
    have hG : Continuous (IccExtend hT G) := G.continuous.Icc_extend'
    have hBound (r : ℝ) : ‖IccExtend hT F r - IccExtend hT G r‖ ≤ ‖F - G‖ := by
      change ‖(F - G) (projIcc 0 T hT r)‖ ≤ ‖F - G‖
      exact (F - G).norm_coe_le_norm _
    change dist (∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT F r)
        (∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT G r) ≤ (t : ℝ) * dist F G
    calc
      _ = ‖∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT F r - IccExtend hT G r‖ := by
        rw [dist_eq_norm, intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
          (hG.intervalIntegrable _ _)]
      _ ≤ ‖F - G‖ * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hBound r
      _ = (t : ℝ) * dist F G := by
        rw [sub_zero, abs_of_nonneg t.property.1, dist_eq_norm, mul_comm]
  exact hlip.continuous

private theorem eq_add_intervalIntegral_of_path_derivative [CompleteSpace X] {T : ℝ}
    (hT : 0 ≤ T)
    (J : Y →L[ℝ] X) {v : C(Icc (0 : ℝ) T, Y)} {d : C(Icc (0 : ℝ) T, X)}
    (hder : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ J (IccExtend hT v r)) (d t) (Icc 0 T) (t : ℝ))
    (t : Icc (0 : ℝ) T) :
    J (v t) = J (v ⟨0, left_mem_Icc.2 hT⟩) +
      ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT d r := by
  have hd : Continuous (IccExtend hT d) := d.continuous.Icc_extend'
  have hvExtend : Continuous (IccExtend hT v) := v.continuous.Icc_extend'
  have hv : Continuous (fun r ↦ J (IccExtend hT v r)) :=
    J.continuous.comp hvExtend
  have hInterior (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (t : ℝ)) :
      HasDerivAt (fun s ↦ J (IccExtend hT v s)) (IccExtend hT d r) r := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
    rw [IccExtend_of_mem hT d hrT]
    exact (hder ⟨r, hrT⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le t.property.2))
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    hv.continuousOn hInterior (hd.intervalIntegrable 0 (t : ℝ))
  simp only [IccExtend_val, IccExtend_left] at hIntegral
  rw [hIntegral]
  abel

/-- Uniform limits of the solution paths and their right-hand sides preserve
the equation in (X), including the derivatives within the interval at its
endpoints. -/
theorem hasDerivWithinAt_of_frozenPath_limits [CompleteSpace X] {T : ℝ} (hT : 0 ≤ T)
    (J : Y →L[ℝ] X)
    {vₙ : ℕ → C(Icc (0 : ℝ) T, Y)} {v : C(Icc (0 : ℝ) T, Y)}
    {dₙ : ℕ → C(Icc (0 : ℝ) T, X)} {d : C(Icc (0 : ℝ) T, X)}
    (hv : Tendsto vₙ atTop (𝓝 v)) (hd : Tendsto dₙ atTop (𝓝 d))
    (hder : ∀ n (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r ↦ J (IccExtend hT (vₙ n) r)) (dₙ n t) (Icc 0 T) (t : ℝ))
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r ↦ J (IccExtend hT v r)) (d t) (Icc 0 T) (t : ℝ) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 hT⟩
  have hEval (s : Icc (0 : ℝ) T) :
      Tendsto (fun n ↦ J (vₙ n s)) atTop (𝓝 (J (v s))) :=
    (J.comp (ContinuousMap.evalCLM ℝ s)).continuous.continuousAt.tendsto.comp hv
  have hIdentity (s : Icc (0 : ℝ) T) :
      J (v s) = J (v t₀) + ∫ r in (0 : ℝ)..(s : ℝ), IccExtend hT d r := by
    have hIncrements (n : ℕ) :
        J (vₙ n s) = J (vₙ n t₀) + ∫ r in (0 : ℝ)..(s : ℝ), IccExtend hT (dₙ n) r :=
      eq_add_intervalIntegral_of_path_derivative hT J (hder n) s
    have hIntegral :
        Tendsto (fun n ↦ ∫ r in (0 : ℝ)..(s : ℝ), IccExtend hT (dₙ n) r) atTop
          (𝓝 (∫ r in (0 : ℝ)..(s : ℝ), IccExtend hT d r)) :=
      (continuous_intervalIntegral_extend (X := X) hT s).continuousAt.tendsto.comp hd
    exact tendsto_nhds_unique ((hEval s).congr' (Eventually.of_forall hIncrements))
      ((hEval t₀).add hIntegral)
  let : Fact ((t : ℝ) ∈ Icc 0 T) := ⟨t.property⟩
  have hdExtend : Continuous (IccExtend hT d) := d.continuous.Icc_extend'
  have hCont : ContinuousOn (IccExtend hT d) (Icc 0 T) := hdExtend.continuousOn
  have hInt : IntervalIntegrable (IccExtend hT d) volume 0 (t : ℝ) :=
    hdExtend.intervalIntegrable 0 (t : ℝ)
  have hPrimitive :
      HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, IccExtend hT d r)
        (IccExtend hT d (t : ℝ)) (Icc 0 T) (t : ℝ) :=
    intervalIntegral.integral_hasDerivWithinAt_right hInt
      (hCont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (t : ℝ))
      (hCont _ t.property)
  rw [IccExtend_val] at hPrimitive
  refine (hPrimitive.const_add (J (v t₀))).congr_of_mem ?_ t.property
  intro s hs
  rw [IccExtend_of_mem hT v hs]
  exact hIdentity ⟨s, hs⟩

/-- Convergent data and the uniform difference estimate give a limit in
the uniform (Y)-path norm. Its (X)-valued derivative equals the limit of
the approximate right-hand sides uniformly on the same closed interval. -/
theorem exists_frozenPath_of_approximation [CompleteSpace X] [CompleteSpace Y]
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (J A : Y →L[ℝ] X)
    {xₙ : ℕ → Y} {x : Y} {fₙ : ℕ → C(Icc (0 : ℝ) T, X)}
    {f : C(Icc (0 : ℝ) T, X)} {vₙ : ℕ → C(Icc (0 : ℝ) T, Y)}
    (hx : Tendsto xₙ atTop (𝓝 x)) (hf : Tendsto fₙ atTop (𝓝 f))
    (hInit : ∀ n, vₙ n ⟨0, left_mem_Icc.2 hT⟩ = xₙ n)
    (hder : ∀ n (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r ↦ J (IccExtend hT (vₙ n) r))
        (A (vₙ n t) + fₙ n t) (Icc 0 T) (t : ℝ))
    (hEstimate : ∀ m n,
      ‖vₙ m - vₙ n‖ ≤ C * (‖xₙ m - xₙ n‖ + ‖fₙ m - fₙ n‖)) :
    ∃ v : C(Icc (0 : ℝ) T, Y), Tendsto vₙ atTop (𝓝 v) ∧
      v ⟨0, left_mem_Icc.2 hT⟩ = x ∧
      Tendsto (fun n ↦ A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (vₙ n) + fₙ n)
        atTop (𝓝 (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f)) ∧
      ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (fun r ↦ J (IccExtend hT v r))
        (A (v t) + f t) (Icc 0 T) (t : ℝ) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_difference_estimate hC hx.cauchySeq hf.cauchySeq hEstimate)
  let t₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 hT⟩
  have hStart : Tendsto (fun n ↦ vₙ n t₀) atTop (𝓝 (v t₀)) :=
    (ContinuousMap.evalCLM ℝ t₀).continuous.continuousAt.tendsto.comp hv
  have hvInit : v t₀ = x :=
    tendsto_nhds_unique hStart (hx.congr' (Eventually.of_forall fun n ↦ (hInit n).symm))
  let post := A.compLeftContinuous ℝ (Icc (0 : ℝ) T)
  have hPost : Tendsto (fun n ↦ post (vₙ n)) atTop (𝓝 (post v)) :=
    post.continuous.continuousAt.tendsto.comp hv
  have hRhs := hPost.add hf
  exact ⟨v, hv, hvInit, hRhs,
    hasDerivWithinAt_of_frozenPath_limits hT J hv hRhs hder⟩

end DropFormation.Manuscript.S07.Lemma03FrozenCompletion
