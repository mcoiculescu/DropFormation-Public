import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Removing the scalar reaction in the limiting pair equation

For each fixed Fourier test, the weak time trace satisfies an integral
equation. The exponential integrating factor converts this equation to the
fixed-test identity for the undamped propagator.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairReaction

open MeasureTheory Filter Set
open scoped ContDiff NNReal Topology
open AbsolutelyContinuousOnInterval

private theorem absolutelyContinuous_exp {v : ℝ → ℝ} {a b : ℝ}
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (v t)) a b := by
  obtain ⟨R, hR⟩ := hv.exists_bound
  have hv_mem (t : ℝ) (ht : t ∈ uIcc a b) : v t ∈ Metric.closedBall (0 : ℝ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR t ht
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn
    (Real.contDiff_exp.continuous_fderiv (by norm_num : (1 : ℕ∞ω) ≠ 0)).continuousOn
  let D : ℝ≥0 := ⟨max C 1, zero_le_one.trans (le_max_right _ _)⟩
  have hD : 0 < (D : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
  have hLip : LipschitzOnWith D Real.exp (Metric.closedBall (0 : ℝ) R) :=
    (convex_closedBall (0 : ℝ) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => Real.differentiable_exp x) (fun x hx => (hC x hx).trans (le_max_left _ _))
  rw [absolutelyContinuousOnInterval_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hv (ε / (D : ℝ)) (div_pos hε hD)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (D : ℝ) * dist (v (E.2 i).1) (v (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := (mem_ofPred_eq.mp hE).1 i hi
      exact hLip.dist_le_mul _ (hv_mem _ hm.1) _ (hv_mem _ hm.2)
    _ < ε := by
      rw [← Finset.mul_sum, mul_comm]
      exact (lt_div_iff₀ hD).mp (h E hE hlen)

private theorem realTrace_integratingFactor {p q c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hc : IntervalIntegrable c volume s t) (hq : IntervalIntegrable q volume s t)
    (hRhs : IntervalIntegrable (fun u => c u * p u + q u) volume s t)
    (hTrace : ∀ v ∈ Icc s t, p v = p s + ∫ u in s..v, c u * p u + q u) :
    let E := fun v : ℝ => Real.exp (-(∫ u in s..v, c u))
    ∀ v ∈ Icc s t, E v * p v = p s + ∫ u in s..v, E u * q u := by
  let P (v : ℝ) := p s + ∫ u in s..v, c u * p u + q u
  let A (v : ℝ) := ∫ u in s..v, -c u
  let E (v : ℝ) := Real.exp (A v)
  have hA : AbsolutelyContinuousOnInterval A s t :=
    hc.neg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hP : AbsolutelyContinuousOnInterval P s t := by
    have hP₀ : AbsolutelyContinuousOnInterval (fun u => ∫ v in s..u, c v * p v + q v) s t :=
      hRhs.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hConst : AbsolutelyContinuousOnInterval (fun _ : ℝ => p s) s t := by
      unfold AbsolutelyContinuousOnInterval
      simp only [dist_self, Finset.sum_const_zero]
      exact tendsto_const_nhds
    exact hConst.fun_add hP₀
  have hE : AbsolutelyContinuousOnInterval E s t := absolutelyContinuous_exp hA
  have hE_id (v : ℝ) : E v = Real.exp (-(∫ u in s..v, c u)) := by
    dsimp only [E, A]
    rw [intervalIntegral.integral_neg]
  have hQ : IntervalIntegrable (fun v => E v * q v) volume s t := hq.continuousOn_mul hE.continuousOn
  let J (v : ℝ) := ∫ u in s..v, E u * q u
  let B (v : ℝ) := E v * P v - J v
  have hJ : AbsolutelyContinuousOnInterval J s t :=
    hQ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hB : AbsolutelyContinuousOnInterval B s t := by
    exact (hE.fun_mul hP).fun_sub hJ
  have hB_deriv : ∀ᵐ v, v ∈ uIcc s t → HasDerivAt B 0 v := by
    filter_upwards [hc.neg.ae_hasDerivAt_integral, hRhs.ae_hasDerivAt_integral,
      hQ.ae_hasDerivAt_integral] with v hAv hPv hJv hv
    have hv' : v ∈ Icc s t := by simpa only [uIcc_of_le hst] using hv
    have hPv' : HasDerivAt P (c v * p v + q v) v :=
      (hPv hv s left_mem_uIcc).const_add (p s)
    have hEv : HasDerivAt E (E v * -c v) v := (hAv hv s left_mem_uIcc).exp
    have hEP : HasDerivAt (fun u => E u * P u) (E v * q v) v := by
      refine (hEv.mul hPv').congr_deriv ?_
      rw [show P v = p v from (hTrace v hv').symm]
      ring
    simpa only [B, sub_self] using hEP.fun_sub (hJv hv s left_mem_uIcc)
  obtain ⟨C, hC⟩ := hB.const_of_ae_hasDerivAt_zero hB_deriv
  have hStart : C = p s := by
    rw [← hC s left_mem_uIcc]
    simp only [B, E, A, J, P, intervalIntegral.integral_same, Real.exp_zero, one_mul, sub_zero, add_zero]
  change ∀ v ∈ Icc s t, Real.exp (-(∫ u in s..v, c u)) * p v =
    p s + ∫ u in s..v, Real.exp (-(∫ w in s..u, c w)) * q u
  intro v hv
  simp_rw [← hE_id]
  have hb : E v * p v - J v = p s := by
    have hBv := (hC v (Icc_subset_uIcc hv)).trans hStart
    change E v * (p s + ∫ u in s..v, c u * p u + q u) - J v = p s at hBv
    rwa [← hTrace v hv] at hBv
  exact sub_eq_iff_eq_add.mp hb

/-- Multiplying a fixed-test trace by the scalar integrating factor removes the reaction. -/
theorem fixedTrace_integratingFactor {p q : ℝ → ℂ} {c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hc : IntervalIntegrable c volume s t) (hq : IntervalIntegrable q volume s t)
    (hRhs : IntervalIntegrable (fun u => c u • p u + q u) volume s t)
    (hTrace : ∀ v ∈ Icc s t, p v = p s + ∫ u in s..v, c u • p u + q u) :
    let E := fun v : ℝ => Real.exp (-(∫ u in s..v, c u))
    IntervalIntegrable (fun v => E v • q v) volume s t ∧
      ∀ v ∈ Icc s t, E v • p v = p s + ∫ u in s..v, E u • q u := by
  intro E
  have hE : ContinuousOn E (uIcc s t) := Real.continuous_exp.comp_continuousOn
    (hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.neg
  have hQ : IntervalIntegrable (fun v => E v • q v) volume s t := hq.continuousOn_smul hE
  refine ⟨hQ, fun v hv => ?_⟩
  have hsub : uIcc s v ⊆ uIcc s t := by
    rw [uIcc_of_le hv.1, uIcc_of_le hst]
    exact Icc_subset_Icc_right hv.2
  have hproject (L : ℂ →L[ℝ] ℝ) :
      L (E v • p v) = L (p s + ∫ u in s..v, E u • q u) := by
    have hqL : IntervalIntegrable (fun u => L (q u)) volume s t :=
      ⟨L.integrable_comp hq.1, L.integrable_comp hq.2⟩
    have hRhsL : IntervalIntegrable (fun u => c u * L (p u) + L (q u)) volume s t :=
      ⟨by simpa only [IntegrableOn, Function.comp_def, L.map_add, L.map_smul, smul_eq_mul]
          using L.integrable_comp hRhs.1,
       by simpa only [IntegrableOn, Function.comp_def, L.map_add, L.map_smul, smul_eq_mul]
          using L.integrable_comp hRhs.2⟩
    have hTraceL (w : ℝ) (hw : w ∈ Icc s t) :
        L (p w) = L (p s) + ∫ u in s..w, c u * L (p u) + L (q u) := by
      have hsubw : uIcc s w ⊆ uIcc s t := by
        rw [uIcc_of_le hw.1, uIcc_of_le hst]
        exact Icc_subset_Icc_right hw.2
      have hEq := congrArg L (hTrace w hw)
      rw [L.map_add, ← L.intervalIntegral_comp_comm (hRhs.mono_set hsubw)] at hEq
      simpa only [Function.comp_apply, L.map_add, L.map_smul, smul_eq_mul] using hEq
    rw [L.map_smul, L.map_add, ← L.intervalIntegral_comp_comm (hQ.mono_set hsub)]
    simpa only [Function.comp_apply, L.map_smul, smul_eq_mul] using
      realTrace_integratingFactor hst hc hqL hRhsL hTraceL v hv
  exact Complex.ext (hproject Complex.reCLM) (hproject Complex.imCLM)

end DropFormation.Manuscript.AppE.Lemma01PairReaction
