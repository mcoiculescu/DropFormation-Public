import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Backward testing for the weak evolution in Lemma D.1

On a fixed compact frequency interval the solution and test equations are
paired in the dual of a normed space. The cancellation uses the two integral
equations and accommodates coefficients that are only integrable in time.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DropFormation.Manuscript.AppD.Lemma01WeakEvolution

theorem absolutelyContinuous_integral_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ} {g : ℝ → X} (hg : IntervalIntegrable g volume a b)
    (x₀ : X) : AbsolutelyContinuousOnInterval (fun t => x₀ + ∫ s in a..t, g s) a b := by
  have hscalar := hg.norm.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (left_mem_uIcc (a := a) (b := b))
  rw [absolutelyContinuousOnInterval_iff] at hscalar ⊢
  intro ε hε
  obtain ⟨δ, hδ, hscalar⟩ := hscalar ε hε
  refine ⟨δ, hδ, fun E hE hlength => (Finset.sum_le_sum ?_).trans_lt (hscalar E hE hlength)⟩
  intro i hi
  have he := (mem_ofPred_eq.mp hE).1 i hi
  have hx : IntervalIntegrable g volume a (E.2 i).1 :=
    hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc he.1))
  have hy : IntervalIntegrable g volume a (E.2 i).2 :=
    hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc he.2))
  rw [dist_add_left, dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left hx hy,
    intervalIntegral.integral_interval_sub_left hx.norm hy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The integral equation of an absolutely continuous path whose time derivative is given a.e. -/
theorem eq_add_integral_of_absolutelyContinuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ} {g v : ℝ → X}
    (hg : IntervalIntegrable g volume a b) (hv : AbsolutelyContinuousOnInterval v a b)
    (hderiv : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt v (g t) t) :
    ∀ t ∈ uIcc a b, v t = v a + ∫ s in a..t, g s := by
  let P : ℝ → X := fun t => v a + ∫ s in a..t, g s
  have hP : AbsolutelyContinuousOnInterval P a b := absolutelyContinuous_integral_add hg _
  have hzero : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (v - P) 0 t := by
    filter_upwards [hg.ae_hasDerivAt_integral, hderiv] with t hP' hv' ht
    simpa only [sub_self] using (hv' ht).sub ((hP' ht a left_mem_uIcc).const_add (v a))
  obtain ⟨c, hc⟩ := (hv.sub hP).const_of_ae_hasDerivAt_zero hzero
  have ha : c = 0 := by simpa [P] using (hc a left_mem_uIcc).symm
  intro t ht
  exact sub_eq_zero.mp (hc t ht |>.trans ha)

private theorem absolutelyContinuous_clm_apply {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {L : ℝ → X →L[ℝ] F} {v : ℝ → X} (hL : AbsolutelyContinuousOnInterval L a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun s => L s (v s)) a b := by
  obtain ⟨C, hC⟩ := hL.exists_bound
  obtain ⟨D, hD⟩ := hv.exists_bound
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC a left_mem_uIcc)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD a left_mem_uIcc)
  rw [absolutelyContinuousOnInterval_iff] at hL hv ⊢
  intro ε hε
  let η := ε / (C + D + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₁, hδ₁, hδL⟩ := hL η hη
  obtain ⟨δ₂, hδ₂, hδv⟩ := hv η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hlength => ?_⟩
  have hsL := hδL E hE (hlength.trans_le (min_le_left _ _))
  have hsv := hδv E hE (hlength.trans_le (min_le_right _ _))
  have hdist (i : ℕ) (hi : i ∈ Finset.range E.1) :
      dist (L (E.2 i).1 (v (E.2 i).1)) (L (E.2 i).2 (v (E.2 i).2)) ≤
        C * dist (v (E.2 i).1) (v (E.2 i).2) + D * dist (L (E.2 i).1) (L (E.2 i).2) := by
    let s := (E.2 i).1
    let t := (E.2 i).2
    have he := (mem_ofPred_eq.mp hE).1 i hi
    calc
      dist (L s (v s)) (L t (v t)) ≤ dist (L s (v s)) (L s (v t)) +
          dist (L s (v t)) (L t (v t)) := dist_triangle _ _ _
      _ = ‖L s (v s - v t)‖ + ‖(L s - L t) (v t)‖ := by
        rw [dist_eq_norm, dist_eq_norm, map_sub, sub_apply]
      _ ≤ C * dist (v s) (v t) + D * dist (L s) (L t) := by
        rw [dist_eq_norm, dist_eq_norm, mul_comm D]
        exact add_le_add ((L s).le_of_opNorm_le (hC s he.1) _) <|
          mul_le_mul_of_nonneg_left (hD t he.2) (norm_nonneg _) |>.trans' ((L s - L t).le_opNorm _)
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (C * dist (v (E.2 i).1) (v (E.2 i).2) +
        D * dist (L (E.2 i).1) (L (E.2 i).2)) := Finset.sum_le_sum hdist
    _ ≤ (C + D) * η := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsv.le hC₀)
        (mul_le_mul_of_nonneg_left hsL.le hD₀)
    _ < ε := by
      dsimp [η]
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < C + D + 1)]
      nlinarith only [hε]

/-- A weakly integrated forward equation pairs constantly with an integrated
backward test. The forward identity quantifies over fixed tests only. -/
theorem backward_pairing_of_integral_equations {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a b : ℝ} {A : ℝ → X →L[ℝ] X} {L : ℝ → X →L[ℝ] F}
    {v : ℝ → X} {admissible : X → Prop}
    (hL_int : IntervalIntegrable (fun s => -(L s).comp (A s)) volume a b)
    (hv_int : IntervalIntegrable (fun s => A s (v s)) volume a b)
    (hL : ∀ t ∈ uIcc a b, ∀ z : X, admissible z →
      L t z = L a z - ∫ s in a..t, L s (A s z))
    (h_test : ∀ t ∈ uIcc a b, admissible (v t) ∧ admissible (A t (v t)))
    (hv : ∀ t ∈ uIcc a b, v t = v a + ∫ s in a..t, A s (v s)) :
    ∀ t ∈ uIcc a b, L t (v t) = L a (v a) := by
  let P : ℝ → X →L[ℝ] F := fun t => L a + ∫ s in a..t, -(L s).comp (A s)
  let W : ℝ → X := fun t => v a + ∫ s in a..t, A s (v s)
  have hP : ∀ t ∈ uIcc a b, ∀ z : X, admissible z → P t z = L t z := by
    intro t ht z hz
    have hint := hL_int.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc left_mem_uIcc ht))
    change L a z + (∫ s in a..t, -(L s).comp (A s)) z = L t z
    rw [ContinuousLinearMap.intervalIntegral_apply hint z]
    change L a z + (∫ s in a..t, -L s (A s z)) = L t z
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
    exact (hL t ht z hz).symm
  have hW : EqOn W v (uIcc a b) := fun t ht => (hv t ht).symm
  have hPa : AbsolutelyContinuousOnInterval P a b := absolutelyContinuous_integral_add hL_int _
  have hWa : AbsolutelyContinuousOnInterval W a b := absolutelyContinuous_integral_add hv_int _
  have hQ := absolutelyContinuous_clm_apply hPa hWa
  have hderiv : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (fun s => P s (W s)) 0 t := by
    filter_upwards [hL_int.ae_hasDerivAt_integral, hv_int.ae_hasDerivAt_integral] with t htP htW ht
    have hPd : HasDerivAt P (-(L t).comp (A t)) t :=
      (htP ht a left_mem_uIcc).const_add _
    have hWd : HasDerivAt W (A t (v t)) t := (htW ht a left_mem_uIcc).const_add _
    convert hPd.clm_apply hWd using 1
    simp [hP t ht _ (h_test t ht).2, hW ht]
  obtain ⟨c, hc⟩ := hQ.const_of_ae_hasDerivAt_zero hderiv
  intro t ht
  simpa only [hW ht, hW left_mem_uIcc, hP t ht _ (h_test t ht).1,
    hP a left_mem_uIcc _ (h_test a left_mem_uIcc).1] using
    (hc t ht).trans (hc a left_mem_uIcc).symm

end DropFormation.Manuscript.AppD.Lemma01WeakEvolution
