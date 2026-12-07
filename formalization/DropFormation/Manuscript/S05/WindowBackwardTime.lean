import DropFormation.Manuscript.AppC.Lemma05CylinderPropagator
import DropFormation.Manuscript.AppD.Lemma01WeakEvolution

/-!
# Time integration for the backward cylinder multiplier

The lower time endpoint contributes the negative dilated symbol. Its
contribution cancels the symbol term in the time derivative of the
mode, leaving the forcing in the time integral.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardTime

open AbsolutelyContinuousOnInterval Filter MeasureTheory Set
open AppC.Lemma05CylinderPropagator AppC.Lemma05CylinderSymbol AppD.Lemma01WeakEvolution
open scoped Interval

private theorem absolutelyContinuous_of_dist_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y}
    {s t C : ℝ} (hg : AbsolutelyContinuousOnInterval g s t) (hC : 0 ≤ C)
    (hfg : ∀ x ∈ uIcc s t, ∀ y ∈ uIcc s t, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f s t := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hSum⟩ := hg (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun P hP hLen => ?_⟩
  have hEnds : ∀ i ∈ Finset.range P.1, (P.2 i).1 ∈ uIcc s t ∧ (P.2 i).2 ∈ uIcc s t := hP.1
  have hDist := Finset.sum_le_sum fun i hi =>
    hfg (P.2 i).1 (hEnds i hi).1 (P.2 i).2 (hEnds i hi).2
  rw [← Finset.mul_sum] at hDist
  calc
    _ ≤ C * ∑ i ∈ Finset.range P.1, dist (g (P.2 i).1) (g (P.2 i).2) := hDist
    _ ≤ (C + 1) * ∑ i ∈ Finset.range P.1, dist (g (P.2 i).1) (g (P.2 i).2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hSum P hP hLen) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Integrating an almost-everywhere derivative of an absolutely continuous
Banach-valued function recovers its increment between the endpoints. -/
theorem integral_eq_sub_of_ae_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z f : ℝ → E} {s t : ℝ}
    (hz : AbsolutelyContinuousOnInterval z s t) (hf : IntervalIntegrable f volume s t)
    (hDeriv : ∀ᵐ r ∂volume.restrict (uIcc s t), HasDerivAt z (f r) r) :
    (∫ r in s..t, f r) = z t - z s := by
  have hA := (ae_restrict_iff' measurableSet_uIcc).1 hDeriv
  have hEq := eq_add_integral_of_absolutelyContinuous hf hz hA t right_mem_uIcc
  rw [hEq]
  abel

/-- The parameter bounds in Lemma C.5 make the time coefficient at each
fixed frequency interval integrable. -/
theorem intervalIntegrable_dilatedSymbol {R e scale : ℝ → ℝ} {s t K lo hi : ℝ}
    (hst : s ≤ t) (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi)
    (hR : AEMeasurable R (volume.restrict (Ioc s t)))
    (he : AEMeasurable e (volume.restrict (Ioc s t)))
    (hScale : AEMeasurable scale (volume.restrict (Ioc s t)))
    (hParams : ∀ᵐ r ∂volume.restrict (Ioc s t),
      R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) (k : ℝ) :
    IntervalIntegrable (fun r => dilatedSymbol (R r) (e r) (scale r) k) volume s t := by
  obtain ⟨A, _, _, _, _, _, hBound⟩ := uniform_dilatedSymbol_bounds hK hlo hhi
  let B : ℝ := A * (1 + |k|)
  have hConst : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc s t)) :=
    ((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable s t).1
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    (hConst.mono' (aemeasurable_dilatedSymbol hR he hScale k).aestronglyMeasurable ?_)
  exact hParams.mono fun r hr => (hBound (R r) hr.1 (e r) hr.2.1 (scale r) hr.2.2 k).1

/-- Differentiation in the starting time gives the backward equation for
the actual cylinder multiplier, almost everywhere in the time interval. -/
theorem ae_hasDerivAt_cylindricalWindowPropagator_start {R e scale : ℝ → ℝ} {s t k : ℝ}
    (hA : IntervalIntegrable (fun r => dilatedSymbol (R r) (e r) (scale r) k) volume s t) :
    ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt (fun q => cylindricalWindowPropagator R e scale q t k)
        (-dilatedSymbol (R r) (e r) (scale r) k *
          cylindricalWindowPropagator R e scale r t k) r := by
  let a r := dilatedSymbol (R r) (e r) (scale r) k
  have hReverse : (fun r => ∫ q in r..t, a q) = fun r => -(∫ q in t..r, a q) :=
    funext fun r => intervalIntegral.integral_symm t r
  filter_upwards [ae_restrict_of_ae hA.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_uIcc] with r hInt hr
  have hPhase : HasDerivAt (fun r => ∫ q in r..t, a q) (-a r) r := by
    rw [hReverse]
    exact (hInt hr t right_mem_uIcc).neg
  change HasDerivAt (fun q => Complex.exp (∫ p in q..t, a p))
    (-a r * Complex.exp (∫ p in r..t, a p)) r
  simpa only [mul_comm] using hPhase.cexp

private theorem absolutelyContinuous_cylindricalWindowPropagator_start
    {R e scale : ℝ → ℝ} {s t k : ℝ}
    (hA : IntervalIntegrable (fun r => dilatedSymbol (R r) (e r) (scale r) k) volume s t) :
    AbsolutelyContinuousOnInterval (fun r => cylindricalWindowPropagator R e scale r t k) s t := by
  let a r := dilatedSymbol (R r) (e r) (scale r) k
  let p r := ∫ q in r..t, a q
  have hReverse : p = fun r => -(∫ q in t..r, a q) :=
    funext fun r => intervalIntegral.integral_symm t r
  have hp : AbsolutelyContinuousOnInterval p s t := by
    rw [hReverse]
    have hPrim : AbsolutelyContinuousOnInterval (fun r => ∫ q in t..r, a q) s t := by
      simpa only [zero_add] using (absolutelyContinuous_integral_add hA.symm (0 : ℂ)).symm
    exact hPrim.fun_neg
  obtain ⟨B, hB⟩ := hp.exists_bound
  let S := Metric.closedBall (0 : ℂ) B
  have hexp : ContDiffOn ℝ 1 Complex.exp S := Complex.contDiff_exp.contDiffOn
  obtain ⟨C, hC⟩ := hexp.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine absolutelyContinuous_of_dist_le hp C.coe_nonneg fun x hx y hy => ?_
  have hP (r : ℝ) (hr : r ∈ uIcc s t) : p r ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hB r hr
  exact hC.dist_le_mul (p x) (hP x hx) (p y) (hP y hy)

/-- The backward equation integrated between any two starting times in
the window, with the terminal time held fixed. -/
theorem cylindricalWindowPropagator_start_sub_eq_integral
    {R e scale : ℝ → ℝ} {s t k r₁ r₂ : ℝ}
    (hA : IntervalIntegrable (fun r => dilatedSymbol (R r) (e r) (scale r) k) volume s t)
    (h₁ : r₁ ∈ uIcc s t) (h₂ : r₂ ∈ uIcc s t) :
    cylindricalWindowPropagator R e scale r₂ t k - cylindricalWindowPropagator R e scale r₁ t k =
      ∫ r in r₁..r₂, -dilatedSymbol (R r) (e r) (scale r) k *
        cylindricalWindowPropagator R e scale r t k := by
  have hSub := ordConnected_uIcc.uIcc_subset h₁ h₂
  have hμ := absolutelyContinuous_cylindricalWindowPropagator_start hA
  have hInt := hA.neg.mul_continuousOn hμ.continuousOn
  exact (integral_eq_sub_of_ae_hasDerivAt (hμ.mono hSub) (hInt.mono_set hSub)
    (ae_restrict_of_ae_restrict_of_subset hSub
      (ae_hasDerivAt_cylindricalWindowPropagator_start hA))).symm

/-- An absolutely continuous frequency mode satisfying the inhomogeneous
cylinder equation obeys the exact Duhamel identity at the terminal time. -/
theorem scalar_duhamel_of_ae_hasDerivAt {R e scale : ℝ → ℝ} {z F : ℝ → ℂ} {s t k : ℝ}
    (hA : IntervalIntegrable (fun r => dilatedSymbol (R r) (e r) (scale r) k) volume s t)
    (hz : AbsolutelyContinuousOnInterval z s t) (hF : IntervalIntegrable F volume s t)
    (hODE : ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt z (dilatedSymbol (R r) (e r) (scale r) k * z r + F r) r) :
    z t = cylindricalWindowPropagator R e scale s t k * z s +
      ∫ r in s..t, cylindricalWindowPropagator R e scale r t k * F r := by
  let μ r := cylindricalWindowPropagator R e scale r t k
  have hμ := absolutelyContinuous_cylindricalWindowPropagator_start hA
  have hProd : AbsolutelyContinuousOnInterval (fun r => μ r * z r) s t := hμ.fun_smul hz
  have hInt : IntervalIntegrable (fun r => μ r * F r) volume s t :=
    hF.continuousOn_mul hμ.continuousOn
  have hProdDeriv : ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt (fun r => μ r * z r) (μ r * F r) r := by
    filter_upwards [ae_hasDerivAt_cylindricalWindowPropagator_start hA, hODE] with r hBack hZ
    exact (hBack.fun_mul hZ).congr_deriv (by ring)
  have h := integral_eq_sub_of_ae_hasDerivAt hProd hInt hProdDeriv
  have hDiag : μ t = 1 := by simp [μ, cylindricalWindowPropagator]
  change (∫ r in s..t, μ r * F r) = μ t * z t - μ s * z s at h
  rw [hDiag, one_mul] at h
  calc
    z t = μ s * z s + (z t - μ s * z s) := by abel
    _ = _ := by rw [← h]

end DropFormation.Manuscript.S05.WindowBackwardTime
