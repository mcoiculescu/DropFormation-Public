import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NormNum

/-!
# Compactness of the slab heights in Lemma B.1

The height and first derivative are packed as one function on the closed
axial interval. Arzelà–Ascoli gives compactness of the closure in the
supremum norm, and uniform convergence preserves the derivative relation
in the interior. This uses the compactness argument of Appendix A.2 on
the axial interval and with the slope bounds of Appendix B.1.
-/

namespace DropFormation.Manuscript.AppB.Lemma01CompactHeight

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

noncomputable section

abbrev HeightInterval := Icc (-1 : ℝ) 1

abbrev HeightJet := HeightInterval →ᵇ (ℝ × ℝ)

private instance : CompactSpace HeightInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The local value and derivative bounds for the positive slab profiles. -/
def HeightClass (K : ℝ) (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ (∀ z, 0 < h z) ∧ ∀ z ∈ HeightInterval,
    ((9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) ∧
      |deriv h z| ≤ K ∧ |deriv (deriv h) z| ≤ K

/-- The bounds on the open unit interval extend to its endpoints by continuity. -/
theorem heightClass_of_interior_bounds {K : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z)
    (hHeight : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K)
    (hCurvature : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ K) : HeightClass K h := by
  have hOrder : ContDiff ℝ ((1 : ℕ∞ω) + 1) h := by
    rw [show (1 : ℕ∞ω) + 1 = 2 by norm_num]
    exact hh
  have hFirst := (contDiff_succ_iff_deriv.mp hOrder).2.2
  refine ⟨hh, hPos, fun z hz => ?_⟩
  have hz' : z ∈ closure (Ioo (-1 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact ⟨⟨le_on_closure (fun y hy => (hHeight y hy).1)
      continuous_const.continuousOn hh.continuous.continuousOn hz',
    le_on_closure (fun y hy => (hHeight y hy).2)
      hh.continuous.continuousOn continuous_const.continuousOn hz'⟩,
    le_on_closure hSlope hFirst.continuous.abs.continuousOn continuous_const.continuousOn hz',
    le_on_closure hCurvature hFirst.continuous_deriv_one.abs.continuousOn continuous_const.continuousOn hz'⟩

/-- The two coefficients of a slab profile as a bounded continuous function. -/
def heightJet (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) : HeightJet :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (h z, deriv h z),
    (hh.continuous.comp continuous_subtype_val).prodMk
      ((hh.continuous_deriv (by norm_num)).comp continuous_subtype_val)⟩

def heightJetFamily (K : ℝ) : Set HeightJet :=
  {p | ∃ (h : ℝ → ℝ) (hh : HeightClass K h), p = heightJet h hh.1}

theorem heightJet_mem_family {K : ℝ} {h : ℝ → ℝ} (hh : HeightClass K h) :
    heightJet h hh.1 ∈ heightJetFamily K := ⟨h, hh, rfl⟩

private def heightJetBox (K : ℝ) : Set (ℝ × ℝ) :=
  Icc (9 / 10 : ℝ) (11 / 10) ×ˢ Icc (-K) K

private theorem isCompact_heightJetBox (K : ℝ) : IsCompact (heightJetBox K) :=
  isCompact_Icc.prod isCompact_Icc

private theorem heightJet_mem_box {K : ℝ} {p : HeightJet} (hp : p ∈ heightJetFamily K)
    (z : HeightInterval) : p z ∈ heightJetBox K := by
  obtain ⟨h, hh, rfl⟩ := hp
  exact ⟨(hh.2.2 z z.2).1, abs_le.mp (hh.2.2 z z.2).2.1⟩

private theorem lipschitzOnWith_of_deriv_bound {K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hBound : ∀ z ∈ HeightInterval, |deriv f z| ≤ K) :
    LipschitzOnWith (Real.toNNReal (K + 1)) f HeightInterval := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := deriv f) (fun z _ => (hf z).hasDerivAt.hasDerivWithinAt)
  intro z hz
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (add_nonneg hK zero_le_one), Real.norm_eq_abs]
  exact (hBound z hz).trans (le_add_of_nonneg_right zero_le_one)

private theorem dist_heightJet_apply_le {K : ℝ} (hK : 0 ≤ K) {h : ℝ → ℝ}
    (hh : HeightClass K h) (x y : HeightInterval) :
    dist (heightJet h hh.1 x) (heightJet h hh.1 y) ≤ (K + 1) * dist x y := by
  have hH := lipschitzOnWith_of_deriv_bound hK (hh.1.differentiable (by norm_num))
    (fun z hz => (hh.2.2 z hz).2.1)
  have hD := lipschitzOnWith_of_deriv_bound hK hh.1.differentiable_deriv_two
    (fun z hz => (hh.2.2 z hz).2.2)
  have hL : 0 ≤ K + 1 := add_nonneg hK zero_le_one
  change max (dist (h x) (h y)) (dist (deriv h x) (deriv h y)) ≤ (K + 1) * dist x y
  rw [Subtype.dist_eq]
  exact max_le (by simpa only [Real.coe_toNNReal _ hL] using hH.dist_le_mul x x.2 y y.2)
    (by simpa only [Real.coe_toNNReal _ hL] using hD.dist_le_mul x x.2 y y.2)

/-- The slab profiles have compact closure in the common height-and-slope norm. -/
theorem isCompact_closure_heightJetFamily {K : ℝ} (hK : 0 ≤ K) :
    IsCompact (closure (heightJetFamily K)) := by
  apply BoundedContinuousFunction.arzela_ascoli (heightJetBox K) (isCompact_heightJetBox K) (heightJetFamily K)
  · exact fun _ z hp => heightJet_mem_box hp z
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hL : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
    refine ⟨ε / (K + 1), div_pos hε hL, ?_⟩
    intro y hy p
    obtain ⟨h, hh, hp⟩ := p.2
    rw [hp]
    exact (dist_heightJet_apply_le hK hh x y).trans_lt <| calc
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left ((dist_comm x y).trans_lt hy) hL
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hL.ne']

private theorem closure_heightJet_mem_box {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) (z : HeightInterval) : p z ∈ heightJetBox K :=
  closure_minimal (fun _ hq => heightJet_mem_box hq z)
    ((isCompact_heightJetBox K).isClosed.preimage
      (BoundedContinuousFunction.lipschitz_eval_const z).continuous) hp

theorem closure_heightJet_bounds {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) (z : HeightInterval) :
    ((9 / 10 : ℝ) ≤ (p z).1 ∧ (p z).1 ≤ 11 / 10) ∧ |(p z).2| ≤ K := by
  have hBox := closure_heightJet_mem_box hp z
  exact ⟨hBox.1, abs_le.mpr hBox.2⟩

private def extendHeightJet (p : HeightJet) (z : ℝ) : ℝ × ℝ :=
  p (projIcc (-1) 1 (by norm_num) z)

private theorem extendHeightJet_apply (p : HeightJet) {z : ℝ} (hz : z ∈ HeightInterval) :
    extendHeightJet p z = p ⟨z, hz⟩ := by
  unfold extendHeightJet
  rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz]

private theorem continuous_extendHeightJet (p : HeightJet) : Continuous (extendHeightJet p) :=
  p.continuous.comp continuous_projIcc

private theorem hasDerivAt_extendHeightJet {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => (extendHeightJet p x).1) (extendHeightJet p z).2 z := by
  let A := heightJetFamily K
  have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hT : Tendsto (fun q : HeightJet => q) (𝓝[A] p) (𝓝 p) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hUniform : TendstoUniformlyOn extendHeightJet (extendHeightJet p) (𝓝[A] p) HeightInterval := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hT ε hε] with q hq x hx
    rw [extendHeightJet_apply p hx, extendHeightJet_apply q hx]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt ((dist_comm p q).trans_lt hq)
  have hValue := uniformContinuous_fst.comp_tendstoUniformlyOn hUniform
  have hSlope := uniformContinuous_snd.comp_tendstoUniformlyOn hUniform
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hSlope.mono Ioo_subset_Icc_self) ?_
    (fun x hx => hValue.tendsto_at (Ioo_subset_Icc_self hx)) hz
  filter_upwards [self_mem_nhdsWithin (s := A) (a := p)] with q hq x hx
  obtain ⟨h, hh, rfl⟩ := hq
  have hs : extendHeightJet (heightJet h hh.1) x = (h x, deriv h x) :=
    extendHeightJet_apply (heightJet h hh.1) (Ioo_subset_Icc_self hx)
  change HasDerivAt (fun y => (extendHeightJet (heightJet h hh.1) y).1)
    (extendHeightJet (heightJet h hh.1) x).2 x
  rw [hs]
  apply ((hh.1.differentiable (by norm_num) x).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact congrArg Prod.fst (extendHeightJet_apply (heightJet h hh.1) (Ioo_subset_Icc_self hy))

private theorem extendHeightJet_fst_pos {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) (x : ℝ) : 0 < (extendHeightJet p x).1 :=
  (by norm_num : (0 : ℝ) < 9 / 10).trans_le
    (closure_heightJet_bounds hp (projIcc (-1) 1 (by norm_num) x)).1.1

private def logSlope (p : HeightJet) (x : ℝ) : ℝ :=
  (extendHeightJet p x).2 / (extendHeightJet p x).1

private theorem continuous_logSlope {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) : Continuous (logSlope p) :=
  (continuous_extendHeightJet p).snd.div (continuous_extendHeightJet p).fst
    (fun x => (extendHeightJet_fst_pos hp x).ne')

private def logIntegral (p : HeightJet) (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..x, logSlope p t

private theorem hasDerivAt_logIntegral {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) (x : ℝ) :
    HasDerivAt (logIntegral p) (logSlope p x) x := by
  have h := continuous_logSlope hp
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- Integrating the clamped logarithmic slope globalizes the closed height and slope. -/
def liftHeight (p : HeightJet) (x : ℝ) : ℝ :=
  (extendHeightJet p (-1)).1 * Real.exp (logIntegral p x)

theorem liftHeight_pos {K : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily K)) (x : ℝ) :
    0 < liftHeight p x :=
  mul_pos (extendHeightJet_fst_pos hp (-1)) (Real.exp_pos _)

private theorem hasDerivAt_liftHeight {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) (x : ℝ) :
    HasDerivAt (liftHeight p) (liftHeight p x * logSlope p x) x :=
  ((hasDerivAt_logIntegral hp x).exp.const_mul (extendHeightJet p (-1)).1).congr_deriv
    (mul_assoc _ _ _).symm

theorem contDiff_liftHeight {K : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily K)) :
    ContDiff ℝ 1 (liftHeight p) := by
  have hDiff : Differentiable ℝ (liftHeight p) := fun x => (hasDerivAt_liftHeight hp x).differentiableAt
  have hEq : deriv (liftHeight p) = fun x => liftHeight p x * logSlope p x :=
    funext fun x => (hasDerivAt_liftHeight hp x).deriv
  rw [contDiff_one_iff_deriv, hEq]
  exact ⟨hDiff, hDiff.continuous.mul (continuous_logSlope hp)⟩

private theorem log_height_eq_logIntegral {K : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily K)) {x : ℝ} (hx : x ∈ HeightInterval) :
    Real.log (extendHeightJet p x).1 = Real.log (extendHeightJet p (-1)).1 + logIntegral p x := by
  let F (y : ℝ) := Real.log (extendHeightJet p y).1 - logIntegral p y
  have hContLog : Continuous (fun y => Real.log (extendHeightJet p y).1) :=
    (continuous_extendHeightJet p).fst.log (fun y => (extendHeightJet_fst_pos hp y).ne')
  have hContIntegral : Continuous (logIntegral p) :=
    (show Differentiable ℝ (logIntegral p) from fun y => (hasDerivAt_logIntegral hp y).differentiableAt).continuous
  have hCont : Continuous F := hContLog.sub hContIntegral
  have hD (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F 0 y := by
    have hLog : HasDerivAt (fun z => Real.log (extendHeightJet p z).1) (logSlope p y) y :=
      (hasDerivAt_extendHeightJet hp hy).log (extendHeightJet_fst_pos hp y).ne'
    simpa only [F, sub_self] using hLog.fun_sub (hasDerivAt_logIntegral hp y)
  have hConst : F x = F (-1) := by
    by_cases hx₀ : x = -1
    · exact congrArg F hx₀
    · have hxgt : (-1 : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
      obtain ⟨_, _, hSlope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hxgt hCont.continuousOn
        (fun y hy => hD y ⟨hy.1, hy.2.trans_le hx.2⟩)
      apply sub_eq_zero.mp
      simpa only [zero_mul] using (div_eq_iff (sub_ne_zero.mpr hx₀)).mp hSlope.symm
  have hAtLeft : F (-1) = Real.log (extendHeightJet p (-1)).1 := by
    simp only [F, logIntegral, intervalIntegral.integral_same, sub_zero]
  exact sub_eq_iff_eq_add.mp (hConst.trans hAtLeft)

theorem liftHeight_eq_value {K : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily K))
    {x : ℝ} (hx : x ∈ HeightInterval) : liftHeight p x = (p ⟨x, hx⟩).1 := by
  calc
    _ = Real.exp (Real.log (extendHeightJet p (-1)).1 + logIntegral p x) := by
      unfold liftHeight
      rw [Real.exp_add, Real.exp_log (extendHeightJet_fst_pos hp (-1))]
    _ = Real.exp (Real.log (extendHeightJet p x).1) := congrArg Real.exp (log_height_eq_logIntegral hp hx).symm
    _ = (extendHeightJet p x).1 := Real.exp_log (extendHeightJet_fst_pos hp x)
    _ = _ := congrArg Prod.fst (extendHeightJet_apply p hx)

theorem deriv_liftHeight_eq_slope {K : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily K))
    {x : ℝ} (hx : x ∈ HeightInterval) : deriv (liftHeight p) x = (p ⟨x, hx⟩).2 := by
  have hVal : liftHeight p x = (extendHeightJet p x).1 :=
    (liftHeight_eq_value hp hx).trans (congrArg Prod.fst (extendHeightJet_apply p hx)).symm
  rw [(hasDerivAt_liftHeight hp x).deriv, hVal, logSlope, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (extendHeightJet_fst_pos hp x).ne']
  exact congrArg Prod.snd (extendHeightJet_apply p hx)

theorem liftHeight_bounds {K : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily K))
    {x : ℝ} (hx : x ∈ HeightInterval) :
    ((9 / 10 : ℝ) ≤ liftHeight p x ∧ liftHeight p x ≤ 11 / 10) ∧ |deriv (liftHeight p) x| ≤ K := by
  rw [liftHeight_eq_value hp hx, deriv_liftHeight_eq_slope hp hx]
  exact closure_heightJet_bounds hp ⟨x, hx⟩

/-- Each recovered coefficient varies uniformly with the packed parameter. -/
theorem liftHeight_sub_le_dist {K : ℝ} {p q : HeightJet} (hp : p ∈ closure (heightJetFamily K))
    (hq : q ∈ closure (heightJetFamily K)) {x : ℝ} (hx : x ∈ HeightInterval) :
    |liftHeight p x - liftHeight q x| ≤ dist p q ∧
      |deriv (liftHeight p) x - deriv (liftHeight q) x| ≤ dist p q := by
  let z : HeightInterval := ⟨x, hx⟩
  have hDist : max (dist (p z).1 (q z).1) (dist (p z).2 (q z).2) ≤ dist p q := by
    simpa only [Prod.dist_eq] using (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := q) z)
  rw [liftHeight_eq_value hp hx, liftHeight_eq_value hq hx,
    deriv_liftHeight_eq_slope hp hx, deriv_liftHeight_eq_slope hq hx, ← Real.dist_eq, ← Real.dist_eq]
  exact ⟨(le_max_left _ _).trans hDist, (le_max_right _ _).trans hDist⟩

theorem liftHeight_heightJet_eq {K : ℝ} {h : ℝ → ℝ} (hh : HeightClass K h)
    {x : ℝ} (hx : x ∈ HeightInterval) :
    liftHeight (heightJet h hh.1) x = h x ∧ deriv (liftHeight (heightJet h hh.1)) x = deriv h x :=
  ⟨liftHeight_eq_value (subset_closure (heightJet_mem_family hh)) hx,
    deriv_liftHeight_eq_slope (subset_closure (heightJet_mem_family hh)) hx⟩

end

end DropFormation.Manuscript.AppB.Lemma01CompactHeight
