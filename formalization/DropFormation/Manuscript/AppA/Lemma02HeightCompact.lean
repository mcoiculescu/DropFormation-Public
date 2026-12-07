import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compactness of the normalized slab heights

The height and its first derivative form one bounded equicontinuous family
on the larger interval. On the interior, the uniform limit retains the
derivative identity. A smooth map into the interior globalizes the
limit and is the identity near the unit slab.
-/

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02HeightCompact

abbrev HeightInterval := Icc (-2 : ℝ) 2

abbrev HeightJet := HeightInterval →ᵇ (ℝ × ℝ)

private instance : CompactSpace HeightInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The scalar bounds of the normalized chart family on the larger interval. -/
def HeightClass (C : ℝ) (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ ∀ z ∈ HeightInterval,
    ((9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) ∧
      |deriv h z| ≤ 1 / 40 ∧ |deriv (deriv h) z| ≤ C

/-- The packed height and first derivative restricted to the larger interval. -/
noncomputable def heightJet (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) : HeightJet :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (h z, deriv h z),
    (hh.continuous.comp continuous_subtype_val).prodMk
      ((hh.continuous_deriv (by norm_num)).comp continuous_subtype_val)⟩

/-- Chart parameters before taking their compact closure. -/
noncomputable def heightJetFamily (C : ℝ) : Set HeightJet :=
  {p | ∃ (h : ℝ → ℝ) (hh : HeightClass C h), p = heightJet h hh.1}

theorem heightJet_mem_family {C : ℝ} {h : ℝ → ℝ} (hh : HeightClass C h) :
    heightJet h hh.1 ∈ heightJetFamily C := ⟨h, hh, rfl⟩

private def heightJetBox : Set (ℝ × ℝ) :=
  Icc (9 / 10 : ℝ) (11 / 10) ×ˢ Icc (-(1 / 40 : ℝ)) (1 / 40)

private theorem isCompact_heightJetBox : IsCompact heightJetBox := isCompact_Icc.prod isCompact_Icc

private theorem heightJet_mem_box {C : ℝ} {p : HeightJet} (hp : p ∈ heightJetFamily C)
    (z : HeightInterval) : p z ∈ heightJetBox := by
  obtain ⟨h, hh, rfl⟩ := hp
  exact ⟨(hh.2 z z.2).1, abs_le.mp (hh.2 z z.2).2.1⟩

private theorem dist_heightJet_apply_le {C : ℝ} (hC : 0 ≤ C) {h : ℝ → ℝ}
    (hh : HeightClass C h) (x y : HeightInterval) :
    dist (heightJet h hh.1 x) (heightJet h hh.1 y) ≤ (C + 1) * dist x y := by
  have hK : 0 ≤ C + 1 := add_nonneg hC zero_le_one
  have hDeriv : Differentiable ℝ h := hh.1.differentiable (by norm_num)
  have hSlope : Differentiable ℝ (deriv h) := hh.1.differentiable_deriv_two
  have hH : LipschitzOnWith (Real.toNNReal (C + 1)) h HeightInterval := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := deriv h) (fun z _ => (hDeriv z).hasDerivAt.hasDerivWithinAt)
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK, Real.norm_eq_abs]
    exact (hh.2 z hz).2.1.trans (by linarith only [hC])
  have hD : LipschitzOnWith (Real.toNNReal (C + 1)) (deriv h) HeightInterval := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := deriv (deriv h)) (fun z _ => (hSlope z).hasDerivAt.hasDerivWithinAt)
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK, Real.norm_eq_abs]
    exact (hh.2 z hz).2.2.trans (le_add_of_nonneg_right zero_le_one)
  change max (dist (h x) (h y)) (dist (deriv h x) (deriv h y)) ≤ (C + 1) * dist x y
  rw [Subtype.dist_eq]
  exact max_le (by simpa only [Real.coe_toNNReal _ hK] using hH.dist_le_mul x x.2 y y.2)
    (by simpa only [Real.coe_toNNReal _ hK] using hD.dist_le_mul x x.2 y y.2)

/-- Arzelà–Ascoli for both components of the packed height. -/
theorem isCompact_closure_heightJetFamily {C : ℝ} (hC : 0 ≤ C) :
    IsCompact (closure (heightJetFamily C)) := by
  apply BoundedContinuousFunction.arzela_ascoli heightJetBox isCompact_heightJetBox (heightJetFamily C)
  · exact fun _ z hp => heightJet_mem_box hp z
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hK : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    refine ⟨ε / (C + 1), div_pos hε hK, ?_⟩
    intro y hy p
    obtain ⟨h, hh, hp⟩ := p.2
    rw [hp]
    exact (dist_heightJet_apply_le hC hh x y).trans_lt <| calc
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ((dist_comm x y).trans_lt hy) hK
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hK.ne']

private theorem closure_heightJet_mem_box {C : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily C)) (z : HeightInterval) : p z ∈ heightJetBox :=
  closure_minimal (fun _ hq => heightJet_mem_box hq z)
    (isCompact_heightJetBox.isClosed.preimage (BoundedContinuousFunction.lipschitz_eval_const z).continuous) hp

private noncomputable def extendHeightJet (p : HeightJet) (z : ℝ) : ℝ × ℝ := by
  classical
  exact if hz : z ∈ HeightInterval then p ⟨z, hz⟩ else (0, 0)

private theorem extendHeightJet_apply (p : HeightJet) {z : ℝ} (hz : z ∈ HeightInterval) :
    extendHeightJet p z = p ⟨z, hz⟩ := by
  classical
  simp only [extendHeightJet, dite_eq_left hz]

private theorem continuousOn_extendHeightJet (p : HeightJet) :
    ContinuousOn (extendHeightJet p) HeightInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : HeightInterval.domRestrict (extendHeightJet p) = p :=
    funext fun x => extendHeightJet_apply p x.2
  simpa only [hEq] using p.continuous

private theorem hasDerivAt_extendHeightJet {C : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily C)) {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun x => (extendHeightJet p x).1) (extendHeightJet p z).2 z := by
  let A := heightJetFamily C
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

private theorem contDiffOn_extendHeight {C : ℝ} {p : HeightJet}
    (hp : p ∈ closure (heightJetFamily C)) :
    ContDiffOn ℝ 1 (fun x => (extendHeightJet p x).1) (Ioo (-2 : ℝ) 2) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun x hx => (hasDerivAt_extendHeightJet hp hx).differentiableAt.differentiableWithinAt, ?_⟩
  have hSlope : ContinuousOn (fun x => (extendHeightJet p x).2) (Ioo (-2 : ℝ) 2) :=
    continuous_snd.comp_continuousOn ((continuousOn_extendHeightJet p).mono Ioo_subset_Icc_self)
  refine hSlope.congr fun x hx => ?_
  exact (hasDerivAt_extendHeightJet hp hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn x hx)

private noncomputable def heightCutoff : ContDiffBump (0 : ℝ) where
  rIn := 5 / 4
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def heightClamp (x : ℝ) : ℝ := heightCutoff x * x

private theorem contDiff_heightClamp : ContDiff ℝ 1 heightClamp :=
  heightCutoff.contDiff.mul contDiff_id

private theorem heightClamp_mem_Ioo (x : ℝ) : heightClamp x ∈ Ioo (-2 : ℝ) 2 := by
  apply abs_lt.mp
  by_cases hx : |x| < 3 / 2
  · rw [heightClamp, abs_mul, abs_of_nonneg heightCutoff.nonneg]
    have h := mul_le_mul_of_nonneg_right (heightCutoff.le_one (x := x)) (abs_nonneg x)
    rw [one_mul] at h
    exact h.trans_lt (hx.trans (by norm_num))
  · have h₀ : heightCutoff x = 0 := heightCutoff.zero_of_le_dist (by
      simpa only [heightCutoff, Real.dist_eq, sub_zero] using le_of_not_gt hx)
    rw [heightClamp, h₀, zero_mul, abs_zero]
    norm_num

private theorem heightClamp_eventuallyEq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    heightClamp =ᶠ[𝓝 x] id := by
  have hx' : x ∈ Metric.ball 0 heightCutoff.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (by norm_num [heightCutoff])
  filter_upwards [heightCutoff.eventuallyEq_one_of_mem_ball hx'] with y hy
  change heightCutoff y = 1 at hy
  simp [heightClamp, hy]

/-- The global profile represented by a jet in the compact closure. -/
noncomputable def liftHeight (p : HeightJet) (x : ℝ) : ℝ :=
  (extendHeightJet p (heightClamp x)).1

theorem contDiff_liftHeight {C : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily C)) :
    ContDiff ℝ 1 (liftHeight p) :=
  (contDiffOn_extendHeight hp).comp_contDiff contDiff_heightClamp heightClamp_mem_Ioo

theorem liftHeight_pos {C : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily C)) (x : ℝ) :
    0 < liftHeight p x := by
  have hx := Ioo_subset_Icc_self (heightClamp_mem_Ioo x)
  have hBox := closure_heightJet_mem_box hp ⟨heightClamp x, hx⟩
  rw [liftHeight, extendHeightJet_apply p hx]
  exact (by norm_num : (0 : ℝ) < 9 / 10).trans_le hBox.1.1

theorem liftHeight_eq_value (p : HeightJet) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    liftHeight p x = (p ⟨x, by constructor <;> linarith [hx.1, hx.2]⟩).1 := by
  have hx' : x ∈ HeightInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hEq : heightClamp x = x := (heightClamp_eventuallyEq hx).eq_of_nhds
  rw [liftHeight, hEq, extendHeightJet_apply p hx']

theorem deriv_liftHeight_eq_slope {C : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily C))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    deriv (liftHeight p) x = (p ⟨x, by constructor <;> linarith [hx.1, hx.2]⟩).2 := by
  have hx' : x ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hDeriv := hasDerivAt_extendHeightJet hp hx'
  have hEq : liftHeight p =ᶠ[𝓝 x] fun y => (extendHeightJet p y).1 :=
    (heightClamp_eventuallyEq hx).mono fun y hy => by simp [liftHeight, show heightClamp y = y from hy]
  have h := (hDeriv.congr_of_eventuallyEq hEq).deriv
  simpa only [extendHeightJet_apply p (Ioo_subset_Icc_self hx')] using h

theorem liftHeight_bounds {C : ℝ} {p : HeightJet} (hp : p ∈ closure (heightJetFamily C))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ((9 / 10 : ℝ) ≤ liftHeight p x ∧ liftHeight p x ≤ 11 / 10) ∧
      |deriv (liftHeight p) x| ≤ 1 / 40 := by
  have hx' : x ∈ HeightInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hBox := closure_heightJet_mem_box hp ⟨x, hx'⟩
  rw [liftHeight_eq_value p hx, deriv_liftHeight_eq_slope hp hx]
  exact ⟨hBox.1, abs_le.mpr hBox.2⟩

/-- Both recovered scalar coefficients vary uniformly with the packed parameter. -/
theorem liftHeight_sub_le_dist {C : ℝ} {p q : HeightJet} (hp : p ∈ closure (heightJetFamily C))
    (hq : q ∈ closure (heightJetFamily C)) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |liftHeight p x - liftHeight q x| ≤ dist p q ∧
      |deriv (liftHeight p) x - deriv (liftHeight q) x| ≤ dist p q := by
  have hx' : x ∈ HeightInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let z : HeightInterval := ⟨x, hx'⟩
  have hDist : max (dist (p z).1 (q z).1) (dist (p z).2 (q z).2) ≤ dist p q := by
    simpa only [Prod.dist_eq] using (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := q) z)
  rw [liftHeight_eq_value p hx, liftHeight_eq_value q hx,
    deriv_liftHeight_eq_slope hp hx, deriv_liftHeight_eq_slope hq hx, ← Real.dist_eq, ← Real.dist_eq]
  exact ⟨(le_max_left _ _).trans hDist, (le_max_right _ _).trans hDist⟩

theorem liftHeight_heightJet_eq {C : ℝ} {h : ℝ → ℝ} (hh : HeightClass C h)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    liftHeight (heightJet h hh.1) x = h x ∧
      deriv (liftHeight (heightJet h hh.1)) x = deriv h x :=
  ⟨liftHeight_eq_value (heightJet h hh.1) hx,
    deriv_liftHeight_eq_slope (subset_closure (heightJet_mem_family hh)) hx⟩

end DropFormation.Manuscript.AppA.Lemma02HeightCompact
