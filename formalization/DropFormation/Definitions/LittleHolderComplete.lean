import DropFormation.Definitions.LittleHolderLinear
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.OrderClosed

/-!
# Completeness in the periodic Hölder norm
-/

open Filter
open scoped BigOperators ENNReal Topology

namespace DropFormation

/-- A uniformly convergent system of derivatives of (C^k) functions is the
system of derivatives of its zeroth uniform limit. -/
theorem contDiff_iteratedDeriv_of_tendstoUniformly_jets {k : ℕ}
    {f J : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiff ℝ k (f n))
    (hlim : ∀ j ≤ k, TendstoUniformly (fun n => iteratedDeriv j (f n)) (J j) atTop) :
    ContDiff ℝ k (J 0) ∧ ∀ j ≤ k, iteratedDeriv j (J 0) = J j := by
  have hderiv : ∀ j < k, ∀ x, HasDerivAt (J j) (J (j + 1) x) x := by
    intro j hj x
    refine hasDerivAt_of_tendstoUniformly (f := fun n => iteratedDeriv j (f n))
      (hlim (j + 1) (Nat.succ_le_of_lt hj)) ?_ ?_ x
    · exact Filter.Eventually.of_forall fun n y => by
        rw [iteratedDeriv_succ]
        exact ((contDiff_nat_iff_iteratedDeriv.mp (hf n)).2 j hj y).hasDerivAt
    · exact fun y => (hlim j hj.le).tendsto_at y
  have hjets : ∀ j ≤ k, iteratedDeriv j (J 0) = J j := by
    intro j
    induction j with
    | zero => exact fun _ => iteratedDeriv_zero
    | succ j ih =>
        intro hj
        have hjk : j < k := hj
        rw [iteratedDeriv_succ, ih hjk.le]
        funext x
        exact (hderiv j hjk x).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩, hjets⟩
  · intro j hj
    rw [hjets j hj]
    exact (hlim j hj).continuous
      (Filter.Eventually.of_forall (fun n => (contDiff_nat_iff_iteratedDeriv.mp (hf n)).1 j hj)).frequently
  · intro j hj
    rw [hjets j hj.le]
    exact fun x => (hderiv j hj x).differentiableAt


/-- Evaluation of a derivative jet is controlled by the full Hölder distance. -/
theorem dist_circleJet_le_dist_holderProfile {L α : ℝ} {k j : ℕ} (hj : j ≤ k)
    (f g : HolderProfile L k α) (z : ℝ) :
    dist (circleJet L j f.val z) (circleJet L j g.val z) ≤ dist f g := by
  have h : edist (circleJet L j f.val z) (circleJet L j g.val z) ≤ edist f g := by
    change _ ≤ holderEDist L k α f.val g.val
    calc
      _ ≤ ⨆ y : ℝ, edist (circleJet L j f.val y) (circleJet L j g.val y) :=
        le_iSup (fun y : ℝ => edist (circleJet L j f.val y) (circleJet L j g.val y)) z
      _ ≤ holderJetEDist L k f.val g.val :=
        Finset.single_le_sum
          (f := fun i => ⨆ y : ℝ, edist (circleJet L i f.val y) (circleJet L i g.val y))
          (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ holderEDist L k α f.val g.val := le_self_add
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  exact h

/-- A Hölder Cauchy sequence has continuous periodic uniform limits for all its jets. -/
theorem exists_uniformLimit_circleJet_of_cauchySeq {L α : ℝ} {k : ℕ}
    {u : ℕ → HolderProfile L k α} (hu : CauchySeq u) {j : ℕ} (hj : j ≤ k) :
    ∃ J : ℝ → ℝ, TendstoUniformly (fun n => circleJet L j (u n).val) J atTop ∧
      Continuous J ∧ Function.Periodic J L := by
  classical
  let F : ℕ → ℝ → ℝ := fun n => circleJet L j (u n).val
  have hC : UniformCauchySeqOn F atTop Set.univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn z _ =>
      (dist_circleJet_le_dist_holderProfile hj (u m) (u n) z).trans_lt (hN m hm n hn)⟩
  have hP (z : ℝ) : ∃ a, Tendsto (fun n => F n z) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (hC.cauchySeq (Set.mem_univ z))
  choose J hJ using hP
  have hU : TendstoUniformly F J atTop :=
    tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto (fun z _ => hJ z))
  refine ⟨J, hU, hU.continuous (Eventually.of_forall (fun n => ?_)).frequently, ?_⟩
  · exact ((u n).property.1.of_le (by exact_mod_cast hj)).continuous_iteratedDeriv' j
  · intro z
    have hz : (fun n => F n (z + L)) = (fun n => F n z) :=
      funext (fun n => circleJet_periodic L j (u n).val z)
    exact tendsto_nhds_unique (hJ (z + L)) (hz.symm ▸ hJ z)

/-- A periodic real function descends to the additive circle. -/
def profileOfPeriodic {L : ℝ} (J : ℝ → ℝ) (hJ : Function.Periodic J L) :
    AddCircle L → ℝ :=
  Quotient.lift J (fun x y h => by
    have heq : (x : AddCircle L) = (y : AddCircle L) := Quotient.sound h
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp heq)
    have hx : x = y + m • L := by rw [hm, add_sub_cancel]
    rw [hx]
    exact hJ.zsmul m y)

@[simp] theorem liftCircle_profileOfPeriodic {L : ℝ} (J : ℝ → ℝ)
    (hJ : Function.Periodic J L) : liftCircle L (profileOfPeriodic J hJ) = J := by
  rfl


variable {L α : ℝ} {k : ℕ}

private theorem jet_edist_le_holderEDist {f g : AddCircle L → ℝ}
    {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    edist (circleJet L j f z) (circleJet L j g z) ≤ holderEDist L k α f g := by
  calc
    _ ≤ ⨆ x : ℝ, edist (circleJet L j f x) (circleJet L j g x) :=
      le_iSup (fun x : ℝ => edist (circleJet L j f x) (circleJet L j g x)) z
    _ ≤ holderJetEDist L k f g := by
      unfold holderJetEDist
      exact Finset.single_le_sum
        (f := fun j => ⨆ x : ℝ, edist (circleJet L j f x) (circleJet L j g x))
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
    _ ≤ _ := le_self_add

private theorem holder_increment_div_le_holderEDist
    {f g : AddCircle L → ℝ} {x y : ℝ} (hxy : (x : AddCircle L) ≠ (y : AddCircle L)) :
    edist (circleJet L k f x - circleJet L k f y) (circleJet L k g x - circleJet L k g y) /
      ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
        holderEDist L k α f g := by
  refine le_trans ?_ (le_add_self : holderIncrementEDist L k α f g ≤ _)
  unfold holderIncrementEDist
  refine le_iSup₂_of_le x y ?_
  rw [ite_eq_right hxy]
  exact le_rfl

private theorem holderEDist_limit_bound
    (u : ℕ → HolderProfile L k α) (f : AddCircle L → ℝ) (n N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hjets : ∀ j ≤ k, ∀ x : ℝ,
      Tendsto (fun m => circleJet L j (u m).val x) atTop (𝓝 (circleJet L j f x)))
    (hclose : ∀ m ≥ N, holderEDist L k α (u n).val (u m).val ≤ ENNReal.ofReal ε) :
    holderEDist L k α (u n).val f ≤ ENNReal.ofReal (((k : ℝ) + 2) * ε) := by
  have hsup : holderJetEDist L k (u n).val f ≤ ENNReal.ofReal (((k : ℝ) + 1) * ε) := by
    unfold holderJetEDist
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal ε := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        apply iSup_le
        intro x
        rw [edist_dist]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_tendsto (tendsto_const_nhds.dist (hjets j hjk x))
        filter_upwards [eventually_ge_atTop N] with m hm
        have h := (jet_edist_le_holderEDist (α := α) hjk x).trans (hclose m hm)
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hε] at h
        exact h
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hε)]
        simp [nsmul_eq_mul]
  have hseminorm : holderIncrementEDist L k α (u n).val f ≤ ENNReal.ofReal ε := by
    unfold holderIncrementEDist
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    let d := dist (x : AddCircle L) (y : AddCircle L) ^ α
    have hd : 0 < d := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto
      ((tendsto_const_nhds.dist ((hjets k le_rfl x).sub (hjets k le_rfl y))).div_const d)
    filter_upwards [eventually_ge_atTop N] with m hm
    have h := (holder_increment_div_le_holderEDist (α := α) hxy).trans (hclose m hm)
    rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_le_ofReal_iff hε] at h
    exact h
  calc
    holderEDist L k α (u n).val f ≤
        ENNReal.ofReal (((k : ℝ) + 1) * ε) + ENNReal.ofReal ε :=
      add_le_add hsup hseminorm
    _ = ENNReal.ofReal (((k : ℝ) + 2) * ε) := by
      rw [← ENNReal.ofReal_add (by positivity) hε]
      congr 1
      ring

private theorem cauchy_holderEDist_limit
    (u : ℕ → HolderProfile L k α) (hu : CauchySeq u) (f : AddCircle L → ℝ)
    (hjets : ∀ j ≤ k, ∀ x : ℝ,
      Tendsto (fun m => circleJet L j (u m).val x) atTop (𝓝 (circleJet L j f x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, holderEDist L k α (u n).val f ≤ ENNReal.ofReal (((k : ℝ) + 2) * ε) := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N, fun n hn => holderEDist_limit_bound u f n N ε hε.le hjets ?_⟩
  intro m hm
  change edist (u n) (u m) ≤ ENNReal.ofReal ε
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hN n hn m hm).le

private theorem holderProfile_converges_of_jet_limits
    (u : ℕ → HolderProfile L k α) (hu : CauchySeq u) (f : AddCircle L → ℝ)
    (hf : ContDiff ℝ k (liftCircle L f))
    (hjets : ∀ j ≤ k, ∀ x : ℝ,
      Tendsto (fun m => circleJet L j (u m).val x) atTop (𝓝 (circleJet L j f x))) :
    ∃ F : HolderProfile L k α, F.val = f ∧ Tendsto u atTop (𝓝 F) := by
  obtain ⟨N, hN⟩ := cauchy_holderEDist_limit u hu f hjets 1 zero_lt_one
  have hdist : holderEDist L k α f (u N).val ≠ ⊤ := by
    rw [holderEDist_comm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN N le_rfl)
  have hfinite : holderEDist L k α f 0 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdist, (u N).property.2⟩)
      (holderEDist_triangle f (u N).val 0)
  let F : HolderProfile L k α := ⟨f, hf, hfinite⟩
  refine ⟨F, rfl, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  let ε := δ / (((k : ℝ) + 2) * 2)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨N', hN'⟩ := cauchy_holderEDist_limit u hu f hjets ε hε
  refine ⟨N', fun n hn => ?_⟩
  rw [holderProfile_dist]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN' n hn)
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  change (holderEDist L k α (u n).val f).toReal < δ
  have hhalf : ((k : ℝ) + 2) * ε = δ / 2 := by
    dsimp [ε]
    field_simp
  rw [hhalf] at hb
  exact hb.trans_lt (by linarith)


instance holderProfileCompleteSpace : CompleteSpace (HolderProfile L k α) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  classical
  let J (j : ℕ) : ℝ → ℝ :=
    if hj : j ≤ k then (exists_uniformLimit_circleJet_of_cauchySeq hu hj).choose else 0
  have hJ : ∀ j ≤ k, TendstoUniformly (fun n => circleJet L j (u n).val) (J j) atTop := by
    intro j hj
    simp only [J, dite_eq_left hj]
    exact (exists_uniformLimit_circleJet_of_cauchySeq hu hj).choose_spec.1
  have hperiodic : Function.Periodic (J 0) L := by
    simp only [J, dite_eq_left (Nat.zero_le k)]
    exact (exists_uniformLimit_circleJet_of_cauchySeq hu (Nat.zero_le k)).choose_spec.2.2
  let f := profileOfPeriodic (J 0) hperiodic
  have hlift : liftCircle L f = J 0 := liftCircle_profileOfPeriodic (J 0) hperiodic
  have hidentified := contDiff_iteratedDeriv_of_tendstoUniformly_jets
    (f := fun n => liftCircle L (u n).val) (J := J)
    (fun n => (u n).property.1) hJ
  have hf : ContDiff ℝ k (liftCircle L f) := hlift.symm ▸ hidentified.1
  have hjets : ∀ j ≤ k, ∀ x : ℝ,
      Tendsto (fun m => circleJet L j (u m).val x) atTop (𝓝 (circleJet L j f x)) := by
    intro j hj x
    have heq : circleJet L j f = J j := by
      rw [circleJet, hlift]
      exact hidentified.2 j hj
    rw [heq]
    exact (hJ j hj).tendsto_at x
  obtain ⟨F, _, hlim⟩ := holderProfile_converges_of_jet_limits u hu f hf hjets
  exact ⟨F, hlim⟩

instance littleHolderCompleteSpace : CompleteSpace (LittleHolder L k α) := by
  change CompleteSpace ↥(closure (smoothHolderProfiles L k α))
  exact isClosed_closure.completeSpace_coe

end DropFormation
