import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppA.Lemma03WeakExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
Smooth approximation of a localized weak Sobolev pair using an inward
translation and a scalar mollifier. The approximation follows Armstrong,
Kuusi, and Loher's Apache-2.0 `PDEFoundation/Sobolev/Trace/Density/Approx.lean`
at commit `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` of
`scottnarmstrong/EllipticRegularityLean`, using vector-valued L² estimates.
-/

open Filter Function MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03LocalizedDensity

open Lemma03LocalMollify Lemma03MollifierConvergence Lemma03Translation Lemma03WeakExtension

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [MeasurableSpace G] [BorelSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (μ : Measure G) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem eLpNorm_shifted_sub_restrict_le {Ω : Set G} {v u : G → F}
    (hv : AEStronglyMeasurable v μ) (hu : AEStronglyMeasurable u μ) (t : G) :
    eLpNorm (fun x => v (x + t) - u x) 2 (μ.restrict Ω) ≤
      eLpNorm (v - u) 2 μ + eLpNorm (fun x => u (x + t) - u x) 2 μ := by
  let w : G → G := fun x => x + t
  have hw : MeasurePreserving w μ μ := measurePreserving_add_right μ t
  calc
    eLpNorm (fun x => v (x + t) - u x) 2 (μ.restrict Ω) ≤
        eLpNorm (fun x => v (x + t) - u x) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm ((v - u) ∘ w + (fun x => u (x + t) - u x)) 2 μ := by
      congr 1
      funext x
      simp only [Pi.add_apply, Function.comp_apply, Pi.sub_apply, w]
      abel
    _ ≤ eLpNorm ((v - u) ∘ w) 2 μ + eLpNorm (fun x => u (x + t) - u x) 2 μ :=
      eLpNorm_add_le ((hv.sub hu).comp_measurePreserving hw)
        ((hu.comp_measurePreserving hw).sub hu) (by norm_num)
    _ = _ := by rw [eLpNorm_comp_measurePreserving (hv.sub hu) hw]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem tendsto_eLpNorm_subtranslate {u : G → F} (hu : MemLp u 2 μ) :
    Tendsto (fun t : G => eLpNorm (fun x => u (x - t) - u x) 2 μ) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun t : G => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : G)
  have ht := (tendsto_eLpNorm_translate_sub μ (by norm_num) hu).comp hn
  change Tendsto (fun t : G => eLpNorm (fun x => u (x + -t) - u x) 2 μ) (𝓝 0) (𝓝 0) at ht
  simpa only [← sub_eq_add_neg] using ht

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem exists_small_inward_shift {H : Type*} [NormedAddCommGroup H]
    {u : G → F} {d : G → H} {Ω O : Set G}
    (hu : MemLp u 2 μ) (hd : MemLp d 2 μ) (e : G) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcover : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ closure Ω, x + s • e ∈ O)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : G, eLpNorm (fun x => u (x + t) - u x) 2 μ < ε ∧
      eLpNorm (fun x => d (x + t) - d x) 2 μ < ε ∧
      ∀ x ∈ closure Ω, x + t ∈ O := by
  have hU := (tendsto_eLpNorm_inward_sub μ (by norm_num) hu e).eventually (Iio_mem_nhds hε)
  have hD := (tendsto_eLpNorm_inward_sub μ (by norm_num) hd e).eventually (Iio_mem_nhds hε)
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 s₀ := Ioo_mem_nhdsGT hs₀
  obtain ⟨s, hs, hU, hD⟩ := (hPos.and (hU.and hD)).exists
  exact ⟨s • e, hU, hD, hcover s hs⟩

private theorem exists_small_mollifier {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {u : G → F} {d : G → H} (hu : MemLp u 2 μ) (hd : MemLp d 2 μ)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : G → ℝ, ContDiff ℝ (⊤ : ℕ∞) M ∧ HasCompactSupport M ∧ tsupport M ⊆ closedBall 0 δ ∧
      eLpNorm (mollify μ M u - u) 2 μ ≤ ε ∧ eLpNorm (mollify μ M d - d) 2 μ ≤ ε := by
  have hU := ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_subtranslate μ hu) _ hε
  have hD := ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_subtranslate μ hd) _ hε
  obtain ⟨η, hη, hSmall⟩ := Metric.eventually_nhds_iff_ball.1 (hU.and hD)
  let a := min δ η
  have ha : 0 < a := lt_min hδ hη
  let b : ContDiffBump (0 : G) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  have hb : tsupport (b.normed μ) ⊆ closedBall 0 δ := by
    rw [b.tsupport_normed_eq]
    exact closedBall_subset_closedBall (min_le_left δ η)
  have hm (y : G) (hy : y ∈ support (b.normed μ)) : y ∈ ball 0 η := by
    rw [b.support_normed_eq] at hy
    exact ball_subset_ball (min_le_right δ η) hy
  refine ⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, hb, ?_, ?_⟩
  · exact eLpNorm_mollify_sub_le μ b.continuous_normed b.hasCompactSupport_normed
      b.nonneg_normed b.integral_normed hu (fun y hy => (hSmall y (hm y hy)).1)
  · exact eLpNorm_mollify_sub_le μ b.continuous_normed b.hasCompactSupport_normed
      b.nonneg_normed b.integral_normed hd (fun y hy => (hSmall y (hm y hy)).2)

set_option maxHeartbeats 1000000 in
/-- Inward-shift approximation of a localized weak derivative graph. -/
theorem exists_smooth_approximation {Ω K : Set G} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hK : IsClosed K) {u : G → F} {D : G → G →L[ℝ] F}
    (hWeak : WeakDerivative μ Ω u D) (hu : MemLp u 2 (μ.restrict Ω))
    (hD : MemLp D 2 (μ.restrict Ω)) (hu0 : ∀ x ∈ Ω, x ∉ K → u x = 0)
    (hD0 : ∀ x ∈ Ω, x ∉ K → D x = 0) (e : G) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcover : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ closure Ω, x + s • e ∈ Ω ∪ Kᶜ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε ≠ ∞) :
    ∃ v : G → F, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      eLpNorm (v - u) 2 (μ.restrict Ω) < ε ∧
      eLpNorm (fderiv ℝ v - D) 2 (μ.restrict Ω) < ε := by
  classical
  let U : G → F := Ω.indicator u
  let J : G → G →L[ℝ] F := Ω.indicator D
  have hU : MemLp U 2 μ :=
    (memLp_indicator_iff_restrict (μ := μ) (p := 2) (f := u) hΩ.measurableSet).2 hu
  have hJ : MemLp J 2 μ :=
    (memLp_indicator_iff_restrict (μ := μ) (p := 2) (f := D) hΩ.measurableSet).2 hD
  have hWeak' : WeakDerivative μ (Ω ∪ Kᶜ) U J :=
    weakDerivative_indicator_union_compl hΩ hΩ.measurableSet hK hWeak hu0 hD0
  have hεhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hεhalftop : ε / 2 ≠ ∞ := ENNReal.div_ne_top hεtop (by norm_num)
  obtain ⟨t, huShift, hDShift, hcover'⟩ :=
    exists_small_inward_shift (H := G →L[ℝ] F) μ hU hJ e hs₀ hcover hεhalf
  let T := (fun x => x + t) '' closure Ω
  have hTc : IsCompact T := hΩb.isCompact_closure.image (continuous_id.add continuous_const)
  have hTΩ : T ⊆ Ω ∪ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hcover' x hx
  obtain ⟨δ, hδ, hδΩ⟩ := hTc.exists_cthickening_subset_open (hΩ.union hK.isOpen_compl) hTΩ
  obtain ⟨M, hM, hMc, hMs, hmu, hmD⟩ :=
    exists_small_mollifier (H := G →L[ℝ] F) μ hU hJ hδ hεhalf
  have hUloc : LocallyIntegrable U μ := hU.locallyIntegrable (by norm_num)
  have hJloc : LocallyIntegrable J μ := hJ.locallyIntegrable (by norm_num)
  let v : G → F := fun x => mollify μ M U (x + t)
  have hUreg := contDiff_mollify μ hM hMc hUloc
  have hJreg := contDiff_mollify μ hM hMc hJloc
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hUreg.comp (contDiff_id.add contDiff_const)
  have hUsub : support U ⊆ Ω := by
    intro x hx
    by_contra h
    exact hx (indicator_of_notMem h u)
  have hUc : HasCompactSupport U := hΩb.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport U) (closure_mono hUsub)
  have hconv : HasCompactSupport (mollify μ M U) := by
    change HasCompactSupport (U ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, μ] M)
    exact hUc.convolution _ hMc
  have hvc : HasCompactSupport v := hconv.comp_homeomorph (Homeomorph.addRight t)
  have hvDeriv (x : G) (hx : x ∈ Ω) : fderiv ℝ v x = mollify μ M J (x + t) := by
    change fderiv ℝ (fun z => mollify μ M U (z + t)) x = _
    rw [fderiv_comp_add_right]
    have hball : closedBall (x + t) δ ⊆ Ω ∪ Kᶜ := by
      intro y hy
      exact hδΩ (mem_cthickening_of_dist_le _ (x + t) δ _ ⟨x, subset_closure hx, rfl⟩
        (mem_closedBall.1 hy))
    exact fderiv_mollify_eq (Ω := Ω ∪ Kᶜ) (x := x + t) μ hM hMc hUloc hJloc hMs hball hWeak'
  have huAE : (v - u) =ᵐ[μ.restrict Ω] (fun x => v x - U x) := by
    apply (ae_restrict_iff' hΩ.measurableSet).2
    exact Eventually.of_forall fun x hx => by simp [U, indicator_of_mem hx]
  have hDAE : (fderiv ℝ v - D) =ᵐ[μ.restrict Ω] (fun x => mollify μ M J (x + t) - J x) := by
    apply (ae_restrict_iff' hΩ.measurableSet).2
    exact Eventually.of_forall fun x hx => by simp [J, indicator_of_mem hx, hvDeriv x hx]
  refine ⟨v, hv, hvc, ?_, ?_⟩
  · rw [eLpNorm_congr_ae huAE]
    calc
      _ ≤ eLpNorm (mollify μ M U - U) 2 μ + eLpNorm (fun x => U (x + t) - U x) 2 μ :=
        eLpNorm_shifted_sub_restrict_le μ hUreg.continuous.aestronglyMeasurable hU.aestronglyMeasurable t
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top hεhalftop hmu) hmu huShift
      _ = ε := ENNReal.add_halves ε
  · rw [eLpNorm_congr_ae hDAE]
    calc
      _ ≤ eLpNorm (mollify μ M J - J) 2 μ + eLpNorm (fun x => J (x + t) - J x) 2 μ :=
        eLpNorm_shifted_sub_restrict_le μ hJreg.continuous.aestronglyMeasurable hJ.aestronglyMeasurable t
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top hεhalftop hmD) hmD hDShift
      _ = ε := ENNReal.add_halves ε

/-- Vertical translation supplies the cover condition for a graph patch.
    The pair's support is localized in the ambient patch `P`. -/
theorem graph_inward_cover {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : Continuous g) {P K : Set (X × ℝ)} (hKP : K ⊆ P)
    {s : ℝ} (hs : 0 < s) {x : X × ℝ}
    (hx : x ∈ closure ({y : X × ℝ | g y.1 < y.2} ∩ P)) :
    x + s • ((0, 1) : X × ℝ) ∈ ({y : X × ℝ | g y.1 < y.2} ∩ P) ∪ Kᶜ := by
  have hClosure : closure ({y : X × ℝ | g y.1 < y.2} ∩ P) ⊆
      {y : X × ℝ | g y.1 ≤ y.2} :=
    closure_minimal (fun _ hy => show g _ ≤ _ from le_of_lt hy.1)
      (isClosed_le (hg.comp continuous_fst) continuous_snd)
  by_cases h : x + s • ((0, 1) : X × ℝ) ∈ K
  · refine Or.inl ⟨?_, hKP h⟩
    change g (x.1 + s • 0) < x.2 + s • 1
    simpa only [smul_zero, add_zero, smul_eq_mul, mul_one] using
      lt_of_le_of_lt (hClosure hx) (lt_add_of_pos_right x.2 hs)
  · exact Or.inr h

end DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
