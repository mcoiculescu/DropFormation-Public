import DropFormation.Manuscript.AppA.Lemma03GraphTransport
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma03SurfaceTrace
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Membership in the collar derivative-graph completion for a localized weak
Sobolev pair on a graph chart.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

open Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify Lemma03LocalizedDensity
open Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff Lemma03WeakExtension

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (μ : Measure X) [μ.IsAddHaarMeasure]

/-- The liquid part of an ambient graph chart patch. -/
def graphPatch (g : X → ℝ) (P : Set (X × ℝ)) : Set (X × ℝ) :=
  {x | g x.1 < x.2} ∩ P

omit [MeasurableSpace X] [BorelSpace X] in
/-- A local graph has a global C¹ extension with bounded slope on each
compact part of its coordinate domain. -/
theorem exists_global_graph {S O : Set X} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    {g : X → ℝ} (hg : ContDiffOn ℝ 1 g O) :
    ∃ g' : X → ℝ, ContDiff ℝ 1 g' ∧ (∃ M : ℝ, ∀ x, ‖fderiv ℝ g' x‖ ≤ M) ∧
      ∀ x ∈ S, g' =ᶠ[𝓝 x] g := by
  obtain ⟨χ, hχ, hχc, hχO, hχS⟩ := exists_cutoff hS hO hSO
  let g' := χ * g
  have hdiff : ContDiff ℝ 1 g' := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hxO : x ∈ O
    · exact (hχ.of_le (by simp)).contDiffAt.mul ((hg x hxO).contDiffAt (hO.mem_nhds hxO))
    · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hx => hxO (hχO hx))
      have hg'z : g' =ᶠ[𝓝 x] 0 := hz.mono fun y hy => by simp [g', hy]
      exact contDiffAt_const.congr_of_eventuallyEq hg'z
  have hsupp : HasCompactSupport g' := hχc.mul_right
  have hB := (hdiff.continuous_fderiv (by simp)).bounded_above_of_compact_support (hsupp.fderiv ℝ)
  exact ⟨g', hdiff, hB, fun x hx => (hχS x hx).mono fun y hy => by simp [g', hy]⟩

private noncomputable def budget (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) + 1)⁻¹)

private theorem budget_pos (n : ℕ) : 0 < budget n :=
  ENNReal.ofReal_pos.mpr (by positivity)

private theorem budget_ne_top (n : ℕ) : budget n ≠ ∞ :=
  ENNReal.ofReal_ne_top

private theorem tendsto_budget : Tendsto budget atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0)
  simpa [Function.comp_def, one_div] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_of_le_budget_mul {e : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (he : ∀ n, e n ≤ C * budget n) : Tendsto e atTop (𝓝 0) := by
  have h : Tendsto (fun n => C * budget n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul tendsto_budget (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) he

set_option maxHeartbeats 1200000 in
/-- The zero extension on the rest of the collar of a localized weak pair
belongs to the graph completion. The cutoff is one near its support and
vanishes at the inner face. -/
theorem localized_mem_collarCompletion {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P K : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + L) (hK : IsCompact K) (hKP : K ⊆ P)
    {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative (μ.prod volume) (graphPatch g P) u D)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphPatch g P)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphPatch g P)))
    (hu0 : ∀ x ∈ graphPatch g P, x ∉ K → u x = 0)
    (hD0 : ∀ x ∈ graphPatch g P, x ∉ K → D x = 0) :
    ∃ hu' : MemLp ((graphPatch g P).indicator u) 2 ((μ.prod volume).restrict (graphCollar g L)),
    ∃ hD' : MemLp ((graphPatch g P).indicator D) 2 ((μ.prod volume).restrict (graphCollar g L)),
      graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hu' hD' ∈
        collarCompletion (F := F) μ L := by
  classical
  let Ω := graphPatch g P
  let ν : Measure (X × ℝ) := μ.prod volume
  let σ := ν.restrict (graphCollar g L)
  let U : (X × ℝ) → F := Ω.indicator u
  let J : (X × ℝ) → (X × ℝ) →L[ℝ] F := Ω.indicator D
  let hm := hg.continuous.measurable
  have hΩ : IsOpen Ω := (isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd).inter hP
  have hΩb : Bornology.IsBounded Ω := hPb.subset inter_subset_right
  have hΩσ : Ω ⊆ graphCollar g L := by
    intro x hx
    exact ⟨sub_pos.mpr hx.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using (hPinner x hx.2).le)⟩
  have hσΩ : σ.restrict Ω = ν.restrict Ω := Measure.restrict_restrict_of_subset hΩσ
  have hUν : MemLp U 2 ν :=
    (memLp_indicator_iff_restrict (μ := ν) (p := 2) (f := u) hΩ.measurableSet).2 hu
  have hJν : MemLp J 2 ν :=
    (memLp_indicator_iff_restrict (μ := ν) (p := 2) (f := D) hΩ.measurableSet).2 hD
  have hU : MemLp U 2 σ := hUν.mono_measure Measure.restrict_le_self
  have hJ : MemLp J 2 σ := hJν.mono_measure Measure.restrict_le_self
  obtain ⟨χ, hχ, hχc, hχP, hχK⟩ := exists_cutoff hK hP hKP
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hOneValue (x : X × ℝ) (hx : x ∈ Ω) : χ x • u x = u x := by
    by_cases hk : x ∈ K
    · have he : χ =ᶠ[𝓝 x] (fun _ => 1) := hχK x hk
      rw [he.eq_of_nhds, one_smul]
    · rw [hu0 x hx hk, smul_zero]
  have hOneDeriv (x : X × ℝ) (hx : x ∈ Ω) : cutoffDerivative χ u D x = D x := by
    by_cases hk : x ∈ K
    · exact cutoffDerivative_eq_of_eventuallyEq_one u D (hχK x hk)
    · simp [cutoffDerivative, hu0 x hx hk, hD0 x hx hk]
  have hOutside (x : X × ℝ) (hx : x ∈ graphCollar g L) (hx' : x ∉ Ω) :
      x ∉ tsupport χ := fun hxχ => hx' ⟨sub_pos.mp hx.1, hχP hxχ⟩
  have hCover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closure Ω,
      x + s • ((0, 1) : X × ℝ) ∈ Ω ∪ Kᶜ :=
    fun _ hs _ hx => graph_inward_cover hg.continuous hKP hs.1 hx
  choose w hw hwc hwu hwD using fun n : ℕ =>
    exists_smooth_approximation ν hΩ hΩb hK.isClosed hWeak hu hD hu0 hD0
      ((0, 1) : X × ℝ) one_pos hCover (budget_pos n) (budget_ne_top n)
  let v (n : ℕ) (x : X × ℝ) : F := χ x • w n x
  have hv (n : ℕ) : ContDiff ℝ 1 (v n) := hχ1.smul ((hw n).of_le (by simp))
  have hvc (n : ℕ) : HasCompactSupport (v n) := hχc.smul_right
  have hvD (n : ℕ) : fderiv ℝ (v n) = cutoffDerivative χ (w n) (fderiv ℝ (w n)) := by
    funext x
    exact fderiv_smul_eq_cutoffDerivative (hχ.differentiable (by simp) x)
      ((hw n).differentiable (by simp) x)
  have hvEnd (n : ℕ) (x : X) : v n (x, g x + L) = 0 := by
    have hout : (x, g x + L) ∉ tsupport χ := by
      intro hx
      exact (lt_irrefl (g x + L)) (hPinner _ (hχP hx))
    simp [v, image_eq_zero_of_notMem_tsupport hout]
  have hvLp (n : ℕ) : MemLp (v n) 2 σ :=
    (hv n).continuous.memLp_of_hasCompactSupport (hvc n)
  have hvDLp (n : ℕ) : MemLp (fderiv ℝ (v n)) 2 σ :=
    ((hv n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hvc n).fderiv ℝ)
  have hvEq (n : ℕ) : (v n - U) =ᵐ[σ] Ω.indicator (fun x => χ x • (w n x - u x)) := by
    apply (ae_restrict_iff' (measurableSet_graphCollar hm L)).2
    refine ae_of_all ν fun x hx => ?_
    by_cases hxΩ : x ∈ Ω
    · simp only [Pi.sub_apply, indicator_of_mem hxΩ, v, U, smul_sub, hOneValue x hxΩ]
    · simp [v, U, indicator_of_notMem hxΩ, image_eq_zero_of_notMem_tsupport (hOutside x hx hxΩ)]
  have hvDEq (n : ℕ) : (fderiv ℝ (v n) - J) =ᵐ[σ]
      Ω.indicator (cutoffDerivative χ (w n - u) (fderiv ℝ (w n) - D)) := by
    apply (ae_restrict_iff' (measurableSet_graphCollar hm L)).2
    refine ae_of_all ν fun x hx => ?_
    by_cases hxΩ : x ∈ Ω
    · simp only [Pi.sub_apply, J, indicator_of_mem hxΩ, hvD]
      calc
        _ = (cutoffDerivative χ (w n) (fderiv ℝ (w n)) - cutoffDerivative χ u D) x := by
          rw [Pi.sub_apply, hOneDeriv x hxΩ]
        _ = _ := by rw [cutoffDerivative_sub]
    · simp [Pi.sub_apply, J, indicator_of_notMem hxΩ, hvD,
        cutoffDerivative_eq_zero_of_notMem_tsupport _ _ (hOutside x hx hxΩ)]
  have hwa (n : ℕ) : AEStronglyMeasurable (w n - u) (ν.restrict Ω) :=
    (hw n).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable
  have hwDa (n : ℕ) : AEStronglyMeasurable (fderiv ℝ (w n) - D) (ν.restrict Ω) :=
    ((hw n).continuous_fderiv (by simp)).aestronglyMeasurable.sub hD.aestronglyMeasurable
  let A := eLpNorm χ ∞ (ν.restrict Ω)
  let B := eLpNorm (fderiv ℝ χ) ∞ (ν.restrict Ω)
  have hA : A ≠ ∞ := (hχ.continuous.memLp_top_of_hasCompactSupport hχc _).eLpNorm_ne_top
  have hB : B ≠ ∞ :=
    ((hχ1.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport (hχc.fderiv ℝ) _).eLpNorm_ne_top
  have hErr (n : ℕ) : eLpNorm (v n - U) 2 σ ≤ A * budget n := by
    rw [eLpNorm_congr_ae (hvEq n), eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet, hσΩ]
    exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 (hwa n) χ).trans
      (mul_le_mul_right (hwu n).le A)
  have hDErr (n : ℕ) : eLpNorm (fderiv ℝ (v n) - J) 2 σ ≤ (A + B) * budget n := by
    rw [eLpNorm_congr_ae (hvDEq n), eLpNorm_indicator_eq_eLpNorm_restrict
      (μ := σ) (p := 2) (f := cutoffDerivative χ (w n - u) (fderiv ℝ (w n) - D)) hΩ.measurableSet,
      hσΩ]
    refine (eLpNorm_cutoffDerivative_le hχ1 (hwa n) (hwDa n)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_right (hwD n).le A) (mul_le_mul_right (hwu n).le B)
  exact ⟨hU, hJ, graphPullbackJet_mem_collarCompletion hm μ L hg hM hU hJ hv hvc hvEnd
    hvLp hvDLp (tendsto_of_le_budget_mul hA hErr)
    (tendsto_of_le_budget_mul (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hDErr)⟩

/-- Every weak pair on a graph patch has a collar-completion representative
after multiplication by a fixed smooth compact cutoff in that patch. -/
theorem cutoff_mem_collarCompletion {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + L)
    {χ : (X × ℝ) → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχP : tsupport χ ⊆ P)
    {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative (μ.prod volume) (graphPatch g P) u D)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphPatch g P)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphPatch g P))) :
    ∃ hu' : MemLp ((graphPatch g P).indicator (fun x => χ x • u x)) 2
        ((μ.prod volume).restrict (graphCollar g L)),
    ∃ hD' : MemLp ((graphPatch g P).indicator (cutoffDerivative χ u D)) 2
        ((μ.prod volume).restrict (graphCollar g L)),
      graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hu' hD' ∈
        collarCompletion (F := F) μ L := by
  obtain ⟨huχ, hDχ⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc hu hD
  exact localized_mem_collarCompletion μ hg hM hP hPb hPinner hχc hχP
    (weakDerivative_smul hχ hWeak hu hD) huχ hDχ
    (fun _ _ hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    (fun _ _ hx => cutoffDerivative_eq_zero_of_notMem_tsupport u D hx)

theorem graphTrace_sq_le {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ} (hL : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hj : graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
      hM hu hD ∈ collarCompletion (F := F) μ L) :
    ‖surfaceTrace μ (fderiv ℝ g) hM0 hM hL ⟨_, hj⟩‖ ^ 2 ≤
      2 * Real.sqrt (1 + M ^ 2) * ‖hu.toLp u‖ * ((1 + M) * ‖hD.toLp D‖) := by
  let j := graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hu hD
  have hv : ‖j.1‖ = ‖hu.toLp u‖ := norm_graphPullbackJet_value _ _ _ _ hM hu hD
  have hd : ‖j.2‖ ≤ (1 + M) * ‖hD.toLp D‖ :=
    norm_graphPullbackJet_derivative_le _ _ _ _ hM hu hD
  calc
    _ ≤ 2 * Real.sqrt (1 + M ^ 2) * ‖j.1‖ * ‖j.2‖ :=
      surfaceTrace_sq_le μ (fderiv ℝ g) hM0 hM hL ⟨j, hj⟩
    _ ≤ _ := by rw [hv]; gcongr

theorem graphTrace_agrees {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ} (hL : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {u : (X × ℝ) → F} (huC : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hEnd : ∀ x, u (x, g x + L) = 0)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp (fderiv ℝ u) 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hj : graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
      hM hu hD ∈ collarCompletion (F := F) μ L) :
    surfaceTrace μ (fderiv ℝ g) hM0 hM hL ⟨_, hj⟩ =ᵐ[graphSurfaceMeasure μ (fderiv ℝ g)]
      fun x => u (x, g x) := by
  let r := regularField_graphPullback hg.continuous.measurable hg L huC huc hEnd
  have hjr : intoCompletion μ L r = ⟨_, hj⟩ := Subtype.ext
    (volumeJetMap_graphPullback hg.continuous.measurable μ L hg hM huC huc hEnd hu hD)
  rw [← hjr]
  refine (surfaceTrace_agrees μ (fderiv ℝ g) hM0 hM hL r).trans (ae_of_all _ fun x => ?_)
  change u (x, g x + 0) = u (x, g x)
  rw [add_zero]

/-- A weak pair on a fixed chart supports the surface trace of its localized
field, with the physical volume norms and the graph Jacobian in the bound. -/
theorem cutoff_trace_sq_le {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ} (hL : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + L)
    {χ : (X × ℝ) → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχP : tsupport χ ⊆ P)
    {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative (μ.prod volume) (graphPatch g P) u D)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphPatch g P)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphPatch g P))) :
    let U := (graphPatch g P).indicator (fun x => χ x • u x)
    let J := (graphPatch g P).indicator (cutoffDerivative χ u D)
    let σ := (μ.prod volume).restrict (graphCollar g L)
    ∃ hu' : MemLp U 2 σ, ∃ hD' : MemLp J 2 σ,
    ∃ hj : graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
        hM hu' hD' ∈ collarCompletion (F := F) μ L,
      ‖surfaceTrace μ (fderiv ℝ g) hM0 hM hL ⟨_, hj⟩‖ ^ 2 ≤
        2 * Real.sqrt (1 + M ^ 2) * ‖hu'.toLp U‖ * ((1 + M) * ‖hD'.toLp J‖) := by
  obtain ⟨hu', hD', hj⟩ := cutoff_mem_collarCompletion μ hg hM hP hPb hPinner hχ hχc hχP hWeak hu hD
  exact ⟨hu', hD', hj, graphTrace_sq_le μ hg hL hM0 hM hu' hD' hj⟩

end DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace
