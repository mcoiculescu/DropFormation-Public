import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03GraphTransport
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff

/-!
# Transport of weak derivatives by a C¹ graph shear

Localize around the image of the compact test support and approximate the
cutoff pair by smooth fields. The graph shear preserves volume, and its
derivative is bounded on the localized patch. The classical chain rule
then passes to the weak L² derivative limit.
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03WeakShear

open Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify
open Lemma03WeakClosure Lemma03WeakCutoff Lemma03WeakExtension
open Lemma03LocalizedDensity Lemma03EndExtension

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (μ : Measure X) [μ.IsAddHaarMeasure] {g : X → ℝ}

local notation "G" => X × ℝ
local notation "ν" => μ.prod (volume : Measure ℝ)

private theorem graphShear_restrict_measurePreserving {Y : Type*} [MeasurableSpace Y]
    (m : Measure Y) [SFinite m] {a : Y → ℝ} (ha : Measurable a) (Ω : Set (Y × ℝ)) :
    MeasurePreserving (graphShear ha) ((m.prod volume).restrict (graphShear ha ⁻¹' Ω))
      ((m.prod volume).restrict Ω) :=
  (graphShear_measurePreserving m ha).restrict_preimage_emb (graphShear ha).measurableEmbedding Ω

omit [FiniteDimensional ℝ X] [BorelSpace X] [CompleteSpace F] in
private theorem pullbackDerivative_sub (hg : Measurable g) (A : X → X →L[ℝ] ℝ)
    (D E : G → G →L[ℝ] F) :
    pullbackDerivative hg A D - pullbackDerivative hg A E = pullbackDerivative hg A (D - E) := by
  funext x
  apply ContinuousLinearMap.ext
  intro e
  simp only [Pi.sub_apply, pullbackDerivative, sub_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace F] in
private theorem pullbackDerivative_L2 (hg : Measurable g) {Ω : Set G} (hΩ : MeasurableSet Ω)
    {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ p ∈ Ω, ‖A p.1‖ ≤ M)
    {D : G → G →L[ℝ] F} (hD : MemLp D 2 ((ν).restrict Ω)) :
    MemLp (pullbackDerivative hg A D) 2 ((ν).restrict (graphShear hg ⁻¹' Ω)) ∧
      eLpNorm (pullbackDerivative hg A D) 2 ((ν).restrict (graphShear hg ⁻¹' Ω)) ≤
        ENNReal.ofReal (1 + M) * eLpNorm D 2 ((ν).restrict Ω) := by
  let S := graphShear hg
  let σ := (ν).restrict (S ⁻¹' Ω)
  have hm := graphShear_restrict_measurePreserving μ hg Ω
  have hD' : MemLp (D ∘ S) 2 σ := hD.comp_measurePreserving hm
  let B := ContinuousLinearMap.compL ℝ G G F
  have hB : Continuous (fun q : (G →L[ℝ] F) × (G →L[ℝ] G) => B q.1 q.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hComp : AEStronglyMeasurable (pullbackDerivative hg A D) σ :=
    hB.comp_aestronglyMeasurable (hD'.aestronglyMeasurable.prodMk
      ((continuous_graphShearDifferential.comp (hA.comp continuous_fst)).aestronglyMeasurable))
  have hBound : ∀ᵐ p ∂σ, ‖pullbackDerivative hg A D p‖ ≤ (1 + M) * ‖(D ∘ S) p‖ := by
    apply (ae_restrict_iff' (S.measurable hΩ)).2
    refine Eventually.of_forall fun p hp => ?_
    have hSlope : ‖A p.1‖ ≤ M := hM (S p) hp
    calc
      _ ≤ ‖D (S p)‖ * ‖graphShearDifferential (A p.1)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖D (S p)‖ * (1 + M) :=
        mul_le_mul_of_nonneg_left
          ((norm_graphShearDifferential_le _).trans (add_le_add le_rfl hSlope)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨hD'.of_le_mul hComp hBound, ?_⟩
  rw [← eLpNorm_comp_measurePreserving (p := 2) hD.aestronglyMeasurable hm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hBound 2

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_slope_bound {A : X → X →L[ℝ] ℝ} (hA : Continuous A)
    {Ω : Set G} (hΩb : Bornology.IsBounded Ω) : ∃ M : ℝ, ∀ p ∈ Ω, ‖A p.1‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hΩb.isCompact_closure.image (hA.comp continuous_fst).norm).bddAbove
  exact ⟨M, fun p hp => hM ⟨p, subset_closure hp, rfl⟩⟩

omit [CompleteSpace F] in
/-- Value and full derivative L² data transport on a bounded physical patch. -/
theorem memLp_graphShear (hg : ContDiff ℝ 1 g) {Ω : Set G} (hΩ : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 ((ν).restrict Ω)) (hD : MemLp D 2 ((ν).restrict Ω)) :
    MemLp (u ∘ graphShear hg.continuous.measurable) 2
        ((ν).restrict (graphShear hg.continuous.measurable ⁻¹' Ω)) ∧
      MemLp (pullbackDerivative hg.continuous.measurable (fderiv ℝ g) D) 2
        ((ν).restrict (graphShear hg.continuous.measurable ⁻¹' Ω)) := by
  let hm := hg.continuous.measurable
  have hA := hg.continuous_fderiv (by simp)
  obtain ⟨_, hSlope⟩ := exists_slope_bound hA hΩb
  exact ⟨hu.comp_measurePreserving (graphShear_restrict_measurePreserving μ hm Ω),
    (pullbackDerivative_L2 μ hm hΩ hA hSlope hD).1⟩

private noncomputable def rate (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))

private theorem rate_pos (n : ℕ) : 0 < rate n := ENNReal.ofReal_pos.mpr (by positivity)

private theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  unfold rate
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 1200000 in
/-- The weak chain rule for data localized to a compact subset of an open
bounded physical patch. -/
theorem weakDerivative_graphShear_local (hg : ContDiff ℝ 1 g) {Ω K : Set G}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : G → F} {D : G → G →L[ℝ] F}
    (hWeak : WeakDerivative ν Ω u D) (hu : MemLp u 2 ((ν).restrict Ω))
    (hD : MemLp D 2 ((ν).restrict Ω)) (hu0 : ∀ p ∈ Ω, p ∉ K → u p = 0)
    (hD0 : ∀ p ∈ Ω, p ∉ K → D p = 0) :
    WeakDerivative ν (graphShear hg.continuous.measurable ⁻¹' Ω)
      (u ∘ graphShear hg.continuous.measurable)
      (pullbackDerivative hg.continuous.measurable (fderiv ℝ g) D) := by
  let hm := hg.continuous.measurable
  let S := graphShear hm
  let σ := (ν).restrict (S ⁻¹' Ω)
  let A := fderiv ℝ g
  have hA : Continuous A := hg.continuous_fderiv (by simp)
  have hMp := graphShear_restrict_measurePreserving μ hm Ω
  obtain ⟨M, hSlope⟩ := exists_slope_bound hA hΩb
  have hcover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closure Ω, x + s • (0 : G) ∈ Ω ∪ Kᶜ := by
    intro s _ x _
    by_cases hx : x ∈ K
    · simpa using (Or.inl (hKΩ hx) : x ∈ Ω ∪ Kᶜ)
    · simpa using (Or.inr hx : x ∈ Ω ∪ Kᶜ)
  choose v hv hvC hvErr hDErr using fun n : ℕ =>
    exists_smooth_approximation ν hΩ hΩb hK.isClosed hWeak hu hD hu0 hD0
      (0 : G) one_pos hcover (rate_pos n) (ENNReal.ofReal_ne_top : rate n ≠ ∞)
  have hv₁ (n : ℕ) : ContDiff ℝ 1 (v n) := (hv n).of_le (by simp)
  have hvLp (n : ℕ) : MemLp (v n) 2 ((ν).restrict Ω) :=
    (hv n).continuous.memLp_of_hasCompactSupport (hvC n)
  have hELp (n : ℕ) : MemLp (fderiv ℝ (v n)) 2 ((ν).restrict Ω) :=
    ((hv₁ n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hvC n).fderiv ℝ)
  let w (n : ℕ) := v n ∘ S
  let E (n : ℕ) := pullbackDerivative hm A (fderiv ℝ (v n))
  let D' := pullbackDerivative hm A D
  have hw (n : ℕ) : MemLp (w n) 2 σ := (hvLp n).comp_measurePreserving hMp
  have hE (n : ℕ) : MemLp (E n) 2 σ :=
    (pullbackDerivative_L2 μ hm hΩ.measurableSet hA hSlope (hELp n)).1
  have hD' : MemLp D' 2 σ := (pullbackDerivative_L2 μ hm hΩ.measurableSet hA hSlope hD).1
  have hW (n : ℕ) : WeakDerivative ν (S ⁻¹' Ω) (w n) (E n) := by
    have hEq : fderiv ℝ (w n) = E n := funext (fderiv_graphPullback hm hg (hv₁ n))
    rw [← hEq]
    exact weakDerivative_fderiv ((hv₁ n).comp (contDiff_graphShear hm hg))
  have hValueLe (n : ℕ) : eLpNorm (w n - u ∘ S) 2 σ ≤ rate n := by
    change eLpNorm ((v n - u) ∘ S) 2 σ ≤ _
    rw [eLpNorm_comp_measurePreserving ((hvLp n).sub hu).aestronglyMeasurable hMp]
    exact (hvErr n).le
  have hDerivLe (n : ℕ) : eLpNorm (E n - D') 2 σ ≤ ENNReal.ofReal (1 + M) * rate n := by
    change eLpNorm (pullbackDerivative hm A (fderiv ℝ (v n)) - pullbackDerivative hm A D)
      2 σ ≤ _
    rw [pullbackDerivative_sub]
    exact (pullbackDerivative_L2 μ hm hΩ.measurableSet hA hSlope ((hELp n).sub hD)).2.trans
      (mul_le_mul' le_rfl (hDErr n).le)
  have hValueLim : Tendsto (fun n => eLpNorm (w n - u ∘ S) 2 σ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate_limit (fun _ => zero_le) hValueLe
  have hMul : Tendsto (fun n => ENNReal.ofReal (1 + M) * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + M))
      rate_limit (Or.inr ENNReal.ofReal_ne_top)
  have hDerivLim : Tendsto (fun n => eLpNorm (E n - D') 2 σ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => zero_le) hDerivLe
  exact weakDerivative_of_tendsto_L2 (hu.comp_measurePreserving hMp) hD' hw hE hW
    hValueLim hDerivLim

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [CompleteSpace F] in
private theorem testIntegral_localize {ρ : Measure G} {K U V : Set G} (hKU : K ⊆ U)
    (hKV : K ⊆ V) {f w : G → F} (hEq : ∀ p, f p = w p)
    (hZero : ∀ p ∉ K, f p = 0) :
    (∫ p in U, f p ∂ρ) = ∫ p in V, w p ∂ρ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hZero p (fun h => hp (hKU h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      (hEq p).symm.trans (hZero p (fun h => hp (hKV h))))]
  exact integral_congr_ae (Eventually.of_forall hEq)

set_option maxHeartbeats 1200000 in
/-- Weak first derivatives transform by the exact chart differential under
a C¹ graph shear. The slope needs a bound only on the compact patch used
by each test. -/
theorem weakDerivative_graphShear (hg : ContDiff ℝ 1 g) {Ω : Set G} (hΩ : IsOpen Ω)
    {u : G → F} {D : G → G →L[ℝ] F}
    (hWeak : WeakDerivative ν Ω u D) (hu : MemLp u 2 ((ν).restrict Ω))
    (hD : MemLp D 2 ((ν).restrict Ω)) :
    WeakDerivative ν (graphShear hg.continuous.measurable ⁻¹' Ω)
      (u ∘ graphShear hg.continuous.measurable)
      (pullbackDerivative hg.continuous.measurable (fderiv ℝ g) D) := by
  intro e ψ hψ hψc hψΩ
  let hm := hg.continuous.measurable
  let S := graphShear hm
  let K := S '' tsupport ψ
  have hK : IsCompact K := hψc.image (contDiff_graphShear hm hg).continuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : G)
  let P := Ω ∩ ball (0 : G) R
  have hP : IsOpen P := hΩ.inter isOpen_ball
  have hPb : Bornology.IsBounded P := isBounded_ball.subset inter_subset_right
  have hKP : K ⊆ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hψΩ hp, hR ⟨p, hp, rfl⟩⟩
  have hPV : tsupport ψ ⊆ S ⁻¹' P := fun p hp => hKP ⟨p, hp, rfl⟩
  obtain ⟨χ, hχ, hχc, hχP, hχK⟩ := exists_cutoff hK hP hKP
  let v : G → F := fun p => χ p • u p
  let E := cutoffDerivative χ u D
  have hMeas := Measure.restrict_mono_set ν (inter_subset_left : P ⊆ Ω)
  have huP := hu.mono_measure hMeas
  have hDP := hD.mono_measure hMeas
  have hWeakP : WeakDerivative ν P u D := weakDerivative_restrict inter_subset_left hWeak
  have hCut : WeakDerivative ν P v E := weakDerivative_smul hχ hWeakP huP hDP
  obtain ⟨hv, hE⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc huP hDP
  have hv0 (p : G) (_ : p ∈ P) (hp : p ∉ tsupport χ) : v p = 0 := by
    simp [v, image_eq_zero_of_notMem_tsupport hp]
  have hE0 (p : G) (_ : p ∈ P) (hp : p ∉ tsupport χ) : E p = 0 :=
    cutoffDerivative_eq_zero_of_notMem_tsupport u D hp
  have hLoc := weakDerivative_graphShear_local μ hg hP hPb hχc hχP hCut hv hE hv0 hE0
    e ψ hψ hψc hPV
  let A := fderiv ℝ g
  let d := pullbackDerivative hm A D
  let j := pullbackDerivative hm A E
  have hZeroL (p : G) (hp : p ∉ tsupport ψ) : fderiv ℝ ψ p e • u (S p) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hp]
    simp
  have hZeroR (p : G) (hp : p ∉ tsupport ψ) : ψ p • d p e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have hEqL (p : G) : fderiv ℝ ψ p e • u (S p) = fderiv ℝ ψ p e • v (S p) := by
    by_cases hp : p ∈ tsupport ψ
    · have hOne : χ =ᶠ[𝓝 (S p)] (fun _ => 1) := hχK _ ⟨p, hp, rfl⟩
      simp [v, hOne.eq_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hp]
      simp
  have hEqR (p : G) : ψ p • d p e = ψ p • j p e := by
    by_cases hp : p ∈ tsupport ψ
    · have hOne : χ =ᶠ[𝓝 (S p)] (fun _ => 1) := hχK _ ⟨p, hp, rfl⟩
      have hDE : E (S p) = D (S p) := cutoffDerivative_eq_of_eventuallyEq_one u D hOne
      dsimp only [d, j, pullbackDerivative]
      rw [hDE]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul, zero_smul]
  change (∫ p in S ⁻¹' Ω, fderiv ℝ ψ p e • u (S p) ∂ν) =
    -(∫ p in S ⁻¹' Ω, ψ p • d p e ∂ν)
  rw [testIntegral_localize hψΩ hPV hEqL hZeroL,
    testIntegral_localize hψΩ hPV hEqR hZeroR]
  exact hLoc

end DropFormation.Manuscript.AppA.Lemma03WeakShear
