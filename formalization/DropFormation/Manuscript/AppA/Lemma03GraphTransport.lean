import DropFormation.Manuscript.AppA.Lemma03GraphChart
import DropFormation.Manuscript.AppA.Lemma03TraceCompletion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Transport of derivative pairs to the flat collar

The graph shear preserves collar volume. Its derivative fixes the vertical
direction and has operator norm bounded by one plus the graph slope.
These facts transport smooth fields and the errors of their approximations
to the flat collar used in Lemma A.3.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03GraphTransport

open Lemma03GraphChart Lemma03TraceCompletion

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup F]

/-- The block differential of the graph shear with horizontal slope `A`. -/
noncomputable def graphShearDifferential (A : X →L[ℝ] ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  ContinuousLinearMap.id ℝ (X × ℝ) +
    (ContinuousLinearMap.inr ℝ X ℝ).comp (A.comp (ContinuousLinearMap.fst ℝ X ℝ))

theorem graphShearDifferential_apply (A : X →L[ℝ] ℝ) (p : X × ℝ) :
    graphShearDifferential A p = (p.1, A p.1 + p.2) := by
  change (p.1 + 0, p.2 + A p.1) = _
  simp [add_comm]

@[simp] theorem graphShearDifferential_vertical (A : X →L[ℝ] ℝ) :
    graphShearDifferential A (0, 1) = (0, 1) := by
  rw [graphShearDifferential_apply]
  simp

theorem norm_graphShearDifferential_le (A : X →L[ℝ] ℝ) :
    ‖graphShearDifferential A‖ ≤ 1 + ‖A‖ := by
  let I := ContinuousLinearMap.inr ℝ X ℝ
  let P := ContinuousLinearMap.fst ℝ X ℝ
  calc
    ‖graphShearDifferential A‖ ≤ ‖ContinuousLinearMap.id ℝ (X × ℝ)‖ + ‖I.comp (A.comp P)‖ :=
      norm_add_le _ _
    _ ≤ 1 + ‖A‖ := by
      apply add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X × ℝ))
      calc
        ‖I.comp (A.comp P)‖ ≤ ‖I‖ * ‖A.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖A‖ * 1) := mul_le_mul
          (ContinuousLinearMap.norm_inr_le_one ..)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg A)))
          (norm_nonneg _) zero_le_one
        _ = ‖A‖ := by simp

theorem continuous_graphShearDifferential :
    Continuous (graphShearDifferential : (X →L[ℝ] ℝ) → (X × ℝ) →L[ℝ] (X × ℝ)) :=
  continuous_const.add
    ((continuous_id.clm_comp_const (ContinuousLinearMap.fst ℝ X ℝ)).const_clm_comp
      (ContinuousLinearMap.inr ℝ X ℝ))

variable [MeasurableSpace X] {g : X → ℝ} (hg : Measurable g)

/-- The continuous graph shear and its inverse. -/
def graphShearHomeomorph (hgc : Continuous g) : X × ℝ ≃ₜ X × ℝ where
  toEquiv := (graphShear hg).toEquiv
  continuous_toFun := continuous_fst.prodMk ((hgc.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hgc.comp continuous_fst))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The top face is null for collar volume. -/
theorem restrict_graphCollar_eq_restrict_open (hg : Measurable g) (μ : Measure X) [SFinite μ] (L : ℝ) :
    (μ.prod volume).restrict (graphCollar g L) =
      (μ.prod volume).restrict {p : X × ℝ | p.2 - g p.1 ∈ Ioo 0 L} := by
  have hInv := MeasurePreserving.symm (graphShear hg) (graphShear_measurePreserving μ hg)
  have hNormal : Measure.QuasiMeasurePreserving (Prod.snd ∘ (graphShear hg).symm)
      (μ.prod volume) volume :=
    Measure.quasiMeasurePreserving_snd.comp hInv.quasiMeasurePreserving
  exact Measure.restrict_congr_set
    (hNormal.preimage_ae_eq (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := L)).symm)

theorem hasFDerivAt_graphShear {A : X →L[ℝ] ℝ} {p : X × ℝ}
    (h : HasFDerivAt g A p.1) :
    HasFDerivAt (graphShear hg) (graphShearDifferential A) p := by
  have h₁ := h.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h₂ := (ContinuousLinearMap.inr ℝ X ℝ).hasFDerivAt.comp p h₁
  have h₃ := (hasFDerivAt_id (𝕜 := ℝ) p).add h₂
  refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  change (q.1, g q.1 + q.2) = (q.1 + 0, q.2 + g q.1)
  simp [add_comm]

theorem contDiff_graphShear (hgc : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (graphShear hg) :=
  contDiff_fst.prodMk ((hgc.comp contDiff_fst).add contDiff_snd)

section Differential

variable [NormedSpace ℝ F]

/-- Transport the full differential by the chart differential. -/
noncomputable def pullbackDerivative (A : X → X →L[ℝ] ℝ)
    (D : (X × ℝ) → (X × ℝ) →L[ℝ] F) (p : X × ℝ) : (X × ℝ) →L[ℝ] F :=
  (D (graphShear hg p)).comp (graphShearDifferential (A p.1))

theorem hasFDerivAt_graphPullback {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    {A : X → X →L[ℝ] ℝ} {p : X × ℝ}
    (hA : HasFDerivAt g (A p.1) p.1)
    (hD : HasFDerivAt u (D (graphShear hg p)) (graphShear hg p)) :
    HasFDerivAt (u ∘ graphShear hg) (pullbackDerivative hg A D p) p :=
  hD.comp p (hasFDerivAt_graphShear hg hA)

theorem fderiv_graphPullback {u : (X × ℝ) → F} (hgc : ContDiff ℝ 1 g)
    (hu : ContDiff ℝ 1 u) (p : X × ℝ) :
    fderiv ℝ (u ∘ graphShear hg) p =
      pullbackDerivative hg (fderiv ℝ g) (fderiv ℝ u) p :=
  (hasFDerivAt_graphPullback hg (hgc.differentiable_one p.1).hasFDerivAt
    (hu.differentiable_one (graphShear hg p)).hasFDerivAt).fderiv

@[simp] theorem pullbackDerivative_vertical (A : X → X →L[ℝ] ℝ)
    (D : (X × ℝ) → (X × ℝ) →L[ℝ] F) (p : X × ℝ) :
    pullbackDerivative hg A D p (0, 1) = D (graphShear hg p) (0, 1) := by
  simp [pullbackDerivative]

theorem norm_pullbackDerivative_le {A : X → X →L[ℝ] ℝ}
    (D : (X × ℝ) → (X × ℝ) →L[ℝ] F) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (p : X × ℝ) :
    ‖pullbackDerivative hg A D p‖ ≤ (1 + M) * ‖D (graphShear hg p)‖ := by
  calc
    _ ≤ ‖D (graphShear hg p)‖ * ‖graphShearDifferential (A p.1)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D (graphShear hg p)‖ * (1 + M) :=
      mul_le_mul_of_nonneg_left ((norm_graphShearDifferential_le _).trans
        (add_le_add le_rfl (hM p.1))) (norm_nonneg _)
    _ = _ := mul_comm _ _

end Differential

section Regular

variable [InnerProductSpace ℝ F]

/-- A compactly supported smooth graph field that vanishes on the inner
face furnishes a regular field in the flat-collar graph. -/
noncomputable def regularField_graphPullback (hgc : ContDiff ℝ 1 g) (L : ℝ)
    {u : (X × ℝ) → F} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hEnd : ∀ x, u (x, g x + L) = 0) : regularFields (X := X) (F := F) L :=
  regularFieldOfContDiff L (v := u ∘ graphShear hg) (hu.comp (contDiff_graphShear hg hgc))
    (huc.comp_homeomorph (graphShearHomeomorph hg hgc.continuous)) hEnd

theorem regularField_graphPullback_boundary (hgc : ContDiff ℝ 1 g) (L : ℝ)
    {u : (X × ℝ) → F} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hEnd : ∀ x, u (x, g x + L) = 0) (x : X) :
    (regularField_graphPullback hg hgc L hu huc hEnd).1.1 (x, 0) = u (x, g x) := by
  change u (x, g x + 0) = u (x, g x)
  rw [add_zero]

end Regular

section Lp

variable [NormedSpace ℝ F] [OpensMeasurableSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [SFinite μ] (L : ℝ)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ F]
  [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem memLp_graphPullback {u : (X × ℝ) → F} {p : ℝ≥0∞}
    (hu : MemLp u p ((μ.prod volume).restrict (graphCollar g L))) :
    MemLp (u ∘ graphShear hg) p (collarVolume μ L) :=
  hu.comp_measurePreserving (graphShear_collar_measurePreserving μ hg L)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ F]
  [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem eLpNorm_graphPullback {u : (X × ℝ) → F} {p : ℝ≥0∞}
    (hu : AEStronglyMeasurable u ((μ.prod volume).restrict (graphCollar g L))) :
    eLpNorm (u ∘ graphShear hg) p (collarVolume μ L) =
      eLpNorm u p ((μ.prod volume).restrict (graphCollar g L)) :=
  eLpNorm_comp_measurePreserving hu (graphShear_collar_measurePreserving μ hg L)

theorem aestronglyMeasurable_pullbackDerivative {A : X → X →L[ℝ] ℝ}
    (hA : Continuous A) {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hD : AEStronglyMeasurable D ((μ.prod volume).restrict (graphCollar g L))) :
    AEStronglyMeasurable (pullbackDerivative hg A D) (collarVolume μ L) := by
  let B := ContinuousLinearMap.compL ℝ (X × ℝ) (X × ℝ) F
  have hB : Continuous (fun q : ((X × ℝ) →L[ℝ] F) × ((X × ℝ) →L[ℝ] (X × ℝ)) =>
      B q.1 q.2) := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hB.comp_aestronglyMeasurable
    ((hD.comp_measurePreserving (graphShear_collar_measurePreserving μ hg L)).prodMk
      ((continuous_graphShearDifferential.comp (hA.comp continuous_fst)).aestronglyMeasurable))

theorem memLp_pullbackDerivative {A : X → X →L[ℝ] ℝ}
    (hA : Continuous A) {D : (X × ℝ) → (X × ℝ) →L[ℝ] F} {M : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) {p : ℝ≥0∞}
    (hD : MemLp D p ((μ.prod volume).restrict (graphCollar g L))) :
    MemLp (pullbackDerivative hg A D) p (collarVolume μ L) :=
  (hD.comp_measurePreserving (graphShear_collar_measurePreserving μ hg L)).of_le_mul
    (aestronglyMeasurable_pullbackDerivative hg μ L hA hD.aestronglyMeasurable)
    (Eventually.of_forall (norm_pullbackDerivative_le hg D hM))

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem eLpNorm_pullbackDerivative_le {A : X → X →L[ℝ] ℝ}
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F} {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    {p : ℝ≥0∞} (hD : AEStronglyMeasurable D ((μ.prod volume).restrict (graphCollar g L))) :
    eLpNorm (pullbackDerivative hg A D) p (collarVolume μ L) ≤
      ENNReal.ofReal (1 + M) * eLpNorm D p ((μ.prod volume).restrict (graphCollar g L)) := by
  rw [← eLpNorm_graphPullback hg μ L hD]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (Eventually.of_forall (norm_pullbackDerivative_le hg D hM)) p

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem eLpNorm_pullbackDerivative_sub_le {A : X → X →L[ℝ] ℝ}
    {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F} {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) {p : ℝ≥0∞}
    (hD : AEStronglyMeasurable D ((μ.prod volume).restrict (graphCollar g L)))
    (hE : AEStronglyMeasurable E ((μ.prod volume).restrict (graphCollar g L))) :
    eLpNorm (pullbackDerivative hg A D - pullbackDerivative hg A E) p (collarVolume μ L) ≤
      ENNReal.ofReal (1 + M) * eLpNorm (D - E) p ((μ.prod volume).restrict (graphCollar g L)) := by
  have h : pullbackDerivative hg A D - pullbackDerivative hg A E =
      pullbackDerivative hg A (D - E) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    simp only [Pi.sub_apply, pullbackDerivative, sub_apply,
      ContinuousLinearMap.comp_apply]
  rw [h]
  exact eLpNorm_pullbackDerivative_le hg μ L hM (hD.sub hE)

end Lp

section Jets

variable [InnerProductSpace ℝ F]
variable [OpensMeasurableSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [SFinite μ] (L : ℝ)

/-- The two L² components of a derivative pair after chart transport. -/
noncomputable def graphPullbackJet {u : (X × ℝ) → F}
    {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L))) : VolumeJet (F := F) μ L :=
  ⟨(memLp_graphPullback hg μ L hu).toLp _,
    (memLp_pullbackDerivative hg μ L hA hM hD).toLp _⟩

theorem norm_graphPullbackJet_value {u : (X × ℝ) → F}
    {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L))) :
    ‖(graphPullbackJet hg μ L hA hM hu hD).1‖ = ‖hu.toLp u‖ := by
  simp only [graphPullbackJet, Lp.norm_toLp]
  rw [eLpNorm_graphPullback hg μ L hu.aestronglyMeasurable]

theorem norm_graphPullbackJet_derivative_le {u : (X × ℝ) → F}
    {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L))) :
    ‖(graphPullbackJet hg μ L hA hM hu hD).2‖ ≤ (1 + M) * ‖hD.toLp D‖ := by
  simp only [graphPullbackJet, Lp.norm_toLp]
  have hC : 0 ≤ 1 + M := add_nonneg zero_le_one ((norm_nonneg _).trans (hM 0))
  have hBound := eLpNorm_pullbackDerivative_le hg μ L hM (p := 2) hD.aestronglyMeasurable
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top) hBound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using h

/-- L² convergence of both components of the derivative pair is preserved
    by the chart. -/
theorem tendsto_graphPullbackJet {ι : Type*} {l : Filter ι}
    {u : (X × ℝ) → F} {v : ι → (X × ℝ) → F}
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F} {E : ι → (X × ℝ) → (X × ℝ) →L[ℝ] F}
    {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hv : ∀ i, MemLp (v i) 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hE : ∀ i, MemLp (E i) 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hvlim : Tendsto (fun i => eLpNorm (v i - u) 2 ((μ.prod volume).restrict (graphCollar g L)))
      l (𝓝 0))
    (hElim : Tendsto (fun i => eLpNorm (E i - D) 2 ((μ.prod volume).restrict (graphCollar g L)))
      l (𝓝 0)) :
    Tendsto (fun i => graphPullbackJet hg μ L hA hM (hv i) (hE i)) l
      (𝓝 (graphPullbackJet hg μ L hA hM hu hD)) := by
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := l) (fun i => v i ∘ graphShear hg)
    (fun i => memLp_graphPullback hg μ L (hv i)) (u ∘ graphShear hg)
    (memLp_graphPullback hg μ L hu)).2 (hvlim.congr fun i =>
      (eLpNorm_graphPullback hg μ L (p := 2)
        ((hv i).aestronglyMeasurable.sub hu.aestronglyMeasurable)).symm)
  have hmul : Tendsto (fun i => ENNReal.ofReal (1 + M) *
      eLpNorm (E i - D) 2 ((μ.prod volume).restrict (graphCollar g L))) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hElim
      (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (1 + M) ≠ ∞)
  have hD' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := l) (fun i => pullbackDerivative hg A (E i))
    (fun i => memLp_pullbackDerivative hg μ L hA hM (hE i)) (pullbackDerivative hg A D)
    (memLp_pullbackDerivative hg μ L hA hM hD)).2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hmul (fun _ => zero_le) fun i => eLpNorm_pullbackDerivative_sub_le
        hg μ L hM (hE i).aestronglyMeasurable hD.aestronglyMeasurable)
  exact hv'.prodMk_nhds hD'

end Jets

section Completion

variable [InnerProductSpace ℝ F]
variable [OpensMeasurableSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts μ] (L : ℝ)

theorem volumeJetMap_graphPullback {u : (X × ℝ) → F}
    (hgc : ContDiff ℝ 1 g) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (huC : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hEnd : ∀ x, u (x, g x + L) = 0)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp (fderiv ℝ u) 2 ((μ.prod volume).restrict (graphCollar g L))) :
    volumeJetMap μ L (regularField_graphPullback hg hgc L huC huc hEnd) =
      graphPullbackJet hg μ L (hgc.continuous_fderiv (by simp)) hM hu hD := by
  apply Prod.ext
  · rfl
  · have hEq : fderiv ℝ (u ∘ graphShear hg) =ᵐ[collarVolume μ L]
        pullbackDerivative hg (fderiv ℝ g) (fderiv ℝ u) :=
      Eventually.of_forall (fderiv_graphPullback hg hgc huC)
    have hFlat := memLp_pullbackDerivative hg μ L (hgc.continuous_fderiv (by simp)) hM hD
    exact ((memLp_congr_ae hEq).2 hFlat).toLp_congr hFlat hEq

/-- Smooth graph approximants vanishing on the inner face place the
transported limiting pair in the flat-collar derivative graph completion. -/
theorem graphPullbackJet_mem_collarCompletion {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : (X × ℝ) → F} {v : ι → (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hgc : ContDiff ℝ 1 g) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hvC : ∀ i, ContDiff ℝ 1 (v i)) (hvc : ∀ i, HasCompactSupport (v i))
    (hEnd : ∀ i x, v i (x, g x + L) = 0)
    (hv : ∀ i, MemLp (v i) 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hE : ∀ i, MemLp (fderiv ℝ (v i)) 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hvlim : Tendsto (fun i => eLpNorm (v i - u) 2 ((μ.prod volume).restrict (graphCollar g L)))
      l (𝓝 0))
    (hElim : Tendsto (fun i =>
      eLpNorm (fderiv ℝ (v i) - D) 2 ((μ.prod volume).restrict (graphCollar g L))) l (𝓝 0)) :
    graphPullbackJet hg μ L (hgc.continuous_fderiv (by simp)) hM hu hD ∈
      collarCompletion (F := F) μ L := by
  let hA := hgc.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  change graphPullbackJet hg μ L hA hM hu hD ∈
    ((volumeJetMap (F := F) μ L).range.topologicalClosure : Set _)
  rw [Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto (tendsto_graphPullbackJet hg μ L hA hM hu hv hD hE hvlim hElim)
    (Eventually.of_forall fun i => ?_)
  exact ⟨regularField_graphPullback hg hgc L (hvC i) (hvc i) (hEnd i),
    volumeJetMap_graphPullback hg μ L hgc hM (hvC i) (hvc i) (hEnd i) (hv i) (hE i)⟩

end Completion

end DropFormation.Manuscript.AppA.Lemma03GraphTransport
