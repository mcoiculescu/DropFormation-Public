import DropFormation.Manuscript.AppA.Lemma03FlatTrace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring

/-!
The graph change of variables and boundary-weight estimates in the proof of
Lemma A.3. The volume change is shown by translation invariance on each
inward fibre. The boundary comparison uses the graph Jacobian on the base
coordinates. These estimates do not use Sobolev density.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma03GraphChart

variable {X : Type*} [MeasurableSpace X]

/-- A flattened point `(x,s)` corresponds to the point `(x,g x+s)`
    in the graph chart. -/
def graphShear {g : X → ℝ} (hg : Measurable g) : X × ℝ ≃ᵐ X × ℝ where
  toFun p := (p.1, g p.1 + p.2)
  invFun p := (p.1, p.2 - g p.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)
  measurable_toFun := measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hg.comp measurable_fst))

/-- The inward fibres are translated, so the graph flattening preserves the
    full product measure. -/
theorem graphShear_measurePreserving (μ : Measure X) [SFinite μ] {g : X → ℝ}
    (hg : Measurable g) :
    MeasurePreserving (graphShear hg) (μ.prod volume) (μ.prod volume) := by
  exact (MeasurePreserving.id μ).skew_product (g := fun x s => g x + s)
    ((hg.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun x => map_add_left_eq_self volume (g x))

/-- The collar on the liquid side of the graph, described by vertical
    distance above the graph. -/
def graphCollar (g : X → ℝ) (L : ℝ) : Set (X × ℝ) :=
  {p | p.2 - g p.1 ∈ Ioc 0 L}

theorem measurableSet_graphCollar {g : X → ℝ} (hg : Measurable g) (L : ℝ) :
    MeasurableSet (graphCollar g L) :=
  measurableSet_Ioc.preimage (measurable_snd.sub (hg.comp measurable_fst))

theorem graphShear_preimage_graphCollar {g : X → ℝ} (hg : Measurable g) (L : ℝ) :
    graphShear hg ⁻¹' graphCollar g L = univ ×ˢ Ioc 0 L := by
  ext p
  change (g p.1 + p.2 - g p.1 ∈ Ioc 0 L) ↔ p.1 ∈ univ ∧ p.2 ∈ Ioc 0 L
  have h : g p.1 + p.2 - g p.1 = p.2 := by ring
  simp only [h, mem_univ, true_and]

theorem graphShear_collar_measurePreserving (μ : Measure X) [SFinite μ]
    {g : X → ℝ} (hg : Measurable g) (L : ℝ) :
    MeasurePreserving (graphShear hg) (μ.prod (volume.restrict (Ioc 0 L)))
      ((μ.prod volume).restrict (graphCollar g L)) := by
  have hFull := graphShear_measurePreserving μ hg
  refine ⟨hFull.measurable, ?_⟩
  calc
    (μ.prod (volume.restrict (Ioc 0 L))).map (graphShear hg) =
        ((μ.prod volume).restrict (univ ×ˢ Ioc 0 L)).map (graphShear hg) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    _ = ((μ.prod volume).map (graphShear hg)).restrict (graphCollar g L) := by
      rw [Measure.restrict_map hFull.measurable (measurableSet_graphCollar hg L),
        graphShear_preimage_graphCollar]
    _ = (μ.prod volume).restrict (graphCollar g L) := by rw [hFull.map_eq]

/-- The product-collar and graph-collar volume integrals coincide for the
    pulled-back integrand. -/
theorem integral_graphCollar (μ : Measure X) [SFinite μ] {g : X → ℝ}
    (hg : Measurable g) (L : ℝ) (f : X × ℝ → ℝ) :
    (∫ p, f (graphShear hg p) ∂μ.prod (volume.restrict (Ioc 0 L))) =
      ∫ p in graphCollar g L, f p ∂μ.prod volume :=
  (graphShear_collar_measurePreserving μ hg L).integral_comp' f

section Surface

variable {E : Type*} [NormedAddCommGroup E]

/-- The density in horizontal graph coordinates, given its gradient. -/
noncomputable def graphDensity (grad : X → E) (x : X) : ℝ :=
  Real.sqrt (1 + ‖grad x‖ ^ 2)

/-- The determinant of the induced metric for a graph over two
    Cartesian coordinates, with partial derivatives `a` and `b`. -/
theorem graph_metric_determinant (a b : ℝ) :
    (1 + a ^ 2) * (1 + b ^ 2) - (a * b) ^ 2 = 1 + a ^ 2 + b ^ 2 := by
  ring

/-- The boundary measure expressed on the base of the graph. -/
noncomputable def graphSurfaceMeasure (μ : Measure X) (grad : X → E) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (graphDensity grad x)

omit [MeasurableSpace X] in
theorem one_le_graphDensity (grad : X → E) (x : X) : 1 ≤ graphDensity grad x := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ graphDensity grad x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

omit [MeasurableSpace X] in
theorem graphDensity_le (grad : X → E) {M : ℝ} {x : X} (hM : 0 ≤ M)
    (hgrad : ‖grad x‖ ≤ M) : graphDensity grad x ≤ Real.sqrt (1 + M ^ 2) := by
  exact Real.sqrt_le_sqrt (add_le_add le_rfl ((sq_le_sq₀ (norm_nonneg _) hM).2 hgrad))

theorem le_graphSurfaceMeasure (μ : Measure X) (grad : X → E) :
    μ ≤ graphSurfaceMeasure μ grad := by
  have h := withDensity_mono (μ := μ) (g := fun x => ENNReal.ofReal (graphDensity grad x))
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (one_le_graphDensity grad x))
  simpa only [graphSurfaceMeasure, ENNReal.ofReal_one, withDensity_const, one_smul] using h

theorem graphSurfaceMeasure_le (μ : Measure X) (grad : X → E) {M : ℝ}
    (hM : 0 ≤ M) (hgrad : ∀ x, ‖grad x‖ ≤ M) :
    graphSurfaceMeasure μ grad ≤ ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) • μ := by
  rw [← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (graphDensity_le grad hM (hgrad x)))

theorem integral_graphSurfaceMeasure_le (μ : Measure X) (grad : X → E) {M : ℝ}
    (hM : 0 ≤ M) (hgrad : ∀ x, ‖grad x‖ ≤ M) {f : X → ℝ}
    (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂graphSurfaceMeasure μ grad) ≤
      Real.sqrt (1 + M ^ 2) * ∫ x, f x ∂μ := by
  have hle := graphSurfaceMeasure_le μ grad hM hgrad
  have h := integral_mono_measure hle (Filter.Eventually.of_forall hnonneg)
    (hf.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul] using h

end Surface

/-- The bounded trace estimate for strong normal slices on a graph
    collar, with the graph surface density in the boundary integral.
    The direction of the inward normal-coordinate curve is vertical,
    so its derivative uses the physical vertical derivative. -/
theorem graph_collar_trace {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E]
    (μ : Measure X) [SFinite μ] {g : X → ℝ} (hg : Measurable g)
    (grad : X → E) {M : ℝ} (hM : 0 ≤ M) (hgrad : ∀ x, ‖grad x‖ ≤ M)
    (L : ℝ) (hL : 0 ≤ L) (v d : X × ℝ → F)
    (hv : MemLp v 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hd : MemLp d 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hMeas : AEStronglyMeasurable (fun x => v (x, g x)) μ)
    (hEnd : ∀ x, v (x, g x + L) = 0)
    (hDeriv : ∀ x t, t ∈ Icc (g x) (g x + L) →
      HasDerivAt (fun z => v (x, z)) (d (x, t)) t)
    (hCont : ∀ x, ContinuousOn (fun t => d (x, t)) (Icc (g x) (g x + L))) :
    MemLp (fun x => v (x, g x)) 2 (graphSurfaceMeasure μ grad) ∧
      (∫ x, ‖v (x, g x)‖ ^ 2 ∂graphSurfaceMeasure μ grad) ≤
        2 * Real.sqrt (1 + M ^ 2) *
          Real.sqrt (∫ p in graphCollar g L, ‖v p‖ ^ 2 ∂μ.prod volume) *
          Real.sqrt (∫ p in graphCollar g L, ‖d p‖ ^ 2 ∂μ.prod volume) := by
  let vFlat : X × ℝ → F := v ∘ graphShear hg
  let dFlat : X × ℝ → F := d ∘ graphShear hg
  have hPres := graphShear_collar_measurePreserving μ hg L
  have hFace (x : X) : vFlat (x, 0) = v (x, g x) := by
    change v (x, g x + 0) = v (x, g x)
    rw [add_zero]
  have hShift (x : X) : MapsTo (fun t => g x + t) (Icc 0 L) (Icc (g x) (g x + L)) := by
    intro t ht
    exact ⟨le_add_of_nonneg_right ht.1, add_le_add le_rfl ht.2⟩
  have hFlatDeriv (x : X) (s : ℝ) (hs : s ∈ Icc 0 L) :
      HasDerivAt (fun z => vFlat (x, z)) (dFlat (x, s)) s := by
    have hTranslate : HasDerivAt (fun t : ℝ => g x + t) 1 s :=
      (hasDerivAt_id' s).const_add (g x)
    change HasDerivAt (fun z => v (x, g x + z)) (d (x, g x + s)) s
    simpa only [one_smul, Function.comp_def] using
      (hDeriv x (g x + s) (hShift x hs)).scomp s hTranslate
  have hFlatCont (x : X) : ContinuousOn (fun t => dFlat (x, t)) (Icc 0 L) := by
    change ContinuousOn (fun t => d (x, g x + t)) (Icc 0 L)
    have hContinuous : Continuous (fun t : ℝ => g x + t) :=
      (continuous_const : Continuous (fun _ : ℝ => g x)).add
        (continuous_id : Continuous (id : ℝ → ℝ))
    exact (hCont x).comp' hContinuous.continuousOn (hShift x)
  have hFlatEnd (x : X) : vFlat (x, L) = 0 := hEnd x
  have hFlatMeas : AEStronglyMeasurable (fun x => vFlat (x, 0)) μ := by
    simpa only [hFace] using hMeas
  obtain ⟨hFaceLp, hBound⟩ := Lemma03FlatTrace.flat_collar_trace μ L hL vFlat dFlat
    (hv.comp_measurePreserving hPres) (hd.comp_measurePreserving hPres)
    hFlatMeas hFlatEnd hFlatDeriv hFlatCont
  simp only [hFace] at hFaceLp hBound
  refine ⟨(hFaceLp.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (graphSurfaceMeasure_le μ grad hM hgrad), ?_⟩
  have hFaceIntegrable := (memLp_two_iff_integrable_sq_norm hMeas).mp hFaceLp
  have hvChange := integral_graphCollar μ hg L (fun p => ‖v p‖ ^ 2)
  have hdChange := integral_graphCollar μ hg L (fun p => ‖d p‖ ^ 2)
  rw [show (∫ p, ‖vFlat p‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) =
      ∫ p in graphCollar g L, ‖v p‖ ^ 2 ∂μ.prod volume from hvChange,
    show (∫ p, ‖dFlat p‖ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 L))) =
      ∫ p in graphCollar g L, ‖d p‖ ^ 2 ∂μ.prod volume from hdChange] at hBound
  calc
    _ ≤ Real.sqrt (1 + M ^ 2) * ∫ x, ‖v (x, g x)‖ ^ 2 ∂μ :=
      integral_graphSurfaceMeasure_le μ grad hM hgrad hFaceIntegrable (fun x => sq_nonneg _)
    _ ≤ Real.sqrt (1 + M ^ 2) *
        (2 * Real.sqrt (∫ p in graphCollar g L, ‖v p‖ ^ 2 ∂μ.prod volume) *
          Real.sqrt (∫ p in graphCollar g L, ‖d p‖ ^ 2 ∂μ.prod volume)) :=
      mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg (1 + M ^ 2))
    _ = _ := by ring

end DropFormation.Manuscript.AppA.Lemma03GraphChart
