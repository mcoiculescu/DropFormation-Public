import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The zero-trace Sobolev graph for Appendix A.1

The graph is the closure of the linear jet map on compactly supported
`C¹` Cartesian fields supported in the domain. The matrix coordinates of
the derivative carry the physical Frobenius norm. The squared graph norm is the
sum of the squared `L²` norms of the field and its derivative.
-/

namespace DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

abbrev FrobeniusGradient := EuclideanSpace ℝ (Fin 3 × Fin 3)

abbrev SobolevJet :=
  WithLp 2 (Lp Cartesian 2 (volume : Measure Cartesian) ×
    Lp FrobeniusGradient 2 (volume : Measure Cartesian))

/-- Cartesian matrix entries with the component index first and the derivative index second. -/
def gradientEntries (u : Cartesian → Cartesian) (x : Cartesian) : FrobeniusGradient :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 3 ↦ fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1

private def gradientEntriesCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] FrobeniusGradient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ij : Fin 3 × Fin 3 ↦
      (EuclideanSpace.proj ij.1).comp (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single ij.2 1)))

private theorem gradientEntries_eq_comp (u : Cartesian → Cartesian) :
    gradientEntries u = gradientEntriesCLM ∘ fderiv ℝ u := rfl

@[simp] theorem gradientEntries_apply (u : Cartesian → Cartesian) (x : Cartesian)
    (ij : Fin 3 × Fin 3) :
    gradientEntries u x ij = fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1 := rfl

theorem norm_gradientEntries_sq (u : Cartesian → Cartesian) (x : Cartesian) :
    ‖gradientEntries u x‖ ^ 2 =
      ∑ ij : Fin 3 × Fin 3, (fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem continuous_gradientEntries {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) :
    Continuous (gradientEntries u) := by
  rw [gradientEntries_eq_comp]
  exact gradientEntriesCLM.continuous.comp (hu.continuous_fderiv one_ne_zero)

theorem tsupport_gradientEntries_subset (u : Cartesian → Cartesian) :
    tsupport (gradientEntries u) ⊆ tsupport u := by
  rw [gradientEntries_eq_comp]
  exact (tsupport_comp_subset (map_zero gradientEntriesCLM) _).trans (tsupport_fderiv_subset ℝ)

theorem hasCompactSupport_gradientEntries {u : Cartesian → Cartesian}
    (huK : HasCompactSupport u) : HasCompactSupport (gradientEntries u) :=
  huK.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradientEntries_subset u)

theorem memLp_testField {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) : MemLp u 2 volume :=
  hu.continuous.memLp_of_hasCompactSupport huK

theorem memLp_testGradient {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) : MemLp (gradientEntries u) 2 volume :=
  (continuous_gradientEntries hu).memLp_of_hasCompactSupport (hasCompactSupport_gradientEntries huK)

private theorem gradientEntries_add {u v : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    gradientEntries (u + v) = gradientEntries u + gradientEntries v := by
  funext x
  change gradientEntriesCLM (fderiv ℝ (u + v) x) =
    gradientEntriesCLM (fderiv ℝ u x) + gradientEntriesCLM (fderiv ℝ v x)
  rw [fderiv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x), map_add]

private theorem gradientEntries_const_smul (c : ℝ) (u : Cartesian → Cartesian) :
    gradientEntries (c • u) = c • gradientEntries u := by
  funext x
  change gradientEntriesCLM (fderiv ℝ (c • u) x) = c • gradientEntriesCLM (fderiv ℝ u x)
  rw [fderiv_const_smul_field, Pi.smul_apply, map_smul]

/-- Both components of the jet are global `L²` classes. -/
def testJet (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) : SobolevJet :=
  WithLp.toLp 2 ((memLp_testField hu huK).toLp u, (memLp_testGradient hu huK).toLp (gradientEntries u))

@[simp] theorem testJet_fst (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) :
    (testJet u hu huK).fst = (memLp_testField hu huK).toLp u := rfl

@[simp] theorem testJet_snd (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) :
    (testJet u hu huK).snd = (memLp_testGradient hu huK).toLp (gradientEntries u) := rfl

private theorem testJet_add {u v : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (huK : HasCompactSupport u) (hvK : HasCompactSupport v) :
    testJet (u + v) (hu.add hv) (huK.add hvK) = testJet u hu huK + testJet v hv hvK := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact MemLp.toLp_add (memLp_testField hu huK) (memLp_testField hv hvK)
  · have h₁ := memLp_testGradient hu huK
    have h₂ := memLp_testGradient hv hvK
    exact (MemLp.toLp_congr (memLp_testGradient (hu.add hv) (huK.add hvK)) (h₁.add h₂) (Filter.Eventually.of_forall
      (fun x ↦ congrFun (gradientEntries_add hu hv) x))).trans (MemLp.toLp_add h₁ h₂)

set_option maxHeartbeats 400000 in
private theorem testJet_smul (c : ℝ) {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) :
    testJet (c • u) (hu.const_smul c) huK.smul_left = c • testJet u hu huK := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact MemLp.toLp_const_smul c (memLp_testField hu huK)
  · have h := memLp_testGradient hu huK
    have hK : HasCompactSupport (c • u) :=
      HasCompactSupport.smul_left (f := fun _ : Cartesian ↦ c) huK
    have hC : MemLp (gradientEntries (c • u)) 2 volume :=
      memLp_testGradient (u := c • u) (hu.const_smul c) hK
    change hC.toLp (gradientEntries (c • u)) = c • h.toLp (gradientEntries u)
    exact (MemLp.toLp_congr hC (h.const_smul c) (Filter.Eventually.of_forall
      (fun x ↦ congrFun (gradientEntries_const_smul c u) x))).trans (MemLp.toLp_const_smul c h)

/-- The linear space of `C¹` test fields compactly supported in the domain. -/
def zeroTraceTestFields (Ω : Set Cartesian) : Submodule ℝ (Cartesian → Cartesian) where
  carrier := {u | ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω}
  zero_mem' := ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, hu.2.1.add hv.2.1,
      (tsupport_add u v).trans (union_subset hu.2.2 hv.2.2)⟩
  smul_mem' := by
    intro c u hu
    have hK : HasCompactSupport ((fun _ : Cartesian ↦ c) • u) := hu.2.1.smul_left
    have hSupp := tsupport_smul_subset_right (fun _ : Cartesian ↦ c) u
    exact ⟨hu.1.const_smul c, hK, hSupp.trans hu.2.2⟩

/-- The derivative graph before taking its closure. -/
def testJetLinear (Ω : Set Cartesian) : zeroTraceTestFields Ω →ₗ[ℝ] SobolevJet where
  toFun u := testJet u u.property.1 u.property.2.1
  map_add' u v := testJet_add u.property.1 v.property.1 u.property.2.1 v.property.2.1
  map_smul' c u := testJet_smul c u.property.1 u.property.2.1

theorem injective_testJetLinear (Ω : Set Cartesian) : Function.Injective (testJetLinear Ω) := by
  intro u v huv
  apply Subtype.ext
  have h := congrArg (fun w : SobolevJet ↦ w.fst) huv
  change (memLp_testField u.property.1 u.property.2.1).toLp (u : Cartesian → Cartesian) =
    (memLp_testField v.property.1 v.property.2.1).toLp (v : Cartesian → Cartesian) at h
  exact (Continuous.ae_eq_iff_eq volume u.property.1.continuous v.property.1.continuous).mp
    ((MemLp.toLp_eq_toLp_iff _ _).mp h)

/-- The closed zero-trace derivative graph in the Hilbert product of global `L²` spaces. -/
def zeroTraceGraph (Ω : Set Cartesian) : Submodule ℝ SobolevJet :=
  (LinearMap.range (testJetLinear Ω)).topologicalClosure

theorem isClosed_zeroTraceGraph (Ω : Set Cartesian) : IsClosed (zeroTraceGraph Ω : Set SobolevJet) :=
  (LinearMap.range (testJetLinear Ω)).isClosed_topologicalClosure

theorem testJet_mem_zeroTraceGraph {Ω : Set Cartesian} {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) :
    testJet u hu huK ∈ zeroTraceGraph Ω := by
  let v : zeroTraceTestFields Ω := ⟨u, hu, huK, huΩ⟩
  exact (LinearMap.range (testJetLinear Ω)).le_topologicalClosure (LinearMap.mem_range_self _ v)

/-- The canonical embedding of compactly supported test fields into the closed graph. -/
def compactFieldJet {Ω : Set Cartesian} (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) : zeroTraceGraph Ω :=
  ⟨testJet u hu huK, testJet_mem_zeroTraceGraph hu huK huΩ⟩

private theorem norm_toLp_sq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Cartesian → F} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : Cartesian, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem testJet_snd_norm_sq (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) :
    ‖(testJet u hu huK).snd‖ ^ 2 = ∫ x : Cartesian, ‖gradientEntries u x‖ ^ 2 := by
  rw [testJet_snd, norm_toLp_sq_integral]

theorem testJet_norm_sq (u : Cartesian → Cartesian) (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) :
    ‖testJet u hu huK‖ ^ 2 = ∫ x : Cartesian, ‖u x‖ ^ 2 + ‖gradientEntries u x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, testJet_fst, testJet_snd,
    norm_toLp_sq_integral, norm_toLp_sq_integral]
  exact (integral_add
    ((memLp_two_iff_integrable_sq_norm (memLp_testField hu huK).aestronglyMeasurable).mp
      (memLp_testField hu huK))
    ((memLp_two_iff_integrable_sq_norm (memLp_testGradient hu huK).aestronglyMeasurable).mp
      (memLp_testGradient hu huK))).symm

theorem norm_jetField_le (v : SobolevJet) : ‖v.fst‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v

theorem norm_jetGradient_le (v : SobolevJet) : ‖v.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v

end

end DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
