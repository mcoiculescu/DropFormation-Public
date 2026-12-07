import DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
import DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1

/-!
# The physical periodic Sobolev graph

Quotient jets record a physical weak derivative on the entire covering
tube. The compactly supported tests use only finitely many axial cells.
The transverse affine correction is a member of this graph.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph

open Function MeasureTheory Set
open Lemma01PeriodicGraph Lemma01PeriodicMeanField Lemma01Piola Lemma01ZeroTraceGraph
open Lemma03EndExtension Lemma03LocalMollify Lemma03PhysicalH1
open scoped ContDiff ENNReal

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

private abbrev jetVelocity (w : PeriodicSobolevJet h) : Cartesian → Cartesian :=
  liftField L w.fst

private abbrev jetDerivative (w : PeriodicSobolevJet h) : Cartesian → Cartesian →L[ℝ] Cartesian :=
  fun x ↦ gradientOperator (liftField L w.snd x)

/-- The quotient projection preserves null sets in the pullback to a compact part of the covering tube. -/
theorem quasiMeasurePreserving_periodicProjection_compact (hc : Continuous h)
    {K : Set Cartesian} (hK : IsCompact K) (hKU : K ⊆ liftedTube h) :
    Measure.QuasiMeasurePreserving (periodicProjection L) (volume.restrict K) (tubeMeasure h) := by
  obtain ⟨N, hμ⟩ := map_restrict_le_periodicVolume hc hK hKU
  exact ⟨(continuous_periodicProjection L).measurable, Measure.absolutelyContinuous_of_le_smul hμ⟩

private theorem memLp_liftField_compact (hc : Continuous h)
    {K : Set Cartesian} (hK : IsCompact K) (hKU : K ⊆ liftedTube h)
    {F : Type*} [NormedAddCommGroup F] (q : Lp F 2 (tubeMeasure h)) :
    MemLp (liftField L q) 2 (volume.restrict K) := by
  obtain ⟨N, hμ⟩ := map_restrict_le_periodicVolume hc hK hKU
  exact ((Lp.memLp q).of_measure_le_smul (by simp) hμ).comp_of_map
    (continuous_periodicProjection L).measurable.aemeasurable

omit [Fact (0 < L)] in
private theorem weakDerivative_of_compact {u : Cartesian → Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hKWeak : ∀ {K : Set Cartesian}, IsCompact K → K ⊆ liftedTube h →
      WeakDerivative volume K u D) :
    WeakDerivative volume (liftedTube h) u D := by
  intro e ψ hψ hψK hψU
  have hTest := hKWeak hψK hψU e ψ hψ hψK (Subset.rfl : tsupport ψ ⊆ tsupport ψ)
  have hValue (x : Cartesian) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  have hGradient (x : Cartesian) (hx : x ∉ tsupport ψ) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hValue,
    setIntegral_eq_integral_of_forall_compl_eq_zero hGradient] at hTest
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hValue x fun hx' ↦ hx (hψU hx')),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ hGradient x fun hx' ↦ hx (hψU hx'))]

set_option maxHeartbeats 800000 in
/-- The physical periodic H¹ fields and derivatives, with the same L² norm
as the ambient quotient Sobolev jet. -/
def periodicH1Graph (hc : Continuous h) : Submodule ℝ (PeriodicSobolevJet h) where
  carrier := {w | WeakDerivative volume (liftedTube h) (jetVelocity w) (jetDerivative w)}
  zero_mem' := by
    apply weakDerivative_of_compact
    intro K hK hKU
    let hP := quasiMeasurePreserving_periodicProjection_compact hc hK hKU
    have hv := hP.ae_eq_comp (Lp.coeFn_zero Cartesian 2 (tubeMeasure h))
    have hG := hP.ae_eq_comp (Lp.coeFn_zero FrobeniusGradient 2 (tubeMeasure h))
    refine weakDerivative_congr (weakDerivative_zero volume K) hv.symm ?_
    filter_upwards [hG] with x hx
    change 0 = gradientOperator (((0 : Lp FrobeniusGradient 2 (tubeMeasure h)) :
      PeriodicSpace L → FrobeniusGradient) (periodicProjection L x))
    exact (congrArg gradientOperator hx).trans (map_zero gradientOperator) |>.symm
  add_mem' := by
    intro u v hu hv
    apply weakDerivative_of_compact
    intro K hK hKU
    let hP := quasiMeasurePreserving_periodicProjection_compact hc hK hKU
    have hvEq := hP.ae_eq_comp (Lp.coeFn_add u.fst v.fst)
    have hGEq := hP.ae_eq_comp (Lp.coeFn_add u.snd v.snd)
    have hSumWeak := weakDerivative_add
      (weakDerivative_restrict hKU hu) (weakDerivative_restrict hKU hv)
      (memLp_liftField_compact hc hK hKU u.fst) (memLp_liftField_compact hc hK hKU v.fst)
      (gradientOperator.comp_memLp' (memLp_liftField_compact hc hK hKU u.snd))
      (gradientOperator.comp_memLp' (memLp_liftField_compact hc hK hKU v.snd))
    refine weakDerivative_congr hSumWeak hvEq.symm ?_
    filter_upwards [hGEq] with x hx
    let G : Lp FrobeniusGradient 2 (tubeMeasure h) := u.snd + v.snd
    change gradientOperator (liftField L u.snd x) + gradientOperator (liftField L v.snd x) =
      gradientOperator (liftField L G x)
    change liftField L G x = liftField L u.snd x + liftField L v.snd x at hx
    rw [hx, map_add]
  smul_mem' := by
    intro c w hw
    apply weakDerivative_of_compact
    intro K hK hKU
    let hP := quasiMeasurePreserving_periodicProjection_compact hc hK hKU
    have hvEq := hP.ae_eq_comp (Lp.coeFn_smul c w.fst)
    have hGEq := hP.ae_eq_comp (Lp.coeFn_smul c w.snd)
    have hScaledWeak := weakDerivative_const_smul (weakDerivative_restrict hKU hw) c
    refine weakDerivative_congr hScaledWeak hvEq.symm ?_
    filter_upwards [hGEq] with x hx
    let G : Lp FrobeniusGradient 2 (tubeMeasure h) := c • w.snd
    change c • gradientOperator (liftField L w.snd x) =
      gradientOperator (liftField L G x)
    change liftField L G x = c • liftField L w.snd x at hx
    rw [hx, map_smul]

theorem periodicH1Graph_weakDerivative (hc : Continuous h) (w : periodicH1Graph hc) :
    WeakDerivative volume (liftedTube h)
      (liftField L (w : PeriodicSobolevJet h).fst)
      (fun x ↦ gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x)) :=
  w.property

theorem periodicZeroTraceGraph_le_periodicH1Graph (hc : Continuous h) :
    periodicZeroTraceGraph hc ≤ periodicH1Graph hc :=
  fun _ hw ↦ periodicZeroTraceGraph_weakDerivative hc ⟨_, hw⟩

private def affineMeanMatrix (c : ℝ) : FrobeniusGradient :=
  gradientEntries (c • transverseMeanField : Cartesian →L[ℝ] Cartesian) 0

private theorem affineMeanMatrix_operator (c : ℝ) :
    gradientOperator (affineMeanMatrix c) = c • transverseMeanField := by
  rw [affineMeanMatrix, gradientOperator_gradientEntries, ContinuousLinearMap.fderiv]

/-- The affine correction as a physical quotient field and its constant
gradient. Its parameter is its divergence. -/
def periodicAffineMeanJet (hc : Continuous h) (c : ℝ) : PeriodicSobolevJet h :=
  letI : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  WithLp.toLp 2 (((periodicMeanField_h1 hc c).1).toLp (periodicMeanField L c),
    (memLp_const (affineMeanMatrix c)).toLp (fun _ ↦ affineMeanMatrix c))

private theorem periodicAffineMeanJet_fst_ae (hc : Continuous h) (c : ℝ) :
    ⇑(periodicAffineMeanJet hc c).fst =ᵐ[tubeMeasure h] periodicMeanField L c :=
  (periodicMeanField_h1 hc c).1.coeFn_toLp

private theorem periodicAffineMeanJet_snd_ae (hc : Continuous h) (c : ℝ) :
    ⇑(periodicAffineMeanJet hc c).snd =ᵐ[tubeMeasure h] fun _ ↦ affineMeanMatrix c := by
  let : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  have hMatrix : MemLp (fun _ : PeriodicSpace L ↦ affineMeanMatrix c) 2 (tubeMeasure h) :=
    memLp_const _
  exact hMatrix.coeFn_toLp

theorem periodicAffineMeanJet_mem_periodicH1Graph (hc : Continuous h) (c : ℝ) :
    periodicAffineMeanJet hc c ∈ periodicH1Graph hc := by
  apply weakDerivative_of_compact
  intro K hK hKU
  let hP := quasiMeasurePreserving_periodicProjection_compact hc hK hKU
  have hv := hP.ae_eq_comp (periodicAffineMeanJet_fst_ae hc c)
  have hG := hP.ae_eq_comp (periodicAffineMeanJet_snd_ae hc c)
  refine weakDerivative_congr (weakDerivative_restrict hKU (weakDerivative_periodicMeanField h c))
    hv.symm ?_
  filter_upwards [hG] with x hx
  change c • transverseMeanField = gradientOperator (liftField L (periodicAffineMeanJet hc c).snd x)
  change liftField L (periodicAffineMeanJet hc c).snd x = affineMeanMatrix c at hx
  rw [hx, affineMeanMatrix_operator]

theorem periodicAffineMeanJet_gradientOperator_ae (hc : Continuous h) (c : ℝ) :
    (fun x ↦ gradientOperator ((periodicAffineMeanJet hc c).snd x)) =ᵐ[tubeMeasure h]
      fun _ ↦ c • transverseMeanField :=
  (periodicAffineMeanJet_snd_ae hc c).mono fun _ hx ↦
    (congrArg gradientOperator hx).trans (affineMeanMatrix_operator c)

private theorem gradientOperator_entry_formula (A : FrobeniusGradient) (v : Cartesian) (i : Fin 3) :
    gradientOperator A v i = ∑ j : Fin 3, v j * A (i, j) := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  change P (gradientOperator A v) = _
  rw [gradientOperator, sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

theorem divergenceOf_gradientOperator (A : FrobeniusGradient) :
    divergenceOf (gradientOperator A) = ∑ i : Fin 3, A (i, i) := by
  rw [divergenceOf]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradientOperator_entry_formula]
  simp [PiLp.single_apply, ite_mul]

theorem periodicTubeVolume_pos (hc : Continuous h) (hp : ∀ z, 0 < h z)
    [IsFiniteMeasure (tubeMeasure h)] :
    0 < (tubeMeasure h).real univ := by
  have hNe : (tube h).Nonempty := ⟨(0, 0), by
    change ‖(0 : Transverse)‖ < h 0
    simpa only [norm_zero] using hp 0⟩
  have hVol : 0 < (tubeMeasure h) univ := by
    rw [Measure.restrict_apply_univ]
    exact IsOpen.measure_pos volume (isOpen_tube hc) hNe
  exact ENNReal.toReal_pos hVol.ne' (measure_ne_top _ _)

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
