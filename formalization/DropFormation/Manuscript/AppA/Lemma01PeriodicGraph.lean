import DropFormation.Manuscript.AppA.Lemma01Periodization
import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import DropFormation.Manuscript.AppA.Lemma03WeakClosure

/-!
# Periodic Sobolev jets from the cut tube

Periodization identifies the `L²` norms on the quotient tube and the
fundamental tube. For compactly supported cut fields the differentiated
periodic lift is the periodization of the cut derivative. These identities
extend the periodic jet map to the closed zero-trace graph.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicGraph

open Filter MeasureTheory Set
open Lemma01Periodization Lemma01ZeroTraceGraph
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The liquid tube cut at both ends of the open axial interval. -/
def cutTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  liftedTube h ∩ {x | x 2 ∈ Ioo 0 L}

theorem cutTube_subset_fundamentalTube {L : ℝ} (h : AddCircle L → ℝ) :
    cutTube h ⊆ fundamentalTube h :=
  inter_subset_inter_right _ (fun _ hx ↦ Ioo_subset_Ico_self hx)

theorem isOpen_cutTube {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsOpen (cutTube h) :=
  (isOpen_liftedTube hh).inter (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))

/-- The lower axial seam has zero volume. -/
theorem restrict_cutTube_eq_fundamentalTube {L : ℝ} (h : AddCircle L → ℝ) :
    (volume : Measure Cartesian).restrict (cutTube h) = volume.restrict (fundamentalTube h) := by
  have hSeam : ∀ᵐ x : Cartesian ∂volume, x 2 ≠ 0 :=
    (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 2 0)
  apply Measure.restrict_congr_set
  filter_upwards [hSeam] with x hx
  apply propext
  refine ⟨fun hx' ↦ cutTube_subset_fundamentalTube h hx', ?_⟩
  intro hxTube
  exact ⟨hxTube.1, lt_of_le_of_ne hxTube.2.1 hx.symm, hxTube.2.2⟩

section Lp

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hh : Continuous h)
variable {F : Type*} [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

include hh

/-- Equality almost everywhere in the fundamental tube passes to its quotient. -/
theorem periodize_ae_eq {u v : Cartesian → F} (hu : Measurable u) (hv : Measurable v)
    (huv : u =ᵐ[volume.restrict (fundamentalTube h)] v) :
    periodize u =ᵐ[volume.restrict (tube h)] periodize v := by
  have hPres := measurePreserving_periodicProjection_tube hh
  rw [← hPres.map_eq]
  apply (ae_map_iff hPres.measurable.aemeasurable
    (measurableSet_eq_fun (measurable_periodize hu) (measurable_periodize hv))).2
  filter_upwards [huv, ae_restrict_mem (measurableSet_fundamentalTube hh)] with x hx hCell
  change liftField L (periodize u) x = liftField L (periodize v) x
  rw [liftField_periodize_of_mem u hCell.2, liftField_periodize_of_mem v hCell.2, hx]

private theorem memLp_periodizeLp (u : Lp F 2 (volume : Measure Cartesian)) :
    MemLp (periodize (L := L) u) 2 (volume.restrict (tube h)) :=
  (memLp_periodize_tube hh (Lp.stronglyMeasurable u).measurable
    ((Lp.memLp u).restrict (fundamentalTube h))).1

variable [NormedSpace ℝ F]

/-- Restrict an ambient (L^2) field to one tube cell and periodize it. -/
def periodizeLp :
    Lp F 2 (volume : Measure Cartesian) →L[ℝ] Lp F 2 (volume.restrict (tube h)) := by
  let P : Lp F 2 (volume : Measure Cartesian) →ₗ[ℝ] Lp F 2 (volume.restrict (tube h)) :=
    { toFun := fun u ↦ (memLp_periodizeLp hh u).toLp (periodize u)
      map_add' := fun u v ↦ by
        have hAdd : periodize (L := L) (⇑(u + v)) =ᵐ[volume.restrict (tube h)]
            periodize u + periodize v :=
          periodize_ae_eq hh (Lp.stronglyMeasurable (u + v)).measurable
            ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable v).measurable)
            (ae_restrict_of_ae (Lp.coeFn_add u v))
        exact (MemLp.toLp_congr _ _ hAdd).trans
          (MemLp.toLp_add (memLp_periodizeLp hh u) (memLp_periodizeLp hh v))
      map_smul' := fun c u ↦ by
        have hSmul : periodize (L := L) (⇑(c • u)) =ᵐ[volume.restrict (tube h)]
            c • periodize u :=
          periodize_ae_eq hh (Lp.stronglyMeasurable (c • u)).measurable
            ((Lp.stronglyMeasurable u).measurable.const_smul c) (ae_restrict_of_ae (Lp.coeFn_smul c u))
        exact (MemLp.toLp_congr _ _ hSmul).trans
          (MemLp.toLp_const_smul c (memLp_periodizeLp hh u)) }
  refine P.mkContinuous 1 (fun u ↦ ?_)
  change ‖(memLp_periodizeLp hh u).toLp (periodize u)‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_toLp, (memLp_periodize_tube hh (Lp.stronglyMeasurable u).measurable
    ((Lp.memLp u).restrict (fundamentalTube h))).2, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u Measure.restrict_le_self)

theorem periodizeLp_coeFn (u : Lp F 2 (volume : Measure Cartesian)) :
    ⇑(periodizeLp hh u) =ᵐ[volume.restrict (tube h)] periodize u :=
  (memLp_periodizeLp hh u).coeFn_toLp

theorem norm_periodizeLp_apply (u : Lp F 2 (volume : Measure Cartesian)) :
    ‖periodizeLp hh u‖ = (eLpNorm u 2 (volume.restrict (fundamentalTube h))).toReal := by
  change ‖(memLp_periodizeLp hh u).toLp (periodize u)‖ = _
  rw [Lp.norm_toLp, (memLp_periodize_tube hh (Lp.stronglyMeasurable u).measurable
    ((Lp.memLp u).restrict (fundamentalTube h))).2]

theorem norm_periodizeLp_apply_le (u : Lp F 2 (volume : Measure Cartesian)) :
    ‖periodizeLp hh u‖ ≤ ‖u‖ := by
  rw [norm_periodizeLp_apply, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u Measure.restrict_le_self)

theorem periodizeLp_toLp_coeFn {u : Cartesian → F} (hu : MemLp u 2 volume) (hm : Measurable u) :
    ⇑(periodizeLp hh (hu.toLp u)) =ᵐ[volume.restrict (tube h)] periodize u :=
  (periodizeLp_coeFn hh (hu.toLp u)).trans
    (periodize_ae_eq hh (Lp.stronglyMeasurable (hu.toLp u)).measurable hm
      (ae_restrict_of_ae hu.coeFn_toLp))

/-- A quotient field is recovered by periodizing any representative of its
lift on the fundamental tube. -/
theorem periodizeLp_eq_of_liftField_ae
    (u : Lp F 2 (volume : Measure Cartesian)) (v : Lp F 2 (volume.restrict (tube h)))
    (huv : (u : Cartesian → F) =ᵐ[volume.restrict (fundamentalTube h)] liftField L v) :
    periodizeLp hh u = v := by
  apply Lp.ext
  refine (periodizeLp_coeFn hh u).trans ?_
  have hPres := measurePreserving_periodicProjection_tube hh
  let g : PeriodicSpace L → F := v
  have hg : Measurable g := (Lp.stronglyMeasurable v).measurable
  change periodize (u : Cartesian → F) =ᵐ[volume.restrict (tube h)] g
  rw [← hPres.map_eq]
  apply (ae_map_iff hPres.measurable.aemeasurable (measurableSet_eq_fun
    (measurable_periodize (Lp.stronglyMeasurable u).measurable) hg)).2
  filter_upwards [huv, ae_restrict_mem (measurableSet_fundamentalTube hh)] with x hx hCell
  change liftField L (periodize u) x = liftField L v x
  exact (liftField_periodize_of_mem u hCell.2).trans hx

theorem periodizeLp_compLpL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (A : F →L[ℝ] G) (u : Lp F 2 (volume : Measure Cartesian)) :
    periodizeLp hh (A.compLpL 2 volume u) =
      A.compLpL 2 (volume.restrict (tube h)) (periodizeLp hh u) := by
  apply Lp.ext
  refine (periodizeLp_coeFn hh (A.compLpL 2 volume u)).trans ?_
  have hOp := periodize_ae_eq hh
    (Lp.stronglyMeasurable (A.compLpL 2 volume u)).measurable
    (A.continuous.measurable.comp (Lp.stronglyMeasurable u).measurable)
    (ae_restrict_of_ae (A.coeFn_compLpL u))
  refine hOp.trans ?_
  exact ((A.coeFn_compLpL (periodizeLp hh u)).trans
    ((periodizeLp_coeFn hh u).fun_comp A)).symm

theorem norm_periodizeLp_toLp_of_support_subset {u : Cartesian → F}
    (hu : MemLp u 2 volume) (hs : Function.support u ⊆ fundamentalTube h) :
    ‖periodizeLp hh (hu.toLp u)‖ = ‖hu.toLp u‖ := by
  rw [norm_periodizeLp_apply, Lp.norm_toLp,
    eLpNorm_congr_ae (ae_restrict_of_ae hu.coeFn_toLp), eLpNorm_restrict_eq_of_support_subset hs]

end Lp

/-- The physical quotient (L^2) field and its Frobenius gradient. -/
abbrev PeriodicSobolevJet {L : ℝ} [Fact (0 < L)] (h : AddCircle L → ℝ) :=
  WithLp 2 (Lp Cartesian 2 (volume.restrict (tube h)) ×
    Lp FrobeniusGradient 2 (volume.restrict (tube h)))

section Graph

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hh : Continuous h)

/-- Periodize both components of the physical Sobolev jet. -/
def periodizeSobolevJet (hh : Continuous h) : SobolevJet →L[ℝ] PeriodicSobolevJet h :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((periodizeLp hh).comp (WithLp.fstL 2 ℝ _ _)).prod
      ((periodizeLp hh).comp (WithLp.sndL 2 ℝ _ _)))

@[simp] theorem periodizeSobolevJet_fst (w : SobolevJet) :
    (periodizeSobolevJet hh w).fst = periodizeLp hh w.fst := rfl

@[simp] theorem periodizeSobolevJet_snd (w : SobolevJet) :
    (periodizeSobolevJet hh w).snd = periodizeLp hh w.snd := rfl

theorem norm_periodizeSobolevJet_le (w : SobolevJet) : ‖periodizeSobolevJet hh w‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    periodizeSobolevJet_fst, periodizeSobolevJet_snd]
  exact add_le_add
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_periodizeLp_apply_le hh _))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_periodizeLp_apply_le hh _))

set_option maxHeartbeats 600000 in
private theorem norm_periodizeSobolevJet_testJet (u : zeroTraceTestFields (cutTube h)) :
    ‖periodizeSobolevJet hh (testJetLinear (cutTube h) u)‖ = ‖testJetLinear (cutTube h) u‖ := by
  have hS : Function.support (u : Cartesian → Cartesian) ⊆ fundamentalTube h :=
    (subset_tsupport _).trans (u.property.2.2.trans (cutTube_subset_fundamentalTube h))
  have hDS : Function.support (gradientEntries u) ⊆ fundamentalTube h :=
    (subset_tsupport _).trans ((tsupport_gradientEntries_subset _).trans
      (u.property.2.2.trans (cutTube_subset_fundamentalTube h)))
  have hJ : testJetLinear (cutTube h) u = testJet u u.property.1 u.property.2.1 := rfl
  have hF := norm_periodizeLp_toLp_of_support_subset hh
    (memLp_testField u.property.1 u.property.2.1) hS
  have hD := norm_periodizeLp_toLp_of_support_subset hh
    (memLp_testGradient u.property.1 u.property.2.1) hDS
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [hJ, WithLp.prod_norm_sq_eq_of_L2, periodizeSobolevJet_fst,
    periodizeSobolevJet_snd, testJet_fst, testJet_snd, hF, hD]

/-- The closed periodic graph generated by the periodized cut test fields. -/
def periodicZeroTraceGraph (hh : Continuous h) : Submodule ℝ (PeriodicSobolevJet h) :=
  (LinearMap.range ((periodizeSobolevJet hh).toLinearMap.comp
    (testJetLinear (cutTube h)))).topologicalClosure

theorem isClosed_periodicZeroTraceGraph :
    IsClosed (periodicZeroTraceGraph hh : Set (PeriodicSobolevJet h)) :=
  (LinearMap.range ((periodizeSobolevJet hh).toLinearMap.comp
    (testJetLinear (cutTube h)))).isClosed_topologicalClosure

/-- Every zero-trace Sobolev jet on the cut tube has a periodic jet. -/
def periodizeZeroTraceGraph :
    zeroTraceGraph (cutTube h) →L[ℝ] periodicZeroTraceGraph hh :=
  ((periodizeSobolevJet hh).comp (zeroTraceGraph (cutTube h)).subtypeL).codRestrict
    (periodicZeroTraceGraph hh) (fun w ↦ by
      change (w : SobolevJet) ∈ (periodizeSobolevJet hh) ⁻¹'
        (periodicZeroTraceGraph hh : Set (PeriodicSobolevJet h))
      refine closure_minimal ?_ ((isClosed_periodicZeroTraceGraph hh).preimage
        (periodizeSobolevJet hh).continuous) w.property
      rintro _ ⟨u, rfl⟩
      exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u))

@[simp] theorem periodizeZeroTraceGraph_coe (w : zeroTraceGraph (cutTube h)) :
    (periodizeZeroTraceGraph hh w : PeriodicSobolevJet h) = periodizeSobolevJet hh w := rfl

theorem norm_periodizeZeroTraceGraph (w : zeroTraceGraph (cutTube h)) :
    ‖periodizeZeroTraceGraph hh w‖ = ‖w‖ := by
  change ‖periodizeSobolevJet hh (w : SobolevJet)‖ = ‖(w : SobolevJet)‖
  refine closure_minimal ?_ (isClosed_eq (periodizeSobolevJet hh).continuous.norm
    continuous_norm) w.property
  rintro _ ⟨u, rfl⟩
  exact norm_periodizeSobolevJet_testJet hh u

/-- Across the cuts, classical test jets retain their differentiated
periodic lift as the distributional derivative. -/
theorem periodize_testField_weakDerivative (u : zeroTraceTestFields (cutTube h)) :
    Lemma03LocalMollify.WeakDerivative volume (liftedTube h)
      (liftField L (periodize (u : Cartesian → Cartesian)))
      (liftField L (periodize (fderiv ℝ (u : Cartesian → Cartesian)))) := by
  have hSlab := u.property.2.2.trans (inter_subset_right (s := liftedTube h))
  rw [← fderiv_liftField_periodize u.property.1 u.property.2.1 hSlab]
  exact weakDerivative_liftField_periodize u.property.1 u.property.2.1 hSlab h

theorem periodize_testJet_fst_coeFn (u : zeroTraceTestFields (cutTube h)) :
    ⇑((periodizeSobolevJet hh (testJetLinear (cutTube h) u)).fst) =ᵐ[volume.restrict (tube h)]
      periodize (u : Cartesian → Cartesian) :=
  periodizeLp_toLp_coeFn hh (memLp_testField u.property.1 u.property.2.1)
    u.property.1.continuous.measurable

theorem periodize_testJet_snd_coeFn (u : zeroTraceTestFields (cutTube h)) :
    ⇑((periodizeSobolevJet hh (testJetLinear (cutTube h) u)).snd) =ᵐ[volume.restrict (tube h)]
      periodize (gradientEntries u) :=
  periodizeLp_toLp_coeFn hh (memLp_testGradient u.property.1 u.property.2.1)
    (continuous_gradientEntries u.property.1).measurable

end Graph

private def gradientColumn (j : Fin 3) : FrobeniusGradient →L[ℝ] Cartesian :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (i, j))

/-- The linear operator with the given Cartesian matrix entries. -/
def gradientOperator : FrobeniusGradient →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  ∑ j : Fin 3, ((ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
    (EuclideanSpace.proj j)).comp (gradientColumn j))

@[simp] theorem gradientOperator_gradientEntries (u : Cartesian → Cartesian) (x : Cartesian) :
    gradientOperator (gradientEntries u x) = fderiv ℝ u x := by
  have hColumn (j : Fin 3) :
      gradientColumn j (gradientEntries u x) = fderiv ℝ u x (EuclideanSpace.single j 1) := by
    ext i
    rfl
  ext v : 1
  calc
    _ = ∑ j : Fin 3, v j • fderiv ℝ u x (EuclideanSpace.single j 1) := by
      simp [gradientOperator, hColumn]
    _ = fderiv ℝ u x (∑ j : Fin 3, v j • EuclideanSpace.single j 1) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by
      congr 1
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

section WeakDerivative

open Lemma03EndExtension
open Lemma03LocalMollify (WeakDerivative)

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hh : Continuous h)

private theorem measurePreserving_periodicProjection_shifted (hh : Continuous h) (n : ℤ) :
    MeasurePreserving (periodicProjection L) (volume.restrict (shiftedFundamentalTube h n))
      (volume.restrict (tube h)) := by
  have hPres := measurePreserving_periodicProjection_tube hh
  have hShift := measurePreserving_axialShift h n
  refine ⟨hPres.measurable, ?_⟩
  rw [← hShift.map_eq, Measure.map_map hPres.measurable hShift.measurable,
    show periodicProjection L ∘ axialShift (n • L) = periodicProjection L from
      funext (periodicProjection_axialShift L n), hPres.map_eq]

private theorem compact_subset_shiftedFundamentalTubes
    {K : Set Cartesian} (hK : IsCompact K) (hKU : K ⊆ liftedTube h) :
    ∃ T : Finset ℤ, K ⊆ ⋃ n : T, shiftedFundamentalTube h n := by
  have hAx : Continuous (fun x : Cartesian ↦ x 2 / L) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).div_const L
  obtain ⟨R, hR⟩ := (hK.image hAx).isBounded.exists_norm_le
  refine ⟨Finset.Icc ⌊-R⌋ ⌊R⌋, ?_⟩
  intro x hx
  have hL : 0 < L := Fact.out
  let n := toIcoDiv hL 0 (x 2)
  have hAxBound : |x 2 / L| ≤ R := by
    simpa only [Real.norm_eq_abs] using hR (x 2 / L) (mem_image_of_mem _ hx)
  have hAxBounds := abs_le.mp hAxBound
  have hn : n ∈ Finset.Icc ⌊-R⌋ ⌊R⌋ := by
    rw [show n = ⌊x 2 / L⌋ from by simp [n, toIcoDiv_eq_floor]]
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono hAxBounds.1, Int.floor_mono hAxBounds.2⟩
  refine mem_iUnion.mpr ⟨⟨n, hn⟩, (mem_shiftedFundamentalTube h n x).2 ⟨hKU hx, ?_⟩⟩
  have hCell : x 2 - n • L ∈ Ico 0 (0 + L) := (toIcoDiv_eq_iff hL).1 rfl
  exact ⟨by linarith [hCell.1], by linarith [hCell.2]⟩

/-- The quotient of a compact portion of the covering space has measure
bounded by finitely many copies of the single-period liquid measure. -/
theorem map_restrict_le_periodicVolume {K : Set Cartesian}
    (hh : Continuous h) (hK : IsCompact K) (hKU : K ⊆ liftedTube h) :
    ∃ N : ℕ, ((volume : Measure Cartesian).restrict K).map (periodicProjection L) ≤
      (N : ℝ≥0∞) • volume.restrict (tube h) := by
  obtain ⟨T, hCover⟩ := compact_subset_shiftedFundamentalTubes hK hKU
  have hμ : (volume : Measure Cartesian).restrict K ≤
      Measure.sum (fun n : T ↦ volume.restrict (shiftedFundamentalTube h n)) :=
    (Measure.restrict_mono_set volume hCover).trans Measure.restrict_iUnion_le
  have hProjection := (continuous_periodicProjection L).measurable
  refine ⟨Fintype.card T, (Measure.map_mono hμ hProjection).trans_eq ?_⟩
  rw [Measure.map_sum hProjection.aemeasurable]
  simp_rw [fun n : T ↦ (measurePreserving_periodicProjection_shifted hh n).map_eq,
    Measure.sum_fintype, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [Finset.card_univ]

private def liftLpSubset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} {N : ℕ}
    (hμ : ((volume : Measure Cartesian).restrict K).map (periodicProjection L) ≤
      (N : ℝ≥0∞) • volume.restrict (tube h)) :
    Lp F 2 (volume.restrict (tube h)) →L[ℝ] Lp F 2 (volume.restrict K) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (periodicProjection L)
    ⟨(continuous_periodicProjection L).measurable, rfl⟩).toContinuousLinearMap.comp
      (Lp.LpToLpOfMeasureLeSMul (by simp) hμ)

private theorem liftLpSubset_coeFn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} {N : ℕ}
    (hμ : ((volume : Measure Cartesian).restrict K).map (periodicProjection L) ≤
      (N : ℝ≥0∞) • volume.restrict (tube h)) (u : Lp F 2 (volume.restrict (tube h))) :
    ⇑(liftLpSubset hμ u) =ᵐ[volume.restrict K] liftField L u := by
  let hP : MeasurePreserving (periodicProjection L) (volume.restrict K)
      ((volume.restrict K).map (periodicProjection L)) :=
    ⟨(continuous_periodicProjection L).measurable, rfl⟩
  let U : Lp F 2 ((volume.restrict K).map (periodicProjection L)) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hμ u
  exact (Lp.coeFn_compMeasurePreserving U hP).trans (hP.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hμ u))

private theorem weakDerivative_congr_ae {K : Set Cartesian} {u v : Cartesian → Cartesian}
    {D E : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : u =ᵐ[volume.restrict K] v) (hD : D =ᵐ[volume.restrict K] E)
    (hWeak : WeakDerivative volume K u D) : WeakDerivative volume K v E := by
  intro e ψ hψ hψK hSupp
  have hLeft : (fun x ↦ fderiv ℝ ψ x e • u x) =ᵐ[volume.restrict K]
      (fun x ↦ fderiv ℝ ψ x e • v x) :=
    hu.mono (fun x hx ↦ congrArg (fun y ↦ fderiv ℝ ψ x e • y) hx)
  have hRight : (fun x ↦ ψ x • D x e) =ᵐ[volume.restrict K]
      (fun x ↦ ψ x • E x e) :=
    hD.mono (fun x hx ↦ congrArg (fun A : Cartesian →L[ℝ] Cartesian ↦ ψ x • A e) hx)
  exact (integral_congr_ae hLeft).symm.trans
    ((hWeak e ψ hψ hψK hSupp).trans (congrArg Neg.neg (integral_congr_ae hRight)))

private theorem tendsto_eLpNorm_coeFn_sub {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Cartesian} {u : ℕ → Lp F 2 μ} {v : Lp F 2 μ}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n ↦ eLpNorm ((u n : Cartesian → F) - (v : Cartesian → F)) 2 μ) atTop (𝓝 0) := by
  have hNorm := (h.sub (tendsto_const_nhds (x := v))).enorm
  rw [sub_self, enorm_zero] at hNorm
  convert hNorm using 1
  funext n
  rw [Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub (u n) v)]

set_option maxHeartbeats 600000 in
/-- The periodized limit has a distributional derivative on the whole
covering tube. A compact test meets finitely many axial cells, and the
single-period strong (L^2) convergence passes to that compact set. -/
theorem periodicZeroTraceGraph_weakDerivative (w : periodicZeroTraceGraph hh) :
    WeakDerivative volume (liftedTube h)
      (liftField L (w : PeriodicSobolevJet h).fst)
      (fun x ↦ gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x)) := by
  intro e ψ hψ hψK hψU
  let K := tsupport ψ
  obtain ⟨N, hμ⟩ := map_restrict_le_periodicVolume hh hψK hψU
  let T := (periodizeSobolevJet hh).toLinearMap.comp (testJetLinear (cutTube h))
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp
    (show (w : PeriodicSobolevJet h) ∈ closure (LinearMap.range T : Set _) from w.property)
  choose u hu using (fun n ↦ show ∃ a, T a = v n from hv n)
  let V : PeriodicSobolevJet h →L[ℝ] Lp Cartesian 2 (volume.restrict K) :=
    (liftLpSubset hμ).comp (WithLp.fstL 2 ℝ _ _)
  let D : PeriodicSobolevJet h →L[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict K) :=
    ((gradientOperator.compLpL 2 (volume.restrict K)).comp (liftLpSubset hμ)).comp
      (WithLp.sndL 2 ℝ _ _)
  have hV (a : PeriodicSobolevJet h) :
      ⇑(V a) =ᵐ[volume.restrict K] liftField L a.fst := liftLpSubset_coeFn hμ a.fst
  have hD (a : PeriodicSobolevJet h) :
      ⇑(D a) =ᵐ[volume.restrict K] fun x ↦ gradientOperator (liftField L a.snd x) :=
    (gradientOperator.coeFn_compLpL (liftLpSubset hμ a.snd)).trans
      ((liftLpSubset_coeFn hμ a.snd).fun_comp gradientOperator)
  let hp : Measure.QuasiMeasurePreserving (periodicProjection L) (volume.restrict K)
      (volume.restrict (tube h)) :=
    ⟨(continuous_periodicProjection L).measurable, Measure.absolutelyContinuous_of_le_smul hμ⟩
  have hWeak (n : ℕ) : WeakDerivative volume K (V (v n)) (D (v n)) := by
    rw [← hu n]
    have hV₀ : ⇑(V (T (u n))) =ᵐ[volume.restrict K]
        liftField L (periodize (u n : Cartesian → Cartesian)) :=
      (hV _).trans (hp.ae_eq_comp (periodize_testJet_fst_coeFn hh (u n)))
    have hD₀ : ⇑(D (T (u n))) =ᵐ[volume.restrict K]
        liftField L (periodize (fderiv ℝ (u n : Cartesian → Cartesian))) := by
      refine (hD _).trans (((hp.ae_eq_comp (periodize_testJet_snd_coeFn hh (u n))).fun_comp
        gradientOperator).trans ?_)
      exact ae_of_all _ fun x ↦ gradientOperator_gradientEntries _ _
    exact weakDerivative_congr_ae hV₀.symm hD₀.symm
      (weakDerivative_restrict hψU (periodize_testField_weakDerivative (u n)))
  have hVl := tendsto_eLpNorm_coeFn_sub ((V.continuous.tendsto _).comp hvl)
  have hDl := tendsto_eLpNorm_coeFn_sub ((D.continuous.tendsto _).comp hvl)
  have hStrong := Lemma03WeakClosure.weakDerivative_of_tendsto_L2
    (Lp.memLp (V w)) (Lp.memLp (D w)) (fun n ↦ Lp.memLp (V (v n)))
    (fun n ↦ Lp.memLp (D (v n))) hWeak hVl hDl
  have hLimit := weakDerivative_congr_ae (hV w) (hD w) hStrong
  have hTest := hLimit e ψ hψ hψK (subset_rfl : tsupport ψ ⊆ K)
  let f := liftField L (w : PeriodicSobolevJet h).fst
  let G := fun x ↦ gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x)
  have hValue (x : Cartesian) (hx : x ∉ K) : fderiv ℝ ψ x e • f x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  have hDerivative (x : Cartesian) (hx : x ∉ K) : ψ x • G x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hValue,
    setIntegral_eq_integral_of_forall_compl_eq_zero hDerivative] at hTest
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hValue x (fun hxK ↦ hx (hψU hxK))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hDerivative x (fun hxK ↦ hx (hψU hxK)))]

end WeakDerivative

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
