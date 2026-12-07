import DropFormation.Manuscript.AppA.Lemma03EndExtension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Periodization of a cut-tube field in Lemma A.1.
The half-open representative defines the field on the quotient.
Zero end collars give smoothness of its Euclidean lift across the cuts.
The volume measure on the quotient is the pushforward of one axial period.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma01Periodization

open Lemma03EndExtension (axialShift axialShift_apply liftField_axialShift)

noncomputable section

private def axialTransverse : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_axialTransverse : MeasurePreserving axialTransverse := by
  have hProd :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hProd.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axialTransverse_fst (x : Cartesian) : (axialTransverse x).1 = x 2 := rfl

private theorem axialTransverse_snd (x : Cartesian) :
    (axialTransverse x).2 = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

/-- Periodize a Euclidean field using the representative in the half-open cell. -/
def periodize {L : ℝ} [Fact (0 < L)] {F : Type*} (u : Cartesian → F) :
    PeriodicSpace L → F :=
  fun y ↦ u (axialTransverse.symm ((AddCircle.equivIco L 0 y.2 : ℝ), y.1))

theorem liftField_periodize_of_mem {L : ℝ} [Fact (0 < L)] {F : Type*} (u : Cartesian → F)
    {x : Cartesian} (hx : x 2 ∈ Ico 0 L) :
    liftField L (periodize u) x = u x := by
  change u (axialTransverse.symm
    ((AddCircle.equivIco L 0 ((x 2 : ℝ) : AddCircle L) : ℝ),
      WithLp.toLp 2 ![x 0, x 1])) = u x
  have hRep := AddCircle.equivIco_coe_of_mem (p := L) (a := 0) (y := x 2)
    (by simpa only [zero_add] using hx)
  rw [hRep, ← axialTransverse_snd, ← axialTransverse_fst x]
  exact congrArg u (axialTransverse.symm_apply_apply x)

theorem measurable_periodize {L : ℝ} [Fact (0 < L)] {F : Type*} [MeasurableSpace F]
    {u : Cartesian → F} (hu : Measurable u) : Measurable (periodize (L := L) u) := by
  have hz : Measurable (fun y : PeriodicSpace L ↦ (AddCircle.equivIco L 0 y.2 : ℝ)) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L 0).measurable.comp measurable_snd)
  exact hu.comp (axialTransverse.symm.measurable.comp (hz.prodMk measurable_fst))

private theorem continuous_axial : Continuous (fun x : Cartesian ↦ x 2) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2

private theorem liftField_periodize_germ_interior {L : ℝ} [Fact (0 < L)] {F : Type*}
    (u : Cartesian → F) {x : Cartesian} (hx : x 2 ∈ Ioo 0 L) :
    liftField L (periodize u) =ᶠ[𝓝 x] u := by
  filter_upwards [(isOpen_Ioo.preimage continuous_axial).mem_nhds hx] with y hy
  exact liftField_periodize_of_mem u (Ioo_subset_Ico_self hy)

private theorem liftField_periodize_germ_cut {L : ℝ} [Fact (0 < L)] {F : Type*} [Zero F]
    (u : Cartesian → F) {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (hZero : ∀ x : Cartesian, x 2 ≤ δ ∨ L - δ ≤ x 2 → u x = 0)
    {x : Cartesian} (hx : x 2 = 0) :
    liftField L (periodize u) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hx' : x 2 ∈ Ioo (-δ) δ := by rw [hx]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩
  filter_upwards [(isOpen_Ioo.preimage continuous_axial).mem_nhds hx'] with y hy
  change y 2 ∈ Ioo (-δ) δ at hy
  by_cases hy₀ : 0 ≤ y 2
  · rw [liftField_periodize_of_mem u ⟨hy₀, hy.2.trans hδL⟩]
    exact hZero y (Or.inl hy.2.le)
  · let z := axialShift L y
    have hz : z 2 = y 2 + L := by simp [z, axialShift_apply]
    have hCell : z 2 ∈ Ico 0 L := by
      rw [hz]
      exact ⟨by linarith [hy.1], by linarith [lt_of_not_ge hy₀]⟩
    have hPeriod : liftField L (periodize u) z = liftField L (periodize u) y := by
      simpa only [z, one_zsmul] using liftField_axialShift (periodize (L := L) u) (1 : ℤ) y
    rw [← hPeriod, liftField_periodize_of_mem u hCell]
    exact hZero z (Or.inr (by rw [hz]; linarith [hy.1]))

/-- The lift of a cut field with zero collars has the original regularity
also at the translated cuts. -/
theorem contDiff_liftField_periodize {L : ℝ} [Fact (0 < L)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    {u : Cartesian → F} (hu : ContDiff ℝ n u) {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (hZero : ∀ x : Cartesian, x 2 ≤ δ ∨ L - δ ≤ x 2 → u x = 0) :
    ContDiff ℝ n (liftField L (periodize u)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hL : 0 < L := Fact.out
  let k := toIcoDiv hL 0 (x 2)
  let y := axialShift (-(k • L)) x
  have hy : y 2 = toIcoMod hL 0 (x 2) := by
    simp only [y, axialShift_apply]
    exact self_sub_toIcoDiv_zsmul hL 0 (x 2)
  have hyCell : y 2 ∈ Ico 0 L := by
    rw [hy]
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (x 2)
  have hAtY : ContDiffAt ℝ n (liftField L (periodize u)) y := by
    rcases eq_or_lt_of_le hyCell.1 with he | hlt
    · exact contDiffAt_const.congr_of_eventuallyEq
        (liftField_periodize_germ_cut u hδ hδL hZero he.symm)
    · exact hu.contDiffAt.congr_of_eventuallyEq
        (liftField_periodize_germ_interior u ⟨hlt, hyCell.2⟩)
  have hShift : ContDiff ℝ n (axialShift (-(k • L))) := contDiff_id.add contDiff_const
  apply (hAtY.comp x hShift.contDiffAt).congr_of_eventuallyEq
  exact Eventually.of_forall fun z ↦ by
    simpa only [Function.comp_apply, neg_zsmul] using
      (liftField_axialShift (periodize (L := L) u) (-k) z).symm

/-- Compact support in the open cut cell leaves collars where the field
vanishes. -/
theorem exists_zero_end_collars {L : ℝ} (hL : 0 < L)
    {F : Type*} [Zero F] {u : Cartesian → F} (hK : HasCompactSupport u)
    (hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Ioo 0 L}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < L ∧
      ∀ x : Cartesian, x 2 ≤ δ ∨ L - δ ≤ x 2 → u x = 0 := by
  by_cases hne : (tsupport u).Nonempty
  · have hc : IsCompact (tsupport u) := hK
    obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hne continuous_axial.continuousOn
    obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hne continuous_axial.continuousOn
    have ha' : a 2 ∈ Ioo 0 L := hSlab ha
    have hb' : b 2 ∈ Ioo 0 L := hSlab hb
    let δ := min (a 2 / 2) ((L - b 2) / 2)
    have hδa : δ ≤ a 2 / 2 := min_le_left _ _
    have hδb : δ ≤ (L - b 2) / 2 := min_le_right _ _
    refine ⟨δ, lt_min (by linarith [ha'.1]) (by linarith [hb'.2]),
      by linarith [hδa, ha'.2], ?_⟩
    intro x hx
    by_contra hn
    have hxs : x ∈ tsupport u := subset_tsupport u hn
    rcases hx with hx | hx
    · exact (not_lt_of_ge (show a 2 ≤ x 2 from hmin hxs))
        (by linarith [ha'.1, hδa])
    · exact (not_lt_of_ge (show x 2 ≤ b 2 from hmax hxs))
        (by linarith [hb'.2, hδb])
  · refine ⟨L / 2, by linarith, by linarith, ?_⟩
    intro x _
    by_contra hn
    exact hne ⟨x, subset_tsupport u hn⟩

/-- A compactly supported cut field can be periodized with no loss of
regularity in its Euclidean lift. -/
theorem contDiff_liftField_periodize_of_hasCompactSupport {L : ℝ} [Fact (0 < L)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    {u : Cartesian → F} (hu : ContDiff ℝ n u) (hK : HasCompactSupport u)
    (hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Ioo 0 L}) :
    ContDiff ℝ n (liftField L (periodize u)) := by
  obtain ⟨δ, hδ, hδL, hZero⟩ := exists_zero_end_collars (Fact.out : 0 < L) hK hSlab
  exact contDiff_liftField_periodize hu hδ hδL hZero

/-- The differentiated lift equals the differentiated cut field throughout
the original half-open cell, including where the lift crosses the lower cut. -/
theorem fderiv_liftField_periodize_of_mem {L : ℝ} [Fact (0 < L)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Cartesian → F} {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (hZero : ∀ x : Cartesian, x 2 ≤ δ ∨ L - δ ≤ x 2 → u x = 0)
    {x : Cartesian} (hx : x 2 ∈ Ico 0 L) :
    fderiv ℝ (liftField L (periodize u)) x = fderiv ℝ u x := by
  rcases eq_or_lt_of_le hx.1 with he | hlt
  · have hU : u =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hx' : x 2 ∈ Iio δ := by rw [← he]; exact hδ
      filter_upwards [(isOpen_Iio.preimage continuous_axial).mem_nhds hx'] with y hy
      exact hZero y (Or.inl hy.le)
    exact ((liftField_periodize_germ_cut u hδ hδL hZero he.symm).trans hU.symm).fderiv_eq
  · exact (liftField_periodize_germ_interior u ⟨hlt, hx.2⟩).fderiv_eq

private theorem fderiv_liftField_axialShift {L : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : PeriodicSpace L → F)
    (hv : Differentiable ℝ (liftField L v)) (k : ℤ) (x : Cartesian) :
    fderiv ℝ (liftField L v) (axialShift (k • L) x) = fderiv ℝ (liftField L v) x := by
  have hShift : HasFDerivAt (axialShift (k • L)) (ContinuousLinearMap.id ℝ Cartesian) x :=
    (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (k • L))
  have hComp := (hv (axialShift (k • L) x)).hasFDerivAt.comp x hShift
  have hPeriodic : liftField L v ∘ axialShift (k • L) = liftField L v :=
    funext (liftField_axialShift v k)
  rw [hPeriodic, ContinuousLinearMap.comp_id] at hComp
  exact hComp.fderiv.symm

/-- The derivative of the periodized Euclidean lift descends to the
periodization of the derivative of the cut field. -/
theorem fderiv_liftField_periodize {L : ℝ} [Fact (0 < L)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Cartesian → F} (hu : ContDiff ℝ 1 u) (hK : HasCompactSupport u)
    (hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Ioo 0 L}) :
    fderiv ℝ (liftField L (periodize u)) =
      liftField L (periodize (fderiv ℝ u)) := by
  obtain ⟨δ, hδ, hδL, hZero⟩ := exists_zero_end_collars (Fact.out : 0 < L) hK hSlab
  have hL : 0 < L := Fact.out
  let v := periodize (L := L) u
  have hv : Differentiable ℝ (liftField L v) :=
    (contDiff_liftField_periodize hu hδ hδL hZero).differentiable one_ne_zero
  funext x
  let k := toIcoDiv hL 0 (x 2)
  let y := axialShift ((-k) • L) x
  have hy : y 2 = toIcoMod hL 0 (x 2) := by
    simp only [y, axialShift_apply, neg_zsmul]
    exact self_sub_toIcoDiv_zsmul hL 0 (x 2)
  have hCell : y 2 ∈ Ico 0 L := by
    rw [hy]
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (x 2)
  calc
    _ = fderiv ℝ (liftField L v) y := (fderiv_liftField_axialShift v hv (-k) x).symm
    _ = fderiv ℝ u y := fderiv_liftField_periodize_of_mem hδ hδL hZero hCell
    _ = liftField L (periodize (fderiv ℝ u)) y :=
      (liftField_periodize_of_mem (fderiv ℝ u) hCell).symm
    _ = _ := liftField_axialShift (periodize (fderiv ℝ u)) (-k) x

/-- The differentiated periodized lift also satisfies the distributional
identity on the lifted tube, including tests across an axial cut. -/
theorem weakDerivative_liftField_periodize {L : ℝ} [Fact (0 < L)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] {u : Cartesian → F} (hu : ContDiff ℝ 1 u)
    (hK : HasCompactSupport u) (hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Ioo 0 L})
    (h : AddCircle L → ℝ) :
    Lemma03LocalMollify.WeakDerivative volume (liftedTube h)
      (liftField L (periodize u)) (fderiv ℝ (liftField L (periodize u))) := by
  let g := liftField L (periodize u)
  have hg : ContDiff ℝ 1 g := contDiff_liftField_periodize_of_hasCompactSupport hu hK hSlab
  intro e ψ hψ hψK hψV
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hDψ : Continuous (fun y ↦ fderiv ℝ ψ y e) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDg : Continuous (fun y ↦ fderiv ℝ g y e) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLeft : Integrable (fun y ↦ fderiv ℝ ψ y e • g y) :=
    (hDψ.smul hg.continuous).integrable_of_hasCompactSupport
      (hψK.fderiv_apply (𝕜 := ℝ) e).smul_right
  have hRight : Integrable (fun y ↦ ψ y • fderiv ℝ g y e) :=
    (hψ1.continuous.smul hDg).integrable_of_hasCompactSupport hψK.smul_right
  have hTest : Integrable (fun y ↦ ψ y • g y) :=
    (hψ1.continuous.smul hg.continuous).integrable_of_hasCompactSupport hψK.smul_right
  have hIBP := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hLeft hRight hTest
    (fun y _ ↦ hψ1.differentiable one_ne_zero y) (fun y _ ↦ hg.differentiable one_ne_zero y)
  have hLeftZ (y : Cartesian) (hy : y ∉ liftedTube h) : fderiv ℝ ψ y e • g y = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hs ↦ hy (hψV hs))]
    simp
  have hRightZ (y : Cartesian) (hy : y ∉ liftedTube h) : ψ y • fderiv ℝ g y e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hy (hψV hs)), zero_smul]
  change (∫ y in liftedTube h, fderiv ℝ ψ y e • g y) =
    -(∫ y in liftedTube h, ψ y • fderiv ℝ g y e)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hLeftZ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hRightZ, hIBP, neg_neg]

/-- One Cartesian axial cell pushes forward to the full periodic space. -/
theorem measurePreserving_periodicProjection_cell (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (periodicProjection L)
      (volume.restrict {x : Cartesian | x 2 ∈ Ico 0 L}) volume := by
  let s := Ico (0 : ℝ) L ×ˢ (univ : Set Transverse)
  have hSplit := measurePreserving_axialTransverse.restrict_preimage_emb
    axialTransverse.measurableEmbedding s
  change MeasurePreserving axialTransverse (volume.restrict (axialTransverse ⁻¹' s))
    (((volume : Measure ℝ).prod (volume : Measure Transverse)).restrict s) at hSplit
  have hPreimage : axialTransverse ⁻¹' s = {x : Cartesian | x 2 ∈ Ico 0 L} := by
    ext x
    simp [s, axialTransverse_fst]
  rw [hPreimage, show s = Ico (0 : ℝ) L ×ˢ (univ : Set Transverse) from rfl,
    ← Measure.prod_restrict, Measure.restrict_univ] at hSplit
  have hQ : MeasurePreserving (fun t : ℝ ↦ (t : AddCircle L))
      (volume.restrict (Ico 0 L)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk L 0
  have hMap : Prod.swap ∘ (Prod.map (fun t : ℝ ↦ (t : AddCircle L)) id) ∘ axialTransverse =
      periodicProjection L := by
    funext x
    exact Prod.ext (axialTransverse_snd x) (congrArg (fun t : ℝ ↦ (t : AddCircle L))
      (axialTransverse_fst x))
  rw [← hMap]
  have hSwap : MeasurePreserving (Prod.swap : AddCircle L × Transverse → PeriodicSpace L)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  exact hSwap.comp ((hQ.prod (MeasurePreserving.id volume)).comp hSplit)

/-- The same quotient measure identity for a liquid tube restricted to
one axial period. -/
theorem measurePreserving_periodicProjection_tube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) :
    MeasurePreserving (periodicProjection L) (volume.restrict (fundamentalTube h))
      (volume.restrict (tube h)) := by
  have hCell := measurePreserving_periodicProjection_cell L
  have hTube : MeasurableSet (tube h) := (isOpen_tube hh).measurableSet
  refine ⟨hCell.measurable, ?_⟩
  rw [fundamentalTube, liftedTube, ← Measure.restrict_restrict (hTube.preimage hCell.measurable),
    ← Measure.restrict_map hCell.measurable hTube, hCell.map_eq]

/-- Periodization preserves the integral on one liquid cell. -/
theorem integral_periodize_tube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : Continuous h) {u : Cartesian → ℝ} (hu : Measurable u) :
    (∫ y in tube h, periodize u y) = ∫ x in fundamentalTube h, u x := by
  have hPres := measurePreserving_periodicProjection_tube hh
  calc
    _ = ∫ x in fundamentalTube h, liftField L (periodize u) x := by
      rw [← hPres.map_eq]
      exact integral_map hPres.measurable.aemeasurable (measurable_periodize hu).aestronglyMeasurable
    _ = _ := setIntegral_congr_fun (measurableSet_fundamentalTube hh)
      (fun x hx ↦ liftField_periodize_of_mem u hx.2)

/-- The periodization keeps the same Lebesgue norm as the cut field for
every exponent, with the unnormalized volume of one period. -/
theorem memLp_periodize_tube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : Continuous h) {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {u : Cartesian → F}
    (hu : Measurable u) {p : ℝ≥0∞} (huLp : MemLp u p (volume.restrict (fundamentalTube h))) :
    MemLp (periodize u) p (volume.restrict (tube h)) ∧
      eLpNorm (periodize u) p (volume.restrict (tube h)) =
        eLpNorm u p (volume.restrict (fundamentalTube h)) := by
  have hPres := measurePreserving_periodicProjection_tube hh
  have hAt : liftField L (periodize u) =ᵐ[volume.restrict (fundamentalTube h)] u := by
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hh)] with x hx
    exact liftField_periodize_of_mem u hx.2
  have hMeas : AEStronglyMeasurable (periodize (L := L) u) (volume.restrict (tube h)) :=
    (measurable_periodize hu).aestronglyMeasurable
  constructor
  · rw [← hPres.map_eq] at hMeas ⊢
    exact (memLp_map_measure_iff hMeas hPres.measurable.aemeasurable).2
      ((memLp_congr_ae hAt).2 huLp)
  · rw [← eLpNorm_comp_measurePreserving hMeas hPres]
    exact eLpNorm_congr_ae hAt

end

end DropFormation.Manuscript.AppA.Lemma01Periodization
