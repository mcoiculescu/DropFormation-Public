import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
Continuation across the axial cuts of a periodic tube in Lemma A.3. A weak
derivative on the periodic tube is tested on its Euclidean lift, including tests
that cross a cut. Values and gradients defined on the spatial quotient have
equal `L²` norms on translated fundamental tubes. An open strip containing both
cuts has squared `L²` norm bounded by the contribution of three periods.
-/

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace DropFormation.Manuscript.AppA.Lemma03EndExtension

open Lemma03LocalMollify

/-- A weak derivative restricts to a subdomain. The compactly supported test
function and its differential both vanish off the smaller domain. -/
theorem weakDerivative_restrict {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure G} {V Ω : Set G} {u : G → F} {D : G → G →L[ℝ] F}
    (hV : V ⊆ Ω) (h : WeakDerivative μ Ω u D) : WeakDerivative μ V u D := by
  intro e ψ hψ hψc hψV
  have hval (x : G) (hx : x ∉ V) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hψV hs))]
    simp
  have hder (x : G) (hx : x ∉ V) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψV hs)), zero_smul]
  have htest := h e ψ hψ hψc (hψV.trans hV)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hval,
    setIntegral_eq_integral_of_forall_compl_eq_zero hder]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hval x (fun hx' => hx (hV hx'))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hder x (fun hx' => hx (hV hx')))]
    at htest

/-- Axial translation on the Euclidean covering space. -/
noncomputable def axialShift (a : ℝ) (x : Cartesian) : Cartesian := x + EuclideanSpace.single 2 a

theorem axialShift_apply (a : ℝ) (x : Cartesian) (i : Fin 3) :
    axialShift a x i = x i + if i = 2 then a else 0 := by
  simp only [axialShift, PiLp.add_apply, PiLp.single_apply]

private theorem axialShift_axial (a : ℝ) (x : Cartesian) : axialShift a x 2 = x 2 + a := by
  simp [axialShift_apply]

private theorem axialShift_neg (a : ℝ) (x : Cartesian) :
    axialShift a (axialShift (-a) x) = x := by
  ext i
  by_cases hi : i = (2 : Fin 3) <;> simp [axialShift_apply, hi, add_assoc]

theorem periodicProjection_axialShift (L : ℝ) (n : ℤ) (x : Cartesian) :
    periodicProjection L (axialShift (n • L) x) = periodicProjection L x := by
  have h0 : axialShift (n • L) x 0 = x 0 := by simp [axialShift_apply]
  have h1 : axialShift (n • L) x 1 = x 1 := by simp [axialShift_apply]
  simp only [periodicProjection, h0, h1, axialShift_axial, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, zsmul_zero, add_zero]

theorem mem_liftedTube_axialShift {L : ℝ} (h : AddCircle L → ℝ) (n : ℤ) (x : Cartesian) :
    axialShift (n • L) x ∈ liftedTube h ↔ x ∈ liftedTube h := by
  simp only [liftedTube, mem_preimage, periodicProjection_axialShift]

theorem liftField_axialShift {L : ℝ} {F : Type*} (u : PeriodicSpace L → F)
    (n : ℤ) (x : Cartesian) : liftField L u (axialShift (n • L) x) = liftField L u x := by
  simp only [liftField, comp_apply, periodicProjection_axialShift]

/-- The half-open fundamental tube translated by an integer number of periods. -/
def shiftedFundamentalTube {L : ℝ} (h : AddCircle L → ℝ) (n : ℤ) : Set Cartesian :=
  axialShift (n • L) '' fundamentalTube h

theorem mem_shiftedFundamentalTube {L : ℝ} (h : AddCircle L → ℝ) (n : ℤ) (x : Cartesian) :
    x ∈ shiftedFundamentalTube h n ↔ x ∈ liftedTube h ∧ x 2 ∈ Ico (n • L) (L + n • L) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(mem_liftedTube_axialShift h n y).2 hy.1, ?_⟩
    have hyz : y 2 ∈ Ico 0 L := hy.2
    simp only [axialShift_axial, mem_Ico]
    exact ⟨by linarith [hyz.1], by linarith [hyz.2]⟩
  · rintro ⟨hx, hxz⟩
    refine ⟨axialShift (-(n • L)) x, ⟨?_, ?_⟩, axialShift_neg _ _⟩
    · rw [← neg_zsmul]
      exact (mem_liftedTube_axialShift h (-n) x).2 hx
    · change axialShift (-(n • L)) x 2 ∈ Ico 0 L
      simp only [axialShift_axial, mem_Ico] at hxz ⊢
      exact ⟨by linarith [hxz.1], by linarith [hxz.2]⟩

private theorem axialShift_measurableEmbedding (a : ℝ) : MeasurableEmbedding (axialShift a) :=
  (Homeomorph.addRight (EuclideanSpace.single (2 : Fin 3) a)).measurableEmbedding

theorem measurePreserving_axialShift {L : ℝ} (h : AddCircle L → ℝ) (n : ℤ) :
    MeasurePreserving (axialShift (n • L)) (volume.restrict (fundamentalTube h))
      (volume.restrict (shiftedFundamentalTube h n)) :=
  (measurePreserving_add_right volume
    (EuclideanSpace.single (2 : Fin 3) (n • L))).restrict_image_emb (axialShift_measurableEmbedding _) _

variable {F : Type*} [NormedAddCommGroup F]

theorem memLp_shiftedFundamentalTube {L : ℝ} {h : AddCircle L → ℝ} {u : PeriodicSpace L → F}
    {p : ℝ≥0∞} (hu : MemLp (liftField L u) p (volume.restrict (fundamentalTube h))) (n : ℤ) :
    MemLp (liftField L u) p (volume.restrict (shiftedFundamentalTube h n)) := by
  rw [← (measurePreserving_axialShift h n).map_eq,
    (axialShift_measurableEmbedding _).memLp_map_measure_iff]
  simpa only [comp_def, liftField_axialShift] using hu

theorem eLpNorm_shiftedFundamentalTube {L : ℝ} {h : AddCircle L → ℝ} {u : PeriodicSpace L → F}
    {p : ℝ≥0∞} (hu : MemLp (liftField L u) p (volume.restrict (fundamentalTube h))) (n : ℤ) :
    eLpNorm (liftField L u) p (volume.restrict (shiftedFundamentalTube h n)) =
      eLpNorm (liftField L u) p (volume.restrict (fundamentalTube h)) := by
  rw [← eLpNorm_comp_measurePreserving (memLp_shiftedFundamentalTube hu n).aestronglyMeasurable
      (measurePreserving_axialShift h n)]
  simp only [comp_def, liftField_axialShift]

/-- An open piece of the lifted tube containing both cuts of the fundamental period. -/
def endExtendedTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  liftedTube h ∩ {x | x 2 ∈ Ioo (-L) (2 * L)}

theorem isOpen_endExtendedTube {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsOpen (endExtendedTube h) :=
  (isOpen_liftedTube hh).inter (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))

theorem fundamentalTube_subset_endExtendedTube {L : ℝ} (hL : 0 < L) (h : AddCircle L → ℝ) :
    fundamentalTube h ⊆ endExtendedTube h := by
  rintro x ⟨hx, hz⟩
  change x 2 ∈ Ico 0 L at hz
  exact ⟨hx, show x 2 ∈ Ioo (-L) (2 * L) from ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

private theorem endExtendedTube_subset_three {L : ℝ} (h : AddCircle L → ℝ) :
    endExtendedTube h ⊆ shiftedFundamentalTube h (-1) ∪ shiftedFundamentalTube h 0 ∪
      shiftedFundamentalTube h 1 := by
  rintro x ⟨hx, hz⟩
  change x 2 ∈ Ioo (-L) (2 * L) at hz
  by_cases hneg : x 2 < 0
  · refine Or.inl (Or.inl ((mem_shiftedFundamentalTube h (-1) x).2 ⟨hx, ?_⟩))
    simpa only [neg_one_zsmul, add_neg_cancel] using (show x 2 ∈ Ico (-L) 0 from ⟨hz.1.le, hneg⟩)
  · by_cases hmid : x 2 < L
    · refine Or.inl (Or.inr ((mem_shiftedFundamentalTube h 0 x).2 ⟨hx, ?_⟩))
      simpa only [zero_zsmul, add_zero] using (show x 2 ∈ Ico 0 L from ⟨le_of_not_gt hneg, hmid⟩)
    · refine Or.inr ((mem_shiftedFundamentalTube h 1 x).2 ⟨hx, ?_⟩)
      simpa only [one_zsmul, two_mul] using (show x 2 ∈ Ico L (2 * L) from ⟨le_of_not_gt hmid, hz.2⟩)

private theorem restrict_endExtendedTube_le {L : ℝ} (h : AddCircle L → ℝ) :
    volume.restrict (endExtendedTube h) ≤ volume.restrict (shiftedFundamentalTube h (-1)) +
      volume.restrict (shiftedFundamentalTube h 0) + volume.restrict (shiftedFundamentalTube h 1) :=
  ((volume : Measure Cartesian).restrict_mono_set (endExtendedTube_subset_three h)).trans <|
    (Measure.restrict_union_le _ _).trans <| add_le_add (Measure.restrict_union_le _ _) le_rfl

private theorem eLpNorm_two_rpow (g : Cartesian → F) (μ : Measure Cartesian) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := g)
    (μ := μ) (by norm_num))

/-- The lift across the two ends has finite volume norm controlled by three
copies of the fundamental period. -/
theorem memLp_endExtendedTube {L : ℝ} {h : AddCircle L → ℝ}
    {u : PeriodicSpace L → F} (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h))) :
    MemLp (liftField L u) 2 (volume.restrict (endExtendedTube h)) ∧
      eLpNorm (liftField L u) 2 (volume.restrict (endExtendedTube h)) ^ (2 : ℝ) ≤
        3 * eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ^ (2 : ℝ) := by
  have hμ := restrict_endExtendedTube_le h
  have hmeas := (((memLp_shiftedFundamentalTube hu (-1)).1.add_measure
    (memLp_shiftedFundamentalTube hu 0).1).add_measure (memLp_shiftedFundamentalTube hu 1).1).mono_measure hμ
  have hbound : eLpNorm (liftField L u) 2 (volume.restrict (endExtendedTube h)) ^ (2 : ℝ) ≤
      3 * eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ^ (2 : ℝ) := by
    rw [eLpNorm_two_rpow]
    refine (lintegral_mono' hμ le_rfl).trans ?_
    simp only [lintegral_add_measure, ← eLpNorm_two_rpow, eLpNorm_shiftedFundamentalTube hu]
    rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  refine ⟨⟨hmeas, ?_⟩, hbound⟩
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).1
  rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hbound.trans_lt (ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu.2.ne))

/-- An intrinsically weak periodic pair restricts to the strip across the
seams, and both fields there have finite `L²` norm. -/
theorem periodicWeakPair_endExtension [NormedSpace ℝ F] {L : ℝ}
    {h : AddCircle L → ℝ} {u : PeriodicSpace L → F} {D : PeriodicSpace L → Cartesian →L[ℝ] F}
    (hWeak : WeakDerivative volume (liftedTube h) (liftField L u) (liftField L D))
    (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h)))
    (hD : MemLp (liftField L D) 2 (volume.restrict (fundamentalTube h))) :
    WeakDerivative volume (endExtendedTube h) (liftField L u) (liftField L D) ∧
      MemLp (liftField L u) 2 (volume.restrict (endExtendedTube h)) ∧
      MemLp (liftField L D) 2 (volume.restrict (endExtendedTube h)) :=
  ⟨weakDerivative_restrict inter_subset_left hWeak, (memLp_endExtendedTube hu).1,
    (memLp_endExtendedTube hD).1⟩

end DropFormation.Manuscript.AppA.Lemma03EndExtension
