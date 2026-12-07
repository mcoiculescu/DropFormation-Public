import DropFormation.Manuscript.AppF.Prop01InitialTensionOpen
import DropFormation.Manuscript.AppF.Prop01ModelChart
import DropFormation.Manuscript.AppF.Prop01ModelJetsOpen
import DropFormation.Manuscript.AppF.Prop01ModelTension

/-!
# The initial model in the open jet, tension, and stage set

The physical volume label of the Eulerian model equals its defining
label. Its Eulerian tension functional therefore equals the ratio of the
two analyzed label moments.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set MeasureTheory Similarity Prop01InitialTensionOpen
open DropFormation.Manuscript.S02.Prop01Labels (volumeLabel labelPeriod)
open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds two_lt_deltaZero selectedTension)

theorem initialLabelPeriod_modelGraph {L m δ : ℝ} (hL : 0 < L) (hm : 0 < m) (hδ : 2 < δ) :
    initialLabelPeriod (modelGraph hL hm δ hδ) = volumePeriod L (modelRadius m δ hδ) := by
  unfold initialLabelPeriod labelPeriod modelGraph
  rw [liftCircle_graph]
  exact integral_graphLift_period_sq hL _ (modelRadius_pos hm δ hδ)

theorem initialLabelIso_modelGraph {L m δ : ℝ} (hL : 0 < L) (hm : 0 < m) (hδ : 2 < δ)
    (z : ℝ) :
    initialLabelIso hL (modelGraph hL hm δ hδ) (modelGraph_pos hL hm δ hδ) z =
      volumePeriod L (modelRadius m δ hδ) *
        (axialCoordinate hL (modelRadius m δ hδ) (modelRadius_pos hm δ hδ)).symm z := by
  change volumeLabel (fun x _ => liftCircle L (modelGraph hL hm δ hδ) x) (fun _ _ => 0) 0 0 z 0 = _
  simp only [volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero, modelGraph,
    liftCircle_graph]
  exact integral_graphLift_sq hL _ (modelRadius_pos hm δ hδ) z

theorem initialLabelHeight_modelGraph {L m δ : ℝ} (hL : 0 < L) (hm : 0 < m) (hδ : 2 < δ) :
    initialLabelHeight (liftCircle L (modelGraph hL hm δ hδ))
      (initialLabelIso hL (modelGraph hL hm δ hδ) (modelGraph_pos hL hm δ hδ)).symm =
        labelLift (volumePeriod L (modelRadius m δ hδ)) m δ hδ := by
  let G := modelRadius m δ hδ
  let S := volumePeriod L G
  let r := modelGraph hL hm δ hδ
  let e := initialLabelIso hL r (modelGraph_pos hL hm δ hδ)
  let a := axialCoordinate hL G (modelRadius_pos hm δ hδ)
  have hLabel (z : ℝ) : e z = S * a.symm z := initialLabelIso_modelGraph hL hm hδ z
  funext s
  change initialLabelHeight (liftCircle L r) e.symm s = labelLift S m δ hδ s
  have hS := volumePeriod_pos hL G (modelRadius_pos hm δ hδ)
  have he (z : ℝ) : a.symm z = e z / S := by
    rw [hLabel, mul_div_cancel_left₀ _ hS.ne']
  simp only [initialLabelHeight, r, modelGraph, liftCircle_graph, graphLift, labelLift]
  change liftCircle 1 G (a.symm (e.symm s)) = liftCircle 1 G (s / S)
  rw [he, e.apply_symm_apply]

theorem minimumRadius_modelGraph {L m δ : ℝ} [Fact (0 < L)] (hL : 0 < L)
    (hm : 0 < m) (hδ : 2 < δ) : minimumRadius (modelGraph hL hm δ hδ) = m := by
  have hMin := isLeast_minimumRadius (modelGraph hL hm δ hδ).continuous
  apply hMin.unique
  constructor
  · exact ⟨(0 : AddCircle L), modelGraph_zero hL hm δ hδ⟩
  · rintro _ ⟨z, rfl⟩
    induction z using Quotient.inductionOn with
    | _ x =>
      change m ≤ liftCircle L (modelGraph hL hm δ hδ) x
      rw [modelGraph, liftCircle_graph, graphLift]
      exact le_modelRadius hm.le δ hδ _

/-- An axial crossing in the model collar has the exact unit-volume-label
offset specified in Proposition F.1. -/
theorem model_normalized_label_abs_at_level {L m δ c₀ z : ℝ} (hL : 0 < L)
    (hm : 0 < m) (hδ : 2 < δ)
    (hz : let G := modelRadius m δ hδ
      let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
      z ∈ Ioo (-b) b) (hLevel : liftCircle L (modelGraph hL hm δ hδ) z = c₀) :
    |initialLabelIso hL (modelGraph hL hm δ hδ) (modelGraph_pos hL hm δ hδ) z /
      initialLabelPeriod (modelGraph hL hm δ hδ)| = modelNeckRadius δ c₀ m := by
  let G := modelRadius m δ hδ
  let a := axialCoordinate hL G (modelRadius_pos hm δ hδ)
  let x := a.symm z
  have hS := volumePeriod_pos hL G (modelRadius_pos hm δ hδ)
  have hOdd : a (-(1 / 16 : ℝ)) = -a (1 / 16) :=
    axialCoordinate_neg hL G (modelRadius_pos hm δ hδ) (even_lift_modelRadius m δ hδ) _
  have hx : |x| < 1 / 16 := by
    change z ∈ Ioo (-a (1 / 16)) (a (1 / 16)) at hz
    exact abs_lt.mpr ⟨a.lt_symm_apply.mpr (hOdd.trans_lt hz.1), a.symm_apply_lt.mpr hz.2⟩
  have hx₈ : |x| ≤ 1 / 8 := hx.le.trans (by norm_num)
  have hH : m * profile δ hδ (x / m ^ δ) = c₀ := by
    have h := hLevel
    change liftCircle 1 (modelRadius m δ hδ) x = c₀ at h
    simpa only [lift_modelRadius_eq m δ hδ (hx₈.trans (by norm_num)),
      rawRadius_inner m δ hδ hx₈] using h
  have hRatio : profile δ hδ (x / m ^ δ) = c₀ / m :=
    (eq_div_iff hm.ne').mpr (by simpa only [mul_comm] using hH)
  have hmδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm _
  rw [initialLabelIso_modelGraph, initialLabelPeriod_modelGraph, mul_div_cancel_left₀ _ hS.ne',
    modelNeckRadius, modelEndpoint, ← hRatio, heightCoordinate_profile, abs_div, abs_of_pos hmδ,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hmδ.ne']

theorem eulerianTension_modelGraph {L m δ : ℝ} [Fact (0 < L)] (hL : 0 < L)
    (hm : 0 < m) (hδ : 2 < δ) :
    eulerianTension (modelGraph hL hm δ hδ) =
      Prop01ModelTension.initialTension (volumePeriod L (modelRadius m δ hδ)) m δ hδ := by
  let S := volumePeriod L (modelRadius m δ hδ)
  let r := modelGraph hL hm δ hδ
  have hS := volumePeriod_pos hL _ (modelRadius_pos hm δ hδ)
  have hM (k : ℕ) : axialInverseMoment r k = Prop01ModelTension.modelLabelMoment S m δ hδ (k + 2) := by
    rw [Prop01ModelTension.modelLabelMoment_eq_integral_Icc hS]
    have h := initialLabelMoment_eq_axial_on_period hL r (modelGraph_pos hL hm δ hδ) k (-(S / 2))
    rw [initialLabelPeriod_modelGraph, initialLabelHeight_modelGraph] at h
    change (∫ s in Icc (-(S / 2)) (-(S / 2) + S), (labelLift S m δ hδ s ^ (k + 2))⁻¹) = _ at h
    rw [show -(S / 2) + S = S / 2 by ring] at h
    exact h.symm
  unfold eulerianTension Prop01ModelTension.initialTension
  rw [minimumRadius_modelGraph hL hm hδ, hM 1, hM 2]

/-- A nonempty open Sobolev set with the exact initial strict jet, unforced
tension, and minimum-height margins. The model is a witness for each pair
of the two small parameters in the stated ranges. -/
theorem exists_open_initial_jets_tension_stage {L₁ s η stage : ℝ} (hL₁ : 0 < L₁)
    (hs : 23 / 2 < s) (hη : 0 < η) (hstage : 0 < stage) :
    ∃ B mStar : ℝ, 0 < B ∧ 0 < mStar ∧ ∀ (m ε : ℝ) (_hm : 0 < m) (_hmStar : m < mStar)
      (hε : 0 < ε) (_hε₁ : ε ≤ 1),
      let _ : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
      let U := strictInitialJetProfiles (L₁ / ε) s B ε (3 - deltaZero) (9 / 2) ∩
        {f | |eulerianTension f.continuousProfile - selectedTension| < η / 4 ∧
          minimumRadius f.continuousProfile < stage}
      IsOpen U ∧ U.Nonempty := by
  have hδ₃ : deltaZero < 3 := by linarith only [deltaZero_bounds.2]
  obtain ⟨B, hB, hJets⟩ := modelGraph_strict_initial_jets deltaZero two_lt_deltaZero hδ₃ hL₁
    (by norm_num : (9 / 2 : ℝ) ≤ 6)
  obtain ⟨r, hr, hTension⟩ := Prop01ModelTension.selected_initialTension_close hη
  refine ⟨B, min 1 (min stage r), hB, lt_min zero_lt_one (lt_min hstage hr), ?_⟩
  intro m ε hm hmStar hε hε₁
  let hL := div_pos hL₁ hε
  let _ : Fact (0 < L₁ / ε) := ⟨hL⟩
  have hJetOpen := isOpen_strict_initial_jet_profiles (L := L₁ / ε) hs B ε (3 - deltaZero)
    (9 / 2) (sub_nonneg.mpr hδ₃.le) (by norm_num)
  have hTensionOpen := isOpen_strict_initial_tension_and_stage (L := L₁ / ε)
    (by linarith : 1 / 2 < s) selectedTension η stage
  constructor
  · convert hJetOpen.inter hTensionOpen using 1
    ext f
    constructor
    · rintro ⟨hJet, hT⟩
      exact ⟨hJet, hJet.1, hT⟩
    · rintro ⟨hJet, _, hT⟩
      exact ⟨hJet, hT⟩
  · let f := modelSobolev (L := L₁ / ε) hm deltaZero two_lt_deltaZero s
    have hProfile : f.continuousProfile = modelGraph hL hm deltaZero two_lt_deltaZero :=
      continuousProfile_modelSobolev hm deltaZero two_lt_deltaZero (by linarith)
    refine ⟨f, ?_, ?_⟩
    · rw [strictInitialJetProfiles, Set.mem_ofPred_eq, hProfile]
      exact ⟨fun z => modelGraph_pos hL hm _ _ (z : AddCircle (L₁ / ε)),
        fun j hj hj₁₁ z => hJets m ε hm ((lt_min_iff.mp hmStar).1.le) hε hε₁ j hj hj₁₁ z⟩
    · change |eulerianTension f.continuousProfile - selectedTension| < η / 4 ∧
        minimumRadius f.continuousProfile < stage
      rw [hProfile, eulerianTension_modelGraph, minimumRadius_modelGraph hL hm two_lt_deltaZero]
      exact ⟨hTension hm ((lt_min_iff.mp (lt_min_iff.mp hmStar).2).2)
          (volumePeriod_pos hL _ (modelRadius_pos hm _ _)),
        (lt_min_iff.mp (lt_min_iff.mp hmStar).2).1⟩

end DropFormation.Manuscript.AppF.Prop01Model
