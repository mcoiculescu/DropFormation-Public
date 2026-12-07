import DropFormation.Manuscript.AppC.Lemma06
import DropFormation.Manuscript.AppC.Prop01
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma03Statement
import DropFormation.Manuscript.AppC.Lemma06SliceStatement
import DropFormation.Manuscript.AppC.Prop01Statement
import DropFormation.Manuscript.AppD.Lemma02ClosureComparison
import DropFormation.Manuscript.AppD.Lemma02CylinderHolderOperator
import DropFormation.Manuscript.AppD.Lemma02FrameThreshold
import DropFormation.Manuscript.AppD.Lemma02FrozenSymbol
import DropFormation.Manuscript.AppD.Lemma02LineTranslation
import DropFormation.Manuscript.AppD.Lemma02LocalizedPartitions
import DropFormation.Manuscript.AppD.Lemma02LowerFrameTerms
import DropFormation.Manuscript.AppD.Lemma02PeriodicJetProfile
import DropFormation.Manuscript.AppD.Lemma02PhysicalEstimate
import DropFormation.Manuscript.AppD.Lemma02ScreenedTailPairing
import DropFormation.Manuscript.AppD.Lemma02ShapePartitions
import DropFormation.Manuscript.AppD.Lemma02SliceTranslate
import DropFormation.Manuscript.AppD.Lemma02Statement
import DropFormation.Manuscript.AppD.Lemma02TopVariation
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma03Statement

/-!
# Freezing estimate of Lemma D.2 (`famp:freeze`)

Assembles `AppD.Lemma02Statement.statement` from Proposition C.1 (`AppC.Prop01Statement`),
Lemma C.3 uniqueness (`AppC.Lemma03Statement`), the single-slice window theorem Lemma F.3
(`AppF.Lemma03Statement`), and the single-slice Lemma C.6 comparison estimate
(`AppC.Lemma06SliceStatement`), matching `reference/manuscript/proof-famp.tex`,
lines 66–89 and 93–150.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Real Topology

namespace DropFormation.Manuscript.AppD.Lemma02

open AppB.Lemma01OrthogonalAction (rotation rotation_real)
open AppC.Lemma02RampCancellation (rampSlab)
open AppC.Lemma04AngularKernelBounds (cylinderAngularSymbol)
open AppC.Lemma04DyadicMultiplier (lineMultiplier)
open AppC.Lemma04HolderInput (realProfileLInf realProfileLInf_ae)
open AppC.Lemma06Cutoff (localizedRadius localizedRadius_eq_inner windowCutoff
  windowCutoff_eq_one windowCutoff_mem_Icc contDiff_windowCutoff)
open AppC.Lemma06Kinematics (kinematicRemainder reducedGraphVelocity sectionAxialMean
  sectionAxialMean_eq_disc)
open AppC.Lemma06SliceStatement (SliceWindow sliceRemainder sliceSharpRadius
  sliceVelocityDifference)
open AppC.Lemma06Statement (HolderNormLe)
open AppC.Prop01GraphChange (graphTube isOpen_graphTube)
open AppC.Prop01HolderRestriction (restrictLineHolder restrictLineHolder_apply_of_mem)
open AppC.Prop01Perturbation (perturbationRadius)
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation windowGraph)
open AppC.WindowSetting (IsCapillarySolution IsFixedForceSolution IsRegularFixedForceSolution
  backgroundStrain fixedForceVelocity graphOperator sectionMean)
open AppD.Lemma01FrequencyBounds (extendedCylinderPsi)
open AppD.Lemma02ClosureComparison (closure_localization_residual geometry_jetBounds_of_six_jets)
open AppD.Lemma02CylinderHolderOperator (exists_cylinderAngular_oneJet_operator profileLp
  profileDistribution_injective)
open AppD.Lemma02FixedForceClosure (closureShape analyticAt_closureShape
  norm_iteratedFDeriv_closureShape_le iteratedFDeriv_closureShape_onReal_of_direction_zero)
open AppD.Lemma02FrameCutoff (segment_subset_perturbation_quarterBall)
open AppD.Lemma02FrameOperator (frameOperator)
open AppD.Lemma02FrameThreshold (exists_frame_threshold exists_frame_width_coefficient)
open AppD.Lemma02FrozenSymbol (frozenClosure_distribution)
open AppD.Lemma02LineTranslation (exists_graded_localized_translation)
open AppD.Lemma02LocalizedPartitions (abs_closure_partition_sum_le remote_top_closure_holderBound)
open AppD.Lemma02LowerFrameTerms (hasDerivAt_lowerFrameTerms)
open AppD.Lemma02PeriodicJetProfile (exists_frameFourthJet_lineHolderProfile)
open AppD.Lemma02PhysicalEstimate (localization_interval_admissible pair_segment_in_frame
  twoPoint_frame_freeze_of_comparisons twoPoint_volumeLabelBound_of_frame_four)
open AppD.Lemma02PhysicalFrame (labelDerivative)
open AppD.Lemma02ScreenedTail (exists_exteriorFourthJet_multiplier_eighthPower)
open AppD.Lemma02ShapePartitions (contDiffAt_of_translatedShapeEval
  eval_fderiv_eq_of_direction_germs fderiv_fderiv_eq_two_directions hasDerivAt_topShapeTerm
  iteratedDeriv_closure_eq_top_add_partitions norm_mixed_partition_le)
open AppD.Lemma02SliceTranslate (closureShape_translation_equivariant frame_graded_high_bounds
  frame_holderNormLe frame_le_one_add_abs slice_frame_label slice_normalizedSectionError_eq_frame
  slice_volumeLabel_iso_and_contDiff slice_window_continuousOn_meridian
  slice_window_disc_mean_zero)
open AppD.Lemma02Statement (Conclusion SliceHypotheses)
open AppD.Lemma02TopVariation (cubeDirection cubeDirection_eq_cutoffFourth frozenClosure
  frozenClosure_onReal norm_frozenClosure_le norm_topVariation_graded
  fderiv_closureShape_atCylinder topVariation)
open AppF.FrameJet (frame_jet_of_contDiff)
open AppF.Lemma03 (envelope jet radiusFrame)
open AppF.Lemma03Statement (Slice windowVelocity)
open AppG.ExteriorShift (chainRemainder)
open AppG.ExteriorShiftPartitions (eq_singleBlock_of_length_eq_one partSize_lt_of_ne_singleBlock
  singleBlock sum_partSize)
open S02.Prop01 (sectionError)
open S02.Prop01Balance (sectionPoint)
open S06.Prop01ClosureJets (JetBounds)
open S06.Prop01HolderCalculus (HolderBound)

noncomputable section

private theorem continuous_rotateCartesian (θ : ℝ) : Continuous (rotateCartesian θ) := by
  have hEq : rotateCartesian θ = fun x => (rotation (θ : Real.Angle)) x := by
    funext x
    exact (rotation_real θ x).symm
  rw [hEq]
  exact (rotation (θ : Real.Angle)).continuous

private theorem rotateCartesian_mem_graphTube_iff {g : ℝ → ℝ} (θ : ℝ) (x : Cartesian) :
    rotateCartesian θ x ∈ graphTube g ↔ x ∈ graphTube g := by
  have h2 : (rotateCartesian θ x) 2 = x 2 := by
    simp [← rotation_real, AppB.Lemma01OrthogonalAction.rotation_apply]
  have hNorm : ‖(WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      ← rotation_real, AppB.Lemma01OrthogonalAction.rotation_apply, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    have hId : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hId
  have hNormEq : ‖(WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse),
      norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)]
  change ‖(WithLp.toLp 2 ![(rotateCartesian θ x) 0, (rotateCartesian θ x) 1] : Transverse)‖ <
      g ((rotateCartesian θ x) 2) ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < g (x 2)
  rw [hNormEq, h2]

private theorem sectionPoint_mem_closure_graphTube' {g : ℝ → ℝ}
    {y : Transverse} {z : ℝ} (hy : y ∈ Metric.closedBall (0 : Transverse) (g z)) (hz : 0 < g z) :
    sectionPoint y z ∈ closure (graphTube g) := by
  have hy' : ‖y‖ ≤ g z := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  let x (n : ℕ) : Cartesian := sectionPoint ((1 - ((n : ℝ) + 2)⁻¹) • y) z
  have hxIn (n : ℕ) : x n ∈ graphTube g := by
    change ‖(WithLp.toLp 2 ![(x n) 0, (x n) 1] : Transverse)‖ < g ((x n) 2)
    have hTr : (WithLp.toLp 2 ![(x n) 0, (x n) 1] : Transverse) = (1 - ((n : ℝ) + 2)⁻¹) • y := by
      ext i; fin_cases i <;> rfl
    have hAx : (x n) 2 = z := rfl
    have hFac0 : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
      linarith
    have hFac1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    rw [hTr, hAx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hFac0]
    exact (mul_le_mul_of_nonneg_left hy' hFac0).trans_lt
      ((mul_lt_mul_of_pos_right hFac1 hz).trans_eq (one_mul _))
  have hxLim : Tendsto x atTop (𝓝 (sectionPoint y z)) := by
    have hRate : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hC : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) • y) atTop (𝓝 y) := by
      simpa only [sub_zero, one_mul, one_smul] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub hRate).smul_const y
    have hCont : Continuous (fun w : Transverse => sectionPoint w z) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      · exact continuous_const
    exact (hCont.continuousAt.tendsto).comp hC
  exact mem_closure_of_tendsto hxLim (Eventually.of_forall hxIn)

private theorem regularFixedForce_axisymmetric_and_integrable
    {MD θ : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian} {pSharp : Cartesian → ℝ}
    {K : Set ℝ} (hMD : 0 < MD) (hK : ∀ x ∈ K, |x| < MD / 2) (hbPos : ∀ x ∈ K, 0 < b x)
    (hbCont : Continuous b)
    (hReg : IsRegularFixedForceSolution 1 θ (localizedRadius MD b) uSharp pSharp) :
    CartesianAxisymmetricOn (rampSlab b K) uSharp ∧
      ∀ x ∈ K, IntervalIntegrable (fun r => r * uSharp (meridianPoint r x) 2) volume 0 (b x) := by
  let g := localizedRadius MD b
  obtain ⟨A, hFix, huCont⟩ := hReg
  have hgCont : Continuous g := by
    unfold g localizedRadius
    exact continuous_const.add ((contDiff_windowCutoff MD (n := 0)).continuous.mul (hbCont.sub continuous_const))
  have hTubeOpen : IsOpen (graphTube g) := isOpen_graphTube hgCont
  have hAxisTube : CartesianAxisymmetricOn (graphTube g) uSharp := by
    intro x hx φ
    by_contra hNe
    let F : Cartesian → Cartesian × Cartesian := fun y =>
      (uSharp (rotateCartesian φ y), rotateCartesian φ (uSharp y))
    have hFCont : ContinuousOn F (graphTube g) := by
      refine ContinuousOn.prodMk ?_
        ((continuous_rotateCartesian φ).continuousOn.comp (huCont.mono subset_closure) (mapsTo_univ _ _))
      refine (huCont.mono subset_closure).comp (continuous_rotateCartesian φ).continuousOn ?_
      intro y hy
      exact (rotateCartesian_mem_graphTube_iff φ y).mpr hy
    let W : Set Cartesian := graphTube g ∩ F ⁻¹' {p : Cartesian × Cartesian | p.1 ≠ p.2}
    have hWOpen : IsOpen W := hFCont.isOpen_inter_preimage hTubeOpen isClosed_diagonal.isOpen_compl
    have hxW : x ∈ W := ⟨hx, hNe⟩
    have hVolPos : 0 < volume W := hWOpen.measure_pos volume ⟨x, hxW⟩
    have hAe := hFix.axisymmetric φ
    rw [ae_iff, Measure.restrict_apply' hTubeOpen.measurableSet] at hAe
    have hSetEq : {y | ¬uSharp (rotateCartesian φ y) = rotateCartesian φ (uSharp y)} ∩ graphTube g = W := by
      ext y
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    rw [hSetEq] at hAe
    exact hVolPos.ne' hAe
  have hSub : rampSlab b K ⊆ graphTube g := by
    intro x ⟨hxK, hxRad⟩
    change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < g (x 2)
    dsimp only [g]
    rw [localizedRadius_eq_inner hMD b (hK (x 2) hxK).le]
    exact hxRad
  refine ⟨fun x hx φ => hAxisTube x (hSub hx) φ, fun x hx => ?_⟩
  have hgX : g x = b x := localizedRadius_eq_inner hMD b (hK x hx).le
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (hbPos x hx).le]
  refine continuous_id.continuousOn.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn ?_)
  have hContMer : Continuous (fun r : ℝ => meridianPoint r x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i; fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  refine huCont.comp hContMer.continuousOn fun r hr => ?_
  change sectionPoint (WithLp.toLp 2 ![r, 0]) x ∈ closure (graphTube g)
  refine sectionPoint_mem_closure_graphTube' ?_ (by rw [hgX]; exact hbPos x hx)
  rw [Metric.mem_closedBall, dist_zero_right, hgX]
  have hNorm : (WithLp.toLp 2 ![r, 0] : Transverse) = r • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [PiLp.smul_apply]
  simpa only [hNorm, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
    abs_of_nonneg hr.1] using hr.2

private theorem jetBounds_Ioo_of_holderNormLe_Icc {a b σ Q : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hab : a < b) (hQ : 0 ≤ Q) (hσ : σ ∈ Icc (0 : ℝ) 1) (hf : HolderNormLe (Icc a b) k σ Q f) :
    JetBounds (Ioo a b) k σ (2 * Q) f := by
  have hUniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hAt : ∀ x ∈ Ioo a b, ContDiffAt ℝ (k : ℕ) f x := fun x hx =>
    hf.1.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hPt : ∀ j ≤ k, ∀ x ∈ Ioo a b, |iteratedDeriv j f x| ≤ Q := fun j hj x hx => by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hUniq ((hAt x hx).of_le (by exact_mod_cast hj))
      (Ioo_subset_Icc_self hx)]
    exact hf.2.1 j hj x (Ioo_subset_Icc_self hx)
  have hTop : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      |iteratedDeriv k f y - iteratedDeriv k f x| ≤ Q * |y - x| ^ σ := fun x hx y hy => by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hUniq (hAt x hx) (Ioo_subset_Icc_self hx),
      ← iteratedDerivWithin_eq_iteratedDeriv hUniq (hAt y hy) (Ioo_subset_Icc_self hy)]
    exact hf.2.2 y (Ioo_subset_Icc_self hy) x (Ioo_subset_Icc_self hx)
  exact Lemma02FrameLocalization.jetBounds_of_top_increment (convex_Ioo a b) hQ hσ hAt hPt hTop

private theorem log_inv_le_two_div_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log (1 / u) ≤ 2 / Real.sqrt u := by
  have hsPos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hLog : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsPos)
    linarith only [h1]
  have hSq : 1 / u = (1 / Real.sqrt u) ^ (2 : ℕ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  rw [hSq, Real.log_pow, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hLog zero_le_two).trans_eq (mul_one_div 2 (Real.sqrt u))

private theorem envelope_frame_le_mul {Cσ ε omega H₁ b_y u : ℝ}
    (hCε : 0 ≤ Cσ * ε) (hω : 0 ≤ omega) (hH₁ : 0 < H₁) (hby : 0 ≤ b_y)
    (hu : envelope (Cσ * ε) omega H₁ ≤ u) :
    envelope (Cσ * ε) omega (H₁ * b_y) ≤ u * max 1 b_y ^ omega := by
  have hMin : min 1 (H₁ * b_y) ≤ min 1 H₁ * max 1 b_y := by
    rcases le_or_gt b_y 1 with hb | hb
    · rw [max_eq_left hb, mul_one]
      exact min_le_min le_rfl (mul_le_of_le_one_right hH₁.le hb)
    · rw [max_eq_right hb.le]
      rcases le_or_gt H₁ 1 with hH | hH
      · rw [min_eq_right hH]
        exact min_le_right _ _
      · rw [min_eq_left hH.le, one_mul]
        exact (min_le_left _ _).trans hb.le
  have hPow : min 1 (H₁ * b_y) ^ omega ≤ (min 1 H₁ * max 1 b_y) ^ omega :=
    Real.rpow_le_rpow (le_min zero_le_one (mul_nonneg hH₁.le hby)) hMin hω
  rw [Real.mul_rpow (le_min zero_le_one hH₁.le) (le_trans zero_le_one (le_max_left 1 b_y))] at hPow
  calc
    envelope (Cσ * ε) omega (H₁ * b_y)
        = (Cσ * ε) * min 1 (H₁ * b_y) ^ omega := rfl
    _ ≤ (Cσ * ε) * (min 1 H₁ ^ omega * max 1 b_y ^ omega) :=
        mul_le_mul_of_nonneg_left hPow hCε
    _ = envelope (Cσ * ε) omega H₁ * max 1 b_y ^ omega := by unfold envelope; ring
    _ ≤ u * max 1 b_y ^ omega :=
        mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 b_y)) omega)

private theorem perturbationRadius_succ_le {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    perturbationRadius (c₀ * (2 : ℝ) ^ (-(3 / 2 : ℝ))) M ≤ perturbationRadius c₀ (M + 1) := by
  unfold perturbationRadius
  have hBase : 1 + (M + 1) ≤ 2 * (1 + M) := by linarith
  have hPow : (2 * (1 + M)) ^ (-(3 / 2 : ℝ)) ≤ (1 + (M + 1)) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hBase (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hPow
  calc
    c₀ * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ))
        = c₀ * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ c₀ * (1 + (M + 1)) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hPow hc₀.le

private theorem eval_norm_le_one {k : ℕ} {α : ℝ} (x : ℝ) :
    ‖LineHolderProfile.eval (k := k) (α := α) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [Real.norm_eq_abs, one_mul]
    exact f.abs_apply_le x

private theorem chainRemainder_one_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : X → Y) (orbit : ℝ → X) (a : ℝ) :
    chainRemainder (by decide : 0 < 1) G orbit a = 0 := by
  unfold chainRemainder
  have hEmpty : (Finset.univ.erase (singleBlock 1 (by decide)) : Finset (OrderedFinpartition 1)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have _ := c.length_pos (by decide)
    have hSum : c.length ≤ 1 := by
      have hGe : ∑ _ : Fin c.length, (1 : ℕ) ≤ ∑ i : Fin c.length, c.partSize i :=
        Finset.sum_le_sum fun i _ => c.partSize_pos i
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        sum_partSize] using hGe
    have hEq := eq_singleBlock_of_length_eq_one c (by decide) (by omega)
    exact Finset.ne_of_mem_erase hc hEq
  rw [hEmpty, Finset.sum_empty]

private theorem exists_fderiv_V_zero_eq_Aop {α M θ CA : ℝ}
    {rM : ℝ} (hrM : 0 < rM)
    (V : WindowPerturbation α M → LineHolderProfile 1 α)
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hV_dist : ∀ g : WindowPerturbation α M,
      Lp.toTemperedDistribution (realProfileLInf (fderiv ℝ V 0 g).contDiff.continuous
        (fderiv ℝ V 0 g).abs_apply_le) =
      lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 θ))
        (Lp.toTemperedDistribution (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le)))
    (hCyOp : ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ (3 / 2 : ℝ) →
      ∃ A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α,
        ‖A‖ ≤ CA ∧ ∀ f, Lp.toTemperedDistribution (profileLp (A f)) =
          lineMultiplier (cylinderAngularSymbol R e) (Lp.toTemperedDistribution (profileLp f)))
    (hθ : |θ| ≤ 3 / 2) :
    ∃ A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α,
      ‖A‖ ≤ CA ∧
      (∀ f, Lp.toTemperedDistribution (profileLp (A f)) =
        lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3))
          (Lp.toTemperedDistribution (profileLp f))) ∧
      DifferentiableAt ℝ V (0 : WindowPerturbation α M) ∧
      (∀ v : WindowPerturbation α M, fderiv ℝ V 0 v = A v.val) := by
  have he : |(θ - 1) / 3| ≤ 3 / 2 := by
    rw [abs_le] at hθ ⊢
    constructor <;> linarith only [hθ.1, hθ.2]
  obtain ⟨A, hANorm, hADist⟩ := hCyOp 1 (by norm_num) ((θ - 1) / 3) he
  have hDiff0 : DifferentiableAt ℝ V (0 : WindowPerturbation α M) :=
    (hV_an 0 (Metric.mem_closedBall_self (by positivity))).differentiableAt
  have hBg : backgroundStrain 1 θ = (θ - 1) / 3 := by
    simp only [backgroundStrain]
    norm_num
  refine ⟨A, hANorm, hADist, hDiff0, fun v => ?_⟩
  apply profileDistribution_injective
  change Lp.toTemperedDistribution (realProfileLInf (fderiv ℝ V 0 v).contDiff.continuous
    (fderiv ℝ V 0 v).abs_apply_le) = Lp.toTemperedDistribution (profileLp (A v.val))
  rw [hV_dist v, hBg, hADist v.val]
  rfl

private theorem closureShape_eval_germ_of_orbit
    {α MD θ rM : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM1 : 1 ≤ MD + 1)
    (V : WindowPerturbation α MD → LineHolderProfile 1 α)
    (hV1 : ∀ v : WindowPerturbation α MD, ‖v‖ ≤ rM / 4 →
      (∃ u p, IsRegularFixedForceSolution 1 θ (fun z => 1 + v.onReal z) u p) ∧
      (V v).onReal = graphOperator 1 θ (fun z => 1 + v.onReal z))
    (hUnique : ∀ h : ℝ → ℝ, ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) → (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z ∉ Icc (-(MD + 1)) (MD + 1), h z = 1) →
      ∃ u A p, IsFixedForceSolution 1 θ h u A p ∧
        ∀ u' A' p', IsCapillarySolution 1 θ h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p)
    {w : WindowPerturbation α MD} (orbit : ℝ → WindowPerturbation α MD)
    (hwR : ‖w‖ ≤ rM / 4) (hw96 : ‖w‖ ≤ 1 / 96)
    (hOrbNorm : ∀ a, |a| < 1 → ‖orbit a‖ = ‖w‖)
    (hOrbShift : ∀ a, |a| < 1 → ∀ z, (orbit a).onReal z = w.onReal (z + a))
    (x : ℝ) :
    (fun a => (LineHolderProfile.eval x) (closureShape hα₀ hα₁ θ V (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      fun a => (closureShape hα₀ hα₁ θ V w).onReal (x + a) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha
  have ha1 : |a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha
  have hOaR : ‖orbit a‖ ≤ rM / 4 := (hOrbNorm a ha1).le.trans hwR
  have hOa96 : ‖orbit a‖ ≤ 1 / 96 := (hOrbNorm a ha1).le.trans hw96
  exact (closureShape_translation_equivariant hα₀ hα₁ hM1 V hUnique hw96 hOa96
    (hV1 w hwR) (hV1 (orbit a) hOaR) (hOrbShift a ha1) x).2

private theorem topShapeTerm_germ_of_orbit
    {α MD θ rM : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM1 : 1 ≤ MD + 1)
    (V : WindowPerturbation α MD → LineHolderProfile 1 α)
    (hV1 : ∀ v : WindowPerturbation α MD, ‖v‖ ≤ rM / 4 →
      (∃ u p, IsRegularFixedForceSolution 1 θ (fun z => 1 + v.onReal z) u p) ∧
      (V v).onReal = graphOperator 1 θ (fun z => 1 + v.onReal z))
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hUnique : ∀ h : ℝ → ℝ, ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) → (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z ∉ Icc (-(MD + 1)) (MD + 1), h z = 1) →
      ∃ u A p, IsFixedForceSolution 1 θ h u A p ∧
        ∀ u' A' p', IsCapillarySolution 1 θ h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p)
    {w : WindowPerturbation α MD} (orbit : ℝ → WindowPerturbation α MD)
    (hwLtR : ‖w‖ < rM / 4) (hwLt96 : ‖w‖ < 1 / 96)
    (hOrbNorm : ∀ a, |a| < 1 → ‖orbit a‖ = ‖w‖)
    (hOrbShift : ∀ a, |a| < 1 → ∀ z, (orbit a).onReal z = w.onReal (z + a))
    (hOrb4Shift : ∀ a, |a| < 1 → ∀ z,
      (iteratedDeriv 4 orbit a).onReal z = (iteratedDeriv 4 orbit 0).onReal (z + a))
    (x : ℝ) :
    (fun a => (LineHolderProfile.eval x)
        (fderiv ℝ (closureShape hα₀ hα₁ θ V) (orbit a) (iteratedDeriv 4 orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      fun a => (fderiv ℝ (closureShape hα₀ hα₁ θ V) w (iteratedDeriv 4 orbit 0)).onReal (x + a) := by
  let G := closureShape hα₀ hα₁ θ V
  have hw48 : ‖w‖ < 1 / 48 := hwLt96.trans (by norm_num)
  have hGwDiff : DifferentiableAt ℝ G w :=
    (analyticAt_closureShape hα₀ hα₁ θ hw48 (hV_an w hwLtR.le)).differentiableAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha
  have ha1 : |a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha
  have hOaLtR : ‖orbit a‖ < rM / 4 := (hOrbNorm a ha1).symm ▸ hwLtR
  have hOaLt96 : ‖orbit a‖ < 1 / 96 := (hOrbNorm a ha1).symm ▸ hwLt96
  have hOa48 : ‖orbit a‖ < 1 / 48 := hOaLt96.trans (by norm_num)
  have hGaDiff : DifferentiableAt ℝ G (orbit a) :=
    (analyticAt_closureShape hα₀ hα₁ θ hOa48 (hV_an (orbit a) hOaLtR.le)).differentiableAt
  let εb : ℝ := min (rM / 4) (1 / 96) - ‖w‖
  have hεb : 0 < εb := sub_pos.mpr (lt_min hwLtR hwLt96)
  let Mdir : ℝ := 1 + max ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖
  have hMdir : 0 < Mdir := by positivity
  refine eval_fderiv_eq_of_direction_germs (LineHolderProfile.eval (k := 1) (α := α))
    hGwDiff hGaDiff ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hεb hMdir)] with t ht
  have htSmall : |t| * max ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖ < εb := by
    have ht' : |t| < εb / Mdir := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    calc
      |t| * max ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖
          ≤ |t| * Mdir := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            dsimp only [Mdir]
            linarith [le_max_left ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖]
      _ < (εb / Mdir) * Mdir := mul_lt_mul_of_pos_right ht' hMdir
      _ = εb := div_mul_cancel₀ _ hMdir.ne'
  have hOaT : ‖orbit a + t • iteratedDeriv 4 orbit a‖ ≤ min (rM / 4) (1 / 96) := by
    calc
      ‖orbit a + t • iteratedDeriv 4 orbit a‖
          ≤ ‖orbit a‖ + ‖t • iteratedDeriv 4 orbit a‖ := norm_add_le _ _
      _ = ‖w‖ + |t| * ‖iteratedDeriv 4 orbit a‖ := by
            rw [hOrbNorm a ha1, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖w‖ + |t| * max ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg t))
      _ ≤ ‖w‖ + εb := by linarith only [htSmall]
      _ = min (rM / 4) (1 / 96) := add_sub_cancel _ _
  have hwT : ‖w + t • iteratedDeriv 4 orbit 0‖ ≤ min (rM / 4) (1 / 96) := by
    calc
      ‖w + t • iteratedDeriv 4 orbit 0‖
          ≤ ‖w‖ + ‖t • iteratedDeriv 4 orbit 0‖ := norm_add_le _ _
      _ = ‖w‖ + |t| * ‖iteratedDeriv 4 orbit 0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖w‖ + |t| * max ‖iteratedDeriv 4 orbit a‖ ‖iteratedDeriv 4 orbit 0‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg t))
      _ ≤ ‖w‖ + εb := by linarith only [htSmall]
      _ = min (rM / 4) (1 / 96) := add_sub_cancel _ _
  have hShiftT : ∀ z : ℝ, (orbit a + t • iteratedDeriv 4 orbit a).onReal z =
      (w + t • iteratedDeriv 4 orbit 0).onReal (z + a) := by
    intro z
    change (orbit a).val.onReal z + t * (iteratedDeriv 4 orbit a).val.onReal z =
      w.val.onReal (z + a) + t * (iteratedDeriv 4 orbit 0).val.onReal (z + a)
    rw [show (orbit a).val.onReal z = (orbit a).onReal z from rfl,
      show w.val.onReal (z + a) = w.onReal (z + a) from rfl,
      show (iteratedDeriv 4 orbit a).val.onReal z = (iteratedDeriv 4 orbit a).onReal z from rfl,
      show (iteratedDeriv 4 orbit 0).val.onReal (z + a) = (iteratedDeriv 4 orbit 0).onReal (z + a) from rfl,
      hOrbShift a ha1 z, hOrb4Shift a ha1 z]
  exact (closureShape_translation_equivariant hα₀ hα₁ hM1 V hUnique
    (hwT.trans (min_le_right _ _)) (hOaT.trans (min_le_right _ _))
    (hV1 _ (hwT.trans (min_le_left _ _))) (hV1 _ (hOaT.trans (min_le_left _ _))) hShiftT x).2

private theorem closureShape_remote_pointwise_le
    {α MD θ rM Pstar cstar Kall : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (V : WindowPerturbation α MD → LineHolderProfile 1 α)
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hV_rem : ∀ w : WindowPerturbation α MD, ‖w‖ ≤ rM / 4 →
      ∀ (a d : ℝ) (hd : 0 ≤ d), ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      ∀ f : Fin m → WindowPerturbation α MD,
        (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
        ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hα.le hα₁.le
            (iteratedFDeriv ℝ m V w f)‖ ≤ Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖)
    {w : WindowPerturbation α MD} (hwR : ‖w‖ ≤ rM / 4) (hw48 : ‖w‖ < 1 / 48)
    (hScale : 6 * Pstar ≤ Kall)
    {a d : ℝ} (hd : 0 ≤ d) {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (f : Fin m → WindowPerturbation α MD)
    (hZero : ∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0)
    {x : ℝ} (hx : x ∈ Icc (a - d / 2) (a + d / 2)) :
    |(iteratedFDeriv ℝ m (closureShape hα.le hα₁.le θ V) w f).onReal x| ≤
      Kall * Real.exp (-cstar * d) * ∏ i, ‖f i‖ := by
  have hxFull : x ∈ Icc (a - d) (a + d) := ⟨by linarith only [hx.1, hd], by linarith only [hx.2, hd]⟩
  obtain ⟨i, hi⟩ := hZero
  have hContV : ContDiffAt ℝ m V w := (hV_an w hwR).contDiffAt
  have hEq := iteratedFDeriv_closureShape_onReal_of_direction_zero hα.le hα₁.le θ hm1 hw48 hContV
    f x i (hi x hxFull)
  have hRes := hV_rem w hwR a d hd m hm1 hm5 f ⟨i, hi⟩
  have hPt : |(iteratedFDeriv ℝ m V w f).onReal x| ≤
      Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖ := by
    rw [← restrictLineHolder_apply_of_mem (show a - d / 2 ≤ a + d / 2 by linarith) hα.le hα₁.le _ hx]
    exact (LineHolderProfile.abs_apply_le _ x).trans hRes
  rw [hEq, abs_mul, show |(6 : ℝ)| = 6 by norm_num]
  calc
    6 * |(iteratedFDeriv ℝ m V w f).onReal x|
        ≤ 6 * (Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖) :=
          mul_le_mul_of_nonneg_left hPt (by norm_num)
    _ = (6 * Pstar) * (Real.exp (-cstar * d) * ∏ i, ‖f i‖) := by ring
    _ ≤ Kall * (Real.exp (-cstar * d) * ∏ i, ‖f i‖) :=
          mul_le_mul_of_nonneg_right hScale
            (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = Kall * Real.exp (-cstar * d) * ∏ i, ‖f i‖ := by ring

private def cardPart (j : ℕ) : ℝ :=
  ((Finset.univ : Finset (OrderedFinpartition j)).card : ℝ)

private theorem closureShape_analytic_bounds_on_closedBall
    {α MD θ rM Pstar Kall : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (V : WindowPerturbation α MD → LineHolderProfile 1 α)
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hV_bound : ∀ w : WindowPerturbation α MD, ‖w‖ ≤ rM / 4 → ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      ∀ f : Fin m → WindowPerturbation α MD, ‖iteratedFDeriv ℝ m V w f‖ ≤ Pstar * ∏ i, ‖f i‖)
    (hθ : |θ| ≤ 3 / 2) (hPstar : 0 ≤ Pstar)
    (hKall : (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) + 6 * Pstar ≤ Kall)
    {z : WindowPerturbation α MD} (hzR : ‖z‖ ≤ rM / 4) (hz96 : ‖z‖ ≤ 1 / 96)
    {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    ContDiffAt ℝ m (closureShape hα₀ hα₁ θ V) z ∧
      ‖iteratedFDeriv ℝ m (closureShape hα₀ hα₁ θ V) z‖ ≤ Kall := by
  have hz48 : ‖z‖ < 1 / 48 := hz96.trans_lt (by norm_num)
  have hContV : ContDiffAt ℝ m V z := (hV_an z hzR).contDiffAt
  have hContG : ContDiffAt ℝ m (closureShape hα₀ hα₁ θ V) z :=
    (analyticAt_closureShape hα₀ hα₁ θ hz48 (hV_an z hzR)).contDiffAt
  have hBoundV : ‖iteratedFDeriv ℝ m V z‖ ≤ Pstar :=
    ContinuousMultilinearMap.opNorm_le_bound hPstar fun f => hV_bound z hzR m hm1 hm5 f
  have hBoundG := norm_iteratedFDeriv_closureShape_le hα₀ hα₁ θ hm1 hz96 hContV hBoundV
  have hFac : (m.factorial : ℝ) * 48 ^ m * 2 ^ (m + 2) ≤ 120 * 48 ^ 5 * 2 ^ 7 := by
    have hMFac : (m.factorial : ℝ) ≤ 120 := by
      exact_mod_cast (show m.factorial ≤ 120 by interval_cases m <;> decide)
    have hPow48 : (48 : ℝ) ^ m ≤ 48 ^ 5 := pow_le_pow_right₀ (by norm_num) hm5
    have hPow2 : (2 : ℝ) ^ (m + 2) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul (mul_le_mul hMFac hPow48 (by positivity) (by positivity))
      hPow2 (by positivity) (by positivity)
  have hProd := mul_le_mul hθ hFac (by positivity) (by norm_num)
  exact ⟨hContG, hBoundG.trans (by linarith only [hProd, hKall])⟩

private theorem tail_eighthPower_bound
    {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {α omega C Cσ ε z₁ H₁ θ N MD u dKernel CKern A_comp : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hω : 0 ≤ omega) (hω₁ : omega ≤ 1)
    (hC₀ : 0 ≤ C) (hCε₀ : 0 ≤ Cσ * ε) (hH₁ : 0 < H₁) (hH₁Def : H₁ = liftCircle L S.h z₁)
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hN : 1 ≤ N) (hNWidth : 3 * N / 4 ≤ MD / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (huEnv : envelope (Cσ * ε) omega H₁ ≤ u) (hCε1 : Cσ * ε ≤ 1)
    (hdKernel : Real.exp (-dKernel * N) ≤ u ^ (10 : ℕ)) (hA : CKern * C ≤ A_comp)
    (hFirst : ∀ z : ℝ, |jet (liftCircle L S.h) 1 z| ≤ envelope (Cσ * ε) omega (liftCircle L S.h z))
    (hFour : ∀ z : ℝ, |jet (liftCircle L S.h) 4 z| ≤ C * envelope (Cσ * ε) omega (liftCircle L S.h z) ^ (4 : ℕ))
    (hSInf : ContDiff ℝ ∞ (liftCircle L S.h))
    (A_op : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (hADist : ∀ f, Lp.toTemperedDistribution (profileLp (A_op f)) =
      lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3)) (Lp.toTemperedDistribution (profileLp f)))
    (w vNear : WindowPerturbation α MD) (a₄ : LineHolderProfile 2 α)
    (ha₄ : a₄.onReal = fun x => radiusFrame (liftCircle L S.h) z₁ H₁ x ^ (3 : ℕ) *
      iteratedDeriv 4 (radiusFrame (liftCircle L S.h) z₁ H₁) x)
    (hwCommon : ∀ x, |x| ≤ MD / 2 → windowGraph 1 w x = radiusFrame (liftCircle L S.h) z₁ H₁ x)
    (hvNear : ∀ x, vNear.onReal x = windowCutoff N x * iteratedDeriv 4 (radiusFrame (liftCircle L S.h) z₁ H₁) x)
    (hTail : ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ {A B V N u om : ℝ},
      0 ≤ A → 1 ≤ N → u ∈ Icc (0 : ℝ) 1 → om ∈ Icc (0 : ℝ) 1 →
      Real.exp (-dKernel * N) ≤ u ^ (10 : ℕ) →
      ∀ {χ h a₄ v : ℝ → ℝ}, ∀ (hχ : Continuous χ) (ha₄ : Continuous a₄) (hv : Continuous v),
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) → (∀ y, |y| ≤ N / 2 → χ y = 1) →
      (∀ y, h y ≤ 1 + |y|) → (∀ y, |a₄ y| ≤ A * (u * max 1 (h y) ^ om) ^ (4 : ℕ)) →
      ∀ (hB : ∀ y, |(1 - χ y) * a₄ y| ≤ B) (hV : ∀ y, |v y| ≤ V),
      Lp.toTemperedDistribution (realProfileLInf hv hV) =
        lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3))
          (Lp.toTemperedDistribution (realProfileLInf ((continuous_const.sub hχ).mul ha₄) hB)) →
      let g := fun y => 6 * v y - θ * ((1 - χ y) * a₄ y)
      ContinuousOn (deriv g) {x : ℝ | |x| ≤ N / 8} ∧
        ∀ x : ℝ, |x| ≤ N / 8 → HasDerivAt g (deriv g x) x ∧
          |g x| ≤ CKern * A * u ^ (8 : ℕ) ∧ |deriv g x| ≤ CKern * A * u ^ (8 : ℕ)) :
    let P := frozenClosure hα.le hα₁.le θ A_op
    let tail := (P (a₄ - ↑(cubeDirection hα.le hα₁.le w vNear))).onReal
    ∀ x : ℝ, |x| ≤ N / 8 → |deriv tail x| ≤ A_comp * u ^ (8 : ℕ) := by
  intro P tail x hx
  let b := radiusFrame (liftCircle L S.h) z₁ H₁
  let fExt : LineHolderProfile 2 α := a₄ - ↑(cubeDirection hα.le hα₁.le w vNear)
  let χ : ℝ → ℝ := windowCutoff N
  have hNpos : 0 < N := by positivity
  have hCube : ∀ y : ℝ, (cubeDirection hα.le hα₁.le w vNear).onReal y = χ y * a₄.onReal y := by
    intro y
    rw [cubeDirection_eq_cutoffFourth hα.le hα₁.le w vNear hNpos hNWidth hwCommon hvNear y, ha₄]
  have hfExtEq : ∀ y : ℝ, fExt.onReal y = (1 - χ y) * a₄.onReal y := by
    intro y
    change a₄.onReal y - (cubeDirection hα.le hα₁.le w vNear).onReal y = _
    rw [hCube y]
    ring
  have hTailEq : tail = fun y => 6 * (A_op fExt).onReal y - θ * ((1 - χ y) * a₄.onReal y) := by
    funext y
    change (frozenClosure hα.le hα₁.le θ A_op fExt).onReal y = _
    rw [frozenClosure_onReal hα.le hα₁.le θ A_op fExt y, hfExtEq y]
  have hχCont : Continuous χ := (contDiff_windowCutoff N (n := 0)).continuous
  have ha₄Cont : Continuous a₄.onReal := a₄.contDiff.continuous
  have hvCont : Continuous (A_op fExt).onReal := (A_op fExt).contDiff.continuous
  have hB : ∀ y, |(1 - χ y) * a₄.onReal y| ≤ ‖fExt‖ := fun y => by
    rw [← hfExtEq y]; exact fExt.abs_apply_le y
  have hV : ∀ y, |(A_op fExt).onReal y| ≤ ‖A_op fExt‖ := fun y => (A_op fExt).abs_apply_le y
  have hLpEq : realProfileLInf ((continuous_const.sub hχCont).mul ha₄Cont) hB = profileLp fExt := by
    apply Lp.ext
    dsimp only [profileLp]
    filter_upwards [realProfileLInf_ae ((continuous_const.sub hχCont).mul ha₄Cont) hB,
      realProfileLInf_ae fExt.contDiff.continuous fExt.abs_apply_le] with y hy1 hy2
    rw [hy1, hy2, hfExtEq y]
    rfl
  have hMult : Lp.toTemperedDistribution (realProfileLInf hvCont hV) =
      lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3))
        (Lp.toTemperedDistribution (realProfileLInf ((continuous_const.sub hχCont).mul ha₄Cont) hB)) := by
    rw [hLpEq]
    exact hADist fExt
  have hJetA₄ : ∀ y, |a₄.onReal y| ≤ C * (u * max 1 (b y) ^ omega) ^ (4 : ℕ) := by
    intro y
    rw [ha₄]
    change |b y ^ (3 : ℕ) * iteratedDeriv 4 b y| ≤ _
    have hJetEq : b y ^ (3 : ℕ) * iteratedDeriv 4 b y = jet (liftCircle L S.h) 4 (z₁ + H₁ * y) := by
      have hJ := frame_jet_of_contDiff (h := liftCircle L S.h) (Z := z₁) (ρ := H₁) (j := 4)
        (hSInf.of_le (by norm_num : (4 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hH₁ (by norm_num) y
      simpa only [jet, Nat.reduceSub] using hJ
    rw [hJetEq]
    have hPosBy : 0 ≤ b y := by
      change 0 ≤ liftCircle L S.h (z₁ + H₁ * y) / H₁
      exact (div_pos (S.pos _) hH₁).le
    have hEnv := envelope_frame_le_mul hCε₀ hω hH₁ hPosBy huEnv
    have hPow : envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * y)) ^ (4 : ℕ) ≤
        (u * max 1 (b y) ^ omega) ^ (4 : ℕ) := by
      refine pow_le_pow_left₀
        (mul_nonneg hCε₀ (Real.rpow_nonneg (le_min zero_le_one (S.pos _).le) _)) ?_ 4
      change envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * y)) ≤ u * max 1 (b y) ^ omega
      rw [show liftCircle L S.h (z₁ + H₁ * y) = H₁ * b y by
        change liftCircle L S.h (z₁ + H₁ * y) = H₁ * (liftCircle L S.h (z₁ + H₁ * y) / H₁)
        field_simp [hH₁.ne']]
      exact hEnv
    exact (hFour (z₁ + H₁ * y)).trans (mul_le_mul_of_nonneg_left hPow hC₀)
  have hRes := (hTail θ hθ hC₀ hN hu ⟨hω, hω₁⟩ hdKernel hχCont ha₄Cont hvCont
    (fun y => windowCutoff_mem_Icc N y) (fun y hy => windowCutoff_eq_one hNpos hy)
    (frame_le_one_add_abs S hω hCε₀ hH₁ hH₁Def hFirst hCε1) hJetA₄ hB hV hMult).2 x hx
  rw [hTailEq]
  exact hRes.2.2.trans (mul_le_mul_of_nonneg_right hA (pow_nonneg hu.1 _))

private theorem closureShape_partition_and_lower_bounds
    {α MD θ rM Pstar cstar C_dir Kall P_g0 A_comp pstar N u : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hpstar : 0 ≤ pstar) (hMD1 : 1 ≤ MD + 1) (hMD0 : 0 ≤ MD)
    (hN : 0 < N) (hu : u ∈ Icc (0 : ℝ) 1) (huPos : 0 < u) (hCdir : 1 ≤ C_dir)
    (hKall1 : (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) + 6 * Pstar ≤ Kall * (1 + MD) ^ pstar)
    (hKall3 : 1 ≤ Kall)
    (hNpart : ∀ j : ℕ, 2 ≤ j → j ≤ 5 →
      ((Finset.univ : Finset (OrderedFinpartition j)).card : ℝ) ≤
        max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))))
    (hPg0 : Kall * (C_dir + 1) +
      max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
        (2 * C_dir) ^ 5 * Kall + 4 * Kall * C_dir ^ 2 ≤ P_g0)
    (hA1 : 704 * P_g0 ≤ A_comp)
    (hA2 : (2 * 128 * 16771 + 1) * Kall * C_dir * C_dir ≤ A_comp)
    (hA3 : 6 ≤ A_comp)
    (hCdirU : C_dir * u ≤ 1)
    (hOuter1 : C_dir * (MD * u) ≤ 1)
    (hRemRate : Real.exp (-cstar * (N / 4)) ≤ u ^ (10 : ℕ))
    (hRemHalf : Real.exp (-cstar * (N / 2)) ≤ u ^ (10 : ℕ))
    (hEighth : Pstar * u ^ (10 : ℕ) ≤ u ^ (8 : ℕ))
    (hθ : |θ| ≤ 3 / 2)
    (V : WindowPerturbation α MD → LineHolderProfile 1 α)
    (hV1 : ∀ v : WindowPerturbation α MD, ‖v‖ ≤ rM / 4 →
      (∃ u p, IsRegularFixedForceSolution 1 θ (fun z => 1 + v.onReal z) u p) ∧
      (V v).onReal = graphOperator 1 θ (fun z => 1 + v.onReal z))
    (hPstar : 0 ≤ Pstar)
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hV_bound : ∀ w : WindowPerturbation α MD, ‖w‖ ≤ rM / 4 → ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      ∀ f : Fin m → WindowPerturbation α MD, ‖iteratedFDeriv ℝ m V w f‖ ≤ Pstar * ∏ i, ‖f i‖)
    (hV_rem : ∀ w : WindowPerturbation α MD, ‖w‖ ≤ rM / 4 →
      ∀ (a d : ℝ) (hd : 0 ≤ d), ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      ∀ f : Fin m → WindowPerturbation α MD,
        (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
        ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hα.le hα₁.le
            (iteratedFDeriv ℝ m V w f)‖ ≤ Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖)
    (hUnique : ∀ h : ℝ → ℝ, ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) → (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z ∉ Icc (-(MD + 1)) (MD + 1), h z = 1) →
      ∃ u A p, IsFixedForceSolution 1 θ h u A p ∧
        ∀ u' A' p', IsCapillarySolution 1 θ h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (hP_norm : ‖P‖ ≤ Kall)
    {w : WindowPerturbation α MD} (orbit : ℝ → WindowPerturbation α MD)
    (hwLtR : ‖w‖ < rM / 4) (hwLt96 : ‖w‖ < 1 / 96)
    (hCylinder : fderiv ℝ (closureShape hα.le hα₁.le θ V) 0 =
      P.comp (lineSupportedHolderSubmodule 2 α (MD + 1)).subtypeL)
    (hW_bound : ‖w‖ ≤ C_dir * (MD * u))
    (hOrb0 : orbit 0 = w)
    (hOrbSmooth : ∀ i a, |a| < 1 → ContDiffAt ℝ (i : ℕ) orbit a)
    (hOrbShift : ∀ a, |a| < 1 → ∀ z, (orbit a).onReal z = w.onReal (z + a))
    (hOrbNorm : ∀ a, |a| < 1 → ‖orbit a‖ = ‖w‖)
    (hOrb4Shift : ∀ a, |a| < 1 → ∀ z,
      (iteratedDeriv 4 orbit a).onReal z = (iteratedDeriv 4 orbit 0).onReal (z + a))
    (innerDir outerDir : ℕ → WindowPerturbation α MD)
    (hDirSplit : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → iteratedDeriv k orbit 0 = innerDir k + outerDir k)
    (hInnerNorm : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖innerDir k‖ ≤ C_dir * u ^ k)
    (hOuterNorm : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖outerDir k‖ ≤ C_dir * (MD * u))
    (hOuterZero : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ z, |z| ≤ N / 2 → (outerDir k).onReal z = 0)
    (b : ℝ → ℝ) (hbSmooth : ContDiff ℝ 4 b)
    (hbPos : ∀ x ∈ Ioo (-N / 4) (N / 4), b x ≠ 0)
    (hbBand : ∀ x ∈ Ioo (-N / 4) (N / 4), |b x| ≤ 2)
    (hbJet : ∀ x ∈ Ioo (-N / 4) (N / 4), ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ 1 * u ^ j) :
    let G := closureShape hα.le hα₁.le θ V
    let g_shape := (G w).onReal
    let K := Ioo (-N / 4) (N / 4)
    let vFull := iteratedDeriv 4 orbit 0
    (∀ x ∈ K, ContDiffAt ℝ 4 g_shape x) ∧
    (∀ x ∈ K,
      have low := fun z => frameOperator b g_shape z - b z ^ (3 : ℕ) * (fderiv ℝ G w vFull).onReal z
      HasDerivAt low (deriv low x) x ∧ |deriv low x| ≤ A_comp * (1 + MD) ^ (pstar + 1) * u ^ (5 : ℕ)) ∧
    HolderBound K α (A_comp * u ^ (8 : ℕ)) (A_comp * u ^ (8 : ℕ)) ((fderiv ℝ G w) (outerDir 4)).onReal ∧
    ‖topVariation hα.le hα₁.le G P w (innerDir 4)‖ ≤ A_comp * (1 + MD) ^ (pstar + 1) * u ^ (5 : ℕ) := by
  intro G g_shape K vFull
  have h1MD : 1 ≤ (1 + MD) ^ pstar := Real.one_le_rpow (by linarith) hpstar
  have h1MD0 : 0 ≤ (1 + MD) ^ pstar := zero_le_one.trans h1MD
  have h1MD_lt : (1 + MD) ^ pstar ≤ (1 + MD) ^ (pstar + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hScale : 6 * Pstar ≤ Kall * (1 + MD) ^ pstar := by
    have hNonneg : 0 ≤ (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) := by positivity
    linarith only [hKall1, hNonneg]
  have hKall_pos : 0 ≤ Kall * (1 + MD) ^ pstar := by positivity
  have hG_at (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
      ContDiffAt ℝ m G w ∧ ‖iteratedFDeriv ℝ m G w‖ ≤ Kall * (1 + MD) ^ pstar :=
    closureShape_analytic_bounds_on_closedBall hα.le hα₁.le V hV_an hV_bound hθ hPstar hKall1
      hwLtR.le hwLt96.le hm1 hm5
  have hEvalGerm : ∀ x : ℝ, (fun a => (LineHolderProfile.eval x) (G (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      fun a => g_shape (x + a) :=
    closureShape_eval_germ_of_orbit hα.le hα₁.le hMD1 V hV1 hUnique orbit hwLtR.le hwLt96.le
      hOrbNorm hOrbShift
  have hTopGerm : ∀ x : ℝ, (fun a => (LineHolderProfile.eval x)
      (fderiv ℝ G (orbit a) (iteratedDeriv 4 orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      fun a => (fderiv ℝ G w vFull).onReal (x + a) :=
    topShapeTerm_germ_of_orbit hα.le hα₁.le hMD1 V hV1 hV_an hUnique orbit hwLtR hwLt96
      hOrbNorm hOrbShift hOrb4Shift
  have hDir11 : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖innerDir k‖ ≤ 1 ∧ ‖outerDir k‖ ≤ 1 := fun k hk1 hk4 => by
    have hPow : C_dir * u ^ k ≤ C_dir * u := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hu.1 hu.2 (by omega)) (by positivity)
    exact ⟨(hInnerNorm k hk1 hk4).trans (hPow.trans hCdirU), (hOuterNorm k hk1 hk4).trans hOuter1⟩
  have hPartBound : ∀ x ∈ K, ∀ (j : ℕ) (hj2 : 2 ≤ j), j ≤ 5 →
      |(chainRemainder (by omega : 0 < j) G orbit 0).onReal x| ≤
        max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
          (2 * C_dir) ^ j * (Kall * (1 + MD) ^ pstar) * u ^ j := by
    intro x hxK j hj2 hj5
    have hjPos : 0 < j := by omega
    have hx4 : |x| ≤ N / 4 := (abs_lt.mpr ⟨by linarith only [hxK.1], by linarith only [hxK.2]⟩).le
    let innerFn : ℕ → WindowPerturbation α MD := fun k => if hk : 1 ≤ k ∧ k ≤ 4 then innerDir k else 0
    let outerFn : ℕ → WindowPerturbation α MD := fun k => if hk : 1 ≤ k ∧ k ≤ 4 then outerDir k else 0
    let dirFn : ℕ → WindowPerturbation α MD := fun k => if hk : 1 ≤ k ∧ k ≤ 4 then iteratedDeriv k orbit 0 else 0
    let parts : Finset (OrderedFinpartition j) := Finset.univ.erase (singleBlock j hjPos)
    have hPartSize : ∀ p ∈ parts, ∀ i : Fin p.length, 1 ≤ p.partSize i ∧ p.partSize i ≤ 4 := by
      intro p hp i
      have h1 := p.partSize_pos i
      have hLt := partSize_lt_of_ne_singleBlock p hjPos (Finset.ne_of_mem_erase hp) i
      exact ⟨h1, by omega⟩
    have hSumEq : (chainRemainder hjPos G orbit 0).onReal x =
        ∑ p ∈ parts, (iteratedFDeriv ℝ p.length G w (fun i => dirFn (p.partSize i))).onReal x := by
      change (LineHolderProfile.eval x) (chainRemainder hjPos G orbit 0) = _
      unfold chainRemainder
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      change (iteratedFDeriv ℝ p.length G (orbit 0) (fun i => iteratedDeriv (p.partSize i) orbit 0)).onReal x = _
      rw [hOrb0]
      congr 2
      funext i
      have hi := hPartSize p hp i
      dsimp only [dirFn]
      rw [dite_eq_left hi]
    rw [hSumEq]
    have hLengthBounds : ∀ p ∈ parts, 1 ≤ p.length ∧ p.length ≤ 5 := fun p _ => by
      have hPosL := p.length_pos hjPos
      have hSumL : p.length ≤ j := by
        have hGe : ∑ _ : Fin p.length, (1 : ℕ) ≤ ∑ i : Fin p.length, p.partSize i :=
          Finset.sum_le_sum fun i _ => p.partSize_pos i
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          sum_partSize] using hGe
      exact ⟨hPosL, hSumL.trans hj5⟩
    have hMain := abs_closure_partition_sum_le hα.le hα₁.le parts dirFn innerFn outerFn
      hu hCdir hKall_pos hj5 (x := x)
      (fun p hp i => by
        have hi := hPartSize p hp i
        simp only [dirFn, innerFn, outerFn, dite_eq_left hi]
        exact hDirSplit _ hi.1 hi.2)
      (fun p hp => (hG_at p.length (hLengthBounds p hp).1 (hLengthBounds p hp).2).2)
      (fun p hp i => by
        have hi := hPartSize p hp i
        simp only [innerFn, dite_eq_left hi]
        exact hInnerNorm _ hi.1 hi.2)
      (fun p hp i => by
        have hi := hPartSize p hp i
        simp only [innerFn, outerFn, dite_eq_left hi]
        exact hDir11 _ hi.1 hi.2)
      (fun p hp S hS => by
        have hm := hLengthBounds p hp
        have hNotAll : ¬ ∀ k : Fin p.length, k ∈ S := fun h => hS (Finset.eq_univ_iff_forall.mpr h)
        push Not at hNotAll
        obtain ⟨k, hNotS⟩ := hNotAll
        have hkBounds := hPartSize p hp k
        have hx4' := abs_le.mp hx4
        have hRemPt := closureShape_remote_pointwise_le (θ := θ) hα hα₁ V hV_an hV_rem hwLtR.le
          (hwLt96.trans (by norm_num)) hScale (a := x) (d := N / 4) (by positivity) hm.1 hm.2
          (S.piecewise (fun i => innerFn (p.partSize i)) (fun i => outerFn (p.partSize i)))
          ⟨k, fun z hz => by
            simp only [Finset.piecewise, hNotS, ↓reduceIte, outerFn, dite_eq_left hkBounds]
            apply hOuterZero _ hkBounds.1 hkBounds.2
            exact abs_le.mpr ⟨by linarith only [hz.1, hx4'.1], by linarith only [hz.2, hx4'.2]⟩⟩
          ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
        refine hRemPt.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRemRate hKall_pos)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    refine hMain.trans ?_
    have hCard : (parts.card : ℝ) ≤
        max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) := by
      have hSubCard : parts.card ≤ (Finset.univ : Finset (OrderedFinpartition j)).card :=
        Finset.card_le_univ _
      exact (Nat.cast_le.mpr hSubCard).trans (hNpart j hj2 hj5)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity)) hKall_pos)
      (pow_nonneg hu.1 _)
  have hLinearDirBound : ∀ x ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |((fderiv ℝ G w) (iteratedDeriv j orbit 0)).onReal x| ≤
        Kall * (C_dir + 1) * (1 + MD) ^ pstar * u ^ j := by
    intro x hxK j hj1 hj4
    have hx4 : |x| ≤ N / 4 := (abs_lt.mpr ⟨by linarith only [hxK.1], by linarith only [hxK.2]⟩).le
    rw [hDirSplit j hj1 hj4, map_add]
    have hIn : |((fderiv ℝ G w) (innerDir j)).onReal x| ≤
        (Kall * (1 + MD) ^ pstar) * (C_dir * u ^ j) := by
      refine (LineHolderProfile.abs_apply_le _ x).trans ?_
      have hOp := (ContinuousLinearMap.le_opNorm (fderiv ℝ G w) (innerDir j)).trans
        (mul_le_mul ((show ‖fderiv ℝ G w‖ ≤ Kall * (1 + MD) ^ pstar by
          simpa only [norm_iteratedFDeriv_one] using (hG_at 1 le_rfl (by decide)).2))
          (hInnerNorm j hj1 hj4) (norm_nonneg _) hKall_pos)
      exact hOp
    have hOut : |((fderiv ℝ G w) (outerDir j)).onReal x| ≤
        Kall * (1 + MD) ^ pstar * u ^ j := by
      have hx4' := abs_le.mp hx4
      have hRem1 := closureShape_remote_pointwise_le (θ := θ) hα hα₁ V hV_an hV_rem hwLtR.le
        (hwLt96.trans (by norm_num)) hScale (a := x) (d := N / 4) (by positivity) le_rfl (by decide)
        (fun _ => outerDir j)
        ⟨0, fun z hz => by
          apply hOuterZero j hj1 hj4 z
          exact abs_le.mpr ⟨by linarith only [hz.1, hx4'.1], by linarith only [hz.2, hx4'.2]⟩⟩
        ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
      have hF1 : |(fderiv ℝ G w (outerDir j)).onReal x| =
          |(iteratedFDeriv ℝ 1 G w (fun _ => outerDir j)).onReal x| := by
        simp only [iteratedFDeriv_one_apply]
      rw [hF1]
      refine hRem1.trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      have hOutU : Real.exp (-cstar * (N / 4)) * ‖outerDir j‖ ≤ u ^ j := by
        calc
          Real.exp (-cstar * (N / 4)) * ‖outerDir j‖
              ≤ u ^ (10 : ℕ) * 1 := mul_le_mul hRemRate (hDir11 j hj1 hj4).2 (norm_nonneg _) (pow_nonneg hu.1 _)
          _ = u ^ (10 : ℕ) := mul_one _
          _ ≤ u ^ j := pow_le_pow_of_le_one hu.1 hu.2 (by omega)
      rw [mul_assoc (Kall * (1 + MD) ^ pstar)]
      exact mul_le_mul_of_nonneg_left hOutU hKall_pos
    calc
      |((fderiv ℝ G w) (innerDir j) + (fderiv ℝ G w) (outerDir j)).onReal x|
          = |((fderiv ℝ G w) (innerDir j)).onReal x + ((fderiv ℝ G w) (outerDir j)).onReal x| := rfl
      _ ≤ |((fderiv ℝ G w) (innerDir j)).onReal x| + |((fderiv ℝ G w) (outerDir j)).onReal x| :=
          abs_add_le _ _
      _ ≤ (Kall * (1 + MD) ^ pstar) * (C_dir * u ^ j) + Kall * (1 + MD) ^ pstar * u ^ j :=
          add_le_add hIn hOut
      _ = Kall * (C_dir + 1) * (1 + MD) ^ pstar * u ^ j := by ring
  have hContShape : ∀ x ∈ K, ContDiffAt ℝ 5 g_shape x := fun x _ =>
    contDiffAt_of_translatedShapeEval (LineHolderProfile.eval (k := 1) (α := α))
      hOrb0 (hG_at 5 (by decide) le_rfl).1 ((hOrbSmooth 5 0 (by norm_num)).of_le le_rfl) (hEvalGerm x)
  refine ⟨fun x hx => (hContShape x hx).of_le (by norm_num), ?_, ?_, ?_⟩
  · intro x hx
    have hJetG : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j g_shape x| ≤ P_g0 * (1 + MD) ^ pstar * u ^ j := by
      intro j hj1 hj4
      have hjPos : 0 < j := by omega
      rw [iteratedDeriv_closure_eq_top_add_partitions hjPos
        (LineHolderProfile.eval (k := 1) (α := α)) hOrb0
        (hG_at j hj1 (hj4.trans (by decide))).1 ((hOrbSmooth j 0 (by norm_num)).of_le le_rfl) hEvalGerm x]
      have hLinJ := hLinearDirBound x hx j hj1 hj4
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · rw [chainRemainder_one_eq_zero, map_zero, add_zero]
        refine hLinJ.trans ?_
        have hPg : Kall * (C_dir + 1) ≤ P_g0 := by
          have hNN : 0 ≤ max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ 5 * Kall + 4 * Kall * C_dir ^ 2 := by positivity
          linarith only [hPg0, hNN]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPg h1MD0) (pow_nonneg hu.1 _)
      · have hPartJ := hPartBound x hx j hj2 (hj4.trans (by decide))
        have hCardPow : (2 * C_dir) ^ j ≤ (2 * C_dir) ^ 5 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hPartJ' : |(chainRemainder hjPos G orbit 0).onReal x| ≤
            max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ 5 * Kall * (1 + MD) ^ pstar * u ^ j := by
          refine hPartJ.trans ?_
          have h1 : max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ j ≤
              max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ 5 :=
            mul_le_mul_of_nonneg_left hCardPow (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hKall_pos) (pow_nonneg hu.1 j)
          linarith only [h2]
        refine (abs_add_le _ _).trans ((add_le_add hLinJ hPartJ').trans ?_)
        have hSumPg : Kall * (C_dir + 1) +
            max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ 5 * Kall ≤ P_g0 := by
          have hNN : 0 ≤ 4 * Kall * C_dir ^ 2 := by positivity
          linarith only [hPg0, hNN]
        have hFin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSumPg h1MD0) (pow_nonneg hu.1 j)
        linarith only [hFin]
    let top := fun z : ℝ => (fderiv ℝ G w vFull).onReal z
    let r₅ : ℝ := (chainRemainder (by decide : 0 < 5) G orbit 0).onReal x -
      (((fderiv ℝ (fderiv ℝ G) w) (iteratedDeriv 1 orbit 0)) (iteratedDeriv 4 orbit 0)).onReal x
    have hTopDeriv : HasDerivAt top (iteratedDeriv 5 g_shape x - r₅) x := by
      have hT := hasDerivAt_topShapeTerm (LineHolderProfile.eval (k := 1) (α := α))
        hOrb0 (hG_at 2 (by decide) (by decide)).1 ((hOrbSmooth 5 0 (by norm_num)).of_le le_rfl)
        (hTopGerm x)
      have hId5 := iteratedDeriv_closure_eq_top_add_partitions (by decide : 0 < 5)
        (LineHolderProfile.eval (k := 1) (α := α)) hOrb0 (hG_at 5 (by decide) le_rfl).1
        ((hOrbSmooth 5 0 (by norm_num)).of_le le_rfl) hEvalGerm x
      refine hT.congr_deriv ?_
      change (((fderiv ℝ (fderiv ℝ G) w) (iteratedDeriv 1 orbit 0)) (iteratedDeriv 4 orbit 0)).onReal x +
          ((fderiv ℝ G w) (iteratedDeriv 5 orbit 0)).onReal x = iteratedDeriv 5 g_shape x - r₅
      rw [hId5]
      change (((fderiv ℝ (fderiv ℝ G) w) (iteratedDeriv 1 orbit 0)) (iteratedDeriv 4 orbit 0)).onReal x +
          ((fderiv ℝ G w) (iteratedDeriv 5 orbit 0)).onReal x =
        ((fderiv ℝ G w) (iteratedDeriv 5 orbit 0)).onReal x +
          (chainRemainder (by decide : 0 < 5) G orbit 0).onReal x - r₅
      dsimp only [r₅]
      ring
    have hR4 : |iteratedDeriv 4 g_shape x - top x| ≤ P_g0 * (1 + MD) ^ pstar * u ^ (4 : ℕ) := by
      rw [iteratedDeriv_closure_eq_top_add_partitions (by decide : 0 < 4)
        (LineHolderProfile.eval (k := 1) (α := α)) hOrb0 (hG_at 4 (by decide) (by decide)).1
        ((hOrbSmooth 4 0 (by norm_num)).of_le le_rfl) hEvalGerm x]
      have hCancel : (LineHolderProfile.eval (k := 1) (α := α) x) ((fderiv ℝ G w) (iteratedDeriv 4 orbit 0)) +
          (LineHolderProfile.eval (k := 1) (α := α) x) (chainRemainder (by decide : 0 < 4) G orbit 0) - top x =
          (chainRemainder (by decide : 0 < 4) G orbit 0).onReal x := by
        change ((fderiv ℝ G w) (iteratedDeriv 4 orbit 0)).onReal x +
            (chainRemainder (by decide : 0 < 4) G orbit 0).onReal x - top x =
          (chainRemainder (by decide : 0 < 4) G orbit 0).onReal x
        dsimp only [top, vFull]
        ring
      rw [hCancel]
      refine (hPartBound x hx 4 (by decide) (by decide)).trans ?_
      have hCardPow : (2 * C_dir) ^ (4 : ℕ) ≤ (2 * C_dir) ^ (5 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by decide)
      have hBoundPg : max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
          (2 * C_dir) ^ (4 : ℕ) * Kall ≤ P_g0 := by
        have h1 : max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
            (2 * C_dir) ^ (4 : ℕ) * Kall ≤
            max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
              (2 * C_dir) ^ (5 : ℕ) * Kall :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardPow (by positivity)) (zero_le_one.trans hKall3)
        have hNN : 0 ≤ Kall * (C_dir + 1) := by positivity
        have hNN2 : 0 ≤ 4 * Kall * C_dir ^ 2 := by positivity
        linarith only [h1, hPg0, hNN, hNN2]
      calc
        max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
            (2 * C_dir) ^ (4 : ℕ) * (Kall * (1 + MD) ^ pstar) * u ^ (4 : ℕ)
            = (max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
                (2 * C_dir) ^ (4 : ℕ) * Kall) * (1 + MD) ^ pstar * u ^ (4 : ℕ) := by ring
        _ ≤ P_g0 * (1 + MD) ^ pstar * u ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBoundPg h1MD0)
              (pow_nonneg hu.1 _)
    have hR5 : |r₅| ≤ P_g0 * (1 + MD) ^ pstar * u ^ (5 : ℕ) := by
      have hP5 := hPartBound x hx 5 (by decide) le_rfl
      let D := (LineHolderProfile.eval (k := 1) (α := α) x).compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 G w)
      let in2 : Fin 2 → WindowPerturbation α MD := Fin.cons (innerDir 1) fun _ => innerDir 4
      let out2 : Fin 2 → WindowPerturbation α MD := Fin.cons (outerDir 1) fun _ => outerDir 4
      have hDNorm : ‖D‖ ≤ Kall * (1 + MD) ^ pstar := by
        have hEvalN : ‖LineHolderProfile.eval (k := 1) (α := α) x‖ ≤ 1 := eval_norm_le_one x
        have hG2N : ‖iteratedFDeriv ℝ 2 G w‖ ≤ Kall * (1 + MD) ^ pstar :=
          (hG_at 2 (by decide) (by decide)).2
        calc
          ‖D‖ ≤ ‖LineHolderProfile.eval (k := 1) (α := α) x‖ * ‖iteratedFDeriv ℝ 2 G w‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * (Kall * (1 + MD) ^ pstar) :=
              mul_le_mul hEvalN hG2N (norm_nonneg (iteratedFDeriv ℝ 2 G w)) zero_le_one
          _ = Kall * (1 + MD) ^ pstar := one_mul _
      have hIn0 : ‖in2 0‖ ≤ C_dir * u := by
        rw [show in2 0 = innerDir 1 from Fin.cons_zero _ _]
        simpa only [pow_one] using hInnerNorm 1 le_rfl (by decide)
      have hIn1 : ‖in2 1‖ ≤ C_dir * u ^ (4 : ℕ) := by
        rw [show in2 1 = innerDir 4 from Fin.cons_succ _ _ 0]
        exact hInnerNorm 4 (by decide) le_rfl
      have hMix := norm_mixed_partition_le D in2 out2 hu hCdir hDNorm hIn0 hIn1
        (fun i => by
          fin_cases i
          · change ‖in2 0‖ ≤ 1 ∧ ‖out2 0‖ ≤ 1
            rw [show in2 0 = innerDir 1 from Fin.cons_zero _ _,
                show out2 0 = outerDir 1 from Fin.cons_zero _ _]
            exact hDir11 1 le_rfl (by decide)
          · change ‖in2 1‖ ≤ 1 ∧ ‖out2 1‖ ≤ 1
            rw [show in2 1 = innerDir 4 from Fin.cons_succ _ _ 0,
                show out2 1 = outerDir 4 from Fin.cons_succ _ _ 0]
            exact hDir11 4 (by decide) le_rfl)
        (fun S hS => by
          have hNotAll : ¬ ∀ k : Fin 2, k ∈ S := fun h => hS (Finset.eq_univ_iff_forall.mpr h)
          push Not at hNotAll
          obtain ⟨k, hNotS⟩ := hNotAll
          have hx4 : |x| ≤ N / 4 := (abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).le
          have hx4' := abs_le.mp hx4
          have hKzero : ∀ z ∈ Icc (x - N / 4) (x + N / 4), (S.piecewise in2 out2 k).onReal z = 0 := by
            intro z hz
            simp only [Finset.piecewise, hNotS, ↓reduceIte]
            have hzN2 : |z| ≤ N / 2 := abs_le.mpr ⟨by linarith only [hz.1, hx4'.1], by linarith only [hz.2, hx4'.2]⟩
            fin_cases k
            · change (out2 0).onReal z = 0
              rw [show out2 0 = outerDir 1 from Fin.cons_zero _ _]
              exact hOuterZero 1 le_rfl (by decide) z hzN2
            · change (out2 1).onReal z = 0
              rw [show out2 1 = outerDir 4 from Fin.cons_succ _ _ 0]
              exact hOuterZero 4 (by decide) le_rfl z hzN2
          have hRem2 := closureShape_remote_pointwise_le (θ := θ) hα hα₁ V hV_an hV_rem hwLtR.le
            (hwLt96.trans (by norm_num)) hScale (a := x) (d := N / 4) (by positivity)
            (by decide) (by decide) (S.piecewise in2 out2) ⟨k, hKzero⟩
            ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
          have hDEq : ‖D (S.piecewise in2 out2)‖ =
              |(iteratedFDeriv ℝ 2 G w (S.piecewise in2 out2)).onReal x| := rfl
          rw [hDEq]
          exact hRem2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRemRate hKall_pos) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      have hMixEq : D (in2 + out2) =
          (((fderiv ℝ (fderiv ℝ G) w) (iteratedDeriv 1 orbit 0)) (iteratedDeriv 4 orbit 0)).onReal x := by
        have hSum : in2 + out2 = Fin.cons (iteratedDeriv 1 orbit 0) fun _ : Fin 1 => iteratedDeriv 4 orbit 0 := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · dsimp only [in2, out2]
            rw [Pi.add_apply]
            simp only [Fin.cons_zero]
            exact (hDirSplit 1 le_rfl (by decide)).symm
          · dsimp only [in2, out2]
            rw [Pi.add_apply]
            simp only [Fin.cons_succ]
            exact (hDirSplit 4 (by decide) le_rfl).symm
        change (iteratedFDeriv ℝ 2 G w (in2 + out2)).onReal x = _
        rw [hSum, fderiv_fderiv_eq_two_directions]
      have hMixAbs : |(((fderiv ℝ (fderiv ℝ G) w) (iteratedDeriv 1 orbit 0)) (iteratedDeriv 4 orbit 0)).onReal x| ≤
          4 * (Kall * (1 + MD) ^ pstar) * C_dir ^ 2 * u ^ (5 : ℕ) := by
        simpa only [hMixEq, Real.norm_eq_abs] using hMix
      refine (abs_sub _ _).trans ((add_le_add hP5 hMixAbs).trans ?_)
      have hNN : 0 ≤ Kall * (C_dir + 1) := by positivity
      have hSum : max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5)))) *
          (2 * C_dir) ^ (5 : ℕ) * Kall + 4 * Kall * C_dir ^ 2 ≤ P_g0 := by
        linarith only [hPg0, hNN]
      have hFin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum h1MD0) (pow_nonneg hu.1 5)
      linarith only [hFin]
    obtain ⟨d, hd, hdBound⟩ := hasDerivAt_lowerFrameTerms isOpen_Ioo hx hbSmooth hbPos (hbBand x hx)
      hContShape huPos (by positivity) (hbJet x hx) hJetG hTopDeriv hR4 hR5
    have hLowEq : d = deriv (fun z => frameOperator b g_shape z - b z ^ (3 : ℕ) * (fderiv ℝ G w vFull).onReal z) x :=
      hd.deriv.symm
    refine ⟨by simpa only [hLowEq] using hd, ?_⟩
    rw [← hLowEq]
    refine hdBound.trans ?_
    have hCNum : (12 * (1 : ℝ) + 8 + 6 * (8 * (1 : ℝ) ^ (3 : ℕ) + 58 * (1 : ℝ) ^ (2 : ℕ) + 48 * 1)) = 704 := by
      norm_num
    rw [hCNum]
    calc
      704 * (P_g0 * (1 + MD) ^ pstar) * u ^ (5 : ℕ)
          = (704 * P_g0) * (1 + MD) ^ pstar * u ^ (5 : ℕ) := by ring
      _ ≤ A_comp * (1 + MD) ^ (pstar + 1) * u ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hA1 h1MD_lt (Real.rpow_nonneg (by linarith) pstar) (by positivity))
            (pow_nonneg hu.1 _)
  · have hSmallRem : Pstar * Real.exp (-cstar * (N / 2)) ≤ (1 : ℝ) * u ^ (8 : ℕ) := by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hRemHalf hPstar).trans hEighth
    have hVRem4 := hV_rem w hwLtR.le 0 (N / 2) (by positivity) 1 le_rfl (by decide) (fun _ => outerDir 4)
      ⟨0, fun z hz => hOuterZero 4 (by decide) le_rfl z (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)⟩
    have hRem := remote_top_closure_holderBound (θ := θ) hα.le hα₁.le
      (show -(N / 2) / 2 ≤ (N / 2) / 2 by linarith only [hN])
      (hwLt96.trans (by norm_num)) (hV_an w hwLtR.le).contDiffAt (outerDir 4)
      (fun z hz => hOuterZero 4 (by decide) le_rfl z (abs_le.mpr ⟨by linarith only [hz.1, hN], by linarith only [hz.2, hN]⟩))
      hPstar (Real.exp_pos _).le (hDir11 4 (by decide) le_rfl).2 hSmallRem
      (by
        simpa only [zero_sub, zero_add, neg_div, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, pow_one, iteratedFDeriv_one_apply] using hVRem4)
    have hSubIoo : Ioo (-N / 4) (N / 4) ⊆ Icc (-(N / 2) / 2) ((N / 2) / 2) := fun z hz =>
      ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hWeak : 6 * ((1 : ℝ) * u ^ (8 : ℕ)) ≤ A_comp * u ^ (8 : ℕ) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hA3 (pow_nonneg hu.1 8)
    exact (hRem.mono hSubIoo).weaken hWeak hWeak
  · have hrM0 : 0 ≤ rM / 4 := (lt_of_le_of_lt (norm_nonneg w) hwLtR).le
    have hSegBall : segment ℝ (0 : WindowPerturbation α MD) w ⊆ Metric.closedBall 0 (rM / 4) :=
      (convex_closedBall (0 : WindowPerturbation α MD) (rM / 4)).segment_subset
        (Metric.mem_closedBall_self hrM0) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hwLtR.le)
    have hTopV := norm_topVariation_graded (p := pstar) (u := u) (A := C_dir) (B := C_dir) (K := Kall)
      hα.le hα₁.le G P w (innerDir 4) hMD0 hu.1 (zero_le_one.trans hCdir)
      (zero_le_one.trans hKall3) (hwLt96.le.trans (by norm_num)) hW_bound (hInnerNorm 4 (by decide) le_rfl)
      hCylinder (hG_at 1 le_rfl (by decide)).2
      (hP_norm.trans (le_mul_of_one_le_right (zero_le_one.trans hKall3) h1MD))
      (fun z hz => by
        have hzNormR : ‖z‖ ≤ rM / 4 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hSegBall hz
        have hzNorm96 : ‖z‖ ≤ 1 / 96 := by
          have hzSeg : ‖z‖ ≤ ‖w‖ := by
            rw [segment_eq_image] at hz
            rcases hz with ⟨t, ht, rfl⟩
            simp only [zero_add, smul_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg w) ht.2
          exact hzSeg.trans hwLt96.le
        exact (closureShape_analytic_bounds_on_closedBall hα.le hα₁.le V hV_an hV_bound hθ hPstar hKall1
          hzNormR hzNorm96 (by decide) (by decide)).1)
      (fun z hz => by
        have hzNormR : ‖z‖ ≤ rM / 4 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hSegBall hz
        have hzNorm96 : ‖z‖ ≤ 1 / 96 := by
          have hzSeg : ‖z‖ ≤ ‖w‖ := by
            rw [segment_eq_image] at hz
            rcases hz with ⟨t, ht, rfl⟩
            simp only [zero_add, smul_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg w) ht.2
          exact hzSeg.trans hwLt96.le
        exact (closureShape_analytic_bounds_on_closedBall hα.le hα₁.le V hV_an hV_bound hθ hPstar hKall1
          hzNormR hzNorm96 (by decide) (by decide)).2)
    refine hTopV.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA2 (Real.rpow_nonneg (by linarith only [hMD0] : 0 ≤ 1 + MD) (pstar + 1)))
      (pow_nonneg hu.1 _)

/-- Lemma D.2 (`famp:freeze`) deduced from Proposition C.1, the single-slice Lemma C.6
comparison estimate, and proved Lemma C.3 uniqueness and single-slice Lemma F.3 window estimates. -/
theorem of_inputs
    (hC1 : AppC.Prop01Statement.statement)
    (hC6 : AppC.Lemma06SliceStatement.statement) :
    AppD.Lemma02Statement.statement := by
  intro α omega κ C C₄ C₅ Cσ hα hα₁ hω hω₁ hκ hC hC4 hC5 hCσ
  obtain ⟨c₀, hc₀, Cstar, hCstar, pstar, hpstar, cstar, hcstar, hProp01⟩ :=
    hC1 (3 / 2) α 3 (by norm_num) hα hα₁ (by norm_num)
  obtain ⟨CF3, hCF3, KE, hKE, hF3_eps⟩ := AppF.Lemma03.result hα hα₁ hω hω₁ hC hC4
  obtain ⟨εF3, hεF3, hF3_slice⟩ := hF3_eps hCσ
  obtain ⟨CC3, _, hLemma03⟩ := AppC.Lemma03.result
  obtain ⟨θC6, hθC6_0, hθC6_1, δ₀, hδ₀, hC6_m⟩ := hC6
  obtain ⟨CC6, hCC6, hC6_slice⟩ := hC6_m 4 α 2 le_rfl (by norm_num) hα
  obtain ⟨CA, hCA, hCyOp⟩ := exists_cylinderAngular_oneJet_operator (K := 3 / 2) (α := α)
    (by norm_num) hα hα₁
  obtain ⟨dKernel, hdKernel, CKern, hCKern, hTailBound⟩ :=
    exists_exteriorFourthJet_multiplier_eighthPower
  obtain ⟨Ktr, hKtr, hTr⟩ := exists_graded_localized_translation 1 (by norm_num)
  let c₁ : ℝ := (1 / 48) * Real.log (1 / θC6)
  have hc₁ : 0 < c₁ := mul_pos (by norm_num) (Real.log_pos (one_lt_one_div hθC6_0 hθC6_1))
  obtain ⟨M₂_raw, hM₂_pos, hRate1_raw, hRateR_raw, hRateK_raw⟩ :=
    exists_frame_width_coefficient hc₁ (half_pos hcstar) hdKernel
  let M₂ : ℝ := max M₂_raw 1
  have hM₂ : 1 ≤ M₂ := le_max_right _ _
  have hM₂_pos' : 0 < M₂ := (by norm_num : (0 : ℝ) < 1).trans_le hM₂
  have hRate1 : 8 ≤ c₁ * M₂ := hRate1_raw.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc₁.le)
  have hRateR : 10 ≤ (cstar / 64) * M₂ := by
    have hEq : (cstar / 2) / 32 = cstar / 64 := by ring
    rw [hEq] at hRateR_raw
    exact hRateR_raw.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have hRateK : 10 ≤ (dKernel / 16) * M₂ :=
    hRateK_raw.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  let C_dir : ℝ := max 1 Ktr
  have hCdir1 : 1 ≤ C_dir := le_max_left _ _
  let P_base : ℝ := Cstar * (2 : ℝ) ^ pstar
  have hPbase : 0 < P_base := mul_pos hCstar (Real.rpow_pos_of_pos (by norm_num) _)
  let Kall : ℝ := max ((3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) + 6 * P_base) (max (6 * CA + 9) 1)
  have hKall1 : (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) + 6 * P_base ≤ Kall := le_max_left _ _
  have hKall2 : 6 * CA + 9 ≤ Kall := (le_max_left _ _).trans (le_max_right _ _)
  have hKall3 : 1 ≤ Kall := (le_max_right _ _).trans (le_max_right _ _)
  let Npart : ℝ := max 1 (max (cardPart 2) (max (cardPart 3) (max (cardPart 4) (cardPart 5))))
  let P_g0 : ℝ := max (Kall * (C_dir + 1) + Npart * (2 * C_dir) ^ 5 * Kall + 4 * Kall * C_dir ^ 2) 1
  have hPg0 : Kall * (C_dir + 1) + Npart * (2 * C_dir) ^ 5 * Kall + 4 * Kall * C_dir ^ 2 ≤ P_g0 :=
    le_max_left _ _
  let A_comp : ℝ :=
    max (704 * P_g0) (max ((2 * 128 * 16771 + 1) * Kall * C_dir * C_dir) (max 6 (CKern * C)))
  have hA1 : 704 * P_g0 ≤ A_comp := le_max_left _ _
  have hA2 : (2 * 128 * 16771 + 1) * Kall * C_dir * C_dir ≤ A_comp :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : 6 ≤ A_comp := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA4 : CKern * C ≤ A_comp :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let CD : ℝ := max (3 * (1 + 96 * 8 ^ 3 + (1 + 4 * 8 ^ 3) * A_comp)) 1
  have hCD : 0 < CD := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _)
  let D_tr : ℝ := 64 * (2 * C₅) ^ (4 + α)
  let C_tr : ℝ := 2 * C_dir
  let c₀_tr : ℝ := c₀ * (2 : ℝ) ^ (-(3 / 2 : ℝ))
  let A_tr : ℝ := max 1 P_base
  let CRem : ℝ := 2 * 6 * (1 + 32 * 8) * CC6 * (1 + 3 / 2) * (1 + KE)
  obtain ⟨u_frame, huFramePos, hFrame⟩ := exists_frame_threshold (CRem := CRem) hα (by positivity : 0 ≤ C_tr)
    (by positivity : 0 ≤ D_tr) (mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) hM₂_pos'
    (by positivity : 0 ≤ A_tr) hpstar hc₁ hRate1 (by positivity : 0 ≤ cstar / 64) hRateR
    (by positivity : 0 ≤ dKernel / 16) hRateK
  let u_width : ℝ := (1 / (8 * (4 * M₂ + 3))) ^ (2 : ℕ)
  let u_c6 : ℝ := (δ₀ / (4 * M₂ + 1)) ^ (2 : ℕ)
  let u_thresh : ℝ := min u_frame (min u_width u_c6)
  have huThreshPos : 0 < u_thresh :=
    lt_min huFramePos (lt_min (pow_pos (div_pos one_pos (by positivity)) _)
      (pow_pos (div_pos hδ₀ (by positivity)) _))
  let ε₀ : ℝ := min εF3 (min (u_thresh / (CF3 * Cσ)) (1 / (C₅ * Cσ)))
  have hε₀ : 0 < ε₀ :=
    lt_min hεF3 (lt_min (div_pos huThreshPos (mul_pos (by linarith) hCσ)) (div_pos one_pos (mul_pos (by linarith) hCσ)))
  refine ⟨CF3, (by linarith : (1 : ℝ) ≤ CF3), M₂, hM₂, pstar, hpstar, CD, hCD, ε₀, hε₀, ?_⟩
  intro L hL S Z ε hεPos hεLe hHyp s₁ s₂ MD z₁ H₁ θ u hMDLow hMDHigh N τ hτ
  have hSInf : ContDiff ℝ ∞ (liftCircle L S.h) := hHyp.smoothInf
  obtain ⟨Ziso, hZiso, hZ4, hH4⟩ := slice_volumeLabel_iso_and_contDiff S Z hSInf hHyp.inverseAxial
  obtain ⟨hH₁, hs0, hsτ, hb0, hbInf, hsSmooth4, hbPer, hZHeight, hSLabel⟩ :=
    slice_frame_label S Z Ziso hZiso hHyp.inverseAxial hSInf s₁ s₂
  have hCε0 : 0 ≤ Cσ * ε := mul_nonneg hCσ.le hεPos.le
  have hC5ε1 : C₅ * (Cσ * ε) ≤ 1 := by
    have hLe : ε ≤ 1 / (C₅ * Cσ) := hεLe.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      C₅ * (Cσ * ε) = (C₅ * Cσ) * ε := by ring
      _ ≤ (C₅ * Cσ) * (1 / (C₅ * Cσ)) := mul_le_mul_of_nonneg_left hLe (by positivity)
      _ = 1 := mul_div_cancel₀ _ (mul_ne_zero (by linarith) hCσ.ne')
  have hCε1 : Cσ * ε ≤ 1 := by
    calc
      Cσ * ε ≤ C₅ * (Cσ * ε) := le_mul_of_one_le_left hCε0 hC5
      _ ≤ 1 := hC5ε1
  have huEnvPos : 0 < envelope (Cσ * ε) omega H₁ := by
    unfold envelope
    exact mul_pos (mul_pos hCσ hεPos) (Real.rpow_pos_of_pos (lt_min zero_lt_one hH₁) _)
  have huEnvLe : envelope (Cσ * ε) omega H₁ ≤ Cσ * ε := by
    unfold envelope
    exact mul_le_of_le_one_right hCε0 (Real.rpow_le_one (le_min zero_le_one hH₁.le) (min_le_left _ _) hω.le)
  have huPos : 0 < u := mul_pos (by linarith) huEnvPos
  have huLeThresh : u ≤ u_thresh := by
    have hLe : ε ≤ u_thresh / (CF3 * Cσ) := hεLe.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      u = CF3 * envelope (Cσ * ε) omega H₁ := rfl
      _ ≤ CF3 * (Cσ * ε) := mul_le_mul_of_nonneg_left huEnvLe (by linarith)
      _ = (CF3 * Cσ) * ε := by ring
      _ ≤ (CF3 * Cσ) * (u_thresh / (CF3 * Cσ)) := mul_le_mul_of_nonneg_left hLe (by positivity)
      _ = u_thresh := mul_div_cancel₀ _ (mul_ne_zero (by linarith) hCσ.ne')
  have huLeFrame : u ≤ u_frame := huLeThresh.trans (min_le_left _ _)
  obtain ⟨huOne, hDU, hMD32, hRadiusSmall, hSmall96, hExpRem, hExpKern, hAPower, hLocSmall⟩ :=
    hFrame huPos huLeFrame hMDLow hMDHigh
  have hMD0 : 0 ≤ MD := by linarith only [hMD32]
  have hMD1 : 1 ≤ MD + 1 := by linarith only [hMD32]
  have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨huPos.le, huOne⟩
  have hWidthSmall : (MD + 3) * envelope (Cσ * ε) omega H₁ ≤ 1 / 8 := by
    have hLog : Real.log (1 / u) ≤ 2 / Real.sqrt u := log_inv_le_two_div_sqrt huPos
    have hSqLe : Real.sqrt u ≤ 1 / (8 * (4 * M₂ + 3)) := by
      have huW : u ≤ u_width := huLeThresh.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hSq := Real.sqrt_le_sqrt huW
      dsimp only [u_width] at hSq
      rwa [Real.sqrt_sq (div_pos one_pos (by positivity)).le] at hSq
    have h3 : 3 ≤ 3 / Real.sqrt u := le_div_self (by norm_num) (Real.sqrt_pos.mpr huPos) (Real.sqrt_le_one.mpr huOne)
    have hEnvU : envelope (Cσ * ε) omega H₁ ≤ u := le_mul_of_one_le_left huEnvPos.le (by linarith)
    calc
      (MD + 3) * envelope (Cσ * ε) omega H₁
          ≤ (MD + 3) * u := mul_le_mul_of_nonneg_left hEnvU (by linarith only [hMD32])
      _ ≤ (2 * M₂ * (2 / Real.sqrt u) + 3 / Real.sqrt u) * u := by
            refine mul_le_mul_of_nonneg_right ?_ huPos.le
            have h1 := mul_le_mul_of_nonneg_left hLog (by positivity : 0 ≤ 2 * M₂)
            linarith only [hMDHigh, h1, h3]
      _ = (4 * M₂ + 3) * (u / Real.sqrt u) := by ring
      _ = (4 * M₂ + 3) * Real.sqrt u := by
            rw [show u / Real.sqrt u = Real.sqrt u from by
              rw [div_eq_iff (Real.sqrt_pos.mpr huPos).ne', Real.mul_self_sqrt huPos.le]]
      _ ≤ (4 * M₂ + 3) * (1 / (8 * (4 * M₂ + 3))) :=
            mul_le_mul_of_nonneg_left hSqLe (by positivity)
      _ = 1 / 8 := by field_simp [(by positivity : 4 * M₂ + 3 ≠ 0)]
  have huMD : u * MD ≤ δ₀ := by
    have hLog : Real.log (1 / u) ≤ 2 / Real.sqrt u := log_inv_le_two_div_sqrt huPos
    have hSqLe : Real.sqrt u ≤ δ₀ / (4 * M₂ + 1) := by
      have huC6 : u ≤ u_c6 := huLeThresh.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hSq := Real.sqrt_le_sqrt huC6
      dsimp only [u_c6] at hSq
      rwa [Real.sqrt_sq (div_pos hδ₀ (by positivity)).le] at hSq
    calc
      u * MD ≤ u * (2 * M₂ * Real.log (1 / u)) := mul_le_mul_of_nonneg_left hMDHigh huPos.le
      _ ≤ u * (2 * M₂ * (2 / Real.sqrt u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog (by positivity)) huPos.le
      _ = (4 * M₂) * (u / Real.sqrt u) := by ring
      _ = (4 * M₂) * Real.sqrt u := by
          rw [show u / Real.sqrt u = Real.sqrt u from by
            rw [div_eq_iff (Real.sqrt_pos.mpr huPos).ne', Real.mul_self_sqrt huPos.le]]
      _ ≤ (4 * M₂ + 1) * Real.sqrt u := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ (4 * M₂ + 1) * (δ₀ / (4 * M₂ + 1)) := mul_le_mul_of_nonneg_left hSqLe (by positivity)
      _ = δ₀ := mul_div_cancel₀ _ (by positivity)
  have hF3Hyp : AppF.Lemma03Statement.SliceHypotheses S α omega C C₄ Cσ z₁ H₁ MD ε :=
    ⟨hH₁, hHyp.tension_ratio, hHyp.first_jet, hHyp.jets, hHyp.fourth_modulus,
      by change liftCircle L S.h (z₁ + H₁ * 0) / H₁ ∈ Icc (3 / 4 : ℝ) (5 / 4)
         rw [mul_zero, add_zero, div_self hH₁.ne']; constructor <;> norm_num,
      by linarith only [hMD32], hWidthSmall⟩
  let c : ℝ := S02.Prop01.meanVelocity (fun q _ => liftCircle L S.h q)
    (S02.Prop01.flux (fun _ => S.h) fun _ => S.v) z₁ 0
  have hF3Concl := hF3_slice hL.out S z₁ H₁ MD ε c hεPos (hεLe.trans (min_le_left _ _)) hF3Hyp
  rcases hF3Concl with ⟨hbBand, hbDeriv, hbMod, hbStrain⟩
  let b : ℝ → ℝ := radiusFrame (liftCircle L S.h) z₁ H₁
  let u_win : Cartesian → Cartesian := windowVelocity S.v z₁ H₁ c
  have hθBand : θ ∈ Ioo (0 : ℝ) (3 / 2) := hHyp.tension_ratio z₁
  have hθAbs : |θ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith only [hθBand.1], hθBand.2.le⟩
  have hbHigh : ∀ x, |x| ≤ MD → ∀ j ∈ Icc (5 : ℕ) 7, |iteratedDeriv j b x| ≤ D_tr * u ^ (4 + α) :=
    frame_graded_high_bounds S hSInf ⟨hα, hα₁⟩ ⟨hω.le, hω₁.le⟩ hκ hC5 hCε0 hH₁ hC5ε1
      (le_mul_of_one_le_left huEnvPos.le (by linarith)) hHyp.graded_jets hbBand
  obtain ⟨w, orbit, hwEq, hwNorm, hOrb0, hOrbSmooth, hOrbShift, hOrbNorm, hOrb4Shift, hOrbDirs⟩ :=
    hTr (M := MD) (u := u) (α := α) (D := D_tr) (h := b) (by linarith only [hMD32])
      huPos huOne hα.le hα₁.le hDU hb0 hbInf
      (fun x hx j hj1 hj4 => by simpa only [one_mul] using hbDeriv x hx j hj1 hj4)
      (fun x hx j hj5 hj7 => by simpa only [one_mul] using hbHigh x hx j ⟨hj5, hj7⟩)
  have hwR : ‖w‖ ≤ perturbationRadius c₀ (MD + 1) / 4 := by
    have h1 : ‖w‖ ≤ C_dir * (MD * u) :=
      hwNorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (mul_nonneg hMD0 huPos.le))
    have h2 : C_dir * (MD * u) ≤ C_tr * (MD * u) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tr]; linarith only [hCdir1]) (mul_nonneg hMD0 huPos.le)
    have h3 : perturbationRadius c₀_tr MD / 4 ≤ perturbationRadius c₀ (MD + 1) / 4 :=
      div_le_div_of_nonneg_right (perturbationRadius_succ_le hc₀ hMD0) (by norm_num : (0 : ℝ) ≤ 4)
    exact (h1.trans h2).trans (hRadiusSmall.trans h3)
  have hwLtR : ‖w‖ < perturbationRadius c₀ (MD + 1) / 4 := by
    have h1 : ‖w‖ ≤ C_dir * (MD * u) :=
      hwNorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (mul_nonneg hMD0 huPos.le))
    have h2 : C_dir * (MD * u) < C_tr * (MD * u) := by
      have hMU : 0 < MD * u := mul_pos (by linarith only [hMD32]) huPos
      dsimp only [C_tr]
      linarith [mul_pos (zero_lt_one.trans_le hCdir1) hMU]
    have h3 : perturbationRadius c₀_tr MD / 4 ≤ perturbationRadius c₀ (MD + 1) / 4 :=
      div_le_div_of_nonneg_right (perturbationRadius_succ_le hc₀ hMD0) (by norm_num : (0 : ℝ) ≤ 4)
    exact (lt_of_le_of_lt h1 h2).trans_le (hRadiusSmall.trans h3)
  have hwLt96 : ‖w‖ < 1 / 96 := by
    have h1 : ‖w‖ ≤ C_dir * (MD * u) :=
      hwNorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (mul_nonneg hMD0 huPos.le))
    have h2 : C_dir * (MD * u) < C_tr * (MD * u) := by
      have hMU : 0 < MD * u := mul_pos (by linarith only [hMD32]) huPos
      dsimp only [C_tr]
      linarith [mul_pos (zero_lt_one.trans_le hCdir1) hMU]
    exact (lt_of_le_of_lt h1 h2).trans_le hSmall96
  obtain ⟨V, hV1, hV_an, hV_bound, hV_dist, hV_rem⟩ :=
    hProp01 (MD + 1) hMD1 1 (by norm_num) θ hθAbs
  obtain ⟨A_op, hA_norm, hA_dist, hV_diff0, hV_cyl⟩ :=
    exists_fderiv_V_zero_eq_Aop (by unfold perturbationRadius; positivity) V hV_an hV_dist hCyOp hθAbs
  let G := closureShape hα.le hα₁.le θ V
  let P := frozenClosure hα.le hα₁.le θ A_op
  have hP_norm : ‖P‖ ≤ Kall := by
    refine (norm_frozenClosure_le hα.le hα₁.le θ A_op).trans ?_
    have h6 : 6 * ‖A_op‖ ≤ 6 * CA := mul_le_mul_of_nonneg_left hA_norm (by norm_num)
    have hT : |θ| * 6 ≤ 9 := by linarith only [hθAbs]
    linarith only [h6, hT, hKall2]
  have hCylG : fderiv ℝ G 0 = P.comp (lineSupportedHolderSubmodule 2 α (MD + 1)).subtypeL :=
    fderiv_closureShape_atCylinder hα.le hα₁.le θ V A_op hV_diff0 hV_cyl
  obtain ⟨a₄, ha₄⟩ := exists_frameFourthJet_lineHolderProfile hL.out hH₁ hα.le hα₁.le hSInf
    (liftCircle_periodic S.h)
  let Pa₄ := P a₄
  refine ⟨a₄, Pa₄, ?_, ?_, ?_⟩
  · funext x
    rw [ha₄]
    have hJ := frame_jet_of_contDiff (h := liftCircle L S.h) (Z := z₁) (ρ := H₁) (j := 4)
      (hSInf.of_le (by norm_num : (4 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hH₁ (by norm_num) x
    simpa only [jet, Nat.reduceSub] using hJ
  · exact frozenClosure_distribution hα.le hα₁.le ⟨hθBand.1.le, hθBand.2.le⟩ A_op hA_dist a₄
  · have hNpos : 0 < N := by dsimp only [N]; linarith only [hMD32]
    have hAdm := localization_interval_admissible hMD32
    have hSeg := pair_segment_in_frame hNpos hτ
    let K : Set ℝ := Ioo (-N / 4) (N / 4)
    have hKsubMD : ∀ x ∈ K, |x| ≤ MD := fun x hx =>
      ((abs_lt (a := x) (b := N / 4)).mpr ⟨by rw [← neg_div]; exact hx.1, hx.2⟩).le.trans
        (by dsimp only [N]; linarith only [hMD32])
    have hKsubHalf : ∀ x ∈ K, |x| < MD / 2 := fun x hx =>
      ((abs_lt (a := x) (b := N / 4)).mpr ⟨by rw [← neg_div]; exact hx.1, hx.2⟩).trans
        (by dsimp only [N]; linarith only [hMD32])
    have hbPosK : ∀ x ∈ K, b x ≠ 0 := fun x hx =>
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hbBand x (hKsubMD x hx)).1).ne'
    have hbPosStrictK : ∀ x ∈ K, 0 < b x := fun x hx =>
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hbBand x (hKsubMD x hx)).1
    have hbAbsK : ∀ x ∈ K, |b x| ≤ 2 := fun x hx =>
      abs_le.mpr ⟨(by norm_num : -(2 : ℝ) ≤ 1 / 2).trans (hbBand x (hKsubMD x hx)).1,
        (hbBand x (hKsubMD x hx)).2⟩
    have hDU4 : D_tr * u ^ (4 + α) ≤ 1 := by
      have hU4 : u ^ (4 + α) ≤ u ^ α := Real.rpow_le_rpow_of_exponent_ge huPos huOne (by linarith)
      exact (mul_le_mul_of_nonneg_left hU4 (by positivity)).trans hDU
    have hBHolder := frame_holderNormLe ⟨hα, hα₁⟩ huIcc hbInf hAdm.2.1
      (by linarith only [hAdm.2.2.1, hMD32])
      hbBand hbDeriv (fun x hx j hj => (hbHigh x hx j ⟨hj.1, hj.2.trans (by decide)⟩).trans hDU4)
    have hWin : SliceWindow S z₁ H₁ c α u (3 / 2) KE MD :=
      ⟨hα, hα₁, hH₁, huPos, hKE.le, slice_window_disc_mean_zero S z₁ H₁ hH₁,
        hbBand, hbDeriv, hbMod,
        abs_le.mpr ⟨by linarith only [hθBand.1], hθBand.2.le⟩,
        by simpa only [Slice.tension] using hbStrain⟩
    obtain ⟨hC6Rem, hC6Mean⟩ := hC6_slice hL.out S z₁ H₁ c α u (3 / 2) KE MD hWin
      hAdm.1 huMD le_rfl (N / 4) hAdm.2.1 hAdm.2.2.1 hBHolder
    let Q_C6 : ℝ := CC6 * (1 + 3 / 2) * (1 + KE) * MD ^ (7 / 2 : ℝ) *
      Real.exp (-((1 / 48) * Real.log (1 / θC6)) * MD) * u
    have hQnn : 0 ≤ Q_C6 := by positivity
    have hRemJB : JetBounds K 4 α (2 * Q_C6)
        (sliceRemainder b (S.tension / H₁) u_win MD) := by
      have h0 := jetBounds_Ioo_of_holderNormLe_Icc
        (show -(N / 4) < N / 4 by linarith only [hNpos]) hQnn ⟨hα.le, hα₁.le⟩ hC6Rem
      rwa [← neg_div] at h0
    have hMeanJB_disc : JetBounds K 4 α (2 * Q_C6)
        (sectionMean b (sliceVelocityDifference b (S.tension / H₁) u_win MD)) := by
      have h0 := jetBounds_Ioo_of_holderNormLe_Icc
        (show -(N / 4) < N / 4 by linarith only [hNpos]) hQnn ⟨hα.le, hα₁.le⟩ hC6Mean
      rwa [← neg_div] at h0
    let b_loc : ℝ → ℝ := localizedRadius MD b
    have hWindowEq : windowGraph 1 w = b_loc := by
      funext z; simp only [windowGraph, hwEq]; ring
    have hb_loc_eq : b_loc = fun z => 1 + w.onReal z := by
      funext z; rw [hwEq]; ring
    let uSharp : Cartesian → Cartesian := fixedForceVelocity 1 θ b_loc
    have hRegSharp : ∃ pSharp, IsRegularFixedForceSolution 1 θ b_loc uSharp pSharp := by
      obtain ⟨hRegW, _⟩ := hV1 w hwR
      rw [← hb_loc_eq] at hRegW
      dsimp only [uSharp, fixedForceVelocity]
      rw [dite_eq_left hRegW]
      exact hRegW.choose_spec
    obtain ⟨pSharp, hpSharp⟩ := hRegSharp
    obtain ⟨hAxisSharp, hIntSharp⟩ := regularFixedForce_axisymmetric_and_integrable
      (by linarith only [hMD32]) hKsubHalf hbPosStrictK hbInf.continuous hpSharp
    have hAxisWin : CartesianAxisymmetricOn (rampSlab b K) u_win := by
      have hSub : rampSlab b K ⊆ rampSlab b Set.univ := fun p hp => ⟨trivial, hp.2⟩
      intro p hp φ
      -- wait: use `liftField` on `u_win` or note `slice_window_disc_mean_zero` already proved it on univ
      have hClosed : H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁ ∈ liftedClosedTube S.h := by
        have hSCont : Continuous S.h := continuous_coinduced_dom.mpr S.smooth.continuous
        rw [DropFormation.mem_liftedClosedTube_iff_definingFunction_le hSCont S.pos]
        have hp' : ‖(WithLp.toLp 2 ![p 0, p 1] : Transverse)‖ < b (p 2) := hp.2
        have hpB : 0 < b (p 2) := hbPosStrictK (p 2) hp.1
        have hNorm : p 0 ^ 2 + p 1 ^ 2 < b (p 2) ^ 2 := by
          have := (sq_lt_sq₀ (norm_nonneg _) hpB.le).2 hp'
          simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
        have hRad : H₁ * b (p 2) = liftCircle L S.h (z₁ + H₁ * p 2) :=
          (AppF.Lemma03.frame_height hH₁ (p 2)).symm
        change (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 0 ^ 2 +
            (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 1 ^ 2 -
            liftCircle L S.h ((H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 2) ^ 2 ≤ 0
        have hc0 : (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 0 = H₁ * p 0 := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hc1 : (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 1 = H₁ * p 1 := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hc2 : (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) 2 = z₁ + H₁ * p 2 := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
        rw [hc0, hc1, hc2, ← hRad]
        nlinarith only [hNorm, sq_nonneg H₁]
      have hLift := DropFormation.liftField_cartesianAxisymmetricOn S.stokes.axisymmetric _ hClosed φ
      have hRotPt : H₁ • rotateCartesian φ p + EuclideanSpace.single (2 : Fin 3) z₁ =
          rotateCartesian φ (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) := by
        ext i; fin_cases i <;>
          simp [← rotation_real, AppB.Lemma01OrthogonalAction.rotation_apply,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hRotConst : rotateCartesian φ (EuclideanSpace.single (2 : Fin 3) c) =
          EuclideanSpace.single (2 : Fin 3) c := by
        ext i; fin_cases i <;> simp [← rotation_real, AppB.Lemma01OrthogonalAction.rotation_apply]
      simp only [u_win, windowVelocity, hRotPt, hLift]
      rw [← rotation_real φ (liftField L S.v (H₁ • p + EuclideanSpace.single (2 : Fin 3) z₁) -
        EuclideanSpace.single (2 : Fin 3) c),
        (rotation (φ : Real.Angle)).map_sub, rotation_real, rotation_real, hRotConst]
    have hAxisDiff : CartesianAxisymmetricOn (rampSlab b K) (fun p => u_win p - uSharp p) := by
      intro p hp φ
      dsimp only
      rw [hAxisWin p hp φ, hAxisSharp p hp φ, ← rotation_real φ (u_win p - uSharp p),
        (rotation (φ : Real.Angle)).map_sub, rotation_real, rotation_real]
    have hb0' : b 0 = 1 := hb0
    have hMeanJB : JetBounds K 4 α (2 * Q_C6) (sectionAxialMean b (fun p => u_win p - uSharp p)) := by
      have hEqMean : EqOn (sectionAxialMean b (fun p => u_win p - uSharp p))
          (sectionMean b (sliceVelocityDifference b θ u_win MD)) K := by
        intro x hx
        have hEq1 := sectionAxialMean_eq_disc (J := K) hx (hbPosStrictK x hx) hAxisDiff
        unfold sectionMean sliceVelocityDifference sliceSharpRadius
        rw [hb0']
        change sectionAxialMean b (fun p => u_win p - uSharp p) x =
          (∫ y in Metric.ball (0 : Transverse) (b x),
              (u_win (sectionPoint y x) - uSharp (sectionPoint y x)).ofLp 2) /
            (Real.pi * b x ^ 2)
        exact hEq1
      refine ⟨hMeanJB_disc.nonneg, fun x hx => ?_, fun j hj x hx => ?_, fun j hj x hx y hy => ?_⟩
      · have hEv : (sectionAxialMean b (fun p => u_win p - uSharp p)) =ᶠ[𝓝 x]
            sectionMean b (sliceVelocityDifference b θ u_win MD) :=
          eventuallyEq_iff_exists_mem.mpr ⟨K, isOpen_Ioo.mem_nhds hx, hEqMean⟩
        exact (hMeanJB_disc.smooth x hx).congr_of_eventuallyEq hEv
      · have hEv : (sectionAxialMean b (fun p => u_win p - uSharp p)) =ᶠ[𝓝 x]
            sectionMean b (sliceVelocityDifference b θ u_win MD) :=
          eventuallyEq_iff_exists_mem.mpr ⟨K, isOpen_Ioo.mem_nhds hx, hEqMean⟩
        rw [hEv.iteratedDeriv_eq j]
        exact hMeanJB_disc.pointwise j hj x hx
      · have hEvX : (sectionAxialMean b (fun p => u_win p - uSharp p)) =ᶠ[𝓝 x]
            sectionMean b (sliceVelocityDifference b θ u_win MD) :=
          eventuallyEq_iff_exists_mem.mpr ⟨K, isOpen_Ioo.mem_nhds hx, hEqMean⟩
        have hEvY : (sectionAxialMean b (fun p => u_win p - uSharp p)) =ᶠ[𝓝 y]
            sectionMean b (sliceVelocityDifference b θ u_win MD) :=
          eventuallyEq_iff_exists_mem.mpr ⟨K, isOpen_Ioo.mem_nhds hy, hEqMean⟩
        rw [hEvX.iteratedDeriv_eq j, hEvY.iteratedDeriv_eq j]
        exact hMeanJB_disc.increment j hj x hx y hy
    have hRemJB' : JetBounds K 4 α (2 * Q_C6) (kinematicRemainder b u_win uSharp) := by
      have hRemEq : kinematicRemainder b u_win uSharp = sliceRemainder b θ u_win MD := by
        unfold sliceRemainder sliceVelocityDifference sliceSharpRadius
        rw [hb0']
        rfl
      rw [hRemEq]
      exact hRemJB
    have hB6JB : JetBounds K 5 α 8 b := by
      refine (geometry_jetBounds_of_six_jets (convex_Ioo (-N / 4) (N / 4)) (by norm_num : (0 : ℝ) ≤ 2)
        ⟨hα.le, hα₁.le⟩ (fun x _ => (hbInf.of_le (by norm_num : (6 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
        fun j hj x hx => ?_).mono (by norm_num)
      have hxM := hKsubMD x hx
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [iteratedDeriv_zero]
        exact hbAbsK x hx
      · rcases le_or_gt j 4 with hj4 | hj5
        · exact (hbDeriv x hxM j hj1 hj4).trans
            (by rw [show CF3 * envelope (Cσ * ε) omega H₁ = u from rfl]
                exact (pow_le_one₀ huPos.le huOne).trans (by norm_num))
        · exact (hbHigh x hxM j ⟨hj5, hj.trans (by decide)⟩).trans (hDU4.trans (by norm_num))
    have hLocSmall' : 6 * ((2 * Q_C6) + 32 * 8 * (2 * Q_C6)) ≤ u ^ (7 : ℕ) := by
      have hLocEqVal : 6 * (2 * Q_C6 + 32 * 8 * (2 * Q_C6)) =
          CRem * MD ^ (7 / 2 : ℝ) * Real.exp (-c₁ * MD) * u := by
        dsimp only [Q_C6, CRem, c₁]
        ring
      exact hLocEqVal ▸ hLocSmall
    let s : ℝ → ℝ := fun x => Ziso.symm (z₁ + H₁ * x)
    let e_phys : ℝ → ℝ := fun q => sectionError 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) (Z q) 0 /
      liftCircle L S.h (Z q)
    let e_comp : ℝ → ℝ := e_phys ∘ s
    have hECompEq : ∀ x : ℝ, e_comp x = θ / b x - 1 + 6 * reducedGraphVelocity b u_win x := by
      intro x
      change sectionError 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) (Z (s x)) 0 /
        liftCircle L S.h (Z (s x)) = _
      have hZVal : Z (s x) = z₁ + H₁ * x := by
        rw [← hZiso (s x)]
        exact Ziso.apply_symm_apply _
      rw [hZVal]
      exact slice_normalizedSectionError_eq_frame S z₁ H₁ x hH₁
    have hVOpEq : ∀ x ∈ K, (V w).onReal x = reducedGraphVelocity b_loc uSharp x := fun x _ => by
      have hVw := (hV1 w hwR).2
      rw [← hb_loc_eq] at hVw
      rw [hVw]
      rfl
    have hIntWin : ∀ x ∈ K, IntervalIntegrable (fun r => r * u_win (meridianPoint r x) 2) volume 0 (b x) :=
      fun x hx => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (hbPosStrictK x hx).le]
        exact continuousOn_id.mul (slice_window_continuousOn_meridian S z₁ H₁ c x hH₁)
    obtain ⟨hLocEq, hLocJB⟩ := closure_localization_residual (θ := θ) (u := u) hα.le hα₁.le V
      (by linarith only [hMD32]) hKsubHalf (hwLt96.trans (by norm_num)) hWindowEq hVOpEq
      (fun x _ => hECompEq x) hIntWin hIntSharp hB6JB hRemJB' hMeanJB hLocSmall'
    let innerDir : ℕ → WindowPerturbation α MD := fun k =>
      if hk : 1 ≤ k ∧ k ≤ 4 then (hOrbDirs k hk.1 hk.2).choose else 0
    let outerDir : ℕ → WindowPerturbation α MD := fun k =>
      if hk : 1 ≤ k ∧ k ≤ 4 then (hOrbDirs k hk.1 hk.2).choose_spec.choose else 0
    have hPstarLe : Cstar * (1 + (MD + 1)) ^ pstar ≤ P_base * (1 + MD) ^ pstar := by
      have hBase : 1 + (MD + 1) ≤ 2 * (1 + MD) := by linarith
      have hPow : (1 + (MD + 1)) ^ pstar ≤ (2 * (1 + MD)) ^ pstar :=
        Real.rpow_le_rpow (by linarith) hBase hpstar
      rw [Real.mul_rpow (by norm_num) (by linarith)] at hPow
      calc
        Cstar * (1 + (MD + 1)) ^ pstar ≤ Cstar * (2 ^ pstar * (1 + MD) ^ pstar) :=
            mul_le_mul_of_nonneg_left hPow hCstar.le
        _ = P_base * (1 + MD) ^ pstar := by dsimp only [P_base]; ring
    have hKallScaled : (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) + 6 * (Cstar * (1 + (MD + 1)) ^ pstar) ≤
        Kall * (1 + MD) ^ pstar := by
      have h1MD : 1 ≤ (1 + MD) ^ pstar := Real.one_le_rpow (by linarith) hpstar
      have hRec : (3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7) ≤
          ((3 / 2 : ℝ) * (120 * 48 ^ 5 * 2 ^ 7)) * (1 + MD) ^ pstar :=
        le_mul_of_one_le_right (by positivity) h1MD
      have hK := mul_le_mul_of_nonneg_right hKall1
        (Real.rpow_nonneg (by linarith only [hMD0] : 0 ≤ 1 + MD) pstar)
      linarith only [hRec, hPstarLe, hK]
    have hPart := closureShape_partition_and_lower_bounds hα hα₁ hpstar hMD1 hMD0 hNpos huIcc huPos
      hCdir1 hKallScaled hKall3 (fun j hj2 hj5 => by
        dsimp only [cardPart]
        interval_cases j <;> simp)
      hPg0 hA1 hA2 hA3
      (by
        have hPow : C_dir * u ≤ C_dir * (MD * u) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left huPos.le (by linarith only [hMD32])) (by positivity)
        have hCtr : C_dir * (MD * u) ≤ C_tr * (MD * u) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_tr]; linarith) (by positivity)
        exact hPow.trans (hCtr.trans (hSmall96.trans (by norm_num))))
      (by
        have hCtr : C_dir * (MD * u) ≤ C_tr * (MD * u) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_tr]; linarith) (by positivity)
        exact hCtr.trans (hSmall96.trans (by norm_num)))
      (by
        have hExp : Real.exp (-cstar * (N / 4)) = Real.exp (-(cstar / 64) * MD) := by
          congr 1; dsimp only [N]; ring
        rw [hExp]; exact hExpRem)
      (by
        have hExp : Real.exp (-cstar * (N / 2)) ≤ Real.exp (-(cstar / 64) * MD) :=
          Real.exp_le_exp.mpr (by dsimp only [N]; nlinarith only [hcstar, hMD0])
        exact hExp.trans hExpRem)
      (by
        have hAtr : Cstar * (1 + (MD + 1)) ^ pstar ≤ A_tr * (1 + MD) ^ pstar :=
          hPstarLe.trans (mul_le_mul_of_nonneg_right (le_max_right 1 P_base)
            (Real.rpow_nonneg (by linarith) pstar))
        exact (mul_le_mul_of_nonneg_right hAtr (pow_nonneg huPos.le _)).trans hAPower)
      hθAbs V hV1 (by positivity) hV_an hV_bound hV_rem.2
      (fun h hh hB hd hhd hSupp => by
        obtain ⟨uSol, A, p, hFix, hUniq, _⟩ := hLemma03 (MD + 1) θ h hMD1 hh hB hd hhd hSupp
        exact ⟨uSol, A, p, hFix, hUniq⟩)
      P hP_norm orbit hwLtR hwLt96 hCylG
      (hwNorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (by positivity)))
      hOrb0 hOrbSmooth (fun a ha z => by rw [congrFun (hOrbShift a ha) z, hwEq])
      hOrbNorm
      (fun a ha z => by
        rw [congrFun (hOrb4Shift 4 a (Nat.zero_lt_succ 3) ha) z,
          congrFun (hOrb4Shift 4 0 (Nat.zero_lt_succ 3) (abs_zero.trans_lt zero_lt_one)) (z + a),
          add_zero])
      innerDir outerDir
      (fun k hk1 hk4 => by
        simp only [innerDir, outerDir, dite_eq_left (And.intro hk1 hk4)]
        exact (hOrbDirs k hk1 hk4).choose_spec.choose_spec.2.2.1)
      (fun k hk1 hk4 => by
        simp only [innerDir, dite_eq_left (And.intro hk1 hk4)]
        exact ((hOrbDirs k hk1 hk4).choose_spec.choose_spec.2.2.2.1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (pow_nonneg huPos.le k)))
      (fun k hk1 hk4 => by
        simp only [outerDir, dite_eq_left (And.intro hk1 hk4)]
        exact ((hOrbDirs k hk1 hk4).choose_spec.choose_spec.2.2.2.2.1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 Ktr) (by positivity)))
      (fun k hk1 hk4 z hz => by
        simp only [outerDir, dite_eq_left (And.intro hk1 hk4)]
        exact (hOrbDirs k hk1 hk4).choose_spec.choose_spec.2.2.2.2.2 z hz)
      b (hbInf.of_le (by norm_num : (4 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hbPosK hbAbsK
      (fun x hx j hj1 hj4 => by simpa only [one_mul] using hbDeriv x (hKsubMD x hx) j hj1 hj4)
    have h14 : (1 : ℕ) ≤ 4 ∧ (4 : ℕ) ≤ 4 := by decide
    have hTailPt := tail_eighthPower_bound (N := N) S hα hα₁ hω.le hω₁.le (zero_le_one.trans hC) hCε0 hH₁ rfl
      ⟨hθBand.1.le, hθBand.2.le⟩ (by dsimp only [N]; linarith only [hMD32])
      (by dsimp only [N]; linarith only [hMD32]) huIcc
      (le_mul_of_one_le_left huEnvPos.le (by linarith only [hCF3])) hCε1
      (by
        have hExp : Real.exp (-dKernel * N) = Real.exp (-(dKernel / 16) * MD) := by
          congr 1; dsimp only [N]; ring
        rw [hExp]; exact hExpKern)
      hA4 hHyp.first_jet (fun z => hHyp.jets z 4 (by decide) le_rfl) hSInf A_op hA_dist w (innerDir 4) a₄ ha₄
      (fun x hx => by
        rw [hWindowEq]
        exact localizedRadius_eq_inner (by linarith only [hMD32]) b hx)
      (fun x => by
        simp only [innerDir, dite_eq_left h14]
        exact congrFun (hOrbDirs 4 h14.1 h14.2).choose_spec.choose_spec.1 x)
      hTailBound
    have hTwoPt := twoPoint_frame_freeze_of_comparisons hα.le hα₁.le G P w
      (iteratedDeriv 4 orbit 0) (innerDir 4) (outerDir 4) a₄
      isOpen_Ioo hSeg.2 huIcc (Real.one_le_rpow (by linarith only [hMD0]) (by linarith only [hpstar]))
      (by positivity : 0 ≤ A_comp) (fun x hx => by rw [hWindowEq]; exact localizedRadius_eq_inner (by linarith only [hMD32]) b (hKsubHalf x hx).le)
      hbPosK (hB6JB.of_le (by norm_num))
      (fun x hx => ((hHyp.errorSmooth.contDiffAt.comp x (hsSmooth4.contDiffAt)).of_le le_rfl))
      hPart.1 hLocEq hLocJB
      (by simp only [innerDir, outerDir, dite_eq_left h14]
          exact (hOrbDirs 4 h14.1 h14.2).choose_spec.choose_spec.2.2.1)
      hPart.2.1 hPart.2.2.1 hPart.2.2.2 (fun x hx => hTailPt x (hSeg.1 hx))
    have hVol := twoPoint_volumeLabelBound_of_frame_four hH4 hHyp.errorSmooth hH₁.ne' hZHeight
      hSLabel hTwoPt
    rw [show Ziso.symm (Z s₁ + liftCircle L S.h (Z s₁) * 0) = s₁ from hs0,
      show Ziso.symm (Z s₁ + liftCircle L S.h (Z s₁) * τ) = s₂ from hsτ] at hVol
    refine hVol.trans ?_
    have hBLe : 3 * (1 + 96 * 8 ^ (3 : ℕ) + (1 + 4 * 8 ^ (3 : ℕ)) * A_comp) ≤ CD :=
      le_max_left _ _
    have hPow5 : u ^ (5 : ℕ) = u ^ (5 : ℝ) := (Real.rpow_natCast u 5).symm
    have hPow7 : u ^ (7 : ℕ) = u ^ (7 : ℝ) := (Real.rpow_natCast u 7).symm
    rw [hPow5, hPow7]
    exact mul_le_mul_of_nonneg_right hBLe (add_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg huPos.le _)) (abs_nonneg τ))
      (mul_nonneg (Real.rpow_nonneg huPos.le _) (Real.rpow_nonneg (abs_nonneg τ) α)))

/-- Lemma D.2 on freezing the localized Stokes evolution. -/
theorem result : Lemma02Statement.statement :=
  of_inputs AppC.Prop01.result AppC.Lemma06.slice_rem_result

end

end DropFormation.Manuscript.AppD.Lemma02
