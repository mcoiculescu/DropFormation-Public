import DropFormation.Manuscript.AppA.Lemma01PiolaCommute
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppC.Lemma03SlabInverse
import DropFormation.Manuscript.AppC.Lemma03SlabMeanMode
import DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet

/-!
# The full divergence lift on a unit slab

Subtract the total integral times the divergence of the fixed mean mode.
Apply the zero-trace inverse to the corrected scalar datum and add the same
multiple of the mode to the velocity and its weak gradient.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabFullLift

open ContinuousLinearMap Filter MeasureTheory Set
open AppA.Lemma01JetIdentity AppA.Lemma01MeanZeroDensity AppA.Lemma01MeanZeroInverse
open AppA.Lemma01Piola (fullDivergenceLift fullDivergenceLift_rightInverse)
open AppA.Lemma01PiolaCommute (restrictedDivergence restrictedDivergence_coeFn)
open AppA.Lemma01ZeroTraceGraph AppA.Lemma02ZeroTrace
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius cartesianFrobenius_apply)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr weakH1Jets)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppB.ScreenedPressureSlab Lemma03SlabInverse Lemma03SlabMeanMode Lemma03ZeroTraceJet
open scoped ENNReal

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Velocity and its Cartesian derivative in the two physical `L²` spaces. -/
abbrev SlabJet (U : Set Cartesian) := Lp Cartesian 2 (volume.restrict U) × GradientLp U

def slabDivergence (U : Set Cartesian) : SlabJet U →L[ℝ] ScalarLp U :=
  (divergenceLp U).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Restrict the globally zero-extended jet to the physical slab. -/
def restrictJet (U : Set Cartesian) : zeroTraceGraph U →L[ℝ] SlabJet U :=
  (((LpToLpRestrictCLM Cartesian Cartesian ℝ volume 2 U).comp (WithLp.fstL 2 ℝ _ _)).prod
    ((LpToLpRestrictCLM Cartesian (Cartesian →L[ℝ] Cartesian) ℝ volume 2 U).comp physicalGradient)).comp
    (zeroTraceGraph U).subtypeL

theorem restrictJet_fst_ae {U : Set Cartesian} (w : zeroTraceGraph U) :
    (restrictJet U w).1 =ᵐ[volume.restrict U] (w : SobolevJet).fst :=
  LpToLpRestrictCLM_coeFn ℝ U (w : SobolevJet).fst

theorem restrictJet_snd_ae {U : Set Cartesian} (w : zeroTraceGraph U) :
    (restrictJet U w).2 =ᵐ[volume.restrict U] physicalGradient w :=
  LpToLpRestrictCLM_coeFn ℝ U (physicalGradient w)

theorem weakDerivative_restrictJet {U : Set Cartesian} (w : zeroTraceGraph U) :
    WeakDerivative volume U (restrictJet U w).1 (restrictJet U w).2 :=
  weakDerivative_congr (weakDerivative_restrict (subset_univ U) (weakDerivative_zeroTraceGraph w))
    (restrictJet_fst_ae w).symm (restrictJet_snd_ae w).symm

theorem slabDivergence_restrictJet {U : Set Cartesian} (w : zeroTraceGraph U) :
    slabDivergence U (restrictJet U w) = restrictedDivergence U w := by
  change divergenceLp U (restrictJet U w).2 = restrictedDivergence U w
  apply Lp.ext
  have hGradient := (restrictJet_snd_ae w).trans (ae_restrict_of_ae (physicalGradient_ae (w : SobolevJet)))
  filter_upwards [divergenceLp_ae U (restrictJet U w).2, hGradient, restrictedDivergence_coeFn w] with x hDiv hG hTrace
  rw [hDiv, hG, hTrace, divergenceOf, gradientTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cartesianFrobenius_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The scalar total integral on a finite physical slab. -/
def slabMass (U : Set Cartesian) (hU : Bornology.IsBounded U) : ScalarLp U →L[ℝ] ℝ :=
  letI : IsFiniteMeasure ((volume : Measure Cartesian).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  l2IntegralCLM (volume.restrict U)

theorem slabMass_apply {U : Set Cartesian} (hU : Bornology.IsBounded U) (q : ScalarLp U) :
    slabMass U hU q = ∫ x in U, q x := rfl

theorem norm_slabMass_le {U : Set Cartesian} (hU : Bornology.IsBounded U) :
    ‖slabMass U hU‖ ≤ Real.sqrt (volume U).toReal := by
  let _ : IsFiniteMeasure ((volume : Measure Cartesian).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro q
  rw [slabMass_apply, Real.norm_eq_abs]
  have h := abs_integral_le_sqrt_measure_mul_lpNorm (Lp.memLp q)
  rw [measureReal_restrict_apply_univ, measureReal_def] at h
  rw [Lp.norm_def, toReal_eLpNorm (Lp.memLp q).aestronglyMeasurable]
  exact h

def correctedDatum {U : Set Cartesian} (hU : Bornology.IsBounded U) (mode : SlabJet U)
    (hMode : slabMass U hU (slabDivergence U mode) = 1) (q : ScalarLp U) : meanZeroL2 U hU :=
  ⟨q - slabMass U hU q • slabDivergence U mode, by
    change slabMass U hU (q - slabMass U hU q • slabDivergence U mode) = 0
    rw [map_sub, map_smul, smul_eq_mul, hMode, mul_one, sub_self]⟩

def fullSlabLift {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U) (mode : SlabJet U)
    (hMode : slabMass U hU (slabDivergence U mode) = 1) : ScalarLp U →L[ℝ] SlabJet U :=
  fullDivergenceLift (slabMass U hU) (slabDivergence U mode) hMode ((restrictJet U).comp B) mode

theorem fullSlabLift_apply {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U) (mode : SlabJet U)
    (hMode : slabMass U hU (slabDivergence U mode) = 1) (q : ScalarLp U) :
    fullSlabLift hU B mode hMode q =
      restrictJet U (B (correctedDatum hU mode hMode q)) + slabMass U hU q • mode := rfl

theorem fullSlabLift_rightInverse {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U) (mode : SlabJet U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : ScalarLp U))
    (hMode : slabMass U hU (slabDivergence U mode) = 1) :
    Function.RightInverse (fullSlabLift hU B mode hMode) (slabDivergence U) :=
  fullDivergenceLift_rightInverse (slabDivergence U) (slabMass U hU) (slabDivergence U mode) hMode
    ((restrictJet U).comp B) (fun q => (slabDivergence_restrictJet (B q)).trans (hB q)) mode rfl

theorem weakDerivative_fullSlabLift {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U) (mode : SlabJet U)
    (hMode : slabMass U hU (slabDivergence U mode) = 1)
    (hWeak : WeakDerivative volume U mode.1 mode.2) (q : ScalarLp U) :
    WeakDerivative volume U (fullSlabLift hU B mode hMode q).1 (fullSlabLift hU B mode hMode q).2 := by
  let W := weakH1Jets (F := Cartesian) volume U
  have hLift : fullSlabLift hU B mode hMode q ∈ W := by
    rw [fullSlabLift_apply]
    exact W.add_mem (weakDerivative_restrictJet (B (correctedDatum hU mode hMode q))) (W.smul_mem _ hWeak)
  exact hLift

private theorem norm_jet_le_sum {U : Set Cartesian} (w : SlabJet U) : ‖w‖ ≤ ‖w.1‖ + ‖w.2‖ := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private theorem norm_restrictJet_le {U : Set Cartesian} (w : zeroTraceGraph U) :
    ‖restrictJet U w‖ ≤ (1 + ‖cartesianFrobenius.symm.toContinuousLinearMap‖) *
      (‖(w : SobolevJet).fst‖ + ‖(w : SobolevJet).snd‖) := by
  let L := cartesianFrobenius.symm.toContinuousLinearMap
  have hValue : ‖(restrictJet U w).1‖ ≤ ‖(w : SobolevJet).fst‖ :=
    norm_Lp_toLp_restrict_le U (w : SobolevJet).fst
  have hGrad : ‖(restrictJet U w).2‖ ≤ ‖L‖ * ‖(w : SobolevJet).snd‖ :=
    (norm_Lp_toLp_restrict_le U (physicalGradient w)).trans (L.norm_compLp_le (w : SobolevJet).snd)
  calc
    _ ≤ ‖(restrictJet U w).1‖ + ‖(restrictJet U w).2‖ := norm_jet_le_sum _
    _ ≤ 1 * ‖(w : SobolevJet).fst‖ + ‖L‖ * ‖(w : SobolevJet).snd‖ := by
      rw [one_mul]
      exact add_le_add hValue hGrad
    _ ≤ (1 + ‖L‖) * ‖(w : SobolevJet).fst‖ + (1 + ‖L‖) * ‖(w : SobolevJet).snd‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg L)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

private theorem norm_slabDivergence_le {U : Set Cartesian} (w : SlabJet U) :
    ‖slabDivergence U w‖ ≤ 3 * ‖w.2‖ := by
  change ‖divergenceLp U w.2‖ ≤ _
  rw [divergenceLp, sum_apply]
  calc
    _ ≤ ∑ j : Fin 3, ‖entryLp U j j w.2‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖w.2‖ := Finset.sum_le_sum fun j _ => norm_entryLp_le U j j w.2
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_fullSlabLift_le {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U) (mode : SlabJet U)
    (hMode : slabMass U hU (slabDivergence U mode) = 1) {A C K : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hMass : ‖slabMass U hU‖ ≤ A)
    (hModeNorm : ‖mode.1‖ + ‖mode.2‖ ≤ C)
    (hB : ∀ q, ‖(B q : SobolevJet).fst‖ + ‖(B q : SobolevJet).snd‖ ≤ K * ‖q‖) :
    ‖fullSlabLift hU B mode hMode‖ ≤
      (1 + ‖cartesianFrobenius.symm.toContinuousLinearMap‖) * K * (1 + A * (3 * C)) + A * C := by
  let J := 1 + ‖cartesianFrobenius.symm.toContinuousLinearMap‖
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hModeFull : ‖mode‖ ≤ C := (norm_jet_le_sum mode).trans hModeNorm
  have hSource : ‖slabDivergence U mode‖ ≤ 3 * C := by
    refine (norm_slabDivergence_le mode).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (le_add_of_nonneg_left (norm_nonneg mode.1)).trans hModeNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have hMq : |slabMass U hU q| ≤ A * ‖q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((slabMass U hU).le_opNorm q).trans (mul_le_mul_of_nonneg_right hMass (norm_nonneg _))
  let qc := correctedDatum hU mode hMode q
  have hqc : ‖qc‖ ≤ (1 + A * (3 * C)) * ‖q‖ := by
    change ‖q - slabMass U hU q • slabDivergence U mode‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ‖q‖ + (A * ‖q‖) * (3 * C) :=
        add_le_add_right (mul_le_mul hMq hSource (norm_nonneg _) (by positivity)) _
      _ = _ := by ring
  have hCorrected : ‖restrictJet U (B qc)‖ ≤ J * K * ((1 + A * (3 * C)) * ‖q‖) := by
    refine (norm_restrictJet_le (B qc)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB qc).trans (mul_le_mul_of_nonneg_left hqc hK)) hJ
  have hCorrection : ‖slabMass U hU q • mode‖ ≤ (A * ‖q‖) * C := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hMq hModeFull (norm_nonneg _) (by positivity)
  rw [fullSlabLift_apply]
  calc
    _ ≤ ‖restrictJet U (B qc)‖ + ‖slabMass U hU q • mode‖ := norm_add_le _ _
    _ ≤ J * K * ((1 + A * (3 * C)) * ‖q‖) + (A * ‖q‖) * C := add_le_add hCorrected hCorrection
    _ = _ := by dsimp only [J]; ring

set_option maxHeartbeats 1200000 in
/-- The physical right inverse on each unit slab has a common operator norm bound.
The witnesses retain the mean-zero jet and the concrete mean mode. -/
theorem exists_uniform_fullSlabLift : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ → ℝ},
    ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) →
    let U := unitSlab h (1 / 2)
    ∃ hU : Bornology.IsBounded U, ∃ B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U,
      ∃ hV : MemLp (slabMeanMode h) 2 (volume.restrict U),
        ∃ hG : MemLp (fderiv ℝ (slabMeanMode h)) 2 (volume.restrict U),
          let mode : SlabJet U := (hV.toLp (slabMeanMode h), hG.toLp (fderiv ℝ (slabMeanMode h)))
          ∃ hMode : slabMass U hU (slabDivergence U mode) = 1,
            let E := fullSlabLift hU B mode hMode
            Function.RightInverse E (slabDivergence U) ∧
              (∀ q, WeakDerivative volume U (E q).1 (E q).2) ∧ ‖E‖ ≤ C := by
  obtain ⟨K, hK, hZero⟩ := exists_uniform_meanZeroSlabLift
  obtain ⟨Cₘ, hCₘ, hMean⟩ := exists_uniform_slabMeanMode_bound
  let S := unitSlab (fun _ => 11 / 10) (1 / 2)
  have hS : Bornology.IsBounded S := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  let A := Real.sqrt (volume S).toReal
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨(1 + ‖cartesianFrobenius.symm.toContinuousLinearMap‖) * K * (1 + A * (3 * Cₘ)) + A * Cₘ,
    by positivity, ?_⟩
  intro h hh hRadius hSlope
  let U := unitSlab h (1 / 2)
  obtain ⟨hU, B, hB, hBnorm⟩ := hZero hh (fun z _ => ⟨(hRadius z).1, (hRadius z).2, hSlope z⟩)
  obtain ⟨hV, hG, hModeNorm, hModeIntegral⟩ := hMean hh hRadius hSlope
  let mode : SlabJet U := (hV.toLp (slabMeanMode h), hG.toLp (fderiv ℝ (slabMeanMode h)))
  have hMode : slabMass U hU (slabDivergence U mode) = 1 := hModeIntegral
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  have hModeWeak : WeakDerivative volume U mode.1 mode.2 :=
    weakDerivative_congr (weakDerivative_fderiv (contDiff_slabMeanMode hh hPos))
      hV.coeFn_toLp.symm hG.coeFn_toLp.symm
  have hSub : U ⊆ S := fun x hx => ⟨hx.1, hx.2.trans_le (hRadius (x 2)).2⟩
  have hMass : ‖slabMass U hU‖ ≤ A := (norm_slabMass_le hU).trans
    (Real.sqrt_le_sqrt (ENNReal.toReal_mono hS.measure_lt_top.ne (measure_mono hSub)))
  exact ⟨hU, B, hV, hG, hMode, fullSlabLift_rightInverse hU B mode hB hMode,
    weakDerivative_fullSlabLift hU B mode hMode hModeWeak,
    norm_fullSlabLift_le hU B mode hMode hA hCₘ hK hMass hModeNorm hBnorm⟩

end

end DropFormation.Manuscript.AppC.Lemma03SlabFullLift
