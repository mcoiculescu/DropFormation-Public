import DropFormation.Manuscript.AppB.Lemma01
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import DropFormation.Manuscript.AppB.ScreenedTiling
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import DropFormation.Manuscript.S05.Prop01ClosureComparison
import DropFormation.Manuscript.S05.Prop01ComparisonResiduals
import DropFormation.Manuscript.S05.Prop01ScreenedEnergy
import DropFormation.Manuscript.S05.Prop01Statement
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Conditional proof of Proposition 5.1 (`Prop01Statement.statement`)

Combines the screened local strain energy bound (`Prop01ScreenedEnergy`), the rescaled
comparison residual budgets (`Prop01ComparisonResiduals`), and Appendix B.1
(`AppB.Lemma01Statement.statement`) to control the `C^{4, α₅}` weighted jets of the
quintic comparison error on the concentric half-slab, yielding Proposition 5.1 of
`reference/manuscript/stokes-estimates.tex`.
-/

namespace DropFormation.Manuscript.S05.Prop01

open Bornology ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

open DropFormation.Manuscript.AppA.Lemma02SlabSymmetry (SlabSymmetric)
open DropFormation.Manuscript.AppA.Lemma03LocalMollify (WeakDerivative)
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
  (closedPatchJets_value_continuousOn closedPatchJetsAdd closedPatchJetsCompCLM
    closedPatchJetsConst closedPatchJetsOfLe holderBudget_closedPatchJetsAdd
    holderBudget_closedPatchJetsCompCLM holderBudget_closedPatchJetsConst holderBudget_mono
    holderBudget_nonneg holderBudget_ofLe_convex exists_closedPatchJets_bilinear
    exists_closedPatchJets_comp)
open DropFormation.Manuscript.AppA.Lemma05Statement
  (ForceBound HolderBudget HolderData Tensor l2Norm)
open DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
  (axialUnit slabAxialMean subtractSlabAxialMean unitSlab_volume_pos_lt_top)
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
  (angleHaar continuous_rotation_uncurry reflection rotation rotation_add rotation_measurePreserving
    rotation_mem_unitSlab rotation_real)
open DropFormation.Manuscript.AppB.Lemma01PolarAverage (wallPoint)
open DropFormation.Manuscript.AppB.Lemma01Statement
  (EndSupportedTest GradientHolderData SlabWeakSolution lateralParameters polarTraction)
open DropFormation.Manuscript.AppB.Lemma01TensorAverage
  (frobeniusPairing_tensorConjugation tensorConjugation)
open DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
  (SlabWeakIdentity lateralPairing)
open DropFormation.Manuscript.AppB.ScreenedPressureSlab
  (isBounded_unitSlab isOpen_unitSlab transversePart unitSlab)
open DropFormation.Manuscript.AppB.ScreenedTiling
  (radius_lipschitz_of_deriv)
open DropFormation.Manuscript.AppC.Lemma02Stress (frobeniusPairing stress_pairing)
open DropFormation.Manuscript.AppC.Lemma06WindowDivergence (weakDerivative_of_contDiffOn)
open DropFormation.Manuscript.AppF.Lemma03ComparisonField (compVelocity)
open DropFormation.Manuscript.AppF.Lemma03Statement (windowVelocity)
open DropFormation.Manuscript.AppF.Lemma03WeakBalance
  (frame_axialForce_eq frame_classicalStokes framePressure frameRadius frameVelocity
    liftCircle_frameRadius liftField_frameVelocity)
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (radiusFrame)
open DropFormation.Manuscript.AppF.Lemma04ClosureBounds
  (contDiffOn_normalizedQuadratic localJetSup normalizedClosure normalizedClosure_eq_add
    normalizedQuadratic normalizedRemainder screenedJetSup)
open DropFormation.Manuscript.S02.Prop01 (flux force meanVelocity sectionError tension)
open DropFormation.Manuscript.S02.Prop01Balance
  (axialForce axialForce_eq sectionFlux sectionFlux_eq_disc sectionPoint)
open DropFormation.Manuscript.S05.Prop01ClosureComparison
  (ComparisonEstimate comparisonScale halfSlab normalizedComparisonError
    normalizedComparisonError_eq_physical remainder_estimates_of_comparison)
open DropFormation.Manuscript.S05.Prop01ComparisonField
  (addE allowedJets axialSectionIntegral_comparisonVelocity_ball baseStrainPoly C5_allowedJets
    C5_even_parity comparisonAxialMean comparisonBaseStrain comparisonBodyForce comparisonPressure
    comparisonPressure_rotation comparisonVelocity comparisonVelocity_rotation
    comparisonVelocity_swirlFree comparisonWallTraction contDiff_comparisonPressure
    contDiff_comparisonVelocity contDiffOn_comparisonBaseStrain divergenceOf_comparisonVelocity
    evaluate_eq_of_subE_nil evaluate_scaleE evaluate_subE hasDerivAt_comparisonAxialMean
    isZeroRadial scaleE subE)
open DropFormation.Manuscript.S05.Prop01ComparisonRecursion
  (Expansion Powers Term closure comparison evaluate)
open DropFormation.Manuscript.S05.Prop01ComparisonResiduals
  (exists_rescaled_comparison_holderData scaleProfile)
open DropFormation.Manuscript.S05.Prop01JetIdentities
  (D forceRatio jet jet_one)
open DropFormation.Manuscript.S05.Prop01JetScale
  (jetScale jetScale_mono)
open DropFormation.Manuscript.S05.Prop01Rate (μC μC_le_inv400)
open DropFormation.Manuscript.S05.Prop01ScreenedEnergy
  (affineMap deriv_abs_le_of_jetScale_le exists_unitSlab_comparison_strain_l2_le
    unitSlab_weakIdentity_of_comparisonDiff)
open DropFormation.Manuscript.S05.Prop01Statement (stokesSectionError stokesTension)
open DropFormation.Manuscript.S05.Prop01WeightedEvaluation (iterateD)

noncomputable section

private def eAxial : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma eAxial_two : eAxial 2 = 1 := by
  simp [eAxial]

/-! ## Open-interval `C^{k, α}` estimates and weighted derivative algebra -/

section OpenIntervalHolderSection

private structure OpenIntervalHolder (U : Set ℝ) (f : ℝ → ℝ) (k : ℕ) (α B : ℝ) : Prop where
  nonneg : 0 ≤ B
  contDiffOn : ContDiffOn ℝ (k : ℕ) f U
  bound : ∀ j ≤ k, ∀ s ∈ U, |iteratedDeriv j f s| ≤ B
  holder : ∀ s₁ ∈ U, ∀ s₂ ∈ U, |iteratedDeriv k f s₁ - iteratedDeriv k f s₂| ≤ B * |s₁ - s₂| ^ α

private theorem OpenIntervalHolder.mono_bound {U : Set ℝ} {f : ℝ → ℝ} {k : ℕ} {α B B' : ℝ}
    (hf : OpenIntervalHolder U f k α B) (hBB' : B ≤ B') :
    OpenIntervalHolder U f k α B' where
  nonneg := hf.nonneg.trans hBB'
  contDiffOn := hf.contDiffOn
  bound j hj s hs := (hf.bound j hj s hs).trans hBB'
  holder s₁ hs₁ s₂ hs₂ := (hf.holder s₁ hs₁ s₂ hs₂).trans
    (mul_le_mul_of_nonneg_right hBB' (Real.rpow_nonneg (abs_nonneg _) _))

private theorem OpenIntervalHolder.const_mul {U : Set ℝ} {f : ℝ → ℝ} {k : ℕ} {α B : ℝ}
    (hf : OpenIntervalHolder U f k α B) (c : ℝ) :
    OpenIntervalHolder U (fun s => c * f s) k α (|c| * B) where
  nonneg := mul_nonneg (abs_nonneg c) hf.nonneg
  contDiffOn := contDiffOn_const.mul hf.contDiffOn
  bound j hj s hs := by
    have hEq : (fun t => c * f t) = c • f := rfl
    rw [hEq, iteratedDeriv_const_smul_field c f, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound j hj s hs) (abs_nonneg c)
  holder s₁ hs₁ s₂ hs₂ := by
    have hEq : (fun t => c * f t) = c • f := rfl
    rw [hEq]
    simp_rw [iteratedDeriv_const_smul_field]
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
    calc
      |c| * |iteratedDeriv k f s₁ - iteratedDeriv k f s₂|
          ≤ |c| * (B * |s₁ - s₂| ^ α) :=
            mul_le_mul_of_nonneg_left (hf.holder s₁ hs₁ s₂ hs₂) (abs_nonneg c)
      _ = (|c| * B) * |s₁ - s₂| ^ α := by ring

private theorem OpenIntervalHolder.deriv {U : Set ℝ} {f : ℝ → ℝ} {k : ℕ} {α B : ℝ}
    (hU : IsOpen U) (hf : OpenIntervalHolder U f (k + 1) α B) :
    OpenIntervalHolder U (deriv f) k α B where
  nonneg := hf.nonneg
  contDiffOn := ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp
    (by simpa only [Nat.cast_succ] using hf.contDiffOn)).2.2
  bound j hj s hs := by
    rw [← iteratedDeriv_succ']
    exact hf.bound (j + 1) (Nat.succ_le_succ hj) s hs
  holder s₁ hs₁ s₂ hs₂ := by
    rw [← iteratedDeriv_succ']
    exact hf.holder s₁ hs₁ s₂ hs₂

private theorem OpenIntervalHolder.mul {f g : ℝ → ℝ} {k : ℕ} {α Bf Bg : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) f k α Bf)
    (hg : OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) g k α Bg) :
    OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) (fun s => f s * g s) k α
      ((2 : ℝ) ^ (k + 2) * Bf * Bg) := by
  let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_Ioo
  have hConv : Convex ℝ U := convex_Ioo _ _
  have hMulEq : (fun s => f s * g s) = f * g := rfl
  have hCD : ContDiffOn ℝ (k : ℕ) (fun s => f s * g s) U := hf.contDiffOn.mul hg.contDiffOn
  have hStepLip : ∀ {ψ : ℝ → ℝ} {Bψ : ℝ} {i : ℕ},
      OpenIntervalHolder U ψ k α Bψ → i ≤ k →
      ∀ s₁ ∈ U, ∀ s₂ ∈ U, |iteratedDeriv i ψ s₁ - iteratedDeriv i ψ s₂| ≤ Bψ * |s₁ - s₂| ^ α := by
    intro ψ Bψ i hψ hi s₁ hs₁ s₂ hs₂
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hDeriv : ∀ s ∈ U, HasDerivWithinAt (iteratedDeriv i ψ) (iteratedDeriv (i + 1) ψ s) U s := by
        intro s hs
        have hDiff_fderiv : DifferentiableOn ℝ (iteratedFDerivWithin ℝ i ψ U) U :=
          hψ.contDiffOn.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hlt) hU.uniqueDiffOn
        have hEqIter : ∀ t ∈ U, iteratedDeriv i ψ t = (iteratedFDerivWithin ℝ i ψ U t) (fun _ => 1) := by
          intro t ht
          have hCt : ContDiffAt ℝ (i : ℕ) ψ t :=
            (hψ.contDiffOn.of_le (by exact_mod_cast hi)).contDiffAt (hU.mem_nhds ht)
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hCt ht]
        have hDiff : DifferentiableAt ℝ (iteratedDeriv i ψ) s := by
          have hApp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ
            (fun _ => (1 : ℝ))).differentiableAt.comp s (hDiff_fderiv.differentiableAt (hU.mem_nhds hs))
          exact hApp.congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds hs) fun t ht => hEqIter t ht)
        have hd : HasDerivAt (iteratedDeriv i ψ) (iteratedDeriv (i + 1) ψ s) s := by
          rw [iteratedDeriv_succ]
          exact hDiff.hasDerivAt
        exact hd.hasDerivWithinAt
      have hSlope : ∀ s ∈ U, ‖iteratedDeriv (i + 1) ψ s‖ ≤ Bψ := fun s hs => by
        simpa only [Real.norm_eq_abs] using hψ.bound (i + 1) (Nat.succ_le_of_lt hlt) s hs
      have hMV := hConv.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hSlope hs₂ hs₁
      have hAbs1 : |s₁ - s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
      have hPow : |s₁ - s₂| ≤ |s₁ - s₂| ^ α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hAbs1 hα₀ hα₁
      calc
        |iteratedDeriv i ψ s₁ - iteratedDeriv i ψ s₂|
            ≤ Bψ * |s₁ - s₂| := by simpa only [Real.norm_eq_abs, Real.dist_eq] using hMV
        _ ≤ Bψ * |s₁ - s₂| ^ α := mul_le_mul_of_nonneg_left hPow hψ.nonneg
    · exact hψ.holder s₁ hs₁ s₂ hs₂
  refine ⟨by positivity [hf.nonneg, hg.nonneg], hCD, ?_, ?_⟩
  · intro j hj s hs
    have hCf : ContDiffAt ℝ (j : ℕ) f s :=
      (hf.contDiffOn.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hs)
    have hCg : ContDiffAt ℝ (j : ℕ) g s :=
      (hg.contDiffOn.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hs)
    rw [hMulEq, iteratedDeriv_mul hCf hCg]
    calc
      |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f s * iteratedDeriv (j - i) g s|
          ≤ ∑ i ∈ Finset.range (j + 1),
              |(j.choose i : ℝ) * iteratedDeriv i f s * iteratedDeriv (j - i) g s| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bf * Bg := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_mul, Nat.abs_cast]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hf.bound i (hi'.trans hj) s hs) (Nat.cast_nonneg _))
              (hg.bound (j - i) ((Nat.sub_le j i).trans hj) s hs) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) hf.nonneg)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * Bf * Bg := by
            simp_rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ j * Bf * Bg := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ (k + 2) * Bf * Bg := by
            have hPow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hPow hf.nonneg) hg.nonneg
  · intro s₁ hs₁ s₂ hs₂
    have hCf₁ : ContDiffAt ℝ (k : ℕ) f s₁ := hf.contDiffOn.contDiffAt (hU.mem_nhds hs₁)
    have hCf₂ : ContDiffAt ℝ (k : ℕ) f s₂ := hf.contDiffOn.contDiffAt (hU.mem_nhds hs₂)
    have hCg₁ : ContDiffAt ℝ (k : ℕ) g s₁ := hg.contDiffOn.contDiffAt (hU.mem_nhds hs₁)
    have hCg₂ : ContDiffAt ℝ (k : ℕ) g s₂ := hg.contDiffOn.contDiffAt (hU.mem_nhds hs₂)
    rw [hMulEq, iteratedDeriv_mul hCf₁ hCg₁, iteratedDeriv_mul hCf₂ hCg₂, ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * iteratedDeriv i f s₁ * iteratedDeriv (k - i) g s₁ -
           (k.choose i : ℝ) * iteratedDeriv i f s₂ * iteratedDeriv (k - i) g s₂)|
          ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * |iteratedDeriv i f s₁ * iteratedDeriv (k - i) g s₁ -
                iteratedDeriv i f s₂ * iteratedDeriv (k - i) g s₂| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            have hEq : (k.choose i : ℝ) * iteratedDeriv i f s₁ * iteratedDeriv (k - i) g s₁ -
                (k.choose i : ℝ) * iteratedDeriv i f s₂ * iteratedDeriv (k - i) g s₂ =
                (k.choose i : ℝ) * (iteratedDeriv i f s₁ * iteratedDeriv (k - i) g s₁ -
                  iteratedDeriv i f s₂ * iteratedDeriv (k - i) g s₂) := by ring
            rw [hEq, abs_mul, Nat.abs_cast]
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * Bf * Bg * |s₁ - s₂| ^ α) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hSplit : iteratedDeriv i f s₁ * iteratedDeriv (k - i) g s₁ -
                iteratedDeriv i f s₂ * iteratedDeriv (k - i) g s₂ =
                (iteratedDeriv i f s₁ - iteratedDeriv i f s₂) * iteratedDeriv (k - i) g s₁ +
                iteratedDeriv i f s₂ * (iteratedDeriv (k - i) g s₁ - iteratedDeriv (k - i) g s₂) := by
              ring
            have h1 := hStepLip hf hi' s₁ hs₁ s₂ hs₂
            have h2 := hStepLip hg (Nat.sub_le k i) s₁ hs₁ s₂ hs₂
            have hb1 := hg.bound (k - i) (Nat.sub_le k i) s₁ hs₁
            have hb2 := hf.bound i hi' s₂ hs₂
            rw [hSplit]
            calc
              |(iteratedDeriv i f s₁ - iteratedDeriv i f s₂) * iteratedDeriv (k - i) g s₁ +
                  iteratedDeriv i f s₂ * (iteratedDeriv (k - i) g s₁ - iteratedDeriv (k - i) g s₂)|
                  ≤ |iteratedDeriv i f s₁ - iteratedDeriv i f s₂| * |iteratedDeriv (k - i) g s₁| +
                      |iteratedDeriv i f s₂| * |iteratedDeriv (k - i) g s₁ - iteratedDeriv (k - i) g s₂| :=
                    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ (Bf * |s₁ - s₂| ^ α) * Bg + Bf * (Bg * |s₁ - s₂| ^ α) :=
                    add_le_add
                      (mul_le_mul h1 hb1 (abs_nonneg _) (mul_nonneg hf.nonneg (Real.rpow_nonneg (abs_nonneg _) _)))
                      (mul_le_mul hb2 h2 (abs_nonneg _) hf.nonneg)
              _ = 2 * Bf * Bg * |s₁ - s₂| ^ α := by ring
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (2 * Bf * Bg * |s₁ - s₂| ^ α) := by
            rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ k * (2 * Bf * Bg * |s₁ - s₂| ^ α) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ (k + 1) * Bf * Bg * |s₁ - s₂| ^ α := by
            rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (k + 2) * Bf * Bg * |s₁ - s₂| ^ α := by
            have hPow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hf.nonneg) hg.nonneg)
              (Real.rpow_nonneg (abs_nonneg _) _)

private theorem OpenIntervalHolder.weightedDeriv {ht f : ℝ → ℝ} {k : ℕ} {α Bht Bf : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hht : OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) ht k α Bht)
    (hf : OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) f (k + 1) α Bf) :
    OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) (D ht f) k α
      ((2 : ℝ) ^ (k + 2) * Bht * Bf) := by
  exact hht.mul hα₀ hα₁ (hf.deriv isOpen_Ioo)

private theorem OpenIntervalHolder.of_closedPatchJets {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    {k : ℕ} {β B : ℝ} (J : ClosedPatchJets U f k) (hB : HolderBudget J β B) :
    OpenIntervalHolder U f k β B := by
  have hBnn : 0 ≤ B := holderBudget_nonneg hB
  obtain ⟨M, H, hBd, hSum⟩ := hB
  have hSum_le_M : ∀ j ≤ k, M j ≤ B := fun j hj =>
    ((Finset.single_le_sum (fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_right hBd.H_nonneg)).trans hSum
  have hH_le : H ≤ B :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i hi =>
      hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).trans hSum
  refine ⟨hBnn, J.contDiffOn, ?_, ?_⟩
  · intro j hj s hs
    have hCf : ContDiffAt ℝ (j : ℕ) f s :=
      (J.contDiffOn.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hs)
    have hJetEq : J.jet j s = iteratedFDeriv ℝ j f s := by
      rw [J.agree j hj hs, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hCf hs]
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hJetEq]
    calc
      ‖J.jet j s (fun _ => (1 : ℝ))‖ ≤ ‖J.jet j s‖ * ∏ _ : Fin j, ‖(1 : ℝ)‖ :=
        (J.jet j s).le_opNorm _
      _ = ‖J.jet j s‖ := by simp
      _ ≤ M j := hBd.jet_le j hj s (subset_closure hs)
      _ ≤ B := hSum_le_M j hj
  · intro s₁ hs₁ s₂ hs₂
    by_cases hne : s₁ = s₂
    · subst hne
      simp only [sub_self, abs_zero]
      exact mul_nonneg hBnn (Real.rpow_nonneg le_rfl _)
    · have hCf₁ : ContDiffAt ℝ (k : ℕ) f s₁ := J.contDiffOn.contDiffAt (hU.mem_nhds hs₁)
      have hCf₂ : ContDiffAt ℝ (k : ℕ) f s₂ := J.contDiffOn.contDiffAt (hU.mem_nhds hs₂)
      have hJet₁ : J.jet k s₁ = iteratedFDeriv ℝ k f s₁ := by
        rw [J.agree k le_rfl hs₁, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hCf₁ hs₁]
      have hJet₂ : J.jet k s₂ = iteratedFDeriv ℝ k f s₂ := by
        rw [J.agree k le_rfl hs₂, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hCf₂ hs₂]
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, ← hJet₁, ← hJet₂]
      have hSub : (J.jet k s₁) (fun _ => (1 : ℝ)) - (J.jet k s₂) (fun _ => (1 : ℝ)) =
          (J.jet k s₁ - J.jet k s₂) (fun _ => (1 : ℝ)) := rfl
      rw [← Real.norm_eq_abs, hSub]
      calc
        ‖(J.jet k s₁ - J.jet k s₂) (fun _ => (1 : ℝ))‖
            ≤ ‖J.jet k s₁ - J.jet k s₂‖ * ∏ _ : Fin k, ‖(1 : ℝ)‖ :=
              (J.jet k s₁ - J.jet k s₂).le_opNorm _
        _ = ‖J.jet k s₁ - J.jet k s₂‖ := by simp
        _ ≤ H * dist s₁ s₂ ^ β := hBd.increment_le s₁ (subset_closure hs₁) s₂ (subset_closure hs₂) hne
        _ ≤ B * |s₁ - s₂| ^ β := by
              rw [Real.dist_eq]
              exact mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg (abs_nonneg _) _)

private theorem iterateD_scale_halfSlab {h : ℝ → ℝ} {z₀ h₀ : ℝ} (hh₀ : h₀ ≠ 0)
    (f : ℝ → ℝ) :
    ∀ (j : ℕ) {s : ℝ}, iterateD h j f (z₀ + h₀ * s) =
      iterateD (fun t => h (z₀ + h₀ * t) / h₀) j (fun t => f (z₀ + h₀ * t)) s
  | 0, _ => rfl
  | j + 1, s => by
    let ht := fun t => h (z₀ + h₀ * t) / h₀
    let g := fun t => f (z₀ + h₀ * t)
    have hEqFun : (fun t => iterateD h j f (z₀ + h₀ * t)) = iterateD ht j g :=
      funext fun t => iterateD_scale_halfSlab hh₀ f j (s := t)
    have hComp : deriv (fun t => iterateD h j f (z₀ + h₀ * t)) s =
        h₀ * deriv (iterateD h j f) (z₀ + h₀ * s) := by
      have hAff : HasDerivAt (fun t => z₀ + h₀ * t) h₀ s := by
        simpa using ((hasDerivAt_id s).const_mul h₀).const_add z₀
      rw [show (fun t => iterateD h j f (z₀ + h₀ * t)) = iterateD h j f ∘ (fun t => z₀ + h₀ * t) from rfl]
      by_cases hd : DifferentiableAt ℝ (iterateD h j f) (z₀ + h₀ * s)
      · rw [(hd.hasDerivAt.comp s hAff).deriv, mul_comm]
      · have hNot : ¬ DifferentiableAt ℝ (iterateD h j f ∘ fun t => z₀ + h₀ * t) s := by
          intro hDiff
          have hInv : HasDerivAt (fun x => (x - z₀) / h₀) h₀⁻¹ (z₀ + h₀ * s) := by
            simpa using ((hasDerivAt_id (z₀ + h₀ * s)).sub_const z₀).div_const h₀
          rw [show s = (z₀ + h₀ * s - z₀) / h₀ by field_simp [hh₀]; ring] at hDiff
          have hBack : DifferentiableAt ℝ
              ((iterateD h j f ∘ fun t => z₀ + h₀ * t) ∘ fun x => (x - z₀) / h₀) (z₀ + h₀ * s) :=
            hDiff.comp (z₀ + h₀ * s) hInv.differentiableAt
          have hSimp : ((iterateD h j f ∘ fun t => z₀ + h₀ * t) ∘ fun x => (x - z₀) / h₀) =
              iterateD h j f := by
            funext x; dsimp only [Function.comp_apply]; congr 1; field_simp [hh₀]; ring
          rw [hSimp] at hBack
          exact hd hBack
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hNot, mul_zero]
    change h (z₀ + h₀ * s) * deriv (iterateD h j f) (z₀ + h₀ * s) =
      ht s * deriv (iterateD ht j g) s
    rw [← hEqFun, hComp]
    dsimp only [ht]
    field_simp [hh₀]

end OpenIntervalHolderSection

/-! ## `ClosedPatchJets` utilities for derivatives, rescaled section curves, and zero data -/

section ClosedPatchJetsHelpers

private theorem zero_holderData {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (β : ℝ) (k : ℕ) :
    HolderData U (0 : E → F) k β 0 := by
  let J := closedPatchJetsConst hU (0 : F) k
  refine ⟨J, fun _ => 0, 0, ⟨fun _ _ => le_rfl, le_rfl, ?_, ?_⟩, by simp⟩
  · intro j _ x _
    cases j <;> simp [J, closedPatchJetsConst]
  · intro x _ y _ _
    cases k <;> simp [J, closedPatchJetsConst]

private theorem eqOn_of_ae_eq_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] [T2Space F] {U : Set E} {f g : E → F}
    [MeasureSpace E] [BorelSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro x hx
  by_contra hne
  let V : Set E := Subtype.val '' {p : U | f p ≠ g p}
  have hContSub : Continuous (fun y : U => (f y, g y)) :=
    (hf.comp_continuous continuous_subtype_val fun y => y.2).prodMk
      (hg.comp_continuous continuous_subtype_val fun y => y.2)
  have hOpenPre : IsOpen {p : U | f p ≠ g p} :=
    isClosed_diagonal.isOpen_compl.preimage hContSub
  have hV_open : IsOpen V := hU.isOpenMap_subtype_val _ hOpenPre
  have hVx : x ∈ V := ⟨⟨x, hx⟩, hne, rfl⟩
  have hPos : 0 < volume V := hV_open.measure_pos volume ⟨x, hVx⟩
  have hV_sub_U : V ⊆ U := by
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hV_sub_ne : V ⊆ {y | f y ≠ g y} := by
    rintro _ ⟨⟨y, _⟩, hyne, rfl⟩
    exact hyne
  have hMeasZero : (volume.restrict U) {y | f y ≠ g y} = 0 := ae_iff.mp hae
  have hV_zero : volume V = 0 := by
    have h1 : (volume.restrict U) V = volume V := by
      rw [Measure.restrict_apply hV_open.measurableSet, inter_eq_left.mpr hV_sub_U]
    rw [← h1]
    exact le_antisymm ((measure_mono hV_sub_ne).trans hMeasZero.le) bot_le
  exact hPos.ne' hV_zero

private theorem closedPatchJets_restrict_half {h : ℝ → ℝ}
    (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h 5) {β B : ℝ} (hB : HolderBudget J β B) :
    ∃ J' : ClosedPatchJets (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) h 5, HolderBudget J' β B := by
  have hSub : Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) ⊆ Ioo (-1 : ℝ) 1 := fun _ hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hClSub : closure (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) ⊆ closure (Ioo (-1 : ℝ) 1) :=
    closure_mono hSub
  let J' : ClosedPatchJets (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) h 5 :=
    { isOpen := isOpen_Ioo
      contDiffOn := J.contDiffOn.mono hSub
      jet := J.jet
      agree := fun j hj s hs => by
        have hs' : s ∈ Ioo (-1 : ℝ) 1 := hSub hs
        have hCd : ContDiffAt ℝ (j : ℕ) h s :=
          (J.contDiffOn.of_le (by exact_mod_cast hj)).contDiffAt (isOpen_Ioo.mem_nhds hs')
        rw [J.agree j hj hs',
          iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioo.uniqueDiffOn hCd hs',
          iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioo.uniqueDiffOn hCd hs]
      continuous := fun j hj => (J.continuous j hj).mono hClSub }
  obtain ⟨M, H, hBd, hSum⟩ := hB
  refine ⟨J', M, H, ⟨hBd.M_nonneg, hBd.H_nonneg,
    fun j hj s hs => hBd.jet_le j hj s (hClSub hs),
    fun s₁ hs₁ s₂ hs₂ hne => hBd.increment_le s₁ (hClSub hs₁) s₂ (hClSub hs₂) hne⟩, hSum⟩

private theorem closedPatchJets_fderivWithin_of_gradientHolder {U : Set Cartesian} {f : Cartesian → Cartesian}
    {β B : ℝ} (hGrad : GradientHolderData U f 5 β B) :
    ∃ J' : ClosedPatchJets U (fderivWithin ℝ f U) 4, HolderBudget J' β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hGrad
  have hCd4 : ContDiffOn ℝ (4 : ℕ) (fderivWithin ℝ f U) U :=
    ((contDiffOn_succ_iff_fderivWithin J.isOpen.uniqueDiffOn).mp
      (by exact_mod_cast J.contDiffOn)).2.2
  let J' : ClosedPatchJets U (fderivWithin ℝ f U) 4 :=
    { isOpen := J.isOpen
      contDiffOn := hCd4
      jet := fun m x => continuousMultilinearCurryRightEquiv' ℝ m Cartesian Cartesian (J.jet (m + 1) x)
      agree := fun m hm x hx => by
        have hEq := iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := m) J.isOpen.uniqueDiffOn hx
        dsimp only [Function.comp_apply] at hEq
        rw [← J.agree (m + 1) (Nat.succ_le_succ hm) hx] at hEq
        have hApp := congrArg (continuousMultilinearCurryRightEquiv' ℝ m Cartesian Cartesian) hEq
        simpa only [LinearIsometryEquiv.apply_symm_apply] using hApp
      continuous := fun m hm =>
        (continuousMultilinearCurryRightEquiv' ℝ m Cartesian Cartesian).isometry.continuous.comp_continuousOn
          (J.continuous (m + 1) (Nat.succ_le_succ hm)) }
  have hSum' : ∑ m ∈ Finset.range 5, M (m + 1) + H ≤ B := by
    have hEqSum : ∑ m ∈ Finset.range 5, M (m + 1) = ∑ i ∈ Finset.Ico 1 6, M i := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add' (fun i => M i) 0 5 1]
    rwa [hEqSum]
  refine ⟨J', fun m => M (m + 1), H,
    ⟨fun m hm => hBd.M_nonneg (m + 1) (Nat.succ_le_succ hm), hBd.H_nonneg,
      fun m hm x hx => by
        change ‖continuousMultilinearCurryRightEquiv' ℝ m Cartesian Cartesian (J.jet (m + 1) x)‖ ≤ M (m + 1)
        rw [LinearIsometryEquiv.norm_map]
        exact hBd.jet_le (m + 1) (Nat.succ_le_succ hm) x hx,
      fun x hx y hy hxy => by
        change ‖continuousMultilinearCurryRightEquiv' ℝ 4 Cartesian Cartesian (J.jet 5 x) -
            continuousMultilinearCurryRightEquiv' ℝ 4 Cartesian Cartesian (J.jet 5 y)‖ ≤ H * dist x y ^ β
        rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact hBd.increment_le x hx y hy hxy⟩, hSum'⟩

private theorem closedPatchJets_deriv_of_succ {U : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (J : ClosedPatchJets U f (k + 1)) {β B : ℝ} (hB : HolderBudget J β B) :
    ∃ J' : ClosedPatchJets U (deriv f) k, HolderBudget J' β B := by
  have hCdF : ContDiffOn ℝ (k : ℕ) (fderivWithin ℝ f U) U :=
    ((contDiffOn_succ_iff_fderivWithin J.isOpen.uniqueDiffOn).mp
      (by simpa only [Nat.cast_succ] using J.contDiffOn)).2.2
  let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    calc
      ‖L u‖ = ‖u 1‖ := rfl
      _ ≤ ‖u‖ * ‖(1 : ℝ)‖ := u.le_opNorm 1
      _ = 1 * ‖u‖ := by simp [mul_comm]
  let Jf' : ClosedPatchJets U (fderivWithin ℝ f U) k :=
    { isOpen := J.isOpen
      contDiffOn := hCdF
      jet := fun m x => continuousMultilinearCurryRightEquiv' ℝ m ℝ ℝ (J.jet (m + 1) x)
      agree := fun m hm x hx => by
        have hEq := iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := m) J.isOpen.uniqueDiffOn hx
        dsimp only [Function.comp_apply] at hEq
        rw [← J.agree (m + 1) (Nat.succ_le_succ hm) hx] at hEq
        have hApp := congrArg (continuousMultilinearCurryRightEquiv' ℝ m ℝ ℝ) hEq
        simpa only [LinearIsometryEquiv.apply_symm_apply] using hApp
      continuous := fun m hm =>
        (continuousMultilinearCurryRightEquiv' ℝ m ℝ ℝ).isometry.continuous.comp_continuousOn
          (J.continuous (m + 1) (Nat.succ_le_succ hm)) }
  obtain ⟨M, H, hBd, hSum⟩ := hB
  have hSum' : ∑ m ∈ Finset.range (k + 1), M (m + 1) + H ≤ B := by
    have hSub : ∑ m ∈ Finset.range (k + 1), M (m + 1) ≤ ∑ i ∈ Finset.range (k + 2), M i := by
      rw [Finset.sum_range_succ' (fun i => M i) (k + 1)]
      exact le_add_of_nonneg_right (hBd.M_nonneg 0 (Nat.zero_le _))
    linarith [hBd.H_nonneg]
  have hBudF' : HolderBudget Jf' β B :=
    ⟨fun m => M (m + 1), H,
      ⟨fun m hm => hBd.M_nonneg (m + 1) (Nat.succ_le_succ hm), hBd.H_nonneg,
        fun m hm x hx => by
          change ‖continuousMultilinearCurryRightEquiv' ℝ m ℝ ℝ (J.jet (m + 1) x)‖ ≤ M (m + 1)
          rw [LinearIsometryEquiv.norm_map]
          exact hBd.jet_le (m + 1) (Nat.succ_le_succ hm) x hx,
        fun x hx y hy hxy => by
          change ‖continuousMultilinearCurryRightEquiv' ℝ k ℝ ℝ (J.jet (k + 1) x) -
              continuousMultilinearCurryRightEquiv' ℝ k ℝ ℝ (J.jet (k + 1) y)‖ ≤ H * dist x y ^ β
          rw [← map_sub, LinearIsometryEquiv.norm_map]
          exact hBd.increment_le x hx y hy hxy⟩, hSum'⟩
  have hComp := holderBudget_mono (holderBudget_closedPatchJetsCompCLM L hBudF')
    (mul_le_of_le_one_left (holderBudget_nonneg hBudF') hL)
  have hEqDeriv : EqOn (fun x => L (fderivWithin ℝ f U x)) (deriv f) U := fun x hx => by
    change (fderivWithin ℝ f U x) 1 = deriv f x
    rw [fderivWithin_of_isOpen J.isOpen hx]
    rfl
  let Jc := closedPatchJetsCompCLM L Jf'
  let Jd : ClosedPatchJets U (deriv f) k :=
    { isOpen := J.isOpen
      contDiffOn := Jc.contDiffOn.congr fun x hx => (hEqDeriv hx).symm
      jet := Jc.jet
      agree := fun m hm x hx => by
        rw [Jc.agree m hm hx]
        exact iteratedFDerivWithin_congr hEqDeriv hx m
      continuous := Jc.continuous }
  have hBud_one : HolderBudget Jc β B := by simpa only [one_mul] using hComp
  obtain ⟨Md, Hd, hBdd, hSumd⟩ := hBud_one
  exact ⟨Jd, Md, Hd, ⟨hBdd.M_nonneg, hBdd.H_nonneg, hBdd.jet_le, hBdd.increment_le⟩, hSumd⟩

private theorem closedPatchJets_id_half :
    ∃ J : ClosedPatchJets (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) id 4, ∀ {β : ℝ}, HolderBudget J β 2 := by
  let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_Ioo
  let L' : (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.id ℝ ℝ
  let Jf' : ClosedPatchJets U (fun _ : ℝ => L') 3 := closedPatchJetsConst hU L' 3
  have hL'_norm : ‖L'‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hJf'_bud : ∀ {β : ℝ}, HolderBudget Jf' β 1 := fun {β} =>
    holderBudget_mono (holderBudget_closedPatchJetsConst hU L' 3) (by simpa only using hL'_norm)
  let J_id := DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfFDeriv
    (U := U) (f := id) (f₀ := id) (f' := fun _ => L')
    continuous_id.continuousOn (fun _ _ => rfl)
    (fun s _ => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasFDerivWithinAt) Jf'
  refine ⟨J_id, fun {β} => ?_⟩
  obtain ⟨M', H', hBd', hSum'⟩ := hJf'_bud (β := β)
  have hBud := DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra.holderBound_closedPatchJetsOfFDeriv
    continuous_id.continuousOn (fun _ _ => rfl)
    (fun s _ => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasFDerivWithinAt) hBd'
    (M₀ := 1 / 2) (by norm_num) fun s hs => by
      rw [closure_Ioo (by norm_num : (-1 / 2 : ℝ) ≠ 1 / 2)] at hs
      change ‖s‖ ≤ 1 / 2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun j => match j with | 0 => 1 / 2 | m + 1 => M' m, H', hBud, ?_⟩
  rw [Finset.sum_range_succ']
  linarith

private theorem closedPatchJets_sectionCurve {ht : ℝ → ℝ}
    (Jh : ClosedPatchJets (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) ht 5) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hJh : HolderBudget Jh β 2)
    (hPos : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), 0 < ht s) (η : Transverse) (hη : η ∈ Metric.ball (0 : Transverse) 1) :
    let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
    let φ : ℝ → Cartesian := fun s => sectionPoint (ht s • η) s
    let φ' : ℝ → Cartesian := fun s => sectionPoint (deriv ht s • η) 1
    MapsTo φ U (unitSlab ht (1 / 2)) ∧
      (∀ s ∈ U, HasDerivAt φ (φ' s) s) ∧
      (∃ Jφ : ClosedPatchJets U φ 4, HolderBudget Jφ β 10) ∧
      (∃ Jφ' : ClosedPatchJets U φ' 4, HolderBudget Jφ' β 3) := by
  intro U φ φ'
  have hη_lt : ‖η‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hη
  have hMap : MapsTo φ U (unitSlab ht (1 / 2)) := by
    intro s hs
    refine ⟨abs_lt.mpr ⟨by simp [φ, sectionPoint]; linarith [hs.1], by simp [φ, sectionPoint]; linarith [hs.2]⟩, ?_⟩
    have hTrans : transversePart (φ s) = ht s • η := by
      ext i; fin_cases i <;> rfl
    change ‖transversePart (φ s)‖ < ht s
    rw [hTrans, norm_smul, Real.norm_of_nonneg (hPos s hs).le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hη_lt (hPos s hs)
  let e_η : Cartesian := WithLp.toLp 2 ![η 0, η 1, 0]
  have heη_norm : ‖e_η‖ ≤ 1 := by
    have hSq : ‖e_η‖ ^ 2 = ‖η‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [e_η]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [hSq]
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hη_lt.le)
  have heAx_norm : ‖eAxial‖ ≤ 1 := by
    have h : ‖eAxial‖ = 1 := by simp [eAxial, PiLp.norm_single]
    exact h.le
  have hφ_eq : φ = fun s => ht s • e_η + s • eAxial := by
    funext s; ext i; fin_cases i <;> simp [φ, sectionPoint, e_η, eAxial]
  have hφ'_eq : φ' = fun s => deriv ht s • e_η + eAxial := by
    funext s; ext i; fin_cases i <;> simp [φ', sectionPoint, e_η, eAxial]
  let L_pair : ℝ × ℝ →L[ℝ] Cartesian :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e_η + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight eAxial
  have hDeriv : ∀ s ∈ U, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hDiff_ht : DifferentiableAt ℝ ht s :=
      ((Jh.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds hs)
    have hD := L_pair.hasFDerivAt.comp_hasDerivAt s (hDiff_ht.hasDerivAt.prodMk (hasDerivAt_id s))
    have hL1 : (⇑L_pair ∘ fun x : ℝ => (ht x, id x)) = φ := by
      funext t; rw [hφ_eq]; rfl
    have hL2 : L_pair (deriv ht s, 1) = φ' s := by
      rw [hφ'_eq]; change deriv ht s • e_η + (1 : ℝ) • eAxial = _; rw [one_smul]
    rw [hL1, hL2] at hD
    exact hD
  let L_η : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight e_η
  let L_ax : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight eAxial
  have hLη : ‖L_η‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    change ‖r • e_η‖ ≤ 1 * ‖r‖
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg r) heη_norm
  have hLax : ‖L_ax‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    change ‖r • eAxial‖ ≤ 1 * ‖r‖
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg r) heAx_norm
  let Jh4 := closedPatchJetsOfLe Jh (by norm_num : 4 ≤ 5)
  have hJh4 : HolderBudget Jh4 β 8 := by
    simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using
      holderBudget_ofLe_convex (convex_Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) Jh hβ₀ hβ₁ hJh (by norm_num : 4 ≤ 5)
  obtain ⟨J_id, hJid⟩ := closedPatchJets_id_half
  have hC1 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM L_η hJh4)
    (mul_le_of_le_one_left (holderBudget_nonneg hJh4) hLη)
  have hC2 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM L_ax (hJid (β := β)))
    (mul_le_of_le_one_left (holderBudget_nonneg (hJid (β := β))) hLax)
  have hAdd := holderBudget_closedPatchJetsAdd hC1 hC2
  have hφ_jets : ∃ Jφ : ClosedPatchJets U φ 4, HolderBudget Jφ β 10 := by
    let Jsum := closedPatchJetsAdd (closedPatchJetsCompCLM L_η Jh4) (closedPatchJetsCompCLM L_ax J_id)
    have hEqFun : EqOn (fun x => L_η (ht x) + L_ax (id x)) φ U := fun s _ => by
      rw [hφ_eq]; rfl
    let Jφ : ClosedPatchJets U φ 4 :=
      { isOpen := Jsum.isOpen
        contDiffOn := Jsum.contDiffOn.congr hEqFun.symm
        jet := Jsum.jet
        agree := fun m hm x hx => by
          rw [Jsum.agree m hm hx]
          exact iteratedFDerivWithin_congr hEqFun hx m
        continuous := Jsum.continuous }
    obtain ⟨Ms, Hs, hBds, hSums⟩ := hAdd
    refine ⟨Jφ, Ms, Hs, ⟨hBds.M_nonneg, hBds.H_nonneg, hBds.jet_le, hBds.increment_le⟩,
      by simpa only [show (8 : ℝ) + 2 = 10 by norm_num] using hSums⟩
  obtain ⟨J_ht', hJ_ht'⟩ := closedPatchJets_deriv_of_succ Jh hJh
  have hC1' := holderBudget_mono (holderBudget_closedPatchJetsCompCLM L_η hJ_ht')
    (mul_le_of_le_one_left (holderBudget_nonneg hJ_ht') hLη)
  have hConst := holderBudget_mono (holderBudget_closedPatchJetsConst (isOpen_Ioo : IsOpen U) eAxial 4)
    heAx_norm (β := β)
  have hAdd' := holderBudget_closedPatchJetsAdd hC1' hConst
  have hφ'_jets : ∃ Jφ' : ClosedPatchJets U φ' 4, HolderBudget Jφ' β 3 := by
    let Jsum' := closedPatchJetsAdd (closedPatchJetsCompCLM L_η J_ht')
      (closedPatchJetsConst (isOpen_Ioo : IsOpen U) eAxial 4)
    have hEqFun' : EqOn (fun x => L_η (deriv ht x) + eAxial) φ' U := fun s _ => by
      rw [hφ'_eq]; rfl
    let Jφ' : ClosedPatchJets U φ' 4 :=
      { isOpen := Jsum'.isOpen
        contDiffOn := Jsum'.contDiffOn.congr hEqFun'.symm
        jet := Jsum'.jet
        agree := fun m hm x hx => by
          rw [Jsum'.agree m hm hx]
          exact iteratedFDerivWithin_congr hEqFun' hx m
        continuous := Jsum'.continuous }
    obtain ⟨Ms', Hs', hBds', hSums'⟩ := hAdd'
    exact ⟨Jφ', Ms', Hs', ⟨hBds'.M_nonneg, hBds'.H_nonneg, hBds'.jet_le, hBds'.increment_le⟩,
      by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hSums'⟩
  exact ⟨hMap, hDeriv, hφ_jets, hφ'_jets⟩

end ClosedPatchJetsHelpers

/-! ## Parametric ball-mean differentiation and Hölder bounds -/

section ParametricBallMean

private theorem volume_real_ball_transverse_one :
    volume.real (Metric.ball (0 : Transverse) 1) = Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball]
  have hCard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hCard, show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem iteratedDeriv_joint_continuousOn {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {U₁ : Set ℝ} {U₂ : Set E₁} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {F : ℝ × E₁ → ℝ} {k : ℕ} (hF : ContDiffOn ℝ (k : ℕ) F (U₁ ×ˢ U₂)) :
    ∀ j ≤ k, ContinuousOn (fun p : ℝ × E₁ => iteratedDeriv j (fun t => F (t, p.2)) p.1) (U₁ ×ˢ U₂) := by
  let L : ℝ →L[ℝ] ℝ × E₁ := ContinuousLinearMap.inl ℝ ℝ E₁
  have hFDeriv : ∀ j ≤ k, ∀ p ∈ U₁ ×ˢ U₂,
      iteratedFDeriv ℝ j (fun t => F (t, p.2)) p.1 =
        (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂) p).compContinuousLinearMap (fun _ => L) := by
    intro j
    induction j with
    | zero =>
      intro _ p _
      apply ContinuousMultilinearMap.ext
      intro v
      simp [iteratedFDeriv_zero_apply, iteratedFDerivWithin_zero_apply]
    | succ j ih =>
      intro hj_succ p hp
      have hj_le : j ≤ k := Nat.le_of_succ_le hj_succ
      have hLine_cd : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ) (fun t : ℝ => F (t, p.2)) U₁ :=
        (hF.of_le (by exact_mod_cast hj_succ : (((j + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (k : ℕ))).comp
          (contDiffOn_id.prodMk contDiffOn_const) fun t ht => ⟨ht, hp.2⟩
      have hLine_eq : ∀ t ∈ U₁,
          iteratedFDeriv ℝ j (fun u => F (u, p.2)) t =
            iteratedFDerivWithin ℝ j (fun u => F (u, p.2)) U₁ t := by
        intro t ht
        have ht_cd : ContDiffAt ℝ (j : ℕ) (fun u => F (u, p.2)) t :=
          (hLine_cd.of_le (by exact_mod_cast Nat.le_succ j)).contDiffAt (hU₁.mem_nhds ht)
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hU₁.uniqueDiffOn ht_cd ht).symm
      have hg_diffW : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j (fun u => F (u, p.2)) U₁) U₁ :=
        hLine_cd.differentiableOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.lt_succ_self j : (j : WithTop ℕ∞) < ((j + 1 : ℕ) : ℕ)) hU₁.uniqueDiffOn
      have hg_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun u => F (u, p.2))) p.1 :=
        (hg_diffW.differentiableAt (hU₁.mem_nhds hp.1)).congr_of_eventuallyEq
          (Eventually.mono (hU₁.mem_nhds hp.1) fun t ht => hLine_eq t ht)
      have hF_diffW : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂)) (U₁ ×ˢ U₂) :=
        (hF.of_le (by exact_mod_cast hj_succ : (((j + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (k : ℕ))).differentiableOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.lt_succ_self j : (j : WithTop ℕ∞) < ((j + 1 : ℕ) : ℕ)) (hU₁.prod hU₂).uniqueDiffOn
      have hF_diff : DifferentiableAt ℝ (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂)) p :=
        hF_diffW.differentiableAt ((hU₁.prod hU₂).mem_nhds hp)
      rw [iteratedFDeriv_succ_eq_comp_left]
      apply ContinuousMultilinearMap.ext
      intro v
      dsimp only [Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      let A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) ℝ (Fin.tail v)
      have hAppL : HasFDerivAt (fun t => iteratedFDeriv ℝ j (fun u => F (u, p.2)) t (Fin.tail v))
          (A.comp (fderiv ℝ (iteratedFDeriv ℝ j (fun u => F (u, p.2))) p.1)) p.1 :=
        A.hasFDerivAt.comp p.1 hg_diff.hasFDerivAt
      let B : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × E₁) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × E₁) ℝ (fun i => L (Fin.tail v i))
      have hShift : HasFDerivAt (fun t : ℝ => (t, p.2)) L p.1 := by
        simpa [L] using ((hasFDerivAt_const (0, p.2) p.1).add L.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by ext <;> simp [L])
      have hAppR : HasFDerivAt
          (fun t => (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂) (t, p.2)) (fun i => L (Fin.tail v i)))
          (B.comp ((fderiv ℝ (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂)) p).comp L)) p.1 :=
        B.hasFDerivAt.comp p.1 (hF_diff.hasFDerivAt.comp p.1 hShift)
      have hEvEq : (fun t => iteratedFDeriv ℝ j (fun u => F (u, p.2)) t (Fin.tail v)) =ᶠ[𝓝 p.1]
          (fun t => (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂) (t, p.2)) (fun i => L (Fin.tail v i))) :=
        Eventually.mono (hU₁.mem_nhds hp.1) fun t ht => by
          dsimp only
          rw [ih hj_le (t, p.2) ⟨ht, hp.2⟩]
          rfl
      have hDerivEq := (hAppL.congr_of_eventuallyEq hEvEq.symm).unique hAppR
      have hLHS : ((fderiv ℝ (iteratedFDeriv ℝ j (fun u => F (u, p.2))) p.1) (v 0)) (Fin.tail v) =
          (A.comp (fderiv ℝ (iteratedFDeriv ℝ j (fun u => F (u, p.2))) p.1)) (v 0) := rfl
      rw [hLHS, hDerivEq]
      have hSucc := congrFun (iteratedFDerivWithin_succ_eq_comp_left (𝕜 := ℝ)
        (s := U₁ ×ˢ U₂) (f := F) (n := j)) p
      change ((fderiv ℝ (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂)) p) (L (v 0))) (fun i => L (Fin.tail v i)) =
        (iteratedFDerivWithin ℝ (j + 1) F (U₁ ×ˢ U₂) p) (fun i => L (v i))
      rw [hSucc, Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
        fderivWithin_of_isOpen (hU₁.prod hU₂) hp]
      rfl

  intro j hj
  have hContF := hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) (hU₁.prod hU₂).uniqueDiffOn
  have hEval : ContinuousOn
      (fun p : ℝ × E₁ => (iteratedFDerivWithin ℝ j F (U₁ ×ˢ U₂) p) (fun _ : Fin j => L (1 : ℝ)))
      (U₁ ×ˢ U₂) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × E₁) ℝ
      (fun _ => L (1 : ℝ))).continuous.comp_continuousOn hContF
  refine hEval.congr fun p hp => ?_
  rw [iteratedDeriv_eq_iteratedFDeriv, hFDeriv j hj p hp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]

private theorem continuousOn_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {V : Set Y} {f : X × Y → Z}
    (hf : ContinuousOn f (U ×ˢ V)) {x : X} (hx : x ∈ U) :
    ContinuousOn (fun y => f (x, y)) V :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hx, hy⟩

private theorem exists_ball_mean_deriv_holder (α₅ : ℝ) (hα₀ : 0 < α₅) (hα₁ : α₅ < 1) :
    ∃ C_int ≥ 0, ∀ {ht : ℝ → ℝ} (Jh : ClosedPatchJets (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) ht 5),
      HolderBudget Jh α₅ 2 →
      (∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), 0 < ht s) →
      ∀ {Wr : Cartesian → Cartesian} {BW : ℝ},
        GradientHolderData (unitSlab ht (1 / 2)) Wr 5 α₅ BW →
        (∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ),
          HasDerivAt
            (fun t => (1 / Real.pi) *
              ∫ η in Metric.ball (0 : Transverse) 1, Wr (sectionPoint (ht t • η) t) 2)
            ((1 / Real.pi) *
              ∫ η in Metric.ball (0 : Transverse) 1,
                ((fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (sectionPoint (ht s • η) s))
                  (sectionPoint (deriv ht s • η) 1)) 2) s) ∧
        OpenIntervalHolder (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ))
          (fun s => (1 / Real.pi) *
            ∫ η in Metric.ball (0 : Transverse) 1,
              ((fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (sectionPoint (ht s • η) s))
                (sectionPoint (deriv ht s • η) 1)) 2)
          4 α₅ (C_int * BW) := by
  obtain ⟨C_comp, hC_comp_nn, hCompGen⟩ :=
    exists_closedPatchJets_comp (E := ℝ) (V := Cartesian) 4 α₅ 10 hα₀.le hα₁.le (by norm_num)
  obtain ⟨C_bil, hC_bil_nn, hBilGen⟩ := exists_closedPatchJets_bilinear (E := ℝ) 4
  refine ⟨3 * C_bil * C_comp, by positivity, ?_⟩
  intro ht Jh hJh hPos Wr BW hWr
  let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_Ioo
  let B₁ : Set Transverse := Metric.ball (0 : Transverse) 1
  have hB₁_lt : volume B₁ < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hVolB₁ : volume.real B₁ = Real.pi := volume_real_ball_transverse_one
  have hSlab_open : IsOpen (unitSlab ht (1 / 2)) :=
    isOpen_unitSlab fun z hz =>
      ((Jh.contDiffOn.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 5)).continuousOn.continuousAt
        (hU.mem_nhds ⟨by linarith [hz.1], hz.2⟩))
  obtain ⟨J_DW, hJ_DW⟩ := closedPatchJets_fderivWithin_of_gradientHolder hWr
  have hBW_nn : 0 ≤ BW := holderBudget_nonneg hJ_DW
  let L₂ : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hL₂_norm : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simpa [L₂, one_mul] using PiLp.norm_apply_le x (2 : Fin 3)
  let φ : Transverse → ℝ → Cartesian := fun η s => sectionPoint (ht s • η) s
  let φ' : Transverse → ℝ → Cartesian := fun η s => sectionPoint (deriv ht s • η) 1
  let g : Transverse → ℝ → ℝ := fun η s =>
    ((fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (φ η s)) (φ' η s)) 2
  have hg_holder : ∀ η ∈ B₁, OpenIntervalHolder U (g η) 4 α₅ (3 * C_bil * C_comp * BW) := by
    intro η hη
    obtain ⟨hMap, _, ⟨Jφ, hJφ⟩, ⟨Jφ', hJφ'⟩⟩ :=
      closedPatchJets_sectionCurve Jh hα₀.le hα₁.le hJh hPos η hη
    obtain ⟨J_comp, hJ_comp⟩ :=
      hCompGen (W_sp := Cartesian →L[ℝ] Cartesian) (convex_Ioo _ _) hMap Jφ J_DW hJφ hJ_DW
    obtain ⟨J_prod, hJ_prod⟩ :=
      hBilGen (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian)) 1 zero_le_one
        (fun u v => by change ‖u v‖ ≤ 1 * ‖u‖ * ‖v‖; rw [one_mul]; exact u.le_opNorm v)
        (convex_Ioo _ _) J_comp Jφ' hα₀.le hα₁.le hJ_comp hJφ'
    have hComp2 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM L₂ hJ_prod)
      (mul_le_of_le_one_left (holderBudget_nonneg hJ_prod) hL₂_norm)
    have hBud_eq : C_bil * 1 * (C_comp * BW) * 3 = 3 * C_bil * C_comp * BW := by ring
    rw [hBud_eq] at hComp2
    exact OpenIntervalHolder.of_closedPatchJets hU (closedPatchJetsCompCLM L₂ J_prod) hComp2
  let ι : Transverse →L[ℝ] Cartesian :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)
  have hι_norm : ∀ η : Transverse, ‖ι η‖ ≤ ‖η‖ := by
    intro η
    have hSq : ‖ι η‖ ^ 2 = ‖η‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp [ι]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.le
  have hφ_vec : ∀ η s, φ η s = ht s • ι η + s • eAxial := fun η s => by
    ext i; fin_cases i <;> simp [φ, sectionPoint, ι, eAxial]
  have hφ'_vec : ∀ η s, φ' η s = deriv ht s • ι η + eAxial := fun η s => by
    ext i; fin_cases i <;> simp [φ', sectionPoint, ι, eAxial]
  let Φ : ℝ × Transverse → Cartesian := fun p => ht p.1 • ι p.2 + p.1 • eAxial
  let Φ' : ℝ × Transverse → Cartesian := fun p => deriv ht p.1 • ι p.2 + eAxial
  have hΦ_maps : MapsTo Φ (U ×ˢ B₁) (unitSlab ht (1 / 2)) := by
    intro p hp
    have hMem := (closedPatchJets_sectionCurve Jh hα₀.le hα₁.le hJh hPos p.2 hp.2).1 hp.1
    simpa only [Φ, ← hφ_vec] using hMem
  have hht4 : ContDiffOn ℝ (4 : ℕ) ht U := Jh.contDiffOn.of_le (by norm_num)
  have hht'4 : ContDiffOn ℝ (4 : ℕ) (deriv ht) U :=
    (closedPatchJets_deriv_of_succ Jh hJh).choose.contDiffOn
  have hι4 : ContDiff ℝ (4 : ℕ) ι := ι.contDiff.of_le le_top
  have hΦ_cd : ContDiffOn ℝ (4 : ℕ) Φ (U ×ˢ B₁) :=
    ((hht4.comp contDiffOn_fst fun _ hp => hp.1).smul
      (hι4.contDiffOn.comp contDiffOn_snd fun _ _ => mem_univ _)).add
      (contDiffOn_fst.smul contDiffOn_const)
  have hΦ'_cd : ContDiffOn ℝ (4 : ℕ) Φ' (U ×ˢ B₁) :=
    ((hht'4.comp contDiffOn_fst fun _ hp => hp.1).smul
      (hι4.contDiffOn.comp contDiffOn_snd fun _ _ => mem_univ _)).add
      contDiffOn_const
  let F_joint : ℝ × Transverse → ℝ :=
    fun p => L₂ ((fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (Φ p)) (Φ' p))
  have hApply_cd : ContDiffOn ℝ (4 : ℕ)
      (fun p : ℝ × Transverse => (fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (Φ p)) (Φ' p)) (U ×ˢ B₁) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).contDiff.of_le
      le_top).comp_contDiffOn ((J_DW.contDiffOn.comp hΦ_cd hΦ_maps).prodMk hΦ'_cd)
  have hF_joint_cd : ContDiffOn ℝ (4 : ℕ) F_joint (U ×ˢ B₁) :=
    (L₂.contDiff.of_le le_top).comp_contDiffOn hApply_cd
  have hF_joint_eq : ∀ p : ℝ × Transverse, F_joint p = g p.2 p.1 := fun p => by
    simp [F_joint, g, L₂, Φ, Φ', hφ_vec, hφ'_vec]
  have hg_contOn : ∀ j ≤ 4, ContinuousOn (fun p : ℝ × Transverse => iteratedDeriv j (g p.2) p.1) (U ×ˢ B₁) := by
    intro j hj
    exact (iteratedDeriv_joint_continuousOn hU Metric.isOpen_ball hF_joint_cd j hj).congr
      fun p _ => by simp only [hF_joint_eq]
  obtain ⟨J_W, hJW_empty⟩ := hWr
  have hW_joint_cont : ContinuousOn (fun p : ℝ × Transverse => Wr (Φ p) 2) (U ×ˢ B₁) :=
    L₂.continuous.comp_continuousOn (J_W.contDiffOn.continuousOn.comp hΦ_cd.continuousOn hΦ_maps)
  have hg_meas : ∀ j ≤ 4, ∀ s ∈ U, AEStronglyMeasurable (fun η => iteratedDeriv j (g η) s) (volume.restrict B₁) := by
    intro j hj s hs
    have hCont : ContinuousOn (fun η => iteratedDeriv j (g η) s) B₁ :=
      continuousOn_slice (hg_contOn j hj) hs
    exact hCont.aestronglyMeasurable measurableSet_ball
  have hg_int : ∀ j ≤ 4, ∀ s ∈ U, Integrable (fun η => iteratedDeriv j (g η) s) (volume.restrict B₁) := by
    intro j hj s hs
    refine (integrableOn_const (C := 3 * C_bil * C_comp * BW) (hs := hB₁_lt.ne)).mono'
      (hg_meas j hj s hs) ?_
    exact ae_restrict_of_forall_mem measurableSet_ball fun η hη => by
      simpa only [Real.norm_eq_abs] using (hg_holder η hη).bound j hj s hs
  have hDW_norm : ∀ y ∈ unitSlab ht (1 / 2), ‖fderivWithin ℝ Wr (unitSlab ht (1 / 2)) y‖ ≤ BW := by
    intro y hy
    obtain ⟨M_DW, H_DW, hBd_DW, hSum_DW⟩ := hJ_DW
    have hEq0 : fderivWithin ℝ Wr (unitSlab ht (1 / 2)) y = (J_DW.jet 0 y) Fin.elim0 := by
      rw [J_DW.agree 0 (Nat.zero_le 4) hy, iteratedFDerivWithin_zero_apply]
    have hM0_le : M_DW 0 ≤ BW := by
      have h0 : M_DW 0 ≤ ∑ i ∈ Finset.range 5, M_DW i :=
        Finset.single_le_sum (fun i hi => hBd_DW.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (Finset.mem_range.mpr (by norm_num))
      linarith [hBd_DW.H_nonneg, hSum_DW]
    calc
      ‖fderivWithin ℝ Wr (unitSlab ht (1 / 2)) y‖
          = ‖(J_DW.jet 0 y) Fin.elim0‖ := by rw [hEq0]
      _ ≤ ‖J_DW.jet 0 y‖ * ∏ _ : Fin 0, ‖(Fin.elim0 : Fin 0 → Cartesian) _‖ := (J_DW.jet 0 y).le_opNorm _
      _ = ‖J_DW.jet 0 y‖ := by simp
      _ ≤ M_DW 0 := hBd_DW.jet_le 0 (Nat.zero_le 4) y (subset_closure hy)
      _ ≤ BW := hM0_le
  have hW_int : ∀ s ∈ U, Integrable (fun η => Wr (φ η s) 2) (volume.restrict B₁) := by
    intro s hs
    have hMeas : AEStronglyMeasurable (fun η => Wr (φ η s) 2) (volume.restrict B₁) := by
      have hCont : ContinuousOn (fun η => Wr (φ η s) 2) B₁ := by
        refine (continuousOn_slice hW_joint_cont hs).congr fun η _ => ?_
        simp only [Φ, hφ_vec]
      exact hCont.aestronglyMeasurable measurableSet_ball
    let C_s : ℝ := |Wr (φ 0 s) 2| + BW * ht s
    refine (integrableOn_const (C := C_s) (hs := hB₁_lt.ne)).mono' hMeas ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun η hη => ?_
    have hη_lt : ‖η‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hη
    let γ : ℝ → Cartesian := fun t => t • (ht s • ι η) + s • eAxial
    have hγ_maps : MapsTo γ (Icc 0 1) (unitSlab ht (1 / 2)) := by
      intro t ht_mem
      have hγ_ax : γ t 2 = s := by simp [γ, ι, eAxial]
      refine ⟨abs_lt.mpr ⟨by rw [hγ_ax]; linarith [hs.1], by rw [hγ_ax]; linarith [hs.2]⟩, ?_⟩
      have hTrans : transversePart (γ t) = (t * ht s) • η := by
        ext i; fin_cases i <;> simp [γ, transversePart, ι, eAxial, mul_comm, mul_assoc]
      change ‖transversePart (γ t)‖ < ht (γ t 2)
      rw [hγ_ax, hTrans, norm_smul, Real.norm_of_nonneg (mul_nonneg ht_mem.1 (hPos s hs).le)]
      calc
        t * ht s * ‖η‖ ≤ (1 * ht s) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_mem.2 (hPos s hs).le) (norm_nonneg _)
        _ = ht s * ‖η‖ := by rw [one_mul]
        _ < ht s * 1 := mul_lt_mul_of_pos_left hη_lt (hPos s hs)
        _ = ht s := mul_one _
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (Wr ∘ γ) (fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t) (ht s • ι η))
          (Icc (0 : ℝ) 1) t := by
      intro t ht_mem
      have hWr_at : HasFDerivAt Wr (fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t)) (γ t) := by
        have hDiff_at : DifferentiableAt ℝ Wr (γ t) :=
          ((J_W.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
            (hSlab_open.mem_nhds (hγ_maps ht_mem))
        rw [fderivWithin_of_isOpen hSlab_open (hγ_maps ht_mem)]
        exact hDiff_at.hasFDerivAt
      have hγ_at : HasDerivAt γ (ht s • ι η) t := by
        rw [hasDerivAt_iff_tendsto]
        have hZero : ∀ u : ℝ, γ u - γ t - (u - t) • (ht s • ι η) = 0 := fun u => by
          ext i; fin_cases i <;> simp [γ, ι, eAxial] <;> ring
        have hConst0 : (fun u : ℝ => ‖u - t‖⁻¹ * ‖γ u - γ t - (u - t) • (ht s • ι η)‖) = fun _ => 0 := by
          funext u; rw [hZero u, norm_zero, mul_zero]
        simpa only [hConst0] using tendsto_const_nhds
      exact (hWr_at.comp_hasDerivAt t hγ_at).hasDerivWithinAt
    have hSlope : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t) (ht s • ι η)‖ ≤ BW * ht s := by
      intro t ht_mem
      calc
        ‖fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t) (ht s • ι η)‖
            ≤ ‖fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t)‖ * ‖ht s • ι η‖ :=
              (fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (γ t)).le_opNorm _
        _ ≤ BW * (ht s * 1) := by
              refine mul_le_mul (hDW_norm (γ t) (hγ_maps ht_mem)) ?_ (norm_nonneg _) hBW_nn
              rw [norm_smul, Real.norm_of_nonneg (hPos s hs).le]
              exact mul_le_mul_of_nonneg_left ((hι_norm η).trans hη_lt.le) (hPos s hs).le
        _ = BW * ht s := by ring
    have hMV := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hγ_deriv hSlope (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hDiff_norm : ‖Wr (φ η s) - Wr (φ 0 s)‖ ≤ BW * ht s := by
      have h1 : γ 1 = φ η s := by simp [γ, hφ_vec]
      have h0 : γ 0 = φ 0 s := by simp [γ, hφ_vec]
      simpa only [Function.comp_apply, h1, h0, sub_zero, norm_one, mul_one] using hMV
    have hCoord : |Wr (φ η s) 2 - Wr (φ 0 s) 2| ≤ BW * ht s := by
      calc
        |Wr (φ η s) 2 - Wr (φ 0 s) 2| = ‖(Wr (φ η s) - Wr (φ 0 s)) 2‖ := rfl
        _ ≤ ‖Wr (φ η s) - Wr (φ 0 s)‖ := PiLp.norm_apply_le _ (2 : Fin 3)
        _ ≤ BW * ht s := hDiff_norm
    change ‖Wr (φ η s) 2‖ ≤ C_s
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (Wr (φ η s) 2) (Wr (φ 0 s) 2), hCoord]
  have hWr_hasDeriv : ∀ η ∈ B₁, ∀ s ∈ U, HasDerivAt (fun t => Wr (φ η t) 2) (g η s) s := by
    intro η hη s hs
    obtain ⟨hMap, hDeriv_φ, _, _⟩ := closedPatchJets_sectionCurve Jh hα₀.le hα₁.le hJh hPos η hη
    have hDiffW : DifferentiableAt ℝ Wr (φ η s) :=
      ((J_W.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hSlab_open.mem_nhds (hMap hs))
    have hWr_fderiv : HasFDerivAt Wr (fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (φ η s)) (φ η s) := by
      rw [fderivWithin_of_isOpen hSlab_open (hMap hs)]
      exact hDiffW.hasFDerivAt
    exact L₂.hasFDerivAt.comp_hasDerivAt s (hWr_fderiv.comp_hasDerivAt s (hDeriv_φ s hs))
  let w_raw : ℝ → ℝ := fun s => ∫ η in B₁, Wr (φ η s) 2
  let G_raw : ℕ → ℝ → ℝ := fun j s => ∫ η in B₁, iteratedDeriv j (g η) s
  have hw_deriv : ∀ s ∈ U, HasDerivAt w_raw (G_raw 0 s) s := by
    intro s₀ hs₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs := hU.mem_nhds hs₀)
      (hF_meas := Eventually.mono (hU.mem_nhds hs₀) fun s hs => (hW_int s hs).aestronglyMeasurable)
      (hF_int := hW_int s₀ hs₀)
      (hF'_meas := hg_meas 0 (Nat.zero_le 4) s₀ hs₀)
      (h_bound := ae_restrict_of_forall_mem measurableSet_ball fun η hη s hs => by
        simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using (hg_holder η hη).bound 0 (Nat.zero_le 4) s hs)
      (bound_integrable := integrableOn_const (C := 3 * C_bil * C_comp * BW) (hs := hB₁_lt.ne))
      (h_diff := ae_restrict_of_forall_mem measurableSet_ball fun η hη s hs =>
        hWr_hasDeriv η hη s hs)).2
  have hG_step : ∀ j < 4, ∀ s ∈ U, HasDerivAt (G_raw j) (G_raw (j + 1) s) s := by
    intro j hj s₀ hs₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs := hU.mem_nhds hs₀)
      (hF_meas := Eventually.mono (hU.mem_nhds hs₀) fun s hs => hg_meas j hj.le s hs)
      (hF_int := hg_int j hj.le s₀ hs₀)
      (hF'_meas := hg_meas (j + 1) hj s₀ hs₀)
      (h_bound := ae_restrict_of_forall_mem measurableSet_ball fun η hη s hs => by
        simpa only [Real.norm_eq_abs] using (hg_holder η hη).bound (j + 1) hj s hs)
      (bound_integrable := integrableOn_const (C := 3 * C_bil * C_comp * BW) (hs := hB₁_lt.ne))
      (h_diff := ae_restrict_of_forall_mem measurableSet_ball fun η hη s hs => by
        have hCd_at : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ) (g η) s :=
          ((hg_holder η hη).contDiffOn.of_le (by exact_mod_cast (hj : j + 1 ≤ 4))).contDiffAt
            (hU.mem_nhds hs)
        have hDiff_fderiv : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j (g η) U) U :=
          (hg_holder η hη).contDiffOn.differentiableOn_iteratedFDerivWithin
            (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj) :
              (j : WithTop ℕ∞) < (4 : ℕ)) hU.uniqueDiffOn
        have hEq_iter : ∀ t ∈ U, iteratedDeriv j (g η) t = (iteratedFDerivWithin ℝ j (g η) U t) (fun _ => 1) := by
          intro t ht
          have hCt : ContDiffAt ℝ (j : ℕ) (g η) t :=
            ((hg_holder η hη).contDiffOn.of_le (by exact_mod_cast hj.le)).contDiffAt (hU.mem_nhds ht)
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hCt ht]
        have hDiff_iter : DifferentiableAt ℝ (iteratedDeriv j (g η)) s :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) ℝ
            (fun _ => (1 : ℝ))).differentiableAt.comp s (hDiff_fderiv.differentiableAt (hU.mem_nhds hs))).congr_of_eventuallyEq
            (Eventually.mono (hU.mem_nhds hs) fun t ht => hEq_iter t ht)
        rw [iteratedDeriv_succ]
        exact hDiff_iter.hasDerivAt)).2
  have hG4_holder : ∀ s₁ ∈ U, ∀ s₂ ∈ U,
      |G_raw 4 s₁ - G_raw 4 s₂| ≤ (Real.pi * (3 * C_bil * C_comp * BW)) * |s₁ - s₂| ^ α₅ := by
    intro s₁ hs₁ s₂ hs₂
    have hSub : G_raw 4 s₁ - G_raw 4 s₂ =
        ∫ η in B₁, (iteratedDeriv 4 (g η) s₁ - iteratedDeriv 4 (g η) s₂) :=
      (integral_sub (hg_int 4 le_rfl s₁ hs₁) (hg_int 4 le_rfl s₂ hs₂)).symm
    rw [hSub, ← Real.norm_eq_abs]
    calc
      ‖∫ η in B₁, (iteratedDeriv 4 (g η) s₁ - iteratedDeriv 4 (g η) s₂)‖
          ≤ (3 * C_bil * C_comp * BW * |s₁ - s₂| ^ α₅) * volume.real B₁ :=
            norm_setIntegral_le_of_norm_le_const hB₁_lt fun η hη => by
              simpa only [Real.norm_eq_abs] using (hg_holder η hη).holder s₁ hs₁ s₂ hs₂
      _ = (Real.pi * (3 * C_bil * C_comp * BW)) * |s₁ - s₂| ^ α₅ := by
            rw [hVolB₁]; ring
  have hG4_cont : ContinuousOn (G_raw 4) U := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    let K : ℝ := Real.pi * (3 * C_bil * C_comp * BW) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨((ε / 2) / K) ^ (1 / α₅), Real.rpow_pos_of_pos (div_pos (half_pos hε) hK_pos) _,
      fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hK_ge : Real.pi * (3 * C_bil * C_comp * BW) ≤ K := by linarith
    have hPow : |s - s₀| ^ α₅ ≤ (((ε / 2) / K) ^ (1 / α₅)) ^ α₅ :=
      Real.rpow_le_rpow (abs_nonneg _) hdist.le hα₀.le
    have hCancel : (((ε / 2) / K) ^ (1 / α₅)) ^ α₅ = (ε / 2) / K := by
      rw [← Real.rpow_mul (div_pos (half_pos hε) hK_pos).le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
    calc
      |G_raw 4 s - G_raw 4 s₀|
          ≤ (Real.pi * (3 * C_bil * C_comp * BW)) * |s - s₀| ^ α₅ := hG4_holder s hs s₀ hs₀
      _ ≤ K * ((ε / 2) / K) := by
            refine mul_le_mul hK_ge (hPow.trans_eq hCancel) (Real.rpow_nonneg (abs_nonneg _) _) hK_pos.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hK_pos.ne'
      _ < ε := half_lt_self hε
  have hG_cd : ∀ k ≤ 4, ContDiffOn ℝ (k : ℕ) (G_raw (4 - k)) U := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, Nat.cast_zero, contDiffOn_zero]
      exact hG4_cont
    | succ k ih =>
      intro hk_succ
      have hk_le : k ≤ 4 := Nat.le_of_succ_le hk_succ
      have hj_lt : 4 - (k + 1) < 4 := Nat.sub_lt (by norm_num) (Nat.succ_pos k)
      have hDiffOn : DifferentiableOn ℝ (G_raw (4 - (k + 1))) U := fun s hs =>
        (hG_step (4 - (k + 1)) hj_lt s hs).differentiableAt.differentiableWithinAt
      have hEqDeriv : EqOn (deriv (G_raw (4 - (k + 1)))) (G_raw (4 - k)) U := fun s hs => by
        rw [(hG_step (4 - (k + 1)) hj_lt s hs).deriv]
        congr 1
        omega
      have hDerivCd : ContDiffOn ℝ (k : ℕ) (deriv (G_raw (4 - (k + 1)))) U :=
        (ih hk_le).congr hEqDeriv
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      exact ⟨hDiffOn, fun h => False.elim (by simp at h), hDerivCd⟩
  have hG_iter : ∀ j ≤ 4, ∀ s ∈ U, iteratedDeriv j (G_raw 0) s = G_raw j s := by
    intro j
    induction j with
    | zero => intro _ _ _; rfl
    | succ j ih =>
      intro hj_succ s hs
      have hj_lt : j < 4 := hj_succ
      have hEvEq : iteratedDeriv j (G_raw 0) =ᶠ[𝓝 s] G_raw j :=
        Eventually.mono (hU.mem_nhds hs) fun t ht => ih hj_lt.le t ht
      rw [iteratedDeriv_succ, hEvEq.deriv_eq, (hG_step j hj_lt s hs).deriv]
  have hHold_raw : OpenIntervalHolder U (G_raw 0) 4 α₅ (Real.pi * (3 * C_bil * C_comp * BW)) := by
    refine ⟨by positivity, by simpa only [Nat.sub_self] using hG_cd 4 le_rfl, ?_, ?_⟩
    · intro j hj s hs
      rw [hG_iter j hj s hs, ← Real.norm_eq_abs]
      calc
        ‖∫ η in B₁, iteratedDeriv j (g η) s‖
            ≤ (3 * C_bil * C_comp * BW) * volume.real B₁ :=
              norm_setIntegral_le_of_norm_le_const hB₁_lt fun η hη => by
                simpa only [Real.norm_eq_abs] using (hg_holder η hη).bound j hj s hs
        _ = Real.pi * (3 * C_bil * C_comp * BW) := by rw [hVolB₁]; ring
    · intro s₁ hs₁ s₂ hs₂
      rw [hG_iter 4 le_rfl s₁ hs₁, hG_iter 4 le_rfl s₂ hs₂]
      exact hG4_holder s₁ hs₁ s₂ hs₂
  refine ⟨fun s hs => ?_, ?_⟩
  · simpa only [G_raw, iteratedDeriv_zero] using (hw_deriv s hs).const_mul (1 / Real.pi)
  · have hScaled := hHold_raw.const_mul (1 / Real.pi)
    have hEqG : (fun s => (1 / Real.pi) * G_raw 0 s) =
        (fun s => (1 / Real.pi) * ∫ η in B₁, g η s) := by
      funext s; simp [G_raw]
    have hBoundEq : |1 / Real.pi| * (Real.pi * (3 * C_bil * C_comp * BW)) = 3 * C_bil * C_comp * BW := by
      rw [abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      field_simp [Real.pi_ne_zero]
    rw [hEqG, hBoundEq] at hScaled
    exact hScaled

end ParametricBallMean

/-! ## Rescaled comparison weak solution on the unit slab -/

section RescaledWeakSolution

private lemma norm_frobeniusPairing_le (T S : Tensor) :
    ‖frobeniusPairing T S‖ ≤ 3 * ‖T‖ * ‖S‖ := by
  change ‖∑ j : Fin 3, inner ℝ (T (EuclideanSpace.single j 1)) (S (EuclideanSpace.single j 1))‖ ≤ _
  calc
    ‖∑ j : Fin 3, inner ℝ (T (EuclideanSpace.single j 1)) (S (EuclideanSpace.single j 1))‖
        ≤ ∑ j : Fin 3, ‖inner ℝ (T (EuclideanSpace.single j 1)) (S (EuclideanSpace.single j 1))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖T‖ * ‖S‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          let e : Cartesian := EuclideanSpace.single j 1
          have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
          have heT : ‖T e‖ ≤ ‖T‖ := by simpa only [he, mul_one] using T.le_opNorm e
          have heS : ‖S e‖ ≤ ‖S‖ := by simpa only [he, mul_one] using S.le_opNorm e
          calc
            ‖inner ℝ (T e) (S e)‖ ≤ ‖T e‖ * ‖S e‖ := norm_inner_le_norm _ _
            _ ≤ ‖T‖ * ‖S‖ := mul_le_mul heT heS (norm_nonneg _) (norm_nonneg _)
    _ = 3 * ‖T‖ * ‖S‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private lemma frobeniusPairing_id (M : Tensor) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) M = divergenceOf M := by
  have h0 := stress_pairing 0 0 M
  have hZero : stress 1 0 0 = 0 := by ext x; simp [stress, strain]
  have hZeroStrain : strain (0 : Tensor) = 0 := by ext x; simp [strain]
  rw [hZero, hZeroStrain, zero_mul, sub_zero] at h0
  have hFrob0 : frobeniusPairing (0 : Tensor) M = 0 := by linarith
  have h1 := stress_pairing (-1) 0 M
  have hId : stress 1 (-1) 0 = ContinuousLinearMap.id ℝ Cartesian := by
    ext x; simp [stress, strain]
  rw [hId, hZeroStrain, hFrob0] at h1
  linarith

private lemma tensorConjugation_id (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    tensorConjugation A (ContinuousLinearMap.id ℝ Cartesian) = ContinuousLinearMap.id ℝ Cartesian := by
  ext x
  simp [tensorConjugation, ContinuousLinearEquiv.arrowCongr_apply]

private lemma divergenceOf_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (M : Tensor) :
    divergenceOf (tensorConjugation A M) = divergenceOf M := by
  rw [← frobeniusPairing_id, ← tensorConjugation_id A, frobeniusPairing_tensorConjugation,
    frobeniusPairing_id]

private lemma fderiv_rotation_of_axisymmetric {U : Set Cartesian} (hU : IsOpen U)
    {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) (hvRot : CartesianAxisymmetricOn U v)
    (θ : Real.Angle) {x : Cartesian} (hx : x ∈ U) :
    fderiv ℝ v (rotation θ x) = tensorConjugation (rotation θ).symm (fderiv ℝ v x) := by
  let R : Cartesian ≃L[ℝ] Cartesian := (rotation θ).toContinuousLinearEquiv
  have hEq : ∀ y ∈ U, v (R y) = R (v y) := fun y hy => by
    change v (rotation θ y) = rotation θ (v y)
    rw [← Real.Angle.coe_toReal θ, rotation_real]
    exact hvRot y hy θ.toReal
  have hDiff_vx : DifferentiableAt ℝ v x := hv.differentiable one_ne_zero x
  have hDiff_vRx : DifferentiableAt ℝ v (R x) := hv.differentiable one_ne_zero (R x)
  have hL : HasFDerivAt (fun y => v (rotation θ y))
      ((fderiv ℝ v (rotation θ x)).comp (rotation θ).toLinearIsometry.toContinuousLinearMap) x :=
    hDiff_vRx.hasFDerivAt.comp x (rotation θ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hR : HasFDerivAt (fun y => rotation θ (v y))
      ((rotation θ).toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ v x)) x :=
    (rotation θ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hDiff_vx.hasFDerivAt
  have hCompEq := (hL.congr_of_eventuallyEq
    (Eventually.mono (hU.mem_nhds hx) fun y hy => (hEq y hy).symm)).unique hR
  apply ContinuousLinearMap.ext
  intro z
  rw [show ((tensorConjugation (rotation θ).symm) (fderiv ℝ v x)) z =
      ((rotation θ).symm).symm ((fderiv ℝ v x) ((rotation θ).symm z)) from rfl,
    LinearIsometryEquiv.symm_symm]
  have hpt := congrArg (fun T : Tensor => T ((rotation θ).symm z)) hCompEq
  change (fderiv ℝ v (rotation θ x)) (rotation θ ((rotation θ).symm z)) =
      rotation θ ((fderiv ℝ v x) ((rotation θ).symm z)) at hpt
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hpt

private lemma rotateCartesian_eAxial (θ : ℝ) : rotateCartesian θ eAxial = eAxial := by
  ext i; fin_cases i <;> simp [rotateCartesian, eAxial]

private lemma periodicProjection_rotateCartesian (L θ : ℝ) (x : Cartesian) :
    periodicProjection L (rotateCartesian θ x) =
      (rotateTransverse θ (periodicProjection L x).1, (periodicProjection L x).2) := by
  ext i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]

private lemma unitSlab_subset_liftedTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {x : Cartesian} (hx : x ∈ unitSlab (liftCircle L h) 1) : x ∈ liftedTube h := by
  change ‖(periodicProjection L x).1‖ < h (periodicProjection L x).2
  exact hx.2

private lemma closedSlab_subset_liftedClosedTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : Continuous (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z) :
    let S_cl : Set Cartesian := {y | |y 2| ≤ 1 ∧ ‖transversePart y‖ ≤ liftCircle L h (y 2)}
    IsClosed S_cl ∧ closure (unitSlab (liftCircle L h) 1) ⊆ S_cl ∧ S_cl ⊆ liftedClosedTube h := by
  intro S_cl
  have hClosed1 : IsClosed {y : Cartesian | |y 2| ≤ 1} := by
    have hEq : {y : Cartesian | |y 2| ≤ 1} = (fun y : Cartesian => y 2) ⁻¹' Icc (-1) 1 := by
      ext y; simp [abs_le]
    rw [hEq]
    exact isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))
  have hClosed2 : IsClosed {y : Cartesian | ‖transversePart y‖ ≤ liftCircle L h (y 2)} := by
    have hC1 : Continuous (fun y : Cartesian => ‖transversePart y‖) :=
      continuous_norm.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        ((PiLp.continuous_apply 2 _ (0 : Fin 3)).matrixVecCons
          ((PiLp.continuous_apply 2 _ (1 : Fin 3)).matrixVecCons (continuous_const))))
    have hC2 : Continuous (fun y : Cartesian => liftCircle L h (y 2)) :=
      hh.comp (PiLp.continuous_apply 2 _ (2 : Fin 3))
    exact isClosed_le hC1 hC2
  have hS_closed : IsClosed S_cl := hClosed1.inter hClosed2
  have hSub_S : unitSlab (liftCircle L h) 1 ⊆ S_cl := fun _ hy => ⟨hy.1.le, hy.2.le⟩
  refine ⟨hS_closed, closure_minimal hSub_S hS_closed, fun y hy => ?_⟩
  let γ : ℕ → Cartesian := fun n => sectionPoint ((1 - 1 / ((n : ℝ) + 2)) • transversePart y) (y 2)
  have hIn : ∀ n : ℕ, periodicProjection L (γ n) ∈ tube h := by
    intro n
    have hn_pos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hn_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hTrans : (periodicProjection L (γ n)).1 = (1 - 1 / ((n : ℝ) + 2)) • transversePart y := by
      ext i; fin_cases i <;> rfl
    have hAx : (periodicProjection L (γ n)).2 = (y 2 : AddCircle L) := rfl
    change ‖(periodicProjection L (γ n)).1‖ < h (periodicProjection L (γ n)).2
    rw [hTrans, hAx, norm_smul, Real.norm_of_nonneg hn_pos.le]
    have hy_pos : 0 < liftCircle L h (y 2) := hp _
    calc
      (1 - 1 / ((n : ℝ) + 2)) * ‖transversePart y‖
          ≤ (1 - 1 / ((n : ℝ) + 2)) * liftCircle L h (y 2) :=
            mul_le_mul_of_nonneg_left hy.2 hn_pos.le
      _ < 1 * liftCircle L h (y 2) := mul_lt_mul_of_pos_right hn_lt hy_pos
      _ = h ↑(y 2) := one_mul _
  have hTend_γ : Tendsto γ atTop (𝓝 y) := by
    have hTend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hNat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp hNat
    have hTend_sc : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hTend_inv
    have hEq_y : sectionPoint ((1 : ℝ) • transversePart y) (y 2) = y := by
      ext i; fin_cases i <;> simp [sectionPoint, transversePart]
    rw [← hEq_y]
    have hCont_sec : Continuous (fun c : ℝ => sectionPoint (c • transversePart y) (y 2)) := by
      have hFun : (fun c : ℝ => sectionPoint (c • transversePart y) (y 2)) =
          fun c => c • (sectionPoint (transversePart y) 0) + (y 2) • eAxial := by
        funext c; ext i; fin_cases i <;> simp [sectionPoint, eAxial]
      rw [hFun]
      exact (continuous_id.smul continuous_const).add continuous_const
    exact hCont_sec.continuousAt.tendsto.comp hTend_sc
  have hTend_proj : Tendsto (fun n : ℕ => periodicProjection L (γ n)) atTop (𝓝 (periodicProjection L y)) :=
    (continuous_periodicProjection L).continuousAt.tendsto.comp hTend_γ
  exact mem_closure_of_tendsto hTend_proj (Eventually.of_forall hIn)

private theorem frame_slabWeakSolution {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} (z₀ : ℝ)
    (hPosAll : ∀ z : AddCircle L, 0 < h z) (hh : ContDiff ℝ 6 (liftCircle L h))
    (hs : ClassicalStokes 1 1 h u p) {ν δ₀ : ℝ} (hν4 : 4 < ν)
    (hδ_pos : 0 < δ₀) (hδ_le : δ₀ ≤ 1 / 100)
    (hJet6 : ∀ z : ℝ, jetScale ν 6 (fun k => jet (liftCircle L h) k z) ≤ δ₀) :
    let hl := liftCircle L h
    let T := stokesTension h u p
    let h₀ := hl z₀
    have hh₀ : 0 < h₀ := hPosAll _
    let h_f := frameRadius h z₀ h₀ hL hh₀
    let u_f := frameVelocity u z₀ h₀ hL hh₀
    let p_f := framePressure p z₀ h₀ hL hh₀
    let ht := liftCircle (h₀⁻¹ * L) h_f
    let Tt := stokesTension h_f u_f p_f
    let Wt := fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y
    let pt := fun y => liftField (h₀⁻¹ * L) p_f y - comparisonPressure ht Tt y
    let w := subtractSlabAxialMean ht 1 Wt
    let pt_avg := fun y => ∫ θ : Real.Angle, pt (rotation θ y) ∂angleHaar
    let Ft := fun y => -comparisonBodyForce ht Tt y
    let gt := fun y => -comparisonWallTraction ht Tt y
    ht = scaleProfile hl z₀ h₀ ∧
      Tt = T / h₀ ∧
      (∀ z, 0 < ht z) ∧
      ContDiff ℝ 6 ht ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, 9 / 10 ≤ ht z ∧ ht z ≤ 11 / 10) ∧
      SlabWeakSolution ht w (fderiv ℝ w) pt_avg Ft 0 0 gt ∧
      l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) =
        l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ Wt y)) := by
  intro hl T h₀ hh₀ h_f u_f p_f ht Tt Wt pt w pt_avg Ft gt
  have : Fact (0 < L) := ⟨hL⟩
  have hLf : 0 < h₀⁻¹ * L := mul_pos (inv_pos.mpr hh₀) hL
  have : Fact (0 < h₀⁻¹ * L) := ⟨hLf⟩
  have hht_eq : ht = scaleProfile hl z₀ h₀ := by
    funext z
    dsimp only [ht]
    rw [liftCircle_frameRadius h z₀ h₀ hL hh₀ z]
    rfl
  have hTt_eq : Tt = T / h₀ := by
    have hAxF := frame_axialForce_eq (hh.of_le (by norm_num)) hPosAll hs z₀ h₀ hh₀ 0
    change axialForce 1 1 h_f u_f p_f 0 =
      Real.pi * (tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / h₀) at hAxF
    change axialForce 1 1 h_f u_f p_f 0 / Real.pi = T / h₀
    rw [hAxF, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rfl
  have hht_pos : ∀ z : ℝ, 0 < ht z := by
    intro z
    rw [hht_eq]
    exact div_pos (hPosAll _) hh₀
  have hp_f : ∀ z : AddCircle (h₀⁻¹ * L), 0 < h_f z := by
    intro z
    refine QuotientAddGroup.induction_on z fun r => ?_
    change 0 < ht r
    exact hht_pos r
  have hht_cd6 : ContDiff ℝ 6 ht := by
    rw [hht_eq]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const h₀
  have hh_f : Continuous h_f := continuous_coinduced_dom.mpr hht_cd6.continuous
  have hht_deriv : ∀ z : ℝ, deriv ht z = deriv hl (z₀ + h₀ * z) := by
    intro z
    have hLin : HasDerivAt (fun t : ℝ => z₀ + h₀ * t) h₀ z := by
      simpa using ((hasDerivAt_id z).const_mul h₀).const_add z₀
    have hHl : HasDerivAt hl (deriv hl (z₀ + h₀ * z)) (z₀ + h₀ * z) :=
      ((hh.differentiable (by decide)) (z₀ + h₀ * z)).hasDerivAt
    have hDiv := ((hHl.comp z hLin).div_const h₀)
    have hEqFn : (fun x => (hl ∘ fun t => z₀ + h₀ * t) x / h₀) = ht := by rw [hht_eq]; rfl
    rw [hEqFn] at hDiv
    rw [hDiv.deriv]
    field_simp [hh₀.ne']
  have hht_9_11 : ∀ z ∈ Icc (-1 : ℝ) 1, 9 / 10 ≤ ht z ∧ ht z ≤ 11 / 10 := by
    intro z hz
    have hSlope : ∀ x : ℝ, |deriv ht x| ≤ δ₀ := fun x => by
      rw [hht_deriv x]
      exact deriv_abs_le_of_jetScale_le hν4 hh hJet6 (z₀ + h₀ * x)
    have hLip := radius_lipschitz_of_deriv (hht_cd6.differentiable (by decide)) hSlope z 0
    have h0 : ht 0 = 1 := by
      rw [hht_eq]
      simp [scaleProfile, h₀, hh₀.ne']
    have hz_abs : |z - 0| ≤ 1 := by simpa only [sub_zero] using abs_le.mpr hz
    have hDiff1 : |ht z - 1| ≤ 1 / 100 := by
      calc
        |ht z - 1| = |ht z - ht 0| := by rw [h0]
        _ ≤ δ₀ * |z - 0| := hLip
        _ ≤ (1 / 100) * 1 := mul_le_mul hδ_le hz_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 100 := mul_one _
    have hBounds := abs_le.mp hDiff1
    exact ⟨by linarith [hBounds.1], by linarith [hBounds.2]⟩
  have hs_f : ClassicalStokes 1 1 h_f u_f p_f :=
    frame_classicalStokes (hh.of_le (by norm_num)) hPosAll hs z₀ h₀ hh₀
  have hSlab_open : IsOpen (unitSlab ht 1) :=
    isOpen_unitSlab fun z _ => (hht_cd6.continuous).continuousAt
  have hSlab_meas : MeasurableSet (unitSlab ht 1) := hSlab_open.measurableSet
  have hSlab_lt : volume (unitSlab ht 1) < ⊤ :=
    (unitSlab_volume_pos_lt_top (by norm_num) (by norm_num)
      (fun z hz => (hht_9_11 z ⟨hz.1.le, hz.2.le⟩).1)
      (fun z hz => (hht_9_11 z ⟨hz.1.le, hz.2.le⟩).2)).2
  have hSub_tube : ∀ x ∈ unitSlab ht 1, x ∈ liftedTube h_f := fun x hx =>
    unitSlab_subset_liftedTube hx
  obtain ⟨hS_closed, hCl_sub_S, hS_sub_tube⟩ :=
    closedSlab_subset_liftedClosedTube hht_cd6.continuous hp_f
  let S_cl : Set Cartesian := {y | |y 2| ≤ 1 ∧ ‖transversePart y‖ ≤ ht (y 2)}
  have hS_bdd : Bornology.IsBounded S_cl := by
    rw [Metric.isBounded_iff]
    refine ⟨4, fun x hx y hy => ?_⟩
    have hx_norm : ‖x‖ ≤ 2 := by
      have hSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_two]
        simp [transversePart]
      have hx_ht : ht (x 2) ≤ 11 / 10 := (hht_9_11 (x 2) (abs_le.mp hx.1)).2
      nlinarith [sq_nonneg ‖x‖, norm_nonneg (transversePart x), hx.2, abs_le.mp hx.1]
    have hy_norm : ‖y‖ ≤ 2 := by
      have hSq : ‖y‖ ^ 2 = ‖transversePart y‖ ^ 2 + (y 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_two]
        simp [transversePart]
      have hy_ht : ht (y 2) ≤ 11 / 10 := (hht_9_11 (y 2) (abs_le.mp hy.1)).2
      nlinarith [sq_nonneg ‖y‖, norm_nonneg (transversePart y), hy.2, abs_le.mp hy.1]
    calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
      _ ≤ 2 + 2 := add_le_add hx_norm hy_norm
      _ = 4 := by norm_num
  have hS_compact : IsCompact S_cl := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S_cl.Nonempty := by
    refine ⟨0, ?_⟩
    have h0 : transversePart (0 : Cartesian) = 0 := by ext i; fin_cases i <;> rfl
    simp [S_cl, h0, (hht_pos 0).le]
  have hW_cd2 : ContDiffOn ℝ 2 w (unitSlab ht 1) := by
    have h1 : ContDiffOn ℝ 2 (liftField (h₀⁻¹ * L) u_f) (unitSlab ht 1) :=
      hs_f.velocityInterior.mono hSub_tube
    have h2 : ContDiffOn ℝ 2 (comparisonVelocity ht Tt) (unitSlab ht 1) :=
      (contDiff_comparisonVelocity hht_cd6 hht_pos Tt).contDiffOn
    exact (h1.sub h2).sub contDiffOn_const
  have hw_cd1 : ContDiffOn ℝ 1 w (unitSlab ht 1) := hW_cd2.of_le (by norm_num)
  have : IsFiniteMeasure (volume.restrict (unitSlab ht 1)) := ⟨by simpa using hSlab_lt⟩
  have hw_memLp : MemLp w 2 (volume.restrict (unitSlab ht 1)) := by
    have hw_contS : ContinuousOn w S_cl := by
      have h1 : ContinuousOn (liftField (h₀⁻¹ * L) u_f) S_cl :=
        hs_f.velocityClosure.continuousOn.mono hS_sub_tube
      have h2 : ContinuousOn (comparisonVelocity ht Tt) S_cl :=
        (contDiff_comparisonVelocity hht_cd6 hht_pos Tt).continuous.continuousOn
      exact (h1.sub h2).sub continuousOn_const
    obtain ⟨x_max, _, hx_max⟩ := hS_compact.exists_isMaxOn hS_ne (continuous_norm.comp_continuousOn hw_contS)
    exact MemLp.of_bound (hw_cd1.continuousOn.aestronglyMeasurable hSlab_meas) ‖w x_max‖
      (ae_restrict_of_forall_mem hSlab_meas fun x hx => hx_max ⟨hx.1.le, hx.2.le⟩)
  have hGrad_memLp : MemLp (fderiv ℝ w) 2 (volume.restrict (unitSlab ht 1)) := by
    have hEq_dw : ∀ x ∈ unitSlab ht 1, fderiv ℝ w x =
        fderiv ℝ (liftField (h₀⁻¹ * L) u_f) x - fderiv ℝ (comparisonVelocity ht Tt) x := by
      intro x hx
      have hDiff1 : DifferentiableAt ℝ (liftField (h₀⁻¹ * L) u_f) x :=
        ((hs_f.velocityInterior.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
          one_ne_zero).differentiableAt ((isOpen_liftedTube hh_f).mem_nhds (hSub_tube x hx))
      have hDiff2 : DifferentiableAt ℝ (comparisonVelocity ht Tt) x :=
        (contDiff_comparisonVelocity hht_cd6 hht_pos Tt).differentiable (by decide) x
      have hEqFn : w = (fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y -
          slabAxialMean ht 1 Wt • axialUnit) := rfl
      rw [hEqFn, fderiv_sub_const]
      exact (hDiff1.hasFDerivAt.sub hDiff2.hasFDerivAt).fderiv
    have hLocal : ∀ x ∈ S_cl, ∃ r > 0, ∃ M : ℝ,
        ∀ y ∈ unitSlab ht 1 ∩ Metric.ball x r, ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y‖ ≤ M := by
      intro x hx
      have hCdAt : ContDiffWithinAt ℝ ((0 : ℕ) + 1) (liftField (h₀⁻¹ * L) u_f) (liftedClosedTube h_f) x :=
        hs_f.velocityClosure x (hS_sub_tube hx)
      obtain ⟨u', hu'_nhds, _, f', hFDeriv, hF'_cd0⟩ :=
        (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).mp hCdAt
      have hCont_f' : ContinuousWithinAt f' u' x := hF'_cd0.continuousWithinAt
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hu'_nhds
      obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousWithinAt_iff.mp hCont_f' 1 zero_lt_one
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ‖f' x‖ + 1, fun y hy => ?_⟩
      have hy_u' : y ∈ u' :=
        hr₁_sub ⟨Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy.2) (min_le_left _ _)),
          Or.inr (hS_sub_tube ⟨hy.1.1.le, hy.1.2.le⟩)⟩
      have hOpen_int : IsOpen (unitSlab ht 1 ∩ Metric.ball x (min r₁ r₂)) :=
        hSlab_open.inter Metric.isOpen_ball
      have hSub_u' : unitSlab ht 1 ∩ Metric.ball x (min r₁ r₂) ⊆ u' := fun z hz =>
        hr₁_sub ⟨Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz.2) (min_le_left _ _)),
          Or.inr (hS_sub_tube ⟨hz.1.1.le, hz.1.2.le⟩)⟩
      have hHasFD : HasFDerivAt (liftField (h₀⁻¹ * L) u_f) (f' y) y :=
        ((hFDeriv y hy_u').mono hSub_u').hasFDerivAt (hOpen_int.mem_nhds hy)
      rw [hHasFD.fderiv]
      have hDist_f' := hr₂_bound hy_u' (lt_of_lt_of_le hy.2 (min_le_right _ _))
      rw [dist_eq_norm] at hDist_f'
      linarith [norm_sub_norm_le (f' y) (f' x)]
    have hLocal_set : ∀ x ∈ S_cl, ∃ U : Set Cartesian, IsOpen U ∧ x ∈ U ∧ ∃ M : ℝ,
        ∀ y ∈ unitSlab ht 1 ∩ U, ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y‖ ≤ M := by
      intro x hx
      obtain ⟨r, hr, M, hM⟩ := hLocal x hx
      exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, M, hM⟩
    choose U_loc hU_open hx_memU M_loc hM_loc using hLocal_set
    let U_cov : Cartesian → Set Cartesian := fun x => if hx : x ∈ S_cl then U_loc x hx else univ
    let M_cov : Cartesian → ℝ := fun x => if hx : x ∈ S_cl then |M_loc x hx| else 0
    have hSubCov : ∃ t : Finset Cartesian, (∀ x ∈ t, x ∈ S_cl) ∧ S_cl ⊆ ⋃ x ∈ t, U_cov x := by
      have hIsOpen : ∀ x ∈ S_cl, IsOpen (U_cov x) := fun x hx => by
        dsimp only [U_cov]
        split_ifs
        exact hU_open x hx
      have hMem : ∀ x ∈ S_cl, x ∈ U_cov x := fun x hx => by
        dsimp only [U_cov]
        split_ifs
        exact hx_memU x hx
      obtain ⟨t, ht_S, ht_fin, ht_cov⟩ := hS_compact.elim_finite_subcover_image hIsOpen
        (fun x hx => mem_iUnion₂.mpr ⟨x, hx, hMem x hx⟩)
      refine ⟨ht_fin.toFinset, fun x hx => ht_S ((Set.Finite.mem_toFinset ht_fin).mp hx), fun y hy => ?_⟩
      obtain ⟨x, hx_t, hy_U⟩ := mem_iUnion₂.mp (ht_cov hy)
      exact mem_iUnion₂.mpr ⟨x, (Set.Finite.mem_toFinset ht_fin).mpr hx_t, hy_U⟩
    obtain ⟨t, ht_S, ht_cov⟩ := hSubCov
    let M_u : ℝ := ∑ x ∈ t, M_cov x
    have hGrad_u_bound : ∀ y ∈ unitSlab ht 1, ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y‖ ≤ M_u := by
      intro y hy
      have hy_S : y ∈ S_cl := ⟨hy.1.le, hy.2.le⟩
      obtain ⟨x, hx_t, hy_U⟩ := mem_iUnion₂.mp (ht_cov hy_S)
      have hx_S : x ∈ S_cl := ht_S x hx_t
      have hU_eq : U_cov x = U_loc x hx_S := by dsimp only [U_cov]; split_ifs; rfl
      rw [hU_eq] at hy_U
      have hLe : ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y‖ ≤ M_loc x hx_S := hM_loc x hx_S y ⟨hy, hy_U⟩
      have hAbs : M_loc x hx_S ≤ M_cov x := by
        dsimp only [M_cov]; split_ifs; exact le_abs_self _
      have hSum : M_cov x ≤ M_u :=
        Finset.single_le_sum (fun z _ => by dsimp only [M_cov]; split_ifs <;> positivity) hx_t
      linarith
    have hComp_grad_cont : Continuous (fun y : Cartesian => fderiv ℝ (comparisonVelocity ht Tt) y) :=
      ((contDiff_comparisonVelocity hht_cd6 hht_pos Tt).continuous_fderiv (by decide))
    obtain ⟨xc, _, hxc_max⟩ := hS_compact.exists_isMaxOn hS_ne
      (continuous_norm.comp hComp_grad_cont).continuousOn
    let M_c : ℝ := ‖fderiv ℝ (comparisonVelocity ht Tt) xc‖
    have hGrad_meas : AEStronglyMeasurable (fderiv ℝ w) (volume.restrict (unitSlab ht 1)) := by
      have hCont_within : ContinuousOn (fderivWithin ℝ w (unitSlab ht 1)) (unitSlab ht 1) :=
        hW_cd2.continuousOn_fderivWithin hSlab_open.uniqueDiffOn (by norm_num)
      have hCont : ContinuousOn (fderiv ℝ w) (unitSlab ht 1) :=
        hCont_within.congr fun y hy => (fderivWithin_of_isOpen hSlab_open hy).symm
      exact hCont.aestronglyMeasurable hSlab_meas
    refine MemLp.of_bound hGrad_meas (M_u + M_c) (ae_restrict_of_forall_mem hSlab_meas fun y hy => ?_)
    rw [hEq_dw y hy]
    calc
      ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y - fderiv ℝ (comparisonVelocity ht Tt) y‖
          ≤ ‖fderiv ℝ (liftField (h₀⁻¹ * L) u_f) y‖ + ‖fderiv ℝ (comparisonVelocity ht Tt) y‖ :=
            norm_sub_le _ _
      _ ≤ M_u + M_c := add_le_add (hGrad_u_bound y hy) (hxc_max ⟨hy.1.le, hy.2.le⟩)
  have hp_props : ∃ Mp : ℝ, (∀ y ∈ unitSlab ht 1, ‖pt y‖ ≤ Mp) ∧ ContinuousOn pt (unitSlab ht 1) := by
    have hp_contS : ContinuousOn pt S_cl := by
      have h1 : ContinuousOn (liftField (h₀⁻¹ * L) p_f) S_cl :=
        hs_f.pressureClosure.mono hS_sub_tube
      have h2 : ContinuousOn (comparisonPressure ht Tt) S_cl :=
        (contDiff_comparisonPressure hht_cd6 hht_pos Tt).continuous.continuousOn
      exact h1.sub h2
    obtain ⟨xp, _, hxp_max⟩ := hS_compact.exists_isMaxOn hS_ne (continuous_norm.comp_continuousOn hp_contS)
    exact ⟨‖pt xp‖, fun y hy => hxp_max ⟨hy.1.le, hy.2.le⟩,
      hp_contS.mono fun y hy => ⟨hy.1.le, hy.2.le⟩⟩
  obtain ⟨Mp, hp_bound, hp_cont⟩ := hp_props
  have hp_avg_cont : ContinuousOn pt_avg (unitSlab ht 1) := by
    intro x₀ hx₀
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mp) ?_ ?_ (integrable_const Mp) ?_
    · refine Eventually.mono (nhdsWithin_le_nhds (hSlab_open.mem_nhds hx₀)) fun x hx => ?_
      have hx_slab : x ∈ unitSlab ht 1 := mem_of_mem_nhds (by exact hSlab_open.mem_nhds hx)
      have hCont_θ : Continuous (fun θ : Real.Angle => pt (rotation θ x)) :=
        hp_cont.comp_continuous (continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const))
          fun θ => (rotation_mem_unitSlab θ ht 1 x).mpr hx_slab
      exact hCont_θ.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun x hx => ae_of_all _ fun θ => ?_
      exact hp_bound (rotation θ x) ((rotation_mem_unitSlab θ ht 1 x).mpr hx)
    · refine ae_of_all _ fun θ => ?_
      have hx₀_rot : rotation θ x₀ ∈ unitSlab ht 1 := (rotation_mem_unitSlab θ ht 1 x₀).mpr hx₀
      have hMap_rot : MapsTo (fun x => rotation θ x) (unitSlab ht 1) (unitSlab ht 1) :=
        fun x hx => (rotation_mem_unitSlab θ ht 1 x).mpr hx
      exact (hp_cont.continuousWithinAt hx₀_rot).comp
        (continuous_rotation_uncurry.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
        hMap_rot
  have hp_avg_bound : ∀ y ∈ unitSlab ht 1, ‖pt_avg y‖ ≤ Mp := by
    intro y hy
    calc
      ‖pt_avg y‖ ≤ ∫ _ : Real.Angle, Mp ∂angleHaar := by
            refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ (integrable_const Mp) ?_)
            · exact ae_of_all _ fun _ => norm_nonneg _
            · exact ae_of_all _ fun θ => hp_bound _ ((rotation_mem_unitSlab θ ht 1 y).mpr hy)
      _ = Mp := by simp [MeasureTheory.integral_const]
  have hp_avg_memLp : MemLp pt_avg 2 (volume.restrict (unitSlab ht 1)) :=
    MemLp.of_bound (hp_avg_cont.aestronglyMeasurable hSlab_meas) Mp
      (ae_restrict_of_forall_mem hSlab_meas hp_avg_bound)
  have hWeakGrad : WeakDerivative volume (unitSlab ht 1) w (fderiv ℝ w) :=
    weakDerivative_of_contDiffOn hSlab_open hw_cd1
  have hSymm : SlabSymmetric ht 1 w := by
    refine ⟨fun θ => ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_,
      ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_⟩
    · have hx_cl : periodicProjection (h₀⁻¹ * L) x ∈ closure (tube h_f) :=
        hS_sub_tube ⟨hx.1.le, hx.2.le⟩
      have hU_rot : liftField (h₀⁻¹ * L) u_f (rotateCartesian θ x) =
          rotateCartesian θ (liftField (h₀⁻¹ * L) u_f x) := by
        change u_f (periodicProjection (h₀⁻¹ * L) (rotateCartesian θ x)) = _
        rw [periodicProjection_rotateCartesian]
        exact hs_f.axisymmetric (periodicProjection (h₀⁻¹ * L) x) hx_cl θ
      have hComp_rot : comparisonVelocity ht Tt (rotateCartesian θ x) =
          rotateCartesian θ (comparisonVelocity ht Tt x) := comparisonVelocity_rotation ht Tt θ x
      have hW_eq : ∀ y, w y = liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y -
          slabAxialMean ht 1 Wt • eAxial := fun _ => rfl
      rw [hW_eq, hW_eq, hU_rot, hComp_rot]
      have hLin : rotateCartesian θ (liftField (h₀⁻¹ * L) u_f x - comparisonVelocity ht Tt x -
          slabAxialMean ht 1 Wt • eAxial) =
          rotateCartesian θ (liftField (h₀⁻¹ * L) u_f x) -
            rotateCartesian θ (comparisonVelocity ht Tt x) -
            slabAxialMean ht 1 Wt • rotateCartesian θ eAxial := by
        ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      rw [hLin, rotateCartesian_eAxial]
    · have hx_cl : periodicProjection (h₀⁻¹ * L) x ∈ closure (tube h_f) :=
        hS_sub_tube ⟨hx.1.le, hx.2.le⟩
      have hU_swirl := hs_f.swirlFree (periodicProjection (h₀⁻¹ * L) x) hx_cl
      have hComp_swirl := comparisonVelocity_swirlFree ht Tt x
      have h0 : (periodicProjection (h₀⁻¹ * L) x).1 0 = x 0 := rfl
      have h1 : (periodicProjection (h₀⁻¹ * L) x).1 1 = x 1 := rfl
      have hAx0 : axialUnit 0 = 0 := by simp [axialUnit]
      have hAx1 : axialUnit 1 = 0 := by simp [axialUnit]
      change -x 1 * (liftField (h₀⁻¹ * L) u_f x 0 - comparisonVelocity ht Tt x 0 -
          slabAxialMean ht 1 Wt * axialUnit 0) +
        x 0 * (liftField (h₀⁻¹ * L) u_f x 1 - comparisonVelocity ht Tt x 1 -
          slabAxialMean ht 1 Wt * axialUnit 1) = 0
      simp only [hAx0, hAx1, mul_zero, sub_zero]
      have hU_swirl' : -x.ofLp 1 * (liftField (h₀⁻¹ * L) u_f x).ofLp 0 +
          x.ofLp 0 * (liftField (h₀⁻¹ * L) u_f x).ofLp 1 = 0 := by
        rw [h0, h1] at hU_swirl
        exact hU_swirl
      linarith [hU_swirl', hComp_swirl]
  have hp_ax : ∀ θ : Real.Angle,
      (fun x => pt_avg (rotation θ x)) =ᵐ[volume.restrict (unitSlab ht 1)] pt_avg := by
    intro θ
    refine ae_of_all _ fun x => ?_
    change (∫ φ : Real.Angle, pt (rotation φ (rotation θ x)) ∂angleHaar) =
      ∫ φ : Real.Angle, pt (rotation φ x) ∂angleHaar
    simp_rw [← rotation_add]
    exact integral_add_right_eq_self (μ := angleHaar) (fun φ => pt (rotation φ x)) θ
  have hDiv : ∀ᵐ x ∂volume.restrict (unitSlab ht 1), divergenceOf (fderiv ℝ w x) = 0 := by
    refine ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_
    have hDiff1 : DifferentiableAt ℝ (liftField (h₀⁻¹ * L) u_f) x :=
      ((hs_f.velocityInterior.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt ((isOpen_liftedTube hh_f).mem_nhds (hSub_tube x hx))
    have hDiff2 : DifferentiableAt ℝ (comparisonVelocity ht Tt) x :=
      (contDiff_comparisonVelocity hht_cd6 hht_pos Tt).differentiable (by decide) x
    have hEq_dw : fderiv ℝ w x =
        fderiv ℝ (liftField (h₀⁻¹ * L) u_f) x - fderiv ℝ (comparisonVelocity ht Tt) x := by
      have hEqFn : w = (fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y -
          slabAxialMean ht 1 Wt • axialUnit) := rfl
      rw [hEqFn, fderiv_sub_const]
      exact (hDiff1.hasFDerivAt.sub hDiff2.hasFDerivAt).fderiv
    have hDiv_lin : ∀ A B : Tensor, divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
      intro A B
      simp only [divergenceOf, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
    rw [hEq_dw, hDiv_lin]
    have h1 : divergenceOf (fderiv ℝ (liftField (h₀⁻¹ * L) u_f) x) = 0 := by
      rw [← fderivWithin_of_isOpen (isOpen_liftedTube hh_f) (hSub_tube x hx)]
      exact hs_f.incompressible x (hSub_tube x hx)
    have h2 : divergenceOf (fderiv ℝ (comparisonVelocity ht Tt) x) = 0 :=
      divergenceOf_comparisonVelocity isOpen_univ (hht_cd6.of_le (by norm_num))
        hht_cd6.contDiffOn hht_pos Tt (mem_univ _)
    rw [h1, h2, sub_zero]
  have hMom : ∀ (v : Cartesian → Cartesian), ContDiff ℝ 1 v → EndSupportedTest v →
      CartesianAxisymmetricOn (unitSlab ht 1) v →
      (∀ x ∈ unitSlab ht 1, -x.ofLp 1 * (v x).ofLp 0 + x.ofLp 0 * (v x).ofLp 1 = 0) →
      ∫ x in unitSlab ht 1, frobeniusPairing (stress 1 (pt_avg x) (fderiv ℝ w x) + 0) (fderiv ℝ v x) =
        (∫ x in unitSlab ht 1, inner ℝ (Ft x) (v x)) +
          lateralPairing ht 1 v (fun θ z => gt (wallPoint ht θ z)) := by
    intro v hv hvEnd hvRot _
    have hWeakId := unitSlab_weakIdentity_of_comparisonDiff (L := h₀⁻¹ * L) hht_cd6 hp_f hs_f 0 v hv hvEnd
    have hR0 : liftCircle (h₀⁻¹ * L) h_f 0 = 1 := by
      change ht 0 = 1
      rw [hht_eq]; simp [scaleProfile, h₀, hh₀.ne']
    have hb0 : radiusFrame (liftCircle (h₀⁻¹ * L) h_f) 0 1 = ht := by
      funext z; simp [radiusFrame]; rfl
    have hAff0 : affineMap 1 0 = id := by
      funext y; simp [affineMap]
    rw [hR0, hb0, hAff0] at hWeakId
    simp only [id_eq, one_pow, one_smul, one_mul] at hWeakId
    have hPhi0 : (∫ x in unitSlab ht 1, frobeniusPairing (0 : Tensor) (fderiv ℝ v x)) = 0 := by
      have h0 : ∀ x, frobeniusPairing (0 : Tensor) (fderiv ℝ v x) = 0 := fun x => by
        have hs0 := stress_pairing 0 0 (fderiv ℝ v x)
        have hZero : stress 1 0 0 = 0 := by ext y; simp [stress, strain]
        have hZeroStrain : strain (0 : Tensor) = 0 := by ext y; simp [strain]
        rw [hZero, hZeroStrain] at hs0
        linarith
      simp [h0]
    rw [SlabWeakIdentity] at hWeakId
    simp only [Pi.zero_apply, hPhi0, add_zero] at hWeakId
    have hPairEq :
        ∫ x in unitSlab ht 1, frobeniusPairing (stress 1 (pt_avg x) (fderiv ℝ w x) + 0) (fderiv ℝ v x) =
          ∫ x in unitSlab ht 1, frobeniusPairing (stress 1 (pt x) (fderiv ℝ w x)) (fderiv ℝ v x) := by
      simp_rw [add_zero, stress_pairing]
      have hCont_w : ContinuousOn (fun x => fderiv ℝ w x) (unitSlab ht 1) :=
        (hW_cd2.continuousOn_fderivWithin hSlab_open.uniqueDiffOn (by norm_num)).congr
          fun x hx => (fderivWithin_of_isOpen hSlab_open hx).symm
      have hCont_v : Continuous (fun x => fderiv ℝ v x) := hv.continuous_fderiv (by decide)
      obtain ⟨xv, _, hxv_max⟩ := hS_compact.exists_isMaxOn hS_ne
        (continuous_norm.comp hCont_v).continuousOn
      let Mv : ℝ := ‖fderiv ℝ v xv‖
      have hMv_bound : ∀ x ∈ unitSlab ht 1, ‖fderiv ℝ v x‖ ≤ Mv := fun x hx =>
        hxv_max ⟨hx.1.le, hx.2.le⟩
      have hDiv_bound : ∀ x ∈ unitSlab ht 1, |divergenceOf (fderiv ℝ v x)| ≤ 3 * Mv := by
        intro x hx
        rw [← frobeniusPairing_id, ← Real.norm_eq_abs]
        calc
          ‖frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) (fderiv ℝ v x)‖
              ≤ 3 * ‖ContinuousLinearMap.id ℝ Cartesian‖ * ‖fderiv ℝ v x‖ :=
                norm_frobeniusPairing_le _ _
          _ ≤ 3 * 1 * Mv := by
                gcongr
                · exact ContinuousLinearMap.norm_id_le
                · exact hMv_bound x hx
          _ = 3 * Mv := by ring
      have hStrain_norm : ∀ A : Tensor, ‖strain A‖ ≤ ‖A‖ := by
        intro A
        change ‖(1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)‖ ≤ ‖A‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        calc
          (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
              ≤ (1 / 2) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = (1 / 2) * (‖A‖ + ‖A‖) := by rw [LinearIsometryEquiv.norm_map]
          _ = ‖A‖ := by ring
      have hInt_strain : Integrable
          (fun x => 2 * frobeniusPairing (strain (fderiv ℝ w x)) (fderiv ℝ v x))
          (volume.restrict (unitSlab ht 1)) := by
        have hCont_s : ContinuousOn (fun x => 2 * frobeniusPairing (strain (fderiv ℝ w x)) (fderiv ℝ v x))
            (unitSlab ht 1) := by
          change ContinuousOn (fun x => 2 * ∑ j : Fin 3,
              inner ℝ (strain (fderiv ℝ w x) (EuclideanSpace.single j 1))
                (fderiv ℝ v x (EuclideanSpace.single j 1))) (unitSlab ht 1)
          refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
          let ej : Cartesian := EuclideanSpace.single j 1
          let L_ej : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian ej
          have h1a : ContinuousOn (fun x => (fderiv ℝ w x) ej) (unitSlab ht 1) :=
            L_ej.continuous.comp_continuousOn hCont_w
          have h1b : ContinuousOn (fun x => (ContinuousLinearMap.adjoint (fderiv ℝ w x)) ej)
              (unitSlab ht 1) :=
            (L_ej.continuous.comp ContinuousLinearMap.adjoint.continuous).comp_continuousOn hCont_w
          have h1 : ContinuousOn (fun x => (strain (fderiv ℝ w x)) ej) (unitSlab ht 1) := by
            have hSum : ContinuousOn
                (fun x => (1 / 2 : ℝ) • ((fderiv ℝ w x) ej + (ContinuousLinearMap.adjoint (fderiv ℝ w x)) ej))
                (unitSlab ht 1) :=
              (h1a.add h1b).const_smul (1 / 2 : ℝ)
            simpa only [strain, smul_apply, add_apply] using hSum
          have h2 : ContinuousOn (fun x => (fderiv ℝ v x) ej) (unitSlab ht 1) :=
            L_ej.continuous.continuousOn.comp hCont_v.continuousOn fun _ _ => mem_univ _
          exact h1.inner h2
        have hDom : Integrable (fun x => (6 * Mv) * ‖fderiv ℝ w x‖) (volume.restrict (unitSlab ht 1)) :=
          (hGrad_memLp.integrable one_le_two).norm.const_mul (6 * Mv)
        refine hDom.mono' (hCont_s.aestronglyMeasurable hSlab_meas)
          (ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_)
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc
          2 * ‖frobeniusPairing (strain (fderiv ℝ w x)) (fderiv ℝ v x)‖
              ≤ 2 * (3 * ‖strain (fderiv ℝ w x)‖ * ‖fderiv ℝ v x‖) :=
                mul_le_mul_of_nonneg_left (norm_frobeniusPairing_le _ _) (by norm_num)
          _ ≤ 2 * (3 * ‖fderiv ℝ w x‖ * Mv) := by
                gcongr
                · exact hStrain_norm _
                · exact hMv_bound x hx
          _ = 6 * Mv * ‖fderiv ℝ w x‖ := by ring
      have hCont_div : Continuous (fun x => divergenceOf (fderiv ℝ v x)) := by
        simp only [divergenceOf]
        exact continuous_finsetSum _ fun i _ =>
          ((EuclideanSpace.proj i).continuous.comp
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp hCont_v))
      have h0_mem : (0 : Cartesian) ∈ unitSlab ht 1 := by
        refine ⟨by norm_num, ?_⟩
        have h0 : transversePart (0 : Cartesian) = 0 := by ext i; fin_cases i <;> rfl
        simpa only [PiLp.zero_apply, h0, norm_zero] using hht_pos 0
      have hMp_nn : 0 ≤ Mp := (norm_nonneg (pt 0)).trans (hp_bound 0 h0_mem)
      have hInt_p_avg : Integrable (fun x => pt_avg x * divergenceOf (fderiv ℝ v x))
          (volume.restrict (unitSlab ht 1)) := by
        refine (integrable_const (Mp * (3 * Mv))).mono'
          ((hp_avg_cont.mul hCont_div.continuousOn).aestronglyMeasurable hSlab_meas)
          (ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hp_avg_bound x hx) (hDiv_bound x hx) (abs_nonneg _) hMp_nn
      have hInt_p : Integrable (fun x => pt x * divergenceOf (fderiv ℝ v x))
          (volume.restrict (unitSlab ht 1)) := by
        refine (integrable_const (Mp * (3 * Mv))).mono'
          ((hp_cont.mul hCont_div.continuousOn).aestronglyMeasurable hSlab_meas)
          (ae_restrict_of_forall_mem hSlab_meas fun x hx => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hp_bound x hx) (hDiv_bound x hx) (abs_nonneg _) hMp_nn
      rw [integral_sub hInt_strain hInt_p_avg, integral_sub hInt_strain hInt_p]
      congr 1
      have hProd_int : Integrable (Function.uncurry fun x θ => pt (rotation θ x) * divergenceOf (fderiv ℝ v x))
          ((volume.restrict (unitSlab ht 1)).prod angleHaar) := by
        have hCont_prod : ContinuousOn
            (fun q : Cartesian × Real.Angle => pt (rotation q.2 q.1) * divergenceOf (fderiv ℝ v q.1))
            (unitSlab ht 1 ×ˢ univ) := by
          have h1 : ContinuousOn (fun q : Cartesian × Real.Angle => pt (rotation q.2 q.1))
              (unitSlab ht 1 ×ˢ univ) :=
            hp_cont.comp (continuous_rotation_uncurry.comp (continuous_snd.prodMk continuous_fst)).continuousOn
              fun q hq => (rotation_mem_unitSlab q.2 ht 1 q.1).mpr hq.1
          exact h1.mul (hCont_div.comp continuous_fst).continuousOn
        have hEqM : (volume.restrict (unitSlab ht 1)).prod angleHaar =
            (volume.prod angleHaar).restrict (unitSlab ht 1 ×ˢ univ) := by
          conv_lhs => rw [← Measure.restrict_univ (μ := angleHaar)]
          rw [Measure.prod_restrict]
        have hMeas_prod : AEStronglyMeasurable
            (Function.uncurry fun x θ => pt (rotation θ x) * divergenceOf (fderiv ℝ v x))
            ((volume.restrict (unitSlab ht 1)).prod angleHaar) := by
          rw [hEqM]
          exact hCont_prod.aestronglyMeasurable (hSlab_meas.prod MeasurableSet.univ)
        refine (integrable_const (Mp * (3 * Mv))).mono' hMeas_prod ?_
        rw [hEqM]
        refine ae_restrict_of_forall_mem (hSlab_meas.prod MeasurableSet.univ) fun q hq => ?_
        change ‖pt (rotation q.2 q.1) * divergenceOf (fderiv ℝ v q.1)‖ ≤ Mp * (3 * Mv)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hp_bound _ ((rotation_mem_unitSlab q.2 ht 1 q.1).mpr hq.1))
          (hDiv_bound q.1 hq.1) (abs_nonneg _) hMp_nn
      have hSwap_eq : (∫ x in unitSlab ht 1, pt_avg x * divergenceOf (fderiv ℝ v x)) =
          ∫ x in unitSlab ht 1, ∫ θ : Real.Angle,
            pt (rotation θ x) * divergenceOf (fderiv ℝ v x) ∂angleHaar := by
        refine setIntegral_congr_fun hSlab_meas fun x _ => ?_
        exact (MeasureTheory.integral_mul_const (divergenceOf (fderiv ℝ v x))
          (fun θ => pt (rotation θ x))).symm
      rw [hSwap_eq, integral_integral_swap hProd_int]
      have hInner : ∀ θ : Real.Angle,
          (∫ x in unitSlab ht 1, pt (rotation θ x) * divergenceOf (fderiv ℝ v x)) =
            ∫ y in unitSlab ht 1, pt y * divergenceOf (fderiv ℝ v y) := by
        intro θ
        have hInv : ∀ x ∈ unitSlab ht 1,
            divergenceOf (fderiv ℝ v x) = divergenceOf (fderiv ℝ v (rotation θ x)) := by
          intro x hx
          rw [fderiv_rotation_of_axisymmetric hSlab_open hv hvRot θ hx, divergenceOf_tensorConjugation]
        rw [setIntegral_congr_fun hSlab_meas fun x hx => by rw [hInv x hx]]
        have hPre : (rotation θ) ⁻¹' unitSlab ht 1 = unitSlab ht 1 := by
          ext x; exact rotation_mem_unitSlab θ ht 1 x
        conv_lhs => rw [← hPre]
        exact (rotation_measurePreserving θ).setIntegral_preimage_emb
          (rotation θ).toHomeomorph.measurableEmbedding
          (fun y => pt y * divergenceOf (fderiv ℝ v y)) (unitSlab ht 1)
      simp_rw [hInner]
      simp [MeasureTheory.integral_const]
    rw [hPairEq]
    exact hWeakId
  refine ⟨hht_eq, hTt_eq, hht_pos, hht_cd6, hht_9_11,
    ⟨hw_memLp, hGrad_memLp, hp_avg_memLp, hWeakGrad, hSymm, hp_ax, hDiv, hMom⟩, ?_⟩
  have hFd_eq : fderiv ℝ w = fderiv ℝ Wt := by
    funext x
    have hEqFn : w = fun y => Wt y - slabAxialMean ht 1 Wt • axialUnit := rfl
    rw [hEqFn, fderiv_sub_const]
  rw [hFd_eq]

end RescaledWeakSolution

/-! ## Comparison closure identity and main conditional theorem -/

section ComparisonClosureAndMain

private lemma evaluate_eq_of_isZeroRadial {p : Expansion} (hp : isZeroRadial p)
    (ρ ρ' θ : ℝ) (a : ℕ → ℝ) :
    evaluate ρ θ a p = evaluate ρ' θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have hZero : t.powers.radial = 0 := hp t (by simp)
    simp only [evaluate, Term.eval, Powers.eval, hZero, pow_zero, one_mul]
    rw [ih fun s hs => hp s (by simp [hs])]

private lemma evaluate_eq_of_allowedJets {m : ℕ} {p : Expansion} (hp : allowedJets m p)
    (ρ θ : ℝ) {a b : ℕ → ℝ} (hab : ∀ j, 1 ≤ j → j ≤ m → a j = b j) :
    evaluate ρ θ a p = evaluate ρ θ b p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := (hp t (by simp)).2
    have hMap : t.powers.jets.map a = t.powers.jets.map b :=
      List.map_congr_left fun j hj => hab j (ht j hj).1 (ht j hj).2
    simp only [evaluate, Term.eval, Powers.eval, hMap]
    rw [ih fun s hs => hp s (by simp [hs])]

private def forceOneDiffE : Expansion :=
  [⟨⟨0, 1, []⟩, 1⟩, ⟨⟨0, 0, []⟩, -1⟩]

private theorem subE_closure5_nil :
    subE (closure 5) (addE forceOneDiffE (scaleE (-3) baseStrainPoly)) = [] := by
  decide +kernel

private theorem evaluate_closure5 (θ : ℝ) (a : ℕ → ℝ) :
    evaluate 1 θ a (closure 5) = θ - 1 - 3 * evaluate 0 θ a baseStrainPoly := by
  have hId := evaluate_eq_of_subE_nil subE_closure5_nil 1 θ a
  rw [Prop01ComparisonField.evaluate_addE, evaluate_scaleE] at hId
  have hF : evaluate 1 θ a forceOneDiffE = θ - 1 := by
    simp [forceOneDiffE, evaluate, Term.eval, Powers.eval]
    ring
  have hB : evaluate 1 θ a baseStrainPoly = evaluate 0 θ a baseStrainPoly :=
    evaluate_eq_of_isZeroRadial C5_even_parity.2.2.2.1 1 0 θ a
  rw [hF, hB] at hId
  norm_num at hId
  linarith

private lemma jet_scaleProfile {hl : ℝ → ℝ} {z₀ h₀ : ℝ} (hh₀ : h₀ ≠ 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hhl : ContDiff ℝ j hl) (s : ℝ) :
    jet (scaleProfile hl z₀ h₀) j s = jet hl j (z₀ + h₀ * s) := by
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hShift : ContDiff ℝ j (fun x => hl (z₀ + x)) :=
    hhl.comp (contDiff_const.add contDiff_id)
  have hEqFn : scaleProfile hl z₀ h₀ = h₀⁻¹ • fun t => hl (z₀ + h₀ * t) := by
    funext t; simp [scaleProfile, div_eq_inv_mul]
  have hd : iteratedDeriv j (scaleProfile hl z₀ h₀) s =
      h₀ ^ (j - 1) * iteratedDeriv j hl (z₀ + h₀ * s) := by
    rw [hEqFn, iteratedDeriv_const_smul_field,
      congrFun (iteratedDeriv_comp_const_mul hShift h₀) s, iteratedDeriv_comp_const_add]
    have hPow : h₀ ^ j = h₀ * h₀ ^ (j - 1) := by
      calc
        h₀ ^ j = h₀ ^ (j - 1 + 1) := by rw [hj_eq]
        _ = h₀ * h₀ ^ (j - 1) := by rw [pow_succ']
    rw [hPow]
    simp only [smul_eq_mul]
    field_simp [hh₀]
  rw [jet, jet, hd, scaleProfile, div_pow]
  field_simp [pow_ne_zero (j - 1) hh₀]

private lemma comparisonBaseStrain_scaleProfile {hl : ℝ → ℝ} {z₀ h₀ : ℝ} (hh₀ : h₀ ≠ 0)
    (hhl : ContDiff ℝ 4 hl) (T s : ℝ) :
    comparisonBaseStrain (scaleProfile hl z₀ h₀) (T / h₀) s =
      comparisonBaseStrain hl T (z₀ + h₀ * s) := by
  simp only [comparisonBaseStrain]
  have hFr : (T / h₀) / scaleProfile hl z₀ h₀ s = T / hl (z₀ + h₀ * s) := by
    simp only [scaleProfile]
    field_simp [hh₀]
  rw [hFr]
  exact evaluate_eq_of_allowedJets C5_allowedJets.2.2.1 0 _ fun j hj1 hj4 =>
    jet_scaleProfile hh₀ hj1 (hhl.of_le (by exact_mod_cast hj4)) s

private lemma setIntegral_ball_smul {r : ℝ} (hr : 0 < r) (g : Transverse → ℝ) :
    ∫ y in Metric.ball (0 : Transverse) r, g y =
      r ^ 2 * ∫ η in Metric.ball (0 : Transverse) 1, g (r • η) := by
  have hPre : (fun η : Transverse => r • η) ⁻¹' Metric.ball (0 : Transverse) r =
      Metric.ball (0 : Transverse) 1 := by
    ext η
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr.le]
    constructor
    · intro h
      nlinarith [hr]
    · intro h
      calc
        r * ‖η‖ < r * 1 := mul_lt_mul_of_pos_left h hr
        _ = r := mul_one r
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  have hInd : (fun η : Transverse => (Metric.ball (0 : Transverse) 1).indicator (fun x => g (r • x)) η) =
      fun η => (Metric.ball (0 : Transverse) r).indicator g (r • η) := by
    funext η
    rw [← hPre]
    rfl
  rw [hInd, Measure.integral_comp_smul_of_nonneg volume
    ((Metric.ball (0 : Transverse) r).indicator g) r,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  exact hr.le

private lemma iterateD_congr_open {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : EqOn f g U) : ∀ j : ℕ, EqOn (iterateD h j f) (iterateD h j g) U
  | 0 => hfg
  | j + 1 => fun s hs => by
    have ih := iterateD_congr_open (h := h) hU hfg j
    have hEv : iterateD h j f =ᶠ[𝓝 s] iterateD h j g := Eventually.mono (hU.mem_nhds hs) ih
    simp only [iterateD, D, hEv.deriv_eq]

private theorem normalizedComparisonError_eq_weighted_ball_deriv {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} (z₀ : ℝ)
    (hPosAll : ∀ z : AddCircle L, 0 < h z) (hh : ContDiff ℝ 6 (liftCircle L h))
    (hs : ClassicalStokes 1 1 h u p)
    {Wr : Cartesian → Cartesian} {G_Wr : ℝ → ℝ} :
    let hl := liftCircle L h
    let T := stokesTension h u p
    let E := stokesSectionError h u p
    let h₀ := hl z₀
    have hh₀ : 0 < h₀ := hPosAll _
    let h_f := frameRadius h z₀ h₀ hL hh₀
    let u_f := frameVelocity u z₀ h₀ hL hh₀
    let p_f := framePressure p z₀ h₀ hL hh₀
    let ht := liftCircle (h₀⁻¹ * L) h_f
    let Tt := stokesTension h_f u_f p_f
    let Wt := fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y
    let w := subtractSlabAxialMean ht 1 Wt
    ht = scaleProfile hl z₀ h₀ →
      Tt = T / h₀ →
      (∀ z, 0 < ht z) →
      ContDiff ℝ 6 ht →
      ClassicalStokes 1 1 h_f u_f p_f →
      Wr =ᵐ[volume.restrict (unitSlab ht (1 / 2))] w →
      ContinuousOn Wr (unitSlab ht (1 / 2)) →
      (∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt
          (fun t => (1 / Real.pi) *
            ∫ η in Metric.ball (0 : Transverse) 1, Wr (sectionPoint (ht t • η) t) 2)
          (G_Wr s) s) →
      ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        normalizedComparisonError hl E T (z₀ + h₀ * s) = -3 * ht s * G_Wr s := by
  intro hl T E h₀ hh₀ h_f u_f p_f ht Tt Wt w hht_eq hTt_eq hht_pos hht_cd6 hs_f
    hWr_ae hWr_cont hDeriv_Wr s hs_mem
  have : Fact (0 < L) := ⟨hL⟩
  have hLf : 0 < h₀⁻¹ * L := mul_pos (inv_pos.mpr hh₀) hL
  have : Fact (0 < h₀⁻¹ * L) := ⟨hLf⟩
  have hp_f : ∀ z : AddCircle (h₀⁻¹ * L), 0 < h_f z := fun z =>
    QuotientAddGroup.induction_on z fun r => hht_pos r
  have hh_f : Continuous h_f := continuous_coinduced_dom.mpr hht_cd6.continuous
  obtain ⟨_, _, hS_sub_tube⟩ := closedSlab_subset_liftedClosedTube hht_cd6.continuous hp_f
  have hHalf_open : IsOpen (unitSlab ht (1 / 2)) :=
    isOpen_unitSlab fun z _ => hht_cd6.continuous.continuousAt
  have hHalf_sub_one : unitSlab ht (1 / 2) ⊆ unitSlab ht 1 := fun y hy =>
    ⟨lt_trans hy.1 (by norm_num), hy.2⟩
  have hw_cont : ContinuousOn w (unitSlab ht (1 / 2)) := by
    have h1 : ContinuousOn (liftField (h₀⁻¹ * L) u_f) (unitSlab ht (1 / 2)) :=
      hs_f.velocityInterior.continuousOn.mono fun y hy =>
        unitSlab_subset_liftedTube (hHalf_sub_one hy)
    have h2 : ContinuousOn (comparisonVelocity ht Tt) (unitSlab ht (1 / 2)) :=
      (contDiff_comparisonVelocity hht_cd6 hht_pos Tt).continuous.continuousOn
    exact (h1.sub h2).sub continuousOn_const
  have hWr_eqOn : EqOn Wr w (unitSlab ht (1 / 2)) := fun _ hx =>
    MeasureTheory.Measure.eqOn_open_of_ae_eq hWr_ae hHalf_open hWr_cont hw_cont hx
  let u_mean_rescaled : ℝ → ℝ := fun t => (1 / Real.pi) *
    ∫ η in Metric.ball (0 : Transverse) 1,
      (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2
  let Wr_mean : ℝ → ℝ := fun t => (1 / Real.pi) *
    ∫ η in Metric.ball (0 : Transverse) 1, Wr (sectionPoint (ht t • η) t) 2
  have hMeanEq : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      u_mean_rescaled t = Wr_mean t + comparisonAxialMean ht Tt t + slabAxialMean ht 1 Wt := by
    intro t ht_mem
    have hSec_cont : Continuous (fun η : Transverse => sectionPoint (ht t • η) t) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
        (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ (0 : Fin 2))
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ (1 : Fin 2))
      · exact continuous_const
    have hSec_cl : ∀ η ∈ Metric.closedBall (0 : Transverse) 1,
        sectionPoint (ht t • η) t ∈ liftedClosedTube h_f := by
      intro η hη
      refine hS_sub_tube ⟨?_, ?_⟩
      · change |t| ≤ 1
        exact abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
      · have hTr : transversePart (sectionPoint (ht t • η) t) = ht t • η := by
          ext i; fin_cases i <;> rfl
        rw [hTr, norm_smul, Real.norm_of_nonneg (hht_pos t).le]
        calc
          ht t * ‖η‖ ≤ ht t * 1 :=
            mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hη)
              (hht_pos t).le
          _ = liftCircle (h₀⁻¹ * L) h_f ((sectionPoint (ht t • η) t).ofLp 2) := mul_one _
    have hInt_u : IntegrableOn
        (fun η : Transverse => (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2)
        (Metric.ball (0 : Transverse) 1) := by
      have hC_cl : ContinuousOn
          (fun η : Transverse => (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2)
          (Metric.closedBall (0 : Transverse) 1) :=
        ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp_continuousOn
          (hs_f.velocityClosure.continuousOn.comp hSec_cont.continuousOn hSec_cl))
      exact (hC_cl.integrableOn_compact (isCompact_closedBall (0 : Transverse) 1)).mono_set
        Metric.ball_subset_closedBall
    have hInt_c : IntegrableOn
        (fun η : Transverse => (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2)
        (Metric.ball (0 : Transverse) 1) := by
      have hC_cont : Continuous
          (fun η : Transverse => (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2) :=
        (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp
          ((contDiff_comparisonVelocity hht_cd6 hht_pos Tt).continuous.comp hSec_cont)
      exact (hC_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Transverse) 1)).mono_set
        Metric.ball_subset_closedBall
    have hInt_const : IntegrableOn (fun _ : Transverse => slabAxialMean ht 1 Wt)
        (Metric.ball (0 : Transverse) 1) :=
      integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
    have hWr_pt : ∀ η ∈ Metric.ball (0 : Transverse) 1,
        Wr (sectionPoint (ht t • η) t) 2 =
          (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2 -
            (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2 -
            slabAxialMean ht 1 Wt := by
      intro η hη
      have hMem_slab : sectionPoint (ht t • η) t ∈ unitSlab ht (1 / 2) := by
        refine ⟨?_, ?_⟩
        · change |t| < 1 / 2
          exact abs_lt.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
        · have hTr : transversePart (sectionPoint (ht t • η) t) = ht t • η := by
            ext i; fin_cases i <;> rfl
          rw [hTr, norm_smul, Real.norm_of_nonneg (hht_pos t).le]
          calc
            ht t * ‖η‖ < ht t * 1 :=
              mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_zero_right] using hη)
                (hht_pos t)
            _ = liftCircle (h₀⁻¹ * L) h_f ((sectionPoint (ht t • η) t).ofLp 2) := mul_one _
      have hEqW := hWr_eqOn hMem_slab
      have hAx2 : axialUnit.ofLp 2 = 1 := by simp [axialUnit]
      have hCoord := congrArg (fun v : Cartesian => v.ofLp 2) hEqW
      change Wr (sectionPoint (ht t • η) t) 2 =
          (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2 -
            (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2 -
            slabAxialMean ht 1 Wt * axialUnit.ofLp 2 at hCoord
      simpa only [hAx2, mul_one] using hCoord
    have hWr_int_eq :
        ∫ η in Metric.ball (0 : Transverse) 1, Wr (sectionPoint (ht t • η) t) 2 =
          (∫ η in Metric.ball (0 : Transverse) 1,
              (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2) -
            (∫ η in Metric.ball (0 : Transverse) 1,
              (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2) -
            ∫ _ in Metric.ball (0 : Transverse) 1, slabAxialMean ht 1 Wt := by
      have hInt_uc : IntegrableOn
          (fun η : Transverse =>
            (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2 -
              (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2)
          (Metric.ball (0 : Transverse) 1) := hInt_u.sub hInt_c
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hWr_pt]
      change (∫ η in Metric.ball (0 : Transverse) 1,
          ((fun η => (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t)).ofLp 2 -
              (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2) η -
            (fun _ => slabAxialMean ht 1 Wt) η)) = _
      rw [integral_sub hInt_uc hInt_const]
      congr 1
      exact integral_sub hInt_u hInt_c
    have hComp_int : (1 / Real.pi) *
        ∫ η in Metric.ball (0 : Transverse) 1,
          (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2 =
        comparisonAxialMean ht Tt t := by
      have hBall := axialSectionIntegral_comparisonVelocity_ball hht_pos Tt t
      rw [setIntegral_ball_smul (hht_pos t)] at hBall
      have hht_ne : ht t ≠ 0 := (hht_pos t).ne'
      calc
        (1 / Real.pi) * ∫ η in Metric.ball (0 : Transverse) 1,
              (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2
            = (ht t ^ 2 * ∫ η in Metric.ball (0 : Transverse) 1,
                (comparisonVelocity ht Tt (sectionPoint (ht t • η) t)).ofLp 2) /
                (Real.pi * ht t ^ 2) := by
              field_simp [hht_ne, Real.pi_ne_zero]
        _ = (Real.pi * ht t ^ 2 * comparisonAxialMean ht Tt t) / (Real.pi * ht t ^ 2) := by
              rw [hBall]
        _ = comparisonAxialMean ht Tt t := by
              field_simp [hht_ne, Real.pi_ne_zero]
    have hConst_int : (1 / Real.pi) *
        ∫ _ in Metric.ball (0 : Transverse) 1, slabAxialMean ht 1 Wt = slabAxialMean ht 1 Wt := by
      rw [setIntegral_const, smul_eq_mul, volume_real_ball_transverse_one]
      field_simp [Real.pi_ne_zero]
    dsimp only [Wr_mean, u_mean_rescaled]
    rw [hWr_int_eq, mul_sub, mul_sub, hComp_int, hConst_int]
    ring
  have hDeriv_rescaled : HasDerivAt u_mean_rescaled
      (G_Wr s + comparisonBaseStrain ht Tt s / ht s) s := by
    have hD1 : HasDerivAt Wr_mean (G_Wr s) s := hDeriv_Wr s hs_mem
    have hD2 : HasDerivAt (comparisonAxialMean ht Tt) (comparisonBaseStrain ht Tt s / ht s) s :=
      hasDerivAt_comparisonAxialMean (hht_cd6.of_le (by norm_num)) hht_pos s
    have hD3 : HasDerivAt (fun _ => slabAxialMean ht 1 Wt) 0 s := hasDerivAt_const s _
    have hSum := ((hD1.add hD2).add hD3)
    rw [add_zero] at hSum
    exact hSum.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hs_mem) hMeanEq)
  have hVel_trans (t : ℝ) (η : Transverse) :
      liftField (h₀⁻¹ * L) u_f (sectionPoint (ht t • η) t) =
        liftField L u (sectionPoint (hl (z₀ + h₀ * t) • η) (z₀ + h₀ * t)) := by
    rw [liftField_frameVelocity u z₀ h₀ hL hh₀]
    have hPt : h₀ • sectionPoint (ht t • η) t + EuclideanSpace.single (2 : Fin 3) z₀ =
        sectionPoint (hl (z₀ + h₀ * t) • η) (z₀ + h₀ * t) := by
      have hHt_mul : h₀ * ht t = hl (z₀ + h₀ * t) := by
        rw [hht_eq]; exact mul_div_cancel₀ _ hh₀.ne'
      ext i
      fin_cases i
      · change h₀ * (ht t * η.ofLp 0) + 0 = hl (z₀ + h₀ * t) * η.ofLp 0
        rw [add_zero, ← mul_assoc, hHt_mul]
      · change h₀ * (ht t * η.ofLp 1) + 0 = hl (z₀ + h₀ * t) * η.ofLp 1
        rw [add_zero, ← mul_assoc, hHt_mul]
      · change h₀ * t + z₀ = z₀ + h₀ * t
        ring
    have hZero : (EuclideanSpace.single (2 : Fin 3) (0 : ℝ) : Cartesian) = 0 := by
      ext i; fin_cases i <;> simp
    simp only [windowVelocity, hPt, hZero, sub_zero]
  have hMean_phys_eq : ∀ x : ℝ,
      meanVelocity (fun x _ => hl x) (flux (fun _ => h) (fun _ => u)) x 0 =
        u_mean_rescaled ((x - z₀) / h₀) := by
    intro x
    have hx_pos : 0 < hl x := hPosAll _
    have hFlux : flux (fun _ => h) (fun _ => u) x 0 =
        ∫ y in Metric.ball (0 : Transverse) (hl x), (liftField L u (sectionPoint y x)).ofLp 2 := by
      change sectionFlux h u x = _
      rw [sectionFlux_eq_disc]
      have hProj (y : Transverse) : periodicProjection L (sectionPoint y x) = (y, (x : AddCircle L)) :=
        Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
      change (u (y, (x : AddCircle L))).ofLp 2 = (u (periodicProjection L (sectionPoint y x))).ofLp 2
      rw [hProj y]
    have hInv_pt : z₀ + h₀ * ((x - z₀) / h₀) = x := by
      rw [mul_div_cancel₀ _ hh₀.ne', add_sub_cancel]
    have hInt_eq : (∫ η in Metric.ball (0 : Transverse) 1,
          (liftField L u (sectionPoint (hl x • η) x)).ofLp 2) =
        ∫ η in Metric.ball (0 : Transverse) 1,
          (liftField (h₀⁻¹ * L) u_f (sectionPoint (ht ((x - z₀) / h₀) • η) ((x - z₀) / h₀))).ofLp 2 := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun η _ => ?_
      rw [hVel_trans ((x - z₀) / h₀) η, hInv_pt]
    rw [meanVelocity, hFlux, setIntegral_ball_smul hx_pos, hInt_eq]
    dsimp only [u_mean_rescaled]
    field_simp [hx_pos.ne', Real.pi_ne_zero]
  have hInvAff : HasDerivAt (fun x => (x - z₀) / h₀) h₀⁻¹ (z₀ + h₀ * s) := by
    simpa using ((hasDerivAt_id (z₀ + h₀ * s)).sub_const z₀).div_const h₀
  have hAt_s : (z₀ + h₀ * s - z₀) / h₀ = s := by field_simp [hh₀.ne']; ring
  have hDeriv_phys : HasDerivAt
      (fun x => meanVelocity (fun x _ => hl x) (flux (fun _ => h) (fun _ => u)) x 0)
      ((G_Wr s + comparisonBaseStrain ht Tt s / ht s) * h₀⁻¹) (z₀ + h₀ * s) := by
    have hFun : (fun x => meanVelocity (fun x _ => hl x) (flux (fun _ => h) (fun _ => u)) x 0) =
        u_mean_rescaled ∘ fun x => (x - z₀) / h₀ := funext hMean_phys_eq
    have hDeriv_rescaled' : HasDerivAt u_mean_rescaled
        (G_Wr s + comparisonBaseStrain ht Tt s / ht s) ((z₀ + h₀ * s - z₀) / h₀) := by
      rw [hAt_s]
      exact hDeriv_rescaled
    rw [hFun]
    exact hDeriv_rescaled'.comp (z₀ + h₀ * s) hInvAff
  have hE_val : E (z₀ + h₀ * s) =
      T - hl (z₀ + h₀ * s) -
        3 * hl (z₀ + h₀ * s) ^ 2 * ((G_Wr s + comparisonBaseStrain ht Tt s / ht s) * h₀⁻¹) := by
    change sectionError 1 1 (fun _ => h) (fun _ => u) (fun _ => p) (z₀ + h₀ * s) 0 = _
    unfold sectionError
    have hT_val : force 1 1 (fun _ => h) (fun _ => u) (fun _ => p) (z₀ + h₀ * s) 0 / Real.pi = T := by
      have hAx := axialForce_eq (continuous_coinduced_dom.mpr hh.continuous) hPosAll
        (hh.of_le (by norm_num)) hs (z₀ + h₀ * s) 0
      change axialForce 1 1 h u p (z₀ + h₀ * s) / Real.pi =
        axialForce 1 1 h u p 0 / Real.pi
      rw [hAx]
    change force 1 1 (fun _ => h) (fun _ => u) (fun _ => p) (z₀ + h₀ * s) 0 / Real.pi -
        1 * hl (z₀ + h₀ * s) -
        3 * 1 * hl (z₀ + h₀ * s) ^ 2 *
          deriv (fun x => meanVelocity (fun x _ => hl x) (flux (fun _ => h) (fun _ => u)) x 0)
            (z₀ + h₀ * s) = _
    rw [hT_val, hDeriv_phys.deriv]
    ring
  have hEval_c5 :
      evaluate 1 (forceRatio hl T (z₀ + h₀ * s)) (fun j => jet hl j (z₀ + h₀ * s)) (closure 5) =
        forceRatio hl T (z₀ + h₀ * s) - 1 - 3 * comparisonBaseStrain ht Tt s := by
    rw [evaluate_closure5]
    have hBase : evaluate 0 (forceRatio hl T (z₀ + h₀ * s)) (fun j => jet hl j (z₀ + h₀ * s))
          baseStrainPoly = comparisonBaseStrain ht Tt s := by
      rw [hht_eq, hTt_eq, comparisonBaseStrain_scaleProfile hh₀.ne' (hh.of_le (by norm_num)) T s]
      rfl
    rw [hBase]
  have hhl_val : hl (z₀ + h₀ * s) = h₀ * ht s := by
    rw [hht_eq, scaleProfile, mul_div_cancel₀ _ hh₀.ne']
  rw [normalizedComparisonError, normalizedClosure, hE_val, hEval_c5, forceRatio, hhl_val]
  field_simp [hh₀.ne', (hht_pos s).ne']
  ring

/-- Proposition 5.1 (`red:local-closure`) conditional on `AppB.Lemma01Statement.statement`. -/
theorem of_inputs (hB1 : AppB.Lemma01Statement.statement) : Prop01Statement.statement := by
  intro ν α₅ μ hν4 hν5 hα0 hα1 hμ0 hμC
  obtain ⟨C_en, hC_en_pos, δ_en, hδ_en_pos, hδ_en_le, _, hEnergy⟩ :=
    exists_unitSlab_comparison_strain_l2_le hν4 hν5 hμ0 hμC
  obtain ⟨C_res, hC_res_pos, hRes⟩ := exists_rescaled_comparison_holderData hν4 hν5 hα0 hα1
  obtain ⟨C_B1, hC_B1_nn, hB1_stmt⟩ := hB1 5 α₅ 2 (by omega) hα0 hα1
  obtain ⟨C_int, hC_int_nn, hMeanDeriv⟩ := exists_ball_mean_deriv_holder α₅ hα0 hα1
  let C_scale : ℝ := max C_en (2 * C_res)
  have hC_scale_pos : 0 < C_scale := lt_of_lt_of_le hC_en_pos (le_max_left _ _)
  let C_raw : ℝ := 3 * 2 ^ 20 * 8 ^ 5 * C_int * C_B1 * C_scale
  let C_cmp : ℝ := max C_raw 1
  have hC_cmp_pos : 0 < C_cmp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_cmp + 2 * Prop01WeightedClosure.correctionConstant,
    add_pos hC_cmp_pos (mul_pos (by norm_num) Prop01WeightedClosure.correctionConstant_pos),
    δ_en, hδ_en_pos, ?_⟩
  intro L hL h u p z₀
  have : Fact (0 < L) := ⟨hL⟩
  intro hl T E hPosAll hh6 hh10 hs hJet6 hJet10
  have hh₀ : 0 < hl z₀ := hPosAll _
  let h₀ : ℝ := hl z₀
  let h_f := frameRadius h z₀ h₀ hL hh₀
  let u_f := frameVelocity u z₀ h₀ hL hh₀
  let p_f := framePressure p z₀ h₀ hL hh₀
  let ht := liftCircle (h₀⁻¹ * L) h_f
  let Tt := stokesTension h_f u_f p_f
  let Wt := fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y
  let pt := fun y => liftField (h₀⁻¹ * L) p_f y - comparisonPressure ht Tt y
  let w := subtractSlabAxialMean ht 1 Wt
  let pt_avg := fun y => ∫ θ : Real.Angle, pt (rotation θ y) ∂angleHaar
  let Ft := fun y => -comparisonBodyForce ht Tt y
  let gt := fun y => -comparisonWallTraction ht Tt y
  obtain ⟨hht_eq, hTt_eq, hht_pos, hht_cd6, hht_9_11, hSlabWeak, hStrain_l2_eq⟩ :=
    frame_slabWeakSolution hL z₀ hPosAll hh6 hs hν4 hδ_en_pos hδ_en_le hJet6
  have hStrain_l2_le :
      l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ Wt y)) ≤
        C_en * μ ^ (-1 / 2 : ℝ) * screenedJetSup hl T μ ν z₀ :=
    hEnergy hL z₀ hPosAll hh6 hs hJet6 hh₀
  have hht_eq' : ht = scaleProfile hl z₀ (hl z₀) := hht_eq
  have hTt_eq' : Tt = T / hl z₀ := hTt_eq
  have hRes_out :
      (∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) ht 5, HolderBudget Jh α₅ 2) ∧
        ForceBound (unitSlab ht 1) α₅ Ft (C_res * localJetSup hl T ν ν z₀) 4 ∧
        HolderData lateralParameters (polarTraction ht gt) 4 α₅ (C_res * localJetSup hl T ν ν z₀) := by
    have hRaw := hRes (hl := hl) (T := T) hδ_en_pos hδ_en_le (fun z => hPosAll _) hh6 hh10 hJet10
    dsimp only at hRaw
    change (∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) (scaleProfile hl z₀ (hl z₀)) 5, HolderBudget Jh α₅ 2) ∧
        ForceBound (unitSlab (scaleProfile hl z₀ (hl z₀)) 1) α₅
          (fun y => -comparisonBodyForce (scaleProfile hl z₀ (hl z₀)) (T / hl z₀) y)
          (C_res * localJetSup hl T ν ν z₀) 4 ∧
        HolderData lateralParameters
          (polarTraction (scaleProfile hl z₀ (hl z₀))
            (fun y => -comparisonWallTraction (scaleProfile hl z₀ (hl z₀)) (T / hl z₀) y))
          4 α₅ (C_res * localJetSup hl T ν ν z₀) at hRaw
    rw [← hht_eq', ← hTt_eq'] at hRaw
    exact hRaw
  obtain ⟨⟨Jh_1, hBud_1⟩, hForceBound, hWallHolder⟩ := hRes_out
  have hSlab_open : IsOpen (unitSlab ht 1) :=
    isOpen_unitSlab fun z _ => hht_cd6.continuous.continuousAt
  obtain ⟨Wr, pr, BW, Bp, hWr_ae, _, hWr_grad, hpr_hold, hBW_bound⟩ :=
    hB1_stmt ht Jh_1 (fun z hz => hht_9_11 z ⟨hz.1.le, hz.2.le⟩) hBud_1
      w (fderiv ℝ w) pt_avg Ft 0 0 gt
      (C_res * localJetSup hl T ν ν z₀) 0 0 (C_res * localJetSup hl T ν ν z₀)
      hSlabWeak hForceBound (zero_holderData hSlab_open α₅ 4) (zero_holderData hSlab_open α₅ 4)
      hWallHolder
  obtain ⟨J_pr, hBud_pr⟩ := hpr_hold
  have hBp_nn : 0 ≤ Bp := holderBudget_nonneg hBud_pr
  obtain ⟨J_Wr, M_Wr, H_Wr, hBd_Wr, hSum_Wr⟩ := hWr_grad
  have hBW_nn : 0 ≤ BW := by
    have hSum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 (5 + 1), M_Wr i :=
      Finset.sum_nonneg fun i hi =>
        hBd_Wr.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)
    linarith [hBd_Wr.H_nonneg]
  have hScr_nn : 0 ≤ screenedJetSup hl T μ ν z₀ := by
    refine Real.sSup_nonneg fun y hy => ?_
    rcases hy with ⟨z, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by positivity) (Real.rpow_nonneg (Prop01JetScale.jetScale_nonneg _ _ _) _))
  have hLoc_nn : 0 ≤ localJetSup hl T ν ν z₀ := by
    refine Real.sSup_nonneg fun y hy => ?_
    rcases hy with ⟨z, _, rfl⟩
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Prop01JetScale.jetScale_nonneg _ _ _) _)
  have hMu_nn : 0 ≤ μ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hμ0.le _
  have hComp_nn : 0 ≤ comparisonScale hl T μ ν z₀ :=
    add_nonneg (mul_nonneg hMu_nn hScr_nn) hLoc_nn
  have hBW_le : BW ≤ C_B1 * C_scale * comparisonScale hl T μ ν z₀ := by
    have hLhs : BW ≤ BW + Bp := le_add_of_nonneg_right hBp_nn
    have hEn_w : l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) ≤
        C_en * (μ ^ (-1 / 2 : ℝ) * screenedJetSup hl T μ ν z₀) := by
      rw [hStrain_l2_eq]
      simpa only [mul_assoc] using hStrain_l2_le
    have hSum_rhs :
        l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) +
            C_res * localJetSup hl T ν ν z₀ + 0 + 0 + C_res * localJetSup hl T ν ν z₀ ≤
          C_scale * comparisonScale hl T μ ν z₀ := by
      calc
        l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) +
              C_res * localJetSup hl T ν ν z₀ + 0 + 0 + C_res * localJetSup hl T ν ν z₀
            = l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) +
                2 * C_res * localJetSup hl T ν ν z₀ := by ring
        _ ≤ C_en * (μ ^ (-1 / 2 : ℝ) * screenedJetSup hl T μ ν z₀) +
              (2 * C_res) * localJetSup hl T ν ν z₀ := by gcongr
        _ ≤ C_scale * (μ ^ (-1 / 2 : ℝ) * screenedJetSup hl T μ ν z₀) +
              C_scale * localJetSup hl T ν ν z₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = C_scale * comparisonScale hl T μ ν z₀ := by
            rw [comparisonScale, mul_add]
    calc
      BW ≤ BW + Bp := hLhs
      _ ≤ C_B1 * (l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ w y)) +
            C_res * localJetSup hl T ν ν z₀ + 0 + 0 + C_res * localJetSup hl T ν ν z₀) := hBW_bound
      _ ≤ C_B1 * (C_scale * comparisonScale hl T μ ν z₀) :=
          mul_le_mul_of_nonneg_left hSum_rhs hC_B1_nn
      _ = C_B1 * C_scale * comparisonScale hl T μ ν z₀ := by ring
  let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  have hU_sub : U ⊆ Ioo (-1 : ℝ) 1 := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let Jh_U : ClosedPatchJets U ht 5 := Jh_1.restrict isOpen_Ioo hU_sub
  have hBud_U : HolderBudget Jh_U α₅ 2 := by
    obtain ⟨M, H, hBd, hSum⟩ := hBud_1
    exact ⟨M, H, hBd.restrict isOpen_Ioo hU_sub, hSum⟩
  have hWr_grad' : GradientHolderData (unitSlab ht (1 / 2)) Wr 5 α₅ BW :=
    ⟨J_Wr, M_Wr, H_Wr, hBd_Wr, hSum_Wr⟩
  obtain ⟨hDeriv_Wr, hHold_G_Wr⟩ := hMeanDeriv Jh_U hBud_U (fun s _ => hht_pos s) hWr_grad'
  let G_Wr : ℝ → ℝ := fun s => (1 / Real.pi) *
    ∫ η in Metric.ball (0 : Transverse) 1,
      ((fderivWithin ℝ Wr (unitSlab ht (1 / 2)) (sectionPoint (ht s • η) s))
        (sectionPoint (deriv ht s • η) 1)) 2
  have hLf : 0 < h₀⁻¹ * L := mul_pos (inv_pos.mpr hh₀) hL
  have : Fact (0 < h₀⁻¹ * L) := ⟨hLf⟩
  have hs_f : ClassicalStokes 1 1 h_f u_f p_f :=
    frame_classicalStokes (hh6.of_le (by norm_num)) hPosAll hs z₀ h₀ hh₀
  have hEqOn_err : EqOn (fun s => normalizedComparisonError hl E T (z₀ + h₀ * s))
      (fun s => -3 * (ht s * G_Wr s)) U := fun s hs_mem => by
    have hEq := normalizedComparisonError_eq_weighted_ball_deriv (Wr := Wr) (G_Wr := G_Wr)
      hL z₀ hPosAll hh6 hs hht_eq hTt_eq hht_pos hht_cd6 hs_f hWr_ae
      J_Wr.contDiffOn.continuousOn hDeriv_Wr s hs_mem
    simpa only [mul_assoc] using hEq
  have hht_step : ∀ (m : ℕ), m ≤ 5 → OpenIntervalHolder U ht m α₅ 8 := fun m hm => by
    simpa only [show (4 * 2 : ℝ) = 8 by norm_num] using
      OpenIntervalHolder.of_closedPatchJets isOpen_Ioo (closedPatchJetsOfLe Jh_U hm)
        (holderBudget_ofLe_convex (convex_Ioo (-1 / 2) (1 / 2)) Jh_U hα0.le hα1.le hBud_U hm)
  let g₀ : ℝ → ℝ := fun s => -3 * (ht s * G_Wr s)
  have hg₀ : OpenIntervalHolder U g₀ 4 α₅ (3 * 2 ^ 6 * 8 * (C_int * BW)) := by
    have hProd := (hht_step 4 (by omega)).mul hα0.le hα1.le hHold_G_Wr
    have hMul := hProd.const_mul (-3 : ℝ)
    simpa only [g₀, abs_neg, show |(3 : ℝ)| = 3 by norm_num, mul_assoc] using hMul
  have hStep1 : OpenIntervalHolder U (iterateD ht 1 g₀) 3 α₅
      (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))) :=
    (hht_step 3 (by omega)).weightedDeriv hα0.le hα1.le hg₀
  have hStep2 : OpenIntervalHolder U (iterateD ht 2 g₀) 2 α₅
      (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW)))) :=
    (hht_step 2 (by omega)).weightedDeriv hα0.le hα1.le hStep1
  have hStep3 : OpenIntervalHolder U (iterateD ht 3 g₀) 1 α₅
      (2 ^ (1 + 2) * 8 * (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))))) :=
    (hht_step 1 (by omega)).weightedDeriv hα0.le hα1.le hStep2
  have hStep4 : OpenIntervalHolder U (iterateD ht 4 g₀) 0 α₅
      (2 ^ (0 + 2) * 8 * (2 ^ (1 + 2) * 8 *
        (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW)))))) :=
    (hht_step 0 (by omega)).weightedDeriv hα0.le hα1.le hStep3
  have hB4_eq :
      2 ^ (0 + 2) * 8 * (2 ^ (1 + 2) * 8 *
          (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))))) =
        3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) := by ring
  have hStep4' : OpenIntervalHolder U (iterateD ht 4 g₀) 0 α₅
      (3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW)) := by
    simpa only [hB4_eq] using hStep4
  have hB4_le : 3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
    calc
      3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW)
          ≤ 3 * 2 ^ 20 * 8 ^ 5 * (C_int * (C_B1 * C_scale * comparisonScale hl T μ ν z₀)) := by
            gcongr
      _ = C_raw * comparisonScale hl T μ ν z₀ := by dsimp only [C_raw]; ring
      _ ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
            gcongr
            exact le_max_left _ _
  have hHalf_to_U : ∀ x ∈ halfSlab hl z₀, (x - z₀) / h₀ ∈ U := by
    intro x hx
    exact ⟨by rw [lt_div_iff₀ hh₀]; linarith [hx.1], by rw [div_lt_iff₀ hh₀]; linarith [hx.2]⟩
  have hU_to_half : ∀ s ∈ U, z₀ + h₀ * s ∈ halfSlab hl z₀ := fun s hs =>
    ⟨by change z₀ - h₀ / 2 < z₀ + h₀ * s; nlinarith [hs.1, hh₀],
      by change z₀ + h₀ * s < z₀ + h₀ / 2; nlinarith [hs.2, hh₀]⟩
  have hHalf_open : IsOpen (halfSlab hl z₀) := isOpen_Ioo
  have hHalf_sub_Icc : halfSlab hl z₀ ⊆ Icc (z₀ - hl z₀) (z₀ + hl z₀) := fun x hx =>
    ⟨by linarith [hx.1, hh₀], by linarith [hx.2, hh₀]⟩
  have hReg_err : ContDiffOn ℝ 4 (normalizedComparisonError hl E T) (halfSlab hl z₀) := by
    have hComp : ContDiffOn ℝ 4 (fun x => g₀ ((x - z₀) / h₀)) (halfSlab hl z₀) := by
      refine hg₀.contDiffOn.comp (((contDiff_id.sub contDiff_const).div_const h₀).contDiffOn) ?_
      exact hHalf_to_U
    refine hComp.congr fun x hx => ?_
    have hInv : z₀ + h₀ * ((x - z₀) / h₀) = x := by rw [mul_div_cancel₀ _ hh₀.ne', add_sub_cancel]
    have hEq := hEqOn_err (hHalf_to_U x hx)
    simpa only [hInv] using hEq
  have hCmp : ComparisonEstimate hl E T μ ν α₅ C_cmp z₀ := by
    refine ⟨hReg_err, ?_, ?_⟩
    · intro j hj
      have h0_mem : (0 : ℝ) ∈ U := by norm_num [U]
      have hRewrite : iterateD hl j (normalizedComparisonError hl E T) z₀ = iterateD ht j g₀ 0 := by
        have hZ : z₀ = z₀ + h₀ * 0 := by ring
        conv_lhs => rw [hZ]
        rw [iterateD_scale_halfSlab hh₀.ne' (normalizedComparisonError hl E T) j,
          show (fun t => hl (z₀ + h₀ * t) / h₀) = ht from hht_eq'.symm]
        exact iterateD_congr_open isOpen_Ioo hEqOn_err j h0_mem
      rw [hRewrite]
      have hC_int_BW : 0 ≤ C_int * BW := mul_nonneg hC_int_nn hBW_nn
      have hIt0 : |iterateD ht 0 g₀ 0| ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
        have hb := hg₀.bound 0 (Nat.zero_le 4) 0 h0_mem
        rw [iteratedDeriv_zero] at hb
        have h04 : 3 * 2 ^ 6 * 8 * (C_int * BW) ≤ 3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) := by
          have : (3 * 2 ^ 6 * 8 : ℝ) ≤ 3 * 2 ^ 20 * 8 ^ 5 := by norm_num
          exact mul_le_mul_of_nonneg_right this hC_int_BW
        exact hb.trans (h04.trans hB4_le)
      have hIt1 : |iterateD ht 1 g₀ 0| ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
        have hb := hStep1.bound 0 (Nat.zero_le 3) 0 h0_mem
        rw [iteratedDeriv_zero] at hb
        have h14 : 2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW)) ≤
            3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) := by
          calc
            2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))
                = (2 ^ 5 * 8 * 3 * 2 ^ 6 * 8) * (C_int * BW) := by ring
            _ ≤ (3 * 2 ^ 20 * 8 ^ 5) * (C_int * BW) := by
                exact mul_le_mul_of_nonneg_right (by norm_num) hC_int_BW
        exact hb.trans (h14.trans hB4_le)
      have hIt2 : |iterateD ht 2 g₀ 0| ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
        have hb := hStep2.bound 0 (Nat.zero_le 2) 0 h0_mem
        rw [iteratedDeriv_zero] at hb
        have h24 : 2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))) ≤
            3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) := by
          calc
            2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW)))
                = (2 ^ 4 * 8 * 2 ^ 5 * 8 * 3 * 2 ^ 6 * 8) * (C_int * BW) := by ring
            _ ≤ (3 * 2 ^ 20 * 8 ^ 5) * (C_int * BW) :=
                mul_le_mul_of_nonneg_right (by norm_num) hC_int_BW
        exact hb.trans (h24.trans hB4_le)
      have hIt3 : |iterateD ht 3 g₀ 0| ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
        have hb := hStep3.bound 0 (Nat.zero_le 1) 0 h0_mem
        rw [iteratedDeriv_zero] at hb
        have h34 : 2 ^ (1 + 2) * 8 *
              (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW)))) ≤
            3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) := by
          calc
            2 ^ (1 + 2) * 8 *
                  (2 ^ (2 + 2) * 8 * (2 ^ (3 + 2) * 8 * (3 * 2 ^ 6 * 8 * (C_int * BW))))
                = (2 ^ 3 * 8 * 2 ^ 4 * 8 * 2 ^ 5 * 8 * 3 * 2 ^ 6 * 8) * (C_int * BW) := by ring
            _ ≤ (3 * 2 ^ 20 * 8 ^ 5) * (C_int * BW) :=
                mul_le_mul_of_nonneg_right (by norm_num) hC_int_BW
        exact hb.trans (h34.trans hB4_le)
      have hIt4 : |iterateD ht 4 g₀ 0| ≤ C_cmp * comparisonScale hl T μ ν z₀ := by
        have hb := hStep4'.bound 0 (le_refl 0) 0 h0_mem
        rw [iteratedDeriv_zero] at hb
        exact hb.trans hB4_le
      rcases j with _ | _ | _ | _ | _ | j
      · exact hIt0
      · exact hIt1
      · exact hIt2
      · exact hIt3
      · exact hIt4
      · omega
    · intro x hx y hy
      let s₁ : ℝ := (x - z₀) / h₀
      let s₂ : ℝ := (y - z₀) / h₀
      have hs₁ : s₁ ∈ U := hHalf_to_U x hx
      have hs₂ : s₂ ∈ U := hHalf_to_U y hy
      have hx_eq : x = z₀ + h₀ * s₁ := by dsimp only [s₁]; rw [mul_div_cancel₀ _ hh₀.ne', add_sub_cancel]
      have hy_eq : y = z₀ + h₀ * s₂ := by dsimp only [s₂]; rw [mul_div_cancel₀ _ hh₀.ne', add_sub_cancel]
      have hDiff_s : |s₁ - s₂| = |x - y| / hl z₀ := by
        have hSub : s₁ - s₂ = (x - y) / h₀ := by dsimp only [s₁, s₂]; ring
        rw [hSub, abs_div, abs_of_pos hh₀]
      have hEx : iterateD hl 4 (normalizedComparisonError hl E T) x = iterateD ht 4 g₀ s₁ := by
        conv_lhs => rw [hx_eq]
        rw [iterateD_scale_halfSlab hh₀.ne' (normalizedComparisonError hl E T) 4,
          show (fun t => hl (z₀ + h₀ * t) / h₀) = ht from hht_eq'.symm]
        exact iterateD_congr_open isOpen_Ioo hEqOn_err 4 hs₁
      have hEy : iterateD hl 4 (normalizedComparisonError hl E T) y = iterateD ht 4 g₀ s₂ := by
        conv_lhs => rw [hy_eq]
        rw [iterateD_scale_halfSlab hh₀.ne' (normalizedComparisonError hl E T) 4,
          show (fun t => hl (z₀ + h₀ * t) / h₀) = ht from hht_eq'.symm]
        exact iterateD_congr_open isOpen_Ioo hEqOn_err 4 hs₂
      rw [hEx, hEy]
      have hHold4 := hStep4'.holder s₁ hs₁ s₂ hs₂
      rw [iteratedDeriv_zero, hDiff_s] at hHold4
      calc
        |iterateD ht 4 g₀ s₁ - iterateD ht 4 g₀ s₂|
            ≤ 3 * 2 ^ 20 * 8 ^ 5 * (C_int * BW) * (|x - y| / hl z₀) ^ α₅ := hHold4
        _ ≤ C_cmp * comparisonScale hl T μ ν z₀ * (|x - y| / hl z₀) ^ α₅ := by
            gcongr
  have hδ_en_half : δ_en ≤ 1 / 2 := hδ_en_le.trans (by norm_num)
  obtain ⟨hRemPt, hRemHold⟩ :=
    remainder_estimates_of_comparison hh₀ hμ0 hν4 hν5 hα0 hα1 hC_cmp_pos.le
      (fun z _ => hPosAll _) hh10 (fun z hz => (hJet10 z hz).trans hδ_en_half) hCmp
  have hRemReg : ContDiffOn ℝ 4 (normalizedRemainder hl E T) (halfSlab hl z₀) := by
    have hh10_half : ContDiffOn ℝ 10 hl (halfSlab hl z₀) := hh10.mono hHalf_sub_Icc
    have hh4_half : ContDiffOn ℝ 4 hl (halfSlab hl z₀) := hh10_half.of_le (by norm_num)
    have hh7_half : ContDiffOn ℝ 7 hl (halfSlab hl z₀) := hh10_half.of_le (by norm_num)
    have hPos_half : ∀ z ∈ halfSlab hl z₀, 0 < hl z := fun z _ => hPosAll _
    have hPos_half_ne : ∀ z ∈ halfSlab hl z₀, hl z ≠ 0 := fun z hz => (hPos_half z hz).ne'
    have hFr_reg : ContDiffOn ℝ 4 (forceRatio hl T) (halfSlab hl z₀) :=
      contDiffOn_const.div hh4_half hPos_half_ne
    have hBase_reg : ContDiffOn ℝ 4 (comparisonBaseStrain hl T) (halfSlab hl z₀) :=
      contDiffOn_comparisonBaseStrain hHalf_open (k := 10) (d := 4) hh10_half hPos_half T (by omega)
    have hQuad_reg : ContDiffOn ℝ 4 (normalizedQuadratic hl T) (halfSlab hl z₀) :=
      contDiffOn_normalizedQuadratic hHalf_open hh7_half hPos_half_ne T
    have hEq_rem : EqOn (normalizedRemainder hl E T)
        (fun z => normalizedComparisonError hl E T z +
          (forceRatio hl T z - 1 - 3 * comparisonBaseStrain hl T z) -
          normalizedQuadratic hl T z) (halfSlab hl z₀) := by
      intro z _
      change normalizedClosure hl E z - normalizedQuadratic hl T z = _
      have hC5z : evaluate 1 (forceRatio hl T z) (fun j => jet hl j z) (closure 5) =
          forceRatio hl T z - 1 - 3 * comparisonBaseStrain hl T z := by
        rw [evaluate_closure5]
        rfl
      have hErrz : normalizedComparisonError hl E T z =
          normalizedClosure hl E z - evaluate 1 (forceRatio hl T z) (fun j => jet hl j z) (closure 5) :=
        rfl
      linarith [hErrz, hC5z]
    exact (((hReg_err.add ((hFr_reg.sub contDiffOn_const).sub
      (contDiffOn_const.mul hBase_reg))).sub hQuad_reg)).congr hEq_rem
  exact ⟨hRemReg, hRemPt, hRemHold⟩

end ComparisonClosureAndMain

/-- Proposition 5.1 on local closure estimates. -/
theorem result : Prop01Statement.statement :=
  of_inputs AppB.Lemma01.result

end

end DropFormation.Manuscript.S05.Prop01

