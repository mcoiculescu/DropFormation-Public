import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import DropFormation.Manuscript.AppC.Lemma02
import DropFormation.Manuscript.AppC.Lemma06CapillaryExistence
import DropFormation.Manuscript.AppC.Lemma06DecayRate
import DropFormation.Manuscript.AppC.Lemma06DecayRegularity
import DropFormation.Manuscript.AppC.Lemma06DilationPair
import DropFormation.Manuscript.AppC.Lemma06MatchedStress
import DropFormation.Manuscript.AppC.Lemma06StrainEnergy
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Window weak Stokes traction, axisymmetric pressure invariance, and quarter-window decay

1. Upgrades the smooth Stokes capillary identity on `rampSlab h (Ioo a b)` to
   `EndSupportedWeakTraction` via transverse scaling and radial mollification.
2. Extracts a.e. transverse rotation invariance of the pressure from weak Stokes
   traction and velocity axisymmetry using divergence-test antiderivatives.
3. Combines `Lemma06CapillaryExistence`, `Lemma06WindowDivergence`,
   `Lemma06StrainEnergy`, `Lemma06DilationPair`, `Lemma02.result`, and
   `Lemma06DecayRate` to obtain the full quarter-window `L²` strain decay and all
   `H¹` / weak Stokes / symmetry / zero-flux hypotheses for the difference pair
   `d = ũ - u♯`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace DropFormation.Manuscript.AppC.Lemma06WindowWeak

open AppA.Lemma03AffineTransport AppA.Lemma03EndExtension AppA.Lemma03LocalMollify
open AppA.Lemma03MollifierConvergence AppA.Lemma03WeakUniqueness
open AppB.Lemma01OrthogonalAction AppB.Lemma01TensorAverage
open AppF.Lemma03Statement AppF.Lemma03WindowEnergyForm
open Lemma02DecayFromSlabs Lemma02EnergyGeometry Lemma02RadiusSlab Lemma02RampCancellation
open Lemma02Stress Lemma02TubeDecay
open Lemma06CapillaryExistence Lemma06Cutoff Lemma06DecayRate Lemma06DecayRegularity
open Lemma06DilationPair Lemma06MatchedStress Lemma06StrainEnergy Lemma06WindowDivergence
open Prop01GraphBoundary Prop01GraphChange WindowSetting
open S02.Prop01Balance (sectionPoint)

noncomputable section

theorem isOpen_rampSlab_Ioo {h : ℝ → ℝ} (hh : Continuous h) (a b : ℝ) :
    IsOpen (rampSlab h (Ioo a b)) := by
  have hT : Continuous (fun x : Cartesian => ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <| continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).norm
  have hZ : IsOpen {x : Cartesian | x 2 ∈ Ioo a b} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hR : IsOpen {x : Cartesian | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2)} :=
    isOpen_lt hT (hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  exact hZ.inter hR

theorem bounded_compact_rampSlab_Icc {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} :
    IsCompact (closure (rampSlab h (Icc a b))) ∧
      (volume : Measure Cartesian) (rampSlab h (Icc a b)) < ⊤ := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn (s := Icc a b))
    let R := max CB 0 + max |a| |b| + 1
    have hSub : rampSlab h (Icc a b) ⊆ Metric.closedBall (0 : Cartesian) R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hSq : ‖x‖ ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      have hxT : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ max CB 0 :=
        (le_of_lt hx.2).trans ((Real.le_norm_self _).trans (hCB (x 2) hx.1) |>.trans (le_max_left _ _))
      have hxA : |x 2| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith only [hx.1.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith only [hx.1.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hN1 : 0 ≤ max CB 0 := le_max_right _ _
      have hN2 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      nlinarith [sq_nonneg ‖x‖, norm_nonneg x,
        (sq_le_sq₀ (norm_nonneg _) hN1).2 hxT, (sq_le_sq₀ (abs_nonneg (x 2)) hN2).2 hxA,
        sq_abs (x 2)]
    have hComp : IsCompact (closure (rampSlab h (Icc a b))) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (Metric.isClosed_closedBall.closure_subset_iff.mpr hSub)
    have hMeas : (volume : Measure Cartesian) (rampSlab h (Icc a b)) < ⊤ :=
      lt_of_le_of_lt (measure_mono (subset_closure.trans (Metric.isClosed_closedBall.closure_subset_iff.mpr hSub)))
        measure_closedBall_lt_top
    exact ⟨hComp, hMeas⟩
  · have hEmpty : rampSlab h (Icc a b) = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      linarith only [hx.1.1, hx.1.2, hab]
    rw [hEmpty, closure_empty]
    simp

private theorem clm_comp_memLp {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {p : ENNReal} (L : E →L[ℝ] F) {f : α → E} (hf : MemLp f p μ) :
    MemLp (fun x => L (f x)) p μ :=
  (hf.norm.const_mul ‖L‖).mono (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg (f x)))] using L.le_opNorm (f x))

private theorem memLp_indicator_restrict {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ENNReal} {s : Set α}
    (hs : MeasurableSet s) {f : α → E} (hf : MemLp f p (μ.restrict s)) :
    MemLp (s.indicator f) p μ := by
  have hNorm : MemLp (s.indicator fun x => ‖f x‖) p μ :=
    ⟨(aestronglyMeasurable_indicator_iff hs).mpr hf.norm.aestronglyMeasurable, by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
      exact hf.norm.eLpNorm_lt_top⟩
  refine hNorm.mono ((aestronglyMeasurable_indicator_iff hs).mpr hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private theorem weakDerivative_congr {μ : Measure Cartesian} {Ω : Set Cartesian}
    {u₁ u₂ : Cartesian → Cartesian} {D₁ D₂ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hW : WeakDerivative μ Ω u₁ D₁)
    (hu : u₁ =ᵐ[μ.restrict Ω] u₂) (hD : D₁ =ᵐ[μ.restrict Ω] D₂) :
    WeakDerivative μ Ω u₂ D₂ := by
  intro e φ hφ hSupp hTSupp
  have h0 := hW e φ hφ hSupp hTSupp
  have hL : (∫ x in Ω, fderiv ℝ φ x e • u₁ x ∂μ) = ∫ x in Ω, fderiv ℝ φ x e • u₂ x ∂μ :=
    integral_congr_ae (hu.mono fun x hx => by dsimp only; rw [hx])
  have hR : (∫ x in Ω, φ x • D₁ x e ∂μ) = ∫ x in Ω, φ x • D₂ x e ∂μ :=
    integral_congr_ae (hD.mono fun x hx => by dsimp only; rw [hx])
  rw [← hL, ← hR]
  exact h0

private theorem memLp_stress_of_memLp {μ : Measure Cartesian}
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 μ) (hA : MemLp A 2 μ) :
    MemLp (fun x => stress 1 (p x) (A x)) 2 μ := by
  let AdjCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
  let Strain2 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    (2 : ℝ) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + AdjCLM))
  have hEq : (fun x => stress 1 (p x) (A x)) =
      fun x => -(p x • ContinuousLinearMap.id ℝ Cartesian) + Strain2 (A x) := by
    funext x
    ext v i
    simp [Strain2, AdjCLM, stress, strain, smul_add]
  rw [hEq]
  have hM1 : AEStronglyMeasurable (fun x => -(p x • ContinuousLinearMap.id ℝ Cartesian)) μ :=
    (hp.aestronglyMeasurable.smul_const (ContinuousLinearMap.id ℝ Cartesian)).neg
  have hM2 : AEStronglyMeasurable (fun x => Strain2 (A x)) μ :=
    Strain2.continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable
  refine (hp.norm.add (hA.norm.const_mul 2)).mono (hM1.add hM2) (Eventually.of_forall fun x => ?_)
  have hS1 : ‖-(p x • ContinuousLinearMap.id ℝ Cartesian)‖ ≤ ‖p x‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    calc |p x| * ‖ContinuousLinearMap.id ℝ Cartesian‖
        ≤ |p x| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = ‖p x‖ := by rw [mul_one, Real.norm_eq_abs]
  have hS2 : ‖Strain2 (A x)‖ ≤ 2 * ‖A x‖ := by
    have hAdjN : ‖AdjCLM (A x)‖ = ‖A x‖ :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).norm_map (A x)
    have hSumN : ‖A x + AdjCLM (A x)‖ ≤ 2 * ‖A x‖ :=
      (norm_add_le _ _).trans (by linarith only [hAdjN])
    have hHalfN : ‖(1 / 2 : ℝ) • (A x + AdjCLM (A x))‖ ≤ ‖A x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [hSumN]
    have hStDef : Strain2 (A x) = (2 : ℝ) • ((1 / 2 : ℝ) • (A x + AdjCLM (A x))) := rfl
    rw [hStDef, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hHalfN (by norm_num)
  calc ‖-(p x • ContinuousLinearMap.id ℝ Cartesian) + Strain2 (A x)‖
      ≤ ‖-(p x • ContinuousLinearMap.id ℝ Cartesian)‖ + ‖Strain2 (A x)‖ := norm_add_le _ _
    _ ≤ ‖p x‖ + 2 * ‖A x‖ := add_le_add hS1 hS2
    _ = ‖‖p x‖ + 2 * ‖A x‖‖ := (Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (by positivity))).symm

private theorem abs_frobeniusPairing_le (S W : Cartesian →L[ℝ] Cartesian) :
    |frobeniusPairing S W| ≤ 3 * ‖S‖ * ‖W‖ := by
  calc
    |frobeniusPairing S W| = |∑ i : Fin 3, ⟪S (EuclideanSpace.single i 1), W (EuclideanSpace.single i 1)⟫_ℝ| := rfl
    _ ≤ ∑ i : Fin 3, |⟪S (EuclideanSpace.single i 1), W (EuclideanSpace.single i 1)⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖S‖ * ‖W‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hNormE : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by simp
        calc
          |⟪S (EuclideanSpace.single i 1), W (EuclideanSpace.single i 1)⟫_ℝ|
            ≤ ‖S (EuclideanSpace.single i 1)‖ * ‖W (EuclideanSpace.single i 1)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖S‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖) *
                (‖W‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖) :=
              mul_le_mul (S.le_opNorm _) (W.le_opNorm _) (norm_nonneg _) (by positivity)
          _ = ‖S‖ * ‖W‖ := by rw [hNormE, mul_one, mul_one]
    _ = 3 * ‖S‖ * ‖W‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem integrable_frobeniusPairing {μ : Measure Cartesian}
    {S W : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hS : MemLp S 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (W x)) μ := by
  have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (S x) (W x)) μ := by
    have hEqSum : (fun x => frobeniusPairing (S x) (W x)) =
        ∑ i : Fin 3, fun x => ⟪S x (EuclideanSpace.single i 1), W x (EuclideanSpace.single i 1)⟫_ℝ := by
      funext x
      rfl
    rw [hEqSum]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
        (hW.aestronglyMeasurable.apply_continuousLinearMap _)
  have hDom : Integrable (fun x => 3 * (‖S x‖ * ‖W x‖)) μ :=
    (hS.norm.integrable_mul hW.norm).const_mul 3
  refine hDom.mono' hMeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_frobeniusPairing_le (S x) (W x)).trans_eq (mul_assoc _ _ _)

private theorem tendsto_integral_frobeniusPairing_of_tendsto_L2 {μ : Measure Cartesian}
    {S : Cartesian → Cartesian →L[ℝ] Cartesian} (hS : MemLp S 2 μ)
    {W : Cartesian → Cartesian →L[ℝ] Cartesian}
    {W_n : ℕ → Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWn : ∀ n, MemLp (W_n n) 2 μ) (hW : MemLp W 2 μ)
    (hLim : Tendsto (fun n => eLpNorm (fun x => W_n n x - W x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, frobeniusPairing (S x) (W_n n x) ∂μ) atTop
      (𝓝 (∫ x, frobeniusPairing (S x) (W x) ∂μ)) := by
  have hIntW : Integrable (fun x => frobeniusPairing (S x) (W x)) μ :=
    integrable_frobeniusPairing hS hW
  have hIntWn (n : ℕ) : Integrable (fun x => frobeniusPairing (S x) (W_n n x)) μ :=
    integrable_frobeniusPairing hS (hWn n)
  let CS : ℝ := (∫ x, ‖S x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
  have hCS0 : 0 ≤ CS := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  have hSn2 : MemLp (fun x => ‖S x‖) (ENNReal.ofReal 2) μ := by simpa using hS.norm
  have hDiffBound (n : ℕ) :
      dist (∫ x, frobeniusPairing (S x) (W_n n x) ∂μ) (∫ x, frobeniusPairing (S x) (W x) ∂μ) ≤
        3 * CS * (∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
    rw [Real.dist_eq, ← integral_sub (hIntWn n) hIntW]
    have hPairSub : (fun x => frobeniusPairing (S x) (W_n n x) - frobeniusPairing (S x) (W x)) =
        fun x => frobeniusPairing (S x) (W_n n x - W x) := by
      funext x
      simp only [frobeniusPairing, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
    rw [hPairSub]
    have hWn2 : MemLp (fun x => ‖W_n n x - W x‖) (ENNReal.ofReal 2) μ := by
      simpa using ((hWn n).sub hW).norm
    have hProdInt : Integrable (fun x => 3 * (‖S x‖ * ‖W_n n x - W x‖)) μ :=
      ((hS.norm).integrable_mul (((hWn n).sub hW).norm)).const_mul 3
    calc
      |∫ x, frobeniusPairing (S x) (W_n n x - W x) ∂μ|
        ≤ ∫ x, |frobeniusPairing (S x) (W_n n x - W x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, 3 * (‖S x‖ * ‖W_n n x - W x‖) ∂μ :=
          integral_mono_ae ((integrable_frobeniusPairing hS ((hWn n).sub hW)).abs) hProdInt
            (Eventually.of_forall fun x =>
              (abs_frobeniusPairing_le (S x) (W_n n x - W x)).trans_eq (mul_assoc _ _ _))
      _ = 3 * ∫ x, ‖S x‖ * ‖W_n n x - W x‖ ∂μ := integral_const_mul _ _
      _ ≤ 3 * (CS * (∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact integral_mul_le_Lp_mul_Lq_of_nonneg (by constructor <;> norm_num)
            (Eventually.of_forall fun x => norm_nonneg (S x))
            (Eventually.of_forall fun x => norm_nonneg (W_n n x - W x))
            hSn2 hWn2
      _ = 3 * CS * (∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by ring
  have hELpEq (n : ℕ) :
      (∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
        (eLpNorm (fun x => W_n n x - W x) 2 μ).toReal := by
    have hDiffMem : MemLp (fun x => W_n n x - W x) 2 μ := (hWn n).sub hW
    have hSqInt : Integrable (fun x => ‖W_n n x - W x‖ ^ (2 : ℝ)) μ :=
      ((hDiffMem.norm).integrable_mul hDiffMem.norm).congr (Eventually.of_forall fun x => by simp [sq])
    have hL : eLpNorm (fun x => W_n n x - W x) 2 μ =
        ENNReal.ofReal ((∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have hLin : (∫⁻ x, ‖W_n n x - W x‖ₑ ^ ((2 : ENNReal).toReal) ∂μ) =
          ENNReal.ofReal (∫ x, ‖W_n n x - W x‖ ^ (2 : ℝ) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hSqInt
          (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      rw [hLin, show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (by norm_num)]
    rw [hL, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)]
  have hToRealLim : Tendsto (fun n => 3 * CS * (eLpNorm (fun x => W_n n x - W x) 2 μ).toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (eLpNorm (fun x => W_n n x - W x) 2 μ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLim
    simpa using tendsto_const_nhds.mul h0
  rw [Metric.tendsto_atTop] at hToRealLim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hToRealLim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hPos := (hDiffBound n).trans_eq (congrArg (3 * CS * ·) (hELpEq n))
  have hSmall : 3 * CS * (eLpNorm (fun x => W_n n x - W x) 2 μ).toReal < ε := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at this
    exact this
  exact hPos.trans_lt hSmall

private def transverseScaleFun (l : ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![l * x 0, l * x 1, x 2]

private def transverseScale (l : ℝ) (hl : l ≠ 0) : Cartesian ≃L[ℝ] Cartesian where
  toFun := transverseScaleFun l
  invFun := transverseScaleFun l⁻¹
  left_inv x := by
    ext i
    fin_cases i <;> simp [transverseScaleFun, ← mul_assoc, inv_mul_cancel₀ hl]
  right_inv x := by
    ext i
    fin_cases i <;> simp [transverseScaleFun, ← mul_assoc, mul_inv_cancel₀ hl]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [transverseScaleFun, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [transverseScaleFun, PiLp.smul_apply, smul_eq_mul] <;> ring
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

private theorem transverseScale_apply (l : ℝ) (hl : l ≠ 0) (x : Cartesian) :
    transverseScale l hl x = WithLp.toLp 2 ![l * x 0, l * x 1, x 2] := rfl

private theorem transverseScale_mem_rampSlab {l : ℝ} (hl : 0 < l) {h : ℝ → ℝ} {a b : ℝ}
    {x : Cartesian} :
    transverseScale l hl.ne' x ∈ rampSlab h (Ioo a b) ↔
      x ∈ rampSlab (fun z => h z / l) (Ioo a b) := by
  have hTrans : (WithLp.toLp 2 ![(transverseScale l hl.ne' x) 0, (transverseScale l hl.ne' x) 1] : Transverse) =
      l • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
    rw [transverseScale_apply]
    ext i
    fin_cases i <;> simp
  have hZ : (transverseScale l hl.ne' x) 2 = x 2 := rfl
  change ((transverseScale l hl.ne' x) 2 ∈ Ioo a b ∧
      ‖(WithLp.toLp 2 ![(transverseScale l hl.ne' x) 0, (transverseScale l hl.ne' x) 1] : Transverse)‖ <
        h ((transverseScale l hl.ne' x) 2)) ↔
    (x 2 ∈ Ioo a b ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2) / l)
  rw [hZ, hTrans, norm_smul, Real.norm_of_nonneg hl.le, lt_div_iff₀ hl, mul_comm _ l]

private theorem transverseScale_mem_self {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {h : ℝ → ℝ} {a b : ℝ} {x : Cartesian} (hx : x ∈ rampSlab h (Ioo a b)) :
    transverseScale l hl0.ne' x ∈ rampSlab h (Ioo a b) := by
  rw [transverseScale_mem_rampSlab hl0]
  refine ⟨hx.1, hx.2.trans_le ?_⟩
  have hPos : 0 < h (x 2) := (norm_nonneg _).trans_lt hx.2
  exact le_div_iff₀ hl0 |>.mpr (mul_le_of_le_one_right hPos.le hl1.le)

private theorem opNorm_transverseScale_le {l : ℝ} (hl : l ≠ 0) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ‖(transverseScale l hl : Cartesian →L[ℝ] Cartesian)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [ContinuousLinearEquiv.coe_coe, transverseScale, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  have h0 : (l * x 0) ^ 2 ≤ x 0 ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hl2
  have h1 : (l * x 1) ^ 2 ≤ x 1 ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hl2
  change (l * x 0) ^ 2 + (l * x 1) ^ 2 + (x 2) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
  linarith only [h0, h1]

private theorem opNorm_transverseScale_sub_id_le {l : ℝ} (hl : l ≠ 0) :
    ‖(transverseScale l hl : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      |l - 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  have hNorm : ‖(transverseScale l hl : Cartesian →L[ℝ] Cartesian) x - x‖ ^ 2 =
      ((l - 1) * x 0) ^ 2 + ((l - 1) * x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0 : ((transverseScale l hl : Cartesian →L[ℝ] Cartesian) x - x) 0 = (l - 1) * x 0 := by
      simp [transverseScale_apply]; ring
    have h1 : ((transverseScale l hl : Cartesian →L[ℝ] Cartesian) x - x) 1 = (l - 1) * x 1 := by
      simp [transverseScale_apply]; ring
    have h2 : ((transverseScale l hl : Cartesian →L[ℝ] Cartesian) x - x) 2 = 0 := by
      simp [transverseScale_apply]
    rw [h0, h1, h2]
    ring
  rw [sub_apply, ContinuousLinearMap.id_apply, hNorm, mul_pow (|l - 1|) ‖x‖ 2, sq_abs]
  have hX : (x 0) ^ 2 + (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [sq_nonneg (x 2)]
  calc
    ((l - 1) * x 0) ^ 2 + ((l - 1) * x 1) ^ 2 = (l - 1) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
    _ ≤ (l - 1) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hX (sq_nonneg _)

private theorem measurePreserving_transverseScale {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (transverseScale l hl.ne') (ENNReal.ofReal (l ^ 2) • volume) volume := by
  have hScale : MeasurePreserving (fun y : Transverse => l • y)
      (ENNReal.ofReal (l ^ 2) • volume) volume := by
    refine ⟨(continuous_const_smul l).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_const_smul l).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hPre : (fun y : Transverse => l • y) ⁻¹' s = l⁻¹ • s := by
      ext y
      simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hl.ne'), inv_inv]
    rw [hPre, Measure.addHaar_smul volume l⁻¹ s]
    have hFin : Module.finrank ℝ Transverse = 2 := by simp [Transverse]
    have hAbs : |(l⁻¹) ^ Module.finrank ℝ Transverse| = (l ^ 2)⁻¹ := by
      rw [hFin, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hl 2))]
    rw [hAbs, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hl.le 2), mul_inv_cancel₀ (pow_ne_zero 2 hl.ne'),
      ENNReal.ofReal_one, one_mul]
  have hProd : MeasurePreserving (Prod.map (fun y : Transverse => l • y) id)
      (ENNReal.ofReal (l ^ 2) • ((volume : Measure Transverse).prod (volume : Measure ℝ)))
      ((volume : Measure Transverse).prod (volume : Measure ℝ)) := by
    rw [← Measure.prod_smul_left (μ := (volume : Measure Transverse)) (ν := (volume : Measure ℝ))]
    exact hScale.prod (MeasurePreserving.id volume)
  let Split := cartesianSplit 2
  have hSplit : MeasurePreserving Split volume (volume.prod volume) := measurePreserving_cartesianSplit 2
  have hSplitSmul : MeasurePreserving Split (ENNReal.ofReal (l ^ 2) • volume)
      (ENNReal.ofReal (l ^ 2) • (volume.prod volume)) :=
    ⟨hSplit.measurable, by rw [Measure.map_smul, hSplit.map_eq]⟩
  have hSplitEq (y : Transverse) (z : ℝ) : Split.symm (y, z) = sectionPoint y z := by
    rw [cartesianSplit_symm_apply]
    ext i
    fin_cases i <;> rfl
  have hSplitApply (x : Cartesian) : Split x = (WithLp.toLp 2 ![x 0, x 1], x 2) := by
    apply Split.symm.injective
    rw [Split.symm_apply_apply, hSplitEq]
    ext i
    fin_cases i <;> rfl
  have hComp : (Split.symm ∘ Prod.map (fun y : Transverse => l • y) id ∘ Split) =
      (transverseScale l hl.ne' : Cartesian → Cartesian) := by
    funext x
    have hx : Split (transverseScale l hl.ne' x) =
        Prod.map (fun y : Transverse => l • y) id (Split x) := by
      rw [hSplitApply, hSplitApply, transverseScale_apply]
      apply Prod.ext
      · ext i; fin_cases i <;> simp
      · rfl
    calc
      Split.symm (Prod.map (fun y : Transverse => l • y) id (Split x))
        = Split.symm (Split (transverseScale l hl.ne' x)) := congrArg Split.symm hx.symm
      _ = transverseScale l hl.ne' x := Split.symm_apply_apply _
  rw [← hComp]
  exact (MeasurePreserving.symm Split.toHomeomorph.toMeasurableEquiv hSplit).comp (hProd.comp hSplitSmul)

private theorem memLp_of_smul_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {c : ENNReal} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) {p : ENNReal} {f : α → E}
    (hf : MemLp f p (c • μ)) : MemLp f p μ := by
  have hEq : μ = c⁻¹ • (c • μ) := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hcTop, one_smul]
  rw [hEq]
  exact hf.smul_measure (ENNReal.inv_ne_top.mpr hc0)

private theorem weakDerivative_smul_measure {c : ENNReal} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    {Ω : Set Cartesian} {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hW : WeakDerivative (c • volume) Ω u D) :
    WeakDerivative volume Ω u D := by
  intro φ hφ hSupp hTSupp e
  have hEq := hW φ hφ hSupp hTSupp e
  simp only [Measure.restrict_smul, integral_smul_measure, ← smul_neg] at hEq
  have hToReal : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc0, hcTop⟩
  exact smul_right_injective Cartesian hToReal hEq

private theorem measurePreserving_affineChart_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure E} {ν : Measure G} (B : E ≃L[ℝ] G)
    (hMP : MeasurePreserving B μ ν) :
    MeasurePreserving (affineChart B 0) μ ν := by
  refine ⟨(affineChart B 0).continuous.measurable, ?_⟩
  have hEq : (affineChart B 0 : E → G) = B := funext fun x => add_zero (B x)
  rw [hEq, hMP.map_eq]

private theorem l2_transverseScale_tendsto {l : ℕ → ℝ} (hlBounds : ∀ n : ℕ, l n ∈ Ioo (1 / 2) 1)
    (hlNe : ∀ n : ℕ, l n ≠ 0) (hlLim : Tendsto l atTop (𝓝 1))
    {B₀ : Cartesian → Cartesian →L[ℝ] Cartesian} (hB₀L2 : MemLp B₀ 2 volume) :
    Tendsto (fun n : ℕ =>
      eLpNorm (fun x => B₀ (transverseScale (l n) (hlNe n) x) - B₀ x) 2 volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε4 : ε / 4 ≠ 0 := by
    intro h0
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact hε.ne' h
    · exact (by norm_num : (4 : ENNReal) ≠ ⊤) h
  obtain ⟨g, hgSupp, hgApprox, hgCont, hgL2⟩ := hB₀L2.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ENNReal) ≠ ⊤) hε4
  obtain ⟨Rg, hRgPos, hRgSub⟩ : ∃ R > (0 : ℝ), tsupport g ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hgSupp.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let KBall := Metric.closedBall (0 : Cartesian) (2 * Rg)
  have hKTend : Tendsto (fun n : ℕ =>
      eLpNorm (fun x => g (transverseScale (l n) (hlNe n) x) - g x) 2 volume)
      atTop (𝓝 0) := by
    have hSup : ∃ C ≥ (0 : ℝ), ∀ x, ‖g x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hgSupp.isCompact.exists_bound_of_continuousOn hgCont.continuousOn
      exact ⟨max C 0, le_max_right _ _, fun x => by
        by_cases hx : x ∈ tsupport g
        · exact (hC x hx).trans (le_max_left _ _)
        · simp [image_eq_zero_of_notMem_tsupport hx]⟩
    obtain ⟨Cg, hCg0, hCg⟩ := hSup
    have hSqLim : Tendsto (fun n : ℕ =>
        ∫ x, ‖g (transverseScale (l n) (hlNe n) x) - g x‖ ^ (2 : ℝ) ∂volume)
        atTop (𝓝 0) := by
      suffices hLim0 : Tendsto (fun n : ℕ =>
          ∫ x, ‖g (transverseScale (l n) (hlNe n) x) - g x‖ ^ (2 : ℝ) ∂volume)
          atTop (𝓝 (∫ _ : Cartesian, (0 : ℝ) ∂volume)) by
        simpa only [integral_zero] using hLim0
      refine tendsto_integral_of_dominated_convergence (μ := volume)
        (F := fun n x => ‖g (transverseScale (l n) (hlNe n) x) - g x‖ ^ (2 : ℝ))
        (f := fun _ => (0 : ℝ))
        (fun x => KBall.indicator (fun _ => (2 * Cg) ^ (2 : ℝ)) x)
        (fun n => ?_) ?_ ?_ ?_
      · exact (((hgCont.comp (transverseScale (l n) (hlNe n)).continuous).sub
            hgCont).aestronglyMeasurable.norm.pow 2).congr
          (Eventually.of_forall fun x => (Real.rpow_two _).symm)
      · exact integrableOn_const (hs := measure_closedBall_lt_top.ne) |>.integrable_indicator measurableSet_closedBall
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hxK : x ∈ KBall
        · rw [indicator_of_mem hxK, Real.rpow_two, Real.rpow_two]
          have hN : ‖g (transverseScale (l n) (hlNe n) x) - g x‖ ≤ 2 * Cg :=
            (norm_sub_le _ _).trans (by linarith only [hCg (transverseScale (l n) (hlNe n) x), hCg x])
          exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hN
        · rw [indicator_of_notMem hxK]
          have hOut : 2 * Rg < ‖x‖ := by simpa [KBall, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
          have hScaled : Rg < ‖transverseScale (l n) (hlNe n) x‖ := by
            have hlHalf : (1 / 2 : ℝ) ≤ l n := (hlBounds n).1.le
            have hNormSq : (1 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 ≤
                ‖transverseScale (l n) (hlNe n) x‖ ^ 2 := by
              simp only [transverseScale_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
              have h0 : (1 / 2 : ℝ) ^ 2 * x 0 ^ 2 ≤ (l n * x 0) ^ 2 := by
                rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
              have h1 : (1 / 2 : ℝ) ^ 2 * x 1 ^ 2 ≤ (l n * x 1) ^ 2 := by
                rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
              have h2 : (1 / 2 : ℝ) ^ 2 * x 2 ^ 2 ≤ x 2 ^ 2 := by nlinarith [sq_nonneg (x 2)]
              change (1 / 2 : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
                (l n * x 0) ^ 2 + (l n * x 1) ^ 2 + x 2 ^ 2
              linarith only [h0, h1, h2]
            have hHalfLe : (1 / 2 : ℝ) * ‖x‖ ≤ ‖transverseScale (l n) (hlNe n) x‖ := by
              rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow]
              exact hNormSq
            linarith only [hOut, hHalfLe]
          have h1 : g (transverseScale (l n) (hlNe n) x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hMem => by
              have := hRgSub hMem
              simp only [Metric.mem_closedBall, dist_zero_right] at this
              linarith only [this, hScaled]
          have h2 : g x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hMem => by
              have := hRgSub hMem
              simp only [Metric.mem_closedBall, dist_zero_right] at this
              linarith only [this, hOut, hRgPos]
          simp [h1, h2]
      · refine Eventually.of_forall fun x => ?_
        have hTlim : Tendsto (fun n : ℕ => transverseScale (l n) (hlNe n) x) atTop (𝓝 x) := by
          have hCont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s * x 0, s * x 1, x 2] : Cartesian)) :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
              fin_cases i
              · exact continuous_id.mul continuous_const
              · exact continuous_id.mul continuous_const
              · exact continuous_const
          have hAt1 : (WithLp.toLp 2 ![(1 : ℝ) * x 0, (1 : ℝ) * x 1, x 2] : Cartesian) = x := by
            ext i; fin_cases i <;> simp
          have hLimX := hCont.continuousAt.tendsto.comp hlLim
          rw [hAt1] at hLimX
          refine hLimX.congr fun n => ?_
          ext i; fin_cases i <;> rfl
        have hGlim := (hgCont.continuousAt.tendsto.comp hTlim).sub_const (g x)
        simpa only [Function.comp_def, sub_self, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using
          (hGlim.norm.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2)))
    have hELim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ((∫ x, ‖g (transverseScale (l n) (hlNe n) x) - g x‖ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0),
          ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hSqLim.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))))
    refine hELim.congr (fun n => ?_)
    let Tn := transverseScale (l n) (hlNe n)
    have hGnL2 : MemLp (fun x => g (Tn x) - g x) 2 volume := by
      have hMP := measurePreserving_transverseScale (by linarith only [(hlBounds n).1] : 0 < l n)
      have h1 : MemLp (g ∘ Tn) 2 (ENNReal.ofReal ((l n) ^ 2) • volume) :=
        hgL2.comp_measurePreserving hMP
      have h1' : MemLp (fun x => g (Tn x)) 2 volume :=
        memLp_of_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos (by linarith only [(hlBounds n).1]) 2)).ne'
          ENNReal.ofReal_ne_top h1
      exact h1'.sub hgL2
    have hSqInt : Integrable (fun x => ‖g (Tn x) - g x‖ ^ (2 : ℝ)) volume :=
      (hGnL2.norm.integrable_mul hGnL2.norm).congr (Eventually.of_forall fun x => by
        change ‖g (Tn x) - g x‖ * ‖g (Tn x) - g x‖ = ‖g (Tn x) - g x‖ ^ (2 : ℝ)
        rw [← sq, Real.rpow_two])
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have hLin : (∫⁻ x, ‖g (Tn x) - g x‖ₑ ^ ((2 : ENNReal).toReal) ∂volume) =
        ENNReal.ofReal (∫ x, ‖g (Tn x) - g x‖ ^ (2 : ℝ) ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hSqInt (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hLin, show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)]
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hKTend) (ε / 4) (pos_iff_ne_zero.mpr hε4)
  refine ⟨N, fun n hn => ?_⟩
  have hlPos : 0 < l n := by linarith only [(hlBounds n).1]
  let T := transverseScale (l n) (hlNe n)
  have hMP := measurePreserving_transverseScale hlPos
  have hScaledSub : eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume ≤ 2 * eLpNorm (B₀ - g) 2 volume := by
    have hEq1 := eLpNorm_comp_measurePreserving (hB₀L2.aestronglyMeasurable.sub hgL2.aestronglyMeasurable) hMP (p := 2)
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hlPos 2)).ne'] at hEq1
    have hPow : (ENNReal.ofReal (l n ^ 2)) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (l n) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hlPos.le 2) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
        ← Real.rpow_natCast, ← Real.rpow_mul hlPos.le]
      norm_num
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, hPow] at hEq1
    have hInv : (ENNReal.ofReal (l n))⁻¹ ≤ 2 := by
      rw [← ENNReal.ofReal_inv_of_pos hlPos]
      exact ENNReal.ofReal_le_of_le_toReal (by
        simp only [ENNReal.toReal_ofNat]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [(hlBounds n).1]))
    have hM : eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume =
        (ENNReal.ofReal (l n))⁻¹ * eLpNorm (B₀ - g) 2 volume := by
      calc
        eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume
          = (ENNReal.ofReal (l n))⁻¹ * (ENNReal.ofReal (l n) * eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlPos).ne' ENNReal.ofReal_ne_top, one_mul]
        _ = (ENNReal.ofReal (l n))⁻¹ * eLpNorm (B₀ - g) 2 volume := by rw [← hEq1]; rfl
    rw [hM]
    exact mul_le_mul_of_nonneg_right hInv bot_le
  let d1 : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => B₀ (T x) - g (T x)
  let d2 : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => g (T x) - g x
  let d3 : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => g x - B₀ x
  have hB₀SubG : MemLp (B₀ - g) 2 volume := hB₀L2.sub hgL2
  have hComp1 : MemLp ((B₀ - g) ∘ ⇑T) 2 volume := by
    have h0 := hB₀SubG.comp_measurePreserving hMP
    exact memLp_of_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hlPos 2)).ne' ENNReal.ofReal_ne_top h0
  have hSubT_L2 : MemLp d1 2 volume := hComp1
  have hComp2 : MemLp (g ∘ ⇑T) 2 volume := by
    have h0 := hgL2.comp_measurePreserving hMP
    exact memLp_of_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hlPos 2)).ne' ENNReal.ofReal_ne_top h0
  have hGT_L2 : MemLp (fun x => g (T x)) 2 volume := hComp2
  have hd2_L2 : MemLp d2 2 volume := hGT_L2.sub hgL2
  have hd3_L2 : MemLp d3 2 volume := hgL2.sub hB₀L2
  have hTri1 := eLpNorm_add_le hSubT_L2.aestronglyMeasurable
    (hd2_L2.aestronglyMeasurable.add hd3_L2.aestronglyMeasurable) (by norm_num : (1 : ENNReal) ≤ 2)
  have hTri2 := eLpNorm_add_le hd2_L2.aestronglyMeasurable
    hd3_L2.aestronglyMeasurable (by norm_num : (1 : ENNReal) ≤ 2)
  have hEqSum : (fun x => B₀ (T x) - B₀ x) = d1 + (d2 + d3) := by
    funext x; simp only [Pi.add_apply, d1, d2, d3]; abel
  have hRev : eLpNorm d3 2 volume = eLpNorm (B₀ - g) 2 volume := by
    have hEq : d3 = -(B₀ - g) := funext fun x => (neg_sub (B₀ x) (g x)).symm
    rw [hEq, eLpNorm_neg]
  have hEpsEq : (2 : ℝ≥0∞) * (ε / 4) + (ε / 4 + ε / 4) = ε := by
    have hTwoMul : (2 : ℝ≥0∞) * (ε / 4) + (ε / 4 + ε / 4) = (4 : ℝ≥0∞) * (ε / 4) := by
      rw [← two_mul (ε / 4), ← add_mul]; norm_num
    rw [hTwoMul, div_eq_mul_inv, mul_comm ε, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hD1Le : eLpNorm d1 2 volume ≤ 2 * (ε / 4) := by
    change eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume ≤ 2 * (ε / 4)
    exact hScaledSub.trans (mul_le_mul_of_nonneg_left hgApprox (by norm_num))
  have hD2Le : eLpNorm d2 2 volume ≤ ε / 4 := hN n hn
  have hD3Le : eLpNorm d3 2 volume ≤ ε / 4 := hRev.le.trans hgApprox
  have hNormEq : eLpNorm (fun x => B₀ (T x) - B₀ x) 2 volume = eLpNorm (d1 + (d2 + d3)) 2 volume := by
    rw [hEqSum]
  calc
    eLpNorm (fun x => B₀ (T x) - B₀ x) 2 volume
      = eLpNorm (d1 + (d2 + d3)) 2 volume := hNormEq
    _ ≤ eLpNorm d1 2 volume + eLpNorm (d2 + d3) 2 volume := hTri1
    _ ≤ eLpNorm d1 2 volume + (eLpNorm d2 2 volume + eLpNorm d3 2 volume) :=
        add_le_add le_rfl hTri2
    _ ≤ 2 * (ε / 4) + (ε / 4 + ε / 4) :=
        add_le_add hD1Le (add_le_add hD2Le hD3Le)
    _ = ε := hEpsEq

/-- Upgrades the smooth capillary Stokes identity to `EndSupportedWeakTraction`
on `rampSlab h (Ioo a b)` by transverse scaling and radial mollification. -/
theorem endSupportedWeakTraction_of_smooth_zero
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z) {a b : ℝ} (hab : a < b)
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hpL2 : MemLp p 2 (volume.restrict (rampSlab h (Ioo a b))))
    (hAL2 : MemLp A 2 (volume.restrict (rampSlab h (Ioo a b))))
    (hSmooth : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
      (∫ x in rampSlab h (Ioo a b), frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) = 0) :
    EndSupportedWeakTraction (rampSlab h (Ioo a b)) a b p A := by
  let U := rampSlab h (Ioo a b)
  have hUOpen : IsOpen U := isOpen_rampSlab_Ioo hh.continuous a b
  have hUMeas : MeasurableSet U := hUOpen.measurableSet
  have hStL2 : MemLp (fun x => stress 1 (p x) (A x)) 2 (volume.restrict U) :=
    memLp_stress_of_memLp hpL2 hAL2
  intro φ B hDeriv hφL2 hBL2 hSupp
  obtain ⟨K, hK, hKSub, hZero⟩ := hSupp
  by_cases hKEmpty : K = ∅
  · have hBZero : ∀ x, B x = 0 := fun x => (hZero x (by simp [hKEmpty])).2
    simp [hBZero, frobeniusPairing]
  have hKNe : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKEmpty
  let a₀ := sInf K
  let b₀ := sSup K
  have ha₀Mem : a₀ ∈ K := hK.isClosed.csInf_mem hKNe (hK.bddBelow)
  have hb₀Mem : b₀ ∈ K := hK.isClosed.csSup_mem hKNe (hK.bddAbove)
  have ha₀ : a < a₀ := (hKSub ha₀Mem).1
  have hb₀ : b₀ < b := (hKSub hb₀Mem).2
  have hKSubIcc (z : ℝ) (hz : z ∈ K) : z ∈ Icc a₀ b₀ :=
    ⟨csInf_le hK.bddBelow hz, le_csSup hK.bddAbove hz⟩
  let margin : ℝ := (1 / 4 : ℝ) * min (a₀ - a) (b - b₀)
  have hMargin : 0 < margin := by
    dsimp only [margin]
    exact mul_pos (by norm_num) (lt_min (sub_pos.mpr ha₀) (sub_pos.mpr hb₀))
  let K₂ : Set ℝ := Icc (a₀ - margin) (b₀ + margin)
  have hK₂ : IsCompact K₂ := isCompact_Icc
  have hK₂Sub : K₂ ⊆ Ioo a b := fun z hz => by
    have hm1 : margin ≤ (1 / 4 : ℝ) * (a₀ - a) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hm2 : margin ≤ (1 / 4 : ℝ) * (b - b₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    exact ⟨by linarith only [hz.1, hm1, ha₀], by linarith only [hz.2, hm2, hb₀]⟩
  obtain ⟨hMin, hMinPos, hMinLe⟩ : ∃ m > (0 : ℝ), ∀ z ∈ Icc a b, m ≤ h z := by
    obtain ⟨z₀, _, hMinVal⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hab.le) hh.continuous.continuousOn
    exact ⟨h z₀, hPos z₀, fun z hz => hMinVal hz⟩
  have hUnifH : UniformContinuousOn h (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUnifH
  let l (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 4)
  have hlBounds (n : ℕ) : l n ∈ Ioo (1 / 2 : ℝ) 1 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hQ : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hPosQ : 0 < 1 / ((n : ℝ) + 4) := by positivity
    exact ⟨by dsimp only [l]; linarith only [hQ], by dsimp only [l]; linarith only [hPosQ]⟩
  have hMemPull (n : ℕ) :
      MemLp (affinePullbackDerivative (transverseScale (l n) (by linarith only [(hlBounds n).1])) 0 B)
        2 (volume.restrict (rampSlab (fun z => h z / l n) (Ioo a b))) := by
    let lₙ := l n
    have hlPos : 0 < lₙ := by linarith only [(hlBounds n).1]
    let T := transverseScale lₙ hlPos.ne'
    let V := rampSlab (fun z => h z / lₙ) (Ioo a b)
    have hVPre : (affineChart T 0 : Cartesian → Cartesian) ⁻¹' U = V := by
      ext x
      change T x + 0 ∈ U ↔ x ∈ V
      rw [add_zero]
      exact transverseScale_mem_rampSlab hlPos
    have hMP := measurePreserving_affineChart_zero T (measurePreserving_transverseScale hlPos)
    have h0 := memLp_affinePullback T 0 hMP hUMeas hBL2
    rw [Measure.restrict_smul, hVPre] at h0
    have hBComp : MemLp (B ∘ ⇑(affineChart T 0)) 2 (volume.restrict V) :=
      memLp_of_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hlPos 2)).ne' ENNReal.ofReal_ne_top h0
    let compT : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian |>.flip (T : Cartesian →L[ℝ] Cartesian)
    exact (clm_comp_memLp compT hBComp).ae_eq (Eventually.of_forall fun x => by
      ext v
      dsimp only [affinePullbackDerivative, compT, T, lₙ]
      simp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply])
  have hlHalfEq (n : ℕ) :
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x))
        (affinePullbackDerivative (transverseScale (l n) (by linarith only [(hlBounds n).1])) 0 B x)) = 0 := by
    let lₙ := l n
    have hlPos : 0 < lₙ := by linarith only [(hlBounds n).1]
    have hlLt : lₙ < 1 := (hlBounds n).2
    let T := transverseScale lₙ hlPos.ne'
    let V := rampSlab (fun z => h z / lₙ) (Ioo a b)
    have hVOpen : IsOpen V := isOpen_rampSlab_Ioo (hh.continuous.div_const lₙ) a b
    have hVPre : (T : Cartesian → Cartesian) ⁻¹' U = V := by
      ext x; exact transverseScale_mem_rampSlab hlPos
    have hVPre0 : (affineChart T 0 : Cartesian → Cartesian) ⁻¹' U = V := by
      ext x
      change T x + 0 ∈ U ↔ x ∈ V
      rw [add_zero]
      exact transverseScale_mem_rampSlab hlPos
    have hMP := measurePreserving_transverseScale hlPos
    have hMP0 := measurePreserving_affineChart_zero T hMP
    have hcPos : 0 < lₙ ^ 2 := pow_pos hlPos 2
    have hWD_smul : WeakDerivative (ENNReal.ofReal (lₙ ^ 2) • volume) V
        (φ ∘ T) (affinePullbackDerivative T 0 B) := by
      have h0 := weakDerivative_affinePullback (μ := ENNReal.ofReal (lₙ ^ 2) • volume) (ν := volume)
        (Ω := U) T 0 hMP0 hUMeas hDeriv
      have hEqU : (φ ∘ ⇑(affineChart T 0)) = φ ∘ T := funext fun x => by simp [affineChart]
      rw [hVPre0, hEqU] at h0
      exact h0
    have hWD_V : WeakDerivative volume V (φ ∘ T) (affinePullbackDerivative T 0 B) :=
      weakDerivative_smul_measure (ENNReal.ofReal_pos.mpr hcPos).ne' ENNReal.ofReal_ne_top hWD_smul
    have hφV : MemLp (φ ∘ T) 2 (volume.restrict V) := by
      have h0 := memLp_affinePullback T 0 hMP0 hUMeas hφL2
      rw [Measure.restrict_smul, hVPre0] at h0
      have h1 := memLp_of_smul_measure (ENNReal.ofReal_pos.mpr hcPos).ne' ENNReal.ofReal_ne_top h0
      exact h1.ae_eq (Eventually.of_forall fun x => by simp [affineChart])
    have hBV := hMemPull n
    let φExt : Cartesian → Cartesian := V.indicator (φ ∘ T)
    let BExt : Cartesian → Cartesian →L[ℝ] Cartesian := V.indicator (affinePullbackDerivative T 0 B)
    have hφExtL2 : MemLp φExt 2 volume := memLp_indicator_restrict hVOpen.measurableSet hφV
    have hBExtL2 : MemLp BExt 2 volume := memLp_indicator_restrict hVOpen.measurableSet hBV
    let gap : ℝ := (1 / lₙ - 1) * hMin
    have hGapPos : 0 < gap := mul_pos (sub_pos.mpr ((one_lt_div hlPos).mpr hlLt)) hMinPos
    obtain ⟨δ₀, hδ₀Pos, hδ₀Unif⟩ := hUnifH (gap / 2) (half_pos hGapPos)
    let δ := min (margin / 2) (min (δ₀ / 2) (gap / 4))
    have hδPos : 0 < δ := lt_min (half_pos hMargin) (lt_min (half_pos hδ₀Pos) (by positivity))
    let r (k : ℕ) : ℝ := δ / ((k : ℝ) + 2)
    have hrPos (k : ℕ) : 0 < r k := by positivity
    let χ (k : ℕ) : ContDiffBump (0 : Cartesian) :=
      ⟨r k / 2, r k, half_pos (hrPos k), half_lt_self (hrPos k)⟩
    have hIntPos (k : ℕ) : 0 < ∫ t : Cartesian, (χ k) t := by
      have hSupp : Function.support (χ k : Cartesian → ℝ) ⊆ Metric.closedBall (0 : Cartesian) (r k) :=
        fun t ht => by
          by_contra hOut
          apply ht
          exact (χ k).zero_of_le_dist (lt_of_not_ge fun h => hOut (by simpa [Metric.mem_closedBall] using h)).le
      have hIntG : Integrable (χ k : Cartesian → ℝ) volume :=
        (χ k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hSupp)
      have hPosB := Metric.measure_closedBall_pos volume (0 : Cartesian) (half_pos (hrPos k))
      have hSet : (volume.real (Metric.closedBall (0 : Cartesian) (r k / 2))) =
          ∫ t in Metric.closedBall (0 : Cartesian) (r k / 2), (χ k) t := by
        have hC : ∫ _t in Metric.closedBall (0 : Cartesian) (r k / 2), (1 : ℝ) =
            volume.real (Metric.closedBall (0 : Cartesian) (r k / 2)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [← hC]
        exact setIntegral_congr_fun measurableSet_closedBall fun t ht =>
          ((χ k).one_of_mem_closedBall ht).symm
      have hLe : ∫ t in Metric.closedBall (0 : Cartesian) (r k / 2), (χ k) t ≤ ∫ t : Cartesian, (χ k) t :=
        setIntegral_le_integral hIntG (Eventually.of_forall (χ k).nonneg')
      have hVRPos : 0 < volume.real (Metric.closedBall (0 : Cartesian) (r k / 2)) :=
        ENNReal.toReal_pos hPosB.ne' measure_closedBall_lt_top.ne
      linarith only [hVRPos, hSet, hLe]
    let K_k (k : ℕ) (t : Cartesian) : ℝ := (∫ s : Cartesian, (χ k) s)⁻¹ * (χ k) t
    have hKCont (k : ℕ) : ContDiff ℝ ∞ (K_k k) :=
      contDiff_const.mul ((χ k).contDiff (n := (⊤ : ℕ∞)))
    have hKSupp (k : ℕ) : tsupport (K_k k) ⊆ Metric.closedBall (0 : Cartesian) (r k) := by
      refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
      by_contra hOut
      apply ht
      have hChi0 : (χ k) t = 0 :=
        (χ k).zero_of_le_dist (lt_of_not_ge fun h => hOut (by simpa [Metric.mem_closedBall] using h)).le
      simp [K_k, hChi0]
    have hKHCS (k : ℕ) : HasCompactSupport (K_k k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (subset_closure.trans (hKSupp k))
    have hKNonneg (k : ℕ) (t : Cartesian) : 0 ≤ K_k k t :=
      mul_nonneg (inv_nonneg.mpr (hIntPos k).le) ((χ k).nonneg' t)
    have hKIntOne (k : ℕ) : ∫ t : Cartesian, K_k k t = 1 := by
      rw [integral_const_mul, inv_mul_cancel₀ (hIntPos k).ne']
    have hSmall : Tendsto (fun k : ℕ => Function.support (K_k k)) atTop (𝓝 (0 : Cartesian)).smallSets := by
      rw [Metric.nhds_basis_ball.smallSets.tendsto_right_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hδPos)
      refine eventually_atTop.mpr ⟨N, fun k hk t ht => ?_⟩
      have hRk : r k < ε := by
        dsimp only [r]
        have hkN : (N : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (show N + 1 ≤ k + 2 by omega)
        have hDiv : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hkN
        calc
          δ / ((k : ℝ) + 2) = δ * (1 / ((k : ℝ) + 2)) := div_eq_mul_one_div _ _
          _ ≤ δ * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hDiv hδPos.le
          _ < δ * (ε / δ) := mul_lt_mul_of_pos_left hN hδPos
          _ = ε := mul_div_cancel₀ _ hδPos.ne'
      have hDist : dist t 0 ≤ r k := by
        simpa [Metric.mem_closedBall] using (subset_closure.trans (hKSupp k)) ht
      exact hDist.trans_lt hRk
    have hEqAt (k : ℕ) :
        (∫ x in U, frobeniusPairing (stress 1 (p x) (A x)) (mollify volume (K_k k) BExt x)) = 0 := by
      let ψ := mollify volume (K_k k) φExt
      have hψ1 : ContDiff ℝ 1 ψ :=
        (contDiff_mollify volume (hKCont k) (hKHCS k) (hφExtL2.locallyIntegrable (by norm_num))).of_le
          (by simp)
      have hRLe : r k ≤ δ := by
        dsimp only [r]
        exact div_le_self hδPos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hZeroOut (x : Cartesian) (hx : x 2 ∉ K₂) : ψ x = 0 := by
        have hStep (t : Cartesian) (ht : t ∈ Function.support (K_k k)) : φExt (x - t) = 0 := by
          have hTLe : dist t 0 ≤ r k := by
            simpa [Metric.mem_closedBall] using (subset_closure.trans (hKSupp k)) ht
          have hT2 : |t 2| ≤ margin / 2 := by
            have h1 := (PiLp.norm_apply_le t 2).trans (by simpa [dist_zero_right] using hTLe.trans hRLe)
            exact h1.trans (min_le_left _ _)
          have hNotK : (T (x - t)) 2 ∉ K := by
            intro hMemK
            apply hx
            have hIcc := hKSubIcc _ hMemK
            have hEq2 : (T (x - t)) 2 = x 2 - t 2 := rfl
            rw [hEq2] at hIcc
            exact ⟨by linarith only [hIcc.1, (abs_le.mp hT2).1, hMargin],
              by linarith only [hIcc.2, (abs_le.mp hT2).2, hMargin]⟩
          exact Set.indicator_apply_eq_zero.mpr fun _ => (hZero _ hNotK).1
        dsimp only [ψ, mollify]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : x - t ∈ Function.support (K_k k)
        · have hZ := hStep (x - t) ht
          rw [sub_sub_cancel] at hZ
          rw [hZ, smul_zero]; rfl
        · rw [Function.notMem_support.mp ht, zero_smul]; rfl
      have hMatch (x : Cartesian) (hx : x ∈ U) : fderiv ℝ ψ x = mollify volume (K_k k) BExt x := by
        by_cases hxK : x 2 ∈ K₂
        · have hBallV : Metric.closedBall x (r k) ⊆ V := by
            intro y hy
            rw [Metric.mem_closedBall, dist_eq_norm] at hy
            have hyR : ‖y - x‖ ≤ δ := hy.trans hRLe
            have hyZ : |y 2 - x 2| ≤ δ := (PiLp.norm_apply_le (y - x) 2).trans hyR
            have hxIoo : x 2 ∈ Ioo a b := hK₂Sub hxK
            have hyIoo : y 2 ∈ Ioo a b := by
              have hm1 : margin ≤ (1 / 4 : ℝ) * (a₀ - a) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
              have hm2 : margin ≤ (1 / 4 : ℝ) * (b - b₀) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              have hδM : δ ≤ margin / 2 := min_le_left _ _
              exact ⟨by linarith only [hxK.1, (abs_le.mp hyZ).1, hδM, hm1, ha₀],
                by linarith only [hxK.2, (abs_le.mp hyZ).2, hδM, hm2, hb₀]⟩
            have hHDiff : |h (x 2) - h (y 2)| ≤ gap / 2 := by
              refine (hδ₀Unif (x 2) ⟨hxIoo.1.le, hxIoo.2.le⟩ (y 2) ⟨hyIoo.1.le, hyIoo.2.le⟩ ?_).le
              rw [Real.dist_eq, abs_sub_comm]
              exact hyZ.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
                (half_lt_self hδ₀Pos))
            have hYT : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ -
                ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ δ := by
              have hDiffT : ‖(WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1] : Transverse)‖ ≤ ‖y - x‖ := by
                rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
                  EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
                simp [PiLp.sub_apply]
                exact sq_nonneg _
              have hVec : (WithLp.toLp 2 ![y 0, y 1] : Transverse) - (WithLp.toLp 2 ![x 0, x 1] : Transverse) =
                  WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1] := by
                ext i; fin_cases i <;> simp
              calc
                ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ - ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
                  ≤ ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse) - (WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
                    norm_sub_norm_le _ _
                _ = ‖(WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1] : Transverse)‖ := by rw [hVec]
                _ ≤ ‖y - x‖ := hDiffT
                _ ≤ δ := hyR
            have hGapY : gap ≤ (1 / lₙ - 1) * h (y 2) :=
              mul_le_mul_of_nonneg_left (hMinLe (y 2) ⟨hyIoo.1.le, hyIoo.2.le⟩)
                (sub_pos.mpr ((one_lt_div hlPos).mpr hlLt)).le
            have hδGap : δ ≤ gap / 4 := (min_le_right _ _).trans (min_le_right _ _)
            have hYRad : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h (y 2) / lₙ := by
              have hEqDiv : h (y 2) / lₙ = h (y 2) + (1 / lₙ - 1) * h (y 2) := by ring
              rw [hEqDiv]
              linarith only [hx.2, hYT, (abs_le.mp hHDiff).2, hδGap, hGapY, hGapPos]
            exact ⟨hyIoo, hYRad⟩
          have hWD_ext : WeakDerivative volume V φExt BExt := by
            intro e η hη hηSupp hηTSupp
            have hEq := hWD_V e η hη hηSupp hηTSupp
            have hVal : EqOn (fun y => fderiv ℝ η y e • φExt y) (fun y => fderiv ℝ η y e • (φ ∘ T) y) V :=
              fun y hy => by dsimp only [φExt]; rw [Set.indicator_of_mem hy]
            have hDer : EqOn (fun y => η y • BExt y e) (fun y => η y • affinePullbackDerivative T 0 B y e) V :=
              fun y hy => by dsimp only [BExt]; rw [Set.indicator_of_mem hy]
            rw [setIntegral_congr_fun hVOpen.measurableSet hVal,
              setIntegral_congr_fun hVOpen.measurableSet hDer]
            exact hEq
          exact fderiv_mollify_eq volume (hKCont k) (hKHCS k)
            (hφExtL2.locallyIntegrable (by norm_num)) (hBExtL2.locallyIntegrable (by norm_num))
            (hKSupp k) hBallV hWD_ext
        · have hNear : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
            have hBall : Metric.ball x (margin / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hMargin)
            filter_upwards [hBall] with y hy
            have hVanish (t : Cartesian) (ht : t ∈ Function.support (K_k k)) : φExt (y - t) = 0 := by
              have hTLe : dist t 0 ≤ r k := by
                simpa [Metric.mem_closedBall] using (subset_closure.trans (hKSupp k)) ht
              have hT2 : |t 2| ≤ margin / 2 := by
                have h1 := (PiLp.norm_apply_le t 2).trans (by simpa [dist_zero_right] using hTLe.trans hRLe)
                exact h1.trans (min_le_left _ _)
              have hY2 : |y 2 - x 2| < margin / 2 :=
                (PiLp.norm_apply_le (y - x) 2).trans_lt (by simpa [dist_eq_norm] using hy)
              have hSub2 : |(y - t) 2 - x 2| < margin := by
                have h1 : (y - t) 2 - x 2 = (y 2 - x 2) - t 2 := by
                  simp only [PiLp.sub_apply]; ring
                rw [h1]
                linarith only [abs_sub (y 2 - x 2) (t 2), hY2, hT2]
              have hNotK : (T (y - t)) 2 ∉ K := by
                intro hMemK
                apply hxK
                have hIcc := hKSubIcc _ hMemK
                have hEq2 : (T (y - t)) 2 = (y - t) 2 := rfl
                rw [hEq2] at hIcc
                exact ⟨by linarith only [hIcc.1, (abs_lt.mp hSub2).2],
                  by linarith only [hIcc.2, (abs_lt.mp hSub2).1]⟩
              exact Set.indicator_apply_eq_zero.mpr fun _ => (hZero _ hNotK).1
            dsimp only [ψ, mollify]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            by_cases ht : y - t ∈ Function.support (K_k k)
            · have hZ := hVanish (y - t) ht
              rw [sub_sub_cancel] at hZ
              rw [hZ, smul_zero]; rfl
            · rw [Function.notMem_support.mp ht, zero_smul]; rfl
          have hMZero : mollify volume (K_k k) BExt x = 0 := by
            have hVanish (t : Cartesian) (ht : t ∈ Function.support (K_k k)) : BExt (x - t) = 0 := by
              have hTLe : dist t 0 ≤ r k := by
                simpa [Metric.mem_closedBall] using (subset_closure.trans (hKSupp k)) ht
              have hT2 : |t 2| ≤ margin / 2 := by
                have h1 := (PiLp.norm_apply_le t 2).trans (by simpa [dist_zero_right] using hTLe.trans hRLe)
                exact h1.trans (min_le_left _ _)
              have hNotK : (T (x - t)) 2 ∉ K := by
                intro hMemK
                apply hxK
                have hIcc := hKSubIcc _ hMemK
                have hEq2 : (T (x - t)) 2 = (x - t) 2 := rfl
                rw [hEq2] at hIcc
                have hSub2 : |(x - t) 2 - x 2| ≤ margin / 2 := by
                  have : (x - t) 2 - x 2 = -t 2 := by
                    simp only [PiLp.sub_apply]
                    ring
                  rw [this, abs_neg]
                  exact hT2
                exact ⟨by linarith only [hIcc.1, (abs_le.mp hSub2).2, hMargin],
                  by linarith only [hIcc.2, (abs_le.mp hSub2).1, hMargin]⟩
              exact Set.indicator_apply_eq_zero.mpr fun _ => by
                have hCh : (affineChart T 0) (x - t) = T (x - t) := add_zero (T (x - t))
                rw [affinePullbackDerivative, hCh, (hZero _ hNotK).2, ContinuousLinearMap.zero_comp]
            dsimp only [mollify]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            by_cases ht : x - t ∈ Function.support (K_k k)
            · have hZ := hVanish (x - t) ht
              rw [sub_sub_cancel] at hZ
              rw [hZ, smul_zero]; rfl
            · rw [Function.notMem_support.mp ht, zero_smul ℝ (BExt t)]; rfl
          have hF0 : fderiv ℝ ψ x = 0 := by
            have hEqZero : ψ =ᶠ[𝓝 x] fun _ => (0 : Cartesian) := hNear
            rw [hEqZero.fderiv_eq]
            simp
          rw [hF0, hMZero]
      have hSM := hSmooth ψ hψ1 ⟨K₂, hK₂, hK₂Sub, hZeroOut⟩
      rw [← setIntegral_congr_fun hUMeas fun x hx =>
        congrArg (frobeniusPairing (stress 1 (p x) (A x))) (hMatch x hx)]
      exact hSM
    have hMolLim := tendsto_eLpNorm_mollify_sub volume hBExtL2
      (fun k => (hKCont k).continuous) hKHCS hKNonneg hKIntOne hSmall
    have hMolLimU : Tendsto (fun k =>
        eLpNorm (fun x => mollify volume (K_k k) BExt x - affinePullbackDerivative T 0 B x) 2 (volume.restrict U))
        atTop (𝓝 0) := by
      have hLe (k : ℕ) :
          eLpNorm (fun x => mollify volume (K_k k) BExt x - affinePullbackDerivative T 0 B x) 2 (volume.restrict U) ≤
            eLpNorm (fun x => mollify volume (K_k k) BExt x - BExt x) 2 volume := by
        have hEqU : Set.EqOn (fun x => mollify volume (K_k k) BExt x - affinePullbackDerivative T 0 B x)
            (fun x => mollify volume (K_k k) BExt x - BExt x) U := fun x hx => by
          have hUV : x ∈ V := by
            rw [← hVPre]
            exact transverseScale_mem_self hlPos hlLt hx
          dsimp only [BExt]
          rw [Set.indicator_of_mem hUV]
        calc
          eLpNorm (fun x => mollify volume (K_k k) BExt x - affinePullbackDerivative T 0 B x) 2 (volume.restrict U)
            = eLpNorm (fun x => mollify volume (K_k k) BExt x - BExt x) 2 (volume.restrict U) :=
                eLpNorm_congr_ae ((ae_restrict_iff' hUMeas).mpr (Eventually.of_forall hEqU))
          _ ≤ eLpNorm (fun x => mollify volume (K_k k) BExt x - BExt x) 2 volume :=
                eLpNorm_mono_measure _ Measure.restrict_le_self
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMolLim (fun _ => bot_le) hLe
    have hMolMem (k : ℕ) : MemLp (mollify volume (K_k k) BExt) 2 (volume.restrict U) := by
      have hMCont : Continuous (mollify volume (K_k k) BExt) :=
        (contDiff_mollify volume (hKCont k) (hKHCS k) (hBExtL2.locallyIntegrable (by norm_num))).continuous
      obtain ⟨hSlabComp, hSlabFin⟩ := bounded_compact_rampSlab_Icc hh.continuous (a := a) (b := b)
      have hSubSlab : U ⊆ rampSlab h (Icc a b) := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
      have : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono hSubSlab) hSlabFin).ne
      obtain ⟨CM, hCM⟩ := hSlabComp.exists_bound_of_continuousOn hMCont.continuousOn
      exact MemLp.of_bound hMCont.aestronglyMeasurable (max CM 0)
        ((ae_restrict_iff' hUMeas).mpr (Eventually.of_forall fun x hx =>
          (hCM x (subset_closure (hSubSlab hx))).trans (le_max_left _ _)))
    have hBU : MemLp (affinePullbackDerivative T 0 B) 2 (volume.restrict U) :=
      hBV.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ U) => by
        change x ∈ V
        rw [← hVPre]
        exact transverseScale_mem_self hlPos hlLt hx) le_rfl)
    have hPairTendsto := tendsto_integral_frobeniusPairing_of_tendsto_L2 hStL2 hMolMem hBU hMolLimU
    exact tendsto_nhds_unique (hPairTendsto.congr' (Eventually.of_forall hEqAt)) tendsto_const_nhds
  let B₀ : Cartesian → Cartesian →L[ℝ] Cartesian := U.indicator B
  have hB₀L2 : MemLp B₀ 2 volume := memLp_indicator_restrict hUMeas hBL2
  have hlNeAll (n : ℕ) : l n ≠ 0 := by linarith only [(hlBounds n).1]
  have hInvLim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n => by
      simp only [Function.comp_apply, one_div]; push_cast; congr 1; ring
  have hlLim : Tendsto l atTop (𝓝 1) := by
    simpa only [l, sub_zero] using tendsto_const_nhds.sub hInvLim
  have hCompTendsto : Tendsto (fun n : ℕ =>
      eLpNorm (fun x => B₀ (transverseScale (l n) (hlNeAll n) x) - B₀ x) 2 volume)
      atTop (𝓝 0) :=
    l2_transverseScale_tendsto hlBounds hlNeAll hlLim hB₀L2
  have hDiffTendsto : Tendsto (fun n : ℕ =>
      eLpNorm (fun x => affinePullbackDerivative (transverseScale (l n) (by linarith only [(hlBounds n).1])) 0 B x - B x)
        2 (volume.restrict U)) atTop (𝓝 0) := by
    have hTail : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => B₀ (transverseScale (l n) (hlNeAll n) x) - B₀ x) 2 volume +
        ENNReal.ofReal (1 / ((n : ℝ) + 4)) * eLpNorm B 2 (volume.restrict U)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 4)) * eLpNorm B 2 (volume.restrict U))
          atTop (𝓝 0) := by
        simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
          ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hInvLim)
            (Or.inr hBL2.eLpNorm_lt_top.ne)
      simpa only [add_zero] using hCompTendsto.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail (fun _ => bot_le) fun n => ?_
    have hlPos : 0 < l n := by linarith only [(hlBounds n).1]
    let T := transverseScale (l n) (hlNeAll n)
    have hEqU : ∀ᵐ x ∂(volume.restrict U),
        affinePullbackDerivative (transverseScale (l n) (by linarith only [(hlBounds n).1])) 0 B x - B x =
          (B₀ (T x) - B₀ x).comp (T : Cartesian →L[ℝ] Cartesian) +
            (B x).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian) := by
      refine (ae_restrict_iff' hUMeas).mpr (Eventually.of_forall fun x hx => ?_)
      have hTx : T x ∈ U := transverseScale_mem_self hlPos (hlBounds n).2 hx
      ext v
      simp [affinePullbackDerivative, B₀, T, hx, hTx, sub_apply]
    rw [eLpNorm_congr_ae hEqU]
    have h1Meas : AEStronglyMeasurable (fun x => (B₀ (T x) - B₀ x).comp (T : Cartesian →L[ℝ] Cartesian))
        (volume.restrict U) := by
      let compT : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian |>.flip (T : Cartesian →L[ℝ] Cartesian)
      have hB₀T_L2 : MemLp (fun x => B₀ (T x)) 2 volume :=
        memLp_of_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hlPos 2)).ne' ENNReal.ofReal_ne_top
          (hB₀L2.comp_measurePreserving (measurePreserving_transverseScale hlPos))
      exact compT.continuous.comp_aestronglyMeasurable
        ((hB₀T_L2.sub hB₀L2).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    have h2Meas : AEStronglyMeasurable
        (fun x => (B x).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian))
        (volume.restrict U) := by
      let compD : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian |>.flip
          ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian)
      exact compD.continuous.comp_aestronglyMeasurable hBL2.aestronglyMeasurable
    have hTri := eLpNorm_add_le h1Meas h2Meas (by norm_num : (1 : ENNReal) ≤ 2)
    have hTerm1 : eLpNorm (fun x => (B₀ (T x) - B₀ x).comp (T : Cartesian →L[ℝ] Cartesian)) 2 (volume.restrict U) ≤
        eLpNorm (fun x => B₀ (T x) - B₀ x) 2 volume := by
      have hOp : ∀ᵐ x ∂(volume.restrict U),
          ‖(B₀ (T x) - B₀ x).comp (T : Cartesian →L[ℝ] Cartesian)‖ ≤ ‖B₀ (T x) - B₀ x‖ :=
        Eventually.of_forall fun x =>
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) (opNorm_transverseScale_le hlPos.ne' hlPos.le (hlBounds n).2.le))
      have h1 : eLpNorm (fun x => (B₀ (T x) - B₀ x).comp (T : Cartesian →L[ℝ] Cartesian)) 2 (volume.restrict U) ≤
          eLpNorm (fun x => B₀ (T x) - B₀ x) 2 (volume.restrict U) := eLpNorm_mono_ae hOp
      have h2 : eLpNorm (fun x => B₀ (T x) - B₀ x) 2 (volume.restrict U) ≤
          eLpNorm (fun x => B₀ (T x) - B₀ x) 2 volume :=
        eLpNorm_mono_measure (fun x => B₀ (T x) - B₀ x) Measure.restrict_le_self
      exact h1.trans h2
    have hTerm2 : eLpNorm (fun x => (B x).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian))
        2 (volume.restrict U) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 4)) * eLpNorm B 2 (volume.restrict U) := by
      have hSubEq : |l n - 1| = 1 / ((n : ℝ) + 4) := by
        dsimp only [l]
        rw [show (1 - 1 / ((n : ℝ) + 4) - 1) = -(1 / ((n : ℝ) + 4)) by ring, abs_neg, abs_of_pos (by positivity)]
      have hOp : ∀ᵐ x ∂(volume.restrict U),
          ‖(B x).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian)‖ ≤
            ‖((1 / ((n : ℝ) + 4) : ℝ) • B) x‖ := by
        refine Eventually.of_forall fun x => ?_
        calc
          ‖(B x).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian)‖
            ≤ ‖B x‖ * ‖(T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖B x‖ * |l n - 1| := mul_le_mul_of_nonneg_left (opNorm_transverseScale_sub_id_le hlPos.ne') (norm_nonneg _)
          _ = (1 / ((n : ℝ) + 4)) * ‖B x‖ := by rw [hSubEq, mul_comm]
          _ = ‖((1 / ((n : ℝ) + 4) : ℝ) • B) x‖ := by
              change (1 / ((n : ℝ) + 4)) * ‖B x‖ = ‖(1 / ((n : ℝ) + 4) : ℝ) • B x‖
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hConstSmul :
          eLpNorm ((1 / ((n : ℝ) + 4) : ℝ) • B) 2 (volume.restrict U) =
            ‖(1 / ((n : ℝ) + 4) : ℝ)‖ₑ * eLpNorm B 2 (volume.restrict U) :=
        eLpNorm_const_smul (1 / ((n : ℝ) + 4) : ℝ) B 2 (volume.restrict U)
      calc
        _ ≤ eLpNorm ((1 / ((n : ℝ) + 4) : ℝ) • B) 2 (volume.restrict U) := eLpNorm_mono_ae hOp
        _ = ‖(1 / ((n : ℝ) + 4) : ℝ)‖ₑ * eLpNorm B 2 (volume.restrict U) := hConstSmul
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 4)) * eLpNorm B 2 (volume.restrict U) := by
            rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact hTri.trans (add_le_add hTerm1 hTerm2)
  have hMemLn (n : ℕ) :
      MemLp (affinePullbackDerivative (transverseScale (l n) (by linarith only [(hlBounds n).1])) 0 B)
        2 (volume.restrict U) :=
    (hMemPull n).mono_measure (Measure.restrict_mono (fun x hx => by
      rw [← transverseScale_mem_rampSlab (by linarith only [(hlBounds n).1] : 0 < l n)]
      exact transverseScale_mem_self (by linarith only [(hlBounds n).1]) (hlBounds n).2 hx) le_rfl)
  exact tendsto_nhds_unique
    ((tendsto_integral_frobeniusPairing_of_tendsto_L2 hStL2 hMemLn hBL2 hDiffTendsto).congr'
      (Eventually.of_forall hlHalfEq))
    tendsto_const_nhds

private theorem tensorConjugation_adjoint (R : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (A : Cartesian →L[ℝ] Cartesian) :
    (tensorConjugation R A).adjoint = tensorConjugation R A.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [tensorConjugation_apply]
  calc
    ⟪x, R.symm (A (R y))⟫_ℝ = ⟪R x, R (R.symm (A (R y)))⟫_ℝ := (R.inner_map_map _ _).symm
    _ = ⟪R x, A (R y)⟫_ℝ := by rw [R.apply_symm_apply]
    _ = ⟪A.adjoint (R x), R y⟫_ℝ := (A.adjoint_inner_left (R y) (R x)).symm
    _ = ⟪R.symm (A.adjoint (R x)), R.symm (R y)⟫_ℝ := (R.symm.inner_map_map _ _).symm
    _ = ⟪R.symm (A.adjoint (R x)), y⟫_ℝ := by rw [R.symm_apply_apply]

private theorem tensorConjugation_stress (R : Cartesian ≃ₗᵢ[ℝ] Cartesian) (p : ℝ)
    (A : Cartesian →L[ℝ] Cartesian) :
    tensorConjugation R (stress 1 p A) = stress 1 p (tensorConjugation R A) := by
  ext v i
  have hAdj := congrArg (fun M : Cartesian →L[ℝ] Cartesian => (M v) i) (tensorConjugation_adjoint R A)
  have hId : tensorConjugation R (ContinuousLinearMap.id ℝ Cartesian) = ContinuousLinearMap.id ℝ Cartesian := by
    ext w j
    simp [tensorConjugation_apply]
  have hStr : tensorConjugation R (strain A) = strain (tensorConjugation R A) := by
    simp only [strain, map_smul, map_add, tensorConjugation_adjoint]
  simp only [stress, map_add, map_smul, hId, hStr]

private theorem frobeniusPairing_id (p : ℝ) (M : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (p • ContinuousLinearMap.id ℝ Cartesian) M = p * divergenceOf M := by
  have hEq : p • ContinuousLinearMap.id ℝ Cartesian = stress 1 (-p) 0 := by
    ext v i; simp [stress, strain]
  rw [hEq, stress_pairing]
  simp [strain, frobeniusPairing]

private theorem rotation_mem_rampSlab (θ : Real.Angle) {h : ℝ → ℝ} {I : Set ℝ} {x : Cartesian} :
    rotation θ x ∈ rampSlab h I ↔ x ∈ rampSlab h I := by
  have hAx : rotation θ x 2 = x 2 := rotation_axial θ x
  have hTrSq : ‖(WithLp.toLp 2 ![rotation θ x 0, rotation θ x 1] : Transverse)‖ ^ 2 =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
    have hNormSq := congrArg (· ^ 2) ((rotation θ).norm_map x)
    have h1 : ‖rotation θ x‖ ^ 2 =
        ‖(WithLp.toLp 2 ![rotation θ x 0, rotation θ x 1] : Transverse)‖ ^ 2 + (rotation θ x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
    have h2 : ‖x‖ ^ 2 =
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hAx] at h1
    linarith only [hNormSq, h1, h2]
  have hTr : ‖(WithLp.toLp 2 ![rotation θ x 0, rotation θ x 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hTrSq
  change (rotation θ x 2 ∈ I ∧ ‖(WithLp.toLp 2 ![rotation θ x 0, rotation θ x 1] : Transverse)‖ < h (rotation θ x 2)) ↔
    (x 2 ∈ I ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2))
  rw [hAx, hTr]

private theorem capillaryWallPairing_rotate {g : ℝ → ℝ}
    (θ : ℝ) (ψ : Cartesian → Cartesian) :
    capillaryWallPairing g (fun x => rotation (θ : Real.Angle) (ψ ((rotation (θ : Real.Angle)).symm x))) =
      capillaryWallPairing g ψ := by
  let R := rotation (θ : Real.Angle)
  have hWallRot (φ z : ℝ) : R.symm (wallParam g φ z) = wallParam g (φ - θ) z := by
    rw [rotation_symm, ← Real.Angle.coe_neg, rotation_real (-θ)]
    ext i
    fin_cases i
    · simp [wallParam, rotateCartesian, Real.cos_sub]; ring
    · simp [wallParam, rotateCartesian, Real.sin_sub]; ring
    · simp [wallParam, rotateCartesian]
  have hNormalRot (φ z : ℝ) : R.symm (wallNormal g φ z) = wallNormal g (φ - θ) z := by
    rw [rotation_symm, ← Real.Angle.coe_neg, rotation_real (-θ)]
    ext i
    fin_cases i
    · simp [wallNormal, rotateCartesian, Real.cos_sub]; ring
    · simp [wallNormal, rotateCartesian, Real.sin_sub]; ring
    · simp [wallNormal, rotateCartesian]
  dsimp only [capillaryWallPairing]
  congr 1
  ext z
  have hInner (φ : ℝ) :
      ⟪wallNormal g φ z, R (ψ (R.symm (wallParam g φ z)))⟫_ℝ =
        ⟪wallNormal g (φ - θ) z, ψ (wallParam g (φ - θ) z)⟫_ℝ := by
    calc
      ⟪wallNormal g φ z, R (ψ (R.symm (wallParam g φ z)))⟫_ℝ
        = ⟪R.symm (wallNormal g φ z), R.symm (R (ψ (R.symm (wallParam g φ z))))⟫_ℝ :=
            (R.symm.inner_map_map _ _).symm
      _ = ⟪wallNormal g (φ - θ) z, ψ (wallParam g (φ - θ) z)⟫_ℝ := by
          rw [R.symm_apply_apply, hWallRot, hNormalRot]
  let F (φ : ℝ) : ℝ := graphCurvature g z * ⟪wallNormal g φ z, ψ (wallParam g φ z)⟫_ℝ * (g z * normalFactor g z)
  have hPer : Function.Periodic F (2 * Real.pi) := fun φ => by
    have h1 : wallNormal g (φ + 2 * Real.pi) z = wallNormal g φ z := by
      ext i; fin_cases i <;> simp [wallNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h2 : wallParam g (φ + 2 * Real.pi) z = wallParam g φ z := by
      ext i; fin_cases i <;> simp [wallParam, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [F, h1, h2]
  have hIntEq : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        graphCurvature g z * ⟪wallNormal g φ z, R (ψ (R.symm (wallParam g φ z)))⟫_ℝ * (g z * normalFactor g z)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F (φ - θ) :=
    intervalIntegral.integral_congr fun φ _ => by dsimp only [F]; rw [hInner φ]
  rw [hIntEq, intervalIntegral.integral_comp_sub_right F θ,
    show (2 * Real.pi - θ) = (0 - θ) + 2 * Real.pi by ring]
  simpa only [F, zero_add] using hPer.intervalIntegral_add_eq (0 - θ) 0

/-- Extracts a.e. transverse rotation invariance of pressure on `rampSlab h (Ioo a b)`
from weak Stokes capillary traction and velocity axisymmetry. -/
theorem ae_rotation_invariant_pressure_of_weakTraction
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (_hPos : ∀ z, 0 < h z) {a b : ℝ} (_hab : a < b)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hWeak : WeakDerivative volume (rampSlab h (Ioo a b)) u A)
    (huL2 : MemLp u 2 (volume.restrict (rampSlab h (Ioo a b))))
    (hAL2 : MemLp A 2 (volume.restrict (rampSlab h (Ioo a b))))
    (hpL2 : MemLp p 2 (volume.restrict (rampSlab h (Ioo a b))))
    (hRotU : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h (Ioo a b)),
      u (rotateCartesian θ x) = rotateCartesian θ (u x))
    (hTraction : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
      (∫ x in rampSlab h (Ioo a b), frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing h ψ) :
    ∀ θ : Real.Angle,
      (fun x => p (rotation θ x)) =ᵐ[volume.restrict (rampSlab h (Ioo a b))] p := by
  let U := rampSlab h (Ioo a b)
  have hUOpen : IsOpen U := isOpen_rampSlab_Ioo hh.continuous a b
  have hUMeas : MeasurableSet U := hUOpen.measurableSet
  intro θ
  refine Real.Angle.induction_on θ fun θ₀ => ?_
  let R := rotation (θ₀ : Real.Angle)
  have hMP : MeasurePreserving R volume volume := rotation_measurePreserving (θ₀ : Real.Angle)
  have hMP0 := measurePreserving_affineChart_zero R.toContinuousLinearEquiv hMP
  have hPreU : (R : Cartesian → Cartesian) ⁻¹' U = U := by
    ext x
    exact rotation_mem_rampSlab (θ₀ : Real.Angle)
  have hPreU0 : (affineChart R.toContinuousLinearEquiv 0 : Cartesian → Cartesian) ⁻¹' U = U := by
    ext x
    change R x + 0 ∈ U ↔ x ∈ U
    rw [add_zero]
    exact rotation_mem_rampSlab (θ₀ : Real.Angle)
  have hRotA : ∀ᵐ x ∂volume.restrict U, A (R x) = tensorConjugation R.symm (A x) := by
    have hWD_pull : WeakDerivative volume U (u ∘ R) (affinePullbackDerivative R.toContinuousLinearEquiv 0 A) := by
      have h0 := weakDerivative_affinePullback (μ := volume) (ν := volume) (Ω := U)
        R.toContinuousLinearEquiv 0 hMP0 hUMeas hWeak
      have hEqU : (u ∘ ⇑(affineChart R.toContinuousLinearEquiv 0)) = u ∘ R :=
        funext fun x => by simp [affineChart]
      rw [hPreU0, hEqU] at h0
      exact h0
    have hWD_rot : WeakDerivative volume U (fun x => R (u x))
        (fun x => R.toContinuousLinearMap.comp (A x)) := by
      intro e η hη hηSupp hηTSupp
      have h0 := hWeak e η hη hηSupp hηTSupp
      let L : Cartesian →L[ℝ] Cartesian := R.toContinuousLinearMap
      have hSubComp : tsupport η ⊆ U := hηTSupp
      have hFinU : volume U < ⊤ := by
        obtain ⟨_, hMeas⟩ := bounded_compact_rampSlab_Icc hh.continuous (a := a) (b := b)
        have hSubSlab : U ⊆ rampSlab h (Icc a b) := fun _ hx =>
          And.intro (And.intro hx.1.1.le hx.1.2.le) hx.2
        exact lt_of_le_of_lt (measure_mono hSubSlab) hMeas
      have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hFinU.ne
      obtain ⟨Cη, hCη⟩ := hηSupp.isCompact.exists_bound_of_continuousOn hη.continuous.continuousOn
      obtain ⟨CD, hCD⟩ := hηSupp.isCompact.exists_bound_of_continuousOn
        ((hη.continuous_fderiv (by simp)).continuousOn)
      have hInt1 : IntegrableOn (fun x => fderiv ℝ η x e • u x) U := by
        let fM : Cartesian → ℝ := fun x => fderiv ℝ η x e
        have hfM : MemLp fM ∞ (volume.restrict U) := MemLp.of_bound
          (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable) (max CD 0 * ‖e‖)
          (Eventually.of_forall fun x => by
            by_cases hx : x ∈ tsupport η
            · exact ((fderiv ℝ η x).le_opNorm e).trans
                (mul_le_mul_of_nonneg_right ((hCD x hx).trans (le_max_left _ _)) (norm_nonneg _))
            · simp [fM, fderiv_of_notMem_tsupport ℝ hx, mul_nonneg (le_max_right _ _) (norm_nonneg _)])
        have hProd1 : MemLp (fun x => fM x • u x) 2 (volume.restrict U) := huL2.smul hfM
        exact hProd1.integrable (by norm_num)
      have hInt2 : IntegrableOn (fun x => η x • A x e) U := by
        have hηM : MemLp η ∞ (volume.restrict U) := MemLp.of_bound hη.continuous.aestronglyMeasurable
          (max Cη 0) (Eventually.of_forall fun x => by
            by_cases hx : x ∈ tsupport η
            · exact (hCη x hx).trans (le_max_left _ _)
            · simp [image_eq_zero_of_notMem_tsupport hx, le_max_right _ _])
        have hProd2 : MemLp (fun x => η x • A x e) 2 (volume.restrict U) :=
          (clm_comp_memLp (ContinuousLinearMap.apply ℝ Cartesian e) hAL2).smul hηM
        exact hProd2.integrable (by norm_num)
      have hComm1 := L.integral_comp_comm hInt1
      have hComm2 := L.integral_comp_comm hInt2
      simp_rw [map_smul] at hComm1 hComm2
      calc
        ∫ x in U, fderiv ℝ η x e • L (u x) = L (∫ x in U, fderiv ℝ η x e • u x) := hComm1
        _ = L (-(∫ x in U, η x • A x e)) := congrArg L h0
        _ = -(∫ x in U, η x • (L.comp (A x)) e) := by rw [map_neg, ← hComm2]; rfl
    have hEqU : (u ∘ R) =ᵐ[volume.restrict U] (fun x => R (u x)) := by
      filter_upwards [hRotU θ₀] with x hx
      simpa only [Function.comp_apply, R, rotation_real] using hx
    have hWD_rot' : WeakDerivative volume U (u ∘ R) (fun x => R.toContinuousLinearMap.comp (A x)) :=
      weakDerivative_congr hWD_rot hEqU.symm EventuallyEq.rfl
    have hPullL2 : MemLp (affinePullbackDerivative R.toContinuousLinearEquiv 0 A) 2 (volume.restrict U) := by
      have h0 := memLp_affinePullback R.toContinuousLinearEquiv 0 hMP0 hUMeas hAL2
      rw [hPreU0] at h0
      let compR : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian |>.flip
          (R.toContinuousLinearEquiv : Cartesian →L[ℝ] Cartesian)
      exact (clm_comp_memLp compR h0).ae_eq (Eventually.of_forall fun x => by
        ext v; simp [affinePullbackDerivative, affineChart, compR])
    have hCompL2 : MemLp (fun x => R.toContinuousLinearMap.comp (A x)) 2 (volume.restrict U) := by
      let compL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian R.toContinuousLinearMap
      exact clm_comp_memLp compL hAL2
    have hAE := weakDerivative_unique hUOpen hWD_pull hWD_rot' hPullL2 hCompL2
    filter_upwards [hAE] with x hx
    have hEqCLM := congrArg (fun M : Cartesian →L[ℝ] Cartesian => M.comp R.symm.toContinuousLinearMap) hx
    ext v i
    have hL := congrArg (fun M : Cartesian →L[ℝ] Cartesian => (M v).ofLp i) hEqCLM
    simpa [affinePullbackDerivative, tensorConjugation_apply] using hL
  have hDivZero : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
      (∫ x in U, (p (R x) - p x) * divergenceOf (fderiv ℝ ψ x)) = 0 := by
    intro ψ hψ ⟨K, hK, hKSub, hZero⟩
    let ψ_rot : Cartesian → Cartesian := fun x => R (ψ (R.symm x))
    have hψRot : ContDiff ℝ 1 ψ_rot :=
      R.toContinuousLinearMap.contDiff.comp (hψ.comp R.symm.toContinuousLinearMap.contDiff)
    have hZeroRot : ∀ x, x 2 ∉ K → ψ_rot x = 0 := fun x hx => by
      have hAx : (R.symm x) 2 = x 2 := rotation_axial _ x
      simp [ψ_rot, hZero (R.symm x) (hAx ▸ hx)]
    have hEq1 := hTraction ψ hψ ⟨K, hK, hKSub, hZero⟩
    have hEq2 := hTraction ψ_rot hψRot ⟨K, hK, hKSub, hZeroRot⟩
    rw [capillaryWallPairing_rotate θ₀ ψ] at hEq2
    have hChange : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ_rot x)) =
        ∫ y in U, frobeniusPairing (stress 1 (p (R y)) (A (R y))) (fderiv ℝ ψ_rot (R y)) := by
      have hMP_U : MeasurePreserving R (volume.restrict U) (volume.restrict U) := by
        simpa only [hPreU] using hMP.restrict_preimage hUMeas
      let Rme : Cartesian ≃ᵐ Cartesian := R.toHomeomorph.toMeasurableEquiv
      exact (@MeasurePreserving.integral_comp' _ ℝ _ _ _ (volume.restrict U) _ _
        (volume.restrict U) Rme hMP_U
        (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ_rot x))).symm
    have hDerivRot (y : Cartesian) : fderiv ℝ ψ_rot (R y) = tensorConjugation R.symm (fderiv ℝ ψ y) := by
      have hComp : HasFDerivAt ψ_rot (R.toContinuousLinearMap.comp
          ((fderiv ℝ ψ (R.symm (R y))).comp R.symm.toContinuousLinearMap)) (R y) :=
        R.toContinuousLinearMap.hasFDerivAt.comp (R y)
          (((hψ.differentiable (by simp) (R.symm (R y))).hasFDerivAt).comp (R y) R.symm.toContinuousLinearMap.hasFDerivAt)
      rw [hComp.fderiv, R.symm_apply_apply]
      ext v
      simp [tensorConjugation_apply]
    have hIntegrandRot : ∀ᵐ y ∂volume.restrict U,
        frobeniusPairing (stress 1 (p (R y)) (A (R y))) (fderiv ℝ ψ_rot (R y)) =
          frobeniusPairing (stress 1 (p (R y)) (A y)) (fderiv ℝ ψ y) := by
      filter_upwards [hRotA] with y hy
      rw [hDerivRot y, hy, ← tensorConjugation_stress R.symm (p (R y)) (A y),
        frobeniusPairing_tensorConjugation R.symm]
    have hIntRHS : IntegrableOn (fun y => frobeniusPairing (stress 1 (p (R y)) (A y)) (fderiv ℝ ψ y)) U := by
      have hStR : MemLp (fun y => stress 1 (p (R y)) (A y)) 2 (volume.restrict U) := by
        have hpR : MemLp (fun y => p (R y)) 2 (volume.restrict U) := by
          have hMP_U : MeasurePreserving R (volume.restrict U) (volume.restrict U) := by
            simpa only [hPreU] using hMP.restrict_preimage hUMeas
          exact hpL2.comp_measurePreserving hMP_U
        exact memLp_stress_of_memLp hpR hAL2
      have hDψL2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict U) := by
        let slab := rampSlab h (Icc a b)
        obtain ⟨hComp, hMeas⟩ := bounded_compact_rampSlab_Icc hh.continuous (a := a) (b := b)
        obtain ⟨CD, hCD⟩ := hComp.exists_bound_of_continuousOn
          ((hψ.continuous_fderiv (by simp)).continuousOn (s := closure slab))
        have hSubSlab : U ⊆ slab := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
        have hSub : U ⊆ closure slab := hSubSlab.trans subset_closure
        have hFinU : volume U < ⊤ := lt_of_le_of_lt (measure_mono hSubSlab) hMeas
        have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hFinU.ne
        exact MemLp.of_bound ((hψ.continuous_fderiv (by simp)).aestronglyMeasurable) (max CD 0)
          ((ae_restrict_iff' hUMeas).mpr (Eventually.of_forall fun y hy =>
            (hCD y (hSub hy)).trans (le_max_left _ _)))
      exact integrable_frobeniusPairing hStR hDψL2
    have hInt1 : IntegrableOn (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) U := by
      have hStL2 := memLp_stress_of_memLp hpL2 hAL2
      let slab := rampSlab h (Icc a b)
      obtain ⟨hComp, hMeas⟩ := bounded_compact_rampSlab_Icc hh.continuous (a := a) (b := b)
      obtain ⟨CD, hCD⟩ := hComp.exists_bound_of_continuousOn
        ((hψ.continuous_fderiv (by simp)).continuousOn (s := closure slab))
      have hSubSlab : U ⊆ slab := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
      have hSub : U ⊆ closure slab := hSubSlab.trans subset_closure
      have hFinU : volume U < ⊤ := lt_of_le_of_lt (measure_mono hSubSlab) hMeas
      have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hFinU.ne
      exact integrable_frobeniusPairing hStL2 (MemLp.of_bound ((hψ.continuous_fderiv (by simp)).aestronglyMeasurable)
        (max CD 0) ((ae_restrict_iff' hUMeas).mpr (Eventually.of_forall fun y hy =>
          (hCD y (hSub hy)).trans (le_max_left _ _))))
    have hDiffEq : (∫ y in U, frobeniusPairing (stress 1 (p (R y)) (A y) - stress 1 (p y) (A y)) (fderiv ℝ ψ y)) = 0 := by
      have hEqL : (∫ y in U, frobeniusPairing (stress 1 (p (R y)) (A y)) (fderiv ℝ ψ y)) =
          ∫ x in U, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x) := by
        rw [← integral_congr_ae hIntegrandRot, ← hChange, hEq2, hEq1]
      have hSubPair (y : Cartesian) :
          frobeniusPairing (stress 1 (p (R y)) (A y) - stress 1 (p y) (A y)) (fderiv ℝ ψ y) =
            frobeniusPairing (stress 1 (p (R y)) (A y)) (fderiv ℝ ψ y) -
              frobeniusPairing (stress 1 (p y) (A y)) (fderiv ℝ ψ y) := by
        simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
      simp_rw [hSubPair]
      rw [integral_sub hIntRHS hInt1, hEqL, sub_self]
    have hIdStress (y : Cartesian) :
        frobeniusPairing (stress 1 (p (R y)) (A y) - stress 1 (p y) (A y)) (fderiv ℝ ψ y) =
          -((p (R y) - p y) * divergenceOf (fderiv ℝ ψ y)) := by
      have hS : stress 1 (p (R y)) (A y) - stress 1 (p y) (A y) =
          (-(p (R y) - p y)) • ContinuousLinearMap.id ℝ Cartesian := by
        ext v i
        simp [stress]; ring
      rw [hS, frobeniusPairing_id, neg_mul]
    simp_rw [hIdStress, integral_neg, neg_eq_zero] at hDiffEq
    exact hDiffEq
  have hDiffL2 : MemLp (fun x => p (R x) - p x) 2 (volume.restrict U) := by
    have hMP_U : MeasurePreserving R (volume.restrict U) (volume.restrict U) := by
      simpa only [hPreU] using hMP.restrict_preimage hUMeas
    exact (hpL2.comp_measurePreserving hMP_U).sub hpL2
  have hAE0 : ∀ᵐ x ∂volume, x ∈ U → p (R x) - p x = 0 := by
    have hFinU : volume U < ⊤ := by
      obtain ⟨_, hMeas⟩ := bounded_compact_rampSlab_Icc hh.continuous (a := a) (b := b)
      have hSubSlab : U ⊆ rampSlab h (Icc a b) := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
      exact lt_of_le_of_lt (measure_mono hSubSlab) hMeas
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hFinU.ne
    have hLoc : LocallyIntegrableOn (fun x => p (R x) - p x) U volume :=
      IntegrableOn.locallyIntegrableOn (hDiffL2.integrable (by norm_num))
    refine hUOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc fun g hg hgSupp hgTSupp => ?_
    by_cases hgEmpty : tsupport g = ∅
    · have hgZero : ∀ x, g x = 0 := fun x =>
        image_eq_zero_of_notMem_tsupport (by simp [hgEmpty])
      simp [hgZero]
    have hgNe : (tsupport g).Nonempty := Set.nonempty_iff_ne_empty.mpr hgEmpty
    let Kz : Set ℝ := (fun x : Cartesian => x 2) '' tsupport g
    have hKz : IsCompact Kz :=
      hgSupp.isCompact.image (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hKzNe : Kz.Nonempty := hgNe.image _
    have hKzSub : Kz ⊆ Ioo a b := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hgTSupp hx).1
    obtain ⟨Mh, hMh⟩ := hKz.exists_bound_of_continuousOn hh.continuous.continuousOn
    let Rcut : ℝ := max Mh 0 + 2
    have hRcut : 0 < Rcut := by dsimp only [Rcut]; positivity
    let χ₀ : ContDiffBump (0 : ℝ) := ⟨Rcut, Rcut + 1, hRcut, by linarith⟩
    let P₀ : Cartesian →L[ℝ] Cartesian :=
      { toFun := fun x => WithLp.toLp 2 ![x 0, 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [PiLp.add_apply]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
        cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          · exact continuous_const
          · exact continuous_const }
    let P₁ : Cartesian →L[ℝ] Cartesian :=
      { toFun := fun x => WithLp.toLp 2 ![0, x 1, x 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [PiLp.add_apply]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
        cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous }
    let L (u : ℝ) : Cartesian →L[ℝ] Cartesian := u • P₀ + P₁
    have hLEq (u : ℝ) (x : Cartesian) : L u x = WithLp.toLp 2 ![u * x 0, x 1, x 2] := by
      ext i; fin_cases i <;> simp [L, P₀, P₁, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hLCont : Continuous L := (continuous_id.smul continuous_const).add continuous_const
    have hLApplyCont : Continuous (fun q : ℝ × Cartesian => L q.1 q.2) :=
      (hLCont.comp continuous_fst).clm_apply continuous_snd
    have hLOp (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : ‖L u‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, hLEq]
      simp_rw [Fin.sum_univ_three]
      have h0 : (u * x 0) ^ 2 ≤ x 0 ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      change (u * x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
      linarith only [h0]
    let H (x : Cartesian) : ℝ := ∫ u in Ioc (0 : ℝ) 1, g (L u x)
    have hH1 : ContDiff ℝ 1 H := by
      obtain ⟨Cg, hCg⟩ := hgSupp.isCompact.exists_bound_of_continuousOn
        (hg.continuous_fderiv (by simp)).continuousOn
      let C := max Cg 0
      have hC0 : 0 ≤ C := le_max_right _ _
      have hCgBound (y : Cartesian) : ‖fderiv ℝ g y‖ ≤ C := by
        by_cases hy : y ∈ tsupport g
        · exact (hCg y hy).trans (le_max_left _ _)
        · have hZeroN : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
          simp [hZeroN.fderiv_eq, hC0]
      let μI := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
      have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      let F (x : Cartesian) (u : ℝ) : ℝ := g (L u x)
      let F' (x : Cartesian) (u : ℝ) : Cartesian →L[ℝ] ℝ := (fderiv ℝ g (L u x)).comp (L u)
      have hF'Cont : Continuous (fun q : Cartesian × ℝ => F' q.1 q.2) := by
        have hDF : Continuous (fun q : Cartesian × ℝ => fderiv ℝ g (L q.2 q.1)) :=
          (hg.continuous_fderiv (by simp)).comp (hLApplyCont.comp continuous_swap)
        exact ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ |>.continuous₂.comp₂ hDF
          (hLCont.comp continuous_snd)
      have hHasDeriv (x₀ : Cartesian) :
          HasFDerivAt H (∫ u in Ioc (0 : ℝ) 1, F' x₀ u) x₀ := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μI)
          (F := F) (F' := F') (bound := fun _ => C) Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_
        · refine Eventually.of_forall fun x => ?_
          exact (hg.continuous.comp (hLApplyCont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        · exact (hg.continuous.comp (hLApplyCont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        · exact (hF'Cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu x _ => ?_
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right hC0 (hLOp u hu.1.le hu.2) |>.trans'
              (mul_le_mul_of_nonneg_right (hCgBound (L u x)) (norm_nonneg _)))
        · refine Eventually.of_forall fun u x _ => ?_
          exact ((hg.differentiable (by simp) (L u x)).hasFDerivAt).comp x (L u).hasFDerivAt
      have hFDerivCont : Continuous (fderiv ℝ H) := by
        have hEq : fderiv ℝ H = fun x => ∫ u in Ioc (0 : ℝ) 1, F' x u :=
          funext fun x => (hHasDeriv x).fderiv
        rw [hEq]
        refine continuous_of_dominated
          (fun x => (hF'Cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun x => (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_of_le_one_right hC0 (hLOp u hu.1.le hu.2) |>.trans'
                (mul_le_mul_of_nonneg_right (hCgBound (L u x)) (norm_nonneg _))))
          (integrable_const _)
          (Eventually.of_forall fun u => hF'Cont.comp (continuous_id.prodMk continuous_const))
      exact contDiff_one_iff_fderiv.mpr ⟨fun x => (hHasDeriv x).differentiableAt, hFDerivCont⟩
    let G₀ (x : Cartesian) : ℝ := x 0 * H x
    have hG₀1 : ContDiff ℝ 1 G₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul hH1
    let e₀ : Cartesian := EuclideanSpace.single (0 : Fin 3) 1
    let ψ (x : Cartesian) : Cartesian := (χ₀ (x 0) * G₀ x) • e₀
    have hψ1 : ContDiff ℝ 1 ψ :=
      ((χ₀.contDiff (n := (1 : ℕ∞))).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff |>.mul hG₀1).smul
        contDiff_const
    have hZeroψ (x : Cartesian) (hx : x 2 ∉ Kz) : ψ x = 0 := by
      have hH0 : H x = 0 := by
        dsimp only [H]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
        have hNot : L u x ∉ tsupport g := fun hMem => by
          apply hx
          exact ⟨L u x, hMem, by simp [hLEq]⟩
        exact image_eq_zero_of_notMem_tsupport hNot
      simp [ψ, G₀, hH0]
    have hDivEq (x : Cartesian) (hx : x ∈ U) : divergenceOf (fderiv ℝ ψ x) = g x := by
      by_cases hxK : x 2 ∈ Kz
      · have hBound : |x 0| < Rcut := by
          have h0 : |x 0| ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
            have hRaw := PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 0
            rw [Real.norm_eq_abs] at hRaw
            exact hRaw
          have h1 : h (x 2) ≤ max Mh 0 := (Real.le_norm_self _).trans ((hMh (x 2) hxK).trans (le_max_left _ _))
          have h2 : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2) := hx.2
          dsimp only [Rcut]
          linarith only [h0, h1, h2]
        have hNear : ψ =ᶠ[𝓝 x] fun y => G₀ y • e₀ := by
          have hOpenBall : IsOpen {y : Cartesian | |y 0| < Rcut} :=
            isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
              continuous_const
          filter_upwards [hOpenBall.mem_nhds hBound] with y hy
          have hOne : χ₀ (y 0) = 1 := χ₀.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, χ₀] using hy.le)
          simp [ψ, hOne]
        have hDerivPsi : fderiv ℝ ψ x = (fderiv ℝ G₀ x).smulRight e₀ := by
          rw [hNear.fderiv_eq]
          exact ((hG₀1.differentiable (by simp) x).hasFDerivAt.smul_const e₀).fderiv
        have hDivPsi : divergenceOf (fderiv ℝ ψ x) = fderiv ℝ G₀ x e₀ := by
          rw [hDerivPsi]
          simp only [divergenceOf, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul,
            e₀, PiLp.single_apply]
          simp
        have hLineEq (s : ℝ) : G₀ (WithLp.toLp 2 ![s, x 1, x 2]) =
            ∫ t in (0 : ℝ)..s, g (WithLp.toLp 2 ![t, x 1, x 2]) := by
          have hG : G₀ (WithLp.toLp 2 ![s, x 1, x 2]) =
              s * ∫ u in (0 : ℝ)..1, g (WithLp.toLp 2 ![u * s, x 1, x 2]) := by
            dsimp only [G₀, H]
            rw [← intervalIntegral.integral_of_le zero_le_one]
            congr 1
            refine intervalIntegral.integral_congr fun u _ => ?_
            congr 1
            ext i; fin_cases i <;> simp [hLEq]
          rw [hG]
          by_cases hs : s = 0
          · simp [hs]
          · rw [intervalIntegral.integral_comp_mul_right (fun t => g (WithLp.toLp 2 ![t, x 1, x 2])) hs,
              zero_mul, one_mul, smul_eq_mul, mul_inv_cancel_left₀ hs]
        have hDerivLine1 : HasDerivAt (fun s => G₀ (WithLp.toLp 2 ![s, x 1, x 2])) (g x) (x 0) := by
          have hEq : (fun s => G₀ (WithLp.toLp 2 ![s, x 1, x 2])) =
              fun s => ∫ t in (0 : ℝ)..s, g (WithLp.toLp 2 ![t, x 1, x 2]) := funext hLineEq
          rw [hEq]
          have hContLine : Continuous (fun t => g (WithLp.toLp 2 ![t, x 1, x 2])) :=
            hg.continuous.comp <| (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun i => by
              fin_cases i
              · exact continuous_id
              · exact continuous_const
              · exact continuous_const
          have hAtX : WithLp.toLp 2 ![x 0, x 1, x 2] = x := by
            ext i; fin_cases i <;> rfl
          simpa only [hAtX] using intervalIntegral.integral_hasDerivAt_right
            (hContLine.intervalIntegrable 0 (x 0))
            (hContLine.stronglyMeasurableAtFilter _ _) hContLine.continuousAt
        have hDerivLine2 : HasDerivAt (fun s => G₀ (WithLp.toLp 2 ![s, x 1, x 2])) (fderiv ℝ G₀ x e₀) (x 0) := by
          have hPath : HasDerivAt (fun s : ℝ => WithLp.toLp 2 ![s, x 1, x 2]) e₀ (x 0) := by
            have hEqP : (fun s : ℝ => WithLp.toLp 2 ![s, x 1, x 2]) =
                fun s => x + (s - x 0) • e₀ := by
              funext s; ext i; fin_cases i <;> simp [e₀]
            rw [hEqP]
            simpa only [one_smul] using
              (((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const e₀).const_add x
          have hAtX : WithLp.toLp 2 ![x 0, x 1, x 2] = x := by
            ext i; fin_cases i <;> rfl
          have hComp := (hG₀1.differentiable (by simp) (WithLp.toLp 2 ![x 0, x 1, x 2])).hasFDerivAt.comp_hasDerivAt
            (x 0) hPath
          rwa [hAtX] at hComp
        rw [hDivPsi, hDerivLine2.unique hDerivLine1]
      · have hOpenOut : IsOpen {y : Cartesian | y 2 ∉ Kz} :=
          hKz.isClosed.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        have hNear : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hOpenOut.mem_nhds hxK] with y hy
          exact hZeroψ y hy
        have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hMem => hxK ⟨x, hMem, rfl⟩
        have hF0 : fderiv ℝ ψ x = 0 := by
          have hEqZero : ψ =ᶠ[𝓝 x] fun _ => (0 : Cartesian) := hNear
          rw [hEqZero.fderiv_eq]
          simp
        rw [hF0, hg0]
        simp [divergenceOf]
    have hIntEq : (∫ x, g x • (p (R x) - p x)) = ∫ x in U, (p (R x) - p x) * divergenceOf (fderiv ℝ ψ x) := by
      have hInd : (fun x => g x • (p (R x) - p x)) =
          U.indicator (fun x => (p (R x) - p x) * divergenceOf (fderiv ℝ ψ x)) := by
        funext x
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU, hDivEq x hxU, smul_eq_mul, mul_comm]
        · rw [indicator_of_notMem hxU]
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hMem => hxU (hgTSupp hMem)
          simp [hg0]
      rw [hInd, integral_indicator hUMeas]
    rw [hIntEq]
    exact hDivZero ψ hψ1 ⟨Kz, hKz, hKzSub, hZeroψ⟩
  exact (ae_restrict_iff' hUMeas).mpr (hAE0.mono fun x hx hxU => sub_eq_zero.mp (hx hxU))

private theorem stretchingGradient_entry (e : ℝ) (i j : Fin 3) :
    (stretchingGradient e (EuclideanSpace.single j (1 : ℝ))) i =
      if i = j then (if i = 2 then e else -(e / 2)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [stretchingGradient, stretchingRate, Fin.sum_univ_three]

private theorem quarterWindow_energy_algebra
    {M ε K KE C_cap θ R : ℝ} {b : ℝ → ℝ}
    {A ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {U : Cartesian →L[ℝ] Cartesian} {Ω : Set Cartesian}
    (hM : 20 < M) (hε : 0 ≤ ε) (hKE : 0 ≤ KE) (hK : 0 ≤ K) (_hCcap0 : 0 ≤ C_cap)
    (hθ0 : 0 ≤ θ) (hRPos : 0 < R)
    (hWinInt : IntegrableOn (fun x => gradientDensity (A x - U)) (rampSlab b (Ioo (-M) M)))
    (hWinLe : (∫ x in rampSlab b (Ioo (-M) M), gradientDensity (A x - U)) ≤ KE * M ^ 3 * ε ^ 2)
    (hSharpInt : IntegrableOn (fun x => strainDensity (ASharp x - U)) (rampSlab (localizedRadius M b) univ))
    (hSharpLe : (∫ x in rampSlab (localizedRadius M b) univ, strainDensity (ASharp x - U)) ≤
      C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2)
    (hDStrainInt : IntegrableOn (fun x => strainDensity (A x - ASharp x)) (rampSlab b (Icc (-(M / 2)) (M / 2))))
    (hMul : Real.sqrt (R⁻¹ * ∫ x in Ω, strainDensity (A x - ASharp x)) ≤
      θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
        Real.sqrt (R⁻¹ * ∫ x in rampSlab b (Icc (-(M / 2)) (M / 2)), strainDensity (A x - ASharp x))) :
    Real.sqrt (∫ x in Ω, strainDensity (A x - ASharp x)) ≤
      (θ ^ (-(2 / 3 : ℝ)) * Real.sqrt (2 * (1 + C_cap ^ 2))) * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
        Real.exp (-localizationDecayRate θ * M) * ε := by
  have hMpos : 0 < M := by linarith only [hM]
  let S₁ := rampSlab b (Icc (-(M / 2)) (M / 2))
  let D := fun x => A x - ASharp x
  have hHalfEnergyLe : (∫ x in S₁, strainDensity (D x)) ≤
      2 * (1 + C_cap ^ 2) * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := by
    have hCommon := commonHalfWindow_strain_energy_le (U := fun _ => U) hMpos hWinInt hSharpInt hDStrainInt
    have hM1 : 1 ≤ M := by linarith only [hM]
    have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by norm_num)
    have hWin5 : KE * M ^ 3 * ε ^ 2 ≤ 1 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := by
      have hKE1 : KE ≤ 1 + KE := by linarith
      have hK1 : 1 ≤ (1 + K) ^ 2 := one_le_pow₀ (by linarith only [hK])
      calc
        KE * M ^ 3 * ε ^ 2 ≤ (1 + KE) * M ^ 5 * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hKE1 hM35 (by positivity) (by positivity)) (sq_nonneg _)
        _ = 1 * (1 + KE) * M ^ 5 * ε ^ 2 := by ring
        _ ≤ (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK1 (by positivity)) (by positivity)) (sq_nonneg _)
        _ = 1 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := by ring
    have hSharp5 : C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2 ≤
        C_cap ^ 2 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := by
      have h1KE : 1 ≤ 1 + KE := by linarith only [hKE]
      calc
        C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2
          = C_cap ^ 2 * (1 + K) ^ 2 * 1 * M ^ 5 * ε ^ 2 := by ring
        _ ≤ C_cap ^ 2 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1KE (by positivity)) (by positivity)) (sq_nonneg _)
    calc
      (∫ x in S₁, strainDensity (D x))
        ≤ 2 * (KE * M ^ 3 * ε ^ 2 + C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2) :=
            hCommon.trans (mul_le_mul_of_nonneg_left (add_le_add hWinLe hSharpLe) (by norm_num))
      _ ≤ 2 * (1 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 +
            C_cap ^ 2 * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hWin5 hSharp5) (by norm_num)
      _ = 2 * (1 + C_cap ^ 2) * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := by ring
  have hSqrtRPos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  have hUndil : Real.sqrt (∫ x in Ω, strainDensity (D x)) ≤
      θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
        Real.sqrt (∫ x in S₁, strainDensity (D x)) := by
    have hLHS : Real.sqrt (∫ x in Ω, strainDensity (D x)) =
        Real.sqrt R * Real.sqrt (R⁻¹ * ∫ x in Ω, strainDensity (D x)) := by
      rw [← Real.sqrt_mul hRPos.le, ← mul_assoc, mul_inv_cancel₀ hRPos.ne', one_mul]
    have hRHS : Real.sqrt (∫ x in S₁, strainDensity (D x)) =
        Real.sqrt R * Real.sqrt (R⁻¹ * ∫ x in S₁, strainDensity (D x)) := by
      rw [← Real.sqrt_mul hRPos.le, ← mul_assoc, mul_inv_cancel₀ hRPos.ne', one_mul]
    rw [hLHS, hRHS]
    calc
      Real.sqrt R * Real.sqrt (R⁻¹ * ∫ x in Ω, strainDensity (D x))
        ≤ Real.sqrt R * (θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
            Real.sqrt (R⁻¹ * ∫ x in S₁, strainDensity (D x))) :=
            mul_le_mul_of_nonneg_left hMul hSqrtRPos.le
      _ = θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
            (Real.sqrt R * Real.sqrt (R⁻¹ * ∫ x in S₁, strainDensity (D x))) := by ring
  have hSqrtHalf : Real.sqrt (∫ x in S₁, strainDensity (D x)) ≤
      Real.sqrt (2 * (1 + C_cap ^ 2)) * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε := by
    have h1KE : 1 + KE ≤ (1 + KE) ^ 2 := le_self_pow₀ (by linarith only [hKE]) (by norm_num)
    have hPow5 : M ^ 5 = (M ^ ((5 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast M 5, ← Real.rpow_natCast (M ^ ((5 : ℝ) / 2)) 2,
        ← Real.rpow_mul hMpos.le]
      norm_num
    have hLeSq : (∫ x in S₁, strainDensity (D x)) ≤
        2 * (1 + C_cap ^ 2) * ((1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) ^ 2 := by
      calc
        _ ≤ 2 * (1 + C_cap ^ 2) * (1 + K) ^ 2 * (1 + KE) * M ^ 5 * ε ^ 2 := hHalfEnergyLe
        _ ≤ 2 * (1 + C_cap ^ 2) * (1 + K) ^ 2 * (1 + KE) ^ 2 * M ^ 5 * ε ^ 2 := by
            have hPos : 0 ≤ 2 * (1 + C_cap ^ 2) * (1 + K) ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1KE hPos) (pow_nonneg hMpos.le 5)) (sq_nonneg ε)
        _ = 2 * (1 + C_cap ^ 2) * ((1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) ^ 2 := by
            rw [hPow5]; ring
    calc
      Real.sqrt (∫ x in S₁, strainDensity (D x))
        ≤ Real.sqrt (2 * (1 + C_cap ^ 2) * ((1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) ^ 2) :=
            Real.sqrt_le_sqrt hLeSq
      _ = Real.sqrt (2 * (1 + C_cap ^ 2)) *
            Real.sqrt (((1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) ^ 2) :=
            Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * (1 + C_cap ^ 2)) * ((1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (2 * (1 + C_cap ^ 2)) * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε := by ring
  calc
    Real.sqrt (∫ x in Ω, strainDensity (D x))
      ≤ θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
          (Real.sqrt (2 * (1 + C_cap ^ 2)) * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) * ε) :=
          hUndil.trans (mul_le_mul_of_nonneg_left hSqrtHalf (by positivity))
    _ = (θ ^ (-(2 / 3 : ℝ)) * Real.sqrt (2 * (1 + C_cap ^ 2))) * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
          Real.exp (-localizationDecayRate θ * M) * ε := by ring

theorem quarterWindow_strainEnergy_le
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ C_E ≥ (0 : ℝ), ∃ δ_E > (0 : ℝ),
      ∀ {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z ρ c _α ε K KE M : ℝ),
        0 < ρ → 0 < ε → 0 ≤ KE → 0 ≤ K → 20 < M → M * ε ≤ δ_E →
        let b := radiusFrame (liftCircle L S.h) Z ρ
        let u := windowVelocity S.v Z ρ c
        let A := windowGradient S Z ρ
        let p := windowPressure S Z ρ
        (∀ z, |z| ≤ M → b z ∈ Icc (1 / 2) 2) →
        (∀ z, |z| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) →
        |S.tension / ρ| ≤ K →
        windowEnergy b (S.tension / ρ) u M ≤ ENNReal.ofReal (KE * M ^ 3 * ε ^ 2) →
        ∃ (ASharp : Cartesian → Cartesian →L[ℝ] Cartesian) (pSharp : Cartesian → ℝ),
          let bSharp := localizedRadius M b
          let uSharp := fixedForceVelocity (b 0) (S.tension / ρ) bSharp
          let d := fun x => u x - uSharp x
          let D := fun x => A x - ASharp x
          let q := fun x => p x - pSharp x
          let Ω := rampSlab b (Ioo (-(M / 4)) (M / 4))
          IsFixedForceSolution (b 0) (S.tension / ρ) bSharp uSharp ASharp pSharp ∧
            ContinuousOn uSharp (closure (graphTube bSharp)) ∧
            WeakDerivative volume Ω d D ∧
            MemLp d 2 (volume.restrict Ω) ∧
            MemLp D 2 (volume.restrict Ω) ∧
            MemLp q 2 (volume.restrict Ω) ∧
            (∀ φ : ℝ, ∀ᵐ x ∂volume.restrict Ω, d (rotateCartesian φ x) = rotateCartesian φ (d x)) ∧
            (∀ᵐ x ∂volume.restrict Ω, -x 1 * d x 0 + x 0 * d x 1 = 0) ∧
            (∀ᵐ x ∂volume.restrict Ω, divergenceOf (D x) = 0) ∧
            (∀ θA : Real.Angle, (fun x => q (rotation θA x)) =ᵐ[volume.restrict Ω] q) ∧
            EndSupportedWeakTraction Ω (-(M / 4)) (M / 4) q D ∧
            IntegrableOn (fun x => strainDensity (D x)) Ω ∧
            Real.sqrt (∫ x in Ω, strainDensity (D x)) ≤
              C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
                Real.exp (-localizationDecayRate θ * M) * ε := by
  obtain ⟨C_cap, δ_cap, hCcap0, hδcap0, _, hCap⟩ := exists_regularFixedForceSolution_of_inputs hB1 hC3
  obtain ⟨θ, hθ0, hθ1, hC2⟩ := AppC.Lemma02.result
  obtain ⟨δ_reg, hδreg0, hRegCut⟩ := exists_normalizedCutoff_decay_regularity
  let δ_E := min δ_cap δ_reg
  have hδE0 : 0 < δ_E := lt_min hδcap0 hδreg0
  let C_E := θ ^ (-(2 / 3 : ℝ)) * Real.sqrt (2 * (1 + C_cap ^ 2))
  have hCE0 : 0 ≤ C_E := mul_nonneg (Real.rpow_nonneg hθ0.le _) (Real.sqrt_nonneg _)
  refine ⟨θ, ⟨hθ0, hθ1⟩, C_E, hCE0, δ_E, hδE0, ?_⟩
  intro L _ S Z ρ c _α ε K KE M hρ hε hKE hK hM hSmall b u A p hBand hDeriv hTen hStrain
  have hReg := window_fields_regularity (Z := Z) (c := c) S hρ
  rcases hReg with ⟨hb4, hbPos, hu2, hu1, hp1, hpC, hAC, hDerivOpen, hDiv, hRot, hSwirl⟩
  obtain ⟨ASharp, pSharp, hFix, hContSharp, hEnergySharp⟩ :=
    hCap (T := S.tension / ρ) hM hε (hSmall.trans (min_le_left _ _)) hb4 hBand hDeriv
  let bSharp := localizedRadius M b
  let uSharp := fixedForceVelocity (b 0) (S.tension / ρ) bSharp
  let d := fun x => u x - uSharp x
  let D := fun x => A x - ASharp x
  let q := fun x => p x - pSharp x
  let J₁ := Icc (-(M / 2)) (M / 2)
  let U₁ := rampSlab b (Ioo (-(M / 2)) (M / 2))
  let S₁ := rampSlab b J₁
  let Ω := rampSlab b (Ioo (-(M / 4)) (M / 4))
  have hMpos : 0 < M := by linarith only [hM]
  have hDomEq : windowDomain b M = rampSlab b (Ioo (-M) M) := by
    ext x
    change (|x 2| < M ∧ x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2) ↔
      (x 2 ∈ Ioo (-M) M ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2))
    have hNormSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    rw [abs_lt, ← hNormSq, (sq_lt_sq₀ (norm_nonneg _) (hbPos _).le).symm]
    rfl
  let e := backgroundStrain (b 0) (S.tension / ρ)
  let U := stretchingGradient e
  have hWinInt : IntegrableOn (fun x => gradientDensity (A x - U)) (rampSlab b (Ioo (-M) M)) ∧
      (∫ x in rampSlab b (Ioo (-M) M), gradientDensity (A x - U)) ≤ KE * M ^ 3 * ε ^ 2 := by
    have hOpenM : IsOpen (rampSlab b (Ioo (-M) M)) := isOpen_rampSlab_Ioo hb4.continuous (-M) M
    have hEqDensity (x : Cartesian) (hx : x ∈ rampSlab b (Ioo (-M) M)) :
        gradientDensity (A x - U) =
          ∑ j : Fin 3, ∑ i : Fin 3,
            (fderivWithin ℝ u (windowDomain b M) x (EuclideanSpace.single j 1) i -
              if i = j then if i = 2 then e else -(e / 2) else 0) ^ 2 := by
      have hSubG : rampSlab b (Ioo (-M) M) ⊆ graphTube b := fun _ hy => hy.2
      have hFD : fderivWithin ℝ u (windowDomain b M) x = A x := by
        rw [hDomEq, fderivWithin_of_isOpen hOpenM hx]
        exact (hDerivOpen x (hSubG hx)).1
      rw [hFD]
      change ∑ j : Fin 3, ‖(A x - U) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        ∑ j : Fin 3, ∑ i : Fin 3,
          (A x (EuclideanSpace.single j 1) i -
            if i = j then if i = 2 then e else -(e / 2) else 0) ^ 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [U]
      simp only [sub_apply, PiLp.sub_apply]
      rw [stretchingGradient_entry]
    have hLIntEq : (∫⁻ x in rampSlab b (Ioo (-M) M), ENNReal.ofReal (gradientDensity (A x - U))) =
        windowEnergy b (S.tension / ρ) u M := by
      dsimp only [windowEnergy]
      rw [hDomEq]
      refine setLIntegral_congr_fun hOpenM.measurableSet (fun x hx => ?_)
      have hSubG : rampSlab b (Ioo (-M) M) ⊆ graphTube b := fun _ hy => hy.2
      have hFD : fderivWithin ℝ u (rampSlab b (Ioo (-M) M)) x = A x := by
        rw [fderivWithin_of_isOpen hOpenM hx]
        exact (hDerivOpen x (hSubG hx)).1
      have hD := hEqDensity x hx
      dsimp only [e, backgroundStrain] at hD
      rw [hDomEq] at hD
      exact congrArg ENNReal.ofReal hD
    have hLBound : (∫⁻ x in rampSlab b (Ioo (-M) M), ENNReal.ofReal (gradientDensity (A x - U))) ≤
        ENNReal.ofReal (KE * M ^ 3 * ε ^ 2) := by
      rw [hLIntEq]; exact hStrain
    have hContG : ContinuousOn (fun x => gradientDensity (A x - U)) (rampSlab b (Ioo (-M) M)) := by
      have hSubCl : rampSlab b (Ioo (-M) M) ⊆ closure (graphTube b) :=
        fun _ hy => subset_closure hy.2
      dsimp only [gradientDensity]
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      exact (((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)).continuous.comp_continuousOn
        ((hAC.mono hSubCl).sub continuousOn_const)).norm).pow 2
    have hGradNonneg (x : Cartesian) : 0 ≤ gradientDensity (A x - U) := by
      dsimp only [gradientDensity]; positivity
    have hInt : IntegrableOn (fun x => gradientDensity (A x - U)) (rampSlab b (Ioo (-M) M)) := by
      refine ⟨hContG.aestronglyMeasurable hOpenM.measurableSet, ?_⟩
      change ∫⁻ x in rampSlab b (Ioo (-M) M), ‖gradientDensity (A x - U)‖ₑ < ⊤
      have hEqE : ∫⁻ x in rampSlab b (Ioo (-M) M), ‖gradientDensity (A x - U)‖ₑ =
          ∫⁻ x in rampSlab b (Ioo (-M) M), ENNReal.ofReal (gradientDensity (A x - U)) := by
        refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← ofReal_norm, Real.norm_of_nonneg (hGradNonneg x)]
      rw [hEqE]
      exact lt_of_le_of_lt hLBound ENNReal.ofReal_lt_top
    have hRealLe : (∫ x in rampSlab b (Ioo (-M) M), gradientDensity (A x - U)) ≤ KE * M ^ 3 * ε ^ 2 := by
      have hOfReal : ENNReal.ofReal (∫ x in rampSlab b (Ioo (-M) M), gradientDensity (A x - U)) ≤
          ENNReal.ofReal (KE * M ^ 3 * ε ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hGradNonneg)]
        exact hLBound
      exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hOfReal
    exact ⟨hInt, hRealLe⟩
  have hSubS₁B : S₁ ⊆ graphTube bSharp := by
    rw [show S₁ = rampSlab bSharp J₁ from (rampSlab_localizedRadius_eq hMpos b fun _ hz => abs_le.mpr hz).symm]
    exact fun _ hx => hx.2
  have hSubS₁G : S₁ ⊆ graphTube b := fun _ hx => hx.2
  obtain ⟨hS₁Comp, hS₁Fin⟩ := bounded_compact_rampSlab_Icc hb4.continuous (a := -(M / 2)) (b := M / 2)
  have : IsFiniteMeasure (volume.restrict S₁) := isFiniteMeasure_restrict.mpr hS₁Fin.ne
  have hS₁Meas : MeasurableSet S₁ := measurableSet_rampSlab hb4.continuous.measurable measurableSet_Icc
  have hS₁SubCl : S₁ ⊆ closure (graphTube b) := hSubS₁G.trans subset_closure
  have huL2_1 : MemLp u 2 (volume.restrict S₁) := by
    obtain ⟨C, hC⟩ := hS₁Comp.exists_bound_of_continuousOn (hu1.continuousOn.mono (closure_mono hSubS₁G))
    exact MemLp.of_bound ((hu1.continuousOn.mono hS₁SubCl).aestronglyMeasurable hS₁Meas) (max C 0)
      ((ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx =>
        (hC x (subset_closure hx)).trans (le_max_left _ _)))
  have hAL2_1 : MemLp A 2 (volume.restrict S₁) := by
    obtain ⟨C, hC⟩ := hS₁Comp.exists_bound_of_continuousOn (hAC.mono (closure_mono hSubS₁G))
    exact MemLp.of_bound ((hAC.mono hS₁SubCl).aestronglyMeasurable hS₁Meas) (max C 0)
      ((ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx =>
        (hC x (subset_closure hx)).trans (le_max_left _ _)))
  have hpL2_1 : MemLp p 2 (volume.restrict S₁) := by
    obtain ⟨C, hC⟩ := hS₁Comp.exists_bound_of_continuousOn (hpC.mono (closure_mono hSubS₁G))
    exact MemLp.of_bound ((hpC.mono hS₁SubCl).aestronglyMeasurable hS₁Meas) (max C 0)
      ((ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx =>
        (hC x (subset_closure hx)).trans (le_max_left _ _)))
  have hS₁EqSharp : S₁ = rampSlab bSharp J₁ :=
    (rampSlab_localizedRadius_eq hMpos b fun _ hz => abs_le.mpr hz).symm
  obtain ⟨huSharpL2_1, hASharpL2_1⟩ := hFix.locallyH1 (-(M / 2)) (M / 2)
  rw [← hS₁EqSharp] at huSharpL2_1 hASharpL2_1
  have hpSharpL2_1 : MemLp pSharp 2 (volume.restrict S₁) := by
    let p₀ := stretchingPressure (b 0) (backgroundStrain (b 0) (S.tension / ρ))
    have hL2 : MemLp (fun x => pSharp x - p₀) 2 (volume.restrict S₁) :=
      hFix.pressureL2.mono_measure (Measure.restrict_mono hSubS₁B le_rfl)
    have hConst : MemLp (fun _ : Cartesian => p₀) 2 (volume.restrict S₁) := memLp_const p₀
    exact (hL2.add hConst).ae_eq (Eventually.of_forall fun x => by simp)
  have hdL2_1 : MemLp d 2 (volume.restrict S₁) := huL2_1.sub huSharpL2_1
  have hDL2_1 : MemLp D 2 (volume.restrict S₁) := hAL2_1.sub hASharpL2_1
  have hqL2_1 : MemLp q 2 (volume.restrict S₁) := hpL2_1.sub hpSharpL2_1
  have hWD_u1 : WeakDerivative volume S₁ u A := by
    refine weakDerivative_restrict hSubS₁G ?_
    exact weakDerivative_congr
      (weakDerivative_of_contDiffOn (isOpen_graphTube hb4.continuous) (hu2.of_le (by norm_num)))
      EventuallyEq.rfl ((ae_restrict_iff' (isOpen_graphTube hb4.continuous).measurableSet).mpr
        (Eventually.of_forall fun x hx => (hDerivOpen x hx).1))
  have hWD_sharp1 : WeakDerivative volume S₁ uSharp ASharp :=
    weakDerivative_restrict hSubS₁B hFix.weakGradient
  have hWD_d1 : WeakDerivative volume S₁ d D := by
    intro v η hη hηSupp hηTSupp
    have h1 := hWD_u1 v η hη hηSupp hηTSupp
    have h2 := hWD_sharp1 v η hη hηSupp hηTSupp
    have hInt1 : IntegrableOn (fun x => fderiv ℝ η x v • u x) S₁ := by
      obtain ⟨CD, hCD⟩ := hηSupp.isCompact.exists_bound_of_continuousOn
        (hη.continuous_fderiv (by simp)).continuousOn
      have hM : MemLp (fun x => fderiv ℝ η x v) ∞ (volume.restrict S₁) := MemLp.of_bound
        (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable) (max CD 0 * ‖v‖)
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ tsupport η
          · exact ((fderiv ℝ η x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((hCD x hx).trans (le_max_left _ _)) (norm_nonneg _))
          · simp [fderiv_of_notMem_tsupport ℝ hx, mul_nonneg (le_max_right _ _) (norm_nonneg _)])
      have hProd1 : MemLp (fun x => fderiv ℝ η x v • u x) 2 (volume.restrict S₁) := huL2_1.smul hM
      exact hProd1.integrable (by norm_num)
    have hInt2 : IntegrableOn (fun x => fderiv ℝ η x v • uSharp x) S₁ := by
      obtain ⟨CD, hCD⟩ := hηSupp.isCompact.exists_bound_of_continuousOn
        (hη.continuous_fderiv (by simp)).continuousOn
      have hM : MemLp (fun x => fderiv ℝ η x v) ∞ (volume.restrict S₁) := MemLp.of_bound
        (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable) (max CD 0 * ‖v‖)
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ tsupport η
          · exact ((fderiv ℝ η x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((hCD x hx).trans (le_max_left _ _)) (norm_nonneg _))
          · simp [fderiv_of_notMem_tsupport ℝ hx, mul_nonneg (le_max_right _ _) (norm_nonneg _)])
      have hProd2 : MemLp (fun x => fderiv ℝ η x v • uSharp x) 2 (volume.restrict S₁) :=
        huSharpL2_1.smul hM
      exact hProd2.integrable (by norm_num)
    have hInt3 : IntegrableOn (fun x => η x • A x v) S₁ := by
      obtain ⟨Cη, hCη⟩ := hηSupp.isCompact.exists_bound_of_continuousOn hη.continuous.continuousOn
      have hM : MemLp η ∞ (volume.restrict S₁) := MemLp.of_bound hη.continuous.aestronglyMeasurable
        (max Cη 0) (Eventually.of_forall fun x => by
          by_cases hx : x ∈ tsupport η
          · exact (hCη x hx).trans (le_max_left _ _)
          · simp [image_eq_zero_of_notMem_tsupport hx, le_max_right _ _])
      have hProd3 : MemLp (fun x => η x • A x v) 2 (volume.restrict S₁) :=
        (clm_comp_memLp (ContinuousLinearMap.apply ℝ Cartesian v) hAL2_1).smul hM
      exact hProd3.integrable (by norm_num)
    have hInt4 : IntegrableOn (fun x => η x • ASharp x v) S₁ := by
      obtain ⟨Cη, hCη⟩ := hηSupp.isCompact.exists_bound_of_continuousOn hη.continuous.continuousOn
      have hM : MemLp η ∞ (volume.restrict S₁) := MemLp.of_bound hη.continuous.aestronglyMeasurable
        (max Cη 0) (Eventually.of_forall fun x => by
          by_cases hx : x ∈ tsupport η
          · exact (hCη x hx).trans (le_max_left _ _)
          · simp [image_eq_zero_of_notMem_tsupport hx, le_max_right _ _])
      have hProd4 : MemLp (fun x => η x • ASharp x v) 2 (volume.restrict S₁) :=
        (clm_comp_memLp (ContinuousLinearMap.apply ℝ Cartesian v) hASharpL2_1).smul hM
      exact hProd4.integrable (by norm_num)
    simp only [d, D, smul_sub, sub_apply]
    rw [integral_sub hInt1 hInt2, integral_sub hInt3 hInt4, h1, h2]
    abel
  obtain ⟨hH2, hHBand, hHSlope, hHCurve, hHEq, hHRamp⟩ :=
    hRegCut hM (hSmall.trans (min_le_right _ _)) hb4 hBand hDeriv
  let H := normalizedHeight bSharp 0
  have hb0Pos : 0 < b 0 := hbPos 0
  have hbSharpCont : Continuous bSharp := by
    have hEqB : bSharp = fun z => b 0 * H (z / b 0) := by
      funext z
      dsimp only [H, normalizedHeight, bSharp]
      rw [localizedRadius_zero, zero_add, mul_div_cancel₀ _ hb0Pos.ne', mul_div_cancel₀ _ hb0Pos.ne']
    rw [hEqB]
    exact continuous_const.mul (hH2.continuous.comp (continuous_id.div_const (b 0)))
  have hTractSharp_U₁ (ψ : Cartesian → Cartesian) (hψ : ContDiff ℝ 1 ψ)
      (hSupp : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-(M / 2)) (M / 2) ∧ ∀ x, x 2 ∉ K → ψ x = 0) :
      (∫ x in U₁, frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing b ψ := by
    obtain ⟨Ks, hKs, hKsSub, hZero⟩ := hSupp
    have hTubeTest : IsTubeTest ψ := ⟨hψ, M / 2, fun x hx => hZero x fun hMem => by
      have hIoo := hKsSub hMem
      exact not_lt_of_ge hx (abs_lt.mpr hIoo)⟩
    have hWallEq : capillaryWallPairing bSharp ψ = capillaryWallPairing b ψ := by
      dsimp only [capillaryWallPairing]
      congr 1
      ext z
      by_cases hz : z ∈ Ks
      · have hzM : |z| < M / 2 := abs_lt.mpr (hKsSub hz)
        refine intervalIntegral.integral_congr fun θ _ => ?_
        obtain ⟨hP, hN, hC⟩ := localized_wall_geometry (b := b) (θ := θ) hMpos hzM
        have hHere := localizedRadius_eventuallyEq hMpos b hzM
        have hB : bSharp z = b z := hHere.self_of_nhds
        have hNF : normalFactor bSharp z = normalFactor b z := by
          simp only [normalFactor]
          rw [hHere.deriv_eq]
        rw [hC, hP, hN, hB, hNF]
      · have hL : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            graphCurvature bSharp z * ⟪wallNormal bSharp θ z, ψ (wallParam bSharp θ z)⟫_ℝ *
              (bSharp z * normalFactor bSharp z)) = 0 := by
          have hZ (θ : ℝ) : ψ (wallParam bSharp θ z) = 0 := hZero _ (by simpa [wallParam] using hz)
          simp [hZ]
        have hR : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            graphCurvature b z * ⟪wallNormal b θ z, ψ (wallParam b θ z)⟫_ℝ *
              (b z * normalFactor b z)) = 0 := by
          have hZ (θ : ℝ) : ψ (wallParam b θ z) = 0 := hZero _ (by simpa [wallParam] using hz)
          simp [hZ]
        rw [hL, hR]
    have hIntDom : (∫ x in graphTube bSharp, frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x)) =
        ∫ x in U₁, frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x) := by
      have hOpenOut : IsOpen {x : Cartesian | x 2 ∉ Ks} :=
        hKs.isClosed.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hInd : (graphTube bSharp).indicator (fun x => frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x)) =
          S₁.indicator (fun x => frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x)) := by
        funext x
        by_cases hxS : x ∈ S₁
        · rw [indicator_of_mem (hSubS₁B hxS), indicator_of_mem hxS]
        · have hxNotG : x ∉ graphTube bSharp ∨ x 2 ∉ J₁ := by
            by_cases hx2 : x 2 ∈ J₁
            · left
              intro hxG
              apply hxS
              rw [hS₁EqSharp]
              exact ⟨hx2, hxG⟩
            · exact Or.inr hx2
          rcases hxNotG with hxNotG | hxNotJ
          · rw [indicator_of_notMem hxNotG, indicator_of_notMem hxS]
          · have hxNotK : x 2 ∉ Ks := fun hMem => hxNotJ ⟨(hKsSub hMem).1.le, (hKsSub hMem).2.le⟩
            have hNear : ψ =ᶠ[𝓝 x] 0 := by
              filter_upwards [hOpenOut.mem_nhds hxNotK] with y hy
              exact hZero y hy
            have hF0 : fderiv ℝ ψ x = 0 := by
              rw [hNear.fderiv_eq]
              change fderiv ℝ (fun _ => (0 : Cartesian)) x = 0
              simp
            rw [indicator_of_notMem hxS]
            dsimp only [Set.indicator]
            split_ifs with hxG <;> simp [frobeniusPairing, hF0]
      dsimp only [S₁, J₁] at hInd ⊢
      rw [← integral_indicator (isOpen_graphTube hbSharpCont).measurableSet, hInd,
        integral_indicator hS₁Meas]
      dsimp only [U₁]
      rw [← volume_restrict_rampSlab_Icc_eq_Ioo b hb4.continuous.measurable]
    rw [← hIntDom, hFix.weakTraction ψ hTubeTest, hWallEq]
  have hSubU₁ : U₁ ⊆ S₁ := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
  have hpL2_U₁ : MemLp p 2 (volume.restrict U₁) := hpL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)
  have hAL2_U₁ : MemLp A 2 (volume.restrict U₁) := hAL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)
  have hpSharpL2_U₁ : MemLp pSharp 2 (volume.restrict U₁) := hpSharpL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)
  have hASharpL2_U₁ : MemLp ASharp 2 (volume.restrict U₁) := hASharpL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)
  have hqL2_U₁ : MemLp q 2 (volume.restrict U₁) := hpL2_U₁.sub hpSharpL2_U₁
  have hDL2_U₁ : MemLp D 2 (volume.restrict U₁) := hAL2_U₁.sub hASharpL2_U₁
  have hDiffSmoothZero (ψ : Cartesian → Cartesian) (hψ : ContDiff ℝ 1 ψ)
      (hSupp : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-(M / 2)) (M / 2) ∧ ∀ x, x 2 ∉ K → ψ x = 0) :
      (∫ x in U₁, frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) = 0 := by
    have h1 : (∫ x in U₁, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing b ψ := by
      have h1_icc := window_weak_stokes_identity (Z := Z) (c := c) S hρ hMpos hψ hSupp
      dsimp only at h1_icc
      rw [volume_restrict_rampSlab_Icc_eq_Ioo _ hb4.continuous.measurable] at h1_icc
      exact h1_icc
    have h2 := hTractSharp_U₁ ψ hψ hSupp
    have hDψ : MemLp (fderiv ℝ ψ) 2 (volume.restrict U₁) := by
      obtain ⟨CD, hCD⟩ := hS₁Comp.exists_bound_of_continuousOn
        ((hψ.continuous_fderiv (by simp)).continuousOn (s := closure S₁))
      have hFinU₁ : volume U₁ < ⊤ := lt_of_le_of_lt (measure_mono hSubU₁) hS₁Fin
      have : IsFiniteMeasure (volume.restrict U₁) := isFiniteMeasure_restrict.mpr hFinU₁.ne
      exact MemLp.of_bound ((hψ.continuous_fderiv (by simp)).aestronglyMeasurable) (max CD 0)
        ((ae_restrict_iff' (isOpen_rampSlab_Ioo hb4.continuous _ _).measurableSet).mpr
          (Eventually.of_forall fun x hx => (hCD x (subset_closure (hSubU₁ hx))).trans (le_max_left _ _)))
    have hInt1 := integrable_frobeniusPairing (memLp_stress_of_memLp hpL2_U₁ hAL2_U₁) hDψ
    have hInt2 := integrable_frobeniusPairing (memLp_stress_of_memLp hpSharpL2_U₁ hASharpL2_U₁) hDψ
    have hSubPair (x : Cartesian) :
        frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x) =
          frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x) -
            frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x) := by
      have hSt : stress 1 (q x) (D x) = stress 1 (p x) (A x) - stress 1 (pSharp x) (ASharp x) := by
        simpa [q, D] using stress_sub 1 (p x) (pSharp x) (A x) (ASharp x)
      rw [hSt]
      simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    simp_rw [hSubPair]
    rw [integral_sub hInt1 hInt2, h1, h2, sub_self]
  have hEndU₁ : EndSupportedWeakTraction U₁ (-(M / 2)) (M / 2) q D :=
    endSupportedWeakTraction_of_smooth_zero (hb4.of_le (by norm_num)) hbPos
      (by linarith only [hM] : -(M / 2) < M / 2) hqL2_U₁ hDL2_U₁ hDiffSmoothZero
  have hEndS₁ : EndSupportedWeakTraction S₁ (-(M / 2)) (M / 2) q D := by
    intro φ B hWφ hφL2 hBL2 hSupp
    dsimp only [S₁, J₁, U₁] at hφL2 hBL2 ⊢
    rw [volume_restrict_rampSlab_Icc_eq_Ioo b hb4.continuous.measurable] at hφL2 hBL2 ⊢
    exact hEndU₁ φ B (weakDerivative_restrict hSubU₁ hWφ) hφL2 hBL2 hSupp
  have hRot_d1 : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict S₁, d (rotateCartesian φ x) = rotateCartesian φ (d x) := by
    intro φ
    have h1 : ∀ᵐ x ∂volume.restrict S₁, u (rotateCartesian φ x) = rotateCartesian φ (u x) :=
      (ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx => hRot φ x (hSubS₁G hx))
    have h2 : ∀ᵐ x ∂volume.restrict S₁, uSharp (rotateCartesian φ x) = rotateCartesian φ (uSharp x) :=
      ae_restrict_of_ae_restrict_of_subset hSubS₁B (hFix.axisymmetric φ)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [d, hx1, hx2]
    ext i
    fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply] <;> ring
  have hNoSwirl_d1 : ∀ᵐ x ∂volume.restrict S₁, -x 1 * d x 0 + x 0 * d x 1 = 0 := by
    have h1 : ∀ᵐ x ∂volume.restrict S₁, -x 1 * u x 0 + x 0 * u x 1 = 0 :=
      (ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx => hSwirl x (hSubS₁G hx))
    have h2 : ∀ᵐ x ∂volume.restrict S₁, -x 1 * uSharp x 0 + x 0 * uSharp x 1 = 0 :=
      ae_restrict_of_ae_restrict_of_subset hSubS₁B hFix.swirlFree
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [d, PiLp.sub_apply]
    linarith only [hx1, hx2]
  have hDiv_D1 : ∀ᵐ x ∂volume.restrict S₁, divergenceOf (D x) = 0 := by
    have h1 : ∀ᵐ x ∂volume.restrict S₁, divergenceOf (A x) = 0 :=
      (ae_restrict_iff' hS₁Meas).mpr (Eventually.of_forall fun x hx => hDiv x (hSubS₁G hx))
    have h2 : ∀ᵐ x ∂volume.restrict S₁, divergenceOf (ASharp x) = 0 :=
      ae_restrict_of_ae_restrict_of_subset hSubS₁B hFix.divergenceFree
    filter_upwards [h1, h2] with x hx1 hx2
    change divergenceOf (A x - ASharp x) = 0
    have hSub : divergenceOf (A x - ASharp x) = divergenceOf (A x) - divergenceOf (ASharp x) := by
      simp [divergenceOf, Finset.sum_sub_distrib]
    rw [hSub, hx1, hx2, sub_self]
  have hForce_1 : ∀ᵐ z ∂volume.restrict J₁,
      (∫ y in Metric.ball (0 : Transverse) (b z), stressColumn q D (sectionPoint y z) 2) = 0 := by
    have hStSharpInt : IntegrableOn (fun x => stressColumn pSharp ASharp x 2) S₁ := by
      have hStL2 := memLp_stress_of_memLp hpSharpL2_1 hASharpL2_1
      let Lproj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
          (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      have hColL2 : MemLp (fun x => stressColumn pSharp ASharp x 2) 2 (volume.restrict S₁) :=
        clm_comp_memLp Lproj hStL2
      exact hColL2.integrable (by norm_num)
    have hSliceInt : ∀ᵐ z ∂volume.restrict J₁,
        IntegrableOn (fun y : Transverse => stressColumn pSharp ASharp (sectionPoint y z) 2)
          (Metric.ball 0 (b z)) := by
      let Split := cartesianSplit 2
      have hMP := measurePreserving_cartesianSplit 2
      let f : Transverse × ℝ → ℝ := fun q =>
        if ‖q.1‖ < b q.2 then stressColumn pSharp ASharp (sectionPoint q.1 q.2) 2 else 0
      have hSplitEq (y : Transverse) (z : ℝ) : Split.symm (y, z) = sectionPoint y z := by
        rw [cartesianSplit_symm_apply]
        ext i
        fin_cases i <;> rfl
      have hSplitApply (x : Cartesian) : Split x = (WithLp.toLp 2 ![x 0, x 1], x 2) := by
        apply Split.symm.injective
        rw [Split.symm_apply_apply, hSplitEq]
        ext i
        fin_cases i <;> rfl
      have hIntSplit : Integrable (fun q : Transverse × ℝ => f q)
          ((volume : Measure Transverse).prod (volume.restrict J₁)) := by
        have : IsFiniteMeasure (volume.restrict J₁) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
        have hIntV : Integrable (S₁.indicator (fun x => stressColumn pSharp ASharp x 2)) volume :=
          (integrable_indicator_iff hS₁Meas).mpr hStSharpInt
        have hIntProd : Integrable (fun q : Transverse × ℝ => if q.2 ∈ J₁ then f q else 0)
            ((volume : Measure Transverse).prod volume) := by
          have hEqInd : (fun x => S₁.indicator (fun x => stressColumn pSharp ASharp x 2) x) =
              fun x => (if (Split x).2 ∈ J₁ then f (Split x) else 0) := by
            funext x
            have hxS : x ∈ S₁ ↔ (Split x).2 ∈ J₁ ∧ ‖(Split x).1‖ < b (Split x).2 := by
              change (x 2 ∈ J₁ ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2)) ↔ _
              rw [hSplitApply]
            have hxSec : sectionPoint (Split x).1 (Split x).2 = x := by
              rw [← hSplitEq, Split.symm_apply_apply]
            by_cases hx1 : x ∈ S₁
            · rw [indicator_of_mem hx1]
              have hS := hxS.mp hx1
              simp [f, hS.1, hS.2, hxSec]
            · rw [indicator_of_notMem hx1]
              by_cases hx2 : (Split x).2 ∈ J₁
              · have hNotR : ¬ ‖(Split x).1‖ < b (Split x).2 := fun hlt => hx1 (hxS.mpr ⟨hx2, hlt⟩)
                simp [f, hx2, hNotR]
              · simp [hx2]
          exact (hMP.integrable_comp_emb Split.toHomeomorph.measurableEmbedding).mp
            (by
              change Integrable (fun x => if (Split x).2 ∈ J₁ then f (Split x) else 0) volume
              rw [← hEqInd]
              exact hIntV)
        have hRest : ((volume : Measure Transverse).prod (volume.restrict J₁)) =
            ((volume : Measure Transverse).prod volume).restrict (univ ×ˢ J₁) := by
          conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Transverse))]
          rw [Measure.prod_restrict]
        rw [hRest]
        refine (hIntProd.integrableOn.mono_set (subset_univ _)).congr_fun
          (fun q hq => by simp [hq.2]) (MeasurableSet.univ.prod measurableSet_Icc)
      filter_upwards [hIntSplit.prod_left_ae] with z hz
      exact hz.integrableOn.congr_fun (fun y hy => by
        have hyN : ‖y‖ < b z := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [f, hyN]) measurableSet_ball
    have hAeIoo : ∀ᵐ z ∂volume.restrict J₁, |z| < M / 2 := by
      have hEq : volume.restrict J₁ = volume.restrict (Ioo (-(M / 2)) (M / 2)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      rw [hEq]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun z hz => abs_lt.mpr hz)
    filter_upwards [hSliceInt, ae_restrict_of_ae hFix.force, hAeIoo] with z hzInt hzForce hzAbs
    have ⟨hTot, hIntU⟩ := window_axialForce_eq (Z := Z) S hρ z
    have hForceSharp : totalAxialForce bSharp pSharp ASharp z = Real.pi * (S.tension / ρ) := hzForce
    exact difference_diskStressFlux_eq_zero hMpos hzAbs hIntU hzInt hTot hForceSharp
  let R := b 0
  have hRPos : 0 < R := hbPos 0
  have hRBand : R ∈ Icc (1 / 2 : ℝ) 2 := hBand 0 (by simpa only [abs_zero] using hMpos.le)
  have hDil := homogeneousPair_radiusDilation hRPos hb4.continuous.measurable hWD_d1
    hdL2_1 hqL2_1 hDL2_1 hRot_d1 hNoSwirl_d1 hDiv_D1 hForce_1 hEndS₁
  rcases hDil with ⟨hWD_H, hW_H, hP_H, hD_H, hRot_H, hNoSwirl_H, hDiv_H, hForce_H, hEnd_H⟩
  let H₀ (z : ℝ) := b (R * z) / R
  have hH₀Eq : H = fun z => bSharp (R * z) / R := by
    funext z
    dsimp only [H, normalizedHeight, bSharp, R]
    rw [localizedRadius_zero, zero_add]
  let JR := Icc (-(M / 2) / R) ((M / 2) / R)
  have hJR_eq : JR = Icc (-(M / 2 / R)) (M / 2 / R) := by
    dsimp only [JR]
    rw [neg_div]
  have hRampEq : rampSlab H JR = rampSlab H₀ JR := by
    rw [hJR_eq]
    dsimp only [H, bSharp, R]
    have hRHS : H₀ = fun z => normalizedHeight b 0 z := by
      funext z
      dsimp only [H₀, normalizedHeight]
      rw [zero_add]
    rw [hRHS]
    exact hHRamp
  have hHMeas : Measurable H := hH2.continuous.measurable
  have hDecay := hC2 H (-(M / 2 / R)) (M / 2 / R) hH2 hHBand hHSlope hHCurve
    (fun x => d (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))
    (fun x => R * q (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))
    (fun x => R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))
  have hC2Applied : ∀ d_step, 1 ≤ d_step → d_step ≤ ((M / 2 / R) - (-(M / 2 / R))) / 2 →
      energy H (fun x => strainDensity (R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x)))
        (-(M / 2 / R)) (M / 2 / R) d_step ≤
        θ ^ ⌊(d_step - 1) / 3⌋ *
          energy H (fun x => strainDensity (R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x)))
            (-(M / 2 / R)) (M / 2 / R) 0 := by
    have hDilEq (x : Cartesian) :
        AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x = R • x := by
      simp [AppA.Lemma01Dilation.dilation]
    have hNegDiv : -(M / 2) / R = -(M / 2 / R) := neg_div _ _
    have hRamp : rampSlab (fun z => radiusFrame (liftCircle L S.h) Z ρ (R * z) / R)
        (Icc (-(M / 2 / R)) (M / 2 / R)) =
        Lemma02Statement.tubeSegment H (-(M / 2 / R)) (M / 2 / R) := by
      change rampSlab H₀ (Icc (-(M / 2 / R)) (M / 2 / R)) = _
      rw [← hJR_eq, ← hRampEq, Lemma02Statement.tubeSegment, hJR_eq]
    refine hDecay ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [Function.comp_def, hNegDiv, hRamp, hDilEq] using hWD_H
    · simpa only [Function.comp_def, hNegDiv, hRamp, hDilEq] using hW_H
    · simpa only [hNegDiv, hRamp, hDilEq] using hD_H
    · simpa only [hNegDiv, hRamp, hDilEq] using hP_H
    · simpa only [Function.comp_def, hNegDiv, hRamp, hDilEq] using hRot_H
    · simpa only [Function.comp_def, hNegDiv, hRamp, hDilEq] using hNoSwirl_H
    · simpa only [hNegDiv, hRamp, hDilEq] using hDiv_H
    · simpa only [hRamp, hNegDiv, hDilEq] using hEnd_H
    · have hForce_H' : ∀ᵐ (z : ℝ) ∂volume.restrict (Icc (-(M / 2 / R)) (M / 2 / R)),
          ∫ (y : Transverse) in Metric.ball 0 (H z),
            (stressColumn (fun x => R * q (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))
              (fun x => R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))
              (sectionPoint y z) : Cartesian) 2 = 0 := by
        rw [← hNegDiv]
        filter_upwards [ae_restrict_mem measurableSet_Icc, hForce_H] with z hz hzF
        have hz' : z ∈ Icc (-(M / 2 / R)) (M / 2 / R) := by rw [← hNegDiv]; exact hz
        have hHz : H z = b (R * z) / R := by
          dsimp only [H, bSharp]
          rw [hHEq hz']
          dsimp only [normalizedHeight, R]
          rw [zero_add]
        simpa only [hHz, hDilEq] using hzF
      exact hForce_H'
  have hQuarterDil := sqrt_strain_energy_quarterWindow_le ⟨hθ0, hθ1⟩ hM hRPos hRBand.2 hC2Applied
  have hQuarterSub : rampSlab H (Icc (-(M / 4 / R)) (M / 4 / R)) =
      rampSlab H₀ (Icc (-(M / 4) / R) ((M / 4) / R)) := by
    have hHalfQ : M / 4 / R ≤ M / 2 / R :=
      div_le_div_of_nonneg_right (by linarith only [hM]) hRPos.le
    have hSub : Icc (-(M / 4 / R)) (M / 4 / R) ⊆ Icc (-(M / 2 / R)) (M / 2 / R) := fun z hz =>
      ⟨by linarith only [hz.1, hHalfQ], by linarith only [hz.2, hHalfQ]⟩
    ext x
    change (x 2 ∈ Icc (-(M / 4 / R)) (M / 4 / R) ∧
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < H (x 2)) ↔
      (x 2 ∈ Icc (-(M / 4) / R) ((M / 4) / R) ∧
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < H₀ (x 2))
    rw [neg_div]
    by_cases hx : x 2 ∈ Icc (-(M / 4 / R)) (M / 4 / R)
    · have hOn := hHEq (hSub hx)
      have hH0 : H₀ (x 2) = normalizedHeight b 0 (x 2) := by
        dsimp only [H₀, R, normalizedHeight]
        rw [zero_add]
      dsimp only [H, bSharp]
      rw [hOn, ← hH0]
    · simp [hx]
  have hScaleQuarter := strainEnergy_radiusDilation hRPos hb4.continuous.measurable D
    (a := -(M / 4)) (b := M / 4) (d := 0)
  have hScaleHalf := strainEnergy_radiusDilation hRPos hb4.continuous.measurable D
    (a := -(M / 2)) (b := M / 2) (d := 0)
  simp only [energy, zero_div, add_zero, sub_zero] at hScaleQuarter hScaleHalf
  rw [← hQuarterSub] at hScaleQuarter
  change (∫ x in rampSlab H₀ JR, _) = _ at hScaleHalf
  rw [← hRampEq, hJR_eq] at hScaleHalf
  have hDStrainInt : IntegrableOn (fun x => strainDensity (D x)) S₁ := by
    have hSqInt : Integrable (fun x => ‖D x‖ ^ 2) (volume.restrict S₁) :=
      (hDL2_1.norm.integrable_mul hDL2_1.norm).congr (Eventually.of_forall fun x => by simp [sq])
    have hDom : Integrable (fun x => 3 * ‖D x‖ ^ 2) (volume.restrict S₁) := hSqInt.const_mul 3
    let Adj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
    refine hDom.mono' ?_ (Eventually.of_forall fun x => ?_)
    · change AEStronglyMeasurable (fun x => ∑ j : Fin 3, ‖strain (D x) (EuclideanSpace.single j 1)‖ ^ 2)
        (volume.restrict S₁)
      have hTermMeas (j : Fin 3) : AEStronglyMeasurable
          (fun x => ‖strain (D x) (EuclideanSpace.single j 1)‖ ^ 2) (volume.restrict S₁) := by
        let evalJ : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
          ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)
        let Strain1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
          (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + Adj)
        have hStrainMeas : AEStronglyMeasurable (fun x => strain (D x)) (volume.restrict S₁) := by
          have hEq : (fun x => strain (D x)) = fun x => Strain1 (D x) := by
            funext x; ext v i; simp [Strain1, Adj, strain]
          rw [hEq]
          exact Strain1.continuous.comp_aestronglyMeasurable hDL2_1.aestronglyMeasurable
        exact (evalJ.continuous.comp_aestronglyMeasurable hStrainMeas).norm.pow 2
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => hTermMeas j
    · rw [Real.norm_of_nonneg (strainDensity_nonneg _)]
      calc
        strainDensity (D x) ≤ gradientDensity (D x) := strainDensity_le_gradientDensity (D x)
        _ = ∑ j : Fin 3, ‖D x (EuclideanSpace.single j 1)‖ ^ 2 := rfl
        _ ≤ ∑ _j : Fin 3, ‖D x‖ ^ 2 := Finset.sum_le_sum fun j _ => by
            have hN : ‖D x (EuclideanSpace.single j 1)‖ ≤ ‖D x‖ := by
              simpa using (D x).le_opNorm (EuclideanSpace.single j 1)
            exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hN
        _ = 3 * ‖D x‖ ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
  have hRampUniv : rampSlab bSharp univ = graphTube bSharp :=
    Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨trivial, hx⟩⟩
  have hSharpInt : IntegrableOn (fun x => strainDensity (ASharp x - U)) (rampSlab bSharp univ) := by
    rw [hRampUniv]
    change Integrable (fun x => ∑ j : Fin 3, ‖strain (ASharp x - U) (EuclideanSpace.single j 1)‖ ^ 2)
      (volume.restrict (graphTube bSharp))
    refine integrable_finsetSum _ fun j _ => ?_
    let evalJ : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
      ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)
    have hCol : MemLp (fun x => strain (ASharp x - U) (EuclideanSpace.single j 1)) 2
        (volume.restrict (graphTube bSharp)) :=
      clm_comp_memLp evalJ hFix.strainL2
    exact (hCol.norm.integrable_mul hCol.norm).congr (Eventually.of_forall fun x => by simp [sq])
  have hSharpLe : (∫ x in rampSlab bSharp univ, strainDensity (ASharp x - U)) ≤
      C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2 := by
    rw [hRampUniv]
    have h1 : Real.sqrt (∫ x in graphTube bSharp, strainDensity (ASharp x - U)) ≤
        C_cap * (1 + K) * M ^ ((5 : ℝ) / 2) * ε := by
      refine hEnergySharp.trans ?_
      have hMNonneg : 0 ≤ M ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hMpos.le _
      have hTK : 1 + |S.tension / ρ| ≤ 1 + K := by linarith only [hTen]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTK hCcap0) hMNonneg) hε.le
    have hSq : (Real.sqrt (∫ x in graphTube bSharp, strainDensity (ASharp x - U))) ^ 2 ≤
        (C_cap * (1 + K) * M ^ ((5 : ℝ) / 2) * ε) ^ 2 :=
      sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity) |>.mpr h1
    rw [Real.sq_sqrt (integral_nonneg fun x => strainDensity_nonneg _)] at hSq
    have hPow5 : (M ^ ((5 : ℝ) / 2)) ^ 2 = M ^ 5 := by
      rw [← Real.rpow_natCast M 5, ← Real.rpow_natCast (M ^ ((5 : ℝ) / 2)) 2,
        ← Real.rpow_mul hMpos.le]
      norm_num
    calc
      (∫ x in graphTube bSharp, strainDensity (ASharp x - U))
        ≤ (C_cap * (1 + K) * M ^ ((5 : ℝ) / 2) * ε) ^ 2 := hSq
      _ = C_cap ^ 2 * (1 + K) ^ 2 * (M ^ ((5 : ℝ) / 2)) ^ 2 * ε ^ 2 := by ring
      _ = C_cap ^ 2 * (1 + K) ^ 2 * M ^ 5 * ε ^ 2 := by rw [hPow5]
  have hSubΩS₁ : Ω ⊆ S₁ := fun _ hx => ⟨⟨by linarith only [hM, hx.1.1], by linarith only [hM, hx.1.2]⟩, hx.2⟩
  have hSubΩU₁ : Ω ⊆ U₁ := fun _ hx => ⟨⟨by linarith only [hM, hx.1.1], by linarith only [hM, hx.1.2]⟩, hx.2⟩
  have hOmegaMeas : MeasurableSet Ω := (isOpen_rampSlab_Ioo hb4.continuous _ _).measurableSet
  have hOmegaIcc : (volume : Measure Cartesian).restrict Ω =
      (volume : Measure Cartesian).restrict (rampSlab b (Icc (-(M / 4)) (M / 4))) :=
    (volume_restrict_rampSlab_Icc_eq_Ioo b hb4.continuous.measurable (-(M / 4)) (M / 4)).symm
  have hQuarterOmega : (∫ x in rampSlab H (Icc (-(M / 4 / R)) (M / 4 / R)),
      strainDensity (R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))) =
      R⁻¹ * ∫ x in Ω, strainDensity (D x) := by
    rw [hScaleQuarter]; dsimp only [b] at hOmegaIcc; rw [hOmegaIcc]
  have hHalfS₁ : (∫ x in rampSlab H (Icc (-(M / 2 / R)) (M / 2 / R)),
      strainDensity (R • D (AppA.Lemma01Dilation.dilation (0 : Cartesian) R hRPos.ne' x))) =
      R⁻¹ * ∫ x in S₁, strainDensity (D x) := hScaleHalf
  have hMul : Real.sqrt (R⁻¹ * ∫ x in Ω, strainDensity (D x)) ≤
      θ ^ (-(2 / 3 : ℝ)) * Real.exp (-localizationDecayRate θ * M) *
        Real.sqrt (R⁻¹ * ∫ x in S₁, strainDensity (D x)) := by
    simpa only [hQuarterOmega, hHalfS₁] using hQuarterDil
  have hSqrtQuarter : Real.sqrt (∫ x in Ω, strainDensity (D x)) ≤
      C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
        Real.exp (-localizationDecayRate θ * M) * ε :=
    quarterWindow_energy_algebra hM hε.le hKE hK hCcap0 hθ0.le hRPos
      hWinInt.1 hWinInt.2 hSharpInt hSharpLe hDStrainInt hMul
  have hWD_uU₁ : WeakDerivative volume U₁ u A :=
    weakDerivative_restrict (fun _ hx => hx.2)
      (weakDerivative_congr
        (weakDerivative_of_contDiffOn (isOpen_graphTube hb4.continuous) (hu2.of_le (by norm_num)))
        EventuallyEq.rfl ((ae_restrict_iff' (isOpen_graphTube hb4.continuous).measurableSet).mpr
          (Eventually.of_forall fun x hx => (hDerivOpen x hx).1)))
  have hWD_sharpU₁ : WeakDerivative volume U₁ uSharp ASharp :=
    weakDerivative_restrict (fun _ hx => hSubS₁B (hSubU₁ hx)) hFix.weakGradient
  have hRot_uU₁ : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict U₁, u (rotateCartesian φ x) = rotateCartesian φ (u x) :=
    fun φ => (ae_restrict_iff' (isOpen_rampSlab_Ioo hb4.continuous _ _).measurableSet).mpr
      (Eventually.of_forall fun x hx => hRot φ x hx.2)
  have hRot_sharpU₁ : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict U₁,
      uSharp (rotateCartesian φ x) = rotateCartesian φ (uSharp x) :=
    fun φ => ae_restrict_of_ae_restrict_of_subset (fun _ hx => hSubS₁B (hSubU₁ hx)) (hFix.axisymmetric φ)
  have hRotP_U₁ : ∀ θA : Real.Angle, (fun x => p (rotation θA x)) =ᵐ[volume.restrict U₁] p :=
    ae_rotation_invariant_pressure_of_weakTraction (hb4.of_le (by norm_num)) hbPos
      (by linarith only [hM] : -(M / 2) < M / 2) hWD_uU₁
      (huL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)) hAL2_U₁ hpL2_U₁ hRot_uU₁
      fun ψ hψ hSupp => by
        have h1_icc := window_weak_stokes_identity (Z := Z) (c := c) S hρ hMpos hψ hSupp
        dsimp only at h1_icc
        rw [volume_restrict_rampSlab_Icc_eq_Ioo _ hb4.continuous.measurable] at h1_icc
        exact h1_icc
  have hRotPSharp_U₁ : ∀ θA : Real.Angle, (fun x => pSharp (rotation θA x)) =ᵐ[volume.restrict U₁] pSharp :=
    ae_rotation_invariant_pressure_of_weakTraction (hb4.of_le (by norm_num)) hbPos
      (by linarith only [hM] : -(M / 2) < M / 2) hWD_sharpU₁
      (huSharpL2_1.mono_measure (Measure.restrict_mono hSubU₁ le_rfl)) hASharpL2_U₁ hpSharpL2_U₁
      hRot_sharpU₁ hTractSharp_U₁
  have hRotQ_Ω : ∀ θA : Real.Angle, (fun x => q (rotation θA x)) =ᵐ[volume.restrict Ω] q := by
    intro θA
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSubΩU₁ (hRotP_U₁ θA),
      ae_restrict_of_ae_restrict_of_subset hSubΩU₁ (hRotPSharp_U₁ θA)] with x h1 h2
    simp only [q, h1, h2]
  have hdL2_Ω : MemLp d 2 (volume.restrict Ω) := hdL2_1.mono_measure (Measure.restrict_mono hSubΩS₁ le_rfl)
  have hDL2_Ω : MemLp D 2 (volume.restrict Ω) := hDL2_1.mono_measure (Measure.restrict_mono hSubΩS₁ le_rfl)
  have hqL2_Ω : MemLp q 2 (volume.restrict Ω) := hqL2_1.mono_measure (Measure.restrict_mono hSubΩS₁ le_rfl)
  have hEndΩ : EndSupportedWeakTraction Ω (-(M / 4)) (M / 4) q D := by
    refine endSupportedWeakTraction_of_smooth_zero (hb4.of_le (by norm_num)) hbPos
      (by linarith only [hM] : -(M / 4) < M / 4) hqL2_Ω hDL2_Ω fun ψ hψ ⟨Kψ, hKψ, hKψSub, hZeroψ⟩ => ?_
    have hKψSub' : Kψ ⊆ Ioo (-(M / 2)) (M / 2) := fun z hz =>
      ⟨by linarith only [hM, (hKψSub hz).1], by linarith only [hM, (hKψSub hz).2]⟩
    have hEqInt : (∫ x in Ω, frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) =
        ∫ x in U₁, frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x) := by
      have hOpenOut : IsOpen {x : Cartesian | x 2 ∉ Kψ} :=
        hKψ.isClosed.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hInd : Ω.indicator (fun x => frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) =
          U₁.indicator (fun x => frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) := by
        funext x
        by_cases hxΩ : x ∈ Ω
        · rw [indicator_of_mem hxΩ, indicator_of_mem (hSubΩU₁ hxΩ)]
        · by_cases hxU₁ : x ∈ U₁
          · have hxNotK : x 2 ∉ Kψ := fun hMem => hxΩ ⟨hKψSub hMem, hxU₁.2⟩
            have hNear : ψ =ᶠ[𝓝 x] 0 := by
              filter_upwards [hOpenOut.mem_nhds hxNotK] with y hy
              exact hZeroψ y hy
            have hF0 : fderiv ℝ ψ x = 0 := by
              rw [hNear.fderiv_eq]
              change fderiv ℝ (fun _ => (0 : Cartesian)) x = 0
              simp
            rw [indicator_of_notMem hxΩ]
            dsimp only [Set.indicator]
            split_ifs
            simp [frobeniusPairing, hF0]
          · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxU₁]
      rw [← integral_indicator hOmegaMeas, hInd,
        integral_indicator (isOpen_rampSlab_Ioo hb4.continuous _ _).measurableSet]
    rw [hEqInt]
    exact hDiffSmoothZero ψ hψ ⟨Kψ, hKψ, hKψSub', hZeroψ⟩
  refine ⟨ASharp, pSharp, hFix, hContSharp, weakDerivative_restrict hSubΩS₁ hWD_d1,
    hdL2_Ω, hDL2_Ω, hqL2_Ω, fun φ => ae_restrict_of_ae_restrict_of_subset hSubΩS₁ (hRot_d1 φ),
    ae_restrict_of_ae_restrict_of_subset hSubΩS₁ hNoSwirl_d1,
    ae_restrict_of_ae_restrict_of_subset hSubΩS₁ hDiv_D1,
    hRotQ_Ω, hEndΩ, hDStrainInt.mono_set hSubΩS₁, hSqrtQuarter⟩

end

end DropFormation.Manuscript.AppC.Lemma06WindowWeak
