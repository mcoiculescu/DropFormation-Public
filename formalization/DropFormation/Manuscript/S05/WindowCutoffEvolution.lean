import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppC.Lemma05DistributionDilation
import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.S05.Theorem02WindowInterpolation
import DropFormation.Manuscript.S05.WindowAffineMixedJet
import DropFormation.Manuscript.S05.WindowBackwardEvolution
import DropFormation.Manuscript.S05.WindowCutoffBudget
import DropFormation.Manuscript.S05.WindowCutoffHolder
import DropFormation.Manuscript.S05.WindowCutoffWeights
import DropFormation.Manuscript.S05.WindowCylinderParameters
import DropFormation.Manuscript.S05.WindowDilationEquation
import DropFormation.Manuscript.S05.WindowForcingDecay
import DropFormation.Manuscript.S05.WindowJointSpatialJet
import DropFormation.Manuscript.S05.WindowNinthCutoffSplit
import DropFormation.Manuscript.S05.WindowRealCommutator
import DropFormation.Manuscript.S05.WindowShapeForcing
import DropFormation.Manuscript.S05.WindowTimeLipschitz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The dilated cutoff evolution on characteristic windows

On each characteristic window `(t₀, z₀)` of a moving-window family, the cutoff
state `z(r, x) = ψ(r) φ(x) ∂_ζ^9 (localizedRadius M (b r)) (scale r * x)`
is jointly measurable, continuous and bounded in space on `[s₀, 0]`, supported
in `[-2, 2]`, Lipschitz in time, and satisfies the dilated cylinder evolution
equation almost everywhere on `[s₀, 0]` with forcing bounded in `C^{α/2}(ℝ)` at
the `5/6`-interpolation order. Applying `WindowBackwardEvolution` yields the
compact-frequency Duhamel identity between `s₀` and `0`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.S05.WindowCutoffEvolution

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff FourierTransform NNReal SchwartzMap Topology
open AppC.Lemma04AngularKernelBounds AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput
open AppC.Lemma04RealMultiplier AppC.Lemma04SchwartzApproximation AppC.Lemma04Strip
open AppC.Lemma05CylinderPropagator AppC.Lemma05CylinderSymbol AppC.Lemma05Dilation
open AppC.Lemma05DistributionDilation AppC.Lemma06Cutoff AppC.Lemma06Statement
open AppC.WindowSetting S06.Prop01HolderCalculus
open Theorem02FirstContact Theorem02InductionQuantity Theorem02WindowHypotheses
open Theorem02WindowInterpolation WindowAffineMixedJet WindowBackwardEvolution
open WindowCutoffBudget WindowCutoffHolder WindowCutoffWeights WindowDilationEquation
open WindowJointSpatialJet WindowNinthCutoffSplit WindowRealCommutator WindowShapeForcing
open WindowTerminalDerivative WindowTimeLipschitz

noncomputable section

/-! ### Smooth compactly supported unit mollifier and explicit dilated action -/

private theorem contDiff_iteratedDeriv_nat {f : ℝ → ℝ} {n k : ℕ}
    (hf : ContDiff ℝ (n + k : ℕ) f) : ContDiff ℝ n (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have h1 : ContDiff ℝ ((n + 1 : ℕ) + k : ℕ) f := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hf
      exact (contDiff_succ_iff_deriv.mp (ih h1)).2.2

private theorem hasCompactSupport_windowCutoff_self {m : ℝ} (hm : 0 < m) :
    HasCompactSupport (windowCutoff m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -m) (b := m)) ?_
  intro x hx
  by_contra hNot
  have hAbs : (3 / 4 : ℝ) * m ≤ |x| := by
    have hm' : m < |x| := lt_of_not_ge fun h => hNot (abs_le.mp h)
    linarith only [hm, hm']
  exact (Function.mem_support.mp hx) (windowCutoff_eq_zero hm hAbs)

private def spatialCutoffSchwartz : 𝓢(ℝ, ℝ) :=
  (hasCompactSupport_windowCutoff_self (by norm_num : (0 : ℝ) < 8 / 3)).toSchwartzMap
    (contDiff_windowCutoff (8 / 3) (n := ⊤))

private theorem spatialCutoffSchwartz_coe : (spatialCutoffSchwartz : ℝ → ℝ) = spatialCutoff := rfl

private theorem integral_windowCutoff_one_pos : 0 < ∫ u : ℝ, windowCutoff 1 u := by
  have hCont : Continuous (windowCutoff 1) :=
    (contDiff_windowCutoff 1 (n := (0 : ℕ))).continuous
  have hInt : Integrable (windowCutoff 1) volume :=
    hCont.integrable_of_hasCompactSupport (hasCompactSupport_windowCutoff_self zero_lt_one)
  have hSetInt : IntegrableOn (windowCutoff 1) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    hInt.integrableOn
  have hConstInt : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hLower : (1 : ℝ) ≤ ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), windowCutoff 1 u := by
    calc
      (1 : ℝ) = ∫ _u in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
      _ ≤ ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), windowCutoff 1 u := by
        refine setIntegral_mono_on hConstInt hSetInt measurableSet_Icc fun u hu => ?_
        have hu' : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
        exact (windowCutoff_eq_one zero_lt_one hu').ge
  have hNonneg : 0 ≤ᶠ[ae volume] windowCutoff 1 :=
    Eventually.of_forall fun u => (windowCutoff_mem_Icc 1 u).1
  have hMono := setIntegral_le_integral hInt hNonneg (s := Icc (-1 / 2 : ℝ) (1 / 2))
  linarith only [hLower, hMono]

private def unitMollifier (u : ℝ) : ℝ :=
  (∫ t : ℝ, windowCutoff 1 t)⁻¹ * windowCutoff 1 u

private theorem unitMollifier_nonneg (u : ℝ) : 0 ≤ unitMollifier u :=
  mul_nonneg (inv_nonneg.mpr integral_windowCutoff_one_pos.le) (windowCutoff_mem_Icc 1 u).1

private theorem unitMollifier_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : unitMollifier u = 0 := by
  dsimp only [unitMollifier]
  rw [windowCutoff_eq_zero zero_lt_one (by linarith only [hu]), mul_zero]

private theorem unitMollifier_integral : ∫ u : ℝ, unitMollifier u = 1 := by
  rw [show unitMollifier = fun u => (∫ t : ℝ, windowCutoff 1 t)⁻¹ * windowCutoff 1 u from rfl,
    MeasureTheory.integral_const_mul, inv_mul_cancel₀ integral_windowCutoff_one_pos.ne']

private theorem contDiff_unitMollifier : ContDiff ℝ ∞ unitMollifier :=
  contDiff_const.mul (contDiff_windowCutoff 1 (n := ⊤))

private def mollifierFn (N : ℕ) (x y : ℝ) : ℝ :=
  ((N : ℝ) + 1) * unitMollifier (((N : ℝ) + 1) * (y - x))

private theorem hasCompactSupport_mollifierFn (N : ℕ) (x : ℝ) :
    HasCompactSupport (mollifierFn N x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := x - 1) (b := x + 1)) ?_
  intro y hy
  by_contra hNot
  have hAbs : 1 ≤ ((N : ℝ) + 1) * |y - x| := by
    have hDist : 1 ≤ |y - x| := by
      have h1 : x + 1 < y ∨ y < x - 1 := by
        by_contra h
        push Not at h
        exact hNot ⟨h.2, h.1⟩
      rcases h1 with hgt | hlt
      · exact (le_abs_self _).trans' (by linarith only [hgt])
      · exact (neg_le_abs _).trans' (by linarith only [hlt])
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    exact one_le_mul_of_one_le_of_one_le hN1 hDist
  have hZero : unitMollifier (((N : ℝ) + 1) * (y - x)) = 0 := by
    apply unitMollifier_eq_zero
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    exact hAbs
  exact (Function.mem_support.mp hy) (by simp only [mollifierFn, hZero, mul_zero])

private theorem contDiff_mollifierFn (N : ℕ) (x : ℝ) : ContDiff ℝ ∞ (mollifierFn N x) :=
  contDiff_const.mul
    (contDiff_unitMollifier.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private def mollifierC (N : ℕ) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  complexSchwartz ((hasCompactSupport_mollifierFn N x).toSchwartzMap (contDiff_mollifierFn N x))

private theorem mollifierC_coe (N : ℕ) (x y : ℝ) : mollifierC N x y = (mollifierFn N x y : ℂ) := rfl

private theorem fourierInv_mollifierC_eq (N : ℕ) (x ξ : ℝ) :
    (𝓕⁻ (mollifierC N x)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * (𝓕⁻ (mollifierC N 0)) ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hShift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I) • mollifierC N x y) x
  rw [← hShift, ← MeasureTheory.integral_const_mul]
  congr 1
  funext u
  simp only [smul_eq_mul, smul_eq_mul, mollifierC_coe, mollifierC_coe, mollifierFn, mollifierFn,
    add_sub_cancel_right, sub_zero, inner, RCLike.re_to_real, star_trivial]
  rw [show (2 * Real.pi * (ξ * (u + x)) : ℝ) =
      2 * Real.pi * (x * ξ) + 2 * Real.pi * (ξ * u) by ring,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  ring

private theorem mollifierFn_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ mollifierFn N x y :=
  mul_nonneg (by positivity) (unitMollifier_nonneg _)

private theorem mollifierFn_integral (N : ℕ) (x : ℝ) : ∫ y : ℝ, mollifierFn N x y = 1 := by
  have hShift := MeasureTheory.integral_add_right_eq_self (μ := volume) (mollifierFn N x) x
  rw [← hShift]
  have hEq : (fun u : ℝ => mollifierFn N x (u + x)) =
      fun u => ((N : ℝ) + 1) * unitMollifier (((N : ℝ) + 1) * u) := by
    funext u
    simp only [mollifierFn, add_sub_cancel_right]
  rw [hEq]
  have hScale := Measure.integral_comp_mul_left unitMollifier ((N : ℝ) + 1)
  have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [MeasureTheory.integral_const_mul, hScale, smul_eq_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), unitMollifier_integral, mul_one,
    mul_inv_cancel₀ hN0]

private theorem mollifierFn_eq_zero_of_far {N : ℕ} {x y : ℝ}
    (hy : 1 / ((N : ℝ) + 1) ≤ |y - x|) : mollifierFn N x y = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hAbs : 1 ≤ |((N : ℝ) + 1) * (y - x)| := by
    rw [abs_mul, abs_of_pos hNpos]
    calc
      (1 : ℝ) = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by field_simp
      _ ≤ ((N : ℝ) + 1) * |y - x| := mul_le_mul_of_nonneg_left hy hNpos.le
  simp only [mollifierFn, unitMollifier_eq_zero hAbs, mul_zero]

private theorem tendsto_integral_mollifier {v : ℝ → ℝ} {B : ℝ}
    (hvCont : Continuous v) (hvBound : ∀ y, |v y| ≤ B) (x : ℝ) :
    Tendsto (fun N : ℕ => ∫ y : ℝ, v y * mollifierFn N x y) atTop (𝓝 (v x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hηPos, hη⟩ := Metric.continuousAt_iff.mp hvCont.continuousAt (δ / 2) (half_pos hδ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / η)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hInvLt : 1 / ((N : ℝ) + 1) < η := by
    have h1 : 1 / η < (N : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
    exact (div_lt_iff₀ hNpos).mpr (by have := (div_lt_iff₀ hηPos).mp h1; linarith only [this])
  have hIntM : Integrable (mollifierFn N x) volume :=
    (contDiff_mollifierFn N x).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierFn N x)
  have hIntVM : Integrable (fun y => v y * mollifierFn N x y) volume := by
    refine (hIntM.const_mul (max B 0)).mono'
      ((hvCont.mul (contDiff_mollifierFn N x).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierFn_nonneg N x y)]
    exact mul_le_mul_of_nonneg_right ((hvBound y).trans (le_max_left _ _))
      (mollifierFn_nonneg N x y)
  have hIntCM : Integrable (fun y => v x * mollifierFn N x y) volume := hIntM.const_mul (v x)
  have hDiff : (∫ y : ℝ, v y * mollifierFn N x y) - v x =
      ∫ y : ℝ, (v y - v x) * mollifierFn N x y := by
    calc
      (∫ y : ℝ, v y * mollifierFn N x y) - v x =
          (∫ y : ℝ, v y * mollifierFn N x y) - ∫ y : ℝ, v x * mollifierFn N x y := by
        rw [MeasureTheory.integral_const_mul, mollifierFn_integral, mul_one]
      _ = ∫ y : ℝ, (v y * mollifierFn N x y - v x * mollifierFn N x y) :=
        (MeasureTheory.integral_sub hIntVM hIntCM).symm
      _ = ∫ y : ℝ, (v y - v x) * mollifierFn N x y := by
        congr 1; funext y; ring
  rw [Real.dist_eq, hDiff]
  have hBoundInt : ‖∫ y : ℝ, (v y - v x) * mollifierFn N x y‖ ≤
      ∫ y : ℝ, (δ / 2) * mollifierFn N x y := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hIntM.const_mul (δ / 2)) (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierFn_nonneg N x y)]
    by_cases hy : |y - x| < 1 / ((N : ℝ) + 1)
    · have hyη : dist y x < η := by simpa only [Real.dist_eq] using hy.trans hInvLt
      have hvy : |v y - v x| < δ / 2 := by simpa only [Real.dist_eq] using hη hyη
      exact mul_le_mul_of_nonneg_right hvy.le (mollifierFn_nonneg N x y)
    · rw [mollifierFn_eq_zero_of_far (le_of_not_gt hy), mul_zero, mul_zero]
  have hVal : ∫ y : ℝ, (δ / 2) * mollifierFn N x y = δ / 2 := by
    rw [MeasureTheory.integral_const_mul, mollifierFn_integral, mul_one]
  have hLe : |∫ y : ℝ, (v y - v x) * mollifierFn N x y| ≤ δ / 2 := by
    simpa only [Real.norm_eq_abs, hVal] using hBoundInt
  exact hLe.trans_lt (half_lt_self hδ)

private theorem continuous_extendedOmega_ofReal :
    Continuous (fun t : ℝ => extendedOmega (t : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (extendedOmega_analyticAt (normalizedDenominator_ofReal_ne_zero t)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

private theorem continuous_extendedBe_ofReal :
    Continuous (fun t : ℝ => extendedBe (t : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (extendedBe_analyticAt (normalizedDenominator_ofReal_ne_zero t)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

private theorem dilatedSymbol_hasTemperateGrowth {K R e scale : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (_hScale : 0 < scale) :
    (fun ξ : ℝ => dilatedSymbol R e scale (2 * Real.pi * ξ)).HasTemperateGrowth := by
  have hm := cylinderAngularSymbol_temperate hK hR he
  let L : ℝ →L[ℝ] ℝ := scale⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hEq : (fun ξ : ℝ => dilatedSymbol R e scale (2 * Real.pi * ξ)) =
      cylinderAngularSymbol R e ∘ L := by
    funext ξ
    simp only [Function.comp_apply, L, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, dilatedSymbol, cylinderAngularSymbol,
      AppC.Lemma04OffZeroKernel.cylinderWeighted, pow_zero, one_mul]
    congr 2
    ring
  rw [hEq]
  exact hm.comp L.hasTemperateGrowth

private def dilatedMultiplierApprox (R e scale : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (J : Set ℝ) (N : ℕ) (r x : ℝ) : ℝ := by
  classical
  exact if r ∈ J then
    (∫ y : ℝ, (u r y : ℂ) *
      ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * y)) * Complex.I) *
        (dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ) *
          (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
            ((𝓕⁻ (mollifierC N 0)) ξ)))).re
  else 0

private theorem measurable_dilatedMultiplierApprox {R e scale : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    (hu : Measurable (Function.uncurry u)) (N : ℕ) :
    Measurable (Function.uncurry (dilatedMultiplierApprox R e scale u J N)) := by
  have hSym : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      dilatedSymbol (R q.1.1.1) (e q.1.1.1) (scale q.1.1.1) (2 * Real.pi * q.2)) := by
    have hArg : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        R q.1.1.1 * (2 * Real.pi * q.2 / scale q.1.1.1)) :=
      (hR.comp measurable_fst.fst.fst).mul
        ((measurable_const.mul measurable_snd).div (hScale.comp measurable_fst.fst.fst))
    have hRinv : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (R q.1.1.1 : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.measurable.comp (hR.comp measurable_fst.fst.fst)).inv
    have h1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        (R q.1.1.1 : ℂ)⁻¹ *
          extendedOmega ((R q.1.1.1 * (2 * Real.pi * q.2 / scale q.1.1.1) : ℝ) : ℂ)) :=
      hRinv.mul (continuous_extendedOmega_ofReal.measurable.comp hArg)
    have hHalfC : Measurable (fun _ : ((ℝ × ℝ) × ℝ) × ℝ => (1 / 2 : ℂ)) := measurable_const
    have hE : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (e q.1.1.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (he.comp measurable_fst.fst.fst)
    have h2 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        (e q.1.1.1 : ℂ) *
          (extendedBe ((R q.1.1.1 * (2 * Real.pi * q.2 / scale q.1.1.1) : ℝ) : ℂ) - 1 / 2)) :=
      hE.mul ((continuous_extendedBe_ofReal.measurable.comp hArg).sub hHalfC)
    have hAdd : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        (R q.1.1.1 : ℂ)⁻¹ *
          extendedOmega ((R q.1.1.1 * (2 * Real.pi * q.2 / scale q.1.1.1) : ℝ) : ℂ) +
        (e q.1.1.1 : ℂ) *
          (extendedBe ((R q.1.1.1 * (2 * Real.pi * q.2 / scale q.1.1.1) : ℝ) : ℂ) - 1 / 2)) :=
      h1.add h2
    simpa only [dilatedSymbol, cylinderMultiplier, Complex.ofReal_mul, Complex.ofReal_div] using hAdd
  have hExpY : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      Complex.exp (↑(-2 * Real.pi * (q.2 * q.1.2)) * Complex.I)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_snd.mul
        continuous_fst.snd))).mul continuous_const)).measurable
  have hExpX : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (q.1.1.2 : ℂ) * (q.2 : ℂ))) :=
    (Complex.continuous_exp.comp
      (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst.fst.snd)).mul
        (Complex.continuous_ofReal.comp continuous_snd)))).measurable
  have hMol : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      (𝓕⁻ (mollifierC N 0)) q.2) :=
    ((𝓕⁻ (mollifierC N 0)).continuous.measurable.comp measurable_snd)
  have hInnerMeas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      Complex.exp (↑(-2 * Real.pi * (q.2 * q.1.2)) * Complex.I) *
        (dilatedSymbol (R q.1.1.1) (e q.1.1.1) (scale q.1.1.1) (2 * Real.pi * q.2) *
          (Complex.exp (2 * Real.pi * Complex.I * (q.1.1.2 : ℂ) * (q.2 : ℂ)) *
            (𝓕⁻ (mollifierC N 0)) q.2))) :=
    hExpY.mul (hSym.mul (hExpX.mul hMol))
  have hInnerInt : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * p.2)) * Complex.I) *
        (dilatedSymbol (R p.1.1) (e p.1.1) (scale p.1.1) (2 * Real.pi * ξ) *
          (Complex.exp (2 * Real.pi * Complex.I * (p.1.2 : ℂ) * (ξ : ℂ)) *
            (𝓕⁻ (mollifierC N 0)) ξ))) :=
    hInnerMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hUReal : Measurable (fun p : (ℝ × ℝ) × ℝ => (u p.1.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  have hOuterMeas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (u p.1.1 p.2 : ℂ) *
        ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * p.2)) * Complex.I) *
          (dilatedSymbol (R p.1.1) (e p.1.1) (scale p.1.1) (2 * Real.pi * ξ) *
            (Complex.exp (2 * Real.pi * Complex.I * (p.1.2 : ℂ) * (ξ : ℂ)) *
              (𝓕⁻ (mollifierC N 0)) ξ))) :=
    hUReal.mul hInnerInt
  have hOuterInt : Measurable (fun rx : ℝ × ℝ =>
      (∫ y : ℝ, (u rx.1 y : ℂ) *
        ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * y)) * Complex.I) *
          (dilatedSymbol (R rx.1) (e rx.1) (scale rx.1) (2 * Real.pi * ξ) *
            (Complex.exp (2 * Real.pi * Complex.I * (rx.2 : ℂ) * (ξ : ℂ)) *
              ((𝓕⁻ (mollifierC N 0)) ξ)))).re) :=
    Complex.continuous_re.measurable.comp
      hOuterMeas.stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite (hJ.preimage measurable_fst) hOuterInt measurable_const

private theorem dilatedMultiplierApprox_eq_pairing {K : ℝ} (hK : 0 ≤ K)
    {R e scale : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {J : Set ℝ} {r x : ℝ} (hr : r ∈ J)
    (hR : R r ∈ Icc (1 / 2 : ℝ) 2) (he : |e r| ≤ K) (hScale : 0 < scale r)
    {H : ℝ} (huCont : Continuous (u r)) (huBound : ∀ y, |u r y| ≤ H) (N : ℕ) :
    dilatedMultiplierApprox R e scale u J N r x =
      ((lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
        (Lp.toTemperedDistribution (realProfileLInf huCont huBound))) (mollifierC N x)).re := by
  have hm := dilatedSymbol_hasTemperateGrowth hK hR he hScale
  dsimp only [dilatedMultiplierApprox]
  rw [ite_eq_left hr]
  congr 1
  rw [lineMultiplier, TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [realProfileLInf_ae huCont huBound] with y hy
  rw [hy, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, smul_eq_mul,
    fourierInv_mollifierC_eq N x ξ]
  simp only [inner, RCLike.re_to_real, star_trivial, mul_comm ξ y]

private def explicitDilatedAction (R e scale : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (J : Set ℝ) (r x : ℝ) : ℝ :=
  Filter.limUnder atTop (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x)

private theorem measurable_explicitDilatedAction {K : ℝ} (hK : 0 ≤ K)
    {R e scale : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    (hParams : ∀ r ∈ J, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ 0 < scale r)
    (huMeas : Measurable (Function.uncurry u))
    (hRep : ∀ r ∈ J, ∃ (Hu : ℝ) (huC : Continuous (u r)) (huB : ∀ y, |u r y| ≤ Hu)
      (v : ℝ → ℝ) (Hv : ℝ) (hvC : Continuous v) (hvB : ∀ y, |v y| ≤ Hv),
      Lp.toTemperedDistribution (realProfileLInf hvC hvB) =
        lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf huC huB))) :
    Measurable (Function.uncurry (explicitDilatedAction R e scale u J)) := by
  have hConv : ∀ p : ℝ × ℝ,
      Tendsto (fun N : ℕ => dilatedMultiplierApprox R e scale u J N p.1 p.2)
        atTop (𝓝 (explicitDilatedAction R e scale u J p.1 p.2)) := by
    intro ⟨r, x⟩
    by_cases hr : r ∈ J
    · obtain ⟨Hu, huC, huB, v, Hv, hvC, hvB, hTD⟩ := hRep r hr
      obtain ⟨hR', he', hS'⟩ := hParams r hr
      have hPairEq : (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) =
          fun N : ℕ => ∫ y : ℝ, v y * mollifierFn N x y := by
        funext N
        rw [dilatedMultiplierApprox_eq_pairing hK hr hR' he' hS' huC huB N, ← hTD,
          Lp.toTemperedDistribution_apply]
        have hC : ((∫ y : ℝ, mollifierC N x y * ((realProfileLInf hvC hvB) y : ℂ)) : ℂ) =
            (∫ y : ℝ, v y * mollifierFn N x y : ℝ) := by
          have hAE : (fun y : ℝ => mollifierC N x y * ((realProfileLInf hvC hvB) y : ℂ)) =ᵐ[volume]
              fun y : ℝ => ((v y * mollifierFn N x y : ℝ) : ℂ) := by
            filter_upwards [realProfileLInf_ae hvC hvB] with y hy
            rw [hy, mollifierC_coe]
            push_cast
            ring
          rw [integral_congr_ae hAE]
          exact integral_ofReal
        have hEqRe : (∫ y : ℝ, mollifierC N x y • (realProfileLInf hvC hvB) y).re =
            ((∫ y : ℝ, mollifierC N x y * ((realProfileLInf hvC hvB) y : ℂ)) : ℂ).re := rfl
        rw [hEqRe, hC, Complex.ofReal_re]
      have hLim : Tendsto (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) atTop (𝓝 (v x)) := by
        rw [hPairEq]; exact tendsto_integral_mollifier hvC hvB x
      simpa only [explicitDilatedAction, hLim.limUnder_eq] using hLim
    · have hZero : (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) = fun _ => 0 := by
        funext N; simp only [dilatedMultiplierApprox, hr, ↓reduceIte]
      have hLim : Tendsto (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) atTop (𝓝 (0 : ℝ)) := by
        rw [hZero]; exact tendsto_const_nhds
      simpa only [explicitDilatedAction, hLim.limUnder_eq] using hLim
  exact measurable_of_tendsto_metrizable' atTop
    (fun N => measurable_dilatedMultiplierApprox hJ hR he hScale huMeas N)
    (tendsto_pi_nhds.mpr hConv)

private theorem explicitDilatedAction_eq_rep {K : ℝ} (hK : 0 ≤ K)
    {R e scale : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {J : Set ℝ} {r : ℝ} (hr : r ∈ J)
    (hR : R r ∈ Icc (1 / 2 : ℝ) 2) (he : |e r| ≤ K) (hScale : 0 < scale r)
    {Hu Hv : ℝ} {huC : Continuous (u r)} {huB : ∀ y, |u r y| ≤ Hu}
    {v : ℝ → ℝ} {hvC : Continuous v} {hvB : ∀ y, |v y| ≤ Hv}
    (hTD : Lp.toTemperedDistribution (realProfileLInf hvC hvB) =
      lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
        (Lp.toTemperedDistribution (realProfileLInf huC huB))) (x : ℝ) :
    explicitDilatedAction R e scale u J r x = v x := by
  have hPairEq : (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) =
      fun N : ℕ => ∫ y : ℝ, v y * mollifierFn N x y := by
    funext N
    rw [dilatedMultiplierApprox_eq_pairing hK hr hR he hScale huC huB N, ← hTD,
      Lp.toTemperedDistribution_apply]
    have hAE : (fun y : ℝ => mollifierC N x y • (realProfileLInf hvC hvB) y) =ᵐ[volume]
        fun y : ℝ => ((v y * mollifierFn N x y : ℝ) : ℂ) := by
      filter_upwards [realProfileLInf_ae hvC hvB] with y hy
      rw [smul_eq_mul, hy, mollifierC_coe]
      push_cast
      ring
    have hC : (∫ a : ℝ, ((v a * mollifierFn N x a : ℝ) : ℂ)) =
        ((∫ a : ℝ, v a * mollifierFn N x a : ℝ) : ℂ) := integral_ofReal
    rw [integral_congr_ae hAE, hC, Complex.ofReal_re]
  have hLim : Tendsto (fun N : ℕ => dilatedMultiplierApprox R e scale u J N r x) atTop (𝓝 (v x)) := by
    rw [hPairEq]; exact tendsto_integral_mollifier hvC hvB x
  exact hLim.limUnder_eq

/-! ### Joint continuity, spatial bounds, and measurability of `cutoffState` -/

private theorem continuous_circleJet {L α : ℝ} {i : ℕ} (hi : i ≤ 10) :
    Continuous (fun p : HolderProfile L 10 α × ℝ => circleJet L i p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hz : Continuous (circleJet L i p.1.val) :=
    p.1.property.1.continuous_iteratedDeriv i (by exact_mod_cast hi)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hNear₁ := (continuous_fst.tendsto p).eventually (Metric.ball_mem_nhds p.1 (half_pos hδ))
  have hNear₂ := ((hz.comp continuous_snd).tendsto p).eventually
    (Metric.ball_mem_nhds (circleJet L i p.1.val p.2) (half_pos hδ))
  filter_upwards [hNear₁, hNear₂] with q hq₁ hq₂
  have h₁ := (dist_circleJet_le_dist_holderProfile hi q.1 p.1 q.2).trans_lt
    (Metric.mem_ball.mp hq₁)
  exact (dist_triangle _ (circleJet L i p.1.val q.2) _).trans_lt
    (by simpa only [Function.comp_apply, add_halves] using add_lt_add h₁ (Metric.mem_ball.mp hq₂))

private theorem windowChart_contDiff_slice {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M r : ℝ} {Z : ℝ → ℝ}
    (_hT : T ∈ Icc 0 F.tb) (_ht₀ : t₀ ∈ Icc 0 T)
    (_win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (_hr : r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀)) :
    ContDiff ℝ 10 (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r) := by
  let ρ := graphLift F.h t₀ z₀
  let t := physicalTime t₀ ρ r
  exact (((F.h t).property.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ)

private theorem windowChart_deriv_formula {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {t₀ z₀ r x : ℝ} {Z : ℝ → ℝ}
    (hρ : 0 < graphLift F.h t₀ z₀) {j : ℕ} (hj : j ≤ 10) :
    iteratedDeriv j (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r) x =
      (graphLift F.h t₀ z₀) ^ (j - 1) *
        circleJet L j (F.h (physicalTime t₀ (graphLift F.h t₀ z₀) r)).val
          (Z r + graphLift F.h t₀ z₀ * x) /
        (if j = 0 then graphLift F.h t₀ z₀ else 1) := by
  let ρ := graphLift F.h t₀ z₀
  let t := physicalTime t₀ ρ r
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
  · simp only [iteratedDeriv_zero, Nat.zero_sub, pow_zero, one_mul, ↓reduceIte, circleJet,
      windowChart, AppF.Lemma03.radiusFrame, graphLift]
  · simp only [hj1.ne', ↓reduceIte]
    rw [div_one]
    have hh : ContDiff ℝ j (graphLift F.h t) :=
      (F.h t).property.1.of_le (by exact_mod_cast hj)
    have hhShift : ContDiff ℝ j (fun y => graphLift F.h t (Z r + y)) :=
      hh.comp (contDiff_const.add contDiff_id)
    have hAffine := congrFun (iteratedDeriv_comp_const_mul hhShift ρ) x
    change iteratedDeriv j (fun y => graphLift F.h t (Z r + ρ * y)) x =
      ρ ^ j * iteratedDeriv j (fun y => graphLift F.h t (Z r + y)) (ρ * x) at hAffine
    change iteratedDeriv j (fun y => graphLift F.h t (Z r + ρ * y) / ρ) x = _
    rw [iteratedDeriv_div_const, hAffine, iteratedDeriv_comp_const_add]
    have hpow : ρ ^ j = ρ ^ (j - 1) * ρ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_right_comm (ρ ^ (j - 1)) ρ, mul_div_cancel_right₀ _ hρ.ne']
    rfl

private theorem continuousOn_windowChart_deriv {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) {j : ℕ} (hj : j ≤ 10) :
    ContinuousOn (fun p : ℝ × ℝ =>
        iteratedDeriv j (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) p.1) p.2)
      (normalizedTimes t₀ (graphLift F.h t₀ z₀) ×ˢ univ) := by
  let ρ := graphLift F.h t₀ z₀
  let J := normalizedTimes t₀ ρ
  have hTime : Continuous (physicalTime t₀ ρ) := continuous_const.add (continuous_const.mul continuous_id)
  have hH : ContinuousOn (fun r => F.h (physicalTime t₀ ρ r)) J :=
    F.graph_continuous.comp hTime.continuousOn fun r hr => by
      have hm := physicalTime_mem win.radius_pos hr
      exact ⟨hm.1, hm.2.trans (ht₀.2.trans hT.2)⟩
  have hArg : ContinuousOn (fun p : ℝ × ℝ => (F.h (physicalTime t₀ ρ p.1), Z p.1 + ρ * p.2))
      (J ×ˢ univ) :=
    (hH.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
      ((win.continuousOn_trajectory.comp continuous_fst.continuousOn (fun _ hp => hp.1)).add
        (continuousOn_const.mul continuous_snd.continuousOn))
  have hJet : ContinuousOn (fun p : ℝ × ℝ =>
      circleJet L j (F.h (physicalTime t₀ ρ p.1)).val (Z p.1 + ρ * p.2)) (J ×ˢ univ) :=
    (continuous_circleJet hj).comp_continuousOn hArg
  have hConstMul : ContinuousOn (fun p : ℝ × ℝ =>
      ρ ^ (j - 1) * circleJet L j (F.h (physicalTime t₀ ρ p.1)).val (Z p.1 + ρ * p.2)) (J ×ˢ univ) :=
    (continuous_const.continuousOn).mul hJet
  refine (hConstMul.div_const (if j = 0 then ρ else 1)).congr ?_
  intro p _
  dsimp only [ρ]
  exact windowChart_deriv_formula F (Z := Z) (r := p.1) (x := p.2) win.radius_pos hj

private theorem continuousOn_localizedRadius_deriv {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) {j : ℕ} (hj : j ≤ 10) :
    ContinuousOn (fun p : ℝ × ℝ =>
        iteratedDeriv j (localizedRadius M
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) p.1)) p.2)
      (normalizedTimes t₀ (graphLift F.h t₀ z₀) ×ˢ univ) := by
  let ρ := graphLift F.h t₀ z₀
  let b := windowChart (graphLift F.h) Z t₀ ρ
  let J := normalizedTimes t₀ ρ
  have hTerm (k : ℕ) (hk : k ≤ j) :
      ContinuousOn (fun p : ℝ × ℝ =>
        ((j.choose k : ℝ) * iteratedDeriv k (windowCutoff M) p.2) *
          (iteratedDeriv (j - k) (b p.1) p.2 - if j - k = 0 then b p.1 0 else 0)) (J ×ˢ univ) := by
    have hCut : Continuous (fun p : ℝ × ℝ => (j.choose k : ℝ) * iteratedDeriv k (windowCutoff M) p.2) :=
      continuous_const.mul (((contDiff_windowCutoff M (n := ⊤)).continuous_iteratedDeriv k
        (WithTop.coe_le_coe.mpr le_top)).comp continuous_snd)
    have hJk : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (j - k) (b p.1) p.2) (J ×ˢ univ) :=
      continuousOn_windowChart_deriv F hT ht₀ win (by omega)
    have hB0 : ContinuousOn (fun p : ℝ × ℝ => if j - k = 0 then b p.1 0 else 0) (J ×ˢ univ) := by
      by_cases h0 : j - k = 0
      · simp only [h0, ↓reduceIte]
        exact (continuousOn_windowChart_deriv F hT ht₀ win (Nat.zero_le 10)).comp
          (continuous_fst.prodMk continuous_const).continuousOn
          (fun p hp => ⟨hp.1, mem_univ _⟩)
      · simp only [h0, ↓reduceIte]
        exact continuousOn_const
    exact hCut.continuousOn.mul (hJk.sub hB0)
  have hSum : ContinuousOn (fun p : ℝ × ℝ =>
      (if j = 0 then b p.1 0 else 0) +
        ∑ k ∈ Finset.range (j + 1), ((j.choose k : ℝ) * iteratedDeriv k (windowCutoff M) p.2) *
          (iteratedDeriv (j - k) (b p.1) p.2 - if j - k = 0 then b p.1 0 else 0)) (J ×ˢ univ) := by
    have hBase : ContinuousOn (fun p : ℝ × ℝ => if j = 0 then b p.1 0 else 0) (J ×ˢ univ) := by
      by_cases h0 : j = 0
      · simp only [h0, ↓reduceIte]
        exact (continuousOn_windowChart_deriv F hT ht₀ win (Nat.zero_le 10)).comp
          (continuous_fst.prodMk continuous_const).continuousOn
          (fun p hp => ⟨hp.1, mem_univ _⟩)
      · simp only [h0, ↓reduceIte]; exact continuousOn_const
    refine hBase.add (continuousOn_finsetSum _ fun k hk => hTerm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine hSum.congr ?_
  intro p hp
  have hbAt : ContDiffAt ℝ j (b p.1) p.2 :=
    ((windowChart_contDiff_slice F hT ht₀ win hp.1).of_le (by exact_mod_cast hj)).contDiffAt
  have hχ : ContDiffAt ℝ j (windowCutoff M) p.2 :=
    (contDiff_windowCutoff M (n := ⊤)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hRadius : localizedRadius M (b p.1) = fun x => b p.1 0 + windowCutoff M x * (b p.1 x - b p.1 0) := rfl
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
  · dsimp only
    rw [hRadius, iteratedDeriv_zero, Finset.range_one, Finset.sum_singleton]
    simp only [↓reduceIte, iteratedDeriv_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero]
  · have hDefect : ∀ q : ℕ, iteratedDeriv q (fun x => b p.1 x - b p.1 0) p.2 =
        iteratedDeriv q (b p.1) p.2 - if q = 0 then b p.1 0 else 0 := fun q => by
      rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq1
      · simp only [iteratedDeriv_zero, ↓reduceIte]
      · simp only [hq1.ne', ↓reduceIte, sub_zero]
        have hd : (fun x => b p.1 x - b p.1 0) = fun x => -b p.1 0 + b p.1 x := by funext x; ring
        rw [hd, iteratedDeriv_const_add hq1]
    dsimp only
    rw [hRadius, iteratedDeriv_const_add hj1, iteratedDeriv_fun_mul hχ (hbAt.sub contDiffAt_const),
      ite_eq_right_iff.mpr (fun h => absurd h hj1.ne'), zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDefect]

private theorem continuousOn_cutoffState_pair {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hM : 0 ≤ M)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) :
    ContinuousOn (fun p : ℝ × ℝ =>
        cutoffState (timeCutoff t₀ (graphLift F.h t₀ z₀)) win.cylinderStrain M
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀)) p.1 p.2)
      (normalizedTimes t₀ (graphLift F.h t₀ z₀) ×ˢ univ) := by
  let ρ := graphLift F.h t₀ z₀
  let J := normalizedTimes t₀ ρ
  have hR := win.measurable_cylinderRadius (F.continuousOn_windowRadius ⟨ht₀.1, ht₀.2.trans hT.2⟩ win)
  have hDil := win.continuous_cylinderDilation hM hR
  have hPsi : Continuous (fun p : ℝ × ℝ => timeCutoff t₀ ρ p.1) :=
    (contDiff_timeCutoff t₀ ρ).continuous.comp continuous_fst
  have hPhi : Continuous (fun p : ℝ × ℝ => spatialCutoff p.2) :=
    (contDiff_spatialCutoff).continuous.comp continuous_snd
  have hArg : ContinuousOn (fun p : ℝ × ℝ => (p.1, dilation win.cylinderStrain p.1 * p.2))
      (J ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk
      ((hDil.comp continuous_fst).continuousOn.mul continuous_snd.continuousOn)
  have hJet := (continuousOn_localizedRadius_deriv F hT ht₀ win (by decide : (9 : ℕ) ≤ 10)).comp hArg
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  exact ((hPsi.continuousOn.mul hPhi.continuousOn).mul hJet).congr (fun _ _ => rfl)

private theorem localizedRadius_deriv_bound {m : ℕ} (hm1 : 1 ≤ m) (hm10 : m ≤ 10)
    {b : ℝ → ℝ} {M B_m : ℝ} (hM : 4 ≤ M)
    (hB_m : 0 ≤ B_m) (hb : ContDiff ℝ 10 b)
    (hBand : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hLow : ∀ z ∈ Icc (-M) M, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ 1)
    (hHigh : ∀ z ∈ Icc (-M) M, ∀ j : ℕ, 5 ≤ j → j ≤ m → |iteratedDeriv j b z| ≤ B_m) :
    ∀ z : ℝ, |iteratedDeriv m (localizedRadius M b) z| ≤ (2 : ℝ) ^ m * bumpBound m * (4 + B_m) := by
  intro z
  have hM₀ : 0 < M := by linarith only [hM]
  have hM₁ : 1 ≤ M := by linarith only [hM]
  by_cases hz : |z| ≤ M
  · have hbAt : ContDiffAt ℝ m b z := (hb.of_le (by exact_mod_cast hm10)).contDiffAt
    have hχ : ContDiffAt ℝ m (windowCutoff M) z :=
      (contDiff_windowCutoff M (n := ⊤)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hRadius : localizedRadius M b = fun x => b 0 + windowCutoff M x * (b x - b 0) := rfl
    rw [hRadius, iteratedDeriv_const_add hm1, iteratedDeriv_fun_mul hχ (hbAt.sub contDiffAt_const)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hTerm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        |(m.choose k : ℝ) * iteratedDeriv k (windowCutoff M) z *
          iteratedDeriv (m - k) (fun x => b x - b 0) z| ≤
          (m.choose k : ℝ) * (bumpBound m * (4 + B_m)) := by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hCut := abs_iteratedDeriv_windowCutoff_le hM₁ hkm z
      have hDef : |iteratedDeriv (m - k) (fun x => b x - b 0) z| ≤ 4 + B_m := by
        have hzM : z ∈ Icc (-M) M := abs_le.mp hz
        rcases eq_or_lt_of_le (Nat.zero_le (m - k)) with h0 | hPos
        · rw [← h0, iteratedDeriv_zero]
          have hzB := hBand z hzM
          have h0B := hBand 0 ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
          have hDiffB : |b z - b 0| ≤ 3 / 2 :=
            abs_le.mpr ⟨by linarith only [hzB.1, h0B.2], by linarith only [hzB.2, h0B.1]⟩
          linarith only [hDiffB, hB_m]
        · have hd : (fun x => b x - b 0) = fun x => -b 0 + b x := by funext x; ring
          rw [hd, iteratedDeriv_const_add hPos]
          by_cases h4 : m - k ≤ 4
          · exact (hLow z hzM (m - k) hPos h4).trans (by linarith only [hB_m])
          · exact (hHigh z hzM (m - k) (by omega) (by omega)).trans (by linarith only)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : |iteratedDeriv k (windowCutoff M) z| *
          |iteratedDeriv (m - k) (fun x => b x - b 0) z| ≤ bumpBound m * (4 + B_m) :=
        mul_le_mul hCut hDef (abs_nonneg _) ((zero_le_one).trans (one_le_bumpBound m))
      calc
        (m.choose k : ℝ) * |iteratedDeriv k (windowCutoff M) z| *
            |iteratedDeriv (m - k) (fun x => b x - b 0) z| =
            (m.choose k : ℝ) * (|iteratedDeriv k (windowCutoff M) z| *
              |iteratedDeriv (m - k) (fun x => b x - b 0) z|) := by ring
        _ ≤ (m.choose k : ℝ) * (bumpBound m * (4 + B_m)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hTerm).trans_eq ?_
    rw [← Finset.sum_mul]
    have hBin : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [hBin]
    ring
  · have hOut : (3 / 4 : ℝ) * M < |z| := by linarith only [lt_of_not_ge hz, hM₀]
    have hNear : {x : ℝ | (3 / 4 : ℝ) * M < |x|} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hOut
    have hEv : localizedRadius M b =ᶠ[𝓝 z] (fun _ => b 0) :=
      Filter.mem_of_superset hNear fun x hx => localizedRadius_eq_center hM₀ b hx.le
    simp only [hEv.iteratedDeriv_eq m, iteratedDeriv_const, Nat.ne_of_gt hm1, ↓reduceIte, abs_zero]
    have := one_le_bumpBound m
    positivity

private theorem u9_slice_holder_bounds {α L A K KE BD M₂ T t₀ z₀ M r : ℝ} {Z : ℝ → ℝ}
    {F : WindowFamily L α A K KE BD M₂} {B : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀))
    (hM16 : 16 * centralHalfWidth K ≤ M) (hAE : A * F.u t₀ z₀ ≤ 1) :
    let ρ := graphLift F.h t₀ z₀
    let b := windowChart (graphLift F.h) Z t₀ ρ
    let e := win.cylinderStrain
    let scale := dilation e
    let u₉ := fun x => spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)
    let L_dil := Real.exp (2 * (K + 2))
    let D₁₀ := (2 : ℝ) ^ (12 : ℕ) * B
    let H_u9 := 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀
    ContDiff ℝ 1 u₉ ∧ (∀ x, |u₉ x| ≤ H_u9) ∧
      (∀ x y, |deriv u₉ x - deriv u₉ y| ≤ H_u9 * |x - y| ^ (α / 2)) := by
  intro ρ b e scale u₉ L_dil D₁₀ H_u9
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM0 : 0 ≤ M := by linarith only [hM4]
  have hScaleMem := win.cylinderDilation_mem hM0 hr
  have hScalePos : 0 < scale r := dilation_pos e r
  have hScaleLe : scale r ≤ L_dil := hScaleMem.2
  have h1L : 1 ≤ L_dil := Real.one_le_exp (by positivity)
  have h2Scale : 2 * scale r ≤ M / 2 := by
    have hC : centralHalfWidth K = 2 * L_dil := rfl
    linarith only [hScaleLe, hM16, hC, ha4]
  have hb10 : ContDiff ℝ 10 (b r) := windowChart_contDiff_slice F hT ht₀ win hr
  have hHigh := F.highDerivative_bounds hα hα₁ (zero_le_one.trans hA) hB hT ht₀ hN win hr
  have hPowAE : (A * F.u t₀ z₀) ^ (4 + α) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg (zero_le_one.trans hA) win.scale_pos.le) hAE (by linarith only [hα])
  have hHighD (j : ℕ) (hj5 : 5 ≤ j) (hj10 : j ≤ 10) (x : ℝ) (hx : x ∈ Icc (-M) M) :
      |iteratedDeriv j (b r) x| ≤ D₁₀ := by
    refine (hHigh j hj5 hj10).1 x hx |>.trans ?_
    dsimp only [D₁₀]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity)
  have hHighDiff (j : ℕ) (hj5 : 5 ≤ j) (hj10 : j ≤ 10)
      (x : ℝ) (hx : x ∈ Icc (-M) M) (y : ℝ) (hy : y ∈ Icc (-M) M) :
      |iteratedDeriv j (b r) x - iteratedDeriv j (b r) y| ≤ D₁₀ * |x - y| ^ (α / 2) := by
    refine (hHigh j hj5 hj10).2 x hx y hy |>.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hLoc9 : ContDiff ℝ 1 (iteratedDeriv 9 (localizedRadius M (b r))) := by
    have hLoc10 : ContDiff ℝ (1 + 9 : ℕ) (localizedRadius M (b r)) :=
      contDiff_const.add (((contDiff_windowCutoff M (n := (10 : ℕ))).mul
        (hb10.sub contDiff_const)))
    exact contDiff_iteratedDeriv_nat hLoc10
  have hu9Cont : ContDiff ℝ 1 u₉ :=
    (contDiff_spatialCutoff.of_le (by simp)).mul (hLoc9.comp (contDiff_const.mul contDiff_id))
  have hD₁₀_pos : 0 ≤ D₁₀ := by dsimp only [D₁₀]; positivity
  have hJet_pos : 1 ≤ spatialCutoffJetBound := one_le_spatialCutoffJetBound
  have hSup : ∀ x, |u₉ x| ≤ H_u9 := fun x => by
    by_cases hx : |x| ≤ 2
    · have hyM : |scale r * x| ≤ M := by
        rw [abs_mul, abs_of_pos hScalePos]
        exact (mul_le_mul_of_nonneg_left hx hScalePos.le).trans (by linarith only [h2Scale, hM4])
      have hyHalf : |scale r * x| < M / 2 := by
        rw [abs_mul, abs_of_pos hScalePos]
        have hM4' : 2 * scale r < M / 2 := by
          have hC : centralHalfWidth K = 2 * L_dil := rfl
          linarith only [hScaleLe, hM16, hC, ha4]
        exact (mul_le_mul_of_nonneg_left hx hScalePos.le).trans_lt (by simpa only [mul_comm] using hM4')
      have hEq := Filter.EventuallyEq.iteratedDeriv_eq 9 (localizedRadius_eventuallyEq (by linarith only [hM4]) (b r) hyHalf)
      have hCut := (spatialCutoff_mem_Icc x)
      have hJet9 := hHighD 9 (by decide) (by decide) (scale r * x) (abs_le.mp hyM)
      dsimp only [u₉]
      rw [abs_mul, hEq, abs_of_nonneg hCut.1]
      calc
        spatialCutoff x * |iteratedDeriv 9 (b r) (scale r * x)| ≤ 1 * D₁₀ :=
          mul_le_mul hCut.2 hJet9 (abs_nonneg _) zero_le_one
        _ ≤ H_u9 := by
          dsimp only [H_u9]
          have h1L2 : 1 ≤ (1 + L_dil) ^ 2 := by nlinarith only [h1L]
          have h8 : 1 ≤ 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 := by
            nlinarith only [hJet_pos, h1L2]
          calc
            1 * D₁₀ ≤ (8 * spatialCutoffJetBound * (1 + L_dil) ^ 2) * D₁₀ :=
              mul_le_mul_of_nonneg_right h8 hD₁₀_pos
            _ = 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀ := by ring
    · dsimp only [u₉]
      rw [spatialCutoff_eq_zero (le_of_lt (lt_of_not_ge hx)), zero_mul, abs_zero]
      dsimp only [H_u9]; positivity
  have hDerivEq : ∀ x, deriv u₉ x =
      deriv spatialCutoff x * iteratedDeriv 9 (b r) (scale r * x) +
        scale r * (spatialCutoff x * iteratedDeriv 10 (b r) (scale r * x)) := fun x => by
    by_cases hx : |x| < 2
    · have hNear : ∀ᶠ y in 𝓝 x, |scale r * y| < M / 2 := by
        have hxHalf : |scale r * x| < M / 2 := by
          rw [abs_mul, abs_of_pos hScalePos]
          have hM4' : 2 * scale r < M / 2 := by
            have hC : centralHalfWidth K = 2 * L_dil := rfl
            linarith only [hScaleLe, hM16, hC, ha4]
          exact (mul_lt_mul_of_pos_left hx hScalePos).trans (by simpa only [mul_comm] using hM4')
        exact ((continuous_abs.comp (continuous_const_mul (scale r))).continuousAt.eventually_lt
          continuousAt_const hxHalf)
      have hEqLoc : u₉ =ᶠ[𝓝 x] fun y => spatialCutoff y * iteratedDeriv 9 (b r) (scale r * y) := by
        filter_upwards [hNear] with y hy
        dsimp only [u₉]
        rw [Filter.EventuallyEq.iteratedDeriv_eq 9 (localizedRadius_eventuallyEq (by linarith only [hM4]) (b r) hy)]
      have hJet9 : HasDerivAt (iteratedDeriv 9 (b r)) (iteratedDeriv 10 (b r) (scale r * x)) (scale r * x) := by
        rw [show iteratedDeriv 10 (b r) = deriv (iteratedDeriv 9 (b r)) from iteratedDeriv_succ]
        exact (hb10.differentiable_iteratedDeriv' 9 (scale r * x)).hasDerivAt
      have hProd := (contDiff_spatialCutoff.differentiable (by simp) x).hasDerivAt.fun_mul
        (hJet9.comp x (hasDerivAt_const_mul (scale r)))
      dsimp only [Function.comp_def] at hProd
      rw [hEqLoc.deriv_eq, hProd.deriv]
      ring
    · have hx2 : 2 ≤ |x| := le_of_not_gt hx
      by_cases hxHalf2 : |x| < 5 / 2
      · have hNear : ∀ᶠ y in 𝓝 x, |scale r * y| < M / 2 := by
          have hxHalf : |scale r * x| < M / 2 := by
            rw [abs_mul, abs_of_pos hScalePos]
            have hC : centralHalfWidth K = 2 * L_dil := rfl
            have h52 : (5 / 2 : ℝ) * L_dil < M / 2 := by linarith only [hScaleLe, hM16, hC, ha4, h1L]
            exact (mul_lt_mul_of_pos_left hxHalf2 hScalePos).trans
              (by nlinarith only [hScaleLe, h52])
          exact ((continuous_abs.comp (continuous_const_mul (scale r))).continuousAt.eventually_lt
            continuousAt_const hxHalf)
        have hEqLoc : u₉ =ᶠ[𝓝 x] fun y => spatialCutoff y * iteratedDeriv 9 (b r) (scale r * y) := by
          filter_upwards [hNear] with y hy
          dsimp only [u₉]
          rw [Filter.EventuallyEq.iteratedDeriv_eq 9
            (localizedRadius_eventuallyEq (by linarith only [hM4]) (b r) hy)]
        have hJet9 : HasDerivAt (iteratedDeriv 9 (b r)) (iteratedDeriv 10 (b r) (scale r * x))
            (scale r * x) := by
          rw [show iteratedDeriv 10 (b r) = deriv (iteratedDeriv 9 (b r)) from iteratedDeriv_succ]
          exact (hb10.differentiable_iteratedDeriv' 9 (scale r * x)).hasDerivAt
        have hProd := (contDiff_spatialCutoff.differentiable (by simp) x).hasDerivAt.fun_mul
          (hJet9.comp x (hasDerivAt_const_mul (scale r)))
        dsimp only [Function.comp_def] at hProd
        rw [hEqLoc.deriv_eq, hProd.deriv]
        ring
      · have hxGt : 2 < |x| := by linarith only [le_of_not_gt hxHalf2]
        have hNearZero : ∀ᶠ y in 𝓝 x, 2 < |y| :=
          (isOpen_lt continuous_const continuous_abs).mem_nhds hxGt
        have huZero : u₉ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hNearZero] with y hy
          simp only [u₉, spatialCutoff_eq_zero hy.le, zero_mul]
        have hPhiZero : spatialCutoff =ᶠ[𝓝 x] fun _ => 0 :=
          hNearZero.mono fun y hy => spatialCutoff_eq_zero hy.le
        simp only [huZero.deriv_eq, deriv_const, hPhiZero.deriv_eq,
          spatialCutoff_eq_zero hx2, zero_mul, mul_zero, add_zero]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  have hCutHB : HolderBound univ (α / 2) (2 * spatialCutoffJetBound) (2 * spatialCutoffJetBound)
      spatialCutoff := by
    let C := spatialCutoffJetBound
    have hC : 0 ≤ C := zero_le_one.trans one_le_spatialCutoffJetBound
    have hDouble : C ≤ 2 * C := by linarith only [hC]
    have hLip (a' b' : ℝ) : |spatialCutoff a' - spatialCutoff b'| ≤ C * |a' - b'| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (s := univ) (f := spatialCutoff)
        (fun z _ => contDiff_spatialCutoff.differentiable (by simp) z)
        (fun z _ => by simpa only [Real.norm_eq_abs] using abs_deriv_spatialCutoff_le z)
        convex_univ (mem_univ b') (mem_univ a')
    refine ⟨by positivity, by positivity, fun z _ =>
        ((abs_iteratedDeriv_spatialCutoff_le (j := 0) (by decide) z).trans' (by
          rw [iteratedDeriv_zero])).trans hDouble, fun a' _ b' _ => ?_⟩
    have hSupC (z : ℝ) : ‖Complex.ofReal (spatialCutoff z)‖ ≤ C := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_zero] using
        abs_iteratedDeriv_spatialCutoff_le (j := 0) (by decide) z
    have hLipC (x₁ x₂ : ℝ) : ‖Complex.ofReal (spatialCutoff x₁) - Complex.ofReal (spatialCutoff x₂)‖ ≤
        C * |x₁ - x₂| := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip x₁ x₂
    have hH := AppC.Lemma04CommutatorExtension.norm_sub_le_holder_of_bound_and_lipschitz
      hσ₀.le hσ₁.le hC hSupC hLipC b' a'
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH
  have hDerivCutHB : HolderBound univ (α / 2) (2 * spatialCutoffJetBound) (2 * spatialCutoffJetBound)
      (deriv spatialCutoff) := by
    let C := spatialCutoffJetBound
    have hC : 0 ≤ C := zero_le_one.trans one_le_spatialCutoffJetBound
    have hDouble : C ≤ 2 * C := by linarith only [hC]
    have hSm : ContDiff ℝ 2 spatialCutoff := contDiff_spatialCutoff.of_le (by simp)
    have hSecond (z : ℝ) : ‖deriv (deriv spatialCutoff) z‖ ≤ C := by
      have h := abs_iteratedDeriv_spatialCutoff_le (j := 2) (by decide) z
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      simpa only [Real.norm_eq_abs] using h
    have hLip (a' b' : ℝ) : |deriv spatialCutoff a' - deriv spatialCutoff b'| ≤ C * |a' - b'| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (s := univ) (f := deriv spatialCutoff)
        (fun z _ => hSm.differentiable_deriv_two z) (fun z _ => hSecond z)
        convex_univ (mem_univ b') (mem_univ a')
    refine ⟨by positivity, by positivity, fun z _ => (abs_deriv_spatialCutoff_le z).trans hDouble,
        fun a' _ b' _ => ?_⟩
    have hSupC (z : ℝ) : ‖Complex.ofReal (deriv spatialCutoff z)‖ ≤ C := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_deriv_spatialCutoff_le z
    have hLipC (x₁ x₂ : ℝ) : ‖Complex.ofReal (deriv spatialCutoff x₁) - Complex.ofReal (deriv spatialCutoff x₂)‖ ≤
        C * |x₁ - x₂| := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip x₁ x₂
    have hH := AppC.Lemma04CommutatorExtension.norm_sub_le_holder_of_bound_and_lipschitz
      hσ₀.le hσ₁.le hC hSupC hLipC b' a'
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH
  have hSubM : Icc (-(M / 2)) (M / 2) ⊆ Icc (-M) M := fun z hz =>
    ⟨by linarith only [hz.1, hM4], by linarith only [hz.2, hM4]⟩
  have hHB9 : HolderBound (Icc (-(M / 2)) (M / 2)) (α / 2) D₁₀ D₁₀ (iteratedDeriv 9 (b r)) :=
    ⟨hD₁₀_pos, hD₁₀_pos, fun x hx => hHighD 9 (by decide) (by decide) x (hSubM hx),
      fun x hx y hy => hHighDiff 9 (by decide) (by decide) y (hSubM hy) x (hSubM hx)⟩
  have hHB10 : HolderBound (Icc (-(M / 2)) (M / 2)) (α / 2) D₁₀ D₁₀ (iteratedDeriv 10 (b r)) :=
    ⟨hD₁₀_pos, hD₁₀_pos, fun x hx => hHighD 10 (by decide) le_rfl x (hSubM hx),
      fun x hx y hy => hHighDiff 10 (by decide) le_rfl y (hSubM hy) x (hSubM hx)⟩
  have hCutOut : ∀ y ∉ Icc (-2 : ℝ) 2, spatialCutoff y = 0 := fun y hy =>
    spatialCutoff_eq_zero (le_of_lt (lt_of_not_ge fun h => hy (abs_le.mp h)))
  have hDerivCutOut : ∀ y ∉ Icc (-2 : ℝ) 2, deriv spatialCutoff y = 0 := fun y hy => by
    have hNear : {z : ℝ | 2 < |z|} ∈ 𝓝 y :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge fun h => hy (abs_le.mp h))
    have hEq : spatialCutoff =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset hNear fun z hz => spatialCutoff_eq_zero hz.le
    rw [hEq.deriv_eq, deriv_const]
  have hFirst := holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos h1L hScaleLe
    h2Scale hDerivCutHB hDerivCutOut hHB9
  have hSecond := (holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos h1L hScaleLe
    h2Scale hCutHB hCutOut hHB10).scale (scale r)
  have hSumHB := hFirst.add_same hSecond
  have hCoeff : 2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2)) +
      |scale r| * (2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2))) ≤ H_u9 := by
    have hPowL : L_dil ^ (α / 2) ≤ L_dil := by
      calc
        L_dil ^ (α / 2) ≤ L_dil ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1L hσ₁.le
        _ = L_dil := Real.rpow_one L_dil
    have hTerm : 2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2)) ≤
        4 * spatialCutoffJetBound * D₁₀ * L_dil := by
      have hMul : D₁₀ * L_dil ^ (α / 2) ≤ D₁₀ * L_dil := mul_le_mul_of_nonneg_left hPowL hD₁₀_pos
      calc
        2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2)) ≤
            4 * spatialCutoffJetBound * (D₁₀ * L_dil) := by
          have hJ4 : 0 ≤ 4 * spatialCutoffJetBound := by linarith only [hJet_pos]
          linarith only [mul_le_mul_of_nonneg_left hMul hJ4]
        _ = 4 * spatialCutoffJetBound * D₁₀ * L_dil := by ring
    have h1L_nonneg : 0 ≤ 1 + L_dil := by linarith only [h1L]
    have hScaleLeAbs : |scale r| ≤ L_dil := by rw [abs_of_pos hScalePos]; exact hScaleLe
    have hMul2 : 2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2)) +
        |scale r| * (2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2))) ≤
        (1 + L_dil) * (4 * spatialCutoffJetBound * D₁₀ * L_dil) := by
      have hNonnegT : 0 ≤ 2 * (2 * spatialCutoffJetBound) * (D₁₀ * L_dil ^ (α / 2)) :=
        hFirst.bound_nonneg
      calc
        _ ≤ 1 * (4 * spatialCutoffJetBound * D₁₀ * L_dil) +
            L_dil * (4 * spatialCutoffJetBound * D₁₀ * L_dil) :=
          add_le_add (by linarith only [hTerm]) (mul_le_mul hScaleLeAbs hTerm hNonnegT (by linarith only [h1L]))
        _ = (1 + L_dil) * (4 * spatialCutoffJetBound * D₁₀ * L_dil) := by ring
    refine hMul2.trans ?_
    dsimp only [H_u9]
    have hLL : L_dil ≤ 2 * (1 + L_dil) := by linarith only [h1L]
    have hPos4 : 0 ≤ 4 * spatialCutoffJetBound * D₁₀ * (1 + L_dil) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hJet_pos])) hD₁₀_pos) h1L_nonneg
    calc
      (1 + L_dil) * (4 * spatialCutoffJetBound * D₁₀ * L_dil) =
          (4 * spatialCutoffJetBound * D₁₀ * (1 + L_dil)) * L_dil := by ring
      _ ≤ (4 * spatialCutoffJetBound * D₁₀ * (1 + L_dil)) * (2 * (1 + L_dil)) :=
        mul_le_mul_of_nonneg_left hLL hPos4
      _ = 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀ := by ring
  refine ⟨hu9Cont, hSup, fun x y => ?_⟩
  exact ((hSumHB.weaken hCoeff hCoeff).congr fun z _ => (hDerivEq z).symm).abs_sub_le
    y (mem_univ y) x (mem_univ x)

private theorem spatialCutoff_holderBound {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    HolderBound univ σ (2 * spatialCutoffJetBound) (2 * spatialCutoffJetBound) spatialCutoff := by
  let C := spatialCutoffJetBound
  have hC : 0 ≤ C := zero_le_one.trans one_le_spatialCutoffJetBound
  have hDouble : C ≤ 2 * C := by linarith only [hC]
  have hLip (a' b' : ℝ) : |spatialCutoff a' - spatialCutoff b'| ≤ C * |a' - b'| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (s := univ) (f := spatialCutoff)
      (fun z _ => contDiff_spatialCutoff.differentiable (by simp) z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using abs_deriv_spatialCutoff_le z)
      convex_univ (mem_univ b') (mem_univ a')
  refine ⟨by positivity, by positivity, fun z _ =>
      ((abs_iteratedDeriv_spatialCutoff_le (j := 0) (by decide) z).trans' (by
        rw [iteratedDeriv_zero])).trans hDouble, fun a' _ b' _ => ?_⟩
  have hSupC (z : ℝ) : ‖Complex.ofReal (spatialCutoff z)‖ ≤ C := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_zero] using
      abs_iteratedDeriv_spatialCutoff_le (j := 0) (by decide) z
  have hLipC (x₁ x₂ : ℝ) : ‖Complex.ofReal (spatialCutoff x₁) - Complex.ofReal (spatialCutoff x₂)‖ ≤
      C * |x₁ - x₂| := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip x₁ x₂
  have hH := AppC.Lemma04CommutatorExtension.norm_sub_le_holder_of_bound_and_lipschitz
    hσ₀.le hσ₁.le hC hSupC hLipC b' a'
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH

private theorem windowCutoff_holderBound {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M) :
    HolderBound univ σ (2 * bumpBound 3) (2 * bumpBound 3) (windowCutoff M) := by
  let C := bumpBound 3
  have hC : 0 ≤ C := zero_le_one.trans (one_le_bumpBound 3)
  have hDouble : C ≤ 2 * C := by linarith only [hC]
  have hSm : ContDiff ℝ 1 (windowCutoff M) := contDiff_windowCutoff M (n := ⊤) |>.of_le (by simp)
  have hDer (z : ℝ) : ‖deriv (windowCutoff M) z‖ ≤ C := by
    have h := abs_iteratedDeriv_windowCutoff_le hM (by decide : 1 ≤ 3) z
    rw [iteratedDeriv_one] at h
    simpa only [Real.norm_eq_abs] using h
  have hLip (a' b' : ℝ) : |windowCutoff M a' - windowCutoff M b'| ≤ C * |a' - b'| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (s := univ) (f := windowCutoff M)
      (fun z _ => hSm.differentiable (by decide) z) (fun z _ => hDer z)
      convex_univ (mem_univ b') (mem_univ a')
  refine ⟨by positivity, by positivity, fun z _ =>
      ((abs_iteratedDeriv_windowCutoff_le hM (by decide : 0 ≤ 3) z).trans' (by
        rw [iteratedDeriv_zero])).trans hDouble, fun a' _ b' _ => ?_⟩
  have hSupC (z : ℝ) : ‖Complex.ofReal (windowCutoff M z)‖ ≤ C := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_zero] using
      abs_iteratedDeriv_windowCutoff_le hM (by decide : 0 ≤ 3) z
  have hLipC (x₁ x₂ : ℝ) : ‖Complex.ofReal (windowCutoff M x₁) - Complex.ofReal (windowCutoff M x₂)‖ ≤
      C * |x₁ - x₂| := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip x₁ x₂
  have hH := AppC.Lemma04CommutatorExtension.norm_sub_le_holder_of_bound_and_lipschitz
    hσ₀.le hσ₁.le hC hSupC hLipC b' a'
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH

private theorem scaled_u9_holder_bounds {α L A K KE BD M₂ T t₀ z₀ M r : ℝ} {Z : ℝ → ℝ}
    {F : WindowFamily L α A K KE BD M₂} {B : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀))
    (hM16 : 16 * centralHalfWidth K ≤ M) (hAE : A * F.u t₀ z₀ ≤ 1) :
    let ρ := graphLift F.h t₀ z₀
    let b := windowChart (graphLift F.h) Z t₀ ρ
    let e := win.cylinderStrain
    let scale := dilation e
    let L_dil := Real.exp (2 * (K + 2))
    let f_u9 := fun y => spatialCutoff (y / scale r) * iteratedDeriv 9 (localizedRadius M (b r)) y
    let D₁₀ := (2 : ℝ) ^ (12 : ℕ) * B
    let H_f := 8 * spatialCutoffJetBound * (1 + L_dil) ^ 4 * D₁₀
    ContDiff ℝ 1 f_u9 ∧ (∀ y, |f_u9 y| ≤ H_f) ∧
      (∀ y₁ y₂, |deriv f_u9 y₁ - deriv f_u9 y₂| ≤ H_f * |y₁ - y₂| ^ (α / 2)) := by
  intro ρ b e scale L_dil f_u9 D₁₀ H_f
  obtain ⟨hu9Cont, hu9Sup, hu9Deriv⟩ := u9_slice_holder_bounds hα hα₁ hA hK hB hT ht₀ hN win hr hM16 hAE
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
  have hM0 : 0 ≤ M := by linarith only [ha4, hM16]
  have hScaleMem := win.cylinderDilation_mem hM0 hr
  have hScalePos : 0 < scale r := dilation_pos e r
  have hInvLe : (scale r)⁻¹ ≤ L_dil := by
    rw [inv_le_iff_one_le_mul₀ hScalePos]
    have hLow : L_dil⁻¹ ≤ scale r := by
      simpa only [L_dil, Real.exp_neg] using hScaleMem.1
    calc
      1 = L_dil⁻¹ * L_dil := (inv_mul_cancel₀ (Real.exp_pos _).ne').symm
      _ ≤ scale r * L_dil := mul_le_mul_of_nonneg_right hLow (Real.exp_pos _).le
      _ = L_dil * scale r := mul_comm _ _
  have h1L : 1 ≤ L_dil := Real.one_le_exp (by positivity)
  have hFuEq : f_u9 = fun y => (spatialCutoff ((scale r)⁻¹ * y) *
      iteratedDeriv 9 (localizedRadius M (b r)) (scale r * ((scale r)⁻¹ * y))) := by
    funext y
    dsimp only [f_u9]
    rw [show y / scale r = (scale r)⁻¹ * y by ring, mul_inv_cancel_left₀ hScalePos.ne']
  have hLin : ContDiff ℝ 1 (fun y => (scale r)⁻¹ * y) := contDiff_const.mul contDiff_id
  have hfCont : ContDiff ℝ 1 f_u9 := by
    have hFuEq' : f_u9 = fun y => (spatialCutoff ((scale r)⁻¹ * y) *
        iteratedDeriv 9 (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r))
          (dilation win.cylinderStrain r * ((scale r)⁻¹ * y))) := hFuEq
    rw [hFuEq']
    exact hu9Cont.comp hLin
  have hfSup : ∀ y, |f_u9 y| ≤ H_f := fun y => by
    rw [hFuEq]
    refine (hu9Sup ((scale r)⁻¹ * y)).trans ?_
    have hD₁₀_pos : 0 ≤ D₁₀ := by dsimp only [D₁₀]; positivity
    have hJet_pos : 0 ≤ 8 * spatialCutoffJetBound := by
      have := one_le_spatialCutoffJetBound; positivity
    have hPow24 : (1 + L_dil) ^ 2 ≤ (1 + L_dil) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [h1L]) (by decide)
    dsimp only [H_f]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow24 hJet_pos) hD₁₀_pos
  have hfDerivEq : ∀ y, deriv f_u9 y = (scale r)⁻¹ *
      deriv (fun x => spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x))
        ((scale r)⁻¹ * y) := fun y => by
    let u₉ := fun x => spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)
    have huAt : DifferentiableAt ℝ u₉ ((scale r)⁻¹ * y) := hu9Cont.differentiable (by decide) _
    have hComp : HasDerivAt (fun z => u₉ ((scale r)⁻¹ * z)) (deriv u₉ ((scale r)⁻¹ * y) * (scale r)⁻¹) y := by
      simpa only [Function.comp_def] using huAt.hasDerivAt.comp y (hasDerivAt_const_mul (scale r)⁻¹)
    rw [hFuEq, hComp.deriv, mul_comm]
  refine ⟨hfCont, hfSup, fun y₁ y₂ => ?_⟩
  rw [hfDerivEq y₁, hfDerivEq y₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hScalePos)]
  have hSub := hu9Deriv ((scale r)⁻¹ * y₁) ((scale r)⁻¹ * y₂)
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hScalePos),
    Real.mul_rpow (inv_nonneg.mpr hScalePos.le) (abs_nonneg _)] at hSub
  have hPowInv : ((scale r)⁻¹) ^ (α / 2) ≤ L_dil := by
    have h1 : ((scale r)⁻¹) ^ (α / 2) ≤ L_dil ^ (α / 2) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hScalePos.le) hInvLe (by linarith only [hα])
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le h1L (by linarith only [hα₁])).trans_eq (Real.rpow_one _))
  have hInvH : 0 ≤ 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀ := by
    have := one_le_spatialCutoffJetBound; dsimp only [D₁₀]; positivity
  calc
    (scale r)⁻¹ * |deriv _ ((scale r)⁻¹ * y₁) - deriv _ ((scale r)⁻¹ * y₂)| ≤
        L_dil * (8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀ *
          (((scale r)⁻¹) ^ (α / 2) * |y₁ - y₂| ^ (α / 2))) :=
      mul_le_mul hInvLe hSub (abs_nonneg _) (by linarith only [h1L])
    _ = ((L_dil * ((scale r)⁻¹) ^ (α / 2)) * (8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀)) *
          |y₁ - y₂| ^ (α / 2) := by ring
    _ ≤ ((L_dil * L_dil) * (8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀)) * |y₁ - y₂| ^ (α / 2) := by
      gcongr
    _ ≤ ((1 + L_dil) ^ 2 * (8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀)) * |y₁ - y₂| ^ (α / 2) := by
      have hSq : L_dil * L_dil ≤ (1 + L_dil) ^ 2 := by nlinarith only [h1L]
      gcongr
    _ = H_f * |y₁ - y₂| ^ (α / 2) := by dsimp only [H_f]; ring

private theorem dilated_cutoff_bounds {K scale_r : ℝ} (hK : 0 ≤ K) (hScalePos : 0 < scale_r)
    (hScaleLow : Real.exp (-(2 * (K + 2))) ≤ scale_r) (hScaleHigh : scale_r ≤ Real.exp (2 * (K + 2))) :
    let L_dil := Real.exp (2 * (K + 2))
    let χ_dil := dilateCutoff scale_r hScalePos spatialCutoffSchwartz
    let J_dil := L_dil ^ 3 * spatialCutoffJetBound
    (∀ x ∈ tsupport (χ_dil : ℝ → ℝ), |x| ≤ centralHalfWidth K) ∧
      (∀ x, |χ_dil x| ≤ J_dil) ∧
      (∀ x, |deriv (χ_dil : ℝ → ℝ) x| ≤ J_dil) ∧
      (∀ x, |deriv (deriv (χ_dil : ℝ → ℝ)) x| ≤ J_dil) ∧
      (∀ x, |deriv (deriv (deriv (χ_dil : ℝ → ℝ))) x| ≤ J_dil) := by
  intro L_dil χ_dil J_dil
  have h1L : 1 ≤ L_dil := Real.one_le_exp (by positivity)
  have hInvLe : scale_r⁻¹ ≤ L_dil := by
    rw [inv_le_iff_one_le_mul₀ hScalePos]
    have hLow : L_dil⁻¹ ≤ scale_r := by simpa only [L_dil, Real.exp_neg] using hScaleLow
    calc
      1 = L_dil⁻¹ * L_dil := (inv_mul_cancel₀ (Real.exp_pos _).ne').symm
      _ ≤ scale_r * L_dil := mul_le_mul_of_nonneg_right hLow (Real.exp_pos _).le
      _ = L_dil * scale_r := mul_comm _ _
  have hApply (x : ℝ) : (χ_dil : ℝ → ℝ) x = spatialCutoff (scale_r⁻¹ * x) :=
    dilateCutoff_apply scale_r hScalePos spatialCutoffSchwartz x
  have hSupp : tsupport (χ_dil : ℝ → ℝ) ⊆ Icc (-(centralHalfWidth K)) (centralHalfWidth K) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hNot
    have hGt : centralHalfWidth K < |x| := lt_of_not_ge fun h => hNot (abs_le.mp h)
    have h2 : 2 ≤ |scale_r⁻¹ * x| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hScalePos), le_inv_mul_iff₀ hScalePos]
      have hC : centralHalfWidth K = 2 * L_dil := rfl
      linarith only [hGt, hScaleHigh, hC]
    exact (Function.mem_support.mp hx) (by rw [hApply, spatialCutoff_eq_zero h2])
  have hDer (j : ℕ) (hj3 : j ≤ 3) (x : ℝ) : |iteratedDeriv j (χ_dil : ℝ → ℝ) x| ≤ J_dil := by
    have hEqFun : (χ_dil : ℝ → ℝ) = fun y => spatialCutoff (scale_r⁻¹ * y) := funext hApply
    rw [hEqFun, iteratedDeriv_comp_const_mul (contDiff_spatialCutoff.of_le (by simp)) scale_r⁻¹]
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hScalePos)]
    have hPow : (scale_r⁻¹) ^ j ≤ L_dil ^ 3 :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hScalePos.le) hInvLe j).trans
        (pow_le_pow_right₀ h1L hj3)
    exact mul_le_mul hPow (abs_iteratedDeriv_spatialCutoff_le hj3 _) (abs_nonneg _)
      (pow_nonneg (by positivity) 3)
  refine ⟨fun x hx => abs_le.mpr (hSupp hx), ?_, ?_, ?_, ?_⟩
  · intro x; simpa only [iteratedDeriv_zero] using hDer 0 (by decide) x
  · intro x; simpa only [iteratedDeriv_one] using hDer 1 (by decide) x
  · intro x
    have h := hDer 2 (by decide) x
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  · intro x
    have h := hDer 3 (by decide) x
    rwa [show (3 : ℕ) = 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one] at h

private theorem interior_windowNinthJet_fderiv {L α A K KE BD M₂ T t₀ z₀ M r ζ : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hK : 0 ≤ K)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ Ioo (-(min 1 (t₀ / graphLift F.h t₀ z₀))) 0)
    (hM16 : 16 * centralHalfWidth K ≤ M)
    (hC6_eq : ∀ s ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ x : ℝ, |x| ≤ M / 4 →
      HasDerivWithinAt
        (fun q => windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) q x)
        (frameGraphOperator
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s 0)
          (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ (graphLift F.h t₀ z₀) s)
          (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s)) x +
         AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ s x)
        (normalizedTimes t₀ (graphLift F.h t₀ z₀)) s)
    {H_force frozen : ℝ → ℝ}
    (hForce9 : ∀ x, |x| ≤ centralHalfWidth K →
      iteratedDeriv 9 (fun z =>
        frameGraphOperator
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r 0)
          (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ (graphLift F.h t₀ z₀) r)
          (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)) z +
        AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r z) x =
        frozen x -
          win.cylinderStrain r * x * deriv (iteratedDeriv 9 (localizedRadius M
            (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r))) x -
          9 * win.cylinderStrain r * iteratedDeriv 9 (localizedRadius M
            (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)) x + H_force x)
    (hζ : |ζ| ≤ centralHalfWidth K) :
    let ρ := graphLift F.h t₀ z₀
    let b := windowChart (graphLift F.h) Z t₀ ρ
    let e := win.cylinderStrain
    ∃ D : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (windowNinthJet M b) D (ζ, r) ∧
        D (0, 1) = frozen ζ - e r * ζ * D (1, 0) -
          9 * e r * windowNinthJet M b (ζ, r) + H_force ζ := by
  intro ρ b e
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM₀ : 0 < M := by linarith only [hM4]
  have hrMem : r ∈ normalizedTimes t₀ ρ := ⟨hr.1.le, hr.2.le⟩
  have hPhysMem : physicalTime t₀ ρ r ∈ Ioo 0 F.tb := by
    have hLo : -(t₀ / ρ) < r := (neg_le_neg (min_le_right 1 (t₀ / ρ))).trans_lt hr.1
    have hMul := mul_lt_mul_of_pos_left hLo win.radius_pos
    rw [mul_neg, mul_comm ρ, div_mul_cancel₀ _ win.radius_pos.ne'] at hMul
    have hHi : physicalTime t₀ ρ r < t₀ := by
      dsimp only [physicalTime]
      linarith only [mul_neg_of_pos_of_neg win.radius_pos hr.2]
    exact ⟨by dsimp only [physicalTime]; linarith only [hMul], hHi.trans_le (ht₀.2.trans hT.2)⟩
  have hOpenJ : IsOpen (Ioo (-(min 1 (t₀ / ρ))) 0) := isOpen_Ioo
  have hrNhds : Ioo (-(min 1 (t₀ / ρ))) 0 ∈ 𝓝 r := hOpenJ.mem_nhds hr
  have hZDeriv : HasDerivAt Z (ρ * graphMeanVelocity F.h F.velocity (physicalTime t₀ ρ r) (Z r)) r :=
    (win.trajectory r hrMem).hasDerivAt (Filter.mem_of_superset hrNhds fun q hq => ⟨hq.1.le, hq.2.le⟩)
  have hζM2 : |ζ| < M / 2 := hζ.trans_lt (by linarith only [ha4, hM16])
  have hh1 : ContDiffOn ℝ ((1 : ℕ∞ω) + (9 : ℕ∞ω)) (Function.uncurry (graphLift F.h)) (Ioo 0 F.tb ×ˢ univ) :=
    F.smooth_positive_time.of_le (by simp)
  have hDiffAt := differentiableAt_localizedWindow_spatialJet (h := graphLift F.h) (Z := Z)
    (a := 0) (b := F.tb) (t₀ := t₀) (ρ := ρ) (t := r) (x := ζ) (M := M)
    9 hh1 hPhysMem hZDeriv.differentiableAt hM₀ hζM2
  let D : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (windowNinthJet M b) (ζ, r)
  have hD : HasFDerivAt (windowNinthJet M b) D (ζ, r) := hDiffAt.hasFDerivAt
  refine ⟨D, hD, ?_⟩
  have hPath1 : HasDerivAt (fun x : ℝ => (x, r)) (1, 0) ζ :=
    (hasDerivAt_id ζ).prodMk (hasDerivAt_const ζ r)
  have hD10 : D (1, 0) = deriv (iteratedDeriv 9 (localizedRadius M (b r))) ζ := by
    have h1 := (hD.comp_hasDerivAt ζ hPath1).deriv
    change deriv (fun x : ℝ => iteratedDeriv 9 (localizedRadius M (b r)) x) ζ = D (1, 0) at h1
    exact h1.symm
  have hhMixed : ContDiffOn ℝ ((9 : ℕ∞ω) + 1) (Function.uncurry (graphLift F.h)) (Ioo 0 F.tb ×ˢ univ) :=
    F.smooth_positive_time.of_le (by simp)
  have hMixedDeriv := hasDerivAt_localizedWindow_spatialJet_eq_mixed (h := graphLift F.h) (Z := Z)
    (a := 0) (b := F.tb) (t₀ := t₀) (ρ := ρ) (t := r) (x := ζ) (M := M)
    9 win.radius_pos hhMixed hPhysMem hZDeriv hM₀ hζM2
  have hPath2 : HasDerivAt (fun q : ℝ => (ζ, q)) (0, 1) r :=
    (hasDerivAt_const r ζ).prodMk (hasDerivAt_id r)
  have hD01 : D (0, 1) = iteratedDeriv 9 (fun z =>
      deriv (fun q => localizedRadius M (b q) z) r) ζ := by
    have h2 := (hD.comp_hasDerivAt r hPath2).deriv
    have hEq := h2.symm.trans hMixedDeriv.deriv
    exact hEq
  have hNearM4 : {z : ℝ | |z| < M / 4} ∈ 𝓝 ζ :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (hζ.trans_lt (by linarith only [ha4, hM16]))
  have hRHS_ev : (fun z => deriv (fun q => localizedRadius M (b q) z) r) =ᶠ[𝓝 ζ]
      fun z => frameGraphOperator (b r 0)
        (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r)
        (localizedRadius M (b r)) z +
        AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r z := by
    filter_upwards [hNearM4] with z hz
    have hLocEq : ∀ q : ℝ, localizedRadius M (b q) z = b q z := fun q => by
      change b q 0 + windowCutoff M z * (b q z - b q 0) = b q z
      rw [windowCutoff_eq_one hM₀ (by linarith only [hz.le, hM₀]), one_mul]
      ring
    simp_rw [hLocEq]
    exact ((hC6_eq r hrMem z hz.le).hasDerivAt
      (Filter.mem_of_superset hrNhds fun q hq => ⟨hq.1.le, hq.2.le⟩)).deriv
  rw [hD01, hRHS_ev.iteratedDeriv_eq 9, hForce9 ζ hζ, hD10]
  rfl

private theorem holderBound_dilate {v : ℝ → ℝ} {M₀ scale_r L_dil σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM₀ : 0 ≤ M₀) (hScalePos : 0 < scale_r)
    (hL : 1 ≤ L_dil) (hScaleLe : scale_r ≤ L_dil)
    (hvSup : ∀ x, |v x| ≤ M₀) (hvMod : ∀ x y, |v x - v y| ≤ M₀ * |x - y| ^ σ) :
    HolderBound univ σ (L_dil * M₀) (L_dil * M₀) (fun x => v (scale_r * x)) := by
  have hBound : M₀ ≤ L_dil * M₀ := le_mul_of_one_le_left hM₀ hL
  refine ⟨by positivity, by positivity, fun x _ => (hvSup _).trans hBound, fun y _ x _ => ?_⟩
  have hSub := hvMod (scale_r * x) (scale_r * y)
  rw [← mul_sub, abs_mul, abs_of_pos hScalePos, Real.mul_rpow hScalePos.le (abs_nonneg _)] at hSub
  have hPow : scale_r ^ σ ≤ L_dil :=
    (Real.rpow_le_rpow hScalePos.le hScaleLe hσ₀.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hL hσ₁.le).trans_eq (Real.rpow_one _))
  calc
    |v (scale_r * x) - v (scale_r * y)| ≤ M₀ * (scale_r ^ σ * |x - y| ^ σ) := hSub
    _ = M₀ * scale_r ^ σ * |x - y| ^ σ := by ring
    _ ≤ (L_dil * M₀) * |x - y| ^ σ :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hPow hM₀).trans_eq (mul_comm _ _))
        (Real.rpow_nonneg (abs_nonneg _) _)

private theorem realProfileLInf_add {f g : ℝ → ℝ} {Hf Hg Hfg : ℝ}
    (hfgC : Continuous (fun x => f x + g x)) (hfgB : ∀ x, |f x + g x| ≤ Hfg)
    (hfC : Continuous f) (hfB : ∀ x, |f x| ≤ Hf)
    (hgC : Continuous g) (hgB : ∀ x, |g x| ≤ Hg) :
    Lp.toTemperedDistribution (realProfileLInf hfgC hfgB) =
      Lp.toTemperedDistribution (realProfileLInf hfC hfB) +
        Lp.toTemperedDistribution (realProfileLInf hgC hgB) := by
  ext1 φ
  change (Lp.toTemperedDistribution (realProfileLInf hfgC hfgB)) φ =
    (Lp.toTemperedDistribution (realProfileLInf hfC hfB)) φ +
      (Lp.toTemperedDistribution (realProfileLInf hgC hgB)) φ
  simp only [Lp.toTemperedDistribution_apply]
  have hIf : Integrable (fun x : ℝ => φ x • (realProfileLInf hfC hfB) x) volume := by
    refine (φ.integrable.bdd_mul (c := Hf) (f := ⇑(realProfileLInf hfC hfB))
        (Lp.aestronglyMeasurable (realProfileLInf hfC hfB)) ?_).congr
      (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul, mul_comm])
    filter_upwards [realProfileLInf_ae hfC hfB] with x hx
    simpa only [hx, Complex.norm_real, Real.norm_eq_abs] using hfB x
  have hIg : Integrable (fun x : ℝ => φ x • (realProfileLInf hgC hgB) x) volume := by
    refine (φ.integrable.bdd_mul (c := Hg) (f := ⇑(realProfileLInf hgC hgB))
        (Lp.aestronglyMeasurable (realProfileLInf hgC hgB)) ?_).congr
      (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul, mul_comm])
    filter_upwards [realProfileLInf_ae hgC hgB] with x hx
    simpa only [hx, Complex.norm_real, Real.norm_eq_abs] using hgB x
  rw [← integral_add hIf hIg]
  apply integral_congr_ae
  filter_upwards [realProfileLInf_ae hfgC hfgB, realProfileLInf_ae hfC hfB,
    realProfileLInf_ae hgC hgB] with x h1 h2 h3
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  push_cast
  ring

private theorem dilatedCylinderCommutator_add (R e a : ℝ) (χ : 𝓢(ℝ, ℝ)) (U V : 𝓢'(ℝ, ℂ)) :
    dilatedCylinderCommutator R e a χ (U + V) =
      dilatedCylinderCommutator R e a χ U + dilatedCylinderCommutator R e a χ V := by
  ext1 φ
  let m : ℝ → ℂ := fun ξ => dilatedSymbol R e a (2 * Real.pi * ξ)
  let χC : ℝ → ℂ := fun x => (χ x : ℂ)
  change (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m (U + V)) -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC (U + V))) φ =
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U)) φ +
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m V) -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC V)) φ
  simp only [map_add]
  change (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) φ +
      TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m V) φ) -
      (lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U) φ +
        lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC V) φ) =
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) φ -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U) φ) +
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m V) φ -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC V) φ)
  ring

private theorem holderBound_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} {σ : ℝ} {B : ι → ℝ} (hf : ∀ i ∈ s, HolderBound S σ (B i) (B i) (f i)) :
    HolderBound S σ (∑ i ∈ s, B i) (∑ i ∈ s, B i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨le_rfl, le_rfl, fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  | @insert i s hi ih =>
      have hiB := hf i (Finset.mem_insert_self i s)
      have hsB := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hSum := hiB.add_same hsB
      simp only [Finset.sum_insert hi]
      exact hSum

private theorem interior_cutoffState_forcing_slice {α L A K KE BD M₂ T t₀ z₀ M r : ℝ}
    {Z : ℝ → ℝ} {F : WindowFamily L α A K KE BD M₂}
    {B c p_exp c_sep C_sep C_loc_comm C_interp P_cut K_cut C_loc D_forcing Bv_unif D_budget H_evol : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ Ioo (-(min 1 (t₀ / graphLift F.h t₀ z₀))) 0)
    (hDil : HasDerivAt (dilation win.cylinderStrain)
      (win.cylinderStrain r * dilation win.cylinderStrain r) r)
    (hM16 : 16 * centralHalfWidth K ≤ M)
    (_hc : 0 < c) (hc_sep_le : c ≤ c_sep / 8)
    (hC_sep : 0 < C_sep) (hC_loc_comm : 0 < C_loc_comm) (hC_interp : 0 < C_interp)
    (hC_loc_def : C_loc = max C_interp
      (Real.exp (2 * (K + 2)) * C_loc_comm * (Real.exp (2 * (K + 2)) ^ 3 * spatialCutoffJetBound) *
        (4 * bumpBound 3 * C_interp)))
    (hP_cut_def : P_cut = 4 * spatialCutoffJetBound * Real.exp (2 * (K + 2)))
    (hK_cut_def : K_cut = 4 * spatialCutoffJetBound + 18 * (K + 2) + 1)
    (hD_budget_def : D_budget = max D_forcing
      (Real.exp (2 * (K + 2)) * C_sep * (Real.exp (2 * (K + 2)) ^ 3 * spatialCutoffJetBound) * 2 * (2 * Bv_unif)))
    (hp_exp : 0 ≤ p_exp)
    (_hH_evol_def : H_evol = K_cut * (P_cut + 1) * (C_loc + 1) *
      (F.u t₀ z₀ ^ (4 + α) * (1 + (1 + B) ^ (5 / 6 : ℝ))))
    (hC6_eq : ∀ s ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ ζ : ℝ, |ζ| ≤ M / 4 →
      HasDerivWithinAt
        (fun q => windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) q ζ)
        (frameGraphOperator
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s 0)
          (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ (graphLift F.h t₀ z₀) s)
          (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s)) ζ +
         AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ s ζ)
        (normalizedTimes t₀ (graphLift F.h t₀ z₀)) s)
    (hForce9 :
      let ρ := graphLift F.h t₀ z₀
      let bSharp := localizedRadius M (windowChart (graphLift F.h) Z t₀ ρ r)
      let R_r := windowChart (graphLift F.h) Z t₀ ρ r 0
      let T_r := normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r
      let e_r := backgroundStrain R_r T_r
      ContDiff ℝ ∞ bSharp ∧
      (∃ Bv ≥ (0 : ℝ), ∃ (hCv : Continuous (iteratedDeriv 9 bSharp))
          (hBv : ∀ x, |iteratedDeriv 9 bSharp x| ≤ Bv),
        ∃ (H_force frozen : ℝ → ℝ) (Bf : ℝ), 0 ≤ Bf ∧
          ∃ (hCf : Continuous frozen) (hBf : ∀ x, |frozen x| ≤ Bf),
          Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
            lineMultiplier (cylinderAngularSymbol R_r e_r)
              (Lp.toTemperedDistribution (realProfileLInf hCv hBv)) ∧
          HolderBound (Icc (-(centralHalfWidth K)) (centralHalfWidth K)) (α / 2)
            (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
            (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
            H_force ∧
          ∀ ζ, |ζ| ≤ centralHalfWidth K →
            iteratedDeriv 9 (fun x => frameGraphOperator R_r T_r bSharp x +
              AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r x) ζ =
              frozen ζ - e_r * ζ * deriv (iteratedDeriv 9 bSharp) ζ -
                9 * e_r * iteratedDeriv 9 bSharp ζ + H_force ζ))
    (hInterp9 :
      let b_r := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r
      let D9 := C_interp * F.u t₀ z₀ ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)
      (∀ x ∈ Icc (-(M / 2)) (M / 2), |iteratedDeriv 9 b_r x| ≤ D9) ∧
      (∀ x ∈ Icc (-(M / 2)) (M / 2), ∀ y ∈ Icc (-(M / 2)) (M / 2),
        |iteratedDeriv 9 b_r x - iteratedDeriv 9 b_r y| ≤ D9 * |x - y| ^ (α / 2)))
    (hCommLoc : ∀ R' ∈ Icc (1 / 2 : ℝ) 2, ∀ e' : ℝ, |e'| ≤ 2 * (K + 2) →
      ∀ (χ : 𝓢(ℝ, ℝ)) {J H : ℝ} {f : ℝ → ℝ}, 0 ≤ J → 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ (α / 2)) →
      (∀ x, |deriv χ x| ≤ J) → (∀ x, |deriv (deriv χ) x| ≤ J) →
      (∀ x, |deriv (deriv (deriv χ)) x| ≤ J) →
      ∃ v : ℝ → ℝ, Continuous v ∧ (∀ x, |v x| ≤ C_loc_comm * J * H) ∧
        (∀ x y : ℝ, |v x - v y| ≤ C_loc_comm * J * H * |x - y| ^ (α / 2)) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          AppC.Lemma04CommutatorExtension.cylinderAngularCommutator R' e' χ
              (Lp.toTemperedDistribution (realProfileLInf hf hbound)) φ =
            ∫ x : ℝ, φ x * (v x : ℂ))
    (hCommSep : ∀ R' ∈ Icc (1 / 2 : ℝ) 2, ∀ e' : ℝ, |e'| ≤ 2 * (K + 2) →
      ∀ {d J B₀ : ℝ}, 0 < d → 0 ≤ J → 0 ≤ B₀ →
      ∀ (χ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ} (hf : Continuous f) (hB₀ : ∀ y, |f y| ≤ B₀),
      (∀ x, |χ x| ≤ J) → (∀ x, |deriv χ x| ≤ J) →
      (∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ y, |x - y| < d → f y = 0) →
      let v := fun x : ℝ => (AppC.Lemma04SeparatedConvolution.angularSeparatedProfile R' e' d χ f x).re
      let M₀ := C_sep * J * (1 + d⁻¹ ^ 2) * Real.exp (-c_sep * d) * B₀
      Continuous v ∧ (∀ x, |v x| ≤ M₀) ∧ (∀ x y, |v x - v y| ≤ M₀ * |x - y| ^ (α / 2)) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          AppC.Lemma04CommutatorExtension.cylinderAngularCommutator R' e' χ
            (Lp.toTemperedDistribution (realProfileLInf hf hB₀)) φ =
              ∫ x : ℝ, φ x * (v x : ℂ))
    (hBv_unif : ∀ z : ℝ,
      |iteratedDeriv 9 (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)) z| ≤
        Bv_unif)
    (hBv0 : 0 ≤ Bv_unif)
    (hBudget : ∀ {η ψ : ℝ} {φ v localComm remoteComm H_f : ℝ → ℝ},
      |η| ≤ K_cut → |ψ| ≤ K_cut →
      HolderBound univ (α / 2) (P_cut * (C_loc * F.u t₀ z₀ ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)))
        (P_cut * (C_loc * F.u t₀ z₀ ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) (fun x => φ x * v x) →
      HolderBound univ (α / 2) (C_loc * F.u t₀ z₀ ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))
        (C_loc * F.u t₀ z₀ ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) localComm →
      HolderBound univ (α / 2) (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M))
        (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M)) remoteComm →
      HolderBound univ (α / 2) (P_cut * (D_budget * (1 + M) ^ p_exp *
          (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M))))
        (P_cut * (D_budget * (1 + M) ^ p_exp *
          (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))) (fun x => φ x * H_f x) →
      HolderBound univ (α / 2) H_evol H_evol
        (cutoffForcing η ψ φ v (fun x => localComm x + remoteComm x) H_f))
    {Aφ_r : ℝ → ℝ} {Hφ Hu9 : ℝ}
    (hu9C : Continuous (fun x => spatialCutoff x *
      iteratedDeriv 9 (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r))
        (dilation win.cylinderStrain r * x)))
    (hu9B : ∀ y, |spatialCutoff y *
      iteratedDeriv 9 (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r))
        (dilation win.cylinderStrain r * y)| ≤ Hu9)
    (hAφC : Continuous Aφ_r) (hAφB : ∀ y, |Aφ_r y| ≤ Hφ)
    (hAφTD : Lp.toTemperedDistribution (realProfileLInf hAφC hAφB) =
      lineMultiplier (fun ξ => dilatedSymbol (win.cylinderRadius r) (win.cylinderStrain r)
        (dilation win.cylinderStrain r) (2 * Real.pi * ξ))
        (Lp.toTemperedDistribution (realProfileLInf hu9C hu9B))) :
    ∃ G_r : ℝ → ℝ,
      HolderBound univ (α / 2) H_evol H_evol G_r ∧
      ∀ y : ℝ, HasDerivAt (fun q =>
          cutoffState (timeCutoff t₀ (graphLift F.h t₀ z₀)) win.cylinderStrain M
            (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀)) q y)
        (timeCutoff t₀ (graphLift F.h t₀ z₀) r * Aφ_r y + G_r y) r := by
  let ρ := graphLift F.h t₀ z₀
  let b := windowChart (graphLift F.h) Z t₀ ρ
  let bSharp := localizedRadius M (b r)
  let R := win.cylinderRadius
  let e := win.cylinderStrain
  let scale := dilation e
  let ε := F.u t₀ z₀
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM₀ : 0 < M := by linarith only [hM4]
  have hM64 : 64 ≤ M := by linarith only [ha4, hM16]
  have hrMem : r ∈ normalizedTimes t₀ ρ := ⟨hr.1.le, hr.2.le⟩
  have hR_band : R r ∈ Icc (1 / 2 : ℝ) 2 := win.cylinderRadius_mem hM₀.le r
  have hR_eq : R r = b r 0 := by dsimp only [R]; exact win.cylinderRadius_on hrMem
  have he_bound : |e r| ≤ 2 * (K + 2) := win.abs_cylinderStrain_le hM₀.le r
  have he_eq : e r = backgroundStrain (b r 0)
      (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r) := by
    dsimp only [e]; rw [win.cylinderStrain_on hrMem]; rfl
  have hScaleMem := win.cylinderDilation_mem hM₀.le hrMem
  have hScalePos : 0 < scale r := dilation_pos e r
  let L_dil := Real.exp (2 * (K + 2))
  have h1L : 1 ≤ L_dil := Real.one_le_exp (by positivity)
  have hScaleLe : scale r ≤ L_dil := hScaleMem.2
  have h2K_pos : 0 ≤ 2 * (K + 2) := by positivity
  obtain ⟨hbSharpTop, Bv, _, hCv, hBv, H_force, frozen, Bf, _, hCf, hBf,
      hFrozen_TD, hH_HB, hForce9⟩ := hForce9
  have hFrozen_TD' : Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
      lineMultiplier (cylinderAngularSymbol (R r) (e r))
        (Lp.toTemperedDistribution (realProfileLInf hCv hBv)) := by
    rw [hR_eq, he_eq]
    exact hFrozen_TD
  have hForce9' : ∀ ζ, |ζ| ≤ centralHalfWidth K →
      iteratedDeriv 9 (fun x => frameGraphOperator (b r 0)
        (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r) bSharp x +
        AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r x) ζ =
        frozen ζ - e r * ζ * deriv (iteratedDeriv 9 bSharp) ζ -
          9 * e r * iteratedDeriv 9 bSharp ζ + H_force ζ := by
    intro ζ hζ
    rw [he_eq]
    exact hForce9 ζ hζ
  -- Step 1: Time cutoff derivative and parameter bounds `|η| ≤ K_cut`, `|ψ| ≤ K_cut`
  have hJet0 : 1 ≤ spatialCutoffJetBound := one_le_spatialCutoffJetBound
  have hPsiBound : |timeCutoff t₀ ρ r| ≤ K_cut := by
    refine (abs_timeCutoff_le_one t₀ ρ r).trans ?_
    rw [hK_cut_def]
    linarith only [hJet0, hK₀]
  have hPsiDeriv : ∃ ψ' : ℝ, HasDerivAt (timeCutoff t₀ ρ) ψ' r ∧ |ψ' - 9 * e r * timeCutoff t₀ ρ r| ≤ K_cut := by
    by_cases hEarly : t₀ < ρ
    · refine ⟨0, ?_, ?_⟩
      · rw [timeCutoff_eq_one_early hEarly]; exact hasDerivAt_const r 1
      · rw [zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        have h9 : 9 * |e r| * |timeCutoff t₀ ρ r| ≤ 18 * (K + 2) := by
          have h1 := mul_le_mul_of_nonneg_left he_bound (by norm_num : (0 : ℝ) ≤ 9)
          calc
            9 * |e r| * |timeCutoff t₀ ρ r| ≤ 9 * |e r| * 1 :=
              mul_le_mul_of_nonneg_left (abs_timeCutoff_le_one t₀ ρ r) (by positivity)
            _ ≤ 9 * (2 * (K + 2)) * 1 := by linarith only [h1]
            _ = 18 * (K + 2) := by ring
        rw [hK_cut_def]; linarith only [h9, hJet0]
    · have hLate : ρ ≤ t₀ := le_of_not_gt hEarly
      let ψ' := 4 * deriv spatialCutoff (4 * r)
      refine ⟨ψ', ?_, ?_⟩
      · rw [timeCutoff_eq_scaled_late hLate]
        have hAt : HasDerivAt spatialCutoff (deriv spatialCutoff (4 * r)) (4 * r) :=
          (contDiff_spatialCutoff.differentiable (by simp) _).hasDerivAt
        have hComp := hAt.comp r (hasDerivAt_const_mul (4 : ℝ))
        simpa only [Function.comp_def, ψ', mul_comm] using hComp
      · have hP1 : |ψ'| ≤ 4 * spatialCutoffJetBound := by
          dsimp only [ψ']
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul_of_nonneg_left (abs_deriv_spatialCutoff_le _) (by norm_num)
        have h9 : 9 * |e r| * |timeCutoff t₀ ρ r| ≤ 18 * (K + 2) := by
          have h1 := mul_le_mul_of_nonneg_left he_bound (by norm_num : (0 : ℝ) ≤ 9)
          calc
            9 * |e r| * |timeCutoff t₀ ρ r| ≤ 9 * |e r| * 1 :=
              mul_le_mul_of_nonneg_left (abs_timeCutoff_le_one t₀ ρ r) (by positivity)
            _ ≤ 9 * (2 * (K + 2)) * 1 := by linarith only [h1]
            _ = 18 * (K + 2) := by ring
        calc
          |ψ' - 9 * e r * timeCutoff t₀ ρ r| ≤ |ψ'| + |9 * e r * timeCutoff t₀ ρ r| := abs_sub _ _
          _ = |ψ'| + 9 * |e r| * |timeCutoff t₀ ρ r| := by
            simp only [ψ', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
          _ ≤ 4 * spatialCutoffJetBound + 18 * (K + 2) := add_le_add hP1 h9
          _ ≤ K_cut := by rw [hK_cut_def]; linarith only
  obtain ⟨ψ', hψDeriv, hEtaBound⟩ := hPsiDeriv
  -- Step 2: `HasDerivAt` for `cutoffState` at `r` using `hasDerivAt_cutoffState`
  let v_dil := fun x => frozen (scale r * x)
  let H_dil := fun x => H_force (scale r * x)
  have hCutDeriv : ∀ y, HasDerivAt
      (fun s => cutoffState (timeCutoff t₀ ρ) e M b s y)
      (timeCutoff t₀ ρ r * Aφ_r y +
        cutoffForcing (ψ' - 9 * e r * timeCutoff t₀ ρ r) (timeCutoff t₀ ρ r) spatialCutoff
          (fun x => windowNinthJet M b (scale r * x, r))
          (fun x => spatialCutoff x * v_dil x - Aφ_r x) H_dil y) r := fun y =>
    hasDerivAt_cutoffState (ψ := timeCutoff t₀ ρ) (e := e) (Av := v_dil)
      (Aφv := Aφ_r) (H := H_dil) (b := b) (M := M) (t := r) (y := y) hψDeriv hDil (fun hyCut => by
        have hy2 : |y| < 2 := by
          by_contra hGe
          exact hyCut (spatialCutoff_eq_zero (le_of_not_gt hGe))
        have hyCent : |scale r * y| ≤ centralHalfWidth K := by
          rw [abs_mul, abs_of_pos hScalePos]
          have hC : centralHalfWidth K = 2 * L_dil := rfl
          calc
            scale r * |y| ≤ scale r * 2 := mul_le_mul_of_nonneg_left hy2.le hScalePos.le
            _ ≤ L_dil * 2 := mul_le_mul_of_nonneg_right hScaleLe (by norm_num)
            _ = centralHalfWidth K := by rw [hC]; ring
        exact interior_windowNinthJet_fderiv F hK₀ hT ht₀ win hr hM16 hC6_eq hForce9' hyCent)
  -- Step 3: Split commutator residual `spatialCutoff * v_dil - Aφ_r` into local + separated pieces
  let v₀ := iteratedDeriv 9 bSharp
  let f_loc := fun x => windowCutoff (M / 2) x * v₀ x
  let f_rem := fun x => (1 - windowCutoff (M / 2) x) * v₀ x
  have hfLoc_eq : ∀ x, f_loc x = windowCutoff (M / 2) x * iteratedDeriv 9 (b r) x := fun x => by
    dsimp only [f_loc, v₀]
    by_cases hx : |x| < M / 2
    · rw [(localizedRadius_eventuallyEq hM₀ (b r) hx).iteratedDeriv_eq 9]
    · have hOut : (3 / 4 : ℝ) * (M / 2) ≤ |x| := by linarith only [le_of_not_gt hx, hM₀]
      rw [windowCutoff_eq_zero (half_pos hM₀) hOut, zero_mul, zero_mul]
  have hfLocC : Continuous f_loc :=
    ((contDiff_windowCutoff (M / 2) (n := (0 : ℕ))).continuous).mul hCv
  have hfLocB : ∀ x, |f_loc x| ≤ Bv_unif := fun x => by
    dsimp only [f_loc, v₀]
    have hW := windowCutoff_mem_Icc (M / 2) x
    rw [abs_mul, abs_of_nonneg hW.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hW.2).trans (hBv_unif x)
  have hfRemC : Continuous f_rem :=
    (continuous_const.sub (contDiff_windowCutoff (M / 2) (n := (0 : ℕ))).continuous).mul hCv
  have hfRemB : ∀ x, |f_rem x| ≤ 2 * Bv_unif := fun x => by
    dsimp only [f_rem, v₀]
    have hW := windowCutoff_mem_Icc (M / 2) x
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hW.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hW.1])).trans
      ((hBv_unif x).trans (by linarith only [hBv0]))
  have hD9_nonneg : 0 ≤ C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) := by
    have := win.scale_pos; positivity
  have hHB_b9 : HolderBound (Icc (-(M / 2)) (M / 2)) (α / 2)
      (C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))
      (C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) (iteratedDeriv 9 (b r)) :=
    ⟨hD9_nonneg, hD9_nonneg, hInterp9.1, fun x hx y hy => hInterp9.2 y hy x hx⟩
  have hCutM2_out : ∀ y ∉ Icc (-(M / 2)) (M / 2), windowCutoff (M / 2) y = 0 := fun y hy => by
    have hGt : M / 2 < |y| := lt_of_not_ge fun h => hy (abs_le.mp h)
    exact windowCutoff_eq_zero (half_pos hM₀) (by linarith only [hGt, hM₀])
  have hfLoc_HB : HolderBound univ (α / 2)
      (4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))
      (4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) f_loc := by
    have hProd := holder_cutoff (half_pos hM₀).le hσ₀.le
      (windowCutoff_holderBound hσ₀ hσ₁ (by linarith only [hM64])) hCutM2_out hHB_b9
    have hEqC : 2 * (2 * bumpBound 3) * (C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) =
        4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) := by ring
    rw [hEqC] at hProd
    exact hProd.congr fun x _ => (hfLoc_eq x).symm
  have hDilCut := dilated_cutoff_bounds hK₀ hScalePos hScaleMem.1 hScaleLe
  let χ_dil := dilateCutoff (scale r) hScalePos spatialCutoffSchwartz
  let J_dil := L_dil ^ 3 * spatialCutoffJetBound
  have hJ_dil_nonneg : 0 ≤ J_dil := by positivity
  have hLoc_bound_nonneg : 0 ≤ 4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) :=
    hfLoc_HB.bound_nonneg
  obtain ⟨v_loc, hvLocC, hvLocB, hvLocMod, hvLocPair⟩ :=
    hCommLoc (R r) hR_band (e r) he_bound χ_dil hJ_dil_nonneg hLoc_bound_nonneg
      hfLocC (fun x => hfLoc_HB.abs_le x (mem_univ _))
      (fun x y => hfLoc_HB.abs_sub_le y (mem_univ _) x (mem_univ _))
      hDilCut.2.2.1 hDilCut.2.2.2.1 hDilCut.2.2.2.2
  have hSepSupp : ∀ x ∈ tsupport (χ_dil : ℝ → ℝ), ∀ y, |x - y| < M / 8 → f_rem y = 0 := by
    intro x hx y hxy
    have hxC := hDilCut.1 x hx
    have hyM4 : |y| ≤ (M / 2) / 2 := by
      have htri : |y| ≤ |x| + |x - y| := by
        calc
          |y| = |x + (y - x)| := by ring_nf
          _ ≤ |x| + |y - x| := abs_add_le x (y - x)
          _ = |x| + |x - y| := by rw [abs_sub_comm]
      have hCent16 : centralHalfWidth K ≤ M / 16 := by linarith only [hM16]
      linarith only [htri, hxC, hxy, hCent16, hM₀]
    dsimp only [f_rem]
    rw [windowCutoff_eq_one (half_pos hM₀) hyM4, sub_self, zero_mul]
  obtain ⟨hvRemC, hvRemB, hvRemMod, hvRemPair⟩ :=
    hCommSep (R r) hR_band (e r) he_bound (show 0 < M / 8 by linarith only [hM64])
      hJ_dil_nonneg (show 0 ≤ 2 * Bv_unif by positivity) χ_dil hfRemC hfRemB
      hDilCut.2.1 hDilCut.2.2.1 hSepSupp
  let v_rem := fun x : ℝ => (AppC.Lemma04SeparatedConvolution.angularSeparatedProfile (R r) (e r) (M / 8) χ_dil f_rem x).re
  let localComm := fun x => v_loc (scale r * x)
  let remoteComm := fun x => v_rem (scale r * x)
  have hLocalHB : HolderBound univ (α / 2)
      (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))
      (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) localComm := by
    have hRaw := holderBound_dilate hσ₀ hσ₁
      (show 0 ≤ C_loc_comm * J_dil * (4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) by
        have := win.scale_pos; positivity)
      hScalePos h1L hScaleLe hvLocB hvLocMod
    have hCap : L_dil * (C_loc_comm * J_dil * (4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) ≤
        C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) := by
      have hMul : L_dil * C_loc_comm * (L_dil ^ 3 * spatialCutoffJetBound) * (4 * bumpBound 3 * C_interp) ≤ C_loc := by
        rw [hC_loc_def]; exact le_max_right _ _
      have hEB0 : 0 ≤ ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg win.scale_pos.le _) (Real.rpow_nonneg (by positivity) _)
      calc
        _ = (L_dil * C_loc_comm * (L_dil ^ 3 * spatialCutoffJetBound) * (4 * bumpBound 3 * C_interp)) *
            (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) := by ring
        _ ≤ C_loc * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hMul hEB0
        _ = _ := by ring
    exact hRaw.weaken hCap hCap
  have hRemoteHB : HolderBound univ (α / 2)
      (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M))
      (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M)) remoteComm := by
    let M₀ := C_sep * J_dil * (1 + (M / 8)⁻¹ ^ 2) * Real.exp (-c_sep * (M / 8)) * (2 * Bv_unif)
    have hM₀_nonneg : 0 ≤ M₀ := by
      have h2Bv : 0 ≤ 2 * Bv_unif := mul_nonneg (by norm_num) hBv0
      have hPre : 0 ≤ C_sep * J_dil * (1 + (M / 8)⁻¹ ^ 2) * Real.exp (-c_sep * (M / 8)) := by positivity
      exact mul_nonneg hPre h2Bv
    have hRaw := holderBound_dilate hσ₀ hσ₁ hM₀_nonneg hScalePos h1L hScaleLe hvRemB hvRemMod
    have hInvSq : 1 + (M / 8)⁻¹ ^ 2 ≤ 2 := by
      have h8 : 1 ≤ M / 8 := by linarith only [hM64]
      have hInv1 : (M / 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h8
      have hSq1 : (M / 8)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith only [h8])) hInv1
      linarith only [hSq1]
    have hExpLe : Real.exp (-c_sep * (M / 8)) ≤ Real.exp (-c * M) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hc_sep_le hM₀.le
      linarith only [h1]
    have hPoly1 : 1 ≤ (1 + M) ^ p_exp := Real.one_le_rpow (by linarith only [hM₀]) hp_exp
    have hCoef : L_dil * C_sep * J_dil * 2 * (2 * Bv_unif) ≤ D_budget := by
      rw [hD_budget_def]; exact le_max_right _ _
    have hCap : L_dil * M₀ ≤ D_budget * (1 + M) ^ p_exp * Real.exp (-c * M) := by
      have hD_nonneg : 0 ≤ D_budget := (by positivity : 0 ≤ L_dil * C_sep * J_dil * 2 * (2 * Bv_unif)).trans hCoef
      calc
        L_dil * M₀ = (L_dil * C_sep * J_dil) * (1 + (M / 8)⁻¹ ^ 2) * (Real.exp (-c_sep * (M / 8)) * (2 * Bv_unif)) := by
          dsimp only [M₀]; ring
        _ ≤ (L_dil * C_sep * J_dil) * 2 * (Real.exp (-c * M) * (2 * Bv_unif)) := by
          gcongr
        _ = (L_dil * C_sep * J_dil * 2 * (2 * Bv_unif)) * 1 * Real.exp (-c * M) := by ring
        _ ≤ D_budget * (1 + M) ^ p_exp * Real.exp (-c * M) := by
          gcongr
    exact hRaw.weaken hCap hCap
  -- Distribution equivalence: `spatialCutoff * v_dil - Aφ_r = localComm + remoteComm`
  have hDiffCont : Continuous (fun x => spatialCutoff x * v_dil x - Aφ_r x) :=
    ((contDiff_spatialCutoff.continuous).mul (hCf.comp (continuous_const.mul continuous_id))).sub hAφC
  have hDiffBound : ∀ x, |spatialCutoff x * v_dil x - Aφ_r x| ≤ Bf + Hφ := fun x => by
    have hC := spatialCutoff_mem_Icc x
    refine (abs_sub _ _).trans (add_le_add ?_ (hAφB x))
    rw [abs_mul, abs_of_nonneg hC.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC.2).trans (hBf _)
  have hSumCont : Continuous (fun x => localComm x + remoteComm x) :=
    (hvLocC.comp (continuous_const.mul continuous_id)).add
      (hvRemC.comp (continuous_const.mul continuous_id))
  have hSumBound : ∀ x, |localComm x + remoteComm x| ≤
      C_loc_comm * J_dil * (4 * bumpBound 3 * C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) +
        C_sep * J_dil * (1 + (M / 8)⁻¹ ^ 2) * Real.exp (-c_sep * (M / 8)) * (2 * Bv_unif) := fun x =>
    (abs_add_le _ _).trans (add_le_add (hvLocB _) (hvRemB _))
  have hvDilC : Continuous (fun x => v₀ (scale r * x)) := hCv.comp (continuous_const.mul continuous_id)
  have hvDilB : ∀ x, |v₀ (scale r * x)| ≤ Bv := fun x => hBv (scale r * x)
  have hTD_eq :
      Lp.toTemperedDistribution (realProfileLInf hDiffCont hDiffBound) =
        Lp.toTemperedDistribution (realProfileLInf hSumCont hSumBound) := by
    let U_dil := Lp.toTemperedDistribution (realProfileLInf hvDilC hvDilB)
    let m_dil := fun ξ : ℝ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ)
    let χC := fun x : ℝ => ((spatialCutoffSchwartz : ℝ → ℝ) x : ℂ)
    have hVdilC : Continuous v_dil := hCf.comp (continuous_const.mul continuous_id)
    have hVdilB : ∀ x, |v_dil x| ≤ Bf := fun x => hBf (scale r * x)
    have hVdil_TD : Lp.toTemperedDistribution (realProfileLInf hVdilC hVdilB) = lineMultiplier m_dil U_dil := by
      rw [← dilateDistribution_realProfile (scale r) hScalePos hCf hBf, hFrozen_TD',
        dilateDistribution_cylinderMultiplier h2K_pos hR_band he_bound (scale r) hScalePos,
        dilateDistribution_realProfile (scale r) hScalePos hCv hBv]
    have hMul_dilC : Continuous (fun x => (spatialCutoffSchwartz : ℝ → ℝ) x * v_dil x) :=
      (contDiff_spatialCutoff.continuous).mul hVdilC
    have hMul_dilB : ∀ x, |(spatialCutoffSchwartz : ℝ → ℝ) x * v_dil x| ≤ Bf := fun x => by
      have hC := spatialCutoff_mem_Icc x
      change |spatialCutoff x * v_dil x| ≤ Bf
      rw [abs_mul, abs_of_nonneg hC.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hC.2).trans (hVdilB x)
    have hLeftTD : Lp.toTemperedDistribution (realProfileLInf hDiffCont hDiffBound) =
        dilatedCylinderCommutator (R r) (e r) (scale r) spatialCutoffSchwartz U_dil := by
      have hU9_smul : Lp.toTemperedDistribution (realProfileLInf hu9C hu9B) =
          TemperedDistribution.smulLeftCLM ℂ χC U_dil := by
        ext1 φ
        rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
          Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hu9C hu9B, realProfileLInf_ae hvDilC hvDilB] with x h1 h2
        have hχ_tem : χC.HasTemperateGrowth :=
          Complex.ofRealCLM.hasTemperateGrowth.comp spatialCutoffSchwartz.hasTemperateGrowth
        rw [smul_eq_mul, smul_eq_mul, h1, h2, SchwartzMap.smulLeftCLM_apply_apply hχ_tem, smul_eq_mul]
        change φ x * ((spatialCutoff x * iteratedDeriv 9 bSharp (scale r * x) : ℝ) : ℂ) =
          (((spatialCutoff x : ℝ) : ℂ) * φ x) * ((iteratedDeriv 9 bSharp (scale r * x) : ℝ) : ℂ)
        push_cast; ring
      have hMul_smul : Lp.toTemperedDistribution (realProfileLInf hMul_dilC hMul_dilB) =
          TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m_dil U_dil) := by
        rw [← hVdil_TD]
        ext1 φ
        rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
          Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hMul_dilC hMul_dilB, realProfileLInf_ae hVdilC hVdilB] with x h1 h2
        have hχ_tem : χC.HasTemperateGrowth :=
          Complex.ofRealCLM.hasTemperateGrowth.comp spatialCutoffSchwartz.hasTemperateGrowth
        rw [smul_eq_mul, smul_eq_mul, h1, h2, SchwartzMap.smulLeftCLM_apply_apply hχ_tem, smul_eq_mul]
        change φ x * ((spatialCutoff x * v_dil x : ℝ) : ℂ) =
          (((spatialCutoff x : ℝ) : ℂ) * φ x) * (v_dil x : ℂ)
        push_cast; ring
      ext1 φ
      change (Lp.toTemperedDistribution (realProfileLInf hDiffCont hDiffBound)) φ =
        (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m_dil U_dil)) φ -
          (lineMultiplier m_dil (TemperedDistribution.smulLeftCLM ℂ χC U_dil)) φ
      rw [← hMul_smul, ← hU9_smul, ← hAφTD, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      have hSubInt :
          (∫ x : ℝ, φ x • (realProfileLInf hMul_dilC hMul_dilB) x) -
            (∫ x : ℝ, φ x • (realProfileLInf hAφC hAφB) x) =
          ∫ x : ℝ, φ x • (realProfileLInf hDiffCont hDiffBound) x := by
        have hI1 : Integrable (fun x : ℝ => φ x • (realProfileLInf hMul_dilC hMul_dilB) x) volume := by
          refine (φ.integrable.bdd_mul (c := Bf) (f := ⇑(realProfileLInf hMul_dilC hMul_dilB))
              (Lp.aestronglyMeasurable (realProfileLInf hMul_dilC hMul_dilB)) ?_).congr
            (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul, mul_comm])
          filter_upwards [realProfileLInf_ae hMul_dilC hMul_dilB] with x hx
          simpa only [hx, Complex.norm_real, Real.norm_eq_abs] using hMul_dilB x
        have hI2 : Integrable (fun x : ℝ => φ x • (realProfileLInf hAφC hAφB) x) volume := by
          refine (φ.integrable.bdd_mul (c := Hφ) (f := ⇑(realProfileLInf hAφC hAφB))
              (Lp.aestronglyMeasurable (realProfileLInf hAφC hAφB)) ?_).congr
            (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul, mul_comm])
          filter_upwards [realProfileLInf_ae hAφC hAφB] with x hx
          simpa only [hx, Complex.norm_real, Real.norm_eq_abs] using hAφB x
        rw [← integral_sub hI1 hI2]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hDiffCont hDiffBound,
          realProfileLInf_ae hMul_dilC hMul_dilB, realProfileLInf_ae hAφC hAφB] with x h1 h2 h3
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
        change φ x * ((spatialCutoff x * v_dil x : ℝ) : ℂ) - φ x * (Aφ_r x : ℂ) =
          φ x * ((spatialCutoff x * v_dil x - Aφ_r x : ℝ) : ℂ)
        push_cast; ring
      exact hSubInt.symm
    have hfLocDilC : Continuous (fun x => f_loc (scale r * x)) :=
      hfLocC.comp (continuous_const.mul continuous_id)
    have hfLocDilB : ∀ x, |f_loc (scale r * x)| ≤ Bv_unif := fun x => hfLocB (scale r * x)
    have hfRemDilC : Continuous (fun x => f_rem (scale r * x)) :=
      hfRemC.comp (continuous_const.mul continuous_id)
    have hfRemDilB : ∀ x, |f_rem (scale r * x)| ≤ 2 * Bv_unif := fun x => hfRemB (scale r * x)
    have hvDil_add : U_dil =
        Lp.toTemperedDistribution (realProfileLInf hfLocDilC hfLocDilB) +
          Lp.toTemperedDistribution (realProfileLInf hfRemDilC hfRemDilB) := by
      have hvDil_eq : (fun x => v₀ (scale r * x)) = fun x => f_loc (scale r * x) + f_rem (scale r * x) := by
        funext x; dsimp only [f_loc, f_rem]; ring
      have hvSumC : Continuous (fun x => f_loc (scale r * x) + f_rem (scale r * x)) :=
        hfLocDilC.add hfRemDilC
      have hvSumB : ∀ x, |f_loc (scale r * x) + f_rem (scale r * x)| ≤ Bv := fun x => by
        rw [← congrFun hvDil_eq x]; exact hvDilB x
      have hSameU : U_dil = Lp.toTemperedDistribution (realProfileLInf hvSumC hvSumB) := by
        ext1 φ
        dsimp only [U_dil]
        simp only [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hvDilC hvDilB, realProfileLInf_ae hvSumC hvSumB] with x h1 h2
        rw [smul_eq_mul, smul_eq_mul, h1, h2, congrFun hvDil_eq x]
      rw [hSameU, realProfileLInf_add hvSumC hvSumB hfLocDilC hfLocDilB hfRemDilC hfRemDilB]
    have hRightTD :
        dilatedCylinderCommutator (R r) (e r) (scale r) spatialCutoffSchwartz U_dil =
          Lp.toTemperedDistribution (realProfileLInf hSumCont hSumBound) := by
      rw [hvDil_add, dilatedCylinderCommutator_add]
      ext1 φ
      change (dilatedCylinderCommutator (R r) (e r) (scale r) spatialCutoffSchwartz _) φ +
          (dilatedCylinderCommutator (R r) (e r) (scale r) spatialCutoffSchwartz _) φ = _
      rw [dilatedCylinderCommutator_pairing h2K_pos hR_band he_bound hScalePos spatialCutoffSchwartz
          hfLocC hfLocB hvLocPair φ,
        dilatedCylinderCommutator_pairing h2K_pos hR_band he_bound hScalePos spatialCutoffSchwartz
          hfRemC hfRemB hvRemPair φ,
        Lp.toTemperedDistribution_apply]
      have hIloc : Integrable (fun x : ℝ => φ x * (localComm x : ℂ)) volume :=
        (φ.integrable.bdd_mul (f := fun x : ℝ => (localComm x : ℂ))
          (Complex.continuous_ofReal.comp (hvLocC.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hvLocB _)).congr
            (Eventually.of_forall fun x => by dsimp only; rw [mul_comm])
      have hIrem : Integrable (fun x : ℝ => φ x * (remoteComm x : ℂ)) volume :=
        (φ.integrable.bdd_mul (f := fun x : ℝ => (remoteComm x : ℂ))
          (Complex.continuous_ofReal.comp (hvRemC.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hvRemB _)).congr
            (Eventually.of_forall fun x => by dsimp only; rw [mul_comm])
      rw [← integral_add hIloc hIrem]
      apply integral_congr_ae
      filter_upwards [realProfileLInf_ae hSumCont hSumBound] with x hx
      rw [smul_eq_mul, hx]
      push_cast; ring
    exact hLeftTD.trans hRightTD
  have hPointEq : ∀ x, spatialCutoff x * v_dil x - Aφ_r x = localComm x + remoteComm x :=
    eq_of_toTemperedDistribution_realProfileLInf_eq hDiffCont hDiffBound hSumCont hSumBound hTD_eq
  -- Step 4: Holder bounds for `spatialCutoff * u9` and `spatialCutoff * H_dil`
  have hCutOut : ∀ y ∉ Icc (-2 : ℝ) 2, spatialCutoff y = 0 := fun y hy =>
    spatialCutoff_eq_zero (le_of_lt (lt_of_not_ge fun h => hy (abs_le.mp h)))
  have h2ScaleM2 : 2 * scale r ≤ M / 2 := by
    have hC : centralHalfWidth K = 2 * L_dil := rfl
    linarith only [hScaleLe, hM16, hC, ha4]
  have h2ScaleCent : 2 * scale r ≤ centralHalfWidth K := by
    have hC : centralHalfWidth K = 2 * L_dil := rfl
    linarith only [hScaleLe, hC]
  have hL_pos : 0 < L_dil := Real.exp_pos _
  have hε_pos : 0 < ε := win.scale_pos
  have hCut_u9_HB : HolderBound univ (α / 2)
      (P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)))
      (P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)))
      (fun x => spatialCutoff x * windowNinthJet M b (scale r * x, r)) := by
    have hProd := holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos h1L hScaleLe
      h2ScaleM2 (spatialCutoff_holderBound hσ₀ hσ₁) hCutOut hHB_b9
    have hEq : (fun x => spatialCutoff x * windowNinthJet M b (scale r * x, r)) =
        fun x => spatialCutoff x * iteratedDeriv 9 (b r) (scale r * x) := by
      funext x
      by_cases hx : |x| ≤ 2
      · have hyHalf : |scale r * x| < M / 2 := by
          rw [abs_mul, abs_of_pos hScalePos]
          have hC : centralHalfWidth K = 2 * L_dil := rfl
          calc
            scale r * |x| ≤ L_dil * 2 := mul_le_mul hScaleLe hx (abs_nonneg _) hL_pos.le
            _ = centralHalfWidth K := by rw [hC]; ring
            _ < M / 2 := by linarith only [ha4, hM16]
        change spatialCutoff x * iteratedDeriv 9 bSharp (scale r * x) = _
        rw [(localizedRadius_eventuallyEq hM₀ (b r) hyHalf).iteratedDeriv_eq 9]
      · have hx2 : 2 ≤ |x| := le_of_lt (lt_of_not_ge hx)
        simp only [spatialCutoff_eq_zero hx2, zero_mul]
    have hPowL : L_dil ^ (α / 2) ≤ L_dil :=
      (Real.rpow_le_rpow_of_exponent_le h1L hσ₁.le).trans_eq (Real.rpow_one _)
    have hCap : 2 * (2 * spatialCutoffJetBound) *
        (C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) * L_dil ^ (α / 2)) ≤
        P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) := by
      have hCI : C_interp ≤ C_loc := by rw [hC_loc_def]; exact le_max_left _ _
      have hEB : 0 ≤ ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg (by positivity) _)
      have hP : 0 ≤ 4 * spatialCutoffJetBound * L_dil := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hL_pos.le
      calc
        _ ≤ (4 * spatialCutoffJetBound * L_dil) *
            (C_interp * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) := by
          rw [show 2 * (2 * spatialCutoffJetBound) * (C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ) * L_dil ^ (α / 2)) =
            (4 * spatialCutoffJetBound) * (C_interp * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) * L_dil ^ (α / 2) by ring]
          rw [show (4 * spatialCutoffJetBound * L_dil) * (C_interp * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) =
            (4 * spatialCutoffJetBound) * (C_interp * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) * L_dil by ring]
          exact mul_le_mul_of_nonneg_left hPowL (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
            (mul_nonneg hC_interp.le hEB))
        _ ≤ P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) := by
          rw [hP_cut_def]
          calc
            4 * spatialCutoffJetBound * L_dil * (C_interp * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) ≤
                4 * spatialCutoffJetBound * L_dil * (C_loc * (ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCI hEB) hP
            _ = _ := by ring
    exact hEq ▸ (hProd.weaken hCap hCap)
  have hCut_H_HB : HolderBound univ (α / 2)
      (P_cut * (D_budget * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M))))
      (P_cut * (D_budget * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M))))
      (fun x => spatialCutoff x * H_dil x) := by
    have hProd := holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos h1L hScaleLe
      h2ScaleCent (spatialCutoff_holderBound hσ₀ hσ₁) hCutOut hH_HB
    have hPowL : L_dil ^ (α / 2) ≤ L_dil :=
      (Real.rpow_le_rpow_of_exponent_le h1L hσ₁.le).trans_eq (Real.rpow_one _)
    have hDF : D_forcing ≤ D_budget := by rw [hD_budget_def]; exact le_max_left _ _
    have hPosF : 0 < (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (add_pos (Real.rpow_pos_of_pos hε_pos _) (Real.exp_pos _))
    have hDF0 : 0 ≤ D_forcing := by
      have hBnd := hH_HB.bound_nonneg
      exact nonneg_of_mul_nonneg_left (by simpa only [mul_assoc] using hBnd) hPosF
    have hCap : 2 * (2 * spatialCutoffJetBound) *
        (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) * L_dil ^ (α / 2)) ≤
        P_cut * (D_budget * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M))) := by
      have h4J : 0 ≤ 4 * spatialCutoffJetBound := by linarith only [hJet0]
      calc
        _ ≤ (4 * spatialCutoffJetBound * L_dil) *
            (D_forcing * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) := by
          rw [show 2 * (2 * spatialCutoffJetBound) *
              (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) * L_dil ^ (α / 2)) =
            (4 * spatialCutoffJetBound) * (D_forcing * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) * L_dil ^ (α / 2) by ring]
          rw [show (4 * spatialCutoffJetBound * L_dil) * (D_forcing * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) =
            (4 * spatialCutoffJetBound) * (D_forcing * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) * L_dil by ring]
          exact mul_le_mul_of_nonneg_left hPowL (mul_nonneg h4J (mul_nonneg hDF0 hPosF.le))
        _ ≤ P_cut * (D_budget * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M))) := by
          rw [hP_cut_def]
          calc
            (4 * spatialCutoffJetBound * L_dil) * (D_forcing * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) ≤
                (4 * spatialCutoffJetBound * L_dil) * (D_budget * ((1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDF hPosF.le) (mul_nonneg h4J hL_pos.le)
            _ = _ := by ring
    exact hProd.weaken hCap hCap
  -- Assemble `G_r`
  let G_r := cutoffForcing (ψ' - 9 * e r * timeCutoff t₀ ρ r) (timeCutoff t₀ ρ r)
    spatialCutoff (fun x => windowNinthJet M b (scale r * x, r))
    (fun x => localComm x + remoteComm x) H_dil
  refine ⟨G_r, hBudget hEtaBound hPsiBound hCut_u9_HB hLocalHB hRemoteHB hCut_H_HB, fun y => ?_⟩
  have hCutDeriv' := hCutDeriv y
  have hForcingEq :
      cutoffForcing (ψ' - 9 * e r * timeCutoff t₀ ρ r) (timeCutoff t₀ ρ r) spatialCutoff
        (fun x => windowNinthJet M b (scale r * x, r))
        (fun x => spatialCutoff x * v_dil x - Aφ_r x) H_dil y = G_r y := by
    dsimp only [cutoffForcing, G_r]
    rw [hPointEq y]
  rwa [hForcingEq] at hCutDeriv'

/-! ### Global regularity, Lipschitz control, measurable good sets, and cutoff evolution -/

private theorem continuousOn_u9_pair {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hM : 0 ≤ M)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) :
    ContinuousOn (fun p : ℝ × ℝ =>
        spatialCutoff p.2 *
          iteratedDeriv 9 (localizedRadius M
            (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) p.1))
            (dilation win.cylinderStrain p.1 * p.2))
      (normalizedTimes t₀ (graphLift F.h t₀ z₀) ×ˢ univ) := by
  let ρ := graphLift F.h t₀ z₀
  let J := normalizedTimes t₀ ρ
  have hR := win.measurable_cylinderRadius (F.continuousOn_windowRadius ⟨ht₀.1, ht₀.2.trans hT.2⟩ win)
  have hDil := win.continuous_cylinderDilation hM hR
  have hPhi : Continuous (fun p : ℝ × ℝ => spatialCutoff p.2) :=
    (contDiff_spatialCutoff).continuous.comp continuous_snd
  have hArg : ContinuousOn (fun p : ℝ × ℝ => (p.1, dilation win.cylinderStrain p.1 * p.2))
      (J ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk
      ((hDil.comp continuous_fst).continuousOn.mul continuous_snd.continuousOn)
  have hJet := (continuousOn_localizedRadius_deriv F hT ht₀ win (by decide : (9 : ℕ) ≤ 10)).comp hArg
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  exact (hPhi.continuousOn.mul hJet).congr (fun _ _ => rfl)

private theorem measurable_piecewise_IccProd {s₀ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc s₀ 0 ×ˢ univ)) :
    Measurable (fun p : ℝ × ℝ => if p.1 ∈ Icc s₀ 0 then f p else 0) := by
  have hSet : MeasurableSet (Icc s₀ 0 ×ˢ (univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hPw := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hSet
  have hEq : (Icc s₀ 0 ×ˢ (univ : Set ℝ)).piecewise f (fun _ => (0 : ℝ)) =
      fun p => if p.1 ∈ Icc s₀ 0 then f p else 0 := by
    funext p
    simp only [Set.piecewise, mem_prod, mem_univ, and_true]
  exact hEq ▸ hPw

private theorem measurableSet_setOf_hasDerivAt_dilation {e : ℝ → ℝ}
    (he : Measurable e) (hScale : Continuous (dilation e)) :
    MeasurableSet {r : ℝ | HasDerivAt (dilation e) (e r * dilation e r) r} := by
  let scale := dilation e
  let Φ (k m : ℕ) (q : ℚ) (r : ℝ) : Prop :=
    |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) → (q : ℝ) ≠ r →
      |(scale q - scale r) / ((q : ℝ) - r) - e r * scale r| ≤ 1 / ((k : ℝ) + 1)
  let S : Set ℝ := ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, {r : ℝ | Φ k m q r}
  have hMeasS : MeasurableSet S := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
    have hA : MeasurableSet {r : ℝ | |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1)} :=
      measurableSet_lt (continuous_abs.comp (continuous_const.sub continuous_id)).measurable measurable_const
    have hB : MeasurableSet {r : ℝ | (q : ℝ) ≠ r} := by
      rw [show {r : ℝ | (q : ℝ) ≠ r} = ({(q : ℝ)}ᶜ : Set ℝ) by ext r; simp [ne_comm]]
      exact (measurableSet_singleton (q : ℝ)).compl
    have hC : MeasurableSet {r : ℝ | |(scale q - scale r) / ((q : ℝ) - r) - e r * scale r| ≤ 1 / ((k : ℝ) + 1)} := by
      have hFun : Measurable (fun r : ℝ => |(scale q - scale r) / ((q : ℝ) - r) - e r * scale r|) :=
        continuous_abs.measurable.comp
          ((((continuous_const.sub hScale).measurable.div (continuous_const.sub continuous_id).measurable).sub
            (he.mul hScale.measurable)))
      exact measurableSet_le hFun measurable_const
    have hSetEq : {r : ℝ | Φ k m q r} =
        ({r : ℝ | |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1)}ᶜ ∪ {r : ℝ | (q : ℝ) ≠ r}ᶜ) ∪
          {r : ℝ | |(scale q - scale r) / ((q : ℝ) - r) - e r * scale r| ≤ 1 / ((k : ℝ) + 1)} := by
      ext r
      simp only [Φ, Set.mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [hSetEq]
    exact (hA.compl.union hB.compl).union hC
  have hEq : {r : ℝ | HasDerivAt scale (e r * scale r) r} = S := by
    ext r
    simp only [Set.mem_ofPred_eq, S, mem_iInter, mem_iUnion]
    constructor
    · intro hr k
      have hLim := hasDerivAt_iff_tendsto_slope.mp hr
      obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLim (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun q hqδ hqne => ?_⟩
      have hMem : ((q : ℝ) : ℝ) ∈ {r}ᶜ ∩ Metric.ball r δ :=
        ⟨hqne, by simpa only [Metric.mem_ball, Real.dist_eq] using hqδ.trans hm⟩
      have hDist := hBall hMem.1 hMem.2
      rw [Real.dist_eq, slope_def_field] at hDist
      exact hDist.le
    · intro hr
      rw [hasDerivAt_iff_tendsto_slope]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := hr k
      refine ⟨1 / ((m : ℝ) + 1), by positivity, fun x hxne hxδ => ?_⟩
      rw [Real.dist_eq] at hxδ
      rw [Real.dist_eq, slope_def_field]
      let U : Set ℝ := Metric.ball r (1 / ((m : ℝ) + 1)) ∩ ({r}ᶜ)
      have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_compl_singleton
      have hxU : x ∈ U := ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), hxne⟩
      have hSeq (n : ℕ) : ∃ q : ℚ, (q : ℝ) ∈ U ∩ Metric.ball x (1 / ((n : ℝ) + 1)) := by
        refine Rat.denseRange_cast.exists_mem_open (hU_open.inter Metric.isOpen_ball) ?_
        exact ⟨x, hxU, Metric.mem_ball_self (by positivity)⟩
      choose q hq using hSeq
      have hLimQ : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 x) := by
        refine Metric.tendsto_atTop.mpr fun δ' hδ' => ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ'
        refine ⟨N, fun n hn => ?_⟩
        have h1 := Metric.mem_ball.mp (hq n).2
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        exact h1.trans_le (h2.trans hN.le)
      have hLimSlope : Tendsto (fun n : ℕ => |(scale (q n : ℝ) - scale r) / ((q n : ℝ) - r) - e r * scale r|)
          atTop (𝓝 |(scale x - scale r) / (x - r) - e r * scale r|) := by
        have hSubNe : x - r ≠ 0 := sub_ne_zero.mpr (by simpa [mem_compl_singleton_iff] using hxne)
        have hContAt : ContinuousAt (fun y : ℝ => |(scale y - scale r) / (y - r) - e r * scale r|) x :=
          (((hScale.continuousAt.sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) hSubNe).sub continuousAt_const).abs
        exact hContAt.tendsto.comp hLimQ
      have hLeQ : ∀ n : ℕ, |(scale (q n : ℝ) - scale r) / ((q n : ℝ) - r) - e r * scale r| ≤ 1 / ((k : ℝ) + 1) := by
        intro n
        have hM1 : |((q n : ℝ) - r)| < 1 / ((m : ℝ) + 1) := by
          simpa only [Real.dist_eq] using Metric.mem_ball.mp (hq n).1.1
        have hM2 : (q n : ℝ) ≠ r := by
          simpa only [mem_compl_singleton_iff] using (hq n).1.2
        exact hm (q n) hM1 hM2
      exact (le_of_tendsto hLimSlope (Eventually.of_forall hLeQ)).trans_lt hk
  rw [hEq]
  exact hMeasS

private theorem lipschitzOnWith_dilation {e : ℝ → ℝ} {K_e : ℝ} (hK_e : 0 ≤ K_e)
    (he : Measurable e) (hBound : ∀ r : ℝ, |e r| ≤ K_e) :
    LipschitzOnWith (NNReal.mk (Real.exp K_e * K_e) (by positivity)) (dilation e) (Icc (-1 : ℝ) 0) := by
  have hInt : IntervalIntegrable e volume (-1) 0 := intervalIntegrable_strain he fun t _ => hBound t
  let L_dil_nn : ℝ≥0 := NNReal.mk (Real.exp K_e * K_e) (by positivity)
  change LipschitzOnWith L_dil_nn (dilation e) (Icc (-1 : ℝ) 0)
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro a ha b hb
  have hPrim : ∀ x ∈ Icc (-1 : ℝ) 0, |∫ r in 0..x, e r| ≤ K_e := fun x hx => by
    have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := e) (C := K_e)
      fun r _ => by simpa only [Real.norm_eq_abs] using hBound r
    have hNormAbs : |∫ r in 0..x, e r| ≤ K_e * |x - 0| := by
      simpa only [Real.norm_eq_abs] using hNorm
    have hx1 : |x - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonpos hx.2]
      linarith only [hx.1]
    exact hNormAbs.trans (mul_le_of_le_one_right hK_e hx1)
  have hExpLip (u v : ℝ) (hu : u ∈ Icc (-K_e) K_e) (hv : v ∈ Icc (-K_e) K_e) :
      |Real.exp u - Real.exp v| ≤ Real.exp K_e * |u - v| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Icc (-K_e) K_e) (f := Real.exp)
      (fun z _ => Real.differentiable_exp z)
      (fun z hz => by simpa only [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)] using
        Real.exp_le_exp.mpr hz.2)
      (convex_Icc _ _) hv hu
  have hDiffInt : |(∫ r in 0..a, e r) - ∫ r in 0..b, e r| ≤ K_e * |a - b| := by
    have hSub : (∫ r in 0..a, e r) - ∫ r in 0..b, e r = ∫ r in b..a, e r := by
      have hSubB : Set.uIcc 0 b ⊆ Set.uIcc (-1 : ℝ) 0 := by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        exact ordConnected_Icc.uIcc_subset ⟨by norm_num, by norm_num⟩ hb
      have hSubA : Set.uIcc 0 a ⊆ Set.uIcc (-1 : ℝ) 0 := by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        exact ordConnected_Icc.uIcc_subset ⟨by norm_num, by norm_num⟩ ha
      have h0b : IntervalIntegrable e volume 0 b := hInt.mono_set hSubB
      have h0a : IntervalIntegrable e volume 0 a := hInt.mono_set hSubA
      have hba : IntervalIntegrable e volume b 0 := h0b.symm
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm 0 b, add_comm,
        intervalIntegral.integral_add_adjacent_intervals hba h0a]
    rw [hSub]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b) (b := a) (f := e) (C := K_e) fun r _ => by
        simpa only [Real.norm_eq_abs] using hBound r
  change |Real.exp (∫ r in 0..a, e r) - Real.exp (∫ r in 0..b, e r)| ≤ Real.exp K_e * K_e * |a - b|
  refine (hExpLip _ _ (abs_le.mp (hPrim a ha)) (abs_le.mp (hPrim b hb))).trans ?_
  calc
    Real.exp K_e * |(∫ r in 0..a, e r) - ∫ r in 0..b, e r| ≤ Real.exp K_e * (K_e * |a - b|) :=
      mul_le_mul_of_nonneg_left hDiffInt (Real.exp_pos _).le
    _ = Real.exp K_e * K_e * |a - b| := by ring

private theorem localized_deriv_nine_holder {α L A K KE BD M₂ T t₀ z₀ M : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂) {B : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hM4 : 4 ≤ M) (hAE : A * F.u t₀ z₀ ≤ 1) :
    let D₁₀ := (2 : ℝ) ^ (12 : ℕ) * B
    let B₉ := 512 * bumpBound 9 * (4 + D₁₀)
    let B₁₀ := 1024 * bumpBound 10 * (4 + D₁₀)
    let H_ord1 := 11 * (2 * (2048 * bumpBound 11) * (8 + D₁₀)) + 2 * max B₉ B₁₀
    ∀ r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀),
      let bSharp := localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)
      ContDiff ℝ 1 (iteratedDeriv 9 bSharp) ∧
        (∀ z, |iteratedDeriv 9 bSharp z| ≤ H_ord1) ∧
        (∀ z₁ z₂, |deriv (iteratedDeriv 9 bSharp) z₁ - deriv (iteratedDeriv 9 bSharp) z₂| ≤
          H_ord1 * |z₁ - z₂| ^ (α / 2)) := by
  intro D₁₀ B₉ B₁₀ H_ord1 r hr bSharp
  let ρ := graphLift F.h t₀ z₀
  let b := windowChart (graphLift F.h) Z t₀ ρ
  have hM₀ : 0 < M := by linarith only [hM4]
  have hM₁ : 1 ≤ M := by linarith only [hM4]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  have hb10 : ContDiff ℝ 10 (b r) := windowChart_contDiff_slice F hT ht₀ win hr
  have hLoc10 : ContDiff ℝ (1 + 9 : ℕ) bSharp :=
    contDiff_const.add (((contDiff_windowCutoff M (n := (1 + 9 : ℕ))).mul
      ((hb10.sub contDiff_const).of_le (by simp))))
  have hOrd1 : ContDiff ℝ 1 (iteratedDeriv 9 bSharp) := contDiff_iteratedDeriv_nat hLoc10
  have hHigh := F.highDerivative_bounds hα hα₁ (zero_le_one.trans hA) hB hT ht₀ hN win hr
  have hPowAE : (A * F.u t₀ z₀) ^ (4 + α) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg (zero_le_one.trans hA) win.scale_pos.le) hAE (by linarith only [hα])
  have hD₁₀_pos : 0 ≤ D₁₀ := by dsimp only [D₁₀]; positivity
  have hHighD (j : ℕ) (hj5 : 5 ≤ j) (hj10 : j ≤ 10) (x : ℝ) (hx : x ∈ Icc (-M) M) :
      |iteratedDeriv j (b r) x| ≤ D₁₀ :=
    ((hHigh j hj5 hj10).1 x hx).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))
  have hHighDiff (j : ℕ) (hj5 : 5 ≤ j) (hj10 : j ≤ 10) (x : ℝ) (hx : x ∈ Icc (-M) M)
      (y : ℝ) (hy : y ∈ Icc (-M) M) :
      |iteratedDeriv j (b r) x - iteratedDeriv j (b r) y| ≤ D₁₀ * |x - y| ^ (α / 2) :=
    ((hHigh j hj5 hj10).2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hLow (z : ℝ) (hz : z ∈ Icc (-M) M) (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
      |iteratedDeriv j (b r) z| ≤ 1 := by
    refine (win.derivatives r hr z (abs_le.mpr hz) j hj1 hj4).trans ?_
    have hEps1 : F.u t₀ z₀ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hA win.scale_pos.le
      linarith only [hAE, win.scale_pos.le, this]
    exact pow_le_one₀ win.scale_pos.le hEps1
  have h9Bound : ∀ z, |iteratedDeriv 9 bSharp z| ≤ B₉ := fun z => by
    simpa only [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num] using
      localizedRadius_deriv_bound (m := 9) (by decide) (by decide) hM4 hD₁₀_pos hb10
        (fun w hw => win.radius_band r hr w (abs_le.mpr hw)) hLow
        (fun w hw j hj5 hj9 => hHighD j hj5 (hj9.trans (by decide)) w hw) z
  have h10Bound : ∀ z, |iteratedDeriv 10 bSharp z| ≤ B₁₀ := fun z => by
    simpa only [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num] using
      localizedRadius_deriv_bound (m := 10) (by decide) le_rfl hM4 hD₁₀_pos hb10
        (fun w hw => win.radius_band r hr w (abs_le.mpr hw)) hLow
        (fun w hw j hj5 hj10 => hHighD j hj5 hj10 w hw) z
  have hTermHB (k : ℕ) (hk : k ≤ 10) :
      HolderBound univ (α / 2) (2 * (2048 * bumpBound 11) * (8 + D₁₀))
        (2 * (2048 * bumpBound 11) * (8 + D₁₀))
        (fun z => ((10 : ℕ).choose k : ℝ) * iteratedDeriv k (windowCutoff M) z *
          iteratedDeriv (10 - k) (fun x => b r x - b r 0) z) := by
    let φk := fun z => ((10 : ℕ).choose k : ℝ) * iteratedDeriv k (windowCutoff M) z
    let gk := fun z => iteratedDeriv (10 - k) (fun x => b r x - b r 0) z
    have hBinBound : ((10 : ℕ).choose k : ℝ) ≤ 1024 := by
      have hSum := Nat.sum_range_choose 10
      have hkR : k ∈ Finset.range 11 := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hLe : (10 : ℕ).choose k ≤ 2 ^ 10 :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hkR).trans_eq hSum
      exact_mod_cast hLe
    have hBump11 : 0 ≤ bumpBound 11 := zero_le_one.trans (one_le_bumpBound 11)
    have hPhiSup (z : ℝ) : |φk z| ≤ 1024 * bumpBound 11 := by
      dsimp only [φk]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hBinBound (abs_iteratedDeriv_windowCutoff_le hM₁ (hk.trans (by decide)) z)
        (abs_nonneg _) (by positivity)
    have hPhiDeriv (z : ℝ) : |deriv φk z| ≤ 1024 * bumpBound 11 := by
      have hSm : ContDiff ℝ 1 (iteratedDeriv k (windowCutoff M)) :=
        contDiff_iteratedDeriv_nat (n := 1) (k := k) (contDiff_windowCutoff M (n := (1 + k : ℕ)))
      have hDer : deriv φk z = ((10 : ℕ).choose k : ℝ) * iteratedDeriv (k + 1) (windowCutoff M) z := by
        dsimp only [φk]
        rw [deriv_const_mul _ (hSm.differentiable (by decide) z), ← iteratedDeriv_succ]
      rw [hDer, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hBinBound (abs_iteratedDeriv_windowCutoff_le hM₁ (by omega) z)
        (abs_nonneg _) (by positivity)
    have hPhiLip (x₁ x₂ : ℝ) : |φk x₁ - φk x₂| ≤ 1024 * bumpBound 11 * |x₁ - x₂| := by
      have hSm : ContDiff ℝ 1 φk :=
        contDiff_const.mul (contDiff_iteratedDeriv_nat (n := 1) (k := k)
          (contDiff_windowCutoff M (n := (1 + k : ℕ))))
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (s := univ) (f := φk) (fun z _ => hSm.differentiable (by decide) z)
        (fun z _ => by simpa only [Real.norm_eq_abs] using hPhiDeriv z)
        convex_univ (mem_univ x₂) (mem_univ x₁)
    have hPhiHB : HolderBound univ (α / 2) (2048 * bumpBound 11) (2048 * bumpBound 11) φk := by
      have hD : 1024 * bumpBound 11 ≤ 2048 * bumpBound 11 := by linarith only [hBump11]
      refine ⟨by positivity, by positivity, fun z _ => (hPhiSup z).trans hD, fun x₁ _ x₂ _ => ?_⟩
      by_cases hNear : |x₂ - x₁| ≤ 1
      · have hRpow : |x₂ - x₁| ≤ |x₂ - x₁| ^ (α / 2) :=
          Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁.le
        calc
          |φk x₂ - φk x₁| ≤ (1024 * bumpBound 11) * |x₂ - x₁| := hPhiLip x₂ x₁
          _ ≤ (2048 * bumpBound 11) * |x₂ - x₁| ^ (α / 2) :=
            mul_le_mul hD hRpow (abs_nonneg _) (by positivity)
      · have hFar : 1 ≤ |x₂ - x₁| ^ (α / 2) :=
          Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀.le
        have hDiff : |φk x₂ - φk x₁| ≤ 2048 * bumpBound 11 :=
          (abs_sub _ _).trans (by linarith only [hPhiSup x₂, hPhiSup x₁])
        exact hDiff.trans (le_mul_of_one_le_right (by positivity) hFar)
    have hPhiSupp : ∀ y ∉ Icc (-M) M, φk y = 0 := fun y hy => by
      have hOut : (3 / 4 : ℝ) * M < |y| := by
        have := lt_of_not_ge fun h => hy (abs_le.mp h)
        linarith only [this, hM₀]
      have hEv : windowCutoff M =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hOut)
          fun w hw => windowCutoff_eq_zero hM₀ hw.le
      dsimp only [φk]
      rw [hEv.iteratedDeriv_eq k, iteratedDeriv_const]
      split_ifs <;> ring
    have hgHB : HolderBound (Icc (-M) M) (α / 2) (8 + D₁₀) (8 + D₁₀) gk := by
      have hEps1 : F.u t₀ z₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hA win.scale_pos.le
        linarith only [hAE, win.scale_pos.le, this]
      have h8D : (8 : ℝ) ≤ 8 + D₁₀ := by linarith only [hD₁₀_pos]
      have h2D : (2 : ℝ) ≤ 8 + D₁₀ := by linarith only [hD₁₀_pos]
      have hD8 : D₁₀ ≤ 8 + D₁₀ := by linarith only [hD₁₀_pos]
      rcases eq_or_lt_of_le (Nat.zero_le (10 - k)) with h0 | hPos
      · have hgEq : gk = fun z => b r z - b r 0 := by
          funext z; dsimp only [gk]; rw [← h0, iteratedDeriv_zero]
        rw [hgEq]
        have hSup : ∀ z ∈ Icc (-M) M, |b r z - b r 0| ≤ 4 := fun z hz => by
          have hzB := win.radius_band r hr z (abs_le.mpr hz)
          have h0B := win.radius_band r hr 0 (by simp [hM₀.le])
          have hDiffB : |b r z - b r 0| ≤ 3 / 2 :=
            abs_le.mpr ⟨by linarith only [hzB.1, h0B.2], by linarith only [hzB.2, h0B.1]⟩
          linarith only [hDiffB]
        refine ⟨by positivity, by positivity, fun z hz => (hSup z hz).trans (by linarith only [h8D]),
            fun y hy x hx => ?_⟩
        by_cases hNear : |x - y| ≤ 1
        · have hLip : |(b r x - b r 0) - (b r y - b r 0)| ≤ |x - y| := by
            have hd : Differentiable ℝ (b r) := hb10.differentiable (by simp)
            have hSlope (z : ℝ) (hz : z ∈ Icc (-M) M) : |deriv (b r) z| ≤ 1 := by
              simpa only [iteratedDeriv_one] using hLow z hz 1 le_rfl (by decide)
            have hSub := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-M) M)
              (fun z _ => hd z) (fun z hz => by simpa only [Real.norm_eq_abs] using hSlope z hz)
              (convex_Icc _ _) hy hx
            simpa only [Real.norm_eq_abs, one_mul, sub_sub_sub_cancel_right] using hSub
          have hRpow : |x - y| ≤ |x - y| ^ (α / 2) :=
            Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁.le
          calc
            |(b r x - b r 0) - (b r y - b r 0)| ≤ |x - y| := hLip
            _ ≤ |x - y| ^ (α / 2) := hRpow
            _ ≤ (8 + D₁₀) * |x - y| ^ (α / 2) := le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (by linarith only [h8D])
        · have hFar : 1 ≤ |x - y| ^ (α / 2) :=
            Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀.le
          have hDiff : |(b r x - b r 0) - (b r y - b r 0)| ≤ 8 :=
            (abs_sub _ _).trans (by linarith only [hSup x hx, hSup y hy])
          calc
            |(b r x - b r 0) - (b r y - b r 0)| ≤ 8 := hDiff
            _ ≤ 8 * |x - y| ^ (α / 2) := le_mul_of_one_le_right (by norm_num) hFar
            _ ≤ (8 + D₁₀) * |x - y| ^ (α / 2) := mul_le_mul_of_nonneg_right h8D (Real.rpow_nonneg (abs_nonneg _) _)
      · have hgEq : gk = iteratedDeriv (10 - k) (b r) := by
          funext z; dsimp only [gk]
          have hd : (fun x => b r x - b r 0) = fun x => -b r 0 + b r x := by funext x; ring
          rw [hd, iteratedDeriv_const_add hPos]
        rw [hgEq]
        by_cases hq4 : 10 - k ≤ 4
        · refine ⟨by positivity, by positivity,
              fun z hz => ((hLow z hz (10 - k) hPos hq4).trans (by linarith only)).trans h2D,
              fun y hy x hx => ?_⟩
          by_cases hNear : |x - y| ≤ 1
          · have hMod : |iteratedDeriv (10 - k) (b r) x - iteratedDeriv (10 - k) (b r) y| ≤
                |x - y| ^ (α / 2) := by
              rcases lt_or_eq_of_le hq4 with hlt | hEq4
              · have hd : Differentiable ℝ (iteratedDeriv (10 - k) (b r)) :=
                  hb10.differentiable_iteratedDeriv (10 - k) (by exact_mod_cast (by omega : 10 - k < 10))
                have hSlope (z : ℝ) (hz : z ∈ Icc (-M) M) :
                    |deriv (iteratedDeriv (10 - k) (b r)) z| ≤ 1 := by
                  rw [← iteratedDeriv_succ]
                  exact hLow z hz (10 - k + 1) (by omega) (by omega)
                have hSub := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-M) M)
                  (fun z _ => hd z) (fun z hz => by simpa only [Real.norm_eq_abs] using hSlope z hz)
                  (convex_Icc _ _) hy hx
                rw [Real.norm_eq_abs, one_mul] at hSub
                exact hSub.trans (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁.le)
              · rw [hEq4]
                have h4M := win.fourth_modulus r hr x y (abs_le.mpr hx) (abs_le.mpr hy) hNear
                have hEpow : F.u t₀ z₀ ^ (4 + α) ≤ 1 :=
                  Real.rpow_le_one win.scale_pos.le hEps1 (by linarith only [hα])
                have hDist : |x - y| ^ α ≤ |x - y| ^ (α / 2) :=
                  Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hNear hσ₀.le (by linarith only [hα])
                calc
                  |iteratedDeriv 4 (b r) x - iteratedDeriv 4 (b r) y| ≤ F.u t₀ z₀ ^ (4 + α) * |x - y| ^ α := h4M
                  _ ≤ 1 * |x - y| ^ (α / 2) :=
                    mul_le_mul hEpow hDist (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
                  _ = |x - y| ^ (α / 2) := one_mul _
            exact hMod.trans (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _)
              (by linarith only [h2D]))
          · have hFar : 1 ≤ |x - y| ^ (α / 2) :=
              Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀.le
            have hDiff : |iteratedDeriv (10 - k) (b r) x - iteratedDeriv (10 - k) (b r) y| ≤ 2 :=
              (abs_sub _ _).trans (by linarith only [hLow x hx (10 - k) hPos hq4, hLow y hy (10 - k) hPos hq4])
            calc
              |iteratedDeriv (10 - k) (b r) x - iteratedDeriv (10 - k) (b r) y| ≤ 2 := hDiff
              _ ≤ 2 * |x - y| ^ (α / 2) := le_mul_of_one_le_right (by norm_num) hFar
              _ ≤ (8 + D₁₀) * |x - y| ^ (α / 2) := mul_le_mul_of_nonneg_right h2D (Real.rpow_nonneg (abs_nonneg _) _)
        · refine ⟨by positivity, by positivity,
              fun z hz => (hHighD (10 - k) (by omega) (by omega) z hz).trans hD8,
              fun y hy x hx => ?_⟩
          exact (hHighDiff (10 - k) (by omega) (by omega) x hx y hy).trans
            (mul_le_mul_of_nonneg_right hD8 (Real.rpow_nonneg (abs_nonneg _) _))
    exact holder_cutoff hM₀.le hσ₀.le hPhiHB hPhiSupp hgHB
  have hSumHB := holderBound_finset_sum (Finset.range 11)
    (fun k hk => hTermHB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hLeibniz : ∀ z, iteratedDeriv 10 bSharp z =
      ∑ k ∈ Finset.range 11, ((10 : ℕ).choose k : ℝ) * iteratedDeriv k (windowCutoff M) z *
        iteratedDeriv (10 - k) (fun x => b r x - b r 0) z := fun z => by
    have hbAt : ContDiffAt ℝ 10 (b r) z := hb10.contDiffAt
    have hχ : ContDiffAt ℝ 10 (windowCutoff M) z :=
      (contDiff_windowCutoff M (n := ⊤)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hRad : bSharp = fun x => b r 0 + windowCutoff M x * (b r x - b r 0) := rfl
    rw [hRad, iteratedDeriv_const_add (by decide : 0 < 10),
      iteratedDeriv_fun_mul hχ (hbAt.sub contDiffAt_const)]
  have hSumEq : ∑ _k ∈ Finset.range 11, (2 * (2048 * bumpBound 11) * (8 + D₁₀)) =
      11 * (2 * (2048 * bumpBound 11) * (8 + D₁₀)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hSumEq] at hSumHB
  have h10HB := hSumHB.congr fun z _ => (hLeibniz z).symm
  have hCap1 : B₉ ≤ H_ord1 := by
    have hMax : B₉ ≤ max B₉ B₁₀ := le_max_left _ _
    have h11 : 0 ≤ 11 * (2 * (2048 * bumpBound 11) * (8 + D₁₀)) := by
      have := one_le_bumpBound 11; positivity
    have hMax0 : 0 ≤ max B₉ B₁₀ := hMax.trans' (by have := one_le_bumpBound 9; positivity)
    dsimp only [H_ord1]; linarith only [hMax, h11, hMax0]
  have hCap2 : 11 * (2 * (2048 * bumpBound 11) * (8 + D₁₀)) ≤ H_ord1 := by
    have hMax0 : 0 ≤ max B₉ B₁₀ := le_trans (by have := one_le_bumpBound 9; positivity) (le_max_left B₉ B₁₀)
    dsimp only [H_ord1]; linarith only [hMax0]
  refine ⟨hOrd1, fun z => (h9Bound z).trans hCap1, fun z₁ z₂ => ?_⟩
  rw [← iteratedDeriv_succ (n := 9)]
  exact (h10HB.abs_sub_le z₂ (mem_univ _) z₁ (mem_univ _)).trans
    (mul_le_mul_of_nonneg_right hCap2 (Real.rpow_nonneg (abs_nonneg _) _))

private theorem windowNinthJet_fderiv_bound {α L A K KE BD M₂ T t₀ z₀ M B c p_exp C_ord1 D_forcing : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hM16 : 16 * centralHalfWidth K ≤ M) (hAE : A * F.u t₀ z₀ ≤ 1)
    (_hc : 0 < c) (_hp_exp : 0 ≤ p_exp) (hD_forcing : 0 ≤ D_forcing)
    (hC6_eq : ∀ s ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ ζ : ℝ, |ζ| ≤ M / 4 →
      HasDerivWithinAt
        (fun q => windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) q ζ)
        (frameGraphOperator
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s 0)
          (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ (graphLift F.h t₀ z₀) s)
          (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) s)) ζ +
         AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ s ζ)
        (normalizedTimes t₀ (graphLift F.h t₀ z₀)) s)
    (hForce9All : ∀ r ∈ Ioo (-(min 1 (t₀ / graphLift F.h t₀ z₀))) 0,
      let ρ := graphLift F.h t₀ z₀
      let bSharp := localizedRadius M (windowChart (graphLift F.h) Z t₀ ρ r)
      let R_r := windowChart (graphLift F.h) Z t₀ ρ r 0
      let T_r := normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r
      let e_r := backgroundStrain R_r T_r
      ContDiff ℝ ∞ bSharp ∧
      (∃ Bv ≥ (0 : ℝ), ∃ (hCv : Continuous (iteratedDeriv 9 bSharp))
          (hBv : ∀ x, |iteratedDeriv 9 bSharp x| ≤ Bv),
        ∃ (H_force frozen : ℝ → ℝ) (Bf : ℝ), 0 ≤ Bf ∧
          ∃ (hCf : Continuous frozen) (hBf : ∀ x, |frozen x| ≤ Bf),
          Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
            lineMultiplier (cylinderAngularSymbol R_r e_r)
              (Lp.toTemperedDistribution (realProfileLInf hCv hBv)) ∧
          HolderBound (Icc (-(centralHalfWidth K)) (centralHalfWidth K)) (α / 2)
            (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
            (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
            H_force ∧
          ∀ ζ, |ζ| ≤ centralHalfWidth K →
            iteratedDeriv 9 (fun x => frameGraphOperator R_r T_r bSharp x +
              AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r x) ζ =
              frozen ζ - e_r * ζ * deriv (iteratedDeriv 9 bSharp) ζ -
                9 * e_r * iteratedDeriv 9 bSharp ζ + H_force ζ))
    (hOrd1_const : 0 < C_ord1)
    (hOrd1_op : ∀ R' ∈ Icc (1 / 2 : ℝ) 2, ∀ e' : ℝ, |e'| ≤ 2 * (K + 2) →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ 1 f, ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y, |deriv f x - deriv f y| ≤ H * |x - y| ^ (α / 2)) →
      ∃ v : ℝ → ℝ, ∃ (hv : Continuous v) (hvBound : ∀ x, |v x| ≤ C_ord1 * H),
        Lp.toTemperedDistribution (realProfileLInf hv hvBound) =
          lineMultiplier (cylinderAngularSymbol R' e')
            (Lp.toTemperedDistribution (realProfileLInf hf.continuous hbound)) ∧
        ∀ x y, |v x - v y| ≤ C_ord1 * H * |x - y| ^ (α / 2)) :
    let ρ := graphLift F.h t₀ z₀
    let b := windowChart (graphLift F.h) Z t₀ ρ
    ∃ C_fderiv ≥ (0 : ℝ), ∀ r ∈ Ioo (-(min 1 (t₀ / ρ))) 0, ∀ ζ : ℝ, |ζ| ≤ centralHalfWidth K →
      ∃ D : (ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivAt (windowNinthJet M b) D (ζ, r) ∧ ‖D‖ ≤ C_fderiv := by
  intro ρ b
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM₀ : 0 < M := by linarith only [hM4]
  let D₁₀ := (2 : ℝ) ^ (12 : ℕ) * B
  let B₉ := 512 * bumpBound 9 * (4 + D₁₀)
  let B₁₀ := 1024 * bumpBound 10 * (4 + D₁₀)
  let H_ord1 := 11 * (2 * (2048 * bumpBound 11) * (8 + D₁₀)) + 2 * max B₉ B₁₀
  have hLoc9 := localized_deriv_nine_holder F hα hα₁ hA hB hT ht₀ hN win hM4 hAE
  let M_H := D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M))
  let C_fderiv := B₁₀ + (C_ord1 * H_ord1 + 2 * (K + 2) * centralHalfWidth K * B₁₀ +
    9 * (2 * (K + 2)) * B₉ + M_H)
  have hC_nonneg : 0 ≤ C_fderiv := by
    have := one_le_bumpBound 9
    have := one_le_bumpBound 10
    have := one_le_bumpBound 11
    have := win.scale_pos
    dsimp only [C_fderiv, B₁₀, B₉, H_ord1, D₁₀, M_H]
    positivity
  refine ⟨C_fderiv, hC_nonneg, fun r hr ζ hζ => ?_⟩
  have hrMem : r ∈ normalizedTimes t₀ ρ := ⟨hr.1.le, hr.2.le⟩
  have hR_band := win.cylinderRadius_mem hM₀.le r
  have hR_eq := win.cylinderRadius_on hrMem
  have he_bound := win.abs_cylinderStrain_le hM₀.le r
  have he_eq : win.cylinderStrain r = backgroundStrain (b r 0)
      (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r) := by
    rw [win.cylinderStrain_on hrMem]; rfl
  obtain ⟨_, Bv, _, hCv, hBv, H_force, frozen, Bf, _, hCf, hBf, hFrozen_TD, hH_HB, hForce9⟩ :=
    hForce9All r hr
  have hForce9' : ∀ x, |x| ≤ centralHalfWidth K →
      iteratedDeriv 9 (fun z => frameGraphOperator (b r 0)
        (normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r) (localizedRadius M (b r)) z +
        AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r z) x =
        frozen x - win.cylinderStrain r * x * deriv (iteratedDeriv 9 (localizedRadius M (b r))) x -
          9 * win.cylinderStrain r * iteratedDeriv 9 (localizedRadius M (b r)) x + H_force x := by
    intro x hx; rw [he_eq]; exact hForce9 x hx
  obtain ⟨D, hD, hD01⟩ := interior_windowNinthJet_fderiv F hK₀ hT ht₀ win hr hM16 hC6_eq hForce9' hζ
  refine ⟨D, hD, ?_⟩
  have hNormOp : ‖D‖ ≤ |D (1, 0)| + |D (0, 1)| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have hv1 : |v.1| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_snd_le v
    calc
      |v.1 * D (1, 0) + v.2 * D (0, 1)| ≤ |v.1 * D (1, 0)| + |v.2 * D (0, 1)| := abs_add_le _ _
      _ = |v.1| * |D (1, 0)| + |v.2| * |D (0, 1)| := by rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ * |D (1, 0)| + ‖v‖ * |D (0, 1)| :=
        add_le_add (mul_le_mul_of_nonneg_right hv1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))
      _ = (|D (1, 0)| + |D (0, 1)|) * ‖v‖ := by ring
  have hPath1 : HasDerivAt (fun x : ℝ => (x, r)) (1, 0) ζ :=
    (hasDerivAt_id ζ).prodMk (hasDerivAt_const ζ r)
  have hD10_eq : D (1, 0) = iteratedDeriv 10 (localizedRadius M (b r)) ζ := by
    have h1 := (hD.comp_hasDerivAt ζ hPath1).deriv
    change deriv (iteratedDeriv 9 (localizedRadius M (b r))) ζ = D (1, 0) at h1
    rw [← h1, ← iteratedDeriv_succ]
  have hD10_bound : |D (1, 0)| ≤ B₁₀ := by
    rw [hD10_eq]
    have hb10 := windowChart_contDiff_slice F hT ht₀ win hrMem
    have hHigh := F.highDerivative_bounds hα hα₁ (zero_le_one.trans hA) hB hT ht₀ hN win hrMem
    have hPowAE : (A * F.u t₀ z₀) ^ (4 + α) ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (zero_le_one.trans hA) win.scale_pos.le) hAE (by linarith only [hα])
    have hLow (z : ℝ) (hz : z ∈ Icc (-M) M) (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
        |iteratedDeriv j (b r) z| ≤ 1 := by
      refine (win.derivatives r hrMem z (abs_le.mpr hz) j hj1 hj4).trans ?_
      have hEps1 : F.u t₀ z₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hA win.scale_pos.le
        linarith only [hAE, win.scale_pos.le, this]
      exact pow_le_one₀ win.scale_pos.le hEps1
    simpa only [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num] using
      localizedRadius_deriv_bound (m := 10) (by decide) le_rfl hM4 (by positivity : 0 ≤ (2 : ℝ) ^ (12 : ℕ) * B) hb10
        (fun w hw => win.radius_band r hrMem w (abs_le.mpr hw)) hLow
        (fun w hw j hj5 hj10 => ((hHigh j hj5 hj10).1 w hw).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))) ζ
  have hU9_bound : |windowNinthJet M b (ζ, r)| ≤ B₉ := by
    change |iteratedDeriv 9 (localizedRadius M (b r)) ζ| ≤ B₉
    have hb10 := windowChart_contDiff_slice F hT ht₀ win hrMem
    have hHigh := F.highDerivative_bounds hα hα₁ (zero_le_one.trans hA) hB hT ht₀ hN win hrMem
    have hPowAE : (A * F.u t₀ z₀) ^ (4 + α) ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (zero_le_one.trans hA) win.scale_pos.le) hAE (by linarith only [hα])
    have hLow (z : ℝ) (hz : z ∈ Icc (-M) M) (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
        |iteratedDeriv j (b r) z| ≤ 1 := by
      refine (win.derivatives r hrMem z (abs_le.mpr hz) j hj1 hj4).trans ?_
      have hEps1 : F.u t₀ z₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hA win.scale_pos.le
        linarith only [hAE, win.scale_pos.le, this]
      exact pow_le_one₀ win.scale_pos.le hEps1
    simpa only [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num] using
      localizedRadius_deriv_bound (m := 9) (by decide) (by decide) hM4 (by positivity : 0 ≤ (2 : ℝ) ^ (12 : ℕ) * B) hb10
        (fun w hw => win.radius_band r hrMem w (abs_le.mpr hw)) hLow
        (fun w hw j hj5 hj9 => ((hHigh j hj5 (hj9.trans (by decide))).1 w hw).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))) ζ
  obtain ⟨hOrd1_sm, hOrd1_sup, hOrd1_mod⟩ := hLoc9 r hrMem
  have hH_ord1_nonneg : 0 ≤ H_ord1 := (abs_nonneg _).trans (hOrd1_sup 0)
  obtain ⟨frozen_eq, hfEqC, hfEqB, hfEqTD, _⟩ :=
    hOrd1_op (win.cylinderRadius r) hR_band (win.cylinderStrain r) he_bound hH_ord1_nonneg
      hOrd1_sm hOrd1_sup hOrd1_mod
  have hFrozenEq : frozen ζ = frozen_eq ζ := by
    have hSameIn : Lp.toTemperedDistribution (realProfileLInf hCv hBv) =
        Lp.toTemperedDistribution (realProfileLInf hOrd1_sm.continuous hOrd1_sup) := by
      ext1 φ
      simp only [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [realProfileLInf_ae hCv hBv,
        realProfileLInf_ae hOrd1_sm.continuous hOrd1_sup] with x h1 h2
      rw [h1, h2]
    have hTD_eq : Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
        Lp.toTemperedDistribution (realProfileLInf hfEqC hfEqB) := by
      rw [hFrozen_TD, hfEqTD, hR_eq, he_eq, hSameIn]
    exact eq_of_toTemperedDistribution_realProfileLInf_eq hCf hBf hfEqC hfEqB hTD_eq ζ
  have hFrozen_bound : |frozen ζ| ≤ C_ord1 * H_ord1 := hFrozenEq ▸ hfEqB ζ
  have hH_bound : |H_force ζ| ≤ M_H := hH_HB.abs_le ζ (abs_le.mp hζ)
  have hD01_bound : |D (0, 1)| ≤ C_ord1 * H_ord1 + 2 * (K + 2) * centralHalfWidth K * B₁₀ +
      9 * (2 * (K + 2)) * B₉ + M_H := by
    rw [hD01]
    have h1 : |win.cylinderStrain r * ζ * D (1, 0)| ≤ 2 * (K + 2) * centralHalfWidth K * B₁₀ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul he_bound hζ (abs_nonneg _) (by positivity)) hD10_bound
        (abs_nonneg _) (by positivity)
    have h2 : |9 * win.cylinderStrain r * windowNinthJet M b (ζ, r)| ≤ 9 * (2 * (K + 2)) * B₉ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left he_bound (by norm_num)) hU9_bound
        (abs_nonneg _) (by positivity)
    calc
      |frozen ζ - win.cylinderStrain r * ζ * D (1, 0) - 9 * win.cylinderStrain r * windowNinthJet M b (ζ, r) + H_force ζ| ≤
          |frozen ζ - win.cylinderStrain r * ζ * D (1, 0) - 9 * win.cylinderStrain r * windowNinthJet M b (ζ, r)| +
            |H_force ζ| := abs_add_le _ _
      _ ≤ |frozen ζ - win.cylinderStrain r * ζ * D (1, 0)| +
            |9 * win.cylinderStrain r * windowNinthJet M b (ζ, r)| + |H_force ζ| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|frozen ζ| + |win.cylinderStrain r * ζ * D (1, 0)|) +
            |9 * win.cylinderStrain r * windowNinthJet M b (ζ, r)| + |H_force ζ| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith only [hFrozen_bound, h1, h2, hH_bound]
  exact hNormOp.trans (add_le_add hD10_bound hD01_bound)

private theorem continuousOn_cutoffState_slice {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) {T t₀ z₀ M : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hM : 0 ≤ M)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) (x : ℝ) :
    ContinuousOn (fun r =>
        cutoffState (timeCutoff t₀ (graphLift F.h t₀ z₀)) win.cylinderStrain M
          (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀)) r x)
      (normalizedTimes t₀ (graphLift F.h t₀ z₀)) := by
  let P : ℝ × ℝ → ℝ := fun p =>
    cutoffState (timeCutoff t₀ (graphLift F.h t₀ z₀)) win.cylinderStrain M
      (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀)) p.1 p.2
  have hPair : ContinuousOn P (normalizedTimes t₀ (graphLift F.h t₀ z₀) ×ˢ univ) :=
    continuousOn_cutoffState_pair F hT ht₀ hM win
  have hComp : ContinuousOn (P ∘ fun r : ℝ => (r, x)) (normalizedTimes t₀ (graphLift F.h t₀ z₀)) :=
    hPair.comp (continuous_id.continuousOn.prodMk continuousOn_const) (fun r hr => ⟨hr, mem_univ x⟩)
  exact hComp.congr (fun _ _ => rfl)

private theorem lipschitzOnWith_cutoffState_Icc {L α A K KE BD M₂ T t₀ z₀ M : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hK : 0 ≤ K) (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hM16 : 16 * centralHalfWidth K ≤ M)
    {C_fderiv : ℝ} (hCfd : 0 ≤ C_fderiv)
    (hFderiv : ∀ r ∈ Ioo (-(min 1 (t₀ / graphLift F.h t₀ z₀))) 0,
      ∀ ζ : ℝ, |ζ| ≤ centralHalfWidth K →
      ∃ D : (ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivAt (windowNinthJet M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀))) D (ζ, r) ∧
          ‖D‖ ≤ C_fderiv)
    {Az F_tot : ℝ → ℝ → ℝ} {D_act H_evol Bv_unif : ℝ}
    (hD0 : 0 ≤ D_act) (hH0 : 0 ≤ H_evol) (hBv0 : 0 ≤ Bv_unif)
    (hAz : Measurable (Function.uncurry Az)) (hF : Measurable (Function.uncurry F_tot))
    (hABound : ∀ r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ x, |Az r x| ≤ D_act)
    (hFBound : ∀ r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ x, |F_tot r x| ≤ H_evol)
    (hEq : ∀ᵐ r ∂volume.restrict (normalizedTimes t₀ (graphLift F.h t₀ z₀)), ∀ x,
      HasDerivAt (fun q => cutoffState (timeCutoff t₀ (graphLift F.h t₀ z₀)) win.cylinderStrain M
        (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀)) q x) (Az r x + F_tot r x) r)
    (hBv : ∀ r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀), ∀ z,
      |iteratedDeriv 9 (localizedRadius M (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)) z| ≤
        Bv_unif) :
    let ρ := graphLift F.h t₀ z₀
    let J := normalizedTimes t₀ ρ
    let b := windowChart (graphLift F.h) Z t₀ ρ
    ∀ x ∈ Icc (-2 : ℝ) 2,
      LipschitzOnWith (NNReal.mk (D_act + H_evol) (add_nonneg hD0 hH0))
        (fun r => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x) J := by
  intro ρ J b x _
  let s₀ := -(min 1 (t₀ / ρ))
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM0 : 0 ≤ M := by linarith only [hM4]
  have hs₀ : s₀ ≤ 0 := neg_nonpos.mpr (le_min (by norm_num) (div_nonneg win.time_nonneg win.radius_pos.le))
  have hR := win.measurable_cylinderRadius (F.continuousOn_windowRadius ⟨ht₀.1, ht₀.2.trans hT.2⟩ win)
  have he := win.measurable_cylinderStrain hR
  let L_sc_nn : ℝ≥0 := NNReal.mk (Real.exp (2 * (K + 2)) * (2 * (K + 2))) (by positivity)
  have hScaleLip : LipschitzOnWith L_sc_nn
      (dilation win.cylinderStrain) (Icc (-1 : ℝ) 0) :=
    lipschitzOnWith_dilation (by positivity) he (fun r => win.abs_cylinderStrain_le hM0 r)
  have hJsub : J ⊆ Icc (-1 : ℝ) 0 := fun r hr =>
    ⟨(neg_le_neg (min_le_left 1 (t₀ / ρ))).trans hr.1, hr.2⟩
  let L_out_nn : ℝ≥0 := NNReal.mk (D_act + H_evol) (add_nonneg hD0 hH0)
  change LipschitzOnWith L_out_nn (fun r => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x) J
  by_cases hxCut : spatialCutoff x = 0
  · have hZero : ∀ r ∈ J, cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x = 0 := by
      intro r _
      change timeCutoff t₀ ρ r * spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r * x, r) = 0
      rw [hxCut, mul_zero, zero_mul]
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro r₁ hr₁ r₂ hr₂
    rw [hZero r₁ hr₁, hZero r₂ hr₂, sub_self, norm_zero]
    exact mul_nonneg (add_nonneg hD0 hH0) (norm_nonneg _)
  · have hx2 : |x| < 2 := by
      by_contra hGe
      exact hxCut (spatialCutoff_eq_zero (le_of_not_gt hGe))
    have hContOn : ContinuousOn (fun r => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x) J :=
      continuousOn_cutoffState_slice F hT ht₀ hM0 win x
    have hLocal : ∀ a ∈ Ioo s₀ 0, ∀ b₁ ∈ Ioo s₀ 0, a ≤ b₁ →
        AbsolutelyContinuousOnInterval
          (fun r => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x) a b₁ := by
      intro a ha b₁ hb₁ hab
      have hSubJ : Icc a b₁ ⊆ J := fun q hq => ⟨ha.1.le.trans hq.1, hq.2.trans hb₁.2.le⟩
      have hSubIoo : Icc a b₁ ⊆ Ioo s₀ 0 := fun q hq => ⟨ha.1.trans_le hq.1, hq.2.trans_lt hb₁.2⟩
      let S := Icc (-(centralHalfWidth K)) (centralHalfWidth K)
      have hConvex : Convex ℝ (S ×ˢ Icc a b₁) := (convex_Icc _ _).prod (convex_Icc _ _)
      let L_cfd_nn : ℝ≥0 := NNReal.mk C_fderiv hCfd
      have hJetLip : LipschitzOnWith L_cfd_nn (windowNinthJet M b) (S ×ˢ Icc a b₁) := by
        refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_ hConvex
        · intro p hp
          obtain ⟨D, hD, _⟩ := hFderiv p.2 (hSubIoo hp.2) p.1 (abs_le.mpr hp.1)
          exact hD.differentiableAt
        · intro p hp
          obtain ⟨D, hD, hDB⟩ := hFderiv p.2 (hSubIoo hp.2) p.1 (abs_le.mpr hp.1)
          change ‖fderiv ℝ (windowNinthJet M b) p‖ ≤ C_fderiv
          rwa [hD.fderiv]
      let L_sc := Real.exp (2 * (K + 2)) * (2 * (K + 2))
      let L_γ := max 1 (L_sc * |x|)
      have hLγ0 : 0 ≤ L_γ := le_trans zero_le_one (le_max_left _ _)
      let L_γ_nn : ℝ≥0 := NNReal.mk L_γ hLγ0
      have hGammaLip : LipschitzOnWith L_γ_nn
          (fun r => (dilation win.cylinderStrain r * x, r)) (Icc a b₁) := by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro r₁ hr₁ r₂ hr₂
        have hSc := (lipschitzOnWith_iff_norm_sub_le.mp hScaleLip) (hJsub (hSubJ hr₁)) (hJsub (hSubJ hr₂))
        have h1 : |dilation win.cylinderStrain r₁ * x - dilation win.cylinderStrain r₂ * x| ≤
            L_γ * |r₁ - r₂| := by
          rw [← sub_mul, abs_mul]
          calc
            |dilation win.cylinderStrain r₁ - dilation win.cylinderStrain r₂| * |x| ≤
                (L_sc * |r₁ - r₂|) * |x| := mul_le_mul_of_nonneg_right hSc (abs_nonneg _)
            _ = (L_sc * |x|) * |r₁ - r₂| := by ring
            _ ≤ L_γ * |r₁ - r₂| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        have h2 : |r₁ - r₂| ≤ L_γ * |r₁ - r₂| := le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
        change ‖(dilation win.cylinderStrain r₁ * x - dilation win.cylinderStrain r₂ * x, r₁ - r₂)‖ ≤
            L_γ * ‖r₁ - r₂‖
        rw [Prod.norm_def, max_le_iff]
        exact ⟨by simpa only [Real.norm_eq_abs] using h1, by simpa only [Real.norm_eq_abs] using h2⟩
      have hGammaMaps : MapsTo (fun r => (dilation win.cylinderStrain r * x, r)) (Icc a b₁) (S ×ˢ Icc a b₁) := by
        intro r hr
        refine ⟨abs_le.mp ?_, hr⟩
        have hScaleMem := win.cylinderDilation_mem hM0 (hSubJ hr)
        have hScalePos : 0 < dilation win.cylinderStrain r := dilation_pos _ r
        rw [abs_mul, abs_of_pos hScalePos]
        have hC : centralHalfWidth K = 2 * Real.exp (2 * (K + 2)) := rfl
        calc
          dilation win.cylinderStrain r * |x| ≤ Real.exp (2 * (K + 2)) * 2 :=
            mul_le_mul hScaleMem.2 hx2.le (abs_nonneg _) (Real.exp_pos _).le
          _ = centralHalfWidth K := by rw [hC]; ring
      let L_comp_nn : ℝ≥0 := L_cfd_nn * L_γ_nn
      have hCompLip : LipschitzOnWith L_comp_nn
          (fun r => windowNinthJet M b (dilation win.cylinderStrain r * x, r)) (Icc a b₁) :=
        hJetLip.comp hGammaLip hGammaMaps
      let L_psi_nn : ℝ≥0 := NNReal.mk (4 * spatialCutoffJetBound)
        (by have := one_le_spatialCutoffJetBound; positivity)
      have hPsiLip : LipschitzOnWith L_psi_nn (timeCutoff t₀ ρ) (Icc a b₁) := by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro r₁ _ r₂ _
        simpa only [Real.norm_eq_abs, NNReal.coe_mk] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
          (fun z _ => (contDiff_timeCutoff t₀ ρ).differentiable (by simp) z)
          (fun z _ => by
            change |deriv (timeCutoff t₀ ρ) z| ≤ 4 * spatialCutoffJetBound
            exact abs_deriv_timeCutoff_le t₀ ρ z)
          convex_univ (mem_univ r₂) (mem_univ r₁)
      let K_prod := 1 * (C_fderiv * L_γ) + 4 * spatialCutoffJetBound * Bv_unif
      let K_prod_nn : ℝ≥0 := NNReal.mk K_prod (by have := one_le_spatialCutoffJetBound; positivity)
      have hProdLip : LipschitzOnWith K_prod_nn
          (fun r => timeCutoff t₀ ρ r * (spatialCutoff x *
            windowNinthJet M b (dilation win.cylinderStrain r * x, r))) (Icc a b₁) := by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro r₁ hr₁ r₂ hr₂
        have hC := spatialCutoff_mem_Icc x
        have hCut1 : |spatialCutoff x| ≤ 1 := by rw [abs_of_nonneg hC.1]; exact hC.2
        have hP := (lipschitzOnWith_iff_norm_sub_le.mp hPsiLip) hr₁ hr₂
        have hW := (lipschitzOnWith_iff_norm_sub_le.mp hCompLip) hr₁ hr₂
        have hW_sub : |spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₁ * x, r₁) -
            spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)| ≤
            C_fderiv * L_γ * |r₁ - r₂| := by
          rw [← mul_sub, abs_mul]
          calc
            |spatialCutoff x| * |windowNinthJet M b _ - windowNinthJet M b _| ≤
                1 * (C_fderiv * L_γ * |r₁ - r₂|) := mul_le_mul hCut1 hW (abs_nonneg _) zero_le_one
            _ = _ := by ring
        have hW_sup : |spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)| ≤
            Bv_unif := by
          rw [abs_mul]
          exact (mul_le_mul hCut1 (hBv r₂ (hSubJ hr₂) _) (abs_nonneg _) zero_le_one).trans (by linarith only)
        have hEqSub :
            timeCutoff t₀ ρ r₁ * (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₁ * x, r₁)) -
              timeCutoff t₀ ρ r₂ * (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)) =
            timeCutoff t₀ ρ r₁ * (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₁ * x, r₁) -
              spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)) +
              (timeCutoff t₀ ρ r₁ - timeCutoff t₀ ρ r₂) *
                (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)) := by ring
        change |timeCutoff t₀ ρ r₁ * (spatialCutoff x * _) - timeCutoff t₀ ρ r₂ * (spatialCutoff x * _)| ≤
            K_prod * |r₁ - r₂|
        rw [hEqSub]
        calc
          _ ≤ |timeCutoff t₀ ρ r₁| * |spatialCutoff x * _ - spatialCutoff x * _| +
                |timeCutoff t₀ ρ r₁ - timeCutoff t₀ ρ r₂| * |spatialCutoff x * _| :=
            (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
          _ ≤ 1 * (C_fderiv * L_γ * |r₁ - r₂|) + (4 * spatialCutoffJetBound * |r₁ - r₂|) * Bv_unif :=
            add_le_add (mul_le_mul (abs_timeCutoff_le_one t₀ ρ r₁) hW_sub (abs_nonneg _) zero_le_one)
              (mul_le_mul hP hW_sup (abs_nonneg _) (by have := one_le_spatialCutoffJetBound; positivity))
          _ = K_prod * |r₁ - r₂| := by dsimp only [K_prod]; ring
      have hProdLip' : LipschitzOnWith K_prod_nn
          (fun r => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r x) (uIcc a b₁) := by
        rw [uIcc_of_le hab, lipschitzOnWith_iff_norm_sub_le]
        intro r₁ hr₁ r₂ hr₂
        have hP := (lipschitzOnWith_iff_norm_sub_le.mp hProdLip) hr₁ hr₂
        have hE1 : cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r₁ x =
            timeCutoff t₀ ρ r₁ * (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₁ * x, r₁)) :=
          mul_assoc _ _ _
        have hE2 : cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b r₂ x =
            timeCutoff t₀ ρ r₂ * (spatialCutoff x * windowNinthJet M b (dilation win.cylinderStrain r₂ * x, r₂)) :=
          mul_assoc _ _ _
        rw [hE1, hE2]
        exact hP
      exact hProdLip'.absolutelyContinuousOnInterval
    have hInt : IntervalIntegrable (fun r => Az r x + F_tot r x) volume s₀ 0 := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀).2 ?_
      have hConst : Integrable (fun _ : ℝ => D_act + H_evol) (volume.restrict (Ioc s₀ 0)) :=
        ((continuous_const : Continuous (fun _ : ℝ => D_act + H_evol)).intervalIntegrable s₀ 0).1
      have hMeasSlice : Measurable (fun r => Az r x + F_tot r x) :=
        (hAz.comp (measurable_id.prodMk measurable_const)).add
          (hF.comp (measurable_id.prodMk measurable_const))
      refine hConst.mono' hMeasSlice.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hABound r (Ioc_subset_Icc_self hr) x)
        (hFBound r (Ioc_subset_Icc_self hr) x))
    have hCap : ∀ᵐ r ∂volume.restrict J, ‖Az r x + F_tot r x‖ ≤ D_act + H_evol := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hABound r hr x) (hFBound r hr x))
    exact lipschitzOnWith_of_localAC_of_ae_hasDerivAt hs₀ hContOn hLocal hInt
      (hEq.mono fun r hr => hr x) hCap

/-- On any moving-window family below a quantitative scale threshold, the
cutoff state satisfies the compact-frequency Duhamel identity with a globally
`C^{α/2}(ℝ)` forcing at the `5/6`-interpolation bound. -/
theorem exists_window_cutoff_evolution {α A K BD : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hB1 : AppB.Lemma01Statement.statement)
    (hC1 : AppC.Prop01Statement.statement)
    (hC6 : AppC.Lemma06Statement.statement) :
    ∃ M₂ C_evol : ℝ, 1 ≤ M₂ ∧ 0 < C_evol ∧
      ∀ (KE B : ℝ), 1 ≤ KE → 0 ≤ B →
        ∃ δ_evol > (0 : ℝ), δ_evol ≤ 1 ∧
          ∀ {L t₀ z₀ T M : ℝ} {Z : ℝ → ℝ}
            (F : WindowFamily L α A K KE BD M₂),
            F.scalesAtMost δ_evol →
            T ∈ Icc 0 F.tb → t₀ ∈ Icc 0 T →
            inductionQuantity F.h F.u T ≤ B →
            (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
              (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
              t₀ z₀ α A K KE BD M₂ M) →
            let ρ := graphLift F.h t₀ z₀
            let s₀ := -(min 1 (t₀ / ρ))
            let b := windowChart (graphLift F.h) Z t₀ ρ
            let H_evol := C_evol * (F.u t₀ z₀ ^ (4 + α) * (1 + (1 + B) ^ (5 / 6 : ℝ)))
            ∃ (F_tot : ℝ → ℝ → ℝ),
              (∀ x : ℝ, Measurable (fun r => F_tot r x)) ∧
              (∀ r : ℝ, HolderBound univ (α / 2) H_evol H_evol (F_tot r)) ∧
              ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport (φ : ℝ → ℂ) →
                (∫ x : ℝ, (cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b 0 x : ℂ) *
                    𝓕 (φ : ℝ → ℂ) x) =
                  (∫ x : ℝ, (cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b s₀ x : ℂ) *
                    𝓕 (fun ξ => cylindricalWindowPropagator win.cylinderRadius win.cylinderStrain
                      (dilation win.cylinderStrain) s₀ 0 (2 * Real.pi * ξ) * φ ξ) x) +
                  ∫ r in s₀..0, ∫ x : ℝ, (F_tot r x : ℂ) *
                    𝓕 (fun ξ => cylindricalWindowPropagator win.cylinderRadius win.cylinderStrain
                      (dilation win.cylinderStrain) r 0 (2 * Real.pi * ξ) * φ ξ) x := by
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have h2K_pos : 0 ≤ 2 * (K + 2) := by positivity
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  obtain ⟨c_shape, p_exp, δ₀_C6, δ_shape, hc_shape, hp_exp, hδ₀_C6, hδ_shape, hShapeForcing⟩ :=
    exists_orderNineForcing_constants hα hα₁ hA hK hB1 hC1 hC6
  obtain ⟨_, _, _, δ₀_eq, hδ₀_eq, hC6_eq_all, _⟩ := hC6
  obtain ⟨C_loc_comm, hC_loc_comm, hCommLoc_all⟩ :=
    cylinderAngularCommutator_real_holder h2K_pos hσ₀ hσ₁
  obtain ⟨c_sep, hc_sep, C_sep, hC_sep, hCommSep_all⟩ :=
    cylinderAngularCommutator_separated_real_holder h2K_pos hσ₀ hσ₁
  obtain ⟨C_ord1, hC_ord1, hOrd1_all⟩ :=
    cylinderAngular_orderOne_real_holder h2K_pos hσ₀ hσ₁
  let c := min c_shape (c_sep / 8)
  have hc : 0 < c := lt_min hc_shape (by linarith only [hc_sep])
  have hc_shape_le : c ≤ c_shape := min_le_left _ _
  have hc_sep_le : c ≤ c_sep / 8 := min_le_right _ _
  let M₂ := max (1 : ℝ) (12 / c)
  have hM₂_one : 1 ≤ M₂ := le_max_left _ _
  have hM₂_ge : 12 / c ≤ M₂ := le_max_right _ _
  obtain ⟨C_interp, hC_interp, hInterp_all⟩ :=
    exists_window_slice_interpolation (α := α) (A := A) (K := K) (BD := BD) (M₂ := M₂)
      hα hα₁ (zero_le_one.trans hA)
  let L_dil := Real.exp (2 * (K + 2))
  let C_loc := max C_interp
    (L_dil * C_loc_comm * (L_dil ^ 3 * spatialCutoffJetBound) * (4 * bumpBound 3 * C_interp))
  let P_cut := 4 * spatialCutoffJetBound * L_dil
  let K_cut := 4 * spatialCutoffJetBound + 18 * (K + 2) + 1
  let C_evol := K_cut * (P_cut + 1) * (C_loc + 1)
  have h1L : 1 ≤ L_dil := Real.one_le_exp (by positivity)
  have hJet0 := one_le_spatialCutoffJetBound
  have hC_evol_pos : 0 < C_evol := by
    have : 0 < C_loc := lt_of_lt_of_le hC_interp (le_max_left _ _)
    dsimp only [C_evol, K_cut, P_cut]
    positivity
  refine ⟨M₂, C_evol, hM₂_one, hC_evol_pos, fun KE B hKE hB => ?_⟩
  obtain ⟨D_forcing, hD_forcing, hShapeWin⟩ := hShapeForcing B KE hB hKE
  let D₁₀ := (2 : ℝ) ^ (12 : ℕ) * B
  let Bv_unif := 512 * bumpBound 9 * (4 + D₁₀)
  have hBv0 : 0 ≤ Bv_unif := by
    have := one_le_bumpBound 9
    dsimp only [Bv_unif, D₁₀]; positivity
  let D_budget := max D_forcing (L_dil * C_sep * (L_dil ^ 3 * spatialCutoffJetBound) * 2 * (2 * Bv_unif))
  have hD_budget0 : 0 ≤ D_budget := hD_forcing.trans (le_max_left _ _)
  obtain ⟨δ_budget, hδ_budget_pos, hδ_budget_one, hBudget_all⟩ :=
    exists_holder_cutoffForcing_of_log_width (p := p_exp) (c := c) (M₂ := M₂)
      (κ := 4 + α) (C := C_loc) (P := P_cut) (K := K_cut)
      hp_exp hc hM₂_ge (by linarith only [hα₁]) (hC_interp.le.trans (le_max_left _ _))
      (by dsimp only [P_cut]; positivity) (by dsimp only [K_cut]; positivity) hD_budget0
  let δ₀_min := min δ₀_eq δ₀_C6
  have hδ₀_min : 0 < δ₀_min := lt_min hδ₀_eq hδ₀_C6
  obtain ⟨δ_c6, hδ_c6_pos, hδ_c6_one, hSmall_c6⟩ :=
    WindowForcingDecay.exists_log_window_smallness (p := 1) (W := 2 * M₂) (G := 1 / δ₀_min)
      zero_le_one (by positivity) (by positivity)
  obtain ⟨δ_poly, hδ_poly_pos, hδ_poly_one, hSmall_poly⟩ :=
    WindowForcingDecay.exists_log_window_smallness (p := (5 / 2 : ℝ)) (W := 2 * M₂)
      (G := (2 : ℝ) ^ (3 / 2 : ℝ) / δ_shape) (by norm_num) (by positivity) (by positivity)
  let δ_width := Real.exp (-(16 * centralHalfWidth K))
  have hδ_width_pos : 0 < δ_width := Real.exp_pos _
  let δ_evol := min (min (A⁻¹) δ_budget) (min (min δ_c6 δ_poly) δ_width)
  have hδ_evol_pos : 0 < δ_evol :=
    lt_min (lt_min (inv_pos.mpr (zero_lt_one.trans_le hA)) hδ_budget_pos)
      (lt_min (lt_min hδ_c6_pos hδ_poly_pos) hδ_width_pos)
  have hδ_evol_one : δ_evol ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans hδ_budget_one)
  refine ⟨δ_evol, hδ_evol_pos, hδ_evol_one, ?_⟩
  intro L t₀ z₀ T M Z F hScales hT ht₀ hN win
  let ρ := graphLift F.h t₀ z₀
  let s₀ := -(min 1 (t₀ / ρ))
  let J := normalizedTimes t₀ ρ
  let b := windowChart (graphLift F.h) Z t₀ ρ
  let R := win.cylinderRadius
  let e := win.cylinderStrain
  let scale := dilation e
  let ε := F.u t₀ z₀
  let H_evol := C_evol * (ε ^ (4 + α) * (1 + (1 + B) ^ (5 / 6 : ℝ)))
  have hε : 0 < ε := win.scale_pos
  have hε_le : ε ≤ δ_evol := hScales t₀ ⟨ht₀.1, ht₀.2.trans hT.2⟩ z₀
  have hε_budget : ε ≤ δ_budget := hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_one : ε ≤ 1 := hε_le.trans hδ_evol_one
  have hAE : A * ε ≤ 1 := by
    have h1 : ε ≤ A⁻¹ := hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    calc
      A * ε ≤ A * A⁻¹ := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hA)
      _ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le hA).ne'
  have hM_log : 16 * centralHalfWidth K ≤ M := by
    have hε_w : ε ≤ δ_width := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hLog : 16 * centralHalfWidth K ≤ Real.log (1 / ε) := by
      have hL := Real.log_le_log hε hε_w
      change Real.log ε ≤ Real.log (Real.exp (-(16 * centralHalfWidth K))) at hL
      rw [Real.log_exp] at hL
      rw [one_div, Real.log_inv]
      linarith only [hL]
    have hLog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε_one)
    calc
      16 * centralHalfWidth K ≤ 1 * Real.log (1 / ε) := by linarith only [hLog]
      _ ≤ M₂ * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hM₂_one hLog0
      _ ≤ M := win.width_lower
  have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
  have hM4 : 4 ≤ M := by linarith only [ha4, hM_log]
  have hM₀ : 0 < M := by linarith only [hM4]
  have hM20 : 20 < M := by linarith only [ha4, hM_log]
  have hM_nonneg : 0 ≤ M := hM₀.le
  have hSmallC6 : ε * M ≤ δ₀_min := by
    have hε_c6 : ε ≤ δ_c6 :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 := hSmall_c6 hε hε_c6 hM_nonneg win.width_upper
    rw [Real.rpow_one] at h1
    have h1' : (1 + M) * ε / δ₀_min ≤ 1 := by
      simpa only [one_div_mul_eq_div, div_mul_eq_mul_div, one_mul] using h1
    rw [div_le_one hδ₀_min] at h1'
    calc
      ε * M = M * ε := by ring
      _ ≤ (1 + M) * ε := mul_le_mul_of_nonneg_right (by linarith only) hε.le
      _ ≤ δ₀_min := h1'
  have hSmallPoly : (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * ε ≤ δ_shape := by
    have hε_p : ε ≤ δ_poly :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h1 := hSmall_poly hε hε_p hM_nonneg win.width_upper
    have h1' : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (5 / 2 : ℝ) * ε / δ_shape ≤ 1 := by
      simpa only [div_mul_eq_mul_div] using h1
    rw [div_le_one hδ_shape] at h1'
    have hM2_le : 1 + (M + 1) ≤ 2 * (1 + M) := by linarith only [hM_nonneg]
    have hPow : (1 + (M + 1)) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hM2_le (by norm_num)
    have hPow52 : (1 + M) * (1 + M) ^ (3 / 2 : ℝ) = (1 + M) ^ (5 / 2 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one (by positivity : 1 + M ≠ 0)]
      norm_num
    calc
      (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * ε ≤
          (1 + M) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ)) * ε := by
        gcongr
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((1 + M) * (1 + M) ^ (3 / 2 : ℝ)) * ε := by ring
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (5 / 2 : ℝ) * ε := by rw [hPow52]
      _ ≤ δ_shape := h1'
  have hStokes : StokesEvolution L α F.tb F.h F.velocity F.pressure :=
    ⟨F.period_pos, F.end_nonneg, F.graph_continuous, F.graph_positive, F.smooth_positive_time,
      F.stokes, F.kinematic⟩
  have hCentre : CentreWindow F.tb F.h F.velocity F.pressure Z t₀ z₀ ε K KE M :=
    ⟨⟨ht₀.1, ht₀.2.trans hT.2⟩, hε, by linarith only [hKE], win.center, win.trajectory,
      win.radius_band, win.derivatives, win.fourth_modulus, win.tension_measurable,
      win.tension_bound, win.strain⟩
  have hC6_eq := hC6_eq_all L α F.tb F.h F.velocity F.pressure hα hα₁ hStokes Z t₀ z₀ ε K KE M
    hCentre hM20 (hSmallC6.trans (min_le_left _ _))
  -- Build `u₉` and `Az` constructively using `explicitDilatedAction`
  have hR_meas : Measurable R := win.measurable_cylinderRadius (F.continuousOn_windowRadius ⟨ht₀.1, ht₀.2.trans hT.2⟩ win)
  have he_meas : Measurable e := win.measurable_cylinderStrain hR_meas
  have hScale_cont : Continuous scale := win.continuous_cylinderDilation hM_nonneg hR_meas
  have hScale_meas : Measurable scale := hScale_cont.measurable
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  have hParamsAll : ∀ r ∈ J, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ 2 * (K + 2) ∧
      scale r ∈ Icc (Real.exp (-(2 * (K + 2)))) L_dil := fun r hr =>
    ⟨win.cylinderRadius_mem hM_nonneg r, win.abs_cylinderStrain_le hM_nonneg r,
      win.cylinderDilation_mem hM_nonneg hr⟩
  have hu9_contOn : ContinuousOn (fun p : ℝ × ℝ =>
      spatialCutoff p.2 * iteratedDeriv 9 (localizedRadius M (b p.1)) (scale p.1 * p.2)) (J ×ˢ univ) :=
    continuousOn_u9_pair F hT ht₀ hM_nonneg win
  let u₉ (r x : ℝ) : ℝ := if r ∈ J then
    spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x) else 0
  have hu9_meas : Measurable (Function.uncurry u₉) := by
    have hEq : Function.uncurry u₉ = fun p : ℝ × ℝ =>
        if p.1 ∈ Icc (-(min 1 (t₀ / ρ))) 0 then
          spatialCutoff p.2 * iteratedDeriv 9 (localizedRadius M (b p.1)) (scale p.1 * p.2)
        else 0 := funext fun p => by
      have hIff : p.1 ∈ J ↔ p.1 ∈ Icc (-(min 1 (t₀ / ρ))) 0 := Iff.rfl
      by_cases hp : p.1 ∈ J
      · simp only [Function.uncurry, u₉, hp, hIff.mp hp, ↓reduceIte]
      · simp only [Function.uncurry, u₉, hp, mt hIff.mpr hp, ↓reduceIte]
    rw [hEq]
    exact measurable_piecewise_IccProd hu9_contOn
  have hu9_slice_eq (r : ℝ) (hr : r ∈ J) :
      u₉ r = fun x => spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x) := by
    funext x; dsimp only [u₉]; simp only [hr, ↓reduceIte]
  let H_f_u9 := 8 * spatialCutoffJetBound * (1 + L_dil) ^ 4 * D₁₀
  let Hu9 := 8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀
  let Hφ := C_ord1 * H_f_u9
  have hH_f_u9_pos : 0 ≤ H_f_u9 := by dsimp only [H_f_u9, D₁₀]; positivity
  have hHφ_pos : 0 ≤ Hφ := mul_nonneg hC_ord1.le hH_f_u9_pos
  have hu9_rep : ∀ r ∈ J, ∃ (huC : Continuous (u₉ r)) (huB : ∀ y, |u₉ r y| ≤ Hu9)
      (v : ℝ → ℝ) (hvC : Continuous v) (hvB : ∀ y, |v y| ≤ Hφ),
      Lp.toTemperedDistribution (realProfileLInf hvC hvB) =
        lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf huC huB)) := by
    intro r hr
    obtain ⟨hfCont, hfSup, hfMod⟩ := scaled_u9_holder_bounds hα hα₁ hA hK hB hT ht₀ hN win hr hM_log hAE
    have hR_r := (hParamsAll r hr).1
    have he_r := (hParamsAll r hr).2.1
    have hScalePos := dilation_pos e r
    obtain ⟨v_phys, hvPhysC, hvPhysB, hvPhysTD, _⟩ :=
      hOrd1_all (R r) hR_r (e r) he_r hH_f_u9_pos hfCont hfSup hfMod
    let v_dil : ℝ → ℝ := fun x => v_phys (scale r * x)
    have hvDilC : Continuous v_dil := hvPhysC.comp (continuous_const.mul continuous_id)
    have hvDilB : ∀ y, |v_dil y| ≤ Hφ := fun y => hvPhysB (scale r * y)
    have hu9C' : Continuous (fun x => spatialCutoff x *
        iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)) :=
      hu9_contOn.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
    have hu9C : Continuous (u₉ r) := (hu9_slice_eq r hr).symm ▸ hu9C'
    obtain ⟨_, hu9Sup, _⟩ := u9_slice_holder_bounds hα hα₁ hA hK hB hT ht₀ hN win hr hM_log hAE
    have hu9B : ∀ y, |u₉ r y| ≤ Hu9 := fun y => by
      rw [hu9_slice_eq r hr]; exact hu9Sup y
    refine ⟨hu9C, hu9B, v_dil, hvDilC, hvDilB, ?_⟩
    have hfDil_eq : (fun x => (fun y => spatialCutoff (y / scale r) *
        iteratedDeriv 9 (localizedRadius M (b r)) y) (scale r * x)) = u₉ r := by
      funext x
      dsimp only
      rw [hu9_slice_eq r hr, mul_div_cancel_left₀ _ hScalePos.ne']
    have hSameIn :
        dilateDistribution (scale r) hScalePos (Lp.toTemperedDistribution (realProfileLInf hfCont.continuous hfSup)) =
          Lp.toTemperedDistribution (realProfileLInf hu9C hu9B) := by
      rw [dilateDistribution_realProfile (scale r) hScalePos hfCont.continuous hfSup]
      ext1 φ
      simp only [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [realProfileLInf_ae (hfCont.continuous.comp (continuous_const.mul continuous_id))
          (fun x => hfSup (scale r * x)),
        realProfileLInf_ae hu9C hu9B] with x h1 h2
      rw [smul_eq_mul, smul_eq_mul, h1, h2]
      exact congrArg (fun t : ℝ => φ x * (t : ℂ)) (congrFun hfDil_eq x)
    rw [← dilateDistribution_realProfile (scale r) hScalePos hvPhysC hvPhysB, hvPhysTD,
      dilateDistribution_cylinderMultiplier h2K_pos hR_r he_r (scale r) hScalePos, hSameIn]
  have hRepMeas : ∀ r ∈ J, ∃ (Hu : ℝ) (huC : Continuous (u₉ r)) (huB : ∀ y, |u₉ r y| ≤ Hu)
      (v : ℝ → ℝ) (Hv : ℝ) (hvC : Continuous v) (hvB : ∀ y, |v y| ≤ Hv),
      Lp.toTemperedDistribution (realProfileLInf hvC hvB) =
        lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf huC huB)) := fun r hr => by
    obtain ⟨huC, huB, v, hvC, hvB, hTD⟩ := hu9_rep r hr
    exact ⟨Hu9, huC, huB, v, Hφ, hvC, hvB, hTD⟩
  let Aφ := explicitDilatedAction R e scale u₉ J
  have hAφ_meas : Measurable (Function.uncurry Aφ) :=
    measurable_explicitDilatedAction h2K_pos hJ_meas hR_meas he_meas hScale_meas
      (fun r hr => ⟨(hParamsAll r hr).1, (hParamsAll r hr).2.1, dilation_pos e r⟩) hu9_meas hRepMeas
  let Az (r x : ℝ) : ℝ := timeCutoff t₀ ρ r * Aφ r x
  have hAz_meas : Measurable (Function.uncurry Az) :=
    ((contDiff_timeCutoff t₀ ρ).continuous.measurable.comp measurable_fst).mul hAφ_meas
  have hAφ_bound : ∀ r ∈ J, ∀ x, |Aφ r x| ≤ Hφ := fun r hr x => by
    obtain ⟨_, _, v, _, hvB, hTD⟩ := hu9_rep r hr
    have hEq := explicitDilatedAction_eq_rep h2K_pos hr (hParamsAll r hr).1 (hParamsAll r hr).2.1
      (dilation_pos e r) hTD x
    change Aφ r x = v x at hEq
    rw [hEq]
    exact hvB x
  have hAz_bound : ∀ r ∈ J, ∀ x, |Az r x| ≤ Hφ := fun r hr x => by
    dsimp only [Az]
    rw [abs_mul]
    exact (mul_le_mul (abs_timeCutoff_le_one t₀ ρ r) (hAφ_bound r hr x) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  -- `goodDil` and `z_trunc` and `F_tot`
  let S_diff := {r : ℝ | HasDerivAt scale (e r * scale r) r}
  let goodDil := Ioo s₀ 0 ∩ S_diff
  have hGood_meas : MeasurableSet goodDil :=
    measurableSet_Ioo.inter (measurableSet_setOf_hasDerivAt_dilation he_meas hScale_cont)
  have hGood_ae : ∀ᵐ r ∂volume.restrict J, r ∈ goodDil := by
    have hIntE : IntervalIntegrable e volume (-1) 0 :=
      intervalIntegrable_strain he_meas fun r _ => win.abs_cylinderStrain_le hM_nonneg r
    have hAe1 : ∀ᵐ r ∂volume.restrict (Icc (-1 : ℝ) 0), HasDerivAt scale (e r * scale r) r :=
      ae_hasDerivAt_dilation hIntE
    have hJsub : J ⊆ Icc (-1 : ℝ) 0 := fun r hr =>
      ⟨(neg_le_neg (min_le_left 1 (t₀ / ρ))).trans hr.1, hr.2⟩
    have hAeJ : ∀ᵐ r ∂volume.restrict J, r ∈ S_diff :=
      hAe1.filter_mono (ae_mono (Measure.restrict_mono hJsub le_rfl))
    have hIooJ : ∀ᵐ r ∂volume.restrict J, r ∈ Ioo s₀ 0 := by
      have hSub : volume.restrict J = volume.restrict (Ioo s₀ 0) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      rw [hSub]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hIooJ, hAeJ] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  let z_trunc (r x : ℝ) : ℝ :=
    if r ∈ J then cutoffState (timeCutoff t₀ ρ) e M b r x else 0
  have hz_contOn : ContinuousOn (fun p : ℝ × ℝ => cutoffState (timeCutoff t₀ ρ) e M b p.1 p.2) (J ×ˢ univ) :=
    continuousOn_cutoffState_pair F hT ht₀ hM_nonneg win
  have hz_meas : Measurable (Function.uncurry z_trunc) := by
    have hEq : Function.uncurry z_trunc = fun p : ℝ × ℝ =>
        if p.1 ∈ Icc (-(min 1 (t₀ / ρ))) 0 then cutoffState (timeCutoff t₀ ρ) e M b p.1 p.2 else 0 :=
      funext fun p => by
        have hIff : p.1 ∈ J ↔ p.1 ∈ Icc (-(min 1 (t₀ / ρ))) 0 := Iff.rfl
        by_cases hp : p.1 ∈ J
        · simp only [Function.uncurry, z_trunc, hp, hIff.mp hp, ↓reduceIte]
        · simp only [Function.uncurry, z_trunc, hp, mt hIff.mpr hp, ↓reduceIte]
    rw [hEq]
    exact measurable_piecewise_IccProd hz_contOn
  have hZCont : ∀ r ∈ J, Continuous (z_trunc r) := fun r hr => by
    have hC := hz_contOn.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
    refine hC.congr fun x => ?_
    dsimp only [Function.comp_apply, id_eq, z_trunc]; simp only [hr, ↓reduceIte]
  have hLoc9_all := localized_deriv_nine_holder F hα hα₁ hA hB hT ht₀ hN win hM4 hAE
  have hBv_all : ∀ r ∈ J, ∀ z, |iteratedDeriv 9 (localizedRadius M (b r)) z| ≤ Bv_unif := by
    intro r hr z
    have hb10 := windowChart_contDiff_slice F hT ht₀ win hr
    have hHigh := F.highDerivative_bounds hα hα₁ (zero_le_one.trans hA) hB hT ht₀ hN win hr
    have hPowAE : (A * ε) ^ (4 + α) ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (zero_le_one.trans hA) hε.le) hAE (by linarith only [hα])
    have hLow (w : ℝ) (hw : w ∈ Icc (-M) M) (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
        |iteratedDeriv j (b r) w| ≤ 1 :=
      (win.derivatives r hr w (abs_le.mpr hw) j hj1 hj4).trans (pow_le_one₀ hε.le hε_one)
    simpa only [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num] using
      localizedRadius_deriv_bound (m := 9) (by decide) (by decide) hM4
        (by positivity : 0 ≤ (2 : ℝ) ^ (12 : ℕ) * B) hb10
        (fun w hw => win.radius_band r hr w (abs_le.mpr hw)) hLow
        (fun w hw j hj5 hj9 => ((hHigh j hj5 (hj9.trans (by decide))).1 w hw).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hPowAE) (by positivity))) z
  have hZBound : ∀ r ∈ J, ∀ x, |z_trunc r x| ≤ Bv_unif := fun r hr x => by
    dsimp only [z_trunc]
    simp only [hr, ↓reduceIte]
    change |timeCutoff t₀ ρ r * spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)| ≤ Bv_unif
    have hC := spatialCutoff_mem_Icc x
    rw [abs_mul, abs_mul, abs_of_nonneg hC.1]
    calc
      |timeCutoff t₀ ρ r| * spatialCutoff x * |iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)| ≤
          1 * 1 * Bv_unif := mul_le_mul (mul_le_mul (abs_timeCutoff_le_one t₀ ρ r) hC.2 hC.1 zero_le_one)
            (hBv_all r hr _) (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)
      _ = Bv_unif := by ring
  -- Slice forcing at each `r ∈ goodDil`
  have hForce9All : ∀ r ∈ Ioo s₀ 0,
      let bSharp := localizedRadius M (b r)
      let R_r := b r 0
      let T_r := normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r
      let e_r := backgroundStrain R_r T_r
      ContDiff ℝ ∞ bSharp ∧
      (∃ Bv ≥ (0 : ℝ), ∃ (hCv : Continuous (iteratedDeriv 9 bSharp))
          (hBv : ∀ x, |iteratedDeriv 9 bSharp x| ≤ Bv),
        ∃ (H_force frozen : ℝ → ℝ) (Bf : ℝ), 0 ≤ Bf ∧
          ∃ (hCf : Continuous frozen) (hBf : ∀ x, |frozen x| ≤ Bf),
          Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
            lineMultiplier (cylinderAngularSymbol R_r e_r)
              (Lp.toTemperedDistribution (realProfileLInf hCv hBv)) ∧
          HolderBound (Icc (-(centralHalfWidth K)) (centralHalfWidth K)) (α / 2)
            (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
            (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
            H_force ∧
          ∀ ζ, |ζ| ≤ centralHalfWidth K →
            iteratedDeriv 9 (fun x => frameGraphOperator R_r T_r bSharp x +
              AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r x) ζ =
              frozen ζ - e_r * ζ * deriv (iteratedDeriv 9 bSharp) ζ -
                9 * e_r * iteratedDeriv 9 bSharp ζ + H_force ζ) := by
    intro r hr
    have hrMem : r ∈ J := ⟨hr.1.le, hr.2.le⟩
    have hPhysMem : physicalTime t₀ ρ r ∈ Ioo 0 F.tb := by
      have hLo : -(t₀ / ρ) < r := (neg_le_neg (min_le_right 1 (t₀ / ρ))).trans_lt hr.1
      have hMul := mul_lt_mul_of_pos_left hLo win.radius_pos
      rw [mul_neg, mul_comm ρ, div_mul_cancel₀ _ win.radius_pos.ne'] at hMul
      have hHi : physicalTime t₀ ρ r < t₀ := by
        dsimp only [physicalTime]
        linarith only [mul_neg_of_pos_of_neg win.radius_pos hr.2]
      exact ⟨by dsimp only [physicalTime]; linarith only [hMul], hHi.trans_le (ht₀.2.trans hT.2)⟩
    have hRaw := hShapeWin F hT ht₀ hN win hrMem hPhysMem.1 hPhysMem.2 hM_log hε_one hAE
      (hSmallC6.trans (min_le_right _ _)) hSmallPoly
    obtain ⟨hbSharp, Bv, hBv0, hCv, hBv, H_force, frozen, Bf, hBf0, hCf, hBf, hFrozenTD, hHHB, hEq⟩ := hRaw
    have hExpC : Real.exp (-c_shape * M) ≤ Real.exp (-c * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc_shape_le) hM_nonneg)
    have hHWeak : HolderBound (Icc (-(centralHalfWidth K)) (centralHalfWidth K)) (α / 2)
        (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
        (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M))) H_force := by
      have hLe : D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c_shape * M)) ≤
          D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
        gcongr
      exact hHHB.weaken hLe hLe
    exact ⟨hbSharp, Bv, hBv0, hCv, hBv, H_force, frozen, Bf, hBf0, hCf, hBf, hFrozenTD, hHWeak, hEq⟩
  have hGood_slice : ∀ r, r ∈ goodDil →
      ∃ G_r : ℝ → ℝ, HolderBound univ (α / 2) H_evol H_evol G_r ∧
        ∀ y : ℝ, HasDerivAt (fun q => cutoffState (timeCutoff t₀ ρ) e M b q y) (Az r y + G_r y) r := by
    intro r hr
    have hrMem : r ∈ J := ⟨hr.1.1.le, hr.1.2.le⟩
    obtain ⟨hu9C', hu9B', v, hvC, hvB, hTD⟩ := hu9_rep r hrMem
    have hAφ_eq : Aφ r = v := funext fun x =>
      explicitDilatedAction_eq_rep h2K_pos hrMem (hParamsAll r hrMem).1 (hParamsAll r hrMem).2.1
        (dilation_pos e r) hTD x
    have hu9C : Continuous (fun x => spatialCutoff x * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * x)) :=
      (hu9_slice_eq r hrMem) ▸ hu9C'
    have hu9B : ∀ y, |spatialCutoff y * iteratedDeriv 9 (localizedRadius M (b r)) (scale r * y)| ≤
        8 * spatialCutoffJetBound * (1 + L_dil) ^ 2 * D₁₀ := fun y => by
      dsimp only [Hu9] at hu9B'
      simpa only [← congrFun (hu9_slice_eq r hrMem) y] using hu9B' y
    have hAφC : Continuous (Aφ r) := hAφ_eq ▸ hvC
    have hAφB : ∀ y, |Aφ r y| ≤ Hφ := fun y => by rw [hAφ_eq]; exact hvB y
    have hAφTD : Lp.toTemperedDistribution (realProfileLInf hAφC hAφB) =
        lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf hu9C hu9B)) := by
      have hSameL : Lp.toTemperedDistribution (realProfileLInf hAφC hAφB) =
          Lp.toTemperedDistribution (realProfileLInf hvC hvB) := by
        ext1 φ; simp only [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hAφC hAφB, realProfileLInf_ae hvC hvB] with x h1 h2
        rw [h1, h2, hAφ_eq]
      have hSameR : Lp.toTemperedDistribution (realProfileLInf hu9C hu9B) =
          Lp.toTemperedDistribution (realProfileLInf hu9C' hu9B') := by
        ext1 φ; simp only [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hu9C hu9B, realProfileLInf_ae hu9C' hu9B'] with x h1 h2
        rw [h1, h2, hu9_slice_eq r hrMem]
      rw [hSameL, hSameR, hTD]
    have hInterp9 :
        let b_r := b r
        let D9 := C_interp * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)
        (∀ x ∈ Icc (-(M / 2)) (M / 2), |iteratedDeriv 9 b_r x| ≤ D9) ∧
        (∀ x ∈ Icc (-(M / 2)) (M / 2), ∀ y ∈ Icc (-(M / 2)) (M / 2),
          |iteratedDeriv 9 b_r x - iteratedDeriv 9 b_r y| ≤ D9 * |x - y| ^ (α / 2)) := by
      have hI := hInterp_all F hB hT ht₀ hN win hM4 hrMem 9 (by decide) le_rfl
      simpa only [show ((9 : ℕ) - 4 : ℝ) / 6 = 5 / 6 by norm_num, neg_div] using hI
    have hBudget : ∀ {η ψ : ℝ} {φ v localComm remoteComm H_f : ℝ → ℝ},
        |η| ≤ K_cut → |ψ| ≤ K_cut →
        HolderBound univ (α / 2) (P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)))
          (P_cut * (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))) (fun x => φ x * v x) →
        HolderBound univ (α / 2) (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ))
          (C_loc * ε ^ (4 + α) * (1 + B) ^ (5 / 6 : ℝ)) localComm →
        HolderBound univ (α / 2) (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M))
          (D_budget * (1 + M) ^ p_exp * Real.exp (-c * M)) remoteComm →
        HolderBound univ (α / 2) (P_cut * (D_budget * (1 + M) ^ p_exp *
            (ε ^ (4 + α + 1) + Real.exp (-c * M))))
          (P_cut * (D_budget * (1 + M) ^ p_exp *
            (ε ^ (4 + α + 1) + Real.exp (-c * M)))) (fun x => φ x * H_f x) →
        HolderBound univ (α / 2) H_evol H_evol
          (cutoffForcing η ψ φ v (fun x => localComm x + remoteComm x) H_f) :=
      fun {η ψ φ v localComm remoteComm H_f} hη hψ hV hL hRm hH =>
        hBudget_all hε hε_budget hM_nonneg hB hη hψ win.width_lower win.width_upper hV hL hRm hH
    exact interior_cutoffState_forcing_slice hα hα₁ hK hB hT ht₀ win hr.1 hr.2 hM_log hc
      hc_sep_le hC_sep hC_loc_comm hC_interp rfl rfl rfl rfl hp_exp rfl hC6_eq
      (hForce9All r hr.1) hInterp9 hCommLoc_all hCommSep_all (hBv_all r hrMem) hBv0 hBudget
      hu9C hu9B hAφC hAφB hAφTD
  -- Define `F_tot` via convergent difference quotients on `goodDil`
  let D_diff (n : ℕ) (r y : ℝ) : ℝ :=
    ((n : ℝ) + 1) * (z_trunc (r + 1 / ((n : ℝ) + 1)) y - z_trunc r y)
  let lim_raw (r y : ℝ) : ℝ :=
    Filter.limUnder atTop (fun n : ℕ => if r ∈ goodDil then D_diff n r y else 0)
  let F_tot (r y : ℝ) : ℝ := if r ∈ goodDil then lim_raw r y - Az r y else 0
  have hDiff_meas (n : ℕ) : Measurable (fun p : ℝ × ℝ => if p.1 ∈ goodDil then D_diff n p.1 p.2 else 0) := by
    refine Measurable.ite (hGood_meas.preimage measurable_fst) ?_ measurable_const
    have hShift : Measurable (fun p : ℝ × ℝ => z_trunc (p.1 + 1 / ((n : ℝ) + 1)) p.2) :=
      hz_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
    exact measurable_const.mul (hShift.sub hz_meas)
  have hLim_conv : ∀ p : ℝ × ℝ,
      Tendsto (fun n : ℕ => if p.1 ∈ goodDil then D_diff n p.1 p.2 else 0) atTop
        (𝓝 (lim_raw p.1 p.2)) := by
    intro ⟨r, y⟩
    by_cases hr : r ∈ goodDil
    · obtain ⟨G_r, _, hDeriv⟩ := hGood_slice r hr
      have hNear : Ioo s₀ 0 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr.1
      have hDerivTrunc : HasDerivAt (fun q => z_trunc q y) (Az r y + G_r y) r := by
        refine (hDeriv y).congr_of_eventuallyEq (Filter.mem_of_superset hNear fun q hq => ?_)
        change (if q ∈ J then cutoffState (timeCutoff t₀ ρ) e M b q y else 0) =
          cutoffState (timeCutoff t₀ ρ) e M b q y
        split_ifs with h
        · rfl
        · exact absurd ⟨hq.1.le, hq.2.le⟩ h
      have hSlope : Tendsto (slope (fun q => z_trunc q y) r) (𝓝[≠] r) (𝓝 (Az r y + G_r y)) :=
        hasDerivAt_iff_tendsto_slope.mp hDerivTrunc
      have hSeqLim : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] r) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => by
          simp only [mem_compl_singleton_iff, ne_eq, add_eq_left]
          positivity⟩
        simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hD_lim : Tendsto (fun n : ℕ => D_diff n r y) atTop (𝓝 (Az r y + G_r y)) := by
        have hComp := hSlope.comp hSeqLim
        refine hComp.congr fun n => ?_
        dsimp only [Function.comp_apply, D_diff]
        rw [slope_def_field, add_sub_cancel_left, div_eq_inv_mul, one_div, inv_inv]
      have hEqIf : (fun n : ℕ => if r ∈ goodDil then D_diff n r y else 0) = fun n : ℕ => D_diff n r y := by
        funext n; simp only [hr, ↓reduceIte]
      simpa only [lim_raw, hEqIf, hD_lim.limUnder_eq] using hD_lim
    · have hZero : (fun n : ℕ => if r ∈ goodDil then D_diff n r y else 0) = fun _ => 0 := by
        funext n; simp only [hr, ↓reduceIte]
      have hLim : Tendsto (fun n : ℕ => if r ∈ goodDil then D_diff n r y else 0) atTop (𝓝 (0 : ℝ)) := by
        rw [hZero]; exact tendsto_const_nhds
      simpa only [lim_raw, hLim.limUnder_eq] using hLim
  have hLim_meas : Measurable (Function.uncurry lim_raw) :=
    measurable_of_tendsto_metrizable' atTop hDiff_meas (tendsto_pi_nhds.mpr hLim_conv)
  have hF_meas : Measurable (Function.uncurry F_tot) :=
    Measurable.ite (hGood_meas.preimage measurable_fst) (hLim_meas.sub hAz_meas) measurable_const
  have hF_HB : ∀ r : ℝ, HolderBound univ (α / 2) H_evol H_evol (F_tot r) := by
    intro r
    by_cases hr : r ∈ goodDil
    · obtain ⟨G_r, hG_HB, hDeriv⟩ := hGood_slice r hr
      have hNear : Ioo s₀ 0 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr.1
      have hEqG : ∀ y, F_tot r y = G_r y := fun y => by
        have hDerivTrunc : HasDerivAt (fun q => z_trunc q y) (Az r y + G_r y) r := by
          refine (hDeriv y).congr_of_eventuallyEq (Filter.mem_of_superset hNear fun q hq => ?_)
          change (if q ∈ J then cutoffState (timeCutoff t₀ ρ) e M b q y else 0) =
            cutoffState (timeCutoff t₀ ρ) e M b q y
          split_ifs with h
          · rfl
          · exact absurd ⟨hq.1.le, hq.2.le⟩ h
        have hSlope := (hasDerivAt_iff_tendsto_slope.mp hDerivTrunc).comp (show
            Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] r) from
          tendsto_nhdsWithin_iff.mpr ⟨by
            simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
            Eventually.of_forall fun n => by simp only [mem_compl_singleton_iff, ne_eq, add_eq_left]; positivity⟩)
        have hD_lim : Tendsto (fun n : ℕ => D_diff n r y) atTop
            (𝓝 (Az r y + G_r y)) := by
          refine hSlope.congr fun n => ?_
          dsimp only [Function.comp_apply, D_diff]
          rw [slope_def_field, add_sub_cancel_left, div_eq_inv_mul, one_div, inv_inv]
        dsimp only [F_tot, lim_raw]
        simp only [hr, ↓reduceIte, hD_lim.limUnder_eq]
        ring
      exact hG_HB.congr fun y _ => (hEqG y).symm
    · have hZero : F_tot r = fun _ => 0 := funext fun y => by dsimp only [F_tot]; simp only [hr, ↓reduceIte]
      rw [hZero]
      have hH_pos : 0 ≤ H_evol := by dsimp only [H_evol]; positivity
      exact ⟨hH_pos, hH_pos, fun _ _ => by rw [abs_zero]; exact hH_pos,
        fun _ _ _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg hH_pos (Real.rpow_nonneg (abs_nonneg _) _)⟩
  have hEq_ae : ∀ᵐ r ∂volume.restrict J, ∀ x,
      HasDerivAt (fun q => z_trunc q x) (Az r x + F_tot r x) r := by
    filter_upwards [hGood_ae] with r hr x
    obtain ⟨G_r, _, hDeriv⟩ := hGood_slice r hr
    have hNear : Ioo s₀ 0 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr.1
    have hDerivTrunc : HasDerivAt (fun q => z_trunc q x) (Az r x + G_r x) r := by
      refine (hDeriv x).congr_of_eventuallyEq (Filter.mem_of_superset hNear fun q hq => ?_)
      change (if q ∈ J then cutoffState (timeCutoff t₀ ρ) e M b q x else 0) =
        cutoffState (timeCutoff t₀ ρ) e M b q x
      split_ifs with h
      · rfl
      · exact absurd ⟨hq.1.le, hq.2.le⟩ h
    have hSlope := (hasDerivAt_iff_tendsto_slope.mp hDerivTrunc).comp (show
        Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] r) from
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
        Eventually.of_forall fun n => by simp only [mem_compl_singleton_iff, ne_eq, add_eq_left]; positivity⟩)
    have hD_lim : Tendsto (fun n : ℕ => D_diff n r x) atTop
        (𝓝 (Az r x + G_r x)) := by
      refine hSlope.congr fun n => ?_
      dsimp only [Function.comp_apply, D_diff]
      rw [slope_def_field, add_sub_cancel_left, div_eq_inv_mul, one_div, inv_inv]
    have hF_eq : F_tot r x = G_r x := by
      dsimp only [F_tot, lim_raw]; simp only [hr, ↓reduceIte, hD_lim.limUnder_eq]; ring
    rwa [hF_eq]
  -- Fderiv bound & `LipschitzOnWith`
  obtain ⟨C_fderiv, hCfd0, hFderiv_all⟩ :=
    windowNinthJet_fderiv_bound F hα hα₁ hA hK hB hT ht₀ hN win hM_log hAE hc hp_exp hD_forcing
      hC6_eq hForce9All hC_ord1 hOrd1_all
  have hEq_cut_ae : ∀ᵐ r ∂volume.restrict J, ∀ x,
      HasDerivAt (fun q => cutoffState (timeCutoff t₀ ρ) e M b q x) (Az r x + F_tot r x) r := by
    filter_upwards [hGood_ae, hEq_ae] with r hr hD x
    have hNear : Ioo s₀ 0 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr.1
    refine (hD x).congr_of_eventuallyEq (Filter.mem_of_superset hNear fun q hq => ?_)
    change cutoffState (timeCutoff t₀ ρ) e M b q x =
      if q ∈ J then cutoffState (timeCutoff t₀ ρ) e M b q x else 0
    split_ifs with h
    · rfl
    · exact absurd ⟨hq.1.le, hq.2.le⟩ h
  have hH_evol0 : 0 ≤ H_evol := by dsimp only [H_evol]; positivity
  have hFBound : ∀ r ∈ J, ∀ x, |F_tot r x| ≤ H_evol := fun r _ x =>
    (hF_HB r).abs_le x (mem_univ _)
  have hCutLip := lipschitzOnWith_cutoffState_Icc F hK₀ hT ht₀ win hM_log hCfd0 hFderiv_all
    hHφ_pos hH_evol0 hBv0 hAz_meas hF_meas hAz_bound hFBound hEq_cut_ae hBv_all
  let L_time_nn : ℝ≥0 := NNReal.mk (Hφ + H_evol) (add_nonneg hHφ_pos hH_evol0)
  have hZLip : ∀ x ∈ Icc (-2 : ℝ) 2,
      LipschitzOnWith L_time_nn (fun r => z_trunc r x) J := by
    intro x hx
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro r₁ hr₁ r₂ hr₂
    dsimp only [z_trunc]
    simp only [hr₁, hr₂, ↓reduceIte]
    exact (lipschitzOnWith_iff_norm_sub_le.mp (hCutLip x hx)) hr₁ hr₂
  have hSupport : ∀ r x, x ∉ Icc (-2 : ℝ) 2 → z_trunc r x = 0 := fun r x hx => by
    have hx2 : 2 ≤ |x| := le_of_lt (lt_of_not_ge fun h => hx (abs_le.mp h))
    dsimp only [z_trunc]
    by_cases hr : r ∈ J
    · simp only [hr, ↓reduceIte]
      change timeCutoff t₀ ρ r * spatialCutoff x * _ = 0
      rw [spatialCutoff_eq_zero hx2, mul_zero, zero_mul]
    · simp only [hr, ↓reduceIte]
  have hAction : ∀ r (hr : r ∈ J) (χ : 𝓢(ℝ, ℂ)),
      lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf (hZCont r hr) (hZBound r hr))) χ =
        ∫ x, (Az r x : ℂ) * χ x := by
    intro r hr χ
    obtain ⟨hu9C', hu9B', v, hvC, hvB, hTD⟩ := hu9_rep r hr
    have hAφ_eq : Aφ r = v := funext fun x =>
      explicitDilatedAction_eq_rep h2K_pos hr (hParamsAll r hr).1 (hParamsAll r hr).2.1
        (dilation_pos e r) hTD x
    have hZ_smul :
        Lp.toTemperedDistribution (realProfileLInf (hZCont r hr) (hZBound r hr)) =
          (timeCutoff t₀ ρ r : ℂ) • Lp.toTemperedDistribution (realProfileLInf hu9C' hu9B') := by
      ext1 ψ
      change (Lp.toTemperedDistribution (realProfileLInf (hZCont r hr) (hZBound r hr))) ψ =
        (timeCutoff t₀ ρ r : ℂ) * (Lp.toTemperedDistribution (realProfileLInf hu9C' hu9B')) ψ
      simp only [Lp.toTemperedDistribution_apply]
      have hAE : (fun x : ℝ => ψ x • (realProfileLInf (hZCont r hr) (hZBound r hr)) x) =ᵐ[volume]
          fun x : ℝ => (timeCutoff t₀ ρ r : ℂ) • (ψ x • (realProfileLInf hu9C' hu9B') x) := by
        filter_upwards [realProfileLInf_ae (hZCont r hr) (hZBound r hr),
          realProfileLInf_ae hu9C' hu9B'] with x h1 h2
        have hzEq : z_trunc r x = timeCutoff t₀ ρ r * u₉ r x := by
          dsimp only [z_trunc]
          simp only [hr, ↓reduceIte]
          rw [hu9_slice_eq r hr]
          change timeCutoff t₀ ρ r * spatialCutoff x * _ = timeCutoff t₀ ρ r * (spatialCutoff x * _)
          ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, hzEq]
        push_cast; ring
      rw [integral_congr_ae hAE, integral_smul, smul_eq_mul]
    have hLM_smul : (lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
        ((timeCutoff t₀ ρ r : ℂ) • Lp.toTemperedDistribution (realProfileLInf hu9C' hu9B'))) χ =
        (timeCutoff t₀ ρ r : ℂ) *
          (lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
            (Lp.toTemperedDistribution (realProfileLInf hu9C' hu9B'))) χ := by
      simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
      rfl
    rw [hZ_smul, hLM_smul, ← hTD, Lp.toTemperedDistribution_apply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [realProfileLInf_ae hvC hvB] with x hx
    rw [smul_eq_mul, hx, ← hAφ_eq]
    dsimp only [Az]
    push_cast; ring
  have hs₀_le : s₀ ≤ 0 := neg_nonpos.mpr (le_min (by norm_num) (div_nonneg win.time_nonneg win.radius_pos.le))
  have hs₀_len : 0 - s₀ ≤ 1 := by
    rw [zero_sub]; dsimp only [s₀]; rw [neg_neg]; exact min_le_left _ _
  have hBack := compactFrequency_identity_of_cutoffEquation (K := 2 * (K + 2))
    (lo := Real.exp (-(2 * (K + 2)))) (hi := L_dil) (s := s₀) (t := 0)
    (H := H_evol) (V := Bv_unif) (D := Hφ) (L := L_time_nn)
    h2K_pos (Real.exp_pos _) (Real.exp_pos _) hs₀_le hs₀_len hR_meas he_meas hScale_meas
    hParamsAll hz_meas hF_meas hAz_meas hH_evol0 hBv0 hZCont hZBound hFBound hAz_bound
    hSupport hZLip hEq_ae hAction
  refine ⟨F_tot, fun x => hF_meas.comp (measurable_id.prodMk measurable_const), hF_HB, fun φ hφ => ?_⟩
  have hEnd := hBack φ hφ
  have hz0 : ∀ x, z_trunc 0 x = cutoffState (timeCutoff t₀ ρ) e M b 0 x := fun x => by
    dsimp only [z_trunc]; simp only [show (0 : ℝ) ∈ J from ⟨hs₀_le, le_rfl⟩, ↓reduceIte]
  have hzs : ∀ x, z_trunc s₀ x = cutoffState (timeCutoff t₀ ρ) e M b s₀ x := fun x => by
    dsimp only [z_trunc]; simp only [show s₀ ∈ J from ⟨le_rfl, hs₀_le⟩, ↓reduceIte]
  simpa only [hz0, hzs] using hEnd

end

end DropFormation.Manuscript.S05.WindowCutoffEvolution

