import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S07.Lemma03DyadicCutoff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Hölder control of the high dyadic blocks

The proof is by cancellation of the inverse kernel against the Taylor
polynomial at the point of evaluation. The normalized convolution uses
the change of variables in the line integral, so the same Schwartz
kernel is used for every dyadic scale.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal ContDiff FourierTransform Topology

namespace DropFormation.Manuscript.S07.Lemma03DyadicHolder

open Lemma03DyadicCutoff

/-- A vanishing derivative of a Fourier symbol at the origin annihilates
the corresponding moment of the inverse kernel. -/
theorem inverseKernel_moment_eq_zero_of_iteratedDeriv_eq_zero
    (m : SchwartzMap ℝ ℂ) (n : ℕ)
    (hm : iteratedDeriv n (m : ℝ → ℂ) 0 = 0) :
    (∫ x : ℝ, x ^ n • (𝓕⁻ m) x) = 0 := by
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ m
  have hInt (j : ℕ) (_ : (j : ℕ∞) ≤ ⊤) :
      Integrable (fun x : ℝ => x ^ j • K x) := by
    refine (K.integrable_pow_mul volume j).mono
      ((continuous_id.pow j).smul K.continuous).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have hF : (𝓕 (K : ℝ → ℂ)) = (m : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun u : SchwartzMap ℝ ℂ => (u : ℝ → ℂ))
      (FourierTransform.fourier_fourierInv_eq m)
  have h := congrFun (Real.iteratedDeriv_fourier (N := ⊤) hInt (n := n) le_top) (0 : ℝ)
  rw [hF, hm, Real.fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
  let c : ℂ := -2 * Real.pi * Complex.I
  have hfactor (x : ℝ) :
      (-2 * (Real.pi : ℂ) * Complex.I * x) ^ n • K x =
        c ^ n • (x ^ n • K x) := by
    simp only [c, mul_pow, Complex.ofReal_pow, Complex.real_smul, smul_eq_mul, mul_assoc]
  simp only [hfactor, integral_smul] at h
  have hc : c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n hc)

/-- If a frequency symbol vanishes near zero, every polynomial moment of its
inverse Schwartz kernel vanishes. -/
theorem inverseKernel_moment_eq_zero_of_eventuallyEq_zero
    (m : SchwartzMap ℝ ℂ) (hm : (m : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] 0) (n : ℕ) :
    (∫ x : ℝ, x ^ n • (𝓕⁻ m) x) = 0 := by
  apply inverseKernel_moment_eq_zero_of_iteratedDeriv_eq_zero
  exact (hm.iteratedDeriv_eq n).trans iteratedDeriv_const_zero


/-- A global Hölder bound on the highest derivative gives a quantitative Taylor remainder.
The order-zero case is the defining Hölder bound. -/
theorem abs_sub_taylor_univ_le_of_holder (k : ℕ) {f : ℝ → ℝ} {α H : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hf : ContDiff ℝ k f)
    (hholder : ∀ x y, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α)
    (x₀ x : ℝ) :
    |f x - taylorWithinEval f k Set.univ x₀ x| ≤ H * |x - x₀| ^ ((k : ℝ) + α) := by
  induction k generalizing f x₀ x with
  | zero =>
    simpa only [iteratedDeriv_zero, taylor_within_zero_eval, Nat.cast_zero, zero_add]
      using hholder x x₀
  | succ k ih =>
    by_cases hx : x = x₀
    · subst x
      rw [taylorWithinEval_self, sub_self, abs_zero]
      positivity
    have hderiv : ContDiff ℝ k (deriv f) := by
      apply ContDiff.deriv'
      simpa only [Nat.cast_succ] using hf
    have hholder' (u v : ℝ) :
        |iteratedDeriv k (deriv f) u - iteratedDeriv k (deriv f) v| ≤ H * |u - v| ^ α := by
      simpa only [iteratedDeriv_succ'] using hholder u v
    let R : ℝ → ℝ := fun y => f y - taylorWithinEval f (k + 1) Set.univ x₀ y
    have hR (y : ℝ) :
        HasDerivAt R (deriv f y - taylorWithinEval (deriv f) k Set.univ x₀ y) y := by
      have hf' : Differentiable ℝ f := hf.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
      have hT : HasDerivAt (taylorWithinEval f (k + 1) Set.univ x₀)
          (taylorWithinEval (deriv f) k Set.univ x₀ y) y := by
        simpa only [derivWithin_univ] using
          (hasDerivAt_taylorWithinEval_succ (x₀ := x₀) (x := y) (s := Set.univ) f k)
      exact (hf' y).hasDerivAt.sub hT
    have hbound (y : ℝ) (hy : y ∈ uIcc x₀ x) :
        ‖deriv R y‖ ≤ H * |x - x₀| ^ ((k : ℝ) + α) := by
      rw [(hR y).deriv, Real.norm_eq_abs]
      exact (ih hderiv hholder' x₀ y).trans <|
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_left_of_mem_uIcc hy)
            (add_nonneg (Nat.cast_nonneg k) hα)) hH
    have hr := Convex.norm_image_sub_le_of_norm_deriv_le (f := R)
      (fun y _ => (hR y).differentiableAt) hbound (convex_uIcc x₀ x)
      left_mem_uIcc right_mem_uIcc
    have hx₀ : R x₀ = 0 := by simp [R]
    rw [hx₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hr
    calc
      |f x - taylorWithinEval f (k + 1) Set.univ x₀ x| ≤
          (H * |x - x₀| ^ ((k : ℝ) + α)) * |x - x₀| := hr
      _ = H * |x - x₀| ^ (((k + 1 : ℕ) : ℝ) + α) := by
        rw [show (((k + 1 : ℕ) : ℝ) + α) = ((k : ℝ) + α) + 1 by push_cast; ring,
          Real.rpow_add_one (abs_pos.mpr (sub_ne_zero.mpr hx)).ne', mul_assoc]

/-- The Taylor remainder estimate in the explicit polynomial form used for Fourier cancellation. -/
theorem abs_sub_taylor_sum_le_of_holder (k : ℕ) {f : ℝ → ℝ} {α H : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hf : ContDiff ℝ k f)
    (hholder : ∀ x y, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α)
    (x₀ x : ℝ) :
    |f x - ∑ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹ * (x - x₀) ^ j) * iteratedDeriv j f x₀| ≤
      H * |x - x₀| ^ ((k : ℝ) + α) := by
  simpa only [taylor_within_apply, iteratedDerivWithin_univ, smul_eq_mul] using
    abs_sub_taylor_univ_le_of_holder k hα hH hf hholder x₀ x


private theorem contDiff_highComplex : ContDiff ℝ ∞ (fun x : ℝ => (high x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_high

private theorem compactSupport_highComplex :
    HasCompactSupport (fun x : ℝ => (high x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-4) 4) isCompact_Icc
  intro x hx
  have habs : |x| < 4 := lt_of_not_ge (fun h => hx (by simp [high_eq_zero_of_ge h]))
  exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩

/-- The first high dyadic symbol as a Schwartz function. -/
noncomputable def highSymbol : SchwartzMap ℝ ℂ :=
  compactSupport_highComplex.toSchwartzMap contDiff_highComplex

@[simp] theorem highSymbol_apply (x : ℝ) : highSymbol x = (high x : ℂ) := rfl

/-- The common inverse kernel of the normalized high blocks. -/
noncomputable def highKernel : SchwartzMap ℝ ℂ :=
  𝓕⁻ highSymbol

/-- Every moment of the high inverse kernel vanishes. -/
theorem highKernel_moment_eq_zero (j : ℕ) :
    (∫ y : ℝ, y ^ j • highKernel y) = 0 := by
  apply inverseKernel_moment_eq_zero_of_eventuallyEq_zero highSymbol
  refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero] at hx
  simp [high_eq_zero_of_le hx.le]

theorem integral_highKernel : (∫ x : ℝ, highKernel x) = 0 := by
  simpa only [pow_zero, one_smul] using highKernel_moment_eq_zero 0

/-- A high block on the circle, written as a normalized line convolution. -/
noncomputable def highDyadicBlock {L : ℝ} (n : ℕ) (f : AddCircle L → ℝ)
    (x : AddCircle L) : ℂ :=
  ∫ y : ℝ, highKernel y * (f (x - ((y / (2 : ℝ) ^ n : ℝ) : AddCircle L)) : ℂ)

private theorem integrable_schwartz_norm_mul_abs_rpow (K : SchwartzMap ℝ ℂ)
    {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : s ≤ m) :
    Integrable (fun y : ℝ => ‖K y‖ * |y| ^ s) := by
  have hint : Integrable (fun y : ℝ => ‖K y‖ + ‖y‖ ^ m * ‖K y‖) :=
    K.integrable.norm.add (K.integrable_pow_mul volume m)
  refine hint.mono' (K.continuous.norm.mul
    (continuous_abs.rpow_const (fun _ => Or.inr hs))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  have hle : |y| ^ s ≤ 1 + ‖y‖ ^ m := by
    by_cases h : |y| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg y) h hs).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hm
      rw [Real.rpow_natCast, ← Real.norm_eq_abs] at hp
      exact hp.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ‖K y‖ * (1 + ‖y‖ ^ m) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by ring

/-- The finite moment used in the Hölder estimate on the high blocks. -/
noncomputable def highKernelMoment (s : ℝ) : ℝ :=
  ∫ y : ℝ, ‖highKernel y‖ * |y| ^ s

theorem highKernelMoment_nonneg (s : ℝ) : 0 ≤ highKernelMoment s :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem norm_holderProfile_eval_le {L α : ℝ} {k : ℕ}
    (f : HolderProfile L k α) (x : AddCircle L) : ‖f x‖ ≤ ‖f‖ := by
  have h := (lipschitzWith_holderProfile_eval (L := L) (k := k) (α := α) x).dist_le_mul f 0
  rw [NNReal.coe_one, one_mul, dist_zero_right] at h
  change dist (f x) 0 ≤ ‖f‖ at h
  rwa [dist_zero_right] at h

private theorem abs_circleJet_sub_le {L α : ℝ} {k : ℕ} (hα : 0 ≤ α)
    (f : HolderProfile L k α) (a b : ℝ) :
    |circleJet L k f.val a - circleJet L k f.val b| ≤ ‖f‖ * |a - b| ^ α := by
  classical
  by_cases heq : (a : AddCircle L) = (b : AddCircle L)
  · let J := profileOfPeriodic (circleJet L k f.val) (circleJet_periodic L k f.val)
    have hJ : circleJet L k f.val a = circleJet L k f.val b :=
      congrArg J heq
    rw [hJ, sub_self, abs_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  let d := dist (a : AddCircle L) (b : AddCircle L) ^ α
  have hd : 0 < d := Real.rpow_pos_of_pos (dist_pos.mpr heq) _
  have hbound : edist (circleJet L k f.val a - circleJet L k f.val b) 0 /
      ENNReal.ofReal d ≤ holderEDist L k α f.val 0 := by
    refine le_trans ?_ (le_add_self : holderIncrementEDist L k α f.val 0 ≤ _)
    unfold holderIncrementEDist
    refine le_iSup₂_of_le a b ?_
    rw [ite_eq_right heq]
    change _ ≤ edist (circleJet L k f.val a - circleJet L k f.val b)
      (circleJet L k 0 a - circleJet L k 0 b) / ENNReal.ofReal d
    simp only [circleJet_zero, sub_self]
    exact le_rfl
  rw [edist_dist, dist_zero_right, Real.norm_eq_abs, ← ENNReal.ofReal_div_of_pos hd] at hbound
  have hnorm : holderEDist L k α f.val 0 = ENNReal.ofReal ‖f‖ := by
    change holderEDist L k α f.val 0 = ENNReal.ofReal (holderEDist L k α f.val 0).toReal
    exact (ENNReal.ofReal_toReal f.property.2).symm
  rw [hnorm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hbound
  have hdist : dist (a : AddCircle L) (b : AddCircle L) ≤ |a - b| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  exact ((div_le_iff₀ hd).mp hbound).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hα) (norm_nonneg _)

private theorem integrable_highKernel_mul_taylor_term (c : ℝ) (j : ℕ) :
    Integrable (fun y : ℝ => highKernel y * ((c * y ^ j : ℝ) : ℂ)) := by
  have heq (y : ℝ) : highKernel y * ((c * y ^ j : ℝ) : ℂ) =
      c • (y ^ j • highKernel y) := by
    simp only [Complex.ofReal_mul, Complex.real_smul]
    ring
  simp_rw [heq]
  have h : Integrable (fun y : ℝ => y ^ j • highKernel y) := by
    refine (highKernel.integrable_pow_mul volume j).mono'
      ((continuous_id.pow j).smul highKernel.continuous).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by rw [norm_smul, norm_pow]
  exact h.smul c

private theorem integral_highKernel_mul_taylor_term (c : ℝ) (j : ℕ) :
    (∫ y : ℝ, highKernel y * ((c * y ^ j : ℝ) : ℂ)) = 0 := by
  have heq (y : ℝ) : highKernel y * ((c * y ^ j : ℝ) : ℂ) =
      c • (y ^ j • highKernel y) := by
    simp only [Complex.ofReal_mul, Complex.real_smul]
    ring
  simp_rw [heq]
  rw [integral_smul, highKernel_moment_eq_zero, smul_zero]

/-- The high dyadic block has size bounded by the exact Hölder norm times
the inverse dyadic scale to the power \(k+\alpha\). -/
theorem norm_highDyadicBlock_le_holder {L α : ℝ} {k : ℕ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : HolderProfile L k α) (n : ℕ) (x : AddCircle L) :
    ‖highDyadicBlock n f.val x‖ ≤
      ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α)) * highKernelMoment ((k : ℝ) + α) * ‖f‖ := by
  classical
  let N : ℝ := (2 : ℝ) ^ n
  let s : ℝ := (k : ℝ) + α
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) hα
  have hsm : s ≤ (k + 1 : ℕ) := by
    rw [Nat.cast_succ]
    dsimp [s]
    linarith
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let G : ℝ → ℝ := fun y => liftCircle L f.val (x₀ - y / N)
  let c (j : ℕ) : ℝ := (j.factorial : ℝ)⁻¹ * (-N⁻¹) ^ j * circleJet L j f.val x₀
  let P (y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), c j * y ^ j
  have hGco (y : ℝ) : G y = f ((x₀ : AddCircle L) - ((y / N : ℝ) : AddCircle L)) := by
    change f ((x₀ - y / N : ℝ) : AddCircle L) = _
    rw [QuotientAddGroup.mk_sub]
  have hG : Continuous G :=
    f.property.1.continuous.comp (continuous_const.sub (continuous_id.div_const N))
  have hprod : Integrable (fun y => highKernel y * (G y : ℂ)) := by
    apply (highKernel.integrable.norm.mul_const ‖f‖).mono'
    · exact (highKernel.continuous.mul (Complex.continuous_ofReal.comp hG)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, hGco]
        exact mul_le_mul_of_nonneg_left (norm_holderProfile_eval_le f _) (norm_nonneg _)
  have hsum (y : ℝ) : highKernel y * (P y : ℂ) =
      ∑ j ∈ Finset.range (k + 1), highKernel y * ((c j * y ^ j : ℝ) : ℂ) := by
    simp only [P, Complex.ofReal_sum, Finset.mul_sum]
  have hP : Integrable (fun y => highKernel y * (P y : ℂ)) := by
    simp_rw [hsum]
    exact integrable_finsetSum _ (fun j _ => integrable_highKernel_mul_taylor_term (c j) j)
  have hzero : (∫ y : ℝ, highKernel y * (P y : ℂ)) = 0 := by
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun j _ => integrable_highKernel_mul_taylor_term (c j) j)]
    simp only [integral_highKernel_mul_taylor_term, Finset.sum_const_zero]
  have hcancel : (∫ y : ℝ, highKernel y * (G y - P y : ℝ)) =
      highDyadicBlock n f.val (x₀ : AddCircle L) := by
    simp_rw [Complex.ofReal_sub, mul_sub]
    rw [integral_sub hprod hP, hzero, sub_zero]
    simp only [highDyadicBlock, hGco, N]
  have hT (y : ℝ) :
      |G y - P y| ≤ ‖f‖ * |y / N| ^ s := by
    have harg : x₀ - y / N - x₀ = - (y / N) := by ring
    have hterm (j : ℕ) :
        ((j.factorial : ℝ)⁻¹ * (x₀ - y / N - x₀) ^ j) *
          iteratedDeriv j (liftCircle L f.val) x₀ = c j * y ^ j := by
      rw [harg, div_eq_mul_inv, ← mul_neg, mul_pow]
      dsimp [c, circleJet]
      ring
    have h := abs_sub_taylor_sum_le_of_holder k hα (norm_nonneg f) f.property.1
      (abs_circleJet_sub_le hα f) x₀ (x₀ - y / N)
    simp_rw [hterm] at h
    rw [harg, abs_neg] at h
    exact h
  let C : ℝ := N ^ (-s) * ‖f‖
  have hmoment : Integrable (fun y : ℝ => ‖highKernel y‖ * |y| ^ s) :=
    integrable_schwartz_norm_mul_abs_rpow highKernel hs hsm
  rw [← hcancel]
  calc
    _ ≤ ∫ y : ℝ, C * (‖highKernel y‖ * |y| ^ s) :=
      norm_integral_le_of_norm_le (hmoment.const_mul C) (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hscale : |y / N| ^ s = |y| ^ s * N ^ (-s) := by
          rw [abs_div, abs_of_pos hN, Real.div_rpow (abs_nonneg _) hN.le,
            Real.rpow_neg hN.le, div_eq_mul_inv]
        calc
          _ ≤ ‖highKernel y‖ * (‖f‖ * |y / N| ^ s) :=
            mul_le_mul_of_nonneg_left (hT y) (norm_nonneg _)
          _ = _ := by rw [hscale]; dsimp [C]; ring)
    _ = _ := by rw [integral_const_mul]; dsimp [C, N, s, highKernelMoment]; ring

private theorem integrable_highDyadicBlock {L α : ℝ} {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) (x : AddCircle L) :
    Integrable (fun y : ℝ =>
      highKernel y * (f (x - ((y / (2 : ℝ) ^ n : ℝ) : AddCircle L)) : ℂ)) := by
  have hcont : Continuous (fun z => f z) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr f.property.1.continuous
  have htrans : Continuous (fun y : ℝ => x - ((y / (2 : ℝ) ^ n : ℝ) : AddCircle L)) :=
    continuous_const.sub ((AddCircle.continuous_mk' L).comp (continuous_id.div_const _))
  refine (highKernel.integrable.norm.mul_const ‖f‖).mono'
    (highKernel.continuous.mul (Complex.continuous_ofReal.comp (hcont.comp htrans))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_holderProfile_eval_le f _) (norm_nonneg _)

theorem highDyadicBlock_sub {L α : ℝ} {k : ℕ}
    (f g : HolderProfile L k α) (n : ℕ) (x : AddCircle L) :
    highDyadicBlock n (f - g).val x = highDyadicBlock n f.val x - highDyadicBlock n g.val x := by
  have hsub : (f - g).val = f.val - g.val := rfl
  simp_rw [hsub, highDyadicBlock, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub (integrable_highDyadicBlock f n x) (integrable_highDyadicBlock g n x)

/-- Multiplying by the dyadic scale to the power \(k+\alpha\) yields a
bound independent of the block and evaluation point. -/
theorem scaled_norm_highDyadicBlock_le_holder {L α : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (f : HolderProfile L k α) (n : ℕ) (x : AddCircle L) :
    ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖highDyadicBlock n f.val x‖ ≤
      highKernelMoment ((k : ℝ) + α) * ‖f‖ := by
  let N : ℝ := (2 : ℝ) ^ n
  let s : ℝ := (k : ℝ) + α
  have hN : 0 < N := by dsimp [N]; positivity
  calc
    _ ≤ N ^ s * (N ^ (-s) * highKernelMoment s * ‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_highDyadicBlock_le_holder hα hα₁ f n x)
        (Real.rpow_nonneg hN.le _)
    _ = (N ^ s * N ^ (-s)) * (highKernelMoment s * ‖f‖) := by ring
    _ = _ := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem fourierCoeff_sub_translate {L : ℝ} [Fact (0 < L)]
    (g : AddCircle L → ℂ) (d : AddCircle L) (m : ℤ) :
    fourierCoeff (fun x => g (x - d)) m = fourier (-m) d * fourierCoeff g m := by
  let G := fun x : AddCircle L => fourier (-m) x * g x
  have hadd (x y : AddCircle L) : fourier (-m) (x + y) =
      fourier (-m) x * fourier (-m) y := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have harg (x : AddCircle L) : fourier (-m) x * g (x - d) =
      fourier (-m) d * G (x - d) := by
    have hx : fourier (-m) x = fourier (-m) (x - d) * fourier (-m) d := by
      rw [← hadd, sub_add_cancel]
    change fourier (-m) x * g (x - d) =
      fourier (-m) d * (fourier (-m) (x - d) * g (x - d))
    rw [hx]
    ring
  simp only [fourierCoeff, smul_eq_mul, harg]
  change (∫ x : AddCircle L, fourier (-m) d * G (x - d) ∂AddCircle.haarAddCircle) =
    fourier (-m) d * ∫ x : AddCircle L, G x ∂AddCircle.haarAddCircle
  simp_rw [sub_eq_add_neg, integral_const_mul, integral_add_right_eq_self G (-d)]

/-- The normalized line convolution has the exact periodic block multiplier
at the physical Fourier frequency. -/
theorem fourierCoeff_highDyadicBlock {L α : ℝ} [Fact (0 < L)] {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) (m : ℤ) :
    fourierCoeff (highDyadicBlock n f.val) m =
      (block (n + 1) ((m : ℝ) / L) : ℂ) *
        fourierCoeff (fun x : AddCircle L => (f x : ℂ)) m := by
  let N : ℝ := (2 : ℝ) ^ n
  let μ : Measure (AddCircle L) := AddCircle.haarAddCircle
  let d : ℝ → AddCircle L := fun y => ((y / N : ℝ) : AddCircle L)
  let g : AddCircle L → ℂ := fun x => f x
  let F (x : AddCircle L) (y : ℝ) :=
    fourier (-m) x * (highKernel y * g (x - d y))
  have hd : Continuous d := (AddCircle.continuous_mk' L).comp (continuous_id.div_const N)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (isQuotientMap_quotient_mk'.continuous_iff.mpr f.property.1.continuous :
      Continuous (fun x : AddCircle L => f x))
  have hFc : Continuous (Function.uncurry F) :=
    ((fourier (-m)).continuous.comp continuous_fst).mul
      ((highKernel.continuous.comp continuous_snd).mul
        (hg.comp (continuous_fst.sub (hd.comp continuous_snd))))
  have hb : Integrable (fun _ : AddCircle L => ‖f‖) μ := integrable_const _
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hb.mul_prod highKernel.integrable.norm).mono' hFc.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rcases p with ⟨x, y⟩
    have hm : ‖fourier (-m) x‖ = 1 := by simp only [fourier_apply, Circle.norm_coe]
    change ‖fourier (-m) x * (highKernel y * g (x - d y))‖ ≤ ‖f‖ * ‖highKernel y‖
    rw [norm_mul, hm, one_mul, norm_mul, mul_comm ‖f‖]
    have hbound : ‖g (x - d y)‖ ≤ ‖f‖ := by
      simpa only [g, Complex.norm_real] using (norm_holderProfile_eval_le f (x - d y))
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hinner (y : ℝ) : (∫ x : AddCircle L, F x y ∂μ) =
      (fourier (-m) (d y) * highKernel y) * fourierCoeff g m := by
    calc
      _ = highKernel y * (∫ x : AddCircle L,
          fourier (-m) x * g (x - d y) ∂μ) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp [F]; ring
      _ = _ := by
        change highKernel y * fourierCoeff (fun x => g (x - d y)) m = _
        rw [fourierCoeff_sub_translate]
        ring
  have hphase (y : ℝ) :
      fourier (-m) (d y) =
        Complex.exp ((-2 * Real.pi * y * ((m : ℝ) / L / N) : ℝ) * Complex.I) := by
    rw [show d y = ((y / N : ℝ) : AddCircle L) from rfl, fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hK : (∫ y : ℝ, fourier (-m) (d y) * highKernel y) =
      (block (n + 1) ((m : ℝ) / L) : ℂ) := by
    calc
      _ = (𝓕 highKernel) ((m : ℝ) / L / N) := by
        simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
          hphase, smul_eq_mul]
      _ = _ := by
        rw [highKernel, FourierTransform.fourier_fourierInv_eq, highSymbol_apply,
          block_succ_eq_high]
  calc
    _ = ∫ x : AddCircle L, (∫ y : ℝ, F x y) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        exact (integral_const_mul (fourier (-m) x) (fun y : ℝ => highKernel y * g (x - d y))).symm
    _ = ∫ y : ℝ, ∫ x : AddCircle L, F x y ∂μ := integral_integral_swap hF
    _ = _ := by
      simp_rw [hinner]
      rw [integral_mul_const, hK]

/-- The high block is continuous in its circle argument. -/
theorem continuous_highDyadicBlock {L α : ℝ} {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) : Continuous (highDyadicBlock n f.val) := by
  let d : ℝ → AddCircle L := fun y => ((y / (2 : ℝ) ^ n : ℝ) : AddCircle L)
  let G (x : AddCircle L) (y : ℝ) := highKernel y * (f (x - d y) : ℂ)
  have hcont : Continuous (fun z => f z) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr f.property.1.continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun z => ∫ y : ℝ, G z y) (𝓝 x) (𝓝 (∫ y : ℝ, G x y))
  apply tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => ‖highKernel y‖ * ‖f‖)
  · exact Eventually.of_forall fun z => (integrable_highDyadicBlock f n z).1
  · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
      dsimp [G]
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (norm_holderProfile_eval_le f _) (norm_nonneg _)
  · exact highKernel.integrable.norm.mul_const ‖f‖
  · exact Eventually.of_forall fun y => by
      have hz : Continuous (fun z => G z y) := continuous_const.mul
        (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.sub continuous_const)))
      exact hz.continuousAt

/-- The normalized high block is a finite trigonometric sum. -/
theorem exists_highDyadicBlock_eq_sum {L α : ℝ} [Fact (0 < L)] {k : ℕ}
    (f : HolderProfile L k α) (n : ℕ) :
    ∃ S : Finset ℤ, ∀ x : AddCircle L, highDyadicBlock n f.val x =
      ∑ m ∈ S, ((block (n + 1) ((m : ℝ) / L) : ℂ) *
        fourierCoeff (fun z : AddCircle L => (f z : ℂ)) m) • fourier m x := by
  classical
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := Fact.out
  obtain ⟨B, hB⟩ := exists_nat_ge (4 * L * N)
  let S := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let b : C(AddCircle L, ℂ) := ⟨highDyadicBlock n f.val, continuous_highDyadicBlock f n⟩
  have hz (m : ℤ) (hm : m ∉ S) : fourierCoeff b m = 0 := by
    have hBm : (B : ℝ) ≤ |(m : ℝ)| := by
      have hm' : ¬ (-(B : ℤ) ≤ m ∧ m ≤ (B : ℤ)) := by simpa [S] using hm
      have h : m < -(B : ℤ) ∨ (B : ℤ) < m := by omega
      rcases h with h | h
      · have h' : (m : ℝ) < -(B : ℝ) := by exact_mod_cast h
        exact (neg_le_abs (m : ℝ)).trans' (by linarith)
      · have h' : (B : ℝ) < (m : ℝ) := by exact_mod_cast h
        exact h'.le.trans (le_abs_self _)
    have hfreq : 4 ≤ |(m : ℝ) / L / N| := by
      rw [abs_div, abs_div, abs_of_pos hL, abs_of_pos hN,
        le_div_iff₀ hN, le_div_iff₀ hL]
      calc
        4 * N * L = 4 * L * N := by ring
        _ ≤ _ := hB.trans hBm
    change fourierCoeff (highDyadicBlock n f.val) m = _
    rw [fourierCoeff_highDyadicBlock, block_succ_eq_high, high_eq_zero_of_ge hfreq,
      Complex.ofReal_zero, zero_mul]
  have hsum : Summable (fourierCoeff b) := by
    apply summable_of_ne_finset_zero (s := S)
    exact hz
  refine ⟨S, fun x => ?_⟩
  have h := (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq
  change (∑' m, fourierCoeff b m • fourier m x) = highDyadicBlock n f.val x at h
  rw [tsum_eq_sum (s := S) (fun m hm => by rw [hz m hm, zero_smul])] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro m _
  change fourierCoeff (highDyadicBlock n f.val) m • fourier m x = _
  rw [fourierCoeff_highDyadicBlock]

private theorem contDiff_lowComplex : ContDiff ℝ ∞ (fun x : ℝ => (low x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_low

private theorem compactSupport_lowComplex :
    HasCompactSupport (fun x : ℝ => (low x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-2) 2) isCompact_Icc
  intro x hx
  have habs : |x| < 2 := lt_of_not_ge (fun h => hx (by simp [low_eq_zero h]))
  exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩

/-- The low dyadic symbol as a Schwartz function. -/
noncomputable def lowSymbol : SchwartzMap ℝ ℂ :=
  compactSupport_lowComplex.toSchwartzMap contDiff_lowComplex

@[simp] theorem lowSymbol_apply (x : ℝ) : lowSymbol x = (low x : ℂ) := rfl

/-- The physical low dyadic block. -/
noncomputable def lowDyadicBlock {L : ℝ} (f : AddCircle L → ℝ) (x : AddCircle L) : ℂ :=
  ∫ y : ℝ, (𝓕⁻ lowSymbol) y * (f (x - (y : AddCircle L)) : ℂ)

/-- The low dyadic block requires only the uniform norm of the profile. -/
theorem norm_lowDyadicBlock_le_holder {L α : ℝ} {k : ℕ}
    (f : HolderProfile L k α) (x : AddCircle L) :
    ‖lowDyadicBlock f.val x‖ ≤ (∫ y : ℝ, ‖(𝓕⁻ lowSymbol) y‖) * ‖f‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le ((𝓕⁻ lowSymbol).integrable.norm.mul_const ‖f‖)
    (Eventually.of_forall fun y => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (norm_holderProfile_eval_le f _) (norm_nonneg _))

/-- The low and high blocks with the manuscript's index starting at zero. -/
noncomputable def dyadicBlock {L : ℝ} (n : ℕ) (f : AddCircle L → ℝ) :
    AddCircle L → ℂ :=
  match n with
  | 0 => lowDyadicBlock f
  | j + 1 => highDyadicBlock j f

/-- Every scaled block is bounded by the classical Hölder norm with a
constant independent of the period and frequency index. -/
theorem exists_scaled_norm_dyadicBlock_le_holder (k : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C > 0, ∀ (L : ℝ) (f : HolderProfile L k α) (n : ℕ) (x : AddCircle L),
      ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖dyadicBlock n f.val x‖ ≤ C * ‖f‖ := by
  let s : ℝ := (k : ℝ) + α
  let C₀ : ℝ := ∫ y : ℝ, ‖(𝓕⁻ lowSymbol) y‖
  let C₁ : ℝ := (2 : ℝ) ^ s * highKernelMoment s
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hC₁ : 0 ≤ C₁ :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (highKernelMoment_nonneg s)
  refine ⟨1 + C₀ + C₁, by positivity, ?_⟩
  intro L f n x
  cases n with
  | zero =>
    simp only [pow_zero, Real.one_rpow, one_mul, dyadicBlock]
    exact (norm_lowDyadicBlock_le_holder f x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  | succ n =>
    simp only [dyadicBlock, pow_succ]
    have hN : 0 ≤ (2 : ℝ) ^ n := by positivity
    rw [Real.mul_rpow hN (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = (2 : ℝ) ^ s * (((2 : ℝ) ^ n) ^ s * ‖highDyadicBlock n f.val x‖) := by
        dsimp [s]
        ring
      _ ≤ (2 : ℝ) ^ s * (highKernelMoment s * ‖f‖) :=
        mul_le_mul_of_nonneg_left (scaled_norm_highDyadicBlock_le_holder hα hα₁ f n x)
          (Real.rpow_nonneg (by norm_num) _)
      _ = C₁ * ‖f‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end DropFormation.Manuscript.S07.Lemma03DyadicHolder
