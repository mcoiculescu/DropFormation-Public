import DropFormation.Manuscript.AppD.Lemma01FourierScaling
import DropFormation.Manuscript.S07.Lemma03DyadicCutoff
import DropFormation.Manuscript.S07.Lemma03FrozenMode
import DropFormation.Manuscript.S07.Lemma03PeriodizedKernel
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# The rescaled heat kernel on high annuli in Lemma 7.3

The two components of the cutoff are separated from zero, where the
absolute value in the Fourier symbol can fail to be differentiable.
The symbol and its first derivative both decay exponentially in the
product of the time and the frequency scale.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03FrozenKernel

open Lemma03DyadicCutoff

private noncomputable def positiveDamped (c x : ℝ) : ℝ :=
  positiveCutoff x * Real.exp (-c * x)

private theorem contDiff_positiveDamped (c : ℝ) : ContDiff ℝ ∞ (positiveDamped c) := by
  unfold positiveDamped
  exact contDiff_positiveCutoff.mul (contDiff_const.mul contDiff_id).exp

private theorem support_positiveCutoff : tsupport positiveCutoff ⊆ Icc (1 / 2) 5 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (positiveCutoff_eq_zero_of_le h.le)),
    le_of_not_gt (fun h => hx (positiveCutoff_eq_zero_of_ge h.le))⟩

private theorem positiveDamped_eq_zero (c : ℝ) {x : ℝ} (hx : x ∉ Icc (1 / 2) 5) :
    positiveDamped c x = 0 := by
  have hz : positiveCutoff x = 0 := by
    by_contra hn
    exact hx (support_positiveCutoff (subset_closure hn))
  simp [positiveDamped, hz]

private theorem deriv_positiveDamped (c x : ℝ) :
    deriv (positiveDamped c) x =
      deriv positiveCutoff x * Real.exp (-c * x) +
        positiveCutoff x * (-c * Real.exp (-c * x)) := by
  have hc : HasDerivAt (fun y : ℝ => -c * y) (-c) x := by
    simpa using (hasDerivAt_id x).const_mul (-c)
  have he : HasDerivAt (fun y : ℝ => Real.exp (-c * y))
      (-c * Real.exp (-c * x)) x := by
    simpa [mul_comm] using hc.exp
  exact (((contDiff_positiveCutoff.differentiable (by simp)).differentiableAt.hasDerivAt).mul he).deriv

private noncomputable def cutoffSchwartz : SchwartzMap ℝ ℝ :=
  hasCompactSupport_positiveCutoff.toSchwartzMap contDiff_positiveCutoff

private noncomputable def cutoffBound : ℝ :=
  1 + SchwartzMap.seminorm ℝ 0 0 cutoffSchwartz +
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ cutoffSchwartz)

private theorem cutoffBound_pos : 0 < cutoffBound := by
  unfold cutoffBound
  positivity

private theorem norm_positiveCutoff_le (x : ℝ) : ‖positiveCutoff x‖ ≤ cutoffBound := by
  have h : ‖positiveCutoff x‖ ≤ SchwartzMap.seminorm ℝ 0 0 cutoffSchwartz :=
    SchwartzMap.norm_le_seminorm ℝ cutoffSchwartz x
  unfold cutoffBound
  linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 0)
    (SchwartzMap.derivCLM ℝ ℝ cutoffSchwartz)]

private theorem norm_deriv_positiveCutoff_le (x : ℝ) : ‖deriv positiveCutoff x‖ ≤ cutoffBound := by
  have h : ‖deriv positiveCutoff x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ cutoffSchwartz) := by
    change ‖deriv (⇑cutoffSchwartz) x‖ ≤ _
    simpa only [SchwartzMap.derivCLM_apply] using
      SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ cutoffSchwartz) x
  unfold cutoffBound
  linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 0) cutoffSchwartz]

private theorem exp_damped_le {c x : ℝ} (hc : 0 ≤ c) (hx : 1 / 2 ≤ x) :
    Real.exp (-c * x) ≤ Real.exp (-(c / 4)) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hx)]

private theorem mul_exp_damped_le {c x : ℝ} (hc : 0 ≤ c) (hx : 1 / 2 ≤ x) :
    c * Real.exp (-c * x) ≤ 4 * Real.exp (-(c / 4)) := by
  have hcx : -c * x ≤ -(c / 2) := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hx)]
  have hce : c ≤ 4 * Real.exp (c / 4) := by linarith [Real.add_one_le_exp (c / 4)]
  calc
    _ ≤ c * Real.exp (-(c / 2)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcx) hc
    _ ≤ (4 * Real.exp (c / 4)) * Real.exp (-(c / 2)) :=
      mul_le_mul_of_nonneg_right hce (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem norm_positiveDamped_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ‖positiveDamped c x‖ ≤ cutoffBound * Real.exp (-(c / 4)) := by
  by_cases hx : x ∈ Icc (1 / 2) 5
  · rw [positiveDamped, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (norm_positiveCutoff_le x) (exp_damped_le hc hx.1) (Real.exp_nonneg _)
      cutoffBound_pos.le
  · rw [positiveDamped_eq_zero c hx, norm_zero]
    exact mul_nonneg cutoffBound_pos.le (Real.exp_nonneg _)

private theorem norm_deriv_positiveDamped_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ‖deriv (positiveDamped c) x‖ ≤ 5 * cutoffBound * Real.exp (-(c / 4)) := by
  by_cases hx : x ∈ Icc (1 / 2) 5
  · rw [deriv_positiveDamped]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Real.norm_of_nonneg hc, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ cutoffBound * Real.exp (-(c / 4)) + cutoffBound * (4 * Real.exp (-(c / 4))) :=
        add_le_add
          (mul_le_mul (norm_deriv_positiveCutoff_le x) (exp_damped_le hc hx.1)
            (Real.exp_nonneg _) cutoffBound_pos.le)
          (mul_le_mul (norm_positiveCutoff_le x) (mul_exp_damped_le hc hx.1)
            (mul_nonneg hc (Real.exp_nonneg _)) cutoffBound_pos.le)
      _ = _ := by ring
  · have hs : tsupport (positiveDamped c) ⊆ Icc (1 / 2) 5 := by
      apply closure_minimal _ isClosed_Icc
      intro y hy
      by_contra hn
      exact hy (positiveDamped_eq_zero c hn)
    rw [deriv_of_notMem_tsupport (fun ht => hx (hs ht)), norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) cutoffBound_pos.le) (Real.exp_nonneg _)

private noncomputable def annularFactor (c x : ℝ) : ℂ :=
  ((positiveDamped c x + positiveDamped c (-x) : ℝ) : ℂ)

private theorem contDiff_annularFactor (c : ℝ) : ContDiff ℝ ∞ (annularFactor c) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_positiveDamped c).add
    ((contDiff_positiveDamped c).comp contDiff_id.neg))

private theorem annularFactor_eq_zero (c : ℝ) {x : ℝ} (hx : x ∉ Icc (-5) 5) :
    annularFactor c x = 0 := by
  have hp : x ∉ Icc (1 / 2) 5 := fun h => hx ⟨by linarith [h.1], h.2⟩
  have hn : -x ∉ Icc (1 / 2) 5 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
  simp [annularFactor, positiveDamped_eq_zero c hp, positiveDamped_eq_zero c hn]

private theorem tsupport_annularFactor (c : ℝ) : tsupport (annularFactor c) ⊆ Icc (-5) 5 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  exact hx (annularFactor_eq_zero c h)

private theorem hasCompactSupport_annularFactor (c : ℝ) : HasCompactSupport (annularFactor c) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_annularFactor c)

/-- The rescaled frequency symbol for the damped propagator on a high annulus. -/
noncomputable def annularSymbol (c : ℝ) : SchwartzMap ℝ ℂ :=
  (hasCompactSupport_annularFactor c).toSchwartzMap
    (contDiff_annularFactor c)

theorem annularSymbol_apply (c x : ℝ) :
    annularSymbol c x = ((enlarged x * Real.exp (-c * |x|) : ℝ) : ℂ) := by
  change annularFactor c x = _
  by_cases hx : 0 ≤ x
  · have h := positiveCutoff_eq_zero_of_le (show -x ≤ 1 / 2 by linarith)
    simp [annularFactor, positiveDamped, enlarged, abs_of_nonneg hx, h]
  · have h := positiveCutoff_eq_zero_of_le (show x ≤ 1 / 2 by linarith)
    simp [annularFactor, positiveDamped, enlarged, abs_of_nonpos (le_of_not_ge hx), h]

private theorem deriv_annularFactor (c x : ℝ) :
    deriv (annularFactor c) x =
      ((deriv (positiveDamped c) x - deriv (positiveDamped c) (-x) : ℝ) : ℂ) := by
  have h (y : ℝ) : HasDerivAt (positiveDamped c) (deriv (positiveDamped c) y) y :=
    ((contDiff_positiveDamped c).differentiable (by simp)).differentiableAt.hasDerivAt
  have hn : HasDerivAt (fun y : ℝ => positiveDamped c (-y)) (-deriv (positiveDamped c) (-x)) x := by
    have h' : HasDerivAt (positiveDamped c) (deriv (positiveDamped c) (-x)) (0 - x) := by
      simpa only [zero_sub] using h (-x)
    simpa only [zero_sub] using HasDerivAt.comp_const_sub 0 x h'
  change deriv (fun y : ℝ => ((positiveDamped c y + positiveDamped c (-y) : ℝ) : ℂ)) x = _
  simpa only [Pi.add_apply, sub_eq_add_neg] using ((h x).add hn).ofReal_comp.deriv

private theorem norm_annularSymbol_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ‖annularSymbol c x‖ ≤ 10 * cutoffBound * Real.exp (-(c / 4)) := by
  change ‖annularFactor c x‖ ≤ _
  rw [annularFactor, Complex.norm_real]
  refine (norm_add_le _ _).trans ((add_le_add (norm_positiveDamped_le hc x)
    (norm_positiveDamped_le hc (-x))).trans ?_)
  nlinarith [mul_nonneg cutoffBound_pos.le (Real.exp_nonneg (-(c / 4)))]

private theorem norm_deriv_annularSymbol_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ‖(SchwartzMap.derivCLM ℂ ℂ (annularSymbol c)) x‖ ≤
      10 * cutoffBound * Real.exp (-(c / 4)) := by
  rw [SchwartzMap.derivCLM_apply]
  change ‖deriv (annularFactor c) x‖ ≤ _
  rw [deriv_annularFactor, Complex.norm_real]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_deriv_positiveDamped_le hc x)
    (norm_deriv_positiveDamped_le hc (-x))).trans_eq ?_)
  ring

private theorem norm_toLp_two_le {f : SchwartzMap ℝ ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hzero : ∀ x ∉ Icc (-5 : ℝ) 5, f x = 0) (hbound : ∀ x, ‖f x‖ ≤ M) :
    ‖f.toLp 2‖ ≤ Real.sqrt 10 * M := by
  have hi : Integrable (fun x : ℝ => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (f.memLp 2).aestronglyMeasurable).mp (f.memLp 2)
  have hrestrict : (∫ x : ℝ, ‖f x‖ ^ 2) = ∫ x in Icc (-5 : ℝ) 5, ‖f x‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero x hx]).symm
  have hL2 : (∫ x : ℝ, ‖f x‖ ^ 2) ≤ 10 * M ^ 2 := by
    rw [hrestrict]
    calc
      _ ≤ ∫ _ in Icc (-5 : ℝ) 5, M ^ 2 :=
        setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp [Real.volume_Icc]))
          measurableSet_Icc (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-5 : ℝ) ≤ 5), smul_eq_mul]
        norm_num
  have hnorm : ‖f.toLp 2‖ = Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.rpow_natCast, one_div] using
      (SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by simp))
  rw [hnorm, ← Real.sqrt_sq hM, ← Real.sqrt_mul (by norm_num : 0 ≤ (10 : ℝ))]
  exact Real.sqrt_le_sqrt hL2

/-- The inverse kernel of the rescaled damped annulus has an exponential bound on the line. -/
theorem inverse_annular_L1_decay :
    ∃ C > 0, ∀ c : ℝ, 0 ≤ c →
      (∫ x : ℝ, ‖(𝓕⁻ (annularSymbol c)) x‖) ≤ C * Real.exp (-(c / 4)) := by
  have hB := cutoffBound_pos
  refine ⟨Real.sqrt Real.pi * (2 * Real.sqrt 10 * (10 * cutoffBound)), by positivity, ?_⟩
  intro c hc
  let U := Real.sqrt 10 * (10 * cutoffBound * Real.exp (-(c / 4)))
  have hM : 0 ≤ 10 * cutoffBound * Real.exp (-(c / 4)) := by positivity
  have hU : 0 ≤ U := by positivity
  have h₀ : ‖(annularSymbol c).toLp 2‖ ≤ U :=
    norm_toLp_two_le hM (fun x hx => annularFactor_eq_zero c hx) (norm_annularSymbol_le hc)
  have h₁ : ‖(SchwartzMap.derivCLM ℂ ℂ (annularSymbol c)).toLp 2‖ ≤ U := by
    refine norm_toLp_two_le hM (fun x hx => ?_) (norm_deriv_annularSymbol_le hc)
    rw [SchwartzMap.derivCLM_apply]
    exact deriv_of_notMem_tsupport (fun ht => hx (tsupport_annularFactor c ht))
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h₁' : ‖(SchwartzMap.derivCLM ℂ ℂ (annularSymbol c)).toLp 2‖ / (2 * Real.pi) ≤ U :=
    (div_le_self (norm_nonneg _) hπ).trans h₁
  have hsq : ‖(annularSymbol c).toLp 2‖ ^ 2 +
      (‖(SchwartzMap.derivCLM ℂ ℂ (annularSymbol c)).toLp 2‖ / (2 * Real.pi)) ^ 2 ≤
      (2 * U) ^ 2 := by
    have h₀sq := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
    have h₁sq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by positivity)) h₁' 2
    nlinarith [sq_nonneg U]
  rw [← SchwartzMap.norm_toLp_one]
  refine (Lemma03Kernel.inverse_fourier_L1_le_H1 (annularSymbol c)).trans ?_
  calc
    _ ≤ Real.sqrt Real.pi * (2 * U) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have hU2 : 0 ≤ 2 * U := by positivity
      simpa only [Real.sqrt_sq hU2] using Real.sqrt_le_sqrt hsq
    _ = _ := by dsimp [U]; ring

private noncomputable def dilatedSymbol (N : ℝ) (hN : 0 < N) (c : ℝ) : SchwartzMap ℝ ℂ :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne'))))
    (annularSymbol c)

private theorem dilatedSymbol_apply (N : ℝ) (hN : 0 < N) (c x : ℝ) :
    dilatedSymbol N hN c x = annularSymbol c (N⁻¹ * x) := by
  simp [dilatedSymbol, mul_comm]

/-- The physical periodic kernel of the frozen heat multiplier on the `j`th high annulus. -/
noncomputable def frozenHeatKernel (L : ℝ) [Fact (0 < L)] (j : ℕ) (a t : ℝ) : C(AddCircle L, ℂ) :=
  Lemma03PeriodizedKernel.periodizedKernel L
    (𝓕⁻ (dilatedSymbol ((2 : ℝ) ^ j) (by positivity) (2 * Real.pi * a * 2 ^ j * t)))

/-- The periodic kernel has the expected localized multiplier in physical frequencies. -/
theorem fourierCoeff_frozenHeatKernel (L : ℝ) [Fact (0 < L)] (j : ℕ) (a t : ℝ) (k : ℤ) :
    fourierCoeff (frozenHeatKernel L j a t) k =
      ((enlarged ((k : ℝ) / L / (2 : ℝ) ^ j) *
        Real.exp (-a * |Lemma03FrozenMode.waveNumber L k| * t) : ℝ) : ℂ) := by
  have hL : 0 < L := Fact.out
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  rw [frozenHeatKernel, Lemma03PeriodizedKernel.fourierCoeff_periodizedInverse,
    dilatedSymbol_apply, annularSymbol_apply, mul_comm ((2 : ℝ) ^ j)⁻¹, ← div_eq_mul_inv]
  congr 3
  simp only [Lemma03FrozenMode.waveNumber, abs_div, abs_mul,
    abs_of_pos hL, abs_of_pos hN, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp [hL.ne', hN.ne']

/-- The periodic high annular kernel decays at rate `c a 2^j` uniformly in the period and scale. -/
theorem frozenHeatKernel_L1_le :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (a t : ℝ), 0 ≤ a → 0 ≤ t →
      (∫ x : AddCircle L, ‖frozenHeatKernel L j a t x‖ ∂AddCircle.haarAddCircle) ≤
        C * Real.exp (-(Real.pi / 2 * a * 2 ^ j * t)) := by
  obtain ⟨C, hC, h⟩ := inverse_annular_L1_decay
  refine ⟨C, hC, ?_⟩
  intro L hL j a t ha ht
  let N : ℝ := 2 ^ j
  let c : ℝ := 2 * Real.pi * a * N * t
  have hN : 0 < N := by positivity
  have hc : 0 ≤ c := by positivity
  have he : c / 4 = Real.pi / 2 * a * 2 ^ j * t := by dsimp [c, N]; ring
  rw [← he]
  change (∫ x : AddCircle L, ‖Lemma03PeriodizedKernel.periodizedKernel L
    (𝓕⁻ (dilatedSymbol N hN c)) x‖ ∂AddCircle.haarAddCircle) ≤ _
  refine (Lemma03PeriodizedKernel.periodizedKernel_L1_le L (𝓕⁻ (dilatedSymbol N hN c))).trans ?_
  simp only [SchwartzMap.fourierInv_coe]
  rw [show ((dilatedSymbol N hN c) : ℝ → ℂ) = (fun x : ℝ => annularSymbol c (N⁻¹ * x))
      from funext (dilatedSymbol_apply N hN c),
    AppD.Lemma01FourierScaling.integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]
  simpa only [SchwartzMap.fourierInv_coe] using h c hc

private theorem fourier_add_argument (L : ℝ) (k : ℤ) (x d : AddCircle L) :
    fourier k (x + d) = fourier k x * fourier k d := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourierCoeff_translate (L : ℝ) [Fact (0 < L)]
    (K : C(AddCircle L, ℂ)) (d : AddCircle L) (k : ℤ) :
    fourierCoeff (fun x => K (x + d)) k = fourier k d * fourierCoeff K k := by
  let g := fun x : AddCircle L => fourier (-k) x * K x
  simp only [fourierCoeff, smul_eq_mul]
  change (∫ x : AddCircle L, fourier (-k) x * K (x + d) ∂AddCircle.haarAddCircle) =
    fourier k d * ∫ x : AddCircle L, g x ∂AddCircle.haarAddCircle
  calc
    _ = ∫ x : AddCircle L, fourier k d * g (x + d) ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only [g]
      rw [fourier_add_argument, ← mul_assoc, mul_left_comm (fourier k d),
        ← fourier_add, add_neg_cancel, fourier_zero, mul_one]
    _ = _ := by rw [integral_const_mul, integral_add_right_eq_self g d]

/-- The frozen high annular kernel includes the drift as translation by `b t`. -/
noncomputable def frozenKernel (L : ℝ) [Fact (0 < L)] (j : ℕ) (a b t : ℝ) : C(AddCircle L, ℂ) :=
  ⟨fun x => frozenHeatKernel L j a t (x + ((b * t : ℝ) : AddCircle L)),
    (frozenHeatKernel L j a t).continuous.comp (continuous_id.add continuous_const)⟩

/-- Fourier coefficients reproduce the exact symbol of `-a |D| + b ∂z` on the chosen annulus. -/
theorem fourierCoeff_frozenKernel (L : ℝ) [Fact (0 < L)] (j : ℕ) (a b t : ℝ) (k : ℤ) :
    fourierCoeff (frozenKernel L j a b t) k =
      (enlarged ((k : ℝ) / L / (2 : ℝ) ^ j) : ℂ) *
        Lemma03FrozenMode.multiplier (Lemma03FrozenMode.frozenSymbol L a b k) t := by
  change fourierCoeff (fun x => frozenHeatKernel L j a t (x + ((b * t : ℝ) : AddCircle L))) k = _
  rw [fourierCoeff_translate, fourierCoeff_frozenHeatKernel, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [Lemma03FrozenMode.multiplier, Lemma03FrozenMode.frozenSymbol, add_mul, Complex.exp_add]
  have hreal : (((-a * |Lemma03FrozenMode.waveNumber L k| * t : ℝ) : ℂ)) =
      ((-a * |Lemma03FrozenMode.waveNumber L k| : ℝ) : ℂ) * (t : ℂ) := Complex.ofReal_mul _ _
  have himag : fourier k ((b * t : ℝ) : AddCircle L) =
      Complex.exp (Complex.I * ((b * Lemma03FrozenMode.waveNumber L k : ℝ) : ℂ) * (t : ℂ)) := by
    rw [fourier_coe_apply, Lemma03FrozenMode.waveNumber]
    congr 1
    push_cast
    ring
  rw [hreal, himag]
  ring

/-- Drift leaves the high annular exponential kernel bound unchanged. -/
theorem frozenKernel_L1_le :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (a b t : ℝ), 0 ≤ a → 0 ≤ t →
      (∫ x : AddCircle L, ‖frozenKernel L j a b t x‖ ∂AddCircle.haarAddCircle) ≤
        C * Real.exp (-(Real.pi / 2 * a * 2 ^ j * t)) := by
  obtain ⟨C, hC, h⟩ := frozenHeatKernel_L1_le
  refine ⟨C, hC, ?_⟩
  intro L hL j a b t ha ht
  change (∫ x : AddCircle L, ‖frozenHeatKernel L j a t (x + ((b * t : ℝ) : AddCircle L))‖
    ∂AddCircle.haarAddCircle) ≤ _
  rw [integral_add_right_eq_self (fun x => ‖frozenHeatKernel L j a t x‖)]
  exact h L j a t ha ht

end DropFormation.Manuscript.S07.Lemma03FrozenKernel
