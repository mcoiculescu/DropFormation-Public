import DropFormation.Manuscript.AppD.Lemma01AngularFrequency
import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Terminal contradiction for the limiting pair evolution

The time integral of the spatially constant reaction is at most the negative
elapsed time. For the limiting evolution, a zero initial trace stays zero,
and a history of length greater than `log (2 * C)` loses the contact level.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairTerminal

open Filter MeasureTheory Set
open scoped ENNReal
open AppD.Lemma01 AppD.Lemma01Convolution AppD.Lemma01PropagatorPhase

theorem exp_integratedReaction_le {c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hc : IntervalIntegrable c volume s t)
    (hcUpper : ∀ᵐ u ∂volume.restrict (Ioc s t), c u ≤ -1) :
    Real.exp (∫ u in s..t, c u) ≤ Real.exp (-(t - s)) := by
  apply Real.exp_le_exp.mpr
  have hmono := setIntegral_mono_ae_restrict hc.1
    (intervalIntegrable_const (c := (-1 : ℝ)) (a := s) (b := t) (μ := volume)).1 hcUpper
  rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const, smul_eq_mul, mul_neg_one] at hmono
  exact hmono

private theorem point_norm_le_toLp {f : ℝ → ℂ} (hf : Continuous f)
    (hfLp : MemLp f ∞ volume) (x : ℝ) : ‖f x‖ ≤ ‖hfLp.toLp f‖ := by
  rw [Lp.norm_toLp f hfLp, toReal_eLpNorm hfLp.aestronglyMeasurable]
  let A := {x : ℝ | ‖f x‖ ≤ lpNorm f ∞ volume}
  have hClosed : IsClosed A := isClosed_le hf.norm continuous_const
  have hDense : Dense A := (volume : Measure ℝ).dense_of_ae (ae_le_lpNorm_exponent_top hfLp)
  have hx : x ∈ closure A := by rw [hDense.closure_eq]; exact mem_univ x
  exact (hClosed.closure_eq ▸ hx : x ∈ A)

theorem norm_toLp_le_of_pointwise_bound {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ x, ‖f x‖ ≤ L) : ‖hf.toLp f‖ ≤ L := by
  rw [Lp.norm_toLp f hf]
  calc
    _ ≤ (ENNReal.ofReal L).toReal := (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top
      ENNReal.ofReal_ne_top).mpr (by
        rw [eLpNorm_exponent_top]
        exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h))
    _ = L := ENNReal.toReal_ofReal hL

/-- A continuous terminal representative obeys the damped `L∞` estimate pointwise. -/
theorem terminal_norm_le {a r θ c : ℝ → ℝ} {s t R C L : ℝ}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hc : IntervalIntegrable c volume s t) (hcUpper : ∀ᵐ u ∂volume.restrict (Ioc s t), c u ≤ -1)
    (hOperator : ‖angularFrequencyPropagator h‖ ≤ C) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {vStart vEnd : ℝ → ℂ} (hvStart : MemLp vStart ∞ volume) (hvEnd : MemLp vEnd ∞ volume)
    (hCont : Continuous vEnd) (hStart : ∀ x, ‖vStart x‖ ≤ L)
    (hEvolution : hvEnd.toLp vEnd = Real.exp (∫ u in s..t, c u) •
      angularFrequencyPropagator h (hvStart.toLp vStart)) (x : ℝ) :
    ‖vEnd x‖ ≤ C * Real.exp (-(t - s)) * L := by
  have hOpPoint : ‖angularFrequencyPropagator h (hvStart.toLp vStart)‖ ≤ C * L :=
    ((angularFrequencyPropagator h).le_opNorm _).trans
      (mul_le_mul hOperator (norm_toLp_le_of_pointwise_bound hvStart hL hStart) (norm_nonneg _) hC)
  have hDamp := exp_integratedReaction_le hst hc hcUpper
  calc
    _ ≤ ‖hvEnd.toLp vEnd‖ := point_norm_le_toLp hCont hvEnd x
    _ = Real.exp (∫ u in s..t, c u) * ‖angularFrequencyPropagator h (hvStart.toLp vStart)‖ := by
      rw [hEvolution, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-(t - s)) * (C * L) :=
      mul_le_mul hDamp hOpPoint (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The terminal contact is impossible for zero initial increment or a long history. -/
theorem no_terminalContact {C T₀ L tPast value : ℝ} (hC : 0 < C) (hT₀ : Real.log (2 * C) < T₀)
    (hL : 0 < L) (hContact : |value| = L)
    (hHistory : |value| ≤ 0 ∨ (tPast = -T₀ ∧ |value| ≤ C * Real.exp tPast * L)) : False := by
  rcases hHistory with hzero | ⟨hPast, hDamp⟩
  · linarith only [hL, hContact, hzero]
  · have hExp : Real.exp (-T₀) < (2 * C)⁻¹ := by
      rw [Real.exp_neg]
      have h := Real.exp_lt_exp.mpr hT₀
      rw [Real.exp_log (mul_pos (by norm_num) hC)] at h
      exact (inv_lt_inv₀ (Real.exp_pos _) (mul_pos (by norm_num) hC)).mpr h
    have hHalf : C * Real.exp (-T₀) < 1 / 2 := by
      have h := mul_lt_mul_of_pos_left hExp hC
      refine h.trans_eq ?_
      field_simp [hC.ne']
    rw [hPast, hContact] at hDamp
    have h := mul_lt_mul_of_pos_right hHalf hL
    linarith only [hL, hDamp, h]

/-- The damping and a smaller additive error rule out a first contact at a fixed pair. -/
theorem no_firstContact_of_reaction_bound {weight inc : ℝ → ℝ} {a t L rate reaction error : ℝ}
    (ht : a < t) (hL : 0 < L) (hw : 0 < weight t)
    (hContact : weight t * |inc t| = L)
    (hMax : ∀ u ∈ Icc a t, weight u * |inc u| ≤ L)
    (hWeight : HasDerivWithinAt weight (rate * weight t) (Icc a t) t)
    (hInc : HasDerivWithinAt inc (reaction * inc t + error) (Icc a t) t)
    (hRate : rate + reaction ≤ -1) (hError : weight t * |error| < L) : False := by
  have hIncNonzero : inc t ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero, mul_zero] at hContact
    exact hL.ne' hContact.symm
  let σ := (SignType.sign (inc t) : ℝ)
  have hSigned : σ * inc t = |inc t| := sign_mul_self _
  have hσ : |σ| = 1 := by
    rcases hIncNonzero.lt_or_gt with h | h
    · simp [σ, sign_neg h]
    · simp [σ, sign_pos h]
  have hAbs : HasDerivWithinAt (fun u => |inc u|) (σ * (reaction * inc t + error)) (Icc a t) t :=
    (hasDerivAt_abs hIncNonzero).comp_hasDerivWithinAt t hInc
  let d := (rate + reaction) * L + weight t * (σ * error)
  have hD : HasDerivWithinAt (fun u => weight u * |inc u|) d (Icc a t) t := by
    apply (hWeight.mul hAbs).congr_deriv
    change rate * weight t * |inc t| + weight t * (σ * (reaction * inc t + error)) = d
    calc
      _ = (rate + reaction) * (weight t * |inc t|) + weight t * (σ * error) := by rw [← hSigned]; ring
      _ = _ := by rw [hContact]
  have hNonneg := Lemma01PairQuotient.derivative_nonneg_at_firstContact ht
    (fun u hu => by rw [hContact]; exact hMax u hu) hD
  have hσError : σ * error ≤ |error| := by
    calc
      _ ≤ |σ * error| := le_abs_self _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  have hDamp := mul_le_mul_of_nonneg_right hRate hL.le
  have hErr := (mul_le_mul_of_nonneg_left hσError hw.le).trans_lt hError
  dsimp only [d] at hNonneg
  linarith only [hNonneg, hDamp, hErr]

end DropFormation.Manuscript.AppE.Lemma01PairTerminal
