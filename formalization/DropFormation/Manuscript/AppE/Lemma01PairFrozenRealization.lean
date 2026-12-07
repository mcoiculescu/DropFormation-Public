import DropFormation.Manuscript.AppE.Lemma01PairCompactKernelPairing
import DropFormation.Manuscript.AppE.Lemma01PairKernelTestCutoff

/-!
# The symmetric operator on a bounded smooth history slice

For each fixed profile the second derivative and the value are bounded.
The resulting symmetric convolution is a bounded continuous function.
This permits identification with the distributional multiplier used in
Lemma D.2.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFrozenRealization

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology
open Lemma01PairKernelLimit Lemma01PairKernelSymbol Lemma01PairKernelWeakTest
open Lemma01PairCompactKernelPairing Lemma01PairKernelTestCutoff

noncomputable section

/-- The cancellation at zero and the tail bound give a continuous bounded
representative of the symmetric kernel on a smooth bounded profile. -/
theorem exists_bound_continuous_frozenConvolution {θ r B M : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hfB : ∀ x, ‖f x‖ ≤ B) (hfM : ∀ x, ‖f₂ x‖ ≤ M) :
    ∃ C ≥ 0, Continuous (frozenConvolution θ r f) ∧ ∀ x, ‖frozenConvolution θ r f x‖ ≤ C := by
  let I (x w : ℝ) := (angularKernel θ w : ℂ) * symmetricIncrement f (r * w) x
  let B₀ := M * |r| ^ (2 : ℕ) + 2 * B
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf₁ x).continuousAt
  have hInW (x : ℝ) : Continuous (fun w => symmetricIncrement f (r * w) x) := by
    unfold symmetricIncrement
    fun_prop
  have hInX (w : ℝ) : Continuous (fun x => I x w) := by
    unfold I symmetricIncrement
    fun_prop
  have hMeas (x : ℝ) : AEStronglyMeasurable (I x) volume :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_angularKernel θ)).mul (hInW x).measurable).aestronglyMeasurable
  obtain ⟨β, hβ, A, hA, hKernel⟩ := angularKernel_decay
  let envelope (w : ℝ) := (A * B₀) * ((1 + |w| ^ (0 : ℕ)) * Real.exp (-β * |w|))
  have hEnvelope : Integrable envelope := integrable_symmetricKernelEnvelope (A * B₀) β 0 hβ
  have hK (w : ℝ) (hw : w ≠ 0) :
      |angularKernel θ w| ≤ A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|) := by
    refine (hKernel θ hθ w hw).trans_eq ?_
    rw [div_eq_mul_inv, inv_pow]
    ring
  have hBound (x w : ℝ) : ‖I x w‖ ≤ envelope w := by
    let D (v : ℝ) := ‖symmetricIncrement f (r * v) x‖
    have hZero : D 0 = 0 := by simp [D, symmetricIncrement, ← two_mul]
    have hNear (v : ℝ) (_ : |v| ≤ 1) : |D v| ≤ B₀ * |v| ^ (2 : ℕ) := by
      rw [abs_of_nonneg (norm_nonneg _)]
      have hQ := symmetricIncrement_norm_le_of_local_second (x := x) (z := r * v)
        hM hf₁ hf₂ (fun y _ => hfM y)
      rw [abs_mul, mul_pow, ← mul_assoc] at hQ
      exact hQ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    have hFar (v : ℝ) (_ : 1 ≤ |v|) : |D v| ≤ B₀ * (1 + |v| ^ (0 : ℕ)) := by
      rw [abs_of_nonneg (norm_nonneg _), pow_zero]
      have hT := symmetricIncrement_norm_le (z := r * v) (x := x) hfB
      have hB₁ : 2 * B ≤ B₀ := le_add_of_nonneg_left (by positivity)
      linarith only [hT, hB₁, hB₀, show B₀ * (1 + 1) = 2 * B₀ by ring]
    simpa only [I, D, envelope, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (norm_nonneg _)] using kernel_mul_symmetricDifference_le hA hB₀ hZero hK hNear hFar w
  refine ⟨∫ w, envelope w, integral_nonneg (fun _ => by dsimp only [envelope]; positivity), ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence envelope
    · exact Eventually.of_forall hMeas
    · exact Eventually.of_forall fun y => Eventually.of_forall (hBound y)
    · exact hEnvelope
    · exact Eventually.of_forall fun w => (hInX w).continuousAt.tendsto
  · intro x
    exact norm_integral_le_of_norm_le hEnvelope (Eventually.of_forall (hBound x))

private theorem tendsto_boundedSpatialPairing {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ x, ‖f x‖ ≤ B)
    (hg : ∀ n, Integrable (g n)) (hG : Integrable G)
    (hConv : Tendsto (fun n => ∫ x, ‖g n x - G x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * g n x) atTop (𝓝 (∫ x, f x * G x)) := by
  have hMul (q : ℝ → ℂ) (hq : Integrable q) : Integrable (fun x => f x * q x) :=
    (hq.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hq.aestronglyMeasurable) <|
      Eventually.of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hScale : Tendsto (fun n => B * ∫ x, ‖g n x - G x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hConv.const_mul B
  filter_upwards [(Metric.tendsto_nhds.mp hScale) ε hε] with n hn
  rw [dist_eq_norm, ← integral_sub (hMul _ (hg n)) (hMul _ hG)]
  simp_rw [← mul_sub]
  have hbound : ‖∫ x, f x * (g n x - G x)‖ ≤ B * ∫ x, ‖g n x - G x‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hg n).sub hG).norm.const_mul B) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  exact hbound.trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hn))

/-- The compact physical test identity extends to Schwartz tests by the
same spatial cutoff estimates as in the time-dependent adjoint pairing. -/
theorem integral_frozenConvolution_comm_schwartz {θ r B M : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂c : Continuous f₂) (hfB : ∀ x, ‖f x‖ ≤ B) (hfM : ∀ x, ‖f₂ x‖ ≤ M)
    (g : 𝓢(ℝ, ℂ)) :
    (∫ x, frozenConvolution θ r f x * g x) = ∫ x, f x * frozenConvolution θ r g x := by
  obtain ⟨C, _, hCont, hCb⟩ := exists_bound_continuous_frozenConvolution (r := r) hθ hB hM hf₁ hf₂ hfB hfM
  obtain ⟨v, hvCompact, hv, _⟩ := exists_compactSupport_schwartz_approximation g
  obtain ⟨_, _, hP⟩ := frozenConvolution_L1_bound (abs_nonneg r)
  have hPair (u : 𝓢(ℝ, ℂ)) : Integrable (frozenConvolution θ r u) :=
    (hP θ hθ r le_rfl u (u.smooth 2) u.integrable (integrable_deriv_deriv_schwartz u)).1
  have hLeftNorm : Tendsto (fun n => ∫ x, ‖v n x - g x‖) atTop (𝓝 0) := by
    simpa only [iteratedDeriv_zero, sub_apply] using tendsto_integral_norm_iteratedDeriv_sub hv 0
  have hL := tendsto_boundedSpatialPairing hCont hCb (fun n => (v n).integrable) g.integrable hLeftNorm
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf₁ x).continuousAt
  have hR := tendsto_boundedSpatialPairing hf hfB (fun n => hPair (v n)) (hPair g)
    (tendsto_frozenConvolution_L1_sub_schwartz hθ hv)
  exact tendsto_nhds_unique hL (hR.congr fun n =>
    (integral_frozenConvolution_comm_of_compactSupport hθ hB hf₁ hf₂ hf₂c hfB ((v n).smooth 2)
      (hvCompact n)).symm)

end

end DropFormation.Manuscript.AppE.Lemma01PairFrozenRealization
