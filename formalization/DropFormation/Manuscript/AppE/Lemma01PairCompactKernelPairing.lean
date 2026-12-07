import DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Compact spatial tests for the limiting pair kernel

For small displacements the second derivative is needed only on an enlarged
compact set. At large displacements the spatial support can grow linearly;
the kernel's exponential decay makes both joint integrands integrable.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01PairCompactKernelPairing

open Filter MeasureTheory Set
open Lemma01PairKernelLimit Lemma01PairKernelSymbol Lemma01PairKernelWeakTest

noncomputable section

private theorem exists_radius_of_compactSupport {g : ℝ → ℂ} (hg : HasCompactSupport g) :
    ∃ A : ℝ, ∀ x : ℝ, A < |x| → g x = 0 := by
  obtain ⟨B, hB⟩ := hg.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport g))
  refine ⟨B, fun x hx => Function.notMem_support.mp (fun hxg => ?_)⟩
  have hxB : |x| ≤ B := by simpa only [Real.norm_eq_abs, id_eq] using hB x (subset_tsupport g hxg)
  exact (not_le_of_gt hx) hxB

private theorem exists_bound_of_compactSupport {g : ℝ → ℂ} (hg : Continuous g)
    (hgs : HasCompactSupport g) : ∃ B ≥ 0, ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hgs.exists_bound_of_continuous hg
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩

theorem symmetricIncrement_norm_le {f : ℝ → ℂ} {B z x : ℝ}
    (hB : ∀ y, ‖f y‖ ≤ B) : ‖symmetricIncrement f z x‖ ≤ 2 * B := by
  rw [symmetricIncrement, norm_div, Complex.norm_two]
  calc
    _ ≤ (‖f (x + z)‖ + ‖f (x - z)‖ + 2 * ‖f x‖) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_two]
      exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2 * B := by linarith only [hB (x + z), hB (x - z), hB x]

/-- The symmetric increment cancels the first derivative. The second
derivative bound is on the segment swept out by the two translates. -/
theorem symmetricIncrement_norm_le_of_local_second {f f₁ f₂ : ℝ → ℂ} {x z M : ℝ}
    (hM : 0 ≤ M) (hf₁ : ∀ y, HasDerivAt f (f₁ y) y)
    (hf₂ : ∀ y, HasDerivAt f₁ (f₂ y) y)
    (hbound : ∀ y ∈ Icc (x - |z|) (x + |z|), ‖f₂ y‖ ≤ M) :
    ‖symmetricIncrement f z x‖ ≤ M * |z| ^ (2 : ℕ) := by
  let I := Icc (x - |z|) (x + |z|)
  have hmem (y : ℝ) : y ∈ I ↔ |y - x| ≤ |z| := by
    change (x - |z| ≤ y ∧ y ≤ x + |z|) ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hx : x ∈ I := (hmem x).mpr (by simp)
  have hConv : Convex ℝ I := convex_Icc _ _
  let F (y : ℝ) := f y - (y - x) • f₁ x
  have hF (y : ℝ) : HasDerivAt F (f₁ y - f₁ x) y := by
    have hlin : HasDerivAt (fun u : ℝ => (u - x) • f₁ x) (f₁ x) y := by
      simpa only [one_smul] using ((hasDerivAt_id' y).sub_const x).smul_const (f₁ x)
    exact (hf₁ y).sub hlin
  have hLip (y : ℝ) (hy : y ∈ I) : ‖f₁ y - f₁ x‖ ≤ M * |z| := by
    have h := hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hf₂ y).hasDerivWithinAt) hbound hx hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hmem y).mp hy) hM)
  have hR (y : ℝ) (hy : y ∈ I) : ‖F y - F x‖ ≤ M * |z| ^ (2 : ℕ) := by
    have h := hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hF y).hasDerivWithinAt) hLip hx hy
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ((hmem y).mp hy) (by positivity)).trans_eq (by ring))
  have hp : x + z ∈ I := (hmem _).mpr (by rw [add_sub_cancel_left])
  have hm : x - z ∈ I := (hmem _).mpr (by rw [show x - z - x = -z by ring, abs_neg])
  have hEq : symmetricIncrement f z x = ((F (x + z) - F x) + (F (x - z) - F x)) / 2 := by
    simp only [symmetricIncrement, F, add_sub_cancel_left, sub_self, zero_smul, sub_zero]
    rw [show x - z - x = -z by ring, neg_smul]
    ring
  rw [hEq, norm_div, Complex.norm_two]
  exact ((div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans
    (div_le_div_of_nonneg_right (add_le_add (hR _ hp) (hR _ hm)) (by norm_num))).trans_eq (by ring)

private theorem integrable_abs_exponential {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => Real.exp (-d * |x|)) := by
  convert integrable_symmetricKernelEnvelope (1 / 2) d 0 hd using 1
  ext x
  simp only [pow_zero]
  ring

private theorem integrable_kernel_pairing {θ r A Bf Bg : ℝ} {f f₁ f₂ g : ℝ → ℂ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂c : Continuous f₂) (hgc : Continuous g)
    (hF : ∀ x, ‖f x‖ ≤ Bf) (hG : ∀ x, ‖g x‖ ≤ Bg)
    (hs : (∀ x : ℝ, A < |x| → f x = 0) ∨ (∀ x : ℝ, A < |x| → g x = 0)) :
    Integrable (fun p : ℝ × ℝ =>
      (angularKernel θ p.1 : ℂ) * symmetricIncrement f (r * p.1) p.2 * g p.2)
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨d, hd, C, hC, hK⟩ := angularKernel_decay
  have hI : IsCompact (Icc (-(A + 2 * |r|)) (A + 2 * |r|)) := isCompact_Icc
  obtain ⟨L₀, hL₀⟩ := hI.exists_bound_of_continuousOn hf₂c.continuousOn
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let M := (L * |r| ^ (2 : ℕ) + 2 * Bf) * Bg
  have hM : 0 ≤ M := by unfold M; positivity
  let D (x w : ℝ) := ‖symmetricIncrement f (r * w) x‖ * ‖g x‖
  have hD (x w : ℝ) : 0 ≤ D x w := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZero (x w : ℝ) (hx : A + |r| * |w| < |x|) : D x w = 0 := by
    have hx₀ : A < |x| := (le_add_of_nonneg_right (mul_nonneg (abs_nonneg r) (abs_nonneg w))).trans_lt hx
    rcases hs with hf | hg
    · have hxPlus : A < |x + r * w| := by
        have h := abs_sub (x + r * w) (r * w)
        rw [add_sub_cancel_right, abs_mul] at h
        linarith only [hx, h]
      have hxMinus : A < |x - r * w| := by
        have h := abs_add_le (x - r * w) (r * w)
        rw [sub_add_cancel, abs_mul] at h
        linarith only [hx, h]
      simp [D, symmetricIncrement, hf x hx₀, hf _ hxPlus, hf _ hxMinus]
    · simp [D, hg x hx₀]
  have hNear (x w : ℝ) (hw : |w| ≤ 1) : |D x w| ≤ M * |w| ^ (2 : ℕ) := by
    by_cases hx : A + |r| * |w| < |x|
    · rw [hZero x w hx, abs_zero]
      positivity
    have hShift : |r * w| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hw
    have hx' : |x| ≤ A + |r| := (le_of_not_gt hx).trans (by rw [← abs_mul]; linarith)
    have hLocal (y : ℝ) (hy : y ∈ Icc (x - |r * w|) (x + |r * w|)) : ‖f₂ y‖ ≤ L := by
      have hy' : |y - x| ≤ |r * w| := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy'' : |y| ≤ A + 2 * |r| := by
        have h := abs_add_le x (y - x)
        rw [show x + (y - x) = y by ring] at h
        linarith only [h, hy', hx', hShift]
      exact (hL₀ y (abs_le.mp hy'')).trans (le_max_left _ _)
    have hInc := symmetricIncrement_norm_le_of_local_second hL hf₁ hf₂ hLocal
    rw [abs_of_nonneg (hD x w)]
    calc
      D x w ≤ (L * |r * w| ^ (2 : ℕ)) * Bg :=
        mul_le_mul hInc (hG x) (norm_nonneg _) (by positivity)
      _ = (L * |r| ^ (2 : ℕ) * Bg) * |w| ^ (2 : ℕ) := by rw [abs_mul, mul_pow]; ring
      _ ≤ M * |w| ^ (2 : ℕ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hBg) (sq_nonneg _)
  have hFar (x w : ℝ) : |D x w| ≤ M * (1 + |w| ^ (0 : ℕ)) := by
    rw [abs_of_nonneg (hD x w), pow_zero]
    calc
      D x w ≤ 2 * Bf * Bg := mul_le_mul (symmetricIncrement_norm_le hF) (hG x)
        (norm_nonneg _) (by positivity)
      _ ≤ M := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hBg
      _ ≤ M * (1 + 1) := by linarith only [hM]
  have hZeroAt (x : ℝ) : D x 0 = 0 := by
    simp only [D, mul_zero, symmetricIncrement, add_zero, sub_zero, ← two_mul, sub_self, zero_div,
      norm_zero, zero_mul]
  have hK' (w : ℝ) (hw : w ≠ 0) :
      |angularKernel θ w| ≤ C * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-d * |w|) := by
    refine (hK θ hθ w hw).trans_eq ?_
    rw [div_eq_mul_inv, inv_pow]
    ring
  let G (p : ℝ × ℝ) := (angularKernel θ p.1 : ℂ) * symmetricIncrement f (r * p.1) p.2 * g p.2
  have hGN (w x : ℝ) : ‖G (w, x)‖ = |angularKernel θ w * D x w| := by
    rw [abs_mul, abs_of_nonneg (hD x w)]
    simp only [G, D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hGeneral (w x : ℝ) : ‖G (w, x)‖ ≤ (2 * (C * M)) * Real.exp (-d * |w|) := by
    rw [hGN]
    refine (kernel_mul_symmetricDifference_le hC hM (hZeroAt x) hK' (hNear x)
      (fun w _ => hFar x w) w).trans_eq ?_
    simp only [pow_zero]
    ring
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf₁ x).continuousAt)
  have hinc : Continuous (fun p : ℝ × ℝ => symmetricIncrement f (r * p.1) p.2) := by
    unfold symmetricIncrement
    fun_prop
  have hGmeas : AEStronglyMeasurable G ((volume : Measure ℝ).prod volume) :=
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_angularKernel θ).comp measurable_fst)).aestronglyMeasurable.mul
      hinc.aestronglyMeasurable).mul (hgc.comp continuous_snd).aestronglyMeasurable
  let γ := d / (2 * (1 + |r|))
  have hγ : 0 < γ := div_pos hd (by positivity)
  have hγr : γ * |r| ≤ d / 2 := by
    calc
      _ ≤ γ * (1 + |r|) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
      _ = _ := by
        unfold γ
        field_simp [show 1 + |r| ≠ 0 by positivity]
  let E := 2 * (C * M) * Real.exp (γ * A)
  have hEnvelope : Integrable (fun p : ℝ × ℝ =>
      (E * Real.exp (-(d / 2) * |p.1|)) * Real.exp (-γ * |p.2|)) ((volume : Measure ℝ).prod volume) :=
    ((integrable_abs_exponential (half_pos hd)).const_mul E).mul_prod (integrable_abs_exponential hγ)
  refine hEnvelope.mono' hGmeas (Eventually.of_forall fun p => ?_)
  rcases p with ⟨w, x⟩
  change ‖G (w, x)‖ ≤ (E * Real.exp (-(d / 2) * |w|)) * Real.exp (-γ * |x|)
  by_cases hx : A + |r| * |w| < |x|
  · rw [hGN, hZero x w hx, mul_zero, abs_zero]
    unfold E
    positivity
  have hExp : -d * |w| ≤ γ * A + (-(d / 2) * |w|) + (-γ * |x|) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hx) hγ.le
    have h₂ := mul_le_mul_of_nonneg_right hγr (abs_nonneg w)
    nlinarith only [h₁, h₂]
  refine (hGeneral w x).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
    (by positivity : 0 ≤ 2 * (C * M))).trans_eq ?_)
  rw [Real.exp_add, Real.exp_add]
  unfold E
  ring

/-- The limiting frozen operator can be moved to a compact smooth test.
Only a local continuous second derivative of the bounded profile is used. -/
theorem integral_frozenConvolution_comm_of_compactSupport {θ r B : ℝ}
    {f f₁ f₂ g : ℝ → ℂ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hB : 0 ≤ B)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂c : Continuous f₂) (hfB : ∀ x, ‖f x‖ ≤ B)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    (∫ x, frozenConvolution θ r f x * g x) = ∫ x, f x * frozenConvolution θ r g x := by
  obtain ⟨A, hgZero⟩ := exists_radius_of_compactSupport hgs
  obtain ⟨Bg, hBg, hgB⟩ := exists_bound_of_compactSupport hg.continuous hgs
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf₁ x).continuousAt)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgs
  have hg₁ : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hg₂ : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ 0 (deriv (deriv g)) from hg₁.deriv').continuous
  apply integral_frozenConvolution_comm
  · intro z
    have hfz : Continuous (fun x : ℝ => f (x + z)) := hfC.comp (continuous_id.add continuous_const)
    refine (hgi.norm.const_mul B).mono' (hfz.mul hg.continuous).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hfB (x + z)) (norm_nonneg _))
  · intro z
    have hgz : Continuous (fun x : ℝ => g (x + z)) := hg.continuous.comp (continuous_id.add continuous_const)
    have hgzi : Integrable (fun x => g (x + z)) :=
      (measurePreserving_add_right (volume : Measure ℝ) z).integrable_comp_of_integrable hgi
    refine (hgzi.norm.mul_const B).mono' (hgz.mul hfC).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hfB x) (norm_nonneg _))
  · exact integrable_kernel_pairing hθ hB hBg hf₁ hf₂ hf₂c hg.continuous hfB hgB (Or.inr hgZero)
  · exact integrable_kernel_pairing hθ hBg hB
      (fun x => (hg.differentiable (by norm_num) x).hasDerivAt)
      (fun x => (hg₁.differentiable (by norm_num) x).hasDerivAt)
      hg₂ hfC hgB hfB (Or.inl hgZero)

end

end DropFormation.Manuscript.AppE.Lemma01PairCompactKernelPairing
