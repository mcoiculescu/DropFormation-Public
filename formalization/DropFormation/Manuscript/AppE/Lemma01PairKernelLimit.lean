import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The frozen symmetric kernel limit in Lemma E.1

Quadratic cancellation near zero and exponential decay at infinity give a
single integrable bound for the frame integral. Local uniform convergence at
each nonzero displacement then gives uniform convergence of the integrals.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairKernelLimit

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section

private theorem tendstoUniformlyOn_integral {X W : Type*} [MeasurableSpace W]
    {μ : Measure W} {S : Set X} {F : ℕ → X → W → ℝ} {f : X → W → ℝ}
    {B : W → ℝ} (hB : Integrable B μ)
    (hF : ∀ n x, x ∈ S → AEStronglyMeasurable (F n x) μ)
    (hf : ∀ x ∈ S, AEStronglyMeasurable (f x) μ)
    (hFbound : ∀ n x, x ∈ S → ∀ᵐ w ∂μ, ‖F n x w‖ ≤ B w)
    (hfbound : ∀ x ∈ S, ∀ᵐ w ∂μ, ‖f x w‖ ≤ B w)
    (hconv : ∀ᵐ w ∂μ, TendstoUniformlyOn (fun n x => F n x w) (fun x => f x w) atTop S) :
    TendstoUniformlyOn (fun n x => ∫ w, F n x w ∂μ) (fun x => ∫ w, f x w ∂μ) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  have hBad : ∃ᶠ n in atTop, ∃ x ∈ S, ε ≤ dist (∫ w, f x w ∂μ) (∫ w, F n x w ∂μ) :=
    (not_eventually.mp h).mono fun n hn => by push Not at hn; exact hn
  obtain ⟨φ, hφ, hWitness⟩ := extraction_of_frequently_atTop hBad
  choose x hx hGap using hWitness
  have hDCT : Tendsto (fun n => ∫ w, f (x n) w - F (φ n) (x n) w ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) W ℝ]
    apply tendsto_integral_of_dominated_convergence (fun w => B w + B w)
    · exact fun n => (hf (x n) (hx n)).sub (hF (φ n) (x n) (hx n))
    · exact hB.add hB
    · intro n
      filter_upwards [hfbound (x n) (hx n), hFbound (φ n) (x n) (hx n)] with w h₁ h₂
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    · filter_upwards [hconv] with w hw
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hφ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp hw) η hη)]
        with n hn
      simpa only [dist_zero_right, dist_eq_norm, sub_zero] using hn (x n) (hx n)
  have hNear := (Metric.tendsto_nhds.mp hDCT) ε hε
  obtain ⟨n, hn⟩ := hNear.exists
  rw [integral_sub (hB.mono' (hf (x n) (hx n)) (hfbound (x n) (hx n)))
    (hB.mono' (hF (φ n) (x n) (hx n)) (hFbound (φ n) (x n) (hx n))),
    dist_zero_right, ← dist_eq_norm] at hn
  exact (not_lt_of_ge (hGap n)) hn

private theorem integrable_abs_pow_mul_exp {p : ℕ} {β : ℝ} (hβ : 0 < β) :
    Integrable (fun w : ℝ => |w| ^ p * Real.exp (-β * |w|)) := by
  have hRight : IntegrableOn (fun w : ℝ => |w| ^ p * Real.exp (-β * |w|)) (Ioi 0) := by
    have hs : (-1 : ℝ) < (p : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg p)
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hβ).congr_fun (fun w hw => ?_)
      measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one, abs_of_pos (mem_Ioi.mp hw)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hRight⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, abs_neg] using hRight

/-- The integrable envelope obtained from the quadratic and polynomial estimates. -/
theorem integrable_symmetricKernelEnvelope (C β : ℝ) (p : ℕ) (hβ : 0 < β) :
    Integrable (fun w : ℝ => C * ((1 + |w| ^ p) * Real.exp (-β * |w|))) := by
  have h₀ : Integrable (fun w : ℝ => Real.exp (-β * |w|)) := by
    simpa only [pow_zero, one_mul] using (integrable_abs_pow_mul_exp (p := 0) hβ)
  simpa only [add_mul, one_mul, Pi.add_apply] using
    (h₀.add (integrable_abs_pow_mul_exp (p := p) hβ)).const_mul C

/-- Bounds on the actual symmetric difference cancel the inverse square in the kernel. -/
theorem kernel_mul_symmetricDifference_le {K D : ℝ → ℝ} {A M β : ℝ} {p : ℕ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hDzero : D 0 = 0)
    (hK : ∀ w ≠ 0, |K w| ≤ A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|))
    (hNear : ∀ w, |w| ≤ 1 → |D w| ≤ M * |w| ^ (2 : ℕ))
    (hFar : ∀ w, 1 ≤ |w| → |D w| ≤ M * (1 + |w| ^ p)) (w : ℝ) :
    |K w * D w| ≤ (A * M) * ((1 + |w| ^ p) * Real.exp (-β * |w|)) := by
  have hEnvelope : 0 ≤ 1 + |w| ^ p := by positivity
  rcases eq_or_ne w 0 with rfl | hw
  · rw [hDzero, mul_zero, abs_zero]
    positivity
  have hInv : 0 ≤ |w|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have ht : 0 < |w| := abs_pos.mpr hw
  have hExp : 0 ≤ Real.exp (-β * |w|) := (Real.exp_pos _).le
  rw [abs_mul]
  rcases le_total |w| 1 with h | h
  · calc
      _ ≤ (A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|)) * (M * |w| ^ (2 : ℕ)) :=
        mul_le_mul (hK w hw) (hNear w h) (abs_nonneg _) (by positivity)
      _ = (A * M) * Real.exp (-β * |w|) := by
        rw [show (A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|)) * (M * |w| ^ (2 : ℕ)) =
          (A * M) * Real.exp (-β * |w|) * ((|w|⁻¹ * |w|) ^ (2 : ℕ)) by rw [mul_pow]; ring,
          inv_mul_cancel₀ ht.ne', one_pow, mul_one]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (mul_nonneg hA hM) (le_add_of_nonneg_right (by positivity))) hExp
  · have hInvOne : |w|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have hPow : |w|⁻¹ ^ (2 : ℕ) ≤ (1 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hInv hInvOne _
    calc
      _ ≤ (A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|)) * (M * (1 + |w| ^ p)) :=
        mul_le_mul (hK w hw) (hFar w h) (abs_nonneg _) (by positivity)
      _ ≤ (A * 1 ^ (2 : ℕ) * Real.exp (-β * |w|)) * (M * (1 + |w| ^ p)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA) hExp)
          (mul_nonneg hM hEnvelope)
      _ = _ := by ring

/-- The spatial limit used before taking weak limits of time coefficients. -/
theorem tendstoUniformlyOn_symmetricKernelIntegral {X : Type*} {S : Set X}
    {K : ℝ → ℝ} {D : ℕ → X → ℝ → ℝ} {d : X → ℝ → ℝ} {A M β : ℝ} {p : ℕ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hβ : 0 < β) (hKmeas : Measurable K)
    (hK : ∀ w ≠ 0, |K w| ≤ A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|))
    (hDmeas : ∀ n x, x ∈ S → Measurable (D n x))
    (hdmeas : ∀ x ∈ S, Measurable (d x))
    (hDzero : ∀ n x, x ∈ S → D n x 0 = 0) (hdzero : ∀ x ∈ S, d x 0 = 0)
    (hDnear : ∀ n x, x ∈ S → ∀ w, |w| ≤ 1 → |D n x w| ≤ M * |w| ^ (2 : ℕ))
    (hdnear : ∀ x ∈ S, ∀ w, |w| ≤ 1 → |d x w| ≤ M * |w| ^ (2 : ℕ))
    (hDfar : ∀ n x, x ∈ S → ∀ w, 1 ≤ |w| → |D n x w| ≤ M * (1 + |w| ^ p))
    (hdfar : ∀ x ∈ S, ∀ w, 1 ≤ |w| → |d x w| ≤ M * (1 + |w| ^ p))
    (hconv : ∀ w, TendstoUniformlyOn (fun n x => D n x w) (fun x => d x w) atTop S) :
    TendstoUniformlyOn (fun n x => ∫ w, K w * D n x w) (fun x => ∫ w, K w * d x w) atTop S := by
  apply tendstoUniformlyOn_integral (integrable_symmetricKernelEnvelope (A * M) β p hβ)
  · exact fun n x hx => (hKmeas.mul (hDmeas n x hx)).aestronglyMeasurable
  · exact fun x hx => (hKmeas.mul (hdmeas x hx)).aestronglyMeasurable
  · intro n x hx
    exact Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using kernel_mul_symmetricDifference_le hA hM
        (hDzero n x hx) hK (hDnear n x hx) (hDfar n x hx) w
  · intro x hx
    exact Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using kernel_mul_symmetricDifference_le hA hM
        (hdzero x hx) hK (hdnear x hx) (hdfar x hx) w
  · refine Eventually.of_forall fun w => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hP : 0 < |K w| + 1 := by positivity
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv w)) (ε / (|K w| + 1))
      (div_pos hε hP)] with n hn x hx
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have hDiff : |d x w - D n x w| < ε / (|K w| + 1) := by
      simpa only [Real.dist_eq] using hn x hx
    calc
      _ ≤ (|K w| + 1) * |d x w - D n x w| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < (|K w| + 1) * (ε / (|K w| + 1)) := mul_lt_mul_of_pos_left hDiff hP
      _ = ε := mul_div_cancel₀ _ hP.ne'

/-- The limiting constant-in-space convolution commutes with the fixed-label increment. -/
theorem integral_symmetricDifference_commutes_with_increment {f K : ℝ → ℝ} {x d r : ℝ}
    (h₁ : Integrable (fun w => K w * (f (x + r * w) + f (x - r * w) - 2 * f x)))
    (h₂ : Integrable (fun w => K w * (f (x + d + r * w) + f (x + d - r * w) - 2 * f (x + d)))) :
    let I := fun y => f y - f (y + d)
    (∫ w, K w * (I (x + r * w) + I (x - r * w) - 2 * I x)) =
      (∫ w, K w * (f (x + r * w) + f (x - r * w) - 2 * f x)) -
      (∫ w, K w * (f (x + d + r * w) + f (x + d - r * w) - 2 * f (x + d))) := by
  intro I
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have hPos : x + r * w + d = x + d + r * w := by ring
  have hNeg : x - r * w + d = x + d - r * w := by ring
  simp only [I, hPos, hNeg]
  ring

end

end DropFormation.Manuscript.AppE.Lemma01PairKernelLimit
