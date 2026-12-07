import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The compact primitive in Proposition C.1(b)

The bump restores the integral of the direction on the same support
interval. The remainder has zero integral and its primitive is compactly
supported in that interval.
-/

namespace DropFormation.Manuscript.AppC.Prop01CompactPrimitive

open Function MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

private def primitiveBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The fixed smooth bump of integral one. -/
def primitiveCutoff : ℝ → ℝ := primitiveBump.normed volume

theorem contDiff_primitiveCutoff : ContDiff ℝ ∞ primitiveCutoff := primitiveBump.contDiff_normed

theorem integral_primitiveCutoff : (∫ x, primitiveCutoff x) = 1 := primitiveBump.integral_normed

theorem tsupport_primitiveCutoff_subset : tsupport primitiveCutoff ⊆ Ioo (-1 : ℝ) 1 := by
  rw [show tsupport primitiveCutoff = Metric.closedBall (0 : ℝ) (1 / 2) from
    primitiveBump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

def scaledUnitBump (M : ℝ) (x : ℝ) : ℝ := M⁻¹ * primitiveCutoff (x / M)

theorem tsupport_scaledUnitBump_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledUnitBump M) ⊆ Icc (-M) M := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hφ : primitiveCutoff (x / M) ≠ 0 := fun h => hx (by simp [scaledUnitBump, h])
  have hxφ := tsupport_primitiveCutoff_subset (subset_tsupport primitiveCutoff hφ)
  have hLeft := (lt_div_iff₀ hM).1 hxφ.1
  have hRight := (div_lt_iff₀ hM).1 hxφ.2
  exact ⟨by linarith only [hLeft], by linarith only [hRight]⟩

theorem integral_scaledUnitBump {M : ℝ} (hM : 0 < M) : (∫ x, scaledUnitBump M x) = 1 := by
  unfold scaledUnitBump
  rw [integral_const_mul, Measure.integral_comp_div, integral_primitiveCutoff,
    smul_eq_mul, abs_of_pos hM, mul_one, inv_mul_cancel₀ hM.ne']

/-- The mass correction `b`, with the unit bump scaled to the window. -/
def massBump (M : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (∫ z, g z) * scaledUnitBump M x

theorem contDiff_massBump (M : ℝ) (g : ℝ → ℝ) : ContDiff ℝ ∞ (massBump M g) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_primitiveCutoff.comp (contDiff_id.div_const M)))

theorem tsupport_massBump_subset {M : ℝ} (hM : 0 < M) (g : ℝ → ℝ) :
    tsupport (massBump M g) ⊆ Icc (-M) M := by
  exact (tsupport_mul_subset_right (f := fun _ => ∫ z, g z) (g := scaledUnitBump M)).trans
    (tsupport_scaledUnitBump_subset hM)

theorem integral_massBump {M : ℝ} (hM : 0 < M) (g : ℝ → ℝ) :
    (∫ x, massBump M g x) = ∫ x, g x := by
  unfold massBump
  rw [integral_const_mul, integral_scaledUnitBump hM, mul_one]

def zeroMeanPart (M : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g x - massBump M g x

private theorem zeroMeanPart_eq_zero_off_Icc {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hSupp : tsupport g ⊆ Icc (-M) M) {x : ℝ} (hx : x ∉ Icc (-M) M) : zeroMeanPart M g x = 0 := by
  rw [zeroMeanPart, image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h)),
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_massBump_subset hM g h)), sub_self]

private theorem integrable_zeroMeanPart {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) : Integrable (zeroMeanPart M g) := by
  apply (hg.sub (contDiff_massBump M g).continuous).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (K := Icc (-M) M) isCompact_Icc
    fun _ hx => not_not.mp (fun h => hx (zeroMeanPart_eq_zero_off_Icc hM hSupp h))

theorem integral_zeroMeanPart {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) : (∫ x, zeroMeanPart M g x) = 0 := by
  have hG : Integrable g := hg.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hSupp)
  have hB : Integrable (massBump M g) := (contDiff_massBump M g).continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_massBump_subset hM g))
  unfold zeroMeanPart
  rw [integral_sub hG hB, integral_massBump hM, sub_self]

/-- Integrating from the left endpoint gives the half-line primitive on the whole line. -/
def compactPrimitive (M : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (-M)..x, zeroMeanPart M g y

theorem compactPrimitive_eq_integral_Iic {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) (x : ℝ) :
    compactPrimitive M g x = ∫ y in Iic x, zeroMeanPart M g y := by
  have hInt := integrable_zeroMeanPart hM hg hSupp
  have hA : (∫ y in Iic (-M), zeroMeanPart M g y) = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hy =>
      zeroMeanPart_eq_zero_off_Icc hM hSupp fun h => (not_le_of_gt hy) h.1
  have h := intervalIntegral.integral_Iic_sub_Iic (a := -M) (b := x) hInt.integrableOn hInt.integrableOn
  rw [hA, sub_zero] at h
  exact h.symm

theorem compactPrimitive_eq_zero_off_Icc {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) {x : ℝ} (hx : x ∉ Icc (-M) M) : compactPrimitive M g x = 0 := by
  rw [compactPrimitive_eq_integral_Iic hM hg hSupp]
  by_cases hLeft : x < -M
  · exact setIntegral_eq_zero_of_forall_eq_zero fun _ hy =>
      zeroMeanPart_eq_zero_off_Icc hM hSupp fun h => (not_le_of_gt (hy.trans_lt hLeft)) h.1
  · have hRight : M < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hLeft, h⟩
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (integral_zeroMeanPart hM hg hSupp)
    exact fun _ hy => zeroMeanPart_eq_zero_off_Icc hM hSupp fun h => hy (h.2.trans hRight.le)

theorem tsupport_compactPrimitive_subset {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) : tsupport (compactPrimitive M g) ⊆ Icc (-M) M :=
  closure_minimal (fun _ hx => not_not.mp (fun h => hx (compactPrimitive_eq_zero_off_Icc hM hg hSupp h)))
    isClosed_Icc

theorem hasDerivAt_compactPrimitive (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (compactPrimitive M g) (zeroMeanPart M g x) x := by
  have h : Continuous (zeroMeanPart M g) := hg.sub (contDiff_massBump M g).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (-M) x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem deriv_compactPrimitive (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (compactPrimitive M g) = zeroMeanPart M g :=
  funext fun x => (hasDerivAt_compactPrimitive M hg x).deriv

theorem compactPrimitive_decomposition (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    g x = deriv (compactPrimitive M g) x + massBump M g x := by
  rw [deriv_compactPrimitive M hg, zeroMeanPart, sub_add_cancel]

theorem contDiff_compactPrimitive (M : ℝ) {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ (↑k + 1 : ℕ∞ω) (compactPrimitive M g) := by
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hasDerivAt_compactPrimitive M hg.continuous x).differentiableAt,
    fun h => ((WithTop.natCast_ne_top k) h).elim, ?_⟩
  rw [deriv_compactPrimitive M hg.continuous]
  exact hg.sub ((contDiff_massBump M g).of_le (by simp))

theorem abs_integral_le_of_supported {M B : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hSupp : tsupport g ⊆ Icc (-M) M) (hBound : ∀ x, |g x| ≤ B) :
    |∫ x, g x| ≤ 2 * M * B := by
  have hI : (∫ x in Icc (-M) M, g x) = ∫ x, g x := setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h))
  rw [← hI, ← Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const (f := g) (C := B)
    (μ := (volume : Measure ℝ)) (s := Icc (-M) M) isCompact_Icc.measure_lt_top
    (fun x _ => by simpa only [Real.norm_eq_abs] using hBound x)
  rw [Real.volume_real_Icc_of_le (by linarith only [hM])] at h
  exact h.trans_eq (by ring)

theorem abs_compactPrimitive_le {M B D : ℝ} (hM : 0 < M) {g : ℝ → ℝ} (hg : Continuous g)
    (hSupp : tsupport g ⊆ Icc (-M) M) (hG : ∀ x, |g x| ≤ B)
    (hB : ∀ x, |massBump M g x| ≤ D) (x : ℝ) :
    |compactPrimitive M g x| ≤ 2 * M * (B + D) := by
  have hBD : 0 ≤ B + D := add_nonneg ((abs_nonneg _).trans (hG 0)) ((abs_nonneg _).trans (hB 0))
  by_cases hx : x ∈ Icc (-M) M
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -M) (b := x) (C := B + D) (f := zeroMeanPart M g) (fun y _ => by
        rw [zeroMeanPart]
        exact (norm_sub_le _ _).trans
          (add_le_add (by simpa only [Real.norm_eq_abs] using hG y)
            (by simpa only [Real.norm_eq_abs] using hB y)))
    have hLen : |x - -M| ≤ 2 * M := by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith only [hx.2]
    rw [← Real.norm_eq_abs]
    exact h.trans ((mul_le_mul_of_nonneg_left hLen hBD).trans_eq (mul_comm _ _))
  · rw [compactPrimitive_eq_zero_off_Icc hM hg hSupp hx, abs_zero]
    positivity

theorem iteratedDeriv_massBump (j : ℕ) (M : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv j (massBump M g) x =
      ((∫ y, g y) * M⁻¹) * (M⁻¹ ^ j * iteratedDeriv j primitiveCutoff (x / M)) := by
  have hEq : massBump M g = fun y => ((∫ t, g t) * M⁻¹) * primitiveCutoff (M⁻¹ * y) := by
    funext y
    rw [massBump, scaledUnitBump, div_eq_inv_mul, mul_assoc]
  have hScale := iteratedDeriv_comp_const_mul (n := j) (f := primitiveCutoff)
    (contDiff_primitiveCutoff.of_le (by simp)) M⁻¹
  rw [hEq, iteratedDeriv_const_mul_field, hScale]
  simp only [div_eq_inv_mul]

/-- All fixed-order derivatives of the correction are uniformly bounded in `M ≥ 1`. -/
theorem exists_uniform_massBump_jet_bound (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {M B : ℝ} {g : ℝ → ℝ}, 1 ≤ M → tsupport g ⊆ Icc (-M) M →
      (∀ x, |g x| ≤ B) → ∀ j ≤ n, ∀ x, |iteratedDeriv j (massBump M g) x| ≤ A * B := by
  have hCompact (j : ℕ) : HasCompactSupport (iteratedDeriv j primitiveCutoff) := by
    induction j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact primitiveBump.hasCompactSupport_normed (μ := volume)
    | succ j h => rw [iteratedDeriv_succ]; exact h.deriv
  have hEach (j : Fin (n + 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv (j : ℕ) primitiveCutoff x| ≤ C := by
    obtain ⟨C, hC⟩ := (hCompact j).exists_bound_of_continuous
      (contDiff_primitiveCutoff.continuous_iteratedDeriv j (by simp))
    exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by simpa only [Real.norm_eq_abs] using hC x⟩
  choose C hC₀ hC using hEach
  let W := ∑ j : Fin (n + 1), C j
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hC₀ j
  refine ⟨2 * W, by positivity, ?_⟩
  intro M B g hM hSupp hBound j hj x
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hCb : |iteratedDeriv j primitiveCutoff (x / M)| ≤ W :=
    (hC i (x / M)).trans (Finset.single_le_sum (fun b _ => hC₀ b) (Finset.mem_univ i))
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hInv : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
  have hB : 0 ≤ B := (abs_nonneg _).trans (hBound 0)
  have hMass : |∫ y, g y| * M⁻¹ ≤ 2 * B := by
    calc
      _ ≤ (2 * M * B) * M⁻¹ := mul_le_mul_of_nonneg_right (abs_integral_le_of_supported hMpos hSupp hBound) hInv
      _ = (2 * B) * (M * M⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hMpos.ne', mul_one]
  have hFactor : M⁻¹ ^ j * |iteratedDeriv j primitiveCutoff (x / M)| ≤ W :=
    (mul_le_mul (pow_le_one₀ hInv (inv_le_one_of_one_le₀ hM)) hCb (abs_nonneg _) zero_le_one).trans_eq (one_mul W)
  rw [iteratedDeriv_massBump, abs_mul, abs_mul, abs_mul, abs_of_nonneg hInv, abs_of_nonneg (pow_nonneg hInv _)]
  exact (mul_le_mul hMass hFactor (by positivity) (by positivity)).trans_eq (by ring)

private theorem abs_sub_le_of_uniform_deriv_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {S σ : ℝ} (hS : 0 ≤ S) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hF : ∀ x, |f x| ≤ S) (hD : ∀ x, |deriv f x| ≤ S) (x y : ℝ) :
    |f x - f y| ≤ 2 * S * |x - y| ^ σ := by
  by_cases hNear : |x - y| ≤ 1
  · have hLip : |f x - f y| ≤ S * |x - y| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
        (fun z _ => hf z) (fun z _ => by simpa only [Real.norm_eq_abs] using hD z)
        convex_univ (mem_univ y) (mem_univ x)
    refine hLip.trans ((mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁) hS).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [hS]) (Real.rpow_nonneg (abs_nonneg _) _)
  · calc
      _ ≤ |f x| + |f y| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f x) (f y)
      _ ≤ 2 * S := (add_le_add (hF x) (hF y)).trans_eq (by ring)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hNear)) hσ₀)

/-- The derivative and Hölder bounds for `G` and `b` in Proposition C.1(b). The parameter `B`
bounds the value and derivative of `g` and the Hölder seminorm of its derivative. -/
theorem exists_uniform_compactPrimitive_holder_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {M B σ : ℝ} {g : ℝ → ℝ}, 1 ≤ M → 0 ≤ σ → σ ≤ 1 →
      ContDiff ℝ 1 g → tsupport g ⊆ Icc (-M) M →
      (∀ x, |g x| ≤ B) → (∀ x, |deriv g x| ≤ B) →
      (∀ x y, |deriv g x - deriv g y| ≤ B * |x - y| ^ σ) →
      ContDiff ℝ 2 (compactPrimitive M g) ∧
      (∀ j ≤ 2, ∀ x, |iteratedDeriv j (compactPrimitive M g) x| + |iteratedDeriv j (massBump M g) x| ≤
        C * (1 + M) * B) ∧
      ∀ x y, |iteratedDeriv 2 (compactPrimitive M g) x - iteratedDeriv 2 (compactPrimitive M g) y| +
        |iteratedDeriv 2 (massBump M g) x - iteratedDeriv 2 (massBump M g) y| ≤
        C * (1 + M) * B * |x - y| ^ σ := by
  obtain ⟨A, hA, hUniform⟩ := exists_uniform_massBump_jet_bound 3
  refine ⟨6 * (1 + A), by positivity, ?_⟩
  intro M B σ g hM hσ₀ hσ₁ hg hSupp hValue hDeriv hHolder
  let G := compactPrimitive M g
  let b := massBump M g
  let T := (1 + A) * B
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hB : 0 ≤ B := (abs_nonneg _).trans (hValue 0)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hBT : B ≤ T := by
    change B ≤ (1 + A) * B
    exact le_mul_of_one_le_left hB (le_add_of_nonneg_right hA)
  have hBump (j : ℕ) (hj : j ≤ 3) (x : ℝ) : |iteratedDeriv j b x| ≤ T :=
    (hUniform hM hSupp hValue j hj x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hB)
  have hb₀ (x : ℝ) : |b x| ≤ A * B := by
    simpa only [b, iteratedDeriv_zero] using hUniform hM hSupp hValue 0 (by norm_num) x
  have hb₁ (x : ℝ) : |deriv b x| ≤ A * B := by
    simpa only [b, iteratedDeriv_one] using hUniform hM hSupp hValue 1 (by norm_num) x
  have hG₁ (x : ℝ) : deriv G x = g x - b x := congrFun (deriv_compactPrimitive M hg.continuous) x
  have hG₂ (x : ℝ) : iteratedDeriv 2 G x = deriv g x - deriv b x := by
    have hDerivG : deriv G = fun z => g z - b z := funext hG₁
    change iteratedDeriv (1 + 1) G x = _
    rw [iteratedDeriv_succ', iteratedDeriv_one, hDerivG]
    exact deriv_sub (hg.differentiable_one x) ((contDiff_massBump M g).differentiable (by simp) x)
  have hGJet (j : ℕ) (hj : j ≤ 2) (x : ℝ) : |iteratedDeriv j G x| ≤ (2 * (1 + M)) * T := by
    have hJT : T ≤ (2 * (1 + M)) * T := le_mul_of_one_le_left hT (by linarith only [hM])
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [iteratedDeriv_zero]
      calc
        _ ≤ 2 * M * (B + A * B) := abs_compactPrimitive_le hMpos hg.continuous hSupp hValue hb₀ x
        _ = (2 * M) * T := by dsimp only [T]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT
    · rw [iteratedDeriv_one, hG₁]
      refine ((abs_sub _ _).trans ((add_le_add (hValue x) (hb₀ x)).trans_eq ?_)).trans hJT
      dsimp only [T]
      ring
    · rw [hG₂]
      refine ((abs_sub _ _).trans ((add_le_add (hDeriv x) (hb₁ x)).trans_eq ?_)).trans hJT
      dsimp only [T]
      ring
  have hBumpHolder (j : ℕ) (hj : j ≤ 2) (x y : ℝ) :
      |iteratedDeriv j b x - iteratedDeriv j b y| ≤ 2 * T * |x - y| ^ σ := by
    have hDiff : Differentiable ℝ (iteratedDeriv j b) :=
      (contDiff_massBump M g).differentiable_iteratedDeriv j
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
    have hSlope (z : ℝ) : |deriv (iteratedDeriv j b) z| ≤ T := by
      rw [← iteratedDeriv_succ]
      exact hBump (j + 1) (by omega) z
    exact abs_sub_le_of_uniform_deriv_bounds hDiff hT hσ₀ hσ₁ (hBump j (by omega)) hSlope x y
  have hGReg : ContDiff ℝ 2 G := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using contDiff_compactPrimitive M (k := 1) hg
  refine ⟨hGReg, ?_, ?_⟩
  · intro j hj x
    calc
      _ ≤ (2 * (1 + M)) * T + T := add_le_add (hGJet j hj x) (hBump j (by omega) x)
      _ = (2 * (1 + M) + 1) * T := by ring
      _ ≤ (6 * (1 + M)) * T := mul_le_mul_of_nonneg_right (by linarith only [hM]) hT
      _ = _ := by dsimp only [T]; ring
  · intro x y
    have hGHolder : |iteratedDeriv 2 G x - iteratedDeriv 2 G y| ≤ (3 * T) * |x - y| ^ σ := by
      rw [hG₂ x, hG₂ y, show deriv g x - deriv b x - (deriv g y - deriv b y) =
        (deriv g x - deriv g y) - (deriv b x - deriv b y) by ring]
      have hbH : |deriv b x - deriv b y| ≤ 2 * T * |x - y| ^ σ := by
        simpa only [iteratedDeriv_one] using hBumpHolder 1 (by norm_num) x y
      calc
        _ ≤ |deriv g x - deriv g y| + |deriv b x - deriv b y| := abs_sub _ _
        _ ≤ T * |x - y| ^ σ + 2 * T * |x - y| ^ σ :=
          add_le_add ((hHolder x y).trans (mul_le_mul_of_nonneg_right hBT (Real.rpow_nonneg (abs_nonneg _) _))) hbH
        _ = _ := by ring
    calc
      _ ≤ (3 * T) * |x - y| ^ σ + (2 * T) * |x - y| ^ σ := add_le_add hGHolder (hBumpHolder 2 le_rfl x y)
      _ = (5 * T) * |x - y| ^ σ := by ring
      _ ≤ ((6 * (1 + M)) * T) * |x - y| ^ σ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hM]) hT) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := by dsimp only [T]; ring

end

end DropFormation.Manuscript.AppC.Prop01CompactPrimitive
