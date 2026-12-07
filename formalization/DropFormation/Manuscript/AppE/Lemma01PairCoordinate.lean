import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Eulerian frame coordinate in the pair limit

The volume-label map is obtained by integrating the square of the relative
height. Its displacement is at most cubic in the frame radius. Uniform local
second derivative bounds give the quadratic cancellation at the origin.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairCoordinate

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- The rescaled volume label of the point at Eulerian displacement `w`. -/
def frameLabel (x ρ : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  x + ρ * ∫ v in 0..w, h v ^ (2 : ℕ)

@[simp] theorem frameLabel_zero (x ρ : ℝ) (h : ℝ → ℝ) : frameLabel x ρ h 0 = x := by
  simp [frameLabel]

theorem hasDerivAt_frameLabel {x ρ w : ℝ} {h : ℝ → ℝ} (hh : Continuous h) :
    HasDerivAt (frameLabel x ρ h) (ρ * h w ^ (2 : ℕ)) w :=
  ((intervalIntegral.integral_hasDerivAt_right ((hh.pow 2).intervalIntegrable 0 w)
    ((hh.pow 2).stronglyMeasurableAtFilter volume (𝓝 w))
    (hh.pow 2).continuousAt).const_mul ρ).const_add x

theorem frameLabel_sub_linear_le {x ρ r w B : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hNear : ∀ v ∈ uIcc 0 w, |h v ^ (2 : ℕ) - 1| ≤ B) :
    |frameLabel x ρ h w - (x + r * w)| ≤ (|ρ| * B + |ρ - r|) * |w| := by
  let I := ∫ v in 0..w, h v ^ (2 : ℕ)
  have hDiff : I - w = ∫ v in 0..w, h v ^ (2 : ℕ) - 1 := by
    have hInt : IntervalIntegrable (fun v : ℝ => h v ^ (2 : ℕ)) volume 0 w :=
      (hh.pow 2).intervalIntegrable 0 w
    rw [intervalIntegral.integral_sub hInt (intervalIntegrable_const (c := (1 : ℝ)))]
    simp only [I, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hI : |I - w| ≤ B * |w| := by
    rw [hDiff]
    simpa only [Real.norm_eq_abs, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v => h v ^ (2 : ℕ) - 1) (a := (0 : ℝ)) (b := w) (C := B)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hNear v (uIoc_subset_uIcc hv))
  calc
    _ = |ρ * (I - w) + (ρ - r) * w| := by congr 1; simp only [frameLabel, I]; ring
    _ ≤ |ρ| * |I - w| + |ρ - r| * |w| := by simpa only [abs_mul] using abs_add_le (ρ * (I - w)) ((ρ - r) * w)
    _ ≤ |ρ| * (B * |w|) + |ρ - r| * |w| :=
      add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg ρ)) le_rfl
    _ = _ := by ring

/-- On every fixed bounded frame segment the actual label map converges to its linearization. -/
theorem tendstoUniformlyOn_frameLabel {ι X : Type*} {l : Filter ι} {S : Set X}
    {x r : X → ℝ} {ρ : ι → X → ℝ} {h : ι → X → ℝ → ℝ} {B : ι → ℝ} {M w : ℝ}
    (hM : 0 ≤ M)
    (hh : ∀ n z, z ∈ S → Continuous (h n z))
    (hBound : ∀ᶠ n in l, ∀ z ∈ S, |ρ n z| ≤ M)
    (hNear : ∀ᶠ n in l, ∀ z ∈ S, ∀ v ∈ uIcc 0 w, |h n z v ^ (2 : ℕ) - 1| ≤ B n)
    (hB : Tendsto B l (𝓝 0)) (hρ : TendstoUniformlyOn ρ r l S) :
    TendstoUniformlyOn (fun n z => frameLabel (x z) (ρ n z) (h n z) w)
      (fun z => x z + r z * w) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD : 0 < 2 * (M + 1) * (|w| + 1) := by positivity
  let η := ε / (2 * (M + 1) * (|w| + 1))
  have hη : 0 < η := div_pos hε hD
  filter_upwards [hBound, hNear, (Metric.tendsto_nhds.mp hB η hη),
    Metric.tendstoUniformlyOn_iff.mp hρ η hη] with n hbound hnear hB' hρ' z hz
  rw [dist_comm, Real.dist_eq]
  have hρ₀ : |ρ n z - r z| < η := by
    simpa only [Real.dist_eq, abs_sub_comm] using hρ' z hz
  have hB₀ : B n < η := (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hB')
  have hBnonnegative : 0 ≤ B n := (abs_nonneg _).trans (hnear z hz 0 left_mem_uIcc)
  have hProd : 0 ≤ M * η + η := by positivity
  calc
    _ ≤ (|ρ n z| * B n + |ρ n z - r z|) * |w| :=
      frameLabel_sub_linear_le (hh n z hz) (hnear z hz)
    _ ≤ (M * η + η) * |w| := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul (hbound z hz) hB₀.le hBnonnegative hM) hρ₀.le) (abs_nonneg _)
    _ ≤ (M * η + η) * (|w| + 1) := mul_le_mul_of_nonneg_left (by linarith) hProd
    _ = ε / 2 := by
      dsimp only [η]
      have hM₀ : M + 1 ≠ 0 := by positivity
      have hw₀ : |w| + 1 ≠ 0 := by positivity
      field_simp [hM₀, hw₀]
    _ < ε := by linarith

/-- The global slope bound and unit height at the centre give the height bound on the whole lift. -/
theorem frameHeight_le_of_slope {h h' : ℝ → ℝ} (hzero : h 0 = 1)
    (hDeriv : ∀ w, HasDerivAt h (h' w) w) (hSlope : ∀ w, |h' w| ≤ 1) (w : ℝ) :
    |h w| ≤ 1 + |w| := by
  have hDiff : |h w - 1| ≤ |w| := by
    have hL := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hDeriv v).hasDerivWithinAt)
      (fun v _ => by simpa only [Real.norm_eq_abs] using hSlope v)
      (mem_univ (0 : ℝ)) (mem_univ w)
    simpa only [Real.norm_eq_abs, hzero, sub_zero, one_mul] using hL
  calc
    _ = |(h w - 1) + 1| := congrArg abs (sub_add_cancel (h w) 1).symm
    _ ≤ |h w - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_one]; linarith only [hDiff]

/-- Slopes bounded by one give the cubic bound on the rescaled coordinate. -/
theorem frameLabel_displacement_le {x ρ w : ℝ} {h : ℝ → ℝ}
    (hHeight : ∀ v ∈ uIcc 0 w, |h v| ≤ 1 + |v|) :
    |frameLabel x ρ h w - x| ≤ |ρ| * (1 + |w|) ^ (3 : ℕ) := by
  have hSize (v : ℝ) (hv : v ∈ uIcc 0 w) : |v| ≤ |w| := by
    rcases le_total 0 w with hw | hw
    · rw [uIcc_of_le hw] at hv
      simpa only [abs_of_nonneg hv.1, abs_of_nonneg hw] using hv.2
    · rw [uIcc_of_ge hw] at hv
      rw [abs_of_nonpos hv.2, abs_of_nonpos hw]
      exact neg_le_neg hv.1
  have hI : |∫ v in 0..w, h v ^ (2 : ℕ)| ≤ (1 + |w|) ^ (2 : ℕ) * |w| := by
    simpa only [Real.norm_eq_abs, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v => h v ^ (2 : ℕ)) (a := (0 : ℝ)) (b := w) (C := (1 + |w|) ^ (2 : ℕ))
      (fun v hv => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hHeight v (uIoc_subset_uIcc hv)).trans
          (add_le_add le_rfl (hSize v (uIoc_subset_uIcc hv)))) _)
  rw [frameLabel, add_sub_cancel_left, abs_mul]
  refine mul_le_mul_of_nonneg_left (hI.trans ?_) (abs_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- The global height-power estimate gives the polynomial bound of the centered profile on its lift. -/
theorem centeredProfile_polynomial {f f' h : ℝ → ℝ} {A C δ κ ω b : ℝ} {p : ℕ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) (hb : b ∈ Icc (0 : ℝ) 1)
    (hExp : 0 ≤ ω * κ - 3) (hp : (ω * κ - 3) / δ ≤ (p : ℝ))
    (h0 : f 0 = 0) (hH : ∀ y, 0 < h y) (hDeriv : ∀ y, HasDerivAt f (f' y) y)
    (hHeight : ∀ y, h y ^ δ ≤ A * (1 + b * |y|))
    (hBound : ∀ y, |f' y| ≤ C * h y ^ (ω * κ - 3)) (y : ℝ) :
    |f y| ≤ (C * A ^ p) * (1 + |y|) ^ (p + 1) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hHpow (z : ℝ) : h z ^ δ ≤ A * (1 + |z|) := (hHeight z).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg z) hb.2)) hA₀)
  have hPoint (z : ℝ) : |f' z| ≤ (C * A ^ p) * (1 + |z|) ^ p := by
    rw [mul_assoc]
    refine (hBound z).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have heq : h z ^ (ω * κ - 3) = (h z ^ δ) ^ ((ω * κ - 3) / δ) := by
      rw [← Real.rpow_mul (hH z).le, mul_div_cancel₀ _ hδ.ne']
    rw [heq]
    have hPos : 0 ≤ (ω * κ - 3) / δ := div_nonneg hExp hδ.le
    have hOne : 1 ≤ A * (1 + |z|) := one_le_mul_of_one_le_of_one_le hA
      (le_add_of_nonneg_right (abs_nonneg z))
    calc
      _ ≤ (A * (1 + |z|)) ^ ((ω * κ - 3) / δ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hH z).le _) (hHpow z) hPos
      _ ≤ (A * (1 + |z|)) ^ (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hOne hp
      _ = _ := by rw [Real.rpow_natCast, mul_pow]
  have hNorm (z : ℝ) (hz : z ∈ uIcc 0 y) : |z| ≤ |y| := by
    rcases le_total 0 y with hy | hy
    · rw [uIcc_of_le hy] at hz
      simpa only [abs_of_nonneg hz.1, abs_of_nonneg hy] using hz.2
    · rw [uIcc_of_ge hy] at hz
      simpa only [abs_of_nonpos hz.2, abs_of_nonpos hy] using neg_le_neg hz.1
  have hLip := (convex_uIcc (𝕜 := ℝ) 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hDeriv z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hPoint z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hNorm z hz)) _) (by positivity)))
    left_mem_uIcc right_mem_uIcc
  calc
    _ ≤ ((C * A ^ p) * (1 + |y|) ^ p) * |y| := by
      simpa only [Real.norm_eq_abs, h0, sub_zero] using hLip
    _ ≤ ((C * A ^ p) * (1 + |y|) ^ p) * (1 + |y|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [pow_succ, mul_assoc]

/-- The symmetric difference kills the first derivative. -/
theorem symmetricDifference_quadratic_bound {f f₁ f₂ : ℝ → ℝ} {w M : ℝ}
    (hf₁ : ∀ v ∈ Icc (-|w|) |w|, HasDerivAt f (f₁ v) v)
    (hf₂ : ∀ v ∈ Icc (-|w|) |w|, HasDerivAt f₁ (f₂ v) v)
    (hM : ∀ v ∈ Icc (-|w|) |w|, |f₂ v| ≤ M) :
    |f w + f (-w) - 2 * f 0| ≤ 2 * M * w ^ (2 : ℕ) := by
  by_cases hw : w = 0
  · subst w
    simp only [neg_zero, ← two_mul, sub_self, abs_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact le_rfl
  let a := |w|
  have ha : 0 < a := abs_pos.mpr hw
  have I₁ : Icc 0 a ⊆ Icc (-a) a := Icc_subset_Icc_left (neg_nonpos.mpr ha.le)
  have I₂ : Icc (-a) 0 ⊆ Icc (-a) a := Icc_subset_Icc_right ha.le
  obtain ⟨u, hu, huEq⟩ := exists_hasDerivAt_eq_slope f f₁ ha
    (fun v hv => (hf₁ v (I₁ hv)).continuousAt.continuousWithinAt)
    (fun v hv => hf₁ v (I₁ (Ioo_subset_Icc_self hv)))
  obtain ⟨v, hv, hvEq⟩ := exists_hasDerivAt_eq_slope f f₁ (neg_neg_of_pos ha)
    (fun z hz => (hf₁ z (I₂ hz)).continuousAt.continuousWithinAt)
    (fun z hz => hf₁ z (I₂ (Ioo_subset_Icc_self hz)))
  rw [sub_zero] at huEq
  rw [zero_sub, neg_neg] at hvEq
  have hDiff : f a + f (-a) - 2 * f 0 = a * (f₁ u - f₁ v) := by
    rw [huEq, hvEq]
    field_simp [ha.ne']
    ring
  have hLip := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f₁) (f' := f₂) (fun z hz => (hf₂ z hz).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hM z hz)
    (I₂ (Ioo_subset_Icc_self hv)) (I₁ (Ioo_subset_Icc_self hu))
  have hUV : |u - v| ≤ 2 * a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hv.2.le.trans hu.1.le))]
    linarith only [hu.2, hv.1]
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨neg_nonpos.mpr ha.le, ha.le⟩)
  have hSymm : f w + f (-w) = f a + f (-a) := by
    rcases le_total 0 w with h | h
    · simp only [a, abs_of_nonneg h]
    · simp only [a, abs_of_nonpos h, neg_neg, add_comm]
  rw [hSymm, hDiff, abs_mul, abs_of_pos ha]
  have hA2 : a ^ (2 : ℕ) = w ^ (2 : ℕ) := sq_abs _
  calc
    _ ≤ a * (M * |u - v|) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hLip) ha.le
    _ ≤ a * (M * (2 * a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUV hM₀) ha.le
    _ = _ := by rw [← hA2]; ring

/-- Pulling the profile back to the actual nonlinear frame preserves quadratic cancellation. -/
theorem frame_symmetricDifference_quadratic {f f₁ f₂ h h₁ : ℝ → ℝ} {x ρ w M : ℝ}
    (hh : Continuous h) (hh₁ : ∀ v ∈ Icc (-|w|) |w|, HasDerivAt h (h₁ v) v)
    (hf : ∀ s : ℝ, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s : ℝ, HasDerivAt f₁ (f₂ s) s)
    (hM : ∀ v ∈ Icc (-|w|) |w|,
      |f₂ (frameLabel x ρ h v) * (ρ * h v ^ (2 : ℕ)) ^ (2 : ℕ) +
        f₁ (frameLabel x ρ h v) * (2 * ρ * h v * h₁ v)| ≤ M) :
    |f (frameLabel x ρ h w) + f (frameLabel x ρ h (-w)) - 2 * f x| ≤ 2 * M * w ^ (2 : ℕ) := by
  let Y := frameLabel x ρ h
  let F := f ∘ Y
  let F₁ (v : ℝ) := f₁ (Y v) * (ρ * h v ^ (2 : ℕ))
  let F₂ (v : ℝ) := f₂ (Y v) * (ρ * h v ^ (2 : ℕ)) ^ (2 : ℕ) +
    f₁ (Y v) * (2 * ρ * h v * h₁ v)
  have hF (v : ℝ) : HasDerivAt F (F₁ v) v :=
    (hf (Y v)).comp v (hasDerivAt_frameLabel hh)
  have hF₁ (v : ℝ) (hv : v ∈ Icc (-|w|) |w|) : HasDerivAt F₁ (F₂ v) v := by
    have hPow := ((hh₁ v hv).pow 2).const_mul ρ
    refine (((hf₁ (Y v)).comp v (hasDerivAt_frameLabel hh)).mul hPow).congr_deriv ?_
    norm_num [F₂, Y]
    ring
  simpa only [F, Function.comp_apply, Y, frameLabel_zero] using
    symmetricDifference_quadratic_bound (fun v _ => hF v) hF₁ hM

/-- The frame map only triples the degree of polynomial growth of a profile. -/
theorem frame_symmetricDifference_polynomial {f h : ℝ → ℝ} {x ρ A w : ℝ} {p : ℕ}
    (hA : 0 ≤ A) (hHeight : ∀ v : ℝ, |h v| ≤ 1 + |v|)
    (hf : ∀ s : ℝ, |f s| ≤ A * (1 + |s|) ^ p) :
    |f (frameLabel x ρ h w) + f (frameLabel x ρ h (-w)) - 2 * f x| ≤
      (4 * A * (1 + |x| + |ρ|) ^ p) * (1 + |w|) ^ (3 * p) := by
  let B := 1 + |x| + |ρ|
  let P (v : ℝ) := (1 + |v|) ^ (3 : ℕ)
  have hY (v : ℝ) : 1 + |frameLabel x ρ h v| ≤ B * P v := by
    have hDisp := frameLabel_displacement_le (x := x) (ρ := ρ) (w := v) (fun u _ => hHeight u)
    have hP : 1 ≤ P v := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have hTriangle : |frameLabel x ρ h v| ≤ |x| + |frameLabel x ρ h v - x| := by
      calc
        _ = |x + (frameLabel x ρ h v - x)| := congrArg abs (by ring)
        _ ≤ _ := abs_add_le _ _
    calc
      _ ≤ 1 + |x| + |ρ| * P v := by linarith only [hTriangle, hDisp]
      _ ≤ (1 + |x|) * P v + |ρ| * P v := add_le_add
        (le_mul_of_one_le_right (by positivity) hP) le_rfl
      _ = _ := by dsimp only [B]; ring
  have hValue (v : ℝ) : |f (frameLabel x ρ h v)| ≤ (A * B ^ p) * (1 + |v|) ^ (3 * p) := by
    calc
      _ ≤ A * (1 + |frameLabel x ρ h v|) ^ p := hf _
      _ ≤ A * (B * P v) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hY v) _) hA
      _ = _ := by dsimp only [P]; rw [mul_pow, mul_assoc, ← pow_mul]
  let C := (A * B ^ p) * (1 + |w|) ^ (3 * p)
  have hPos : |f (frameLabel x ρ h w)| ≤ C := hValue w
  have hNeg : |f (frameLabel x ρ h (-w))| ≤ C := by simpa only [C, abs_neg] using hValue (-w)
  have hCenter : |f x| ≤ C := by
    calc
      _ ≤ A * (1 + |x|) ^ p := hf x
      _ ≤ A * B ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg _)) _) hA
      _ ≤ C := le_mul_of_one_le_right (by dsimp only [B]; positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  calc
    _ ≤ |f (frameLabel x ρ h w)| + |f (frameLabel x ρ h (-w))| + 2 * |f x| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * C := by linarith only [hPos, hNeg, hCenter]
    _ = _ := by dsimp only [C, B]; ring

/-- Uniform convergence of the frame maps and profiles gives uniform convergence of their pullbacks. -/
theorem tendstoUniformlyOn_profile_in_frame {ι X W : Type*} [PseudoMetricSpace W]
    {l : Filter ι} {S : Set X} {C : Set W} {Y : ι → X → W} {y : X → W}
    {F : ι → W → ℝ} {f : W → ℝ} (hC : IsCompact C) (hf : ContinuousOn f C)
    (hYmem : ∀ᶠ n in l, ∀ x ∈ S, Y n x ∈ C) (hymem : ∀ x ∈ S, y x ∈ C)
    (hY : TendstoUniformlyOn Y y l S) (hF : TendstoUniformlyOn F f l C) :
    TendstoUniformlyOn (fun n x => F n (Y n x)) (fun x => f (y x)) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hHalf := half_pos hε
  obtain ⟨δ, hδ, hClose⟩ :=
    (Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hf)) (ε / 2) hHalf
  filter_upwards [hYmem, Metric.tendstoUniformlyOn_iff.mp hY δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hF (ε / 2) hHalf] with n hmem hY' hF' x hx
  have h₁ := hClose (y x) (hymem x hx) (Y n x) (hmem x hx) (hY' x hx)
  have h₂ := hF' (Y n x) (hmem x hx)
  exact (dist_triangle (f (y x)) (f (Y n x)) (F n (Y n x))).trans_lt (by linarith only [h₁, h₂])

end

end DropFormation.Manuscript.AppE.Lemma01PairCoordinate
