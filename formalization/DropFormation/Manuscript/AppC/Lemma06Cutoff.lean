import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The cutoff graph and radius coordinates in Lemma C.6

The truncated graph agrees with the moving profile through the half-window
and with its central radius outside the cutoff. The radius coordinates used
for tube decay and the smaller traction estimates refer to this same graph.
-/

namespace DropFormation.Manuscript.AppC.Lemma06Cutoff

open Set
open scoped ContDiff Topology
open Lemma02RampCancellation Lemma02RadiusSlab

/-- A smooth cutoff equal to one on `[-1/2,1/2]` and supported in `(-1,1)`. -/
noncomputable def windowBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

theorem windowBump_tsupport_subset : tsupport (windowBump : ℝ → ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
  rw [windowBump.tsupport_eq]
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
  change |z| ≤ (3 / 4 : ℝ) at hz
  exact ⟨by linarith only [(abs_le.mp hz).1], by linarith only [(abs_le.mp hz).2]⟩

/-- The cutoff at the moving-window length. -/
noncomputable def windowCutoff (M z : ℝ) : ℝ := windowBump (z / M)

theorem contDiff_windowCutoff (M : ℝ) {n : ℕ∞} : ContDiff ℝ n (windowCutoff M) := by
  change ContDiff ℝ n ((windowBump : ℝ → ℝ) ∘ fun z : ℝ => z / M)
  exact windowBump.contDiff.comp (contDiff_id.div_const M)

theorem windowCutoff_mem_Icc (M z : ℝ) : windowCutoff M z ∈ Icc (0 : ℝ) 1 :=
  ⟨windowBump.nonneg, windowBump.le_one⟩

theorem windowCutoff_eq_one {M z : ℝ} (hM : 0 < M) (hz : |z| ≤ M / 2) :
    windowCutoff M z = 1 := by
  apply windowBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM,
    div_le_iff₀ hM]
  change |z| ≤ (1 / 2 : ℝ) * M
  linarith only [hz]

theorem windowCutoff_eq_zero {M z : ℝ} (hM : 0 < M) (hz : (3 / 4 : ℝ) * M ≤ |z|) :
    windowCutoff M z = 0 := by
  apply windowBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM, le_div_iff₀ hM]
  exact hz

/-- The graph (b^\sharp=R+\chi_M(b-R)) at a fixed window time, with (R=b(0)). -/
noncomputable def localizedRadius (M : ℝ) (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  b 0 + windowCutoff M z * (b z - b 0)

theorem localizedRadius_eq_inner {M : ℝ} (hM : 0 < M) (b : ℝ → ℝ) {z : ℝ}
    (hz : |z| ≤ M / 2) : localizedRadius M b z = b z := by
  rw [localizedRadius, windowCutoff_eq_one hM hz, one_mul]
  ring

theorem localizedRadius_eq_center {M : ℝ} (hM : 0 < M) (b : ℝ → ℝ) {z : ℝ}
    (hz : (3 / 4 : ℝ) * M ≤ |z|) : localizedRadius M b z = b 0 := by
  simp only [localizedRadius, windowCutoff_eq_zero hM hz, zero_mul, add_zero]

theorem localizedRadius_zero (M : ℝ) (b : ℝ → ℝ) : localizedRadius M b 0 = b 0 := by
  simp [localizedRadius]

theorem localizedRadius_eventuallyEq {M : ℝ} (hM : 0 < M) (b : ℝ → ℝ) {z : ℝ}
    (hz : |z| < M / 2) : localizedRadius M b =ᶠ[𝓝 z] b := by
  have hNear : {x : ℝ | |x| < M / 2} ∈ 𝓝 z :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hz
  exact Filter.mem_of_superset hNear fun _ hx => localizedRadius_eq_inner hM b hx.le

theorem localizedRadius_deriv_eq_inner {M : ℝ} (hM : 0 < M) (b : ℝ → ℝ) {z : ℝ}
    (hz : |z| < M / 2) : deriv (localizedRadius M b) z = deriv b z :=
  (localizedRadius_eventuallyEq hM b hz).deriv_eq

theorem rampSlab_localizedRadius_eq {M : ℝ} (hM : 0 < M) (b : ℝ → ℝ) {J : Set ℝ}
    (hJ : ∀ z ∈ J, |z| ≤ M / 2) : rampSlab (localizedRadius M b) J = rampSlab b J := by
  ext x
  change (x 2 ∈ J ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < localizedRadius M b (x 2)) ↔
    (x 2 ∈ J ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2))
  by_cases hx : x 2 ∈ J
  · rw [localizedRadius_eq_inner hM b (hJ _ hx)]
  · simp [hx]

private theorem abs_sub_le_of_slope {b : ℝ → ℝ} {M ε : ℝ}
    (hDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ b z)
    (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε) {x y : ℝ}
    (hx : x ∈ Icc (-M) M) (hy : y ∈ Icc (-M) M) : |b y - b x| ≤ ε * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hDiff (fun z hz => by
      simpa only [Real.norm_eq_abs] using hSlope z hz) (convex_Icc (-M) M) hx hy

theorem abs_sub_center_le_of_slope {b : ℝ → ℝ} {M ε : ℝ} (hM : 0 ≤ M)
    (hDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ b z)
    (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε) {z : ℝ} (hz : z ∈ Icc (-M) M) :
    |b z - b 0| ≤ ε * |z| := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM, hM⟩
  simpa only [sub_zero] using abs_sub_le_of_slope hDiff hSlope h0 hz

/-- The central-radius bound holds on the whole line, and the change from
the original graph is at most the same amount on the window. -/
theorem localizedRadius_c0_bounds {b : ℝ → ℝ} {M ε : ℝ} (hM : 0 < M)
    (hDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ b z)
    (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε) :
    (∀ z, |localizedRadius M b z - b 0| ≤ M * ε) ∧
    ∀ z ∈ Icc (-M) M, |localizedRadius M b z - b z| ≤ M * ε := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM.le, hM.le⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hSlope 0 h0)
  have hWin (z : ℝ) (hz : z ∈ Icc (-M) M) : |b z - b 0| ≤ M * ε := by
    have hProduct := mul_le_mul_of_nonneg_left (abs_le.mpr hz) hε
    have hBound := (abs_sub_center_le_of_slope hM.le hDiff hSlope hz).trans hProduct
    simpa only [mul_comm ε M] using hBound
  constructor
  · intro z
    by_cases hz : z ∈ Icc (-M) M
    · have hCut := windowCutoff_mem_Icc M z
      rw [localizedRadius, add_sub_cancel_left, abs_mul, abs_of_nonneg hCut.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hCut.2).trans (hWin z hz)
    · have habs : M ≤ |z| := le_of_not_ge fun h => hz (abs_le.mp h)
      have hEq := localizedRadius_eq_center hM b ((by linarith only [hM] : (3 / 4 : ℝ) * M ≤ M).trans habs)
      simpa only [hEq, sub_self, abs_zero] using mul_nonneg hM.le hε
  · intro z hz
    have hCut := windowCutoff_mem_Icc M z
    rw [show localizedRadius M b z - b z = (windowCutoff M z - 1) * (b z - b 0) by
      unfold localizedRadius
      ring, abs_mul, abs_of_nonpos (sub_nonpos.mpr hCut.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hCut.1])).trans (hWin z hz)

/-- The cutoff graph retains the physical radius bounds throughout the line. -/
theorem localizedRadius_bounds {b : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hRadius : ∀ z ∈ Icc (-M) M, (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2) (z : ℝ) :
    (1 / 2 : ℝ) ≤ localizedRadius M b z ∧ localizedRadius M b z ≤ 2 := by
  have h0 := hRadius 0 ⟨neg_nonpos.mpr hM.le, hM.le⟩
  by_cases hz : z ∈ Icc (-M) M
  · have hCut := windowCutoff_mem_Icc M z
    have hRest : 0 ≤ 1 - windowCutoff M z := sub_nonneg.mpr hCut.2
    have hZ := hRadius z hz
    have hLower := add_le_add (mul_le_mul_of_nonneg_left h0.1 hRest)
      (mul_le_mul_of_nonneg_left hZ.1 hCut.1)
    have hUpper := add_le_add (mul_le_mul_of_nonneg_left h0.2 hRest)
      (mul_le_mul_of_nonneg_left hZ.2 hCut.1)
    have hConvex : localizedRadius M b z =
        (1 - windowCutoff M z) * b 0 + windowCutoff M z * b z := by
      unfold localizedRadius
      ring
    rw [hConvex]
    have hLowerCoeff : (1 - windowCutoff M z) * (1 / 2) + windowCutoff M z * (1 / 2) = 1 / 2 := by ring
    have hUpperCoeff : (1 - windowCutoff M z) * 2 + windowCutoff M z * 2 = 2 := by ring
    rw [hLowerCoeff] at hLower
    rw [hUpperCoeff] at hUpper
    exact ⟨hLower, hUpper⟩
  · have habs : M ≤ |z| := le_of_not_ge fun h => hz (abs_le.mp h)
    rw [localizedRadius_eq_center hM b ((by linarith only [hM] : (3 / 4 : ℝ) * M ≤ M).trans habs)]
    exact h0

/-- The discarded quarter-window in central-radius units has width at least `M/8`. -/
theorem discarded_width_in_radius_units {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hUpper : R ≤ 2) : M / 8 ≤ (M / 2 - M / 4) / R := by
  apply (le_div_iff₀ hR).2
  have h := mul_le_mul_of_nonneg_left hUpper (by positivity : 0 ≤ M / 8)
  linarith only [h]

/-- Every outer traction segment stays strictly inside the decay region. -/
theorem outer_segment_subset_decay_band {M ρ c z : ℝ} (hρ : ρ ≤ M / 4 - 5)
    (hc : |c| ≤ ρ) (hz : |z - c| ≤ 4) :
    |z| ≤ ρ + 4 ∧ |z| < M / 4 := by
  have hz' : |z| ≤ |z - c| + |c| := by simpa using abs_add_le (z - c) c
  exact ⟨by linarith only [hz', hz, hc], by linarith only [hz', hz, hc, hρ]⟩

/-- A segment of normalized half-length two has physical half-length at most four. -/
theorem normalized_outer_segment {R y : ℝ} (hR : 0 < R) (hUpper : R ≤ 2)
    (hy : |y| ≤ 2) (c : ℝ) : |c + R * y - c| ≤ 4 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hR]
  exact (mul_le_mul hUpper hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- Two points closer than `1/4` lie in the inner normalized segment centred at the first. -/
theorem close_pair_in_normalized_inner_segment {b : ℝ → ℝ} {x y : ℝ}
    (hLower : (1 / 2 : ℝ) ≤ b x) (hNear : |y - x| < 1 / 4) :
    |(y - x) / b x| < 1 := by
  have hR : 0 < b x := by linarith only [hLower]
  rw [abs_div, abs_of_pos hR, div_lt_one hR]
  linarith only [hNear, hLower]

/-- The exact radial change of scale cancels in the normalized first derivative. -/
theorem normalizedHeight_c1_bounds {b : ℝ → ℝ} {M ε c y : ℝ} (hR : 0 < b c)
    (hDiff : Differentiable ℝ b) (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε)
    (hc : c ∈ Icc (-M) M) (hy : c + b c * y ∈ Icc (-M) M) :
    |normalizedHeight b c y - 1| ≤ ε * |y| ∧ |deriv (normalizedHeight b c) y| ≤ ε := by
  refine ⟨?_, ?_⟩
  · have hDiffBound := abs_sub_le_of_slope (fun z _ => hDiff z) hSlope hc hy
    have hEq : normalizedHeight b c y - 1 = (b (c + b c * y) - b c) / b c := by
      unfold normalizedHeight
      rw [sub_div, div_self hR.ne']
    rw [hEq, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hR] at hDiffBound
    calc
      _ ≤ ε * (b c * |y|) := hDiffBound
      _ = ε * |y| * b c := by ring
  · rw [deriv_normalizedHeight hR.ne' hDiff]
    exact hSlope _ hy

/-- On each radius-scaled outer traction segment the physical points lie
in the prescribed collar and the normalized profile is within `4ε` in `C¹`. -/
theorem normalizedOuterSegment_c1 {b : ℝ → ℝ} {M ε ρ c y : ℝ}
    (hρ : ρ ≤ M / 4 - 5) (hc : |c| ≤ ρ) (hy : |y| ≤ 2) (hDiff : Differentiable ℝ b)
    (hRadius : ∀ z ∈ Icc (-M) M, (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2)
    (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε) :
    |c + b c * y| ≤ ρ + 4 ∧ |c + b c * y| < M / 4 ∧
      |normalizedHeight b c y - 1| + |deriv (normalizedHeight b c) y| ≤ 4 * ε := by
  have hM : 0 < M := by linarith only [hρ, hc, abs_nonneg c]
  have hcWin : c ∈ Icc (-M) M := abs_le.mp (by linarith only [hc, hρ, hM])
  have hR : 0 < b c := by linarith only [(hRadius c hcWin).1]
  obtain ⟨hCollar, hInner⟩ := outer_segment_subset_decay_band hρ hc
    (normalized_outer_segment hR (hRadius c hcWin).2 hy c)
  have hPoint : c + b c * y ∈ Icc (-M) M := abs_le.mp (by linarith only [hInner, hM])
  obtain ⟨hHeight, hDeriv⟩ := normalizedHeight_c1_bounds hR hDiff hSlope hcWin hPoint
  have hε := (abs_nonneg _).trans (hSlope c hcWin)
  have hPlus := mul_le_mul_of_nonneg_left hy hε
  exact ⟨hCollar, hInner, by linarith only [hHeight, hDeriv, hPlus, hε]⟩

/-- In central-radius coordinates the common half-window has the radius,
slope, and weighted curvature bounds used by Lemma C.2. -/
theorem normalizedHalfWindow_geometry {b : ℝ → ℝ} {M ε y : ℝ} (hM : 20 < M)
    (hSmall : M * ε ≤ 1 / 20) (hDiff : Differentiable ℝ b)
    (hDiff' : Differentiable ℝ (deriv b))
    (hRadius : ∀ z ∈ Icc (-M) M, (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2)
    (hSlope : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε)
    (hCurv : ∀ z ∈ Icc (-M) M, |deriv (deriv b) z| ≤ ε ^ 2)
    (hy : |y| ≤ (M / 2) / b 0) :
    ((9 / 10 : ℝ) ≤ normalizedHeight b 0 y ∧ normalizedHeight b 0 y ≤ 11 / 10) ∧
      |deriv (normalizedHeight b 0) y| ≤ 1 / 40 ∧
      |normalizedHeight b 0 y * deriv (deriv (normalizedHeight b 0)) y| ≤ 1 / 40 := by
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM₀, hM₀⟩
  have hR : 0 < b 0 := by linarith only [(hRadius 0 h0).1]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hSlope 0 h0)
  have hεsmall : ε ≤ 1 / 40 := by
    have hMul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ M by linarith only [hM]) hε
    linarith only [hMul, hSmall]
  let z := 0 + b 0 * y
  have hZHalf : |z| ≤ M / 2 := by
    dsimp only [z]
    rw [zero_add, abs_mul, abs_of_pos hR, mul_comm]
    exact (le_div_iff₀ hR).mp hy
  have hZ : z ∈ Icc (-M) M := abs_le.mp (hZHalf.trans (by linarith only [hM₀]))
  have hyM : |y| ≤ M := by
    apply hy.trans
    apply (div_le_iff₀ hR).2
    have hMul := mul_le_mul_of_nonneg_left (hRadius 0 h0).1 hM₀
    linarith only [hMul]
  obtain ⟨hNormHeight, hNormSlope⟩ := normalizedHeight_c1_bounds hR hDiff hSlope h0 hZ
  have hNear : |normalizedHeight b 0 y - 1| ≤ 1 / 20 := by
    have hMul := mul_le_mul_of_nonneg_left hyM hε
    calc
      _ ≤ ε * |y| := hNormHeight
      _ ≤ ε * M := hMul
      _ ≤ 1 / 20 := by rwa [mul_comm]
  refine ⟨⟨by linarith only [(abs_le.mp hNear).1], by linarith only [(abs_le.mp hNear).2]⟩,
    hNormSlope.trans hεsmall, ?_⟩
  have hCurvScale : normalizedHeight b 0 y * deriv (deriv (normalizedHeight b 0)) y =
      b z * deriv (deriv b) z := by
    rw [second_deriv_normalizedHeight hR.ne' hDiff hDiff', normalizedHeight]
    change (b z / b 0) * (b 0 * deriv (deriv b) z) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
  have hzPos : 0 < b z := by linarith only [(hRadius z hZ).1]
  rw [hCurvScale, abs_mul, abs_of_pos hzPos]
  calc
    _ ≤ 2 * ε ^ 2 := mul_le_mul (hRadius z hZ).2 (hCurv z hZ) (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 40 := by nlinarith only [hεsmall, mul_nonneg hε (sub_nonneg.mpr hεsmall)]

end DropFormation.Manuscript.AppC.Lemma06Cutoff
