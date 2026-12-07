import DropFormation.Manuscript.AppF.Lemma06Stationary

/-!
# The normalized signed-chart Taylor factor

The reference formula (boot:chart-quotient) applies Taylor's theorem to
the squared height coordinate. Its factor also splits into the Taylor
factor of the normalized height and a smooth power of the translated
height. The curvature normalization sets the factor at the center to one.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01SignedChartFactor

open Set Similarity
open scoped ContDiff Topology
open Lemma06ChartLimit (signedChart signedChart_eq_displacement_mul_sqrt
  hasDerivAt_signedChart_normalized_at_minimum)
open Lemma06Taylor (weightedQuadraticFactor weightedQuadraticFactor_same
  continuous_weightedQuadraticFactor sub_eq_sq_mul_weightedQuadraticFactor)

/-- The smooth factor in the height coordinate after extracting the square root. -/
def heightRootFactor (δ u : ℝ) : ℝ :=
  (u + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)

theorem heightCoordinate_div_sqrt_eq_heightRootFactor (δ : ℝ) {u : ℝ} (hu : 1 < u) :
    heightCoordinate δ u / Real.sqrt (u - 1) = heightRootFactor δ u := by
  unfold heightCoordinate heightRootFactor
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (sub_pos.mpr hu)).ne'

theorem contDiffAt_heightRootFactor {δ u : ℝ} {n : ℕ∞ω} (hu : 0 < u + (2 * δ - 1)) :
    ContDiffAt ℝ n (heightRootFactor δ) u :=
  (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hu.ne'

private theorem heightRootFactor_pos {δ u : ℝ} (hu : 0 < u + (2 * δ - 1)) :
    0 < heightRootFactor δ u :=
  Real.rpow_pos_of_pos hu _

private theorem heightRootFactor_sq {δ u : ℝ} (hu : 0 < u + (2 * δ - 1)) :
    heightRootFactor δ u ^ 2 = (u + (2 * δ - 1)) ^ (2 * δ - 1) := by
  unfold heightRootFactor
  rw [pow_two, ← Real.rpow_add hu]
  congr 1
  ring

/-- The squared height coordinate in the displacement variable normalized by the curvature scale. -/
def normalizedChartSquare (δ : ℝ) (X : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (X ζ - 1) * (X ζ + (2 * δ - 1)) ^ (2 * δ - 1)

/-- The extension of the normalized squared chart divided by the squared displacement. -/
def normalizedChartSquareTaylorFactor (δ : ℝ) (X : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  weightedQuadraticFactor (deriv (deriv (normalizedChartSquare δ X))) 0 ζ

theorem signedChart_eq_mul_sqrt_heightTaylorFactor {δ : ℝ} {X : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) (ζ : ℝ) :
    signedChart δ 0 (X ζ) ζ =
      ζ * (Real.sqrt (weightedQuadraticFactor (deriv (deriv X)) 0 ζ) *
        heightRootFactor δ (X ζ)) := by
  simpa only [sub_zero, heightRootFactor] using
    (signedChart_eq_displacement_mul_sqrt (δ := δ) hX hMin hCritical ζ)

theorem contDiff_normalizedChartSquare {δ : ℝ} {X : ℝ → ℝ} {n : ℕ∞ω}
    (hδ : 2 < δ) (hX : ContDiff ℝ n X) (hHeight : ∀ ζ, 1 ≤ X ζ) :
    ContDiff ℝ n (normalizedChartSquare δ X) := by
  unfold normalizedChartSquare
  apply (hX.sub contDiff_const).mul
  apply contDiff_iff_contDiffAt.mpr
  intro ζ
  have hb : 0 < X ζ + (2 * δ - 1) := by linarith only [hHeight ζ, hδ]
  exact (hX.contDiffAt.add contDiffAt_const).rpow_const_of_ne hb.ne'

private theorem normalizedChartSquare_critical {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) :
    deriv (normalizedChartSquare δ X) 0 = 0 := by
  have hDX : HasDerivAt X 0 0 := by
    simpa only [hCritical] using (hX.differentiable (by norm_num) 0).hasDerivAt
  have hb : 0 < X 0 + (2 * δ - 1) := by linarith only [hδ, hMin]
  have hPart := (hDX.add_const (2 * δ - 1)).rpow_const
    (p := 2 * δ - 1) (Or.inl hb.ne')
  change deriv (fun z : ℝ => (X z - 1) * (X z + (2 * δ - 1)) ^ (2 * δ - 1)) 0 = 0
  simpa [Pi.mul_def, hMin] using
    ((hDX.sub_const 1).mul hPart).deriv

/-- Taylor integration gives the squared chart exactly, including at zero. -/
theorem normalizedChartSquare_eq_sq_mul_factor {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) (ζ : ℝ) :
    normalizedChartSquare δ X ζ = ζ ^ 2 * normalizedChartSquareTaylorFactor δ X ζ := by
  have h0 : normalizedChartSquare δ X 0 = 0 := by
    simp only [normalizedChartSquare, hMin, sub_self, zero_mul]
  simpa only [normalizedChartSquareTaylorFactor, h0, sub_zero] using
    (sub_eq_sq_mul_weightedQuadraticFactor (contDiff_normalizedChartSquare hδ hX hHeight)
      (normalizedChartSquare_critical hδ hX hMin hCritical) ζ)

/-- Away from the center the integral factor is the divided square. -/
theorem normalizedChartSquareTaylorFactor_eq_div {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) {ζ : ℝ} (hζ : ζ ≠ 0) :
    normalizedChartSquareTaylorFactor δ X ζ = normalizedChartSquare δ X ζ / ζ ^ 2 := by
  apply (eq_div_iff (pow_ne_zero 2 hζ)).2
  rw [mul_comm]
  exact (normalizedChartSquare_eq_sq_mul_factor hδ hX hHeight hMin hCritical ζ).symm

/-- The integral extension of the squared chart quotient is continuous through the center. -/
theorem continuous_normalizedChartSquareTaylorFactor {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ) :
    Continuous (normalizedChartSquareTaylorFactor δ X) :=
  continuous_weightedQuadraticFactor
    (contDiff_normalizedChartSquare hδ hX hHeight).deriv'.continuous_deriv_one 0

/-- The fused Taylor factor from (boot:chart-quotient) agrees with the height
Taylor factor times the smooth power. Continuity gives the equality also at zero. -/
theorem normalizedChartSquareTaylorFactor_eq_heightTaylorFactor {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) :
    normalizedChartSquareTaylorFactor δ X = fun ζ =>
      weightedQuadraticFactor (deriv (deriv X)) 0 ζ *
        (X ζ + (2 * δ - 1)) ^ (2 * δ - 1) := by
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    (continuous_normalizedChartSquareTaylorFactor hδ hX hHeight)
  · exact (continuous_weightedQuadraticFactor hX.deriv'.continuous_deriv_one 0).mul
      ((Real.continuous_rpow_const (by linarith only [hδ] : 0 ≤ 2 * δ - 1)).comp
        (hX.continuous.add continuous_const))
  · intro ζ hζ
    have hNe : ζ ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hζ
    have hXFactor : X ζ - 1 = ζ ^ 2 * weightedQuadraticFactor (deriv (deriv X)) 0 ζ := by
      simpa only [hMin, sub_zero] using sub_eq_sq_mul_weightedQuadraticFactor hX hCritical ζ
    apply mul_left_cancel₀ (pow_ne_zero 2 hNe)
    calc
      _ = normalizedChartSquare δ X ζ :=
        (normalizedChartSquare_eq_sq_mul_factor hδ hX hHeight hMin hCritical ζ).symm
      _ = _ := by rw [normalizedChartSquare, hXFactor, mul_assoc]

/-- The signed chart equals the displacement times the square root of the
Taylor integral of its squared height coordinate. -/
theorem signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) (ζ : ℝ) :
    signedChart δ 0 (X ζ) ζ = ζ * Real.sqrt (normalizedChartSquareTaylorFactor δ X ζ) := by
  have hb : 0 < X ζ + (2 * δ - 1) := by linarith only [hHeight ζ, hδ]
  have hFactor := congrFun
    (normalizedChartSquareTaylorFactor_eq_heightTaylorFactor hδ hX hHeight hMin hCritical) ζ
  rw [hFactor, Real.sqrt_mul' _ (Real.rpow_nonneg hb.le _),
    ← heightRootFactor_sq hb, Real.sqrt_sq (heightRootFactor_pos hb).le]
  exact signedChart_eq_mul_sqrt_heightTaylorFactor hX hMin hCritical ζ

/-- The Taylor factor is one at the center for the manuscript's curvature normalization. -/
theorem normalizedChartSquareTaylorFactor_at_zero {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0)
    (hCurvature : deriv (deriv X) 0 = deriv (deriv (profile δ hδ)) 0) :
    normalizedChartSquareTaylorFactor δ X 0 = 1 := by
  have hb : 0 < 1 + (2 * δ - 1) := by linarith only [hδ]
  rw [normalizedChartSquareTaylorFactor_eq_heightTaylorFactor hδ hX hHeight hMin hCritical]
  dsimp only
  rw [weightedQuadraticFactor_same, hMin, hCurvature, profile_curvature,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_add hb,
    neg_add_cancel, Real.rpow_zero]

/-- At each point above the minimum, the squared chart and its Taylor
factor are strictly positive. This includes the two endpoints of the neck. -/
theorem normalizedChartSquareTaylorFactor_pos_of_one_lt {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0) {ζ : ℝ} (hAbove : 1 < X ζ) :
    0 < normalizedChartSquareTaylorFactor δ X ζ := by
  have hb : 0 < X ζ + (2 * δ - 1) := by linarith only [hAbove, hδ]
  have hPos : 0 < normalizedChartSquare δ X ζ :=
    mul_pos (sub_pos.mpr hAbove) (Real.rpow_pos_of_pos hb _)
  rw [normalizedChartSquare_eq_sq_mul_factor hδ hX hHeight hMin hCritical] at hPos
  exact pos_of_mul_pos_right hPos (sq_nonneg ζ)

/-- Positivity of the normalized chart factor throughout the closed neck. -/
theorem normalizedChartSquareTaylorFactor_pos_on {δ : ℝ} {X : ℝ → ℝ} {K : Set ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ ζ, 1 ≤ X ζ)
    (hMin : X 0 = 1) (hCritical : deriv X 0 = 0)
    (hCurvature : deriv (deriv X) 0 = deriv (deriv (profile δ hδ)) 0)
    (hAbove : ∀ ζ ∈ K, ζ ≠ 0 → 1 < X ζ) :
    ∀ ζ ∈ K, 0 < normalizedChartSquareTaylorFactor δ X ζ := by
  intro ζ hζ
  by_cases h : ζ = 0
  · subst ζ
    rw [normalizedChartSquareTaylorFactor_at_zero hδ hX hHeight hMin hCritical hCurvature]
    exact zero_lt_one
  · exact normalizedChartSquareTaylorFactor_pos_of_one_lt hδ hX hHeight hMin hCritical (hAbove ζ hζ h)

/-- The normalized forward chart has unit slope at the center. -/
theorem hasDerivAt_normalized_signedChart_at_zero {δ : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hMin : X 0 = 1) (hCritical : deriv X 0 = 0)
    (hCurvature : deriv (deriv X) 0 = deriv (deriv (profile δ hδ)) 0) :
    HasDerivAt (fun ζ => signedChart δ 0 (X ζ) ζ) 1 0 := by
  simpa only [inv_one] using
    (hasDerivAt_signedChart_normalized_at_minimum hδ hX hMin hCritical
      (zero_lt_one : (0 : ℝ) < 1) (by simpa only [one_pow, div_one] using hCurvature))

end DropFormation.Manuscript.AppF.Prop01SignedChartFactor
