import DropFormation.Manuscript.AppC.Lemma04KernelRealization
import DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing
import DropFormation.Manuscript.S07.Lemma03DyadicCutoff

/-!
# Exact block enlargement for the line Fourier multiplier

For essentially bounded inputs the frequency-cutoff operator agrees with
the checked convolution operator as a tempered distribution. Multiplying
an annulus by its enlarged cutoff leaves that block unchanged.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff

noncomputable section

/-- The Fourier multiplier on the line as an operator on tempered distributions. -/
def lineMultiplier (m : ℝ → ℂ) (u : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ m (𝓕 u))

theorem lineMultiplier_compose {m n : ℝ → ℂ}
    (hm : m.HasTemperateGrowth) (hn : n.HasTemperateGrowth) (u : 𝓢'(ℝ, ℂ)) :
    lineMultiplier n (lineMultiplier m u) = lineMultiplier (m * n) u := by
  simp only [lineMultiplier, FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hm hn]

/-- A Schwartz multiplier is convolution by its inverse Fourier kernel on
bounded functions, as a tempered distribution. -/
theorem lineMultiplier_schwartz_eq_convolution (q : 𝓢(ℝ, ℂ)) (f : LInf) :
    lineMultiplier (q : ℝ → ℂ) (Lp.toTemperedDistribution f) =
      Lp.toTemperedDistribution
        (convolveLInf (𝓕⁻ (q : ℝ → ℂ)) (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ q).integrable) f) := by
  apply (FourierTransform.fourierEquiv ℂ (𝓢'(ℝ, ℂ))).injective
  ext1 φ
  simp only [FourierTransform.fourierEquiv_apply, lineMultiplier,
    FourierTransform.fourier_fourierInv_eq, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
  have hq : (q : ℝ → ℂ).HasTemperateGrowth := q.hasTemperateGrowth
  have htest :
      (SchwartzMap.smulLeftCLM ℂ (q : ℝ → ℂ) φ : ℝ → ℂ) =
        fun ξ : ℝ => q ξ * φ ξ := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hq, smul_eq_mul]
  have hK : Integrable (𝓕⁻ (q : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).integrable
  simpa only [SchwartzMap.fourier_coe, htest, mul_comm] using
    (integral_convolveLInf_inverseMultiplier q.continuous q.integrable hK f φ).symm

/-- The enlarged cutoff convolution gives the exact action of a
multiplier on a dyadic block of a bounded input. -/
theorem lineMultiplier_block_eq_enlarged_convolution {m : ℝ → ℂ}
    (hm : m.HasTemperateGrowth) (b q : 𝓢(ℝ, ℂ))
    (hcut : ∀ ξ : ℝ, q ξ * b ξ = m ξ * b ξ) (f : LInf) :
    lineMultiplier (b : ℝ → ℂ) (lineMultiplier m (Lp.toTemperedDistribution f)) =
      Lp.toTemperedDistribution (convolveLInf (𝓕⁻ (q : ℝ → ℂ))
        (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ q).integrable)
        (convolveLInf (𝓕⁻ (b : ℝ → ℂ))
          (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ b).integrable) f)) := by
  have hprod : m * (b : ℝ → ℂ) = (b : ℝ → ℂ) * (q : ℝ → ℂ) := by
    funext ξ
    change m ξ * b ξ = b ξ * q ξ
    rw [mul_comm (b ξ), hcut]
  rw [lineMultiplier_compose hm b.hasTemperateGrowth, hprod,
    ← lineMultiplier_compose b.hasTemperateGrowth q.hasTemperateGrowth,
    lineMultiplier_schwartz_eq_convolution b, lineMultiplier_schwartz_eq_convolution q]

/-- The manuscript's enlarged high cutoff supplies the required product
identity at every positive frequency scale. -/
theorem high_block_enlargement_product (m : ℝ → ℂ) (N ξ : ℝ) :
    ((enlarged (ξ / N) : ℂ) * m ξ) * (high (ξ / N) : ℂ) =
      m ξ * (high (ξ / N) : ℂ) := by
  have h := congrArg Complex.ofReal (enlarged_mul_high (ξ / N))
  rw [Complex.ofReal_mul] at h
  calc
    _ = m ξ * ((enlarged (ξ / N) : ℂ) * (high (ξ / N) : ℂ)) := by ring
    _ = _ := congrArg (m ξ * ·) h

/-- The dilated low cutoff leaves the low block unchanged, including frequency zero. -/
theorem low_block_enlargement_product (m : ℝ → ℂ) (ξ : ℝ) :
    ((low (ξ / 2) : ℂ) * m ξ) * (low ξ : ℂ) = m ξ * (low ξ : ℂ) := by
  by_cases hx : 2 ≤ |ξ|
  · simp [low_eq_zero hx]
  · have h : |ξ / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [lt_of_not_ge hx]
    simp [low_eq_one h]

private theorem enlarged_zero_small {x : ℝ} (hx : |x| ≤ 1 / 2) : enlarged x = 0 := by
  have hx' := abs_le.mp hx
  rw [enlarged, positiveCutoff_eq_zero_of_le hx'.2,
    positiveCutoff_eq_zero_of_le (by linarith [hx'.1]), zero_add]

private theorem enlarged_zero_large {x : ℝ} (hx : 5 ≤ |x|) : enlarged x = 0 := by
  rcases le_abs.mp hx with hx' | hx'
  · rw [enlarged, positiveCutoff_eq_zero_of_ge hx',
      positiveCutoff_eq_zero_of_le (by linarith), zero_add]
  · rw [enlarged, positiveCutoff_eq_zero_of_le (by linarith),
      positiveCutoff_eq_zero_of_ge (by linarith), zero_add]

private theorem contDiff_enlarged : ContDiff ℝ ∞ enlarged :=
  contDiff_positiveCutoff.add (contDiff_positiveCutoff.comp contDiff_id.neg)

private theorem cutoff_scaled_compact {s : ℝ → ℝ} {b N : ℝ}
    (hN : 0 < N) (hs : ∀ x, b ≤ |x| → s x = 0) :
    HasCompactSupport (fun x : ℝ => (s (x / N) : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(b * N)) (b * N))
    isCompact_Icc
  intro x hx
  apply abs_le.mp
  by_contra! hb
  have h : b ≤ |x / N| := by
    rw [abs_div, abs_of_pos hN]
    exact (le_div_iff₀ hN).mpr hb.le
  exact hx (by simp [hs _ h])

private def scaledSchwartzCutoff {s : ℝ → ℝ} {b : ℝ}
    (hsmooth : ContDiff ℝ ∞ s) (hs : ∀ x, b ≤ |x| → s x = 0)
    (N : ℝ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  (cutoff_scaled_compact hN hs).toSchwartzMap
    ((Complex.ofRealCLM.contDiff).comp (hsmooth.comp (contDiff_id.div_const N)))

def lineHighCutoff (N : ℝ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  scaledSchwartzCutoff contDiff_high (fun _ => high_eq_zero_of_ge) N hN

def lineEnlargedHighCutoff (N : ℝ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  scaledSchwartzCutoff contDiff_enlarged (fun _ => enlarged_zero_large) N hN

def lineLowCutoff : 𝓢(ℝ, ℂ) :=
  scaledSchwartzCutoff contDiff_low (fun _ => low_eq_zero) 1 one_pos

def lineEnlargedLowCutoff : 𝓢(ℝ, ℂ) :=
  scaledSchwartzCutoff contDiff_low (fun _ => low_eq_zero) 2 (by norm_num)

theorem lineEnlargedHighCutoff_support :
    tsupport (lineEnlargedHighCutoff 1 one_pos : ℝ → ℂ) ⊆
      {x : ℝ | 1 / 2 ≤ |x| ∧ |x| ≤ 5} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_abs |>.inter
    (isClosed_le continuous_abs continuous_const))
  intro x hx
  change (enlarged (x / 1) : ℂ) ≠ 0 at hx
  simp only [div_one, Complex.ofReal_ne_zero] at hx
  exact ⟨le_of_not_gt (fun h => hx (enlarged_zero_small h.le)),
    le_of_not_gt (fun h => hx (enlarged_zero_large h.le))⟩

theorem lineEnlargedLowCutoff_support :
    tsupport (lineEnlargedLowCutoff : ℝ → ℂ) ⊆ Icc (-4) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply abs_le.mp
  by_contra! h
  have h' : 2 ≤ |x / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact hx (by change (low (x / 2) : ℂ) = 0; simp [low_eq_zero h'])

/-- The exact line high-block identity for the actual fixed-force symbol. -/
theorem cylinderHighBlock_eq_enlarged_convolution {K R e N : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (hN : 0 < N) (f : LInf) :
    let m := cylinderWeighted R e 0
    let b := lineHighCutoff N hN
    let q := SchwartzMap.smulLeftCLM ℂ m (lineEnlargedHighCutoff N hN)
    lineMultiplier b (lineMultiplier m (Lp.toTemperedDistribution f)) =
      Lp.toTemperedDistribution (convolveLInf (𝓕⁻ (q : ℝ → ℂ))
        (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ q).integrable)
        (convolveLInf (𝓕⁻ (b : ℝ → ℂ))
          (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ b).integrable) f)) := by
  let hm := cylinderWeighted_temperate hK hR he 0
  apply lineMultiplier_block_eq_enlarged_convolution hm
  intro ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  change (cylinderWeighted R e 0 ξ * (enlarged (ξ / N) : ℂ)) * (high (ξ / N) : ℂ) = _
  rw [mul_comm (cylinderWeighted R e 0 ξ) (enlarged (ξ / N) : ℂ)]
  exact high_block_enlargement_product _ N ξ

/-- The corresponding identity for the actual low-frequency block. -/
theorem cylinderLowBlock_eq_enlarged_convolution {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (f : LInf) :
    let m := cylinderWeighted R e 0
    let b := lineLowCutoff
    let q := SchwartzMap.smulLeftCLM ℂ m lineEnlargedLowCutoff
    lineMultiplier b (lineMultiplier m (Lp.toTemperedDistribution f)) =
      Lp.toTemperedDistribution (convolveLInf (𝓕⁻ (q : ℝ → ℂ))
        (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ q).integrable)
        (convolveLInf (𝓕⁻ (b : ℝ → ℂ))
          (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ b).integrable) f)) := by
  let hm := cylinderWeighted_temperate hK hR he 0
  apply lineMultiplier_block_eq_enlarged_convolution hm
  intro ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  change (cylinderWeighted R e 0 ξ * (low (ξ / 2) : ℂ)) * (low (ξ / 1) : ℂ) =
    cylinderWeighted R e 0 ξ * (low (ξ / 1) : ℂ)
  rw [mul_comm (cylinderWeighted R e 0 ξ) (low (ξ / 2) : ℂ)]
  simp only [div_one]
  exact low_block_enlargement_product _ ξ

end

end DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
