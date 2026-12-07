import DropFormation.Manuscript.AppC.Lemma04HolderInput
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounded Schwartz approximation on the real line

Mass-one mollification followed by a growing cutoff preserves a uniform
supremum bound and converges pointwise on continuous inputs.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04SchwartzApproximation

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Convolution SchwartzMap Topology
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04HolderInput
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff

noncomputable section

private def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private def mollifyProfile (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f

private def growingCutoff (n : ℕ) (x : ℝ) : ℝ := low (x / ((n : ℝ) + 1))

private theorem growingCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (growingCutoff n) :=
  contDiff_low.comp (contDiff_id.div_const _)

private theorem growingCutoff_abs_le (n : ℕ) (x : ℝ) : |growingCutoff n x| ≤ 1 := by
  unfold growingCutoff low
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private theorem growingCutoff_compact (n : ℕ) : HasCompactSupport (growingCutoff n) := by
  let b := 2 * ((n : ℝ) + 1)
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-b) b) isCompact_Icc
  intro x hx
  apply abs_le.mp
  by_contra! hb
  have hs : 2 ≤ |x / ((n : ℝ) + 1)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    exact (le_div_iff₀ (by positivity)).mpr hb.le
  exact hx (low_eq_zero hs)

private theorem growingCutoff_tendsto_one (x : ℝ) :
    Tendsto (fun n => growingCutoff n x) atTop (nhds 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply low_eq_one
  rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  exact (div_le_one (by positivity)).mpr
    (hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))

private theorem mollifyProfile_contDiff {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyProfile f n) :=
  (shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (shrinkingBump n).contDiff_normed hf.locallyIntegrable

private theorem mollifyProfile_abs_le {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x : ℝ, |f x| ≤ B) (n : ℕ) (x : ℝ) :
    |mollifyProfile f n x| ≤ B := by
  let p := (shrinkingBump n).normed volume
  have hp : Integrable p := (shrinkingBump n).integrable_normed
  change ‖∫ y : ℝ, p y * f (x - y)‖ ≤ B
  calc
    _ ≤ ∫ y : ℝ, p y * B := by
      apply norm_integral_le_of_norm_le (hp.mul_const B)
      exact Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((shrinkingBump n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hB (x - y)) ((shrinkingBump n).nonneg_normed y)
    _ = B := by
      rw [integral_mul_const]
      change (∫ y : ℝ, (shrinkingBump n).normed volume y) * B = _
      rw [(shrinkingBump n).integral_normed, one_mul]

private theorem mollifyProfile_eq_zero_of_separation {f : ℝ → ℝ} {S : Set ℝ} {d : ℝ}
    (hzero : ∀ x, (∃ y ∈ S, |x - y| < d) → f x = 0) (n : ℕ) {x : ℝ}
    (hx : ∃ y ∈ S, |x - y| < d - 1 / ((n : ℝ) + 1)) :
    mollifyProfile f n x = 0 := by
  let ρ := 1 / ((n : ℝ) + 1)
  obtain ⟨y, hy, hxy⟩ := hx
  have hlocal (w : ℝ) (hw : w ∈ Metric.ball x ρ) : f w = 0 := by
    rw [Metric.mem_ball, Real.dist_eq] at hw
    apply hzero w
    refine ⟨y, hy, (abs_sub_le w x y).trans_lt ?_⟩
    calc
      |w - x| + |x - y| < ρ + |x - y| := add_lt_add_of_lt_of_le hw le_rfl
      _ = |x - y| + ρ := add_comm _ _
      _ < d := lt_sub_iff_add_lt.mp hxy
  have h0 : f x = 0 := hlocal x (Metric.mem_ball_self (by dsimp [ρ]; positivity))
  have hb : Function.support ((shrinkingBump n).normed volume) ⊆ Metric.ball (0 : ℝ) ρ :=
    ((shrinkingBump n).support_normed_eq (μ := volume)).subset
  unfold mollifyProfile
  rw [convolution_eq_right' (L := lsmul ℝ ℝ) (μ := volume) hb
    (fun w hw => (hlocal w hw).trans h0.symm), h0]
  simp only [map_zero, integral_zero]

/-- Bounded continuous profiles admit compactly supported Schwartz approximants
whose vanishing region shrinks by at most the radius of the mollifier. -/
theorem exists_schwartz_approximation_with_support {f : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B) :
    ∃ g : ℕ → 𝓢(ℝ, ℝ), (∀ n x, |g n x| ≤ B) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (nhds (f x))) ∧
      (∀ n, HasCompactSupport (g n : ℝ → ℝ)) ∧
      ∀ (S : Set ℝ) (d : ℝ), (∀ x, (∃ y ∈ S, |x - y| < d) → f x = 0) →
        ∀ (n : ℕ) (x : ℝ), (∃ y ∈ S, |x - y| < d - 1 / ((n : ℝ) + 1)) → g n x = 0 := by
  let g (n : ℕ) := (growingCutoff_compact n).mul_right (f' := mollifyProfile f n)
  let G (n : ℕ) := (g n).toSchwartzMap ((growingCutoff_contDiff n).mul (mollifyProfile_contDiff hf n))
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro n x
    change |growingCutoff n x * mollifyProfile f n x| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (growingCutoff_abs_le n x) (mollifyProfile_abs_le hB n x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro x
    have hm : Tendsto (fun n => mollifyProfile f n x) atTop (nhds (f x)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous
        (φ := shrinkingBump) (μ := volume) tendsto_one_div_add_atTop_nhds_zero_nat hf x
    change Tendsto (fun n => growingCutoff n x * mollifyProfile f n x) atTop (nhds (f x))
    simpa only [one_mul] using (growingCutoff_tendsto_one x).mul hm
  · exact fun n => g n
  · intro S d hzero n x hx
    change growingCutoff n x * mollifyProfile f n x = 0
    rw [mollifyProfile_eq_zero_of_separation hzero n hx, mul_zero]

/-- Every bounded continuous real profile has a uniformly bounded
Schwartz approximation converging at every spatial point. -/
theorem exists_schwartz_approximation {f : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B) :
    ∃ g : ℕ → 𝓢(ℝ, ℝ), (∀ n x, |g n x| ≤ B) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (nhds (f x)) := by
  obtain ⟨g, hg, ht, _, _⟩ := exists_schwartz_approximation_with_support hf hB
  exact ⟨g, hg, ht⟩

/-- The canonical complex lift of a real Schwartz profile. -/
def complexSchwartz (g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  g.postcompCLM Complex.ofRealCLM

@[simp]
theorem complexSchwartz_apply (g : 𝓢(ℝ, ℝ)) (x : ℝ) : complexSchwartz g x = (g x : ℂ) := rfl

/-- Uniformly bounded pointwise approximation passes to every Schwartz
pairing, with the actual L∞ profile as limit. -/
theorem tendsto_schwartzProfilePairing {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hB : ∀ x : ℝ, |f x| ≤ B) (g : ℕ → 𝓢(ℝ, ℝ))
    (hg : ∀ n x, |g n x| ≤ B) (ht : ∀ x, Tendsto (fun n => g n x) atTop (nhds (f x)))
    (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => ((complexSchwartz (g n) : 𝓢'(ℝ, ℂ)) φ)) atTop
      (nhds ((Lp.toTemperedDistribution (realProfileLInf hf hB)) φ)) := by
  simp only [SchwartzMap.coe_apply, Lp.toTemperedDistribution_apply, smul_eq_mul,
    complexSchwartz_apply]
  have hlim : (∫ x : ℝ, φ x * (realProfileLInf hf hB) x) =
      ∫ x : ℝ, φ x * (f x : ℂ) := by
    apply integral_congr_ae
    filter_upwards [realProfileLInf_ae hf hB] with x hx
    rw [hx]
  rw [hlim]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖φ x‖ * B)
  · exact Eventually.of_forall fun n => (φ.continuous.mul
      (Complex.continuous_ofReal.comp (g n).continuous)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg n x) (norm_nonneg _)
  · exact φ.integrable.norm.mul_const B
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.tendsto (f x)).comp (ht x))

/-- Weak convergence on Schwartz tests passes through the Fourier multiplier. -/
theorem tendsto_lineMultiplier_pairing {U : ℕ → 𝓢'(ℝ, ℂ)} {V : 𝓢'(ℝ, ℂ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), Tendsto (fun n => U n φ) atTop (nhds (V φ)))
    (m : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => lineMultiplier m (U n) φ) atTop (nhds (lineMultiplier m V φ)) := by
  simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
  exact h _

end

end DropFormation.Manuscript.AppC.Lemma04SchwartzApproximation
