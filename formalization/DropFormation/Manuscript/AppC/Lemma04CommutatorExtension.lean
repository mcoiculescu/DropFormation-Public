import DropFormation.Manuscript.AppC.Lemma04RemainderLimits
import DropFormation.Manuscript.AppC.Lemma04SchwartzApproximation
import DropFormation.Manuscript.AppC.Lemma04SchwartzCommutator

/-!
# The commutator identity for bounded continuous cylinder data

Uniformly bounded Schwartz approximation gives the exact distributional
identity. The quadratic kernel needs only its integral bound to pass to
the limit.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04CommutatorExtension

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04HolderInput
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppC.Lemma04RemainderLimits
open DropFormation.Manuscript.AppC.Lemma04SchwartzApproximation
open DropFormation.Manuscript.AppC.Lemma04TaylorRemainder

noncomputable section

private theorem temperateMultiply_embeddedSchwartz {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ m (f : 𝓢'(ℝ, ℂ)) =
      ((SchwartzMap.smulLeftCLM ℂ m f : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  ext1 φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

theorem lineMultiplier_embeddedSchwartz {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(ℝ, ℂ)) :
    lineMultiplier m (f : 𝓢'(ℝ, ℂ)) = ((schwartzLineMultiplier m f : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  unfold lineMultiplier schwartzLineMultiplier
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq, temperateMultiply_embeddedSchwartz hm,
    TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq]

theorem realSchwartzDeriv_temperate (χ : 𝓢(ℝ, ℝ)) :
    (fun x : ℝ => Complex.ofReal (deriv χ x)).HasTemperateGrowth := by
  have hD : (deriv (χ : ℝ → ℝ)).HasTemperateGrowth := by
    have hfun : (SchwartzMap.derivCLM ℝ ℝ χ : ℝ → ℝ) = deriv χ :=
      funext (SchwartzMap.derivCLM_apply ℝ χ)
    rw [← hfun]
    exact (SchwartzMap.derivCLM ℝ ℝ χ).hasTemperateGrowth
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hD

theorem continuous_remainder_base {χ : ℝ → ℝ} {M : ℝ} (hχ : ContDiff ℝ 3 χ)
    (hM : 0 ≤ M) (hbound : ∀ x : ℝ, |deriv (deriv (deriv χ)) x| ≤ M) (z : ℝ) :
    Continuous (fun x : ℝ => (cutoffTaylorRemainder χ x z : ℂ)) := by
  apply Complex.continuous_ofReal.comp
  have h : LipschitzWith ⟨M, hM⟩ (fun x : ℝ => cutoffTaylorRemainder χ x z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist _ _ ≤ M * dist x y
    simpa only [Real.dist_eq] using cutoffTaylorRemainder_base_lipschitz hχ hbound x y z
  exact h.continuous

theorem continuous_remainder_shift {χ : ℝ → ℝ} {M : ℝ} (hχ : ContDiff ℝ 3 χ)
    (hM : 0 ≤ M) (hbound : ∀ x : ℝ, |deriv (deriv (deriv χ)) x| ≤ M) (x : ℝ) :
    Continuous (fun z : ℝ => (cutoffTaylorRemainder χ x z : ℂ)) := by
  apply Complex.continuous_ofReal.comp
  have h : LipschitzWith ⟨M, hM⟩ (cutoffTaylorRemainder χ x) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist _ _ ≤ M * dist z w
    simpa only [Real.dist_eq] using cutoffTaylorRemainder_shift_lipschitz hχ hbound x z w
  exact h.continuous

/-- The distribution-valued commutator with the physical angular multiplier. -/
def cylinderAngularCommutator (R e : ℝ) (χ : 𝓢(ℝ, ℝ)) (U : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  let m := cylinderAngularSymbol R e
  let χC := fun x : ℝ => (χ x : ℂ)
  TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) -
    lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U)

/-- The Schwartz-tested commutator of a smooth cutoff and the actual
fixed-force cylinder multiplier on bounded continuous real profiles. -/
theorem cylinderAngularCommutator_pairing_eq {K R e B : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (χ : 𝓢(ℝ, ℝ))
    {f : ℝ → ℝ} (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B) (φ : 𝓢(ℝ, ℂ)) :
    let m := cylinderAngularSymbol R e
    let m₁ := cylinderAngularLinearSymbol R e
    let χC := fun z : ℝ => (χ z : ℂ)
    let χD := fun z : ℝ => (Complex.ofReal (deriv χ z))
    let U := Lp.toTemperedDistribution (realProfileLInf hf hB)
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) -
          lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U) -
          TemperedDistribution.smulLeftCLM ℂ χD (lineMultiplier m₁ U)) φ =
      ∫ x : ℝ, φ x * quadraticRemainder (cylinderAngularQuadraticKernel R e)
        (fun x z => (cutoffTaylorRemainder χ x z : ℂ)) f x := by
  let m := cylinderAngularSymbol R e
  let m₁ := cylinderAngularLinearSymbol R e
  let χC := fun z : ℝ => (χ z : ℂ)
  let χD := fun z : ℝ => (Complex.ofReal (deriv χ z))
  let U := Lp.toTemperedDistribution (realProfileLInf hf hB)
  let W := cylinderAngularQuadraticKernel R e
  let r := fun x z : ℝ => (cutoffTaylorRemainder χ x z : ℂ)
  let T := fun V : 𝓢'(ℝ, ℂ) =>
    TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m V) -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC V) -
      TemperedDistribution.smulLeftCLM ℂ χD (lineMultiplier m₁ V)
  obtain ⟨g, hg, hgf⟩ := exists_schwartz_approximation hf hB
  let Uₙ := fun n : ℕ => (complexSchwartz (g n) : 𝓢'(ℝ, ℂ))
  have hU (ψ : 𝓢(ℝ, ℂ)) : Tendsto (fun n => Uₙ n ψ) atTop (nhds (U ψ)) :=
    tendsto_schwartzProfilePairing hf hB g hg hgf ψ
  have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp χ.hasTemperateGrowth
  have hχD : χD.HasTemperateGrowth := realSchwartzDeriv_temperate χ
  have hm : m.HasTemperateGrowth := cylinderAngularSymbol_temperate hK hR he
  have hD : m₁.HasTemperateGrowth := cylinderAngularLinearSymbol_temperate hK hR he
  have hT : Tendsto (fun n => T (Uₙ n) φ) atTop (nhds (T U φ)) := by
    let ψ := SchwartzMap.smulLeftCLM ℂ χC φ
    let ψ' := SchwartzMap.smulLeftCLM ℂ χD φ
    have hmul (η : 𝓢(ℝ, ℂ)) :
        Tendsto (fun n => TemperedDistribution.smulLeftCLM ℂ χC (Uₙ n) η) atTop
          (nhds (TemperedDistribution.smulLeftCLM ℂ χC U η)) :=
      hU (SchwartzMap.smulLeftCLM ℂ χC η)
    have h₁ := tendsto_lineMultiplier_pairing hU m ψ
    have h₂ := tendsto_lineMultiplier_pairing hmul m φ
    have h₃ := tendsto_lineMultiplier_pairing hU m₁ ψ'
    simpa only [T, sub_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, ψ, ψ'] using (h₁.sub h₂).sub h₃
  have hseq (n : ℕ) : T (Uₙ n) φ =
      ∫ x : ℝ, φ x * quadraticRemainder W r (g n) x := by
    let q := complexSchwartz (g n)
    let S :=
      SchwartzMap.smulLeftCLM ℂ χC (schwartzLineMultiplier m q) -
        schwartzLineMultiplier m (SchwartzMap.smulLeftCLM ℂ χC q) -
        SchwartzMap.smulLeftCLM ℂ χD (schwartzLineMultiplier m₁ q)
    have hEmb : T (Uₙ n) = (S : 𝓢'(ℝ, ℂ)) := by
      change T (q : 𝓢'(ℝ, ℂ)) = (S : 𝓢'(ℝ, ℂ))
      simp only [T, lineMultiplier_embeddedSchwartz hm, lineMultiplier_embeddedSchwartz hD,
        temperateMultiply_embeddedSchwartz hχC, temperateMultiply_embeddedSchwartz hχD]
      change _ = SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume S
      simp only [S, map_sub]
    rw [hEmb, SchwartzMap.coe_apply]
    apply integral_congr_ae
    filter_upwards with x
    have hComm := cylinderAngularSchwartzCommutator_eq hK hR he χ q x
    dsimp only at hComm
    rw [smul_eq_mul]
    congr 1
    simp only [S, sub_apply, SchwartzMap.smulLeftCLM_apply_apply hχC,
      SchwartzMap.smulLeftCLM_apply_apply hχD, smul_eq_mul, χC, χD]
    rw [hComm]
    simp only [quadraticRemainder, W, r, q, complexSchwartz_apply]
    ring
  have hχ3 : ContDiff ℝ 3 χ := (χ.smooth ⊤).of_le (by simp)
  let M₂ := SchwartzMap.seminorm ℝ 0 2 χ
  let M₃ := SchwartzMap.seminorm ℝ 0 3 χ
  have hd₂ : iteratedDeriv 2 (χ : ℝ → ℝ) = deriv (deriv χ) := by
    change iteratedDeriv (1 + 1) (χ : ℝ → ℝ) = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd₃ : iteratedDeriv 3 (χ : ℝ → ℝ) = deriv (deriv (deriv χ)) := by
    change iteratedDeriv (2 + 1) (χ : ℝ → ℝ) = _
    rw [iteratedDeriv_succ, hd₂]
  have hχ₂ (x : ℝ) : |deriv (deriv χ) x| ≤ M₂ := by
    simpa only [M₂, pow_zero, one_mul, Real.norm_eq_abs, hd₂] using
      SchwartzMap.le_seminorm' ℝ 0 2 χ x
  have hχ₃ (x : ℝ) : |deriv (deriv (deriv χ)) x| ≤ M₃ := by
    simpa only [M₃, pow_zero, one_mul, Real.norm_eq_abs, hd₃] using
      SchwartzMap.le_seminorm' ℝ 0 3 χ x
  obtain ⟨_, _, hKernel⟩ := cylinderAngularQuadraticKernel_uniform_L1 hK
  have hW : Integrable W := (hKernel R hR e he).1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hχ₂ 0)
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hχ₃ 0)
  have hRlim := tendsto_quadraticRemainder_pairing (r := r) hW hM₂
    (fun x z => by simpa only [r, Complex.norm_real, Real.norm_eq_abs] using
      cutoffTaylorRemainder_abs_le hχ₂ x z)
    (continuous_remainder_base hχ3 hM₃ hχ₃) (continuous_remainder_shift hχ3 hM₃ hχ₃)
    (fun n => (g n).continuous) hg hgf φ.integrable
  exact tendsto_nhds_unique hT (hRlim.congr (fun n => (hseq n).symm))

end

end DropFormation.Manuscript.AppC.Lemma04CommutatorExtension
