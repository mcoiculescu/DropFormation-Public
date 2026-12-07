import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppG.ExteriorShiftJets

/-!
# The cylinder operator on the Hölder spaces of Appendix D.2

The same angular dyadic estimates apply with one derivative in the output.
The real representative gives the bounded operator used on the top jet.
-/

namespace DropFormation.Manuscript.AppD.Lemma02CylinderHolderOperator

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap
open AppC.Lemma04AngularKernelBounds AppC.Lemma04CylinderHolderMapping
open AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput
open AppC.Lemma04LineReconstruction AppC.Lemma04LineMultiplierHolder
open AppC.Lemma04LineHolderReconstruction (lineDyadicEnlargedCutoff)
open AppC.Lemma04RealMultiplier (im_eq_zero_of_lineMultiplier_realProfile
  cylinderWeighted_unweighted_hermitian hermitian_mul_argument)
open AppD.Lemma01Convolution (LInf)
open AppG.ExteriorShiftJets (evaluate_iteratedDeriv)

noncomputable section

/-- The bounded representative of a real Hölder profile. -/
def profileLp {k : ℕ} {α : ℝ} (f : LineHolderProfile k α) : LInf :=
  realProfileLInf f.contDiff.continuous f.abs_apply_le

theorem profileLp_ae {k : ℕ} {α : ℝ} (f : LineHolderProfile k α) :
    (profileLp f : ℝ → ℂ) =ᵐ[volume] fun x => (f.onReal x : ℂ) :=
  realProfileLInf_ae f.contDiff.continuous f.abs_apply_le

theorem profileLp_add {k : ℕ} {α : ℝ} (f g : LineHolderProfile k α) :
    profileLp (f + g) = profileLp f + profileLp g := by
  apply Lp.ext
  filter_upwards [profileLp_ae (f + g), profileLp_ae f, profileLp_ae g,
    Lp.coeFn_add (profileLp f) (profileLp g)] with x hfg hf hg hs
  simp only [hfg, hf, hg, hs, LineHolderProfile.add_onReal, Pi.add_apply, Complex.ofReal_add]

theorem profileLp_smul {k : ℕ} {α : ℝ} (a : ℝ) (f : LineHolderProfile k α) :
    profileLp (a • f) = (a : ℂ) • profileLp f := by
  apply Lp.ext
  filter_upwards [profileLp_ae (a • f), profileLp_ae f,
    Lp.coeFn_smul (a : ℂ) (profileLp f)] with x haf hf hs
  simp only [haf, hf, hs, LineHolderProfile.smul_onReal, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- The exact real representatives are determined by their distributions. -/
theorem profileDistribution_injective {k : ℕ} {α : ℝ} :
    Function.Injective (fun f : LineHolderProfile k α => Lp.toTemperedDistribution (profileLp f)) := by
  intro f g h
  have hlp : profileLp f = profileLp g :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := ∞)) h
  have hae : (fun x => (f.onReal x : ℂ)) =ᵐ[volume] fun x => (g.onReal x : ℂ) := by
    apply (profileLp_ae f).symm.trans
    rw [hlp]
    exact profileLp_ae g
  have hfc : Continuous (fun x => (f.onReal x : ℂ)) := Complex.continuous_ofReal.comp f.contDiff.continuous
  have hgc : Continuous (fun x => (g.onReal x : ℂ)) := Complex.continuous_ofReal.comp g.contDiff.continuous
  have he := Measure.eq_of_ae_eq hae hfc hgc
  apply Subtype.ext
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact Complex.ofReal_injective (congrFun he x)

private theorem exists_angular_orderOne_kernel_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ A > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ n : ℕ,
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol R e)
        (lineDyadicEnlargedCutoff n)) ≤ A * (2 : ℝ) ^ n := by
  obtain ⟨A₁, hA₁, hHigh⟩ := cylinderAngularEnlargedHighKernel_L1 hK
  obtain ⟨A₀, hA₀, hLow⟩ := cylinderAngularEnlargedLowKernel_L1 hK
  refine ⟨A₁ + A₀, add_pos hA₁ hA₀, fun R hR e he n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (hLow R hR e he).1.trans (le_add_of_nonneg_left hA₁.le)
  | succ n =>
    have hN : 0 < (2 : ℝ) ^ n := by positivity
    have hN₁ : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hN₂ : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right hN.le (by norm_num)
    exact (hHigh R hR e he ((2 : ℝ) ^ n) hN₁ hN).1.trans
      (mul_le_mul (le_add_of_nonneg_right hA₀.le) hN₂ hN.le (by positivity))

/-- The physical angular multiplier has a real `C^{1+α}` representative
with the stated distribution and norm, uniformly on the cylinder band. -/
theorem exists_cylinderAngular_oneJet_rep {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ f : LineHolderProfile 2 α, ∃ g : LineHolderProfile 1 α,
        Lp.toTemperedDistribution (profileLp g) =
          lineMultiplier (cylinderAngularSymbol R e) (Lp.toTemperedDistribution (profileLp f)) ∧
        ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨A, hA, hKernel⟩ := exists_angular_orderOne_kernel_bound hK
  obtain ⟨B, hB, hInput⟩ := exists_realProfile_dyadic_bound 2 hα.le
  obtain ⟨D, hD, hMap⟩ := exists_holder_rep_lineMultiplier_of_scaled_kernel (k := 1) (r := 1) hα hα₁
  refine ⟨3 * D * (A * B), by positivity, ?_⟩
  intro R hR e he f
  have hm := cylinderAngularSymbol_temperate hK hR he
  have hKernel' (n : ℕ) : (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
      (cylinderAngularSymbol R e) (lineDyadicEnlargedCutoff n))) x‖) ≤
      A * ((2 : ℝ) ^ n) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hKernel R hR e he n
  have hInput' (n : ℕ) :  ‖convolveSchwartzInverse (lineDyadicCutoff n) (profileLp f)‖ ≤
      B * ‖f‖ * ((2 : ℝ) ^ n) ^ (-(((1 : ℕ) : ℝ) + (1 : ℝ) + α)) := by
    refine (hInput (norm_nonneg f) f.contDiff f.abs_apply_le f.abs_topJet_sub_le n).trans_eq ?_
    congr 2
    norm_num
  obtain ⟨u, hmem, hU, hSmooth, hSup, hHolder⟩ :=
    hMap hm hA.le (mul_nonneg hB.le (norm_nonneg f)) (profileLp f) hKernel' hInput'
  have hR₀ : R ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1)
  have him := im_eq_zero_of_lineMultiplier_realProfile hm
    (hermitian_mul_argument (cylinderWeighted_unweighted_hermitian hR₀) _)
    f.contDiff.continuous f.abs_apply_le hSmooth.continuous hmem hU
  let v := Complex.reCLM ∘ u
  let E := D * (A * (B * ‖f‖))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hv : ContDiff ℝ 1 v := Complex.reCLM.contDiff.comp hSmooth
  have hvJet (j : ℕ) (hj : j ≤ 1) (x : ℝ) : iteratedDeriv j v x = (iteratedDeriv j u x).re := by
    symm
    exact evaluate_iteratedDeriv j Complex.reCLM ((hSmooth.of_le (by exact_mod_cast hj)).contDiffAt)
  have hVNorm (j : ℕ) (hj : j ≤ 1) (x : ℝ) : |iteratedDeriv j v x| ≤ E := by
    rw [hvJet j hj x]
    exact (Complex.abs_re_le_norm _).trans (hSup j hj x)
  have hVHol (x y : ℝ) : |iteratedDeriv 1 v x - iteratedDeriv 1 v y| ≤ E * |x - y| ^ α := by
    rw [hvJet 1 le_rfl x, hvJet 1 le_rfl y, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hHolder x y)
  let g := LineHolderProfile.ofBounds hv hE hVNorm hVHol
  have hg : g.onReal = v := rfl
  have heq (x : ℝ) : (v x : ℂ) = u x := by
    apply Complex.ext
    · simp [v]
    · simp [him x]
  refine ⟨g, ?_, ?_⟩
  · have hlp : profileLp g = hmem.toLp u := by
      apply Lp.ext
      filter_upwards [profileLp_ae g, hmem.coeFn_toLp] with x hxg hux
      rw [hxg, hg, heq x, hux]
    rw [hlp, hU]
  · have h := LineHolderProfile.norm_ofBounds_le hv hE hVNorm hVHol
    refine h.trans_eq ?_
    norm_num [Finset.sum_range_succ, E]
    ring

/-- The real first-order cylinder multiplier between the two exact
Hölder spaces. The distribution identity fixes its value on every profile. -/
theorem exists_cylinderAngular_oneJet_operator {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∃ A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α,
        ‖A‖ ≤ C ∧ ∀ f,
        Lp.toTemperedDistribution (profileLp (A f)) =
          lineMultiplier (cylinderAngularSymbol R e) (Lp.toTemperedDistribution (profileLp f)) := by
  obtain ⟨C, hC, hExists⟩ := exists_cylinderAngular_oneJet_rep hK hα hα₁
  refine ⟨C, hC, ?_⟩
  intro R hR e he
  choose A hDist hNorm using hExists R hR e he
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) ∞
  let m := cylinderAngularSymbol R e
  have hDist' (f : LineHolderProfile 2 α) :
      T (profileLp (A f)) = lineMultiplier m (T (profileLp f)) := hDist f
  have hAdd (f g : LineHolderProfile 2 α) : A (f + g) = A f + A g := by
    apply profileDistribution_injective
    change T (profileLp (A (f + g))) = T (profileLp (A f + A g))
    rw [hDist', profileLp_add f g, map_add, profileLp_add (A f) (A g), map_add, hDist', hDist']
    simp only [lineMultiplier, FourierTransform.fourier_add, map_add, FourierTransform.fourierInv_add]
  have hSmul (a : ℝ) (f : LineHolderProfile 2 α) : A (a • f) = a • A f := by
    apply profileDistribution_injective
    change T (profileLp (A (a • f))) = T (profileLp (a • A f))
    rw [hDist', profileLp_smul a f, map_smul, profileLp_smul a (A f), map_smul, hDist']
    simp only [lineMultiplier, FourierTransform.fourier_smul, map_smul, FourierTransform.fourierInv_smul]
  let A₀ : LineHolderProfile 2 α →ₗ[ℝ] LineHolderProfile 1 α :=
    { toFun := A, map_add' := hAdd, map_smul' := hSmul }
  exact ⟨A₀.mkContinuous C hNorm, A₀.mkContinuous_norm_le hC.le hNorm, hDist⟩

end

end DropFormation.Manuscript.AppD.Lemma02CylinderHolderOperator
