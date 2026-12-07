import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Periodic Sobolev data

The data for Theorem 1.1 lie in the real periodic Sobolev space of real
order `s ≥ 12`. We use real `L²` data and the weighted `ℓ²` norm of the
complex Fourier coefficients. Normalized Haar measure fixes the Fourier
normalization.
-/

noncomputable section

namespace DropFormation

open AddCircle MeasureTheory

abbrev CircleL2 (L : ℝ) [Fact (0 < L)] := Lp ℝ 2 (@haarAddCircle L _)

/-- Angular frequency of mode `n` on the period-`L` circle. -/
def circleFrequency (L : ℝ) (n : ℤ) : ℝ := (2 * Real.pi / L) * n

/-- Square root of the weight in the squared periodic Sobolev norm. -/
def circleSobolevWeight (L s : ℝ) (n : ℤ) : ℝ :=
  (1 + circleFrequency L n ^ 2) ^ (s / 2)

theorem circleSobolevWeight_pos (L s : ℝ) (n : ℤ) : 0 < circleSobolevWeight L s n := by
  unfold circleSobolevWeight
  exact Real.rpow_pos_of_pos (by positivity) _

def circleComplexify (L : ℝ) [Fact (0 < L)] (f : CircleL2 L) :
    Lp ℂ 2 (@haarAddCircle L _) :=
  Complex.ofRealCLM.compLp f

theorem circleComplexify_injective (L : ℝ) [Fact (0 < L)] :
    Function.Injective (circleComplexify L) := by
  intro f g hfg
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x hf hg
  change (circleComplexify L f) x = ((f x : ℝ) : ℂ) at hf
  change (circleComplexify L g) x = ((g x : ℝ) : ℂ) at hg
  rw [hfg] at hf
  exact Complex.ofReal_injective (hf.symm.trans hg)

/-- The complex Fourier coefficient of real periodic `L²` data. -/
def circleFourierCoeff (L : ℝ) [Fact (0 < L)] (f : CircleL2 L) (n : ℤ) : ℂ :=
  fourierCoeff (circleComplexify L f) n

theorem circleFourierCoeff_injective (L : ℝ) [Fact (0 < L)] :
    Function.Injective (circleFourierCoeff L) := by
  intro f g hfg
  apply circleComplexify_injective L
  apply (fourierBasis (T := L)).repr.injective
  apply lp.ext
  funext n
  simpa only [fourierBasis_repr, circleFourierCoeff] using congrFun hfg n

/-- Periodic `H^s` data for nonnegative real `s`, represented by real `L²`
classes of finite weighted Fourier norm. -/
structure PeriodicSobolev (L s : ℝ) [Fact (0 < L)] where
  toL2 : CircleL2 L
  mem_weighted : Memℓp (fun n : ℤ => circleSobolevWeight L s n •
    circleFourierCoeff L toL2 n) 2

namespace PeriodicSobolev

variable {L s : ℝ} [Fact (0 < L)]

/-- Weighted Fourier coefficients, viewed as a vector in `ℓ²`. -/
def weightedFourier (f : PeriodicSobolev L s) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n : ℤ => circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n,
    f.mem_weighted⟩

theorem weightedFourier_injective :
    Function.Injective (weightedFourier : PeriodicSobolev L s → _) := by
  intro f g hfg
  have h : f.toL2 = g.toL2 := by
    apply circleFourierCoeff_injective L
    funext n
    have hn := congrArg (fun a : lp (fun _ : ℤ => ℂ) 2 => a n) hfg
    change circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n =
      circleSobolevWeight L s n • circleFourierCoeff L g.toL2 n at hn
    exact (smul_right_injective ℂ (circleSobolevWeight_pos L s n).ne') hn
  cases f
  cases g
  congr

/-- The Sobolev metric, induced by the weighted Fourier coefficients. -/
instance : MetricSpace (PeriodicSobolev L s) :=
  MetricSpace.induced weightedFourier weightedFourier_injective inferInstance

instance : Norm (PeriodicSobolev L s) :=
  ⟨fun f => ‖f.weightedFourier‖⟩

theorem dist_eq_weightedFourier (f g : PeriodicSobolev L s) :
    dist f g = ‖f.weightedFourier - g.weightedFourier‖ := by
  change dist f.weightedFourier g.weightedFourier =
    ‖f.weightedFourier - g.weightedFourier‖
  exact dist_eq_norm _ _

/-- Reconstruction by the absolutely convergent Fourier series. -/
def continuousProfile (f : PeriodicSobolev L s) : C(AddCircle L, ℝ) where
  toFun x := (∑' n : ℤ, circleFourierCoeff L f.toL2 n • fourier n :
    C(AddCircle L, ℂ)) x |>.re
  continuous_toFun := Complex.continuous_re.comp (map_continuous _)

theorem continuousProfile_toL2_of_summable (f : PeriodicSobolev L s)
    (h : Summable (circleFourierCoeff L f.toL2)) :
    ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f.continuousProfile = f.toL2 := by
  let g : C(AddCircle L, ℂ) :=
    ∑' n : ℤ, circleFourierCoeff L f.toL2 n • fourier n
  have hsum : HasSum (fun n : ℤ => circleFourierCoeff L f.toL2 n • fourier n) g :=
    (Summable.of_norm (by simpa only [norm_smul, fourier_norm, mul_one] using h.norm)).hasSum
  have hg : ContinuousMap.toLp 2 (@haarAddCircle L _) ℂ g = circleComplexify L f.toL2 := by
    have hmap := (ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle L _) ℂ).hasSum hsum
    simp_rw [map_smul] at hmap
    exact hmap.unique (hasSum_fourier_series_L2 (circleComplexify L f.toL2))
  have hreal : (ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f.continuousProfile) =ᵐ[haarAddCircle]
      f.continuousProfile := ContinuousMap.coeFn_toLp _ _
  have hcomplex : (ContinuousMap.toLp 2 (@haarAddCircle L _) ℂ g) =ᵐ[haarAddCircle] g :=
    ContinuousMap.coeFn_toLp _ _
  apply Lp.ext
  filter_upwards [hreal, hcomplex,
    Complex.ofRealCLM.coeFn_compLp f.toL2] with x hx hy hz
  change (circleComplexify L f.toL2) x = ((f.toL2 x : ℝ) : ℂ) at hz
  rw [hg, hz] at hy
  rw [hx]
  change (g x).re = f.toL2 x
  rw [← hy, Complex.ofReal_re]

/-- The inverse weights are square summable at orders above one half. -/
theorem summable_invWeight_sq (hs : 1 / 2 < s) :
    Summable (fun n : ℤ => (circleSobolevWeight L s n)⁻¹ ^ (2 : ℕ)) := by
  let c : ℝ := 2 * Real.pi / L
  have hc : 0 < c := div_pos (by positivity) (Fact.out : 0 < L)
  have hs' : 1 < 2 * s := by linarith
  have hsum : Summable (fun n : ℤ => (if n = 0 then (1 : ℝ) else 0) +
      c ^ (-(2 * s)) * |(n : ℝ)| ^ (-(2 * s))) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable.add
      ((Real.summable_abs_int_rpow hs').mul_left _)
  refine hsum.of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, circleSobolevWeight, circleFrequency, Real.zero_rpow (by linarith : -(2 * s) ≠ 0)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hfreq : 0 < circleFrequency L n ^ (2 : ℕ) := by
    exact sq_pos_of_ne_zero (mul_ne_zero hc.ne' hn')
  simp only [hn, ite_false, zero_add]
  calc
    (circleSobolevWeight L s n)⁻¹ ^ (2 : ℕ) =
        (1 + circleFrequency L n ^ (2 : ℕ)) ^ (-s) := by
      unfold circleSobolevWeight
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring
    _ ≤ (circleFrequency L n ^ (2 : ℕ)) ^ (-s) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hfreq.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hfreq _)
        (Real.rpow_le_rpow hfreq.le (by linarith) (by linarith))
    _ = c ^ (-(2 * s)) * |(n : ℝ)| ^ (-(2 * s)) := by
      rw [← sq_abs (circleFrequency L n), ← Real.rpow_natCast_mul (abs_nonneg _)]
      change |c * (n : ℝ)| ^ ((2 : ℝ) * -s) = _
      rw [show (2 : ℝ) * -s = -(2 * s) by ring, abs_mul, abs_of_pos hc,
        Real.mul_rpow hc.le (abs_nonneg _)]

theorem summable_fourierCoeff (f : PeriodicSobolev L s) (hs : 1 / 2 < s) :
    Summable (circleFourierCoeff L f.toL2) := by
  have hweighted : Summable (fun n : ℤ => ‖f.weightedFourier n‖ ^ (2 : ℕ)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp f.weightedFourier)
  refine Summable.of_norm ?_
  refine (hweighted.add (summable_invWeight_sq (L := L) hs)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro n
  have hw := circleSobolevWeight_pos L s n
  have hprod : (circleSobolevWeight L s n)⁻¹ * ‖f.weightedFourier n‖ =
      ‖circleFourierCoeff L f.toL2 n‖ := by
    change (circleSobolevWeight L s n)⁻¹ *
      ‖circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n‖ = _
    rw [norm_smul, Real.norm_of_nonneg hw.le, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  rw [← hprod]
  nlinarith [sq_nonneg ((circleSobolevWeight L s n)⁻¹ - ‖f.weightedFourier n‖),
    mul_nonneg (inv_nonneg.mpr hw.le) (norm_nonneg (f.weightedFourier n))]

theorem continuousProfile_toL2 (f : PeriodicSobolev L s) (hs : 1 ≤ s) :
    ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f.continuousProfile = f.toL2 :=
  f.continuousProfile_toL2_of_summable (f.summable_fourierCoeff (by linarith))

end PeriodicSobolev

end DropFormation
