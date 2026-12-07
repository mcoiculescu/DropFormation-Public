import DropFormation.Definitions.PeriodicSobolev
import DropFormation.Definitions.LittleHolderEstimates
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Differentiability of periodic Sobolev profiles

This Fourier argument gives the eleven classical axial derivatives
used to construct the open set of initial data in Proposition F.1.
-/

noncomputable section

namespace DropFormation.PeriodicSobolev

open AddCircle Filter

variable {L s : ℝ}

/-- The Sobolev weight of order `j` dominates the (j)-th frequency power. -/
theorem abs_frequency_pow_le_weight (j : ℕ) (n : ℤ) :
    |circleFrequency L n| ^ j ≤ circleSobolevWeight L (j : ℝ) n := by
  unfold circleSobolevWeight
  calc
    |circleFrequency L n| ^ j ≤ (Real.sqrt (1 + circleFrequency L n ^ 2)) ^ j := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring

/-- Split off an integer order of the Sobolev weight. -/
theorem weight_shift (j : ℕ) (n : ℤ) :
    circleSobolevWeight L (s - (j : ℝ)) n * circleSobolevWeight L (j : ℝ) n =
      circleSobolevWeight L s n := by
  unfold circleSobolevWeight
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

variable [Fact (0 < L)]

/-- The Fourier series differentiated formally `j` times has absolutely
summable coefficients if `j + 1/2 < s`. -/
theorem summable_norm_coeff_mul_frequency_pow
    (f : PeriodicSobolev L s) (j : ℕ) (hs : (j : ℝ) + 1 / 2 < s) :
    Summable (fun n : ℤ => ‖circleFourierCoeff L f.toL2 n‖ * |circleFrequency L n| ^ j) := by
  have hweighted : Summable (fun n : ℤ => ‖f.weightedFourier n‖ ^ (2 : ℕ)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp f.weightedFourier)
  have hinv := summable_invWeight_sq (L := L) (s := s - (j : ℝ)) (by linarith)
  refine (hweighted.add hinv).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  let w := circleSobolevWeight L (s - (j : ℝ)) n
  have hw : 0 < w := circleSobolevWeight_pos _ _ _
  have hprod : w⁻¹ * ‖f.weightedFourier n‖ =
      ‖circleFourierCoeff L f.toL2 n‖ * circleSobolevWeight L (j : ℝ) n := by
    change w⁻¹ * ‖circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n‖ = _
    rw [norm_smul, Real.norm_of_nonneg (circleSobolevWeight_pos L s n).le,
      ← weight_shift (s := s) j n]
    change w⁻¹ * (w * circleSobolevWeight L (j : ℝ) n * _) = _
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    ring
  calc
    _ ≤ ‖circleFourierCoeff L f.toL2 n‖ * circleSobolevWeight L (j : ℝ) n :=
      mul_le_mul_of_nonneg_left (abs_frequency_pow_le_weight j n) (norm_nonneg _)
    _ = w⁻¹ * ‖f.weightedFourier n‖ := hprod.symm
    _ ≤ ‖f.weightedFourier n‖ ^ (2 : ℕ) + w⁻¹ ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (w⁻¹ - ‖f.weightedFourier n‖),
        mul_nonneg (inv_nonneg.mpr hw.le) (norm_nonneg (f.weightedFourier n))]

private def modeLift (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  fourier n (x : AddCircle L)

private def modeMultiplier (L : ℝ) (n : ℤ) : ℂ := (circleFrequency L n : ℂ) * Complex.I

private theorem modeLift_eq_exp (L : ℝ) (n : ℤ) (x : ℝ) :
    modeLift L n x = Complex.exp (modeMultiplier L n * (x : ℂ)) := by
  unfold modeLift modeMultiplier circleFrequency
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem modeLift_hasDerivAt (L : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeLift L n) (modeLift L n x * modeMultiplier L n) x := by
  let a := modeMultiplier L n
  have h : HasDerivAt (fun z : ℂ => a * z) a (x : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (x : ℂ)).const_mul a
  rw [show modeLift L n = (fun y : ℝ => Complex.exp (a * (y : ℂ))) from
    funext (modeLift_eq_exp L n)]
  exact h.cexp.comp_ofReal

private theorem iteratedDeriv_mul_modeLift (L : ℝ) (n : ℤ) (q : ℂ) (j : ℕ) :
    iteratedDeriv j (fun x => q * modeLift L n x) =
      fun x => q * modeMultiplier L n ^ j * modeLift L n x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((modeLift_hasDerivAt L n x).const_mul (q * modeMultiplier L n ^ j)).deriv,
      pow_succ]
    ring

private theorem norm_modeLift_eq_one (L : ℝ) (n : ℤ) (x : ℝ) :
    ‖modeLift L n x‖ = 1 := by
  unfold modeLift
  rw [fourier_apply, Circle.norm_coe]

private theorem norm_modeMultiplier (L : ℝ) (n : ℤ) :
    ‖modeMultiplier L n‖ = |circleFrequency L n| := by
  simp [modeMultiplier, Real.norm_eq_abs]

/-- The canonical real representative is `C^k` in the periodic lift for
`k + 1/2 < s`. Proposition F.1 uses `k = 11`. -/
theorem contDiff_continuousProfile_lift (f : PeriodicSobolev L s)
    (k : ℕ) (hs : (k : ℝ) + 1 / 2 < s) :
    ContDiff ℝ k (fun x : ℝ => f.continuousProfile (x : AddCircle L)) := by
  let c := circleFourierCoeff L f.toL2
  have hseries : ContDiff ℝ k (fun x : ℝ => ∑' n : ℤ, c n * modeLift L n x) := by
    apply contDiff_tsum
      (v := fun j n => ‖c n‖ * |circleFrequency L n| ^ j)
    · intro n
      simp only [modeLift_eq_exp]
      have hreal : ContDiff ℝ k (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      exact contDiff_const.mul (contDiff_const.mul hreal).cexp
    · intro j hj
      apply f.summable_norm_coeff_mul_frequency_pow j
      have hj' : j ≤ k := by exact_mod_cast hj
      have hj'' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'
      linarith
    · intro j n x _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_mul_modeLift]
      simp [norm_pow, norm_modeLift_eq_one, norm_modeMultiplier]
  have hpoint (x : ℝ) : f.continuousProfile (x : AddCircle L) =
      (∑' n : ℤ, c n * modeLift L n x).re := by
    have hc : Summable c := f.summable_fourierCoeff (by linarith)
    have hc' : Summable (fun n : ℤ => c n • fourier n : ℤ → C(AddCircle L, ℂ)) :=
      Summable.of_norm (by simpa only [norm_smul, fourier_norm, mul_one] using hc.norm)
    have heval := (ContinuousMap.evalCLM ℂ (x : AddCircle L)).hasSum hc'.hasSum
    apply congrArg Complex.re
    exact heval.tsum_eq.symm
  have hfun : (fun x : ℝ => f.continuousProfile (x : AddCircle L)) =
      (fun x : ℝ => (∑' n : ℤ, c n * modeLift L n x).re) := funext hpoint
  rw [hfun]
  exact Complex.reCLM.contDiff.comp hseries

theorem contDiff_eleven_continuousProfile_lift (f : PeriodicSobolev L s) (hs : 23 / 2 < s) :
    ContDiff ℝ 11 (fun x : ℝ => f.continuousProfile (x : AddCircle L)) :=
  f.contDiff_continuousProfile_lift 11 (by linarith)

private theorem continuousProfile_apply_eq_real_series (f : PeriodicSobolev L s)
    (hs : 1 / 2 < s) (x : AddCircle L) :
    f.continuousProfile x =
      ∑' n : ℤ, (circleFourierCoeff L f.toL2 n * fourier n x).re := by
  let c := circleFourierCoeff L f.toL2
  have hc' : Summable (fun n : ℤ => c n • fourier n : ℤ → C(AddCircle L, ℂ)) :=
    Summable.of_norm (by simpa only [norm_smul, fourier_norm, mul_one] using
      (f.summable_fourierCoeff hs).norm)
  let evalRe := Complex.reCLM.comp ((ContinuousMap.evalCLM ℂ x).restrictScalars ℝ)
  exact (evalRe.hasSum hc'.hasSum).tsum_eq.symm

omit [Fact (0 < L)] in
private theorem contDiff_mul_modeLift (q : ℂ) (n : ℤ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => q * modeLift L n x) := by
  simp only [modeLift_eq_exp]
  have hreal : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (x : ℂ)) :=
    Complex.ofRealCLM.contDiff
  exact contDiff_const.mul (contDiff_const.mul hreal).cexp

omit [Fact (0 < L)] in
private theorem norm_iteratedFDeriv_re_mul_modeLift_le (q : ℂ) (n : ℤ) (j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (fun y : ℝ => (q * modeLift L n y).re) x‖ ≤
      ‖q‖ * |circleFrequency L n| ^ j := by
  change ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ (fun y : ℝ => q * modeLift L n y)) x‖ ≤ _
  have h := contDiff_mul_modeLift (L := L) q n
  rw [Complex.reCLM.iteratedFDeriv_comp_left h.contDiffAt (by simp)]
  calc
    _ ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j (fun y : ℝ => q * modeLift L n y) x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ = _ := by
      rw [Complex.reCLM_norm, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_mul_modeLift]
      simp [norm_pow, norm_modeLift_eq_one, norm_modeMultiplier]

/-- Real part of a single Fourier mode with complex coefficient `q`. -/
def realFourierMode (L : ℝ) (q : ℂ) (n : ℤ) (x : ℝ) : ℝ :=
  (q * fourier n (x : AddCircle L)).re

omit [Fact (0 < L)] in
theorem contDiff_realFourierMode (q : ℂ) (n : ℤ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (realFourierMode L q n) :=
  Complex.reCLM.contDiff.comp (contDiff_mul_modeLift q n)

omit [Fact (0 < L)] in
theorem norm_iteratedFDeriv_realFourierMode_le (q : ℂ) (n : ℤ) (j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (realFourierMode L q n) x‖ ≤ ‖q‖ * |circleFrequency L n| ^ j :=
  norm_iteratedFDeriv_re_mul_modeLift_le q n j x

/-- The (j)-th derivative is obtained by summing the differentiated
Fourier series when the Sobolev order exceeds (j+1/2). -/
theorem iteratedFDeriv_continuousProfile_lift_eq_tsum
    (f : PeriodicSobolev L s) (j : ℕ) (hs : (j : ℝ) + 1 / 2 < s) (x : ℝ) :
    iteratedFDeriv ℝ j (liftCircle L f.continuousProfile) x =
      ∑' n : ℤ, iteratedFDeriv ℝ j (realFourierMode L (circleFourierCoeff L f.toL2 n) n) x := by
  have hs₀ : 1 / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [show liftCircle L f.continuousProfile =
      (fun y : ℝ => ∑' n : ℤ, realFourierMode L (circleFourierCoeff L f.toL2 n) n y) from
    funext (fun y => f.continuousProfile_apply_eq_real_series hs₀ (y : AddCircle L))]
  exact iteratedFDeriv_tsum_apply (N := (j : ℕ∞))
    (v := fun m n => ‖circleFourierCoeff L f.toL2 n‖ * |circleFrequency L n| ^ m)
    (fun n => (contDiff_realFourierMode (circleFourierCoeff L f.toL2 n) n).of_le (by simp))
    (fun m hm => f.summable_norm_coeff_mul_frequency_pow m (by
      have hm' : m ≤ j := by exact_mod_cast hm
      have hm'' : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm'
      linarith))
    (fun m n y _ => norm_iteratedFDeriv_realFourierMode_le (circleFourierCoeff L f.toL2 n) n m y)
    le_rfl x

/-- Finite trigonometric sums approximate the Sobolev representative in
all uniform axial jet norms through the specified differentiability order. -/
theorem exists_smooth_approx_uniformJets (f : PeriodicSobolev L s) (k : ℕ)
    (hs : (k : ℝ) + 1 / 2 < s) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : AddCircle L → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => p (x : AddCircle L)) ∧
      ∀ (j : ℕ), j ≤ k → ∀ x : ℝ,
        |iteratedDeriv j (fun y : ℝ => f.continuousProfile (y : AddCircle L)) x -
          iteratedDeriv j (fun y : ℝ => p (y : AddCircle L)) x| < ε := by
  let c := circleFourierCoeff L f.toL2
  let term (n : ℤ) := realFourierMode L (c n) n
  let approx (S : Finset ℤ) (x : AddCircle L) := ∑ n ∈ S, (c n * fourier n x).re
  let full (x : ℝ) := f.continuousProfile (x : AddCircle L)
  let v (j : ℕ) (n : ℤ) := ‖c n‖ * |circleFrequency L n| ^ j
  have hterm (n : ℤ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (term n) :=
    contDiff_realFourierMode (c n) n
  have hv (j : ℕ) (hj : j ≤ k) : Summable (v j) := by
    have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact f.summable_norm_coeff_mul_frequency_pow j (by linarith)
  have hbound (j : ℕ) (n : ℤ) (x : ℝ) : ‖iteratedFDeriv ℝ j (term n) x‖ ≤ v j n :=
    norm_iteratedFDeriv_realFourierMode_le (c n) n j x
  have hpoly (S : Finset ℤ) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => approx S (x : AddCircle L)) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => ∑ n ∈ S, term n x)
    exact ContDiff.sum (fun n _ => hterm n)
  have hpart (j : ℕ) (S : Finset ℤ) (x : ℝ) :
      iteratedFDeriv ℝ j (fun y : ℝ => approx S (y : AddCircle L)) x =
        ∑ n ∈ S, iteratedFDeriv ℝ j (term n) x := by
    exact iteratedFDeriv_fun_sum_apply (fun n _ => ((hterm n).of_le (by simp)).contDiffAt)
  have hwhole (j : ℕ) (hj : j ≤ k) (x : ℝ) :
      iteratedFDeriv ℝ j full x = ∑' n, iteratedFDeriv ℝ j (term n) x := by
    exact f.iteratedFDeriv_continuousProfile_lift_eq_tsum j (by
      have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      linarith) x
  have hsmall (j : Fin (k + 1)) : ∀ᶠ S : Finset ℤ in Filter.atTop, ∀ x : ℝ,
      |iteratedDeriv (j : ℕ) full x -
        iteratedDeriv (j : ℕ) (fun y : ℝ => approx S (y : AddCircle L)) x| < ε := by
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    filter_upwards [(Metric.tendstoUniformly_iff.1
      (tendstoUniformly_tsum (hv j hj) (hbound j))) ε hε] with S hS
    intro x
    have hx := hS x
    rw [← hwhole j hj x, ← hpart j S x] at hx
    have hdist := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (j : ℕ)) ℝ).symm.isometry.dist_eq
      (iteratedFDeriv ℝ (j : ℕ) full x)
      (iteratedFDeriv ℝ (j : ℕ) (fun y : ℝ => approx S (y : AddCircle L)) x)
    rw [← hdist] at hx
    change dist (iteratedDeriv (j : ℕ) full x)
      (iteratedDeriv (j : ℕ) (fun y : ℝ => approx S (y : AddCircle L)) x) < ε at hx
    simpa only [Real.dist_eq] using hx
  obtain ⟨S, hS⟩ := (Filter.eventually_all.2 hsmall).exists
  exact ⟨approx S, hpoly S, fun j hj x => hS ⟨j, Nat.lt_succ_of_le hj⟩ x⟩

/-- The canonical representative belongs to the little Hölder space when
one more continuous derivative is supplied by the Sobolev order. -/
def littleHolder (f : PeriodicSobolev L s) (k : ℕ) (α : ℝ)
    (hs : (k : ℝ) + 3 / 2 < s) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LittleHolder L k α := by
  have hs' : ((k + 1 : ℕ) : ℝ) + 1 / 2 < s := by push_cast; linarith
  have hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f.continuousProfile) :=
    f.contDiff_continuousProfile_lift (k + 1) hs'
  let p : HolderProfile L k α := HolderProfile.ofContDiffSucc (Fact.out : 0 < L) hα₀ hα₁ hf
  refine ⟨p, (mem_closure_smoothHolderProfiles_iff p).2 ?_⟩
  intro ε hε
  let M := ε / ((k : ℝ) + 4)
  have hM : 0 < M := div_pos hε (by positivity)
  obtain ⟨g, hgs, happrox⟩ := f.exists_smooth_approx_uniformJets (k + 1) hs' M hM
  have hg : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g) := hgs.of_le (by simp)
  let q : HolderProfile L k α := HolderProfile.ofContDiffSucc (Fact.out : 0 < L) hα₀ hα₁ hg
  refine ⟨q, hgs, ?_⟩
  change (holderEDist L k α (f.continuousProfile : AddCircle L → ℝ) g).toReal < ε
  have hjet : ∀ j ≤ k + 1, ∀ x,
      |circleJet L j (f.continuousProfile : AddCircle L → ℝ) x - circleJet L j g x| ≤ M :=
    fun j hj x => (happrox j hj x).le
  have hbound := holderEDist_le_of_jet_bounds hα₀ hα₁ hf hg hM.le hjet
  have hbound' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hbound'
  refine hbound'.trans_lt ?_
  unfold M
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

@[simp] theorem littleHolder_apply (f : PeriodicSobolev L s) (k : ℕ) (α : ℝ)
    (hs : (k : ℝ) + 3 / 2 < s) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x : AddCircle L) :
    f.littleHolder k α hs hα₀ hα₁ x = f.continuousProfile x := rfl

end DropFormation.PeriodicSobolev
