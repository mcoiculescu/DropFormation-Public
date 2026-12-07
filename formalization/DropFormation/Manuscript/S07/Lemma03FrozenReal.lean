import DropFormation.Manuscript.S07.Lemma03FrozenFourier

/-!
# Real finite Fourier solutions in Lemma 7.3

The frozen symbol commutes with conjugation and reversal of frequency.
Conjugate-symmetric initial and forcing coefficients therefore give a real
solution of the frozen equation on the periodic circle.
-/

open Set MeasureTheory
open scoped BigOperators ComplexConjugate

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenReal

open Lemma03Bernstein Lemma03FrozenFourier Lemma03FrozenMode

theorem frozenSymbol_neg (L a b : ℝ) (k : ℤ) :
    frozenSymbol L a b (-k) = conj (frozenSymbol L a b k) := by
  have hw : waveNumber L (-k) = -waveNumber L k := by simp [waveNumber, mul_neg, neg_div]
  simp [frozenSymbol, hw, Complex.conj_I, mul_neg, neg_mul]

theorem multiplier_conj (z : ℂ) (t : ℝ) :
    conj (multiplier z t) = multiplier (conj z) t := by
  simp only [multiplier, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem modeSolution_conj (z x : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    modeSolution (conj z) (conj x) (fun r => conj (f r)) t = conj (modeSolution z x f t) := by
  simp only [modeSolution, map_mul, map_add, multiplier_conj,
    ← intervalIntegral.intervalIntegral_conj, map_neg]

theorem modeSolution_frozen_neg (L a b : ℝ) (j : ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
    {T t : ℝ} (hx : x (-j) = conj (x j))
    (hf : ∀ r ∈ Icc 0 T, f (-j) r = conj (f j r)) (ht : t ∈ Icc 0 T) :
    modeSolution (frozenSymbol L a b (-j)) (x (-j)) (f (-j)) t =
      conj (modeSolution (frozenSymbol L a b j) (x j) (f j) t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [frozenSymbol_neg, hx, ← modeSolution_conj]
  unfold modeSolution
  congr 2
  exact intervalIntegral.integral_congr fun r hr => by rw [hf r (uIcc_subset_Icc h0 ht hr)]

variable {L : ℝ}

/-- The normalized periodic Fourier coefficients of real data are conjugate-symmetric. -/
theorem fourierCoeff_ofReal_neg [Fact (0 < L)] (g : AddCircle L → ℝ) (k : ℤ) :
    fourierCoeff (fun y => (g y : ℂ)) (-k) = conj (fourierCoeff (fun y => (g y : ℂ)) k) := by
  change (∫ y : AddCircle L, fourier (-(-k)) y * (g y : ℂ) ∂AddCircle.haarAddCircle) =
    conj (∫ y : AddCircle L, fourier (-k) y * (g y : ℂ) ∂AddCircle.haarAddCircle)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change fourier (-(-k)) y * (g y : ℂ) = conj (fourier (-k) y * (g y : ℂ))
    rw [map_mul, Complex.conj_ofReal, ← fourier_neg (n := -k)]

/-- A conjugate-symmetric trigonometric polynomial takes real values. -/
theorem conj_trigPolynomial (S : Finset ℤ) (c : ℤ → ℂ)
    (hS : ∀ k ∈ S, -k ∈ S) (hc : ∀ k ∈ S, c (-k) = conj (c k)) (y : AddCircle L) :
    conj (trigPolynomial L S c y) = trigPolynomial L S c y := by
  rw [trigPolynomial_apply, map_sum]
  exact Finset.sum_nbij' (fun k => -k) (fun k => -k) hS hS
    (fun k _ => neg_neg k) (fun k _ => neg_neg k)
    (fun k hk => by rw [map_mul, hc k hk, fourier_neg])

theorem real_finiteSolution (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
    (hS : ∀ k ∈ S, -k ∈ S) (hx : ∀ k ∈ S, x (-k) = conj (x k)) {T t : ℝ}
    (hf : ∀ k ∈ S, ∀ r ∈ Icc 0 T, f (-k) r = conj (f k r)) (ht : t ∈ Icc 0 T)
    (y : AddCircle L) : ((finiteSolution (L := L) a b S x f t y).re : ℂ) =
      finiteSolution (L := L) a b S x f t y := by
  apply Complex.conj_eq_iff_re.mp
  apply conj_trigPolynomial _ _ hS
  intro k hk
  exact modeSolution_frozen_neg L a b k x f (hx k hk) (hf k hk) ht

/-- Take the real part in the space of continuous periodic profiles. -/
noncomputable def periodicRealPart (L : ℝ) : C(AddCircle L, ℂ) →L[ℝ] C(AddCircle L, ℝ) :=
  Complex.reCLM.compLeftContinuous ℝ (AddCircle L)

@[simp]
theorem periodicRealPart_apply (g : C(AddCircle L, ℂ)) (y : AddCircle L) :
    periodicRealPart L g y = (g y).re := rfl

/-- The real frozen equation holds in the supremum norm of real periodic functions. -/
theorem hasDerivWithinAt_realFiniteSolution [Fact (0 < L)] (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) {T t : ℝ} (hf : ∀ k ∈ S, ContinuousOn (f k) (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => periodicRealPart L (finiteSolution (L := L) a b S x f r))
      (periodicRealPart L (finiteOperator (L := L) a b S
        (fun k => modeSolution (frozenSymbol L a b k) (x k) (f k) t)) +
        periodicRealPart L (trigPolynomial L S (fun k => f k t))) (Icc 0 T) t := by
  simpa only [Function.comp_def, map_add] using
    ((periodicRealPart L).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_finiteSolution (L := L) a b S x f hf ht))

theorem periodicRealPart_finiteOperator (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ) :
    periodicRealPart L (finiteOperator (L := L) a b S c) (z : AddCircle L) =
      -a * periodicRealPart L (finiteAbsD (L := L) S c) (z : AddCircle L) +
        b * deriv (liftCircle L (periodicRealPart L (trigPolynomial L S c))) z := by
  have hd := (contDiff_lift_trigPolynomial (L := L) S c).differentiable (by simp) z
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).deriv
  change deriv (liftCircle L (periodicRealPart L (trigPolynomial L S c))) z =
    (deriv (liftCircle L (trigPolynomial L S c)) z).re at hr
  rw [periodicRealPart_apply, periodicRealPart_apply, finiteOperator_apply_coe, hr, Complex.add_re]
  simp [Complex.mul_re]

end DropFormation.Manuscript.S07.Lemma03FrozenReal
