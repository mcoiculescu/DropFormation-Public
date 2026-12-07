import DropFormation.Manuscript.S07.Lemma03Bernstein
import DropFormation.Manuscript.S07.Lemma03Convolution

/-!
# Finite Fourier solutions for the frozen part of Lemma 7.3

On the circle of period `L`, the finite Fourier version of
`∂t v = -a |D| v + b ∂z v + f` is an equation in the supremum norm.
Continuous forcing on the given time interval suffices. The uniqueness
argument also applies to any continuous periodic profiles whose Fourier
coefficients solve the same scalar equations.
-/

open Set MeasureTheory
open scoped BigOperators

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenFourier

open Lemma03Bernstein Lemma03FrozenMode

/-- The integrating-factor solution differentiates within the closed time interval. -/
theorem hasDerivWithinAt_modeSolution (z x : ℂ) {f : ℝ → ℂ} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (modeSolution z x f) (z * modeSolution z x f t + f t) (Icc 0 T) t := by
  let : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  let g := fun r => multiplier (-z) r * f r
  have hg : ContinuousOn g (Icc 0 T) := by
    have hm : Continuous (multiplier (-z)) :=
      continuous_iff_continuousAt.mpr fun r => (hasDerivAt_multiplier (-z) r).continuousAt
    exact hm.continuousOn.mul hf
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgInt : IntervalIntegrable g volume 0 t :=
    (hg.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
  have hInt : HasDerivWithinAt (fun u => ∫ r in (0 : ℝ)..u, g r) (g t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hgInt
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  have hAlg : z * multiplier z t * (x + ∫ r in (0 : ℝ)..t, g r) + multiplier z t * g t =
      z * modeSolution z x f t + f t := by
    simp [modeSolution, g, ← mul_assoc, multiplier_neg_left]
  rw [← hAlg]
  exact (hasDerivAt_multiplier z t).hasDerivWithinAt.mul (hInt.const_add x)

variable {L : ℝ}

/-- The coefficients shown in a finite trigonometric sum are its normalized Haar Fourier coefficients. -/
theorem fourierCoeff_trigPolynomial [Fact (0 < L)] (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (trigPolynomial L S c) k = if k ∈ S then c k else 0 := by
  classical
  let f : ℤ → AddCircle L → ℂ := fun j x => c j * fourier j x
  have hf : ∀ j ∈ S, Integrable (f j) AddCircle.haarAddCircle := by
    intro j _
    exact (continuous_const.mul (fourier j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoly : (trigPolynomial L S c : AddCircle L → ℂ) = ∑ j ∈ S, f j := by
    funext x
    rw [trigPolynomial_apply, Finset.sum_apply]
  rw [hpoly, fourierCoeff.sum S f hf, Finset.sum_apply]
  have hterm (j : ℤ) : fourierCoeff (f j) k = if j = k then c k else 0 := by
    change fourierCoeff (fun x : AddCircle L => c j * fourier j x) k = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases h : j = k
    · subst j
      simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  simp

/-- The finite Fourier realization of `|D|`. -/
noncomputable def finiteAbsD (S : Finset ℤ) (c : ℤ → ℂ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun k => ((|waveNumber L k| : ℝ) : ℂ) * c k)

/-- The finite Fourier realization of the frozen spatial operator. -/
noncomputable def finiteOperator (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun k => frozenSymbol L a b k * c k)

theorem finiteOperator_apply_coe (a b : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ) :
    finiteOperator (L := L) a b S c (z : AddCircle L) =
      (-a : ℂ) * finiteAbsD (L := L) S c (z : AddCircle L) +
        (b : ℂ) * deriv (liftCircle L (trigPolynomial L S c)) z := by
  rw [← iteratedDeriv_one, iteratedDeriv_lift_trigPolynomial]
  simp only [finiteOperator, finiteAbsD, trigPolynomial_apply, pow_one, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [frozenSymbol, waveNumber, derivativeFrequency, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

/-- The finite frozen solution at time `t`, evaluated as a periodic continuous map. -/
noncomputable def finiteSolution (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) (t : ℝ) : C(AddCircle L, ℂ) :=
  trigPolynomial L S (fun k => modeSolution (frozenSymbol L a b k) (x k) (f k) t)

@[simp]
theorem finiteSolution_zero (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) :
    finiteSolution (L := L) a b S x f 0 = trigPolynomial L S x := by
  simp [finiteSolution]

/-- The finite Fourier solution satisfies the frozen equation in the supremum norm. -/
theorem hasDerivWithinAt_finiteSolution [Fact (0 < L)] (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) {T t : ℝ} (hf : ∀ k ∈ S, ContinuousOn (f k) (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (finiteSolution (L := L) a b S x f)
      (finiteOperator (L := L) a b S
        (fun k => modeSolution (frozenSymbol L a b k) (x k) (f k) t) +
        trigPolynomial L S (fun k => f k t)) (Icc 0 T) t := by
  have hterm (k : ℤ) (hk : k ∈ S) :
      HasDerivWithinAt
        (fun r => modeSolution (frozenSymbol L a b k) (x k) (f k) r • fourier k)
        ((frozenSymbol L a b k * modeSolution (frozenSymbol L a b k) (x k) (f k) t + f k t) •
          (fourier k : C(AddCircle L, ℂ))) (Icc 0 T) t := by
    let B := (ContinuousLinearMap.id ℂ ℂ).smulRight (fourier k : C(AddCircle L, ℂ))
    exact (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_modeSolution (frozenSymbol L a b k) (x k) (hf k hk) ht)
  rw [show finiteSolution (L := L) a b S x f =
    (fun r => trigPolynomial L S (fun j => modeSolution (frozenSymbol L a b j) (x j) (f j) r))
    from rfl]
  simpa only [finiteOperator, trigPolynomial, add_smul, Finset.sum_add_distrib]
    using (HasDerivWithinAt.fun_sum hterm)

theorem fourierCoeff_finiteSolution [Fact (0 < L)] (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) (t : ℝ) (k : ℤ) :
    fourierCoeff (finiteSolution (L := L) a b S x f t) k =
      if k ∈ S then modeSolution (frozenSymbol L a b k) (x k) (f k) t else 0 :=
  fourierCoeff_trigPolynomial S _ k

/-- Each Fourier coefficient satisfies the scalar equation with the projected forcing. -/
theorem modeEquation_finiteSolution [Fact (0 < L)] (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) {T t : ℝ} (hf : ∀ k ∈ S, ContinuousOn (f k) (Icc 0 T))
    (ht : t ∈ Icc 0 T) (k : ℤ) :
    HasDerivWithinAt (fun r => fourierCoeff (finiteSolution (L := L) a b S x f r) k)
      (frozenSymbol L a b k * fourierCoeff (finiteSolution (L := L) a b S x f t) k +
        if k ∈ S then f k t else 0) (Icc 0 T) t := by
  simp_rw [fourierCoeff_finiteSolution]
  by_cases hk : k ∈ S
  · simpa only [ite_eq_left hk] using
      hasDerivWithinAt_modeSolution (frozenSymbol L a b k) (x k) (hf k hk) ht
  · simpa only [ite_eq_right hk, mul_zero, add_zero] using
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℂ))

/-- Any two continuous periodic paths with the same modal equations and initial profile agree. -/
theorem eqOn_of_fourier_mode_equations [Fact (0 < L)] (a b : ℝ) {T : ℝ} (f : ℤ → ℝ → ℂ)
    {u v : ℝ → C(AddCircle L, ℂ)}
    (hu : ∀ k t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun r => fourierCoeff (u r) k)
        (frozenSymbol L a b k * fourierCoeff (u t) k + f k t) (Icc 0 T) t)
    (hv : ∀ k t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun r => fourierCoeff (v r) k)
        (frozenSymbol L a b k * fourierCoeff (v t) k + f k t) (Icc 0 T) t)
    (h0 : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  intro t ht
  have hcoef (k : ℤ) : fourierCoeff (u t) k = fourierCoeff (v t) k :=
    mode_unique_on (frozenSymbol L a b k) (hu k) (hv k) (by rw [h0]) ht
  have heq := Lemma03Convolution.eq_of_fourierCoeff_eq (u t).continuous (v t).continuous hcoef
  exact DFunLike.coe_injective heq

end DropFormation.Manuscript.S07.Lemma03FrozenFourier
