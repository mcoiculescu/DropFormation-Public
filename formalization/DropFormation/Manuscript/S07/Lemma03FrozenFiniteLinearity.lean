import DropFormation.Manuscript.S07.Lemma03FrozenHolderModes

/-!
# Differences of the finite frozen paths

The difference estimate uses the genuine solution with difference data.
Finite initial and forcing supports can be enlarged by zero coefficients.
-/

open MeasureTheory Set
open scoped BigOperators

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenFiniteLinearity

open Lemma03FrozenFourier Lemma03FrozenHolderModes Lemma03FrozenMode

theorem modeSolution_sub (ζ x y : ℂ) {f g : ℝ → ℂ} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    modeSolution ζ (x - y) (fun r => f r - g r) t = modeSolution ζ x f t - modeSolution ζ y g t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hm : Continuous (multiplier (-ζ)) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_multiplier (-ζ) r).continuousAt
  have hfi : IntervalIntegrable (fun r => multiplier (-ζ) r * f r) volume 0 t :=
    ((hm.continuousOn.mul hf).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
  have hgi : IntervalIntegrable (fun r => multiplier (-ζ) r * g r) volume 0 t :=
    ((hm.continuousOn.mul hg).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
  unfold modeSolution
  simp only [mul_sub, intervalIntegral.integral_sub hfi hgi]
  ring

variable {L α : ℝ} {k : ℕ}

theorem finiteLittleHolder_add (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (x y : ℤ → ℂ) :
    finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => x j + y j) =
      finiteLittleHolder (k := k) hL hα₀ hα₁ S x + finiteLittleHolder (k := k) hL hα₀ hα₁ S y := by
  simp only [finiteLittleHolder, map_add, Finset.sum_add_distrib]

/-- A difference of two little Hölder Fourier polynomials uses the coefficient differences. -/
theorem finiteLittleHolder_sub (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (x y : ℤ → ℂ) :
    finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => x j - y j) =
      finiteLittleHolder (k := k) hL hα₀ hα₁ S x - finiteLittleHolder (k := k) hL hα₀ hα₁ S y := by
  simp only [finiteLittleHolder, map_sub, Finset.sum_sub_distrib]

theorem finiteLittleHolder_eq_of_subset (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {S S' : Finset ℤ} (x : ℤ → ℂ) (hS : S ⊆ S') (hx : ∀ j ∈ S', j ∉ S → x j = 0) :
    finiteLittleHolder (k := k) hL hα₀ hα₁ S x = finiteLittleHolder (k := k) hL hα₀ hα₁ S' x := by
  unfold finiteLittleHolder
  exact Finset.sum_subset hS (fun j hj hjS => by rw [hx j hj hjS, map_zero])

theorem finiteHolderSolution_sub (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x y : ℤ → ℂ) (f g : ℤ → ℝ → ℂ) {T t : ℝ}
    (hf : ∀ j ∈ S, ContinuousOn (f j) (Icc 0 T))
    (hg : ∀ j ∈ S, ContinuousOn (g j) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    finiteHolderSolution (k := k) hL hα₀ hα₁ a b S (fun j => x j - y j)
        (fun j r => f j r - g j r) t =
      finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f t -
        finiteHolderSolution (k := k) hL hα₀ hα₁ a b S y g t := by
  unfold finiteHolderSolution
  rw [← finiteLittleHolder_sub]
  unfold finiteLittleHolder
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [modeSolution_sub (frozenSymbol L a b j) (x j) (y j) (hf j hj) (hg j hj) ht]

theorem finiteHolderSolution_eq_of_subset (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) {S S' : Finset ℤ} (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) (t : ℝ) (hS : S ⊆ S')
    (hx : ∀ j ∈ S', j ∉ S → x j = 0) (hf : ∀ j ∈ S', j ∉ S → f j = 0) :
    finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f t =
      finiteHolderSolution (k := k) hL hα₀ hα₁ a b S' x f t := by
  unfold finiteHolderSolution
  apply finiteLittleHolder_eq_of_subset hL hα₀ hα₁ _ hS
  intro j hj hjS
  rw [hx j hj hjS, hf j hj hjS]
  simp [modeSolution]

end DropFormation.Manuscript.S07.Lemma03FrozenFiniteLinearity
