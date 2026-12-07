import DropFormation.Manuscript.S07.Lemma03FrozenCutoffModes
import DropFormation.Manuscript.S07.Lemma03FrozenFiniteLinearity
import DropFormation.Manuscript.S07.Lemma03FrozenFiniteOperator
import DropFormation.Manuscript.S07.Lemma03FrozenOperatorCompletion

/-!
# The frozen spatial operator on little Hölder spaces

The bounded finite Fourier operators converge on the dense cutoff
approximants. The Fourier coefficients of the limit have the exact
symbol `-a |D| + b ∂z`.
-/

open Filter
open scoped ComplexConjugate Topology

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenOperator

open Lemma03Bernstein Lemma03Convolution Lemma03DyadicCutoffApproximation
open Lemma03FrozenCutoffModes Lemma03FrozenFiniteLinearity Lemma03FrozenFiniteOperator
open Lemma03FrozenFourier Lemma03FrozenHolderModes Lemma03FrozenMode Lemma03FrozenReal
open Lemma03FrozenOperatorCompletion

variable {L α : ℝ} {k : ℕ} [Fact (0 < L)]

/-- The normalized Fourier coefficients determine a real little Hölder profile. -/
theorem eq_of_littleHolderFourierCoeffCLM_eq {u v : LittleHolder L k α}
    (h : ∀ j, littleHolderFourierCoeffCLM j u = littleHolderFourierCoeffCLM j v) : u = v := by
  have hu : Continuous (fun y : AddCircle L => (u y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuousLittleProfile u).continuous
  have hv : Continuous (fun y : AddCircle L => (v y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuousLittleProfile v).continuous
  have he := eq_of_fourierCoeff_eq hu hv h
  apply Subtype.ext
  apply Subtype.ext
  funext y
  exact Complex.ofReal_injective (congrFun he y)

/-- A frozen operator with the stated symbol acts on a finite real Fourier polynomial term by term. -/
theorem frozenOperator_finiteLittleHolder (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a b : ℝ)
    (A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)
    (hA : ∀ u j, littleHolderFourierCoeffCLM j (A u) =
      frozenSymbol L a b j * littleHolderFourierCoeffCLM j u)
    (S : Finset ℤ) (c : ℤ → ℂ) (hS : ∀ j ∈ S, -j ∈ S)
    (hc : ∀ j ∈ S, c (-j) = conj (c j)) :
    A (finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα₀ hα₁ S c) =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα₀ hα₁ S
        (fun j => frozenSymbol L a b j * c j) := by
  have hd (j : ℤ) (hj : j ∈ S) : frozenSymbol L a b (-j) * c (-j) =
      conj (frozenSymbol L a b j * c j) := by rw [frozenSymbol_neg, hc j hj, map_mul]
  apply eq_of_littleHolderFourierCoeffCLM_eq
  intro j
  rw [hA]
  simp_rw [littleHolderFourierCoeffCLM_apply]
  rw [fourierCoeff_finiteLittleHolder hα₀ hα₁ S c hS hc j,
    fourierCoeff_finiteLittleHolder hα₀ hα₁ S _ hS hd j]
  split <;> simp_all

private noncomputable def cutoffOperator (hα : 0 < α) (hα₁ : α < 1) (a b : ℝ)
    (N : ℕ) : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α :=
  finiteLittleHolderCLM (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
    (fun j => (((ContinuousLinearMap.mul ℂ ℂ) (frozenSymbol L a b j)).restrictScalars ℝ).comp
      ((littleHolderFourierCoeffCLM j).comp (littleHolderCutoff hα hα₁ N)))

private theorem cutoffOperator_apply (hα : 0 < α) (hα₁ : α < 1) (a b : ℝ) (N : ℕ)
    (u : LittleHolder L (k + 1) α) : cutoffOperator (k := k) hα hα₁ a b N u =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le (cutoffModes L N)
        (fun j => frozenSymbol L a b j * cutoffCoeff N u j) := by
  rw [cutoffOperator, finiteLittleHolderCLM_apply]
  congr 1
  funext j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mul_apply', littleHolderFourierCoeffCLM_cutoff]

private theorem cutoffOperator_apply_of_subset (hα : 0 < α) (hα₁ : α < 1) (a b : ℝ)
    (N : ℕ) (u : LittleHolder L (k + 1) α) {S : Finset ℤ} (hS : cutoffModes L N ⊆ S) :
    cutoffOperator (k := k) hα hα₁ a b N u =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => frozenSymbol L a b j * cutoffCoeff N u j) := by
  rw [cutoffOperator_apply]
  apply finiteLittleHolder_eq_of_subset _ _ _ _ hS
  intro j _ hj
  rw [cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]

private theorem littleHolderFourierCoeffCLM_cutoffOperator (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (N : ℕ) (u : LittleHolder L (k + 1) α) (j : ℤ) :
    littleHolderFourierCoeffCLM j (cutoffOperator (k := k) hα hα₁ a b N u) =
      frozenSymbol L a b j * cutoffCoeff N u j := by
  let S := cutoffModes L N
  let c (m : ℤ) := frozenSymbol L a b m * cutoffCoeff N u m
  have hc (m : ℤ) (_ : m ∈ S) : c (-m) = conj (c m) := by
    simp only [c, frozenSymbol_neg, cutoffCoeff_neg, map_mul]
  have hF : (fun y => (finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c y : ℂ)) =
      (trigPolynomial L S c : AddCircle L → ℂ) :=
    funext (ofReal_finiteLittleHolder_apply _ _ _ S c (fun _ hm => neg_mem_cutoffModes hm) hc)
  rw [cutoffOperator_apply, littleHolderFourierCoeffCLM_apply]
  change fourierCoeff (fun y => (finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S c y : ℂ)) j = c j
  rw [hF, fourierCoeff_trigPolynomial]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    simp only [c, cutoffCoeff_eq_zero_of_not_mem u hj, mul_zero]

/-- A bounded operator between consecutive little Hölder orders with the exact frozen Fourier symbol. -/
theorem exists_frozenOperator (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ D > 0, ∀ (a b : ℝ), ∃ A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α,
      ‖A‖ ≤ 1 + |a| * D + |b| ∧ ∀ (u : LittleHolder L (k + 1) α) (j : ℤ),
          littleHolderFourierCoeffCLM j (A u) = frozenSymbol L a b j * littleHolderFourierCoeffCLM j u := by
  obtain ⟨D, hD, hNorm⟩ := exists_norm_finiteLittleHolder_frozenSymbol_le L k hα hα₁
  refine ⟨D, hD, ?_⟩
  intro a b
  let P := fun N => (littleHolderCutoff (L := L) (k := k + 1) hα hα₁ N)
  let Q := fun N => (cutoffOperator (L := L) (k := k) hα hα₁ a b N)
  let C := 1 + |a| * D + |b|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSize (u : LittleHolder L (k + 1) α) (N : ℕ) : ‖Q N u‖ ≤ C * ‖P N u‖ := by
    rw [show Q N u = _ from cutoffOperator_apply hα hα₁ a b N u,
      show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder hα hα₁ N u]
    exact hNorm a b _ _ (fun _ hj => neg_mem_cutoffModes hj) (fun j _ => cutoffCoeff_neg N u j)
  have hDiff (u : LittleHolder L (k + 1) α) (N M : ℕ) :
      ‖Q N u - Q M u‖ ≤ C * ‖P N u - P M u‖ := by
    let S := cutoffModes L (max N M)
    have hN : cutoffModes L N ⊆ S := cutoffModes_mono (le_max_left _ _)
    have hM : cutoffModes L M ⊆ S := cutoffModes_mono (le_max_right _ _)
    have hC₀ (j : ℤ) (_ : j ∈ S) : cutoffCoeff N u (-j) - cutoffCoeff M u (-j) =
        conj (cutoffCoeff N u j - cutoffCoeff M u j) := by simp only [cutoffCoeff_neg, map_sub]
    rw [show Q N u = _ from cutoffOperator_apply_of_subset hα hα₁ a b N u hN,
      show Q M u = _ from cutoffOperator_apply_of_subset hα hα₁ a b M u hM,
      show P N u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N u hN,
      show P M u = _ from littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ M u hM]
    rw [← finiteLittleHolder_sub, ← finiteLittleHolder_sub]
    simp only [← mul_sub]
    exact hNorm a b S _ (fun _ hj => neg_mem_cutoffModes hj) hC₀
  obtain ⟨A, hAnorm, hA⟩ := exists_operator_of_cutoff_estimates P Q hC
    (fun u => tendsto_littleHolderCutoff hα hα₁ u) hSize hDiff
  refine ⟨A, hAnorm, fun u j => ?_⟩
  have hP : Tendsto (fun N => P N u) atTop (𝓝 u) := tendsto_littleHolderCutoff hα hα₁ u
  have hcoeffP : Tendsto (fun N => cutoffCoeff N u j) atTop
      (𝓝 (littleHolderFourierCoeffCLM j u)) := by
    simpa only [Function.comp_def, P, littleHolderFourierCoeffCLM_cutoff]
      using (littleHolderFourierCoeffCLM (L := L) (k := k + 1) (α := α) j).continuous.continuousAt.tendsto.comp hP
  have hcoeffA : Tendsto (fun N => frozenSymbol L a b j * cutoffCoeff N u j) atTop
      (𝓝 (littleHolderFourierCoeffCLM j (A u))) := by
    simpa only [Function.comp_def, Q, littleHolderFourierCoeffCLM_cutoffOperator]
      using (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) j).continuous.continuousAt.tendsto.comp (hA u)
  exact tendsto_nhds_unique hcoeffA (tendsto_const_nhds.mul hcoeffP)

end DropFormation.Manuscript.S07.Lemma03FrozenOperator
