import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Lemma03FrozenReal

/-!
# Finite real Fourier paths in the little Hölder spaces

The real and imaginary components of a coefficient multiply two smooth
periodic modes. This gives a bounded real linear map from each coefficient
space to the actual little Hölder space.
-/

open Set
open scoped BigOperators ComplexConjugate ContDiff

namespace DropFormation.Manuscript.S07.Lemma03FrozenHolderModes

attribute [local instance 1500] NormedSpace.complexToReal

open Lemma03Bernstein Lemma03FrozenFourier Lemma03FrozenMode Lemma03FrozenReal

variable {L α : ℝ} {k : ℕ}

private noncomputable def realMode (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℤ) (c : ℂ) : LittleHolder L k α := by
  let p := periodicRealPart L (trigPolynomial L {j} (fun _ => c))
  have hs : ContDiff ℝ ∞ (liftCircle L p) :=
    Complex.reCLM.contDiff.comp (contDiff_lift_trigPolynomial {j} (fun _ => c))
  let H : HolderProfile L k α := HolderProfile.ofContDiffSucc hL hα₀ hα₁ (hs.of_le (by simp))
  exact ⟨H, subset_closure hs⟩

@[simp]
private theorem realMode_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℤ) (c : ℂ) (y : AddCircle L) :
    realMode (k := k) hL hα₀ hα₁ j c y = (c * fourier j y).re := by
  change periodicRealPart L (trigPolynomial L {j} (fun _ => c)) y = _
  simp [trigPolynomial_apply]

private noncomputable def modeCLM (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℤ) : ℂ →L[ℝ] LittleHolder L k α :=
  Complex.reCLM.smulRight (realMode hL hα₀ hα₁ j 1) +
    Complex.imCLM.smulRight (realMode hL hα₀ hα₁ j Complex.I)

@[simp]
private theorem modeCLM_apply_at (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℤ) (c : ℂ) (y : AddCircle L) :
    modeCLM (k := k) hL hα₀ hα₁ j c y = (c * fourier j y).re := by
  simp [modeCLM, Complex.mul_re]
  ring

private noncomputable def evalProfile (y : AddCircle L) : LittleHolder L k α →L[ℝ] ℝ where
  toFun u := u y
  map_add' u v := littleHolder_add_apply u v y
  map_smul' c u := littleHolder_smul_apply c u y
  cont := (lipschitzWith_holderProfile_eval (k := k) (α := α) y).continuous.comp
    continuous_subtype_val

/-- A real finite Fourier sum as a profile in the indicated little Hölder space. -/
noncomputable def finiteLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℂ) : LittleHolder L k α :=
  ∑ j ∈ S, modeCLM hL hα₀ hα₁ j (c j)

/-- A real finite Fourier sum of bounded linear coefficient maps. -/
noncomputable def finiteLittleHolderCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (S : Finset ℤ)
    (c : ℤ → X →L[ℝ] ℂ) : X →L[ℝ] LittleHolder L k α :=
  ∑ j ∈ S, (modeCLM hL hα₀ hα₁ j).comp (c j)

@[simp]
theorem finiteLittleHolderCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (S : Finset ℤ)
    (c : ℤ → X →L[ℝ] ℂ) (u : X) : finiteLittleHolderCLM (k := k) hL hα₀ hα₁ S c u =
      finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => c j u) := by
  change ContinuousLinearMap.apply ℝ (LittleHolder L k α) u
    (∑ j ∈ S, (modeCLM hL hα₀ hα₁ j).comp (c j)) = _
  exact map_sum (ContinuousLinearMap.apply ℝ (LittleHolder L k α) u)
    (fun j => (modeCLM hL hα₀ hα₁ j).comp (c j)) S

@[simp]
theorem finiteLittleHolder_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℂ) (y : AddCircle L) :
    finiteLittleHolder (k := k) hL hα₀ hα₁ S c y = (trigPolynomial L S c y).re := by
  change evalProfile (k := k) (α := α) y (∑ j ∈ S, modeCLM hL hα₀ hα₁ j (c j)) = _
  rw [map_sum, trigPolynomial_apply]
  change _ = Complex.reCLM (∑ j ∈ S, c j * fourier j y)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact modeCLM_apply_at hL hα₀ hα₁ j (c j) y

theorem ofReal_finiteLittleHolder_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℂ) (hS : ∀ j ∈ S, -j ∈ S)
    (hc : ∀ j ∈ S, c (-j) = conj (c j)) (y : AddCircle L) :
    (finiteLittleHolder (k := k) hL hα₀ hα₁ S c y : ℂ) = trigPolynomial L S c y := by
  rw [finiteLittleHolder_apply]
  exact Complex.conj_eq_iff_re.mp (conj_trigPolynomial S c hS hc y)

theorem fourierCoeff_finiteLittleHolder [Fact (0 < L)] (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℂ) (hS : ∀ j ∈ S, -j ∈ S)
    (hc : ∀ j ∈ S, c (-j) = conj (c j)) (j : ℤ) :
    fourierCoeff (fun y => (finiteLittleHolder (k := k) (Fact.out : 0 < L) hα₀ hα₁ S c y : ℂ)) j =
      if j ∈ S then c j else 0 := by
  have h := funext (ofReal_finiteLittleHolder_apply (k := k) (Fact.out : 0 < L) hα₀ hα₁ S c hS hc)
  rw [h, fourierCoeff_trigPolynomial]

theorem hasDerivWithinAt_finiteLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℝ → ℂ) (d : ℤ → ℂ) {J : Set ℝ} {t : ℝ}
    (hc : ∀ j ∈ S, HasDerivWithinAt (c j) (d j) J t) :
    HasDerivWithinAt (fun r => finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => c j r))
      (finiteLittleHolder (k := k) hL hα₀ hα₁ S d) J t := by
  unfold finiteLittleHolder
  apply HasDerivWithinAt.fun_sum
  intro j hj
  exact (modeCLM hL hα₀ hα₁ j).hasFDerivAt.comp_hasDerivWithinAt t (hc j hj)

theorem continuousOn_finiteLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℝ → ℂ) {J : Set ℝ}
    (hc : ∀ j ∈ S, ContinuousOn (c j) J) :
    ContinuousOn (fun r => finiteLittleHolder (k := k) hL hα₀ hα₁ S (fun j => c j r)) J := by
  unfold finiteLittleHolder
  apply continuousOn_finsetSum S
  intro j hj
  exact (modeCLM (k := k) hL hα₀ hα₁ j).continuous.comp_continuousOn (hc j hj)

/-- The finite frozen path with values in the indicated little Hölder space. -/
noncomputable def finiteHolderSolution (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) (t : ℝ) :
    LittleHolder L k α :=
  finiteLittleHolder hL hα₀ hα₁ S (fun j => modeSolution (frozenSymbol L a b j) (x j) (f j) t)

@[simp]
theorem finiteHolderSolution_zero (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) :
    finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f 0 =
      finiteLittleHolder (k := k) hL hα₀ hα₁ S x := by
  simp [finiteHolderSolution]

theorem ofReal_finiteHolderSolution_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
    (hS : ∀ j ∈ S, -j ∈ S) (hx : ∀ j ∈ S, x (-j) = conj (x j)) {T t : ℝ}
    (hf : ∀ j ∈ S, ∀ r ∈ Icc 0 T, f (-j) r = conj (f j r)) (ht : t ∈ Icc 0 T)
    (y : AddCircle L) :
    (finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f t y : ℂ) =
      finiteSolution (L := L) a b S x f t y := by
  rw [finiteHolderSolution, finiteLittleHolder_apply]
  exact real_finiteSolution a b S x f hS hx hf ht y

theorem hasDerivWithinAt_finiteHolderSolution (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) {T t : ℝ}
    (hf : ∀ j ∈ S, ContinuousOn (f j) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f)
      (finiteLittleHolder (k := k) hL hα₀ hα₁ S
        (fun j => frozenSymbol L a b j * modeSolution (frozenSymbol L a b j) (x j) (f j) t + f j t))
      (Icc 0 T) t := by
  apply hasDerivWithinAt_finiteLittleHolder
  intro j hj
  exact hasDerivWithinAt_modeSolution (frozenSymbol L a b j) (x j) (hf j hj) ht

theorem continuousOn_finiteHolderSolution (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ) (f : ℤ → ℝ → ℂ) {T : ℝ}
    (hf : ∀ j ∈ S, ContinuousOn (f j) (Icc 0 T)) :
    ContinuousOn (finiteHolderSolution (k := k) hL hα₀ hα₁ a b S x f) (Icc 0 T) := by
  intro t ht
  exact (hasDerivWithinAt_finiteHolderSolution hL hα₀ hα₁ a b S x f hf ht).continuousWithinAt

end DropFormation.Manuscript.S07.Lemma03FrozenHolderModes
