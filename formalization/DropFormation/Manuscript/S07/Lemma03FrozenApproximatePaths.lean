import DropFormation.Manuscript.S07.Lemma03FrozenHolderBound
import DropFormation.Manuscript.S07.Lemma03FrozenOperator
import Mathlib.Topology.Order.ProjIcc

/-!
# Finite-mode cutoff paths for the frozen evolution

Both data are projected with the same Fourier cutoff. The resulting
path is continuous in the higher little Hölder space and its derivative
in the lower space satisfies the full frozen equation on the interval.
-/

open Filter Set
open scoped ComplexConjugate Topology

namespace DropFormation.Manuscript.S07.Lemma03FrozenApproximatePaths

open Lemma03DyadicCutoffApproximation Lemma03FrozenCutoffModes Lemma03FrozenFiniteLinearity
open Lemma03FrozenHolderBound Lemma03FrozenHolderModes Lemma03FrozenMode Lemma03FrozenOperator
open Lemma03FrozenReal Prop01AxialDerivative

variable {L α : ℝ} {k : ℕ} [Fact (0 < L)]

/-- The time-dependent forcing with a fixed spatial Fourier cutoff. -/
noncomputable def cutoffForcingPath (hα : 0 < α) (hα₁ : α < 1) (N : ℕ) {T : ℝ}
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) : C(Icc (0 : ℝ) T, LittleHolder L k α) :=
  (littleHolderCutoff hα hα₁ N).compLeftContinuous ℝ (Icc (0 : ℝ) T) f

private noncomputable def timeCoefficients {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (j : ℤ) (r : ℝ) : ℂ :=
  cutoffCoeff N (IccExtend hT f r) j

private theorem continuous_timeCoefficients {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (j : ℤ) : Continuous (timeCoefficients hT N f j) :=
  (continuous_cutoffCoeff N j).comp f.continuous.Icc_extend'

private theorem timeCoefficients_neg {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (j : ℤ) (r : ℝ) :
    timeCoefficients hT N f (-j) r = conj (timeCoefficients hT N f j r) :=
  cutoffCoeff_neg N (IccExtend hT f r) j

/-- The finite Fourier solution with the manuscript's spatial cutoffs of both data. -/
noncomputable def frozenCutoffPath {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (N : ℕ) (x : LittleHolder L (k + 1) α)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α) :=
  ⟨fun r => finiteHolderSolution (Fact.out : 0 < L) hα.le hα₁.le a b (cutoffModes L N)
    (cutoffCoeff N x) (timeCoefficients hT N f) r,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_finiteHolderSolution
      (Fact.out : 0 < L) hα.le hα₁.le a b (cutoffModes L N) (cutoffCoeff N x) (timeCoefficients hT N f)
      (fun j _ => (continuous_timeCoefficients hT N f j).continuousOn))⟩

theorem frozenCutoffPath_initial {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (N : ℕ) (x : LittleHolder L (k + 1) α)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) :
    frozenCutoffPath hT hα hα₁ a b N x f ⟨0, left_mem_Icc.2 hT⟩ = littleHolderCutoff hα hα₁ N x := by
  rw [littleHolderCutoff_eq_finiteLittleHolder]
  exact finiteHolderSolution_zero _ _ _ a b (cutoffModes L N) (cutoffCoeff N x) (timeCoefficients hT N f)

/-- The finite cutoff path satisfies the frozen equation with derivatives in the lower spatial norm. -/
theorem hasDerivWithinAt_frozenCutoffPath {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)
    (hA : ∀ u j, littleHolderFourierCoeffCLM j (A u) =
      frozenSymbol L a b j * littleHolderFourierCoeffCLM j u)
    (N : ℕ) (x : LittleHolder L (k + 1) α) (f : C(Icc (0 : ℝ) T, LittleHolder L k α))
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r => lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le
        (IccExtend hT (frozenCutoffPath hT hα hα₁ a b N x f) r))
      (A (frozenCutoffPath hT hα hα₁ a b N x f t) + cutoffForcingPath hα hα₁ N f t)
      (Icc 0 T) (t : ℝ) := by
  let S := cutoffModes L N
  let x₀ := cutoffCoeff N x
  let f₀ := timeCoefficients hT N f
  let c (j : ℤ) := modeSolution (frozenSymbol L a b j) (x₀ j) (f₀ j) t
  have hc (j : ℤ) (_ : j ∈ S) : c (-j) = conj (c j) :=
    modeSolution_frozen_neg L a b j x₀ f₀ (cutoffCoeff_neg N x j)
      (fun r _ => timeCoefficients_neg hT N f j r) t.property
  have hA₀ : A (frozenCutoffPath hT hα hα₁ a b N x f t) =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => frozenSymbol L a b j * c j) :=
    frozenOperator_finiteLittleHolder hα.le hα₁.le a b A hA S c
      (fun _ hj => neg_mem_cutoffModes hj) hc
  have hF : cutoffForcingPath hα hα₁ N f t =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (fun j => f₀ j t) := by
    change littleHolderCutoff hα hα₁ N (f t) = _
    dsimp only [S, f₀, timeCoefficients]
    rw [littleHolderCutoff_eq_finiteLittleHolder]
    simp only [IccExtend_val]
  rw [hA₀, hF, ← finiteLittleHolder_add]
  have hder := hasDerivWithinAt_finiteHolderSolution (k := k) (Fact.out : 0 < L) hα.le hα₁.le
    a b S x₀ f₀ (fun j _ => (continuous_timeCoefficients hT N f j).continuousOn) t.property
  refine hder.congr_of_mem ?_ t.property
  intro r hr
  rw [IccExtend_of_mem hT _ hr]
  apply Subtype.ext
  apply Subtype.ext
  funext y
  change lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le
      (finiteHolderSolution (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le a b S x₀ f₀ r) y =
    finiteHolderSolution (k := k) (Fact.out : 0 < L) hα.le hα₁.le a b S x₀ f₀ r y
  simp only [lowerAxialOrder_apply, finiteHolderSolution, finiteLittleHolder_apply]

private theorem frozenCutoffPath_eq_finite_of_subset {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (hα₁ : α < 1) (a b : ℝ) (N : ℕ) (x : LittleHolder L (k + 1) α)
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (t : Icc (0 : ℝ) T)
    {S : Finset ℤ} (hS : cutoffModes L N ⊆ S) :
    frozenCutoffPath hT hα hα₁ a b N x f t =
      finiteHolderSolution (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le a b S
        (cutoffCoeff N x) (timeCoefficients hT N f) t := by
  apply finiteHolderSolution_eq_of_subset _ _ _ a b _ _ _ hS
  · exact fun _ _ hj => cutoffCoeff_eq_zero_of_not_mem x hj
  · intro j _ hj
    funext r
    exact cutoffCoeff_eq_zero_of_not_mem (IccExtend hT f r) hj

private theorem cutoffForcingPath_eq_finite_of_subset {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (hα₁ : α < 1) (N : ℕ) (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (t : Icc (0 : ℝ) T)
    {S : Finset ℤ} (hS : cutoffModes L N ⊆ S) :
    cutoffForcingPath hα hα₁ N f t =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S
        (fun j => timeCoefficients hT N f j t) := by
  change littleHolderCutoff hα hα₁ N (f t) = _
  rw [littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N (f t) hS]
  simp only [timeCoefficients, IccExtend_val]

/-- Uniform cutoff-path differences are bounded by the differences of the projected data. -/
theorem exists_norm_frozenCutoffPath_sub_le (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (a₀ Tmax : ℝ) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 ≤ T) (a b : ℝ), a₀ ≤ a → T ≤ Tmax →
      ∀ (x : LittleHolder L (k + 1) α) (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) (N M : ℕ),
      ‖frozenCutoffPath hT hα hα₁ a b N x f - frozenCutoffPath hT hα hα₁ a b M x f‖ ≤
        C * (‖littleHolderCutoff hα hα₁ N x - littleHolderCutoff hα hα₁ M x‖ +
          ‖cutoffForcingPath hα hα₁ N f - cutoffForcingPath hα hα₁ M f‖) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_finiteHolderSolution_le L k hα hα₁ a₀ Tmax ha₀
  refine ⟨C, hC, ?_⟩
  intro T hT a b ha hMax x f N M
  let S := cutoffModes L (max N M)
  have hN : cutoffModes L N ⊆ S := cutoffModes_mono (le_max_left _ _)
  have hM : cutoffModes L M ⊆ S := cutoffModes_mono (le_max_right _ _)
  let d (j : ℤ) := cutoffCoeff N x j - cutoffCoeff M x j
  let g (j : ℤ) (r : ℝ) := timeCoefficients hT N f j r - timeCoefficients hT M f j r
  let F := cutoffForcingPath hα hα₁ N f - cutoffForcingPath hα hα₁ M f
  have hd (j : ℤ) (_ : j ∈ S) : d (-j) = conj (d j) := by
    simp only [d, cutoffCoeff_neg, map_sub]
  have hg (j : ℤ) (_ : j ∈ S) (r : ℝ) (_ : r ∈ Icc 0 T) : g (-j) r = conj (g j r) := by
    simp only [g, timeCoefficients_neg, map_sub]
  have hgCont (j : ℤ) (_ : j ∈ S) : ContinuousOn (g j) (Icc 0 T) :=
    ((continuous_timeCoefficients hT N f j).sub (continuous_timeCoefficients hT M f j)).continuousOn
  have hx : finiteLittleHolder (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le S d =
      littleHolderCutoff hα hα₁ N x - littleHolderCutoff hα hα₁ M x := by
    rw [littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N x hN,
      littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ M x hM]
    exact finiteLittleHolder_sub _ _ _ S _ _
  have hf (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (fun j => g j r)‖ ≤ ‖F‖ := by
    have heq : finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (fun j => g j r) =
        F ⟨r, hr⟩ := by
      change _ = cutoffForcingPath hα hα₁ N f ⟨r, hr⟩ - cutoffForcingPath hα hα₁ M f ⟨r, hr⟩
      rw [cutoffForcingPath_eq_finite_of_subset hT hα hα₁ N f ⟨r, hr⟩ hN,
        cutoffForcingPath_eq_finite_of_subset hT hα hα₁ M f ⟨r, hr⟩ hM]
      exact finiteLittleHolder_sub _ _ _ S _ _
    rw [heq]
    exact F.norm_coe_le_norm ⟨r, hr⟩
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.2 hT⟩⟩
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  have ht : frozenCutoffPath hT hα hα₁ a b N x f t - frozenCutoffPath hT hα hα₁ a b M x f t =
      finiteHolderSolution (k := k + 1) (Fact.out : 0 < L) hα.le hα₁.le a b S d g t := by
    rw [frozenCutoffPath_eq_finite_of_subset hT hα hα₁ a b N x f t hN,
      frozenCutoffPath_eq_finite_of_subset hT hα hα₁ a b M x f t hM]
    exact (finiteHolderSolution_sub _ _ _ a b S (cutoffCoeff N x) (cutoffCoeff M x)
      (timeCoefficients hT N f) (timeCoefficients hT M f)
      (fun j _ => (continuous_timeCoefficients hT N f j).continuousOn)
      (fun j _ => (continuous_timeCoefficients hT M f j).continuousOn) t.property).symm
  change ‖frozenCutoffPath hT hα hα₁ a b N x f t - frozenCutoffPath hT hα hα₁ a b M x f t‖ ≤ _
  rw [ht, ← hx]
  exact hBound a b S d g ha hMax t.property (fun _ hj => neg_mem_cutoffModes hj)
    hd hg hgCont (norm_nonneg F) hf

end DropFormation.Manuscript.S07.Lemma03FrozenApproximatePaths
