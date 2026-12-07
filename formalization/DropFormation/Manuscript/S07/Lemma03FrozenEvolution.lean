import DropFormation.Manuscript.S07.Lemma03FrozenApproximatePaths
import DropFormation.Manuscript.S07.Lemma03FrozenCompletion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Constant-coefficient maximal regularity in Lemma 7.3

The finite Fourier approximants converge in the strong spatial norm and
their derivatives converge in the lower spatial norm. Uniqueness follows
from the exact scalar equation for every normalized Fourier coefficient.
-/

open Filter Set
open scoped Topology

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenEvolution

open Lemma03DyadicCutoffApproximation Lemma03FrozenApproximatePaths Lemma03FrozenCompletion
open Lemma03FrozenCutoffModes Lemma03FrozenHolderModes Lemma03FrozenMode Lemma03FrozenOperator
open Prop01AxialDerivative

variable {L α : ℝ} {k : ℕ} [Fact (0 < L)]

/-- The closed-interval evolution with a derivative in the lower little Hölder space. -/
def IsFrozenEvolution {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)
    (x : LittleHolder L (k + 1) α) (f : C(Icc (0 : ℝ) T, LittleHolder L k α))
    (v : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α)) : Prop :=
  v ⟨0, left_mem_Icc.2 hT⟩ = x ∧
  ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (fun r => lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le (IccExtend hT v r))
      (A (v t) + f t) (Icc 0 T) (t : ℝ)

/-- The frozen equation gives `C¹` time regularity in the lower spatial norm. -/
theorem IsFrozenEvolution.contDiffOn_lower {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    {A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α}
    {x : LittleHolder L (k + 1) α} {f : C(Icc (0 : ℝ) T, LittleHolder L k α)}
    {v : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α)} (hv : IsFrozenEvolution hT hα hα₁ A x f v) :
    ContDiffOn ℝ 1 (fun r => lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le (IccExtend hT v r))
      (Icc 0 T) := by
  let J := lowerAxialOrder (k := k) (Fact.out : 0 < L) hα.le hα₁.le
  change ContDiffOn ℝ 1 (fun r => J (IccExtend hT v r)) (Icc 0 T)
  by_cases hPos : 0 < T
  · have hUnique := uniqueDiffOn_Icc hPos
    apply (contDiffOn_one_iff_derivWithin hUnique).mpr
    refine ⟨fun r hr => (hv.2 ⟨r, hr⟩).differentiableWithinAt, ?_⟩
    have hRhs : Continuous (fun r => A (IccExtend hT v r) + IccExtend hT f r) :=
      (A.continuous.comp v.continuous.Icc_extend').add f.continuous.Icc_extend'
    refine hRhs.continuousOn.congr ?_
    intro r hr
    dsimp only
    rw [IccExtend_of_mem hT (⇑v) hr, IccExtend_of_mem hT (⇑f) hr]
    exact (hv.2 ⟨r, hr⟩).derivWithin (hUnique r hr)
  · have hZero : T = 0 := le_antisymm (le_of_not_gt hPos) hT
    refine (contDiff_const (c := J (IccExtend hT v 0))).contDiffOn.congr ?_
    intro r hr
    have hr₀ : r = 0 := le_antisymm (hr.2.trans_eq hZero) hr.1
    rw [hr₀]

private theorem hasDerivWithinAt_frozenMode {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)
    (hA : ∀ u j, littleHolderFourierCoeffCLM j (A u) =
      frozenSymbol L a b j * littleHolderFourierCoeffCLM j u)
    {x : LittleHolder L (k + 1) α} {f : C(Icc (0 : ℝ) T, LittleHolder L k α)}
    {v : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α)} (hv : IsFrozenEvolution hT hα hα₁ A x f v)
    (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => littleHolderFourierCoeffCLM j (IccExtend hT v r))
      (frozenSymbol L a b j * littleHolderFourierCoeffCLM j (IccExtend hT v t) +
        littleHolderFourierCoeffCLM j (IccExtend hT f t)) (Icc 0 T) t := by
  have hJ (u : LittleHolder L (k + 1) α) :
      littleHolderFourierCoeffCLM j (lowerAxialOrder (k := k) (Fact.out : 0 < L) hα.le hα₁.le u) =
        littleHolderFourierCoeffCLM j u := by
    simp only [littleHolderFourierCoeffCLM_apply, lowerAxialOrder_apply]
  have deriv := (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) j).hasFDerivAt.comp_hasDerivWithinAt
    t (hv.2 ⟨t, ht⟩)
  simpa only [Function.comp_def, map_add, hA, hJ, IccExtend_of_mem hT v ht,
    IccExtend_of_mem hT f ht] using deriv

/-- Uniqueness in the strong path class follows from modal uniqueness. -/
theorem eq_of_isFrozenEvolution {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)
    (hA : ∀ u j, littleHolderFourierCoeffCLM j (A u) =
      frozenSymbol L a b j * littleHolderFourierCoeffCLM j u)
    {x : LittleHolder L (k + 1) α} {f : C(Icc (0 : ℝ) T, LittleHolder L k α)}
    {u v : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α)}
    (hu : IsFrozenEvolution hT hα hα₁ A x f u) (hv : IsFrozenEvolution hT hα hα₁ A x f v) : u = v := by
  apply ContinuousMap.ext
  intro t
  apply eq_of_littleHolderFourierCoeffCLM_eq
  intro j
  have hm := mode_unique_on (frozenSymbol L a b j)
    (hasDerivWithinAt_frozenMode hT hα hα₁ a b A hA hu j)
    (hasDerivWithinAt_frozenMode hT hα hα₁ a b A hA hv j) (by rw [IccExtend_left, IccExtend_left, hu.1, hv.1])
  simpa only [IccExtend_val] using hm t.property

private theorem tendsto_cutoffForcingPath (hα : 0 < α) (hα₁ : α < 1) {T : ℝ}
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) :
    Tendsto (fun N => cutoffForcingPath hα hα₁ N f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
  exact tendstoUniformlyOn_littleHolderCutoff_comp hα hα₁ isCompact_univ f.continuous.continuousOn

private theorem cutoffForcingPath_zero (hα : 0 < α) (hα₁ : α < 1) {T : ℝ}
    (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) : cutoffForcingPath hα hα₁ 0 f = 0 := by
  apply ContinuousMap.ext
  intro t
  change littleHolderCutoff hα hα₁ 0 (f t) = 0
  rw [littleHolderCutoff_eq_finiteLittleHolder]
  simp [cutoffModes, finiteLittleHolder]

private theorem frozenCutoffPath_zero {T : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hα₁ : α < 1)
    (a b : ℝ) (x : LittleHolder L (k + 1) α) (f : C(Icc (0 : ℝ) T, LittleHolder L k α)) :
    frozenCutoffPath hT hα hα₁ a b 0 x f = 0 := by
  apply ContinuousMap.ext
  intro t
  simp [frozenCutoffPath, cutoffModes, finiteHolderSolution, finiteLittleHolder]

/-- Constant positive diffusion gives the exact frozen solution with a time-uniform graph-norm bound. -/
theorem exists_unique_frozenEvolution (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (a₀ aMax bMax Tmax : ℝ)
    (ha₀ : 0 < a₀) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax) :
    ∃ C > 0, ∀ (a b : ℝ), a₀ ≤ a → a ≤ aMax → |b| ≤ bMax →
      ∃ A : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α,
        (∀ u j, littleHolderFourierCoeffCLM j (A u) =
          frozenSymbol L a b j * littleHolderFourierCoeffCLM j u) ∧
        ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ Tmax →
          ∀ (x : LittleHolder L (k + 1) α) (f : C(Icc (0 : ℝ) T, LittleHolder L k α)),
            ∃ v : C(Icc (0 : ℝ) T, LittleHolder L (k + 1) α),
              IsFrozenEvolution hT hα hα₁ A x f v ∧
              (∀ w, IsFrozenEvolution hT hα hα₁ A x f w → w = v) ∧
              ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ C * (‖x‖ + ‖f‖) := by
  obtain ⟨E, hE, hOperator⟩ := exists_frozenOperator L k hα hα₁
  obtain ⟨D, hD, hDiff⟩ := exists_norm_frozenCutoffPath_sub_le L k hα hα₁ a₀ Tmax ha₀
  let K := 1 + aMax * E + bMax
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(1 + K) * D + 1, by positivity, ?_⟩
  intro a b ha hMax hb
  obtain ⟨A, hAnorm, hA⟩ := hOperator a b
  have hAupper : ‖A‖ ≤ K := by
    apply hAnorm.trans
    dsimp only [K]
    rw [abs_of_nonneg (ha₀.le.trans ha)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMax hE.le)) hb
  refine ⟨A, hA, ?_⟩
  intro T hT hTmax x f
  let J := lowerAxialOrder (k := k) (Fact.out : 0 < L) hα.le hα₁.le
  let xN := fun N => littleHolderCutoff hα hα₁ N x
  let fN := fun N => cutoffForcingPath hα hα₁ N f
  let vN := fun N => frozenCutoffPath hT hα hα₁ a b N x f
  have hx : Tendsto xN atTop (𝓝 x) := tendsto_littleHolderCutoff hα hα₁ x
  have hf : Tendsto fN atTop (𝓝 f) := tendsto_cutoffForcingPath hα hα₁ f
  obtain ⟨v, hv, hInit, _, hder⟩ := exists_frozenPath_of_approximation hT hD.le J A hx hf
    (fun N => frozenCutoffPath_initial hT hα hα₁ a b N x f)
    (fun N t => hasDerivWithinAt_frozenCutoffPath hT hα hα₁ a b A hA N x f t)
    (hDiff hT a b ha hTmax x f)
  have hvSol : IsFrozenEvolution hT hα hα₁ A x f v := ⟨hInit, hder⟩
  refine ⟨v, hvSol, fun w hw => eq_of_isFrozenEvolution hT hα hα₁ a b A hA hw hvSol, ?_⟩
  have hx0 : xN 0 = 0 := by
    dsimp only [xN]
    rw [littleHolderCutoff_eq_finiteLittleHolder]
    simp [cutoffModes, finiteLittleHolder]
  have hApprox (N : ℕ) : ‖vN N‖ ≤ D * (‖xN N‖ + ‖fN N‖) := by
    have hb : ‖vN N - vN 0‖ ≤ D * (‖xN N - xN 0‖ + ‖fN N - fN 0‖) :=
      hDiff hT a b ha hTmax x f N 0
    rw [show vN 0 = 0 from frozenCutoffPath_zero hT hα hα₁ a b x f, hx0,
      show fN 0 = 0 from cutoffForcingPath_zero hα hα₁ f, sub_zero, sub_zero, sub_zero] at hb
    exact hb
  have hvNorm : ‖v‖ ≤ D * (‖x‖ + ‖f‖) :=
    le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul (hx.norm.add hf.norm)) hApprox
  have hRhs : ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ K * ‖v‖ + ‖f‖ := by
    apply (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hK (norm_nonneg v))
      (norm_nonneg f))).mpr
    intro t
    change ‖A (v t) + f t‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add
      ((A.le_opNorm (v t)).trans (mul_le_mul hAupper (v.norm_coe_le_norm t) (norm_nonneg _) hK))
      (f.norm_coe_le_norm t))
  calc
    _ ≤ ‖v‖ + (K * ‖v‖ + ‖f‖) := add_le_add le_rfl hRhs
    _ = (1 + K) * ‖v‖ + ‖f‖ := by ring
    _ ≤ (1 + K) * (D * (‖x‖ + ‖f‖)) + (‖x‖ + ‖f‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hvNorm (by positivity)) (le_add_of_nonneg_left (norm_nonneg _))
    _ = ((1 + K) * D + 1) * (‖x‖ + ‖f‖) := by ring

end DropFormation.Manuscript.S07.Lemma03FrozenEvolution
