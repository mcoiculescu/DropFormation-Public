import DropFormation.Manuscript.S07.Lemma03DyadicCutoffApproximation
import DropFormation.Manuscript.S07.Lemma03FrozenBlocks
import DropFormation.Manuscript.S07.Lemma03FrozenHolderModes

/-!
# Finite frozen data from the periodic Fourier cutoffs

The dyadic prefix has one finite frequency set independent of the profile.
The cutoff symbols are even, so the coefficients retain the conjugate
symmetry of the real data. This identifies the spatial cutoff with the
finite real data used in the mode solution.
-/

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace DropFormation.Manuscript.S07.Lemma03FrozenCutoffModes

attribute [local instance 1500] NormedSpace.complexToReal

open Lemma03Bernstein Lemma03Convolution Lemma03DyadicCutoff
open Lemma03DyadicCutoffApproximation Lemma03FrozenBlocks Lemma03FrozenFourier
open Lemma03FrozenHolderModes Lemma03FrozenReal
open Lemma03PeriodicHolderReconstruction Lemma03PeriodicReconstruction

noncomputable section

variable {L α : ℝ} {k : ℕ}

private theorem low_neg (ξ : ℝ) : low (-ξ) = low ξ := by
  unfold low
  rw [sub_neg_eq_add, ← sub_eq_add_neg 2 ξ, mul_comm]

/-- Every periodic block weight is an even function of the frequency. -/
theorem block_neg (n : ℕ) (ξ : ℝ) : block n (-ξ) = block n ξ := by
  cases n with
  | zero => exact low_neg ξ
  | succ n => simp only [block, neg_div, low_neg]

/-- The common finite support of the first `N` periodic blocks. -/
def cutoffModes (L : ℝ) (N : ℕ) : Finset ℤ :=
  (Finset.range N).biUnion (periodicBlockModes L)

variable [Fact (0 < L)]

theorem mem_cutoffModes_iff {N : ℕ} {m : ℤ} :
    m ∈ cutoffModes L N ↔ ∃ n < N, block n ((m : ℝ) / L) ≠ 0 := by
  simp only [cutoffModes, Finset.mem_biUnion, Finset.mem_range, mem_periodicBlockModes]

theorem neg_mem_cutoffModes {N : ℕ} {m : ℤ} (hm : m ∈ cutoffModes L N) :
    -m ∈ cutoffModes L N := by
  obtain ⟨n, hn, hblock⟩ := mem_cutoffModes_iff.mp hm
  exact mem_cutoffModes_iff.mpr ⟨n, hn, by
    simpa only [Int.cast_neg, neg_div, block_neg] using hblock⟩

theorem cutoffModes_mono {M N : ℕ} (h : M ≤ N) : cutoffModes L M ⊆ cutoffModes L N := by
  intro m hm
  obtain ⟨n, hn, hblock⟩ := mem_cutoffModes_iff.mp hm
  exact mem_cutoffModes_iff.mpr ⟨n, hn.trans_le h, hblock⟩

/-- The exact Fourier coefficient of the complex dyadic prefix. -/
def cutoffCoeff (N : ℕ) (f : LittleHolder L k α) (m : ℤ) : ℂ :=
  fourierCoeff (complexFourierPrefix N (continuousLittleProfile f)) m

theorem cutoffCoeff_eq_sum (N : ℕ) (f : LittleHolder L k α) (m : ℤ) :
    cutoffCoeff N f m =
      ∑ n ∈ Finset.range N, (block n ((m : ℝ) / L) : ℂ) *
        fourierCoeff (complexProfile (continuousLittleProfile f)) m :=
  fourierCoeff_complexFourierPrefix N (continuousLittleProfile f) m

theorem cutoffCoeff_eq_zero_of_not_mem {N : ℕ} (f : LittleHolder L k α) {m : ℤ}
    (hm : m ∉ cutoffModes L N) : cutoffCoeff N f m = 0 := by
  rw [cutoffCoeff_eq_sum]
  apply Finset.sum_eq_zero
  intro n hn
  have hzero : block n ((m : ℝ) / L) = 0 := by
    by_contra hnonzero
    exact hm (mem_cutoffModes_iff.mpr ⟨n, Finset.mem_range.mp hn, hnonzero⟩)
  rw [hzero, Complex.ofReal_zero, zero_mul]

theorem cutoffCoeff_neg (N : ℕ) (f : LittleHolder L k α) (m : ℤ) :
    cutoffCoeff N f (-m) = conj (cutoffCoeff N f m) := by
  have hf : fourierCoeff (complexProfile (continuousLittleProfile f)) (-m) =
      conj (fourierCoeff (complexProfile (continuousLittleProfile f)) m) :=
    fourierCoeff_ofReal_neg (fun x => f x) m
  rw [cutoffCoeff_eq_sum, cutoffCoeff_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Int.cast_neg, neg_div, block_neg, hf, map_mul, Complex.conj_ofReal]

theorem complexFourierPrefix_eq_trigPolynomial_cutoffModes (N : ℕ)
    (f : LittleHolder L k α) :
    complexFourierPrefix N (continuousLittleProfile f) =
      trigPolynomial L (cutoffModes L N) (cutoffCoeff N f) := by
  apply DFunLike.coe_injective
  apply eq_of_fourierCoeff_eq (complexFourierPrefix N (continuousLittleProfile f)).continuous
    (trigPolynomial L (cutoffModes L N) (cutoffCoeff N f)).continuous
  intro m
  change cutoffCoeff N f m = fourierCoeff (trigPolynomial L (cutoffModes L N) (cutoffCoeff N f)) m
  rw [fourierCoeff_trigPolynomial]
  by_cases hm : m ∈ cutoffModes L N
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    exact cutoffCoeff_eq_zero_of_not_mem f hm

theorem complexFourierPrefix_eq_trigPolynomial_of_subset (N : ℕ)
    (f : LittleHolder L k α) {S : Finset ℤ} (hS : cutoffModes L N ⊆ S) :
    complexFourierPrefix N (continuousLittleProfile f) = trigPolynomial L S (cutoffCoeff N f) := by
  rw [complexFourierPrefix_eq_trigPolynomial_cutoffModes]
  apply ContinuousMap.ext
  intro y
  rw [trigPolynomial_apply, trigPolynomial_apply]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [cutoffCoeff_eq_zero_of_not_mem f hm, zero_mul]

/-- The smooth spatial cutoff is exactly the finite-mode little Hölder profile. -/
theorem littleHolderCutoff_eq_finiteLittleHolder_of_subset (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) {S : Finset ℤ} (hS : cutoffModes L N ⊆ S) :
    littleHolderCutoff hα hα₁ N f =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (cutoffCoeff N f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext y
  change littleHolderCutoff hα hα₁ N f y =
    finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le S (cutoffCoeff N f) y
  rw [littleHolderCutoff_apply, periodicFourierPrefix_eq_re,
    finiteLittleHolder_apply, complexFourierPrefix_eq_trigPolynomial_of_subset N f hS]

theorem littleHolderCutoff_eq_finiteLittleHolder (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) :
    littleHolderCutoff hα hα₁ N f =
      finiteLittleHolder (k := k) (Fact.out : 0 < L) hα.le hα₁.le
        (cutoffModes L N) (cutoffCoeff N f) :=
  littleHolderCutoff_eq_finiteLittleHolder_of_subset hα hα₁ N f (fun _ hm => hm)

/-- The real cutoff recovers the full complex prefix because its coefficients
are conjugate-symmetric on the fixed symmetric support. -/
theorem ofReal_littleHolderCutoff_apply (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) (y : AddCircle L) :
    (littleHolderCutoff hα hα₁ N f y : ℂ) =
      complexFourierPrefix N (continuousLittleProfile f) y := by
  rw [littleHolderCutoff_eq_finiteLittleHolder, complexFourierPrefix_eq_trigPolynomial_cutoffModes]
  exact ofReal_finiteLittleHolder_apply (k := k) (Fact.out : 0 < L) hα.le hα₁.le
    (cutoffModes L N) (cutoffCoeff N f) (fun _ hm => neg_mem_cutoffModes hm)
    (fun m _ => cutoffCoeff_neg N f m) y

theorem fourierCoeff_ofReal_littleHolderCutoff (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) (m : ℤ) :
    fourierCoeff (fun y => (littleHolderCutoff hα hα₁ N f y : ℂ)) m = cutoffCoeff N f m :=
  congrArg (fun g : AddCircle L → ℂ => fourierCoeff g m)
    (funext (ofReal_littleHolderCutoff_apply hα hα₁ N f))

private theorem norm_continuousLittleProfile_le (f : LittleHolder L k α) :
    ‖continuousLittleProfile f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty (continuousLittleProfile f)).mpr
  intro y
  have h := (lipschitzWith_holderProfile_eval (k := k) (α := α) y).dist_le_mul f.val 0
  rw [NNReal.coe_one, one_mul] at h
  change dist (f y) 0 ≤ dist f.val 0 at h
  change ‖f y‖ ≤ ‖f.val‖
  simpa only [dist_zero_right] using h

/-- Passage to the underlying profile is bounded by one in the supremum norm. -/
def continuousLittleProfileCLM : LittleHolder L k α →L[ℝ] C(AddCircle L, ℝ) :=
  (show LittleHolder L k α →ₗ[ℝ] C(AddCircle L, ℝ) from
    { toFun := continuousLittleProfile
      map_add' f g := ContinuousMap.ext (fun y => littleHolder_add_apply f g y)
      map_smul' c f := ContinuousMap.ext (fun y => littleHolder_smul_apply c f y) }).mkContinuous 1
    (fun f => by
      change ‖continuousLittleProfile f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_continuousLittleProfile_le f)

/-- Haar Fourier coefficient evaluation on the little Hölder data space. -/
def littleHolderFourierCoeffCLM (m : ℤ) : LittleHolder L k α →L[ℝ] ℂ :=
  ((fourierCoeffCLM L m).restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle L)).comp continuousLittleProfileCLM)

@[simp] theorem littleHolderFourierCoeffCLM_apply (m : ℤ) (f : LittleHolder L k α) :
    littleHolderFourierCoeffCLM m f = fourierCoeff (fun y : AddCircle L => (f y : ℂ)) m := rfl

@[simp] theorem littleHolderFourierCoeffCLM_cutoff (hα : 0 < α) (hα₁ : α < 1)
    (N : ℕ) (f : LittleHolder L k α) (m : ℤ) :
    littleHolderFourierCoeffCLM m (littleHolderCutoff hα hα₁ N f) = cutoffCoeff N f m := by
  rw [littleHolderFourierCoeffCLM_apply]
  exact fourierCoeff_ofReal_littleHolderCutoff hα hα₁ N f m

/-- Each coefficient of cutoff data depends continuously on the little Hölder profile. -/
theorem continuous_cutoffCoeff (N : ℕ) (m : ℤ) :
    Continuous (fun f : LittleHolder L k α => cutoffCoeff N f m) := by
  have hf : Continuous (fun f : LittleHolder L k α =>
      fourierCoeff (complexProfile (continuousLittleProfile f)) m) :=
    (littleHolderFourierCoeffCLM (L := L) (k := k) (α := α) m).continuous
  simp_rw [cutoffCoeff_eq_sum]
  exact continuous_finsetSum (Finset.range N) (fun _ _ => continuous_const.mul hf)

theorem continuousOn_cutoffCoeff_comp {T : Type*} [TopologicalSpace T]
    (N : ℕ) (m : ℤ) {s : Set T} {f : T → LittleHolder L k α} (hf : ContinuousOn f s) :
    ContinuousOn (fun t => cutoffCoeff N (f t) m) s :=
  (continuous_cutoffCoeff N m).comp_continuousOn hf

end

end DropFormation.Manuscript.S07.Lemma03FrozenCutoffModes
