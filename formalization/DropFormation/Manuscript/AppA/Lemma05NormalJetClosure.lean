import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppA.Lemma05NormalMomentumOperators
import DropFormation.Manuscript.AppA.Lemma05NormalMomentumPhysical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-!
# Horizontal weak derivatives in the normal recovery step

The weak product rule preserves square-integrable horizontal derivatives
under multiplication by smooth coefficients on a bounded patch. Smooth
data also have square-integrable derivatives in all coordinate directions.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalJetClosure

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal
open Lemma03LocalMollify Lemma05NormalShear Lemma05NormalWeak
open Lemma05NormalMomentumAlgebra Lemma05NormalMomentumOperators
open Lemma05NormalMomentumPhysical (regular regular_apply)

noncomputable section

variable {Ω : Opens Cartesian}

/-- The functional is integration against a square-integrable scalar field on the patch. -/
def HasL2Representative (T : TestFunctional Ω) : Prop :=
  ∃ f : Cartesian → ℝ, MemLp f 2 (volume.restrict (Ω : Set Cartesian)) ∧ T = regular f

theorem hasL2Representative_iff_integral (T : TestFunctional Ω) :
    HasL2Representative T ↔ ∃ f : Cartesian → ℝ,
      MemLp f 2 (volume.restrict (Ω : Set Cartesian)) ∧
        ∀ φ : ScalarTest Ω, T φ = ∫ x in (Ω : Set Cartesian), φ x * f x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, regular_apply hf⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, LinearMap.ext fun φ => (h φ).trans (regular_apply hf φ).symm⟩

private theorem integrable_test_mul (φ : ScalarTest Ω) {f : Cartesian → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set Cartesian))) :
    Integrable (fun x => φ x * f x) (volume.restrict (Ω : Set Cartesian)) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
    MemLp (φ : Cartesian → ℝ) 2 (volume.restrict (Ω : Set Cartesian))).integrable_mul hf

theorem HasL2Representative.zero : HasL2Representative (0 : TestFunctional Ω) := by
  apply (hasL2Representative_iff_integral _).2
  exact ⟨0, MemLp.zero, fun φ => by simp⟩

theorem HasL2Representative.add {T S : TestFunctional Ω}
    (hT : HasL2Representative T) (hS : HasL2Representative S) : HasL2Representative (T + S) := by
  obtain ⟨f, hf, rfl⟩ := hT
  obtain ⟨g, hg, rfl⟩ := hS
  apply (hasL2Representative_iff_integral _).2
  refine ⟨fun x => f x + g x, hf.add hg, fun φ => ?_⟩
  simp only [LinearMap.add_apply, regular_apply hf, regular_apply hg, mul_add]
  exact (integral_add (integrable_test_mul φ hf) (integrable_test_mul φ hg)).symm

theorem HasL2Representative.smul {T : TestFunctional Ω}
    (hT : HasL2Representative T) (c : ℝ) : HasL2Representative (c • T) := by
  obtain ⟨f, hf, rfl⟩ := hT
  apply (hasL2Representative_iff_integral _).2
  refine ⟨fun x => c * f x, hf.const_mul c, fun φ => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, regular_apply hf, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem HasL2Representative.sub {T S : TestFunctional Ω}
    (hT : HasL2Representative T) (hS : HasL2Representative S) : HasL2Representative (T - S) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S]
  exact hT.add (hS.smul (-1))

theorem HasL2Representative.sum {ι : Type*} (s : Finset ι) {T : ι → TestFunctional Ω}
    (hT : ∀ i ∈ s, HasL2Representative (T i)) : HasL2Representative (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (HasL2Representative.zero (Ω := Ω))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hT i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

private def mulTest (g : Cartesian → ℝ) (hg : ContDiff ℝ ∞ g) (φ : ScalarTest Ω) :
    ScalarTest Ω where
  toFun x := g x * φ x
  contDiff' := hg.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

@[simp] private theorem mulTest_apply {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g)
    (φ : ScalarTest Ω) (x : Cartesian) : mulTest g hg φ x = g x * φ x := rfl

/-- Multiplication of compactly supported tests by a smooth scalar coefficient. -/
def mulTestOperator {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) : TestOperator Ω where
  toFun := mulTest g hg
  map_add' φ ψ := by
    ext x
    exact mul_add (g x) (φ x) (ψ x)
  map_smul' c φ := by
    ext x
    change g x * (c * φ x) = c * (g x * φ x)
    ring

@[simp] theorem mulTestOperator_apply {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g)
    (φ : ScalarTest Ω) (x : Cartesian) : mulTestOperator hg φ x = g x * φ x := rfl

/-- Multiplication of a distribution by a smooth scalar coefficient. -/
def mulDistribution {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (T : TestFunctional Ω) :
    TestFunctional Ω := T.comp (mulTestOperator hg)

@[simp] theorem mulDistribution_apply {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g)
    (T : TestFunctional Ω) (φ : ScalarTest Ω) :
    mulDistribution hg T φ = T (mulTestOperator hg φ) := rfl

private theorem exists_norm_bound {g : Cartesian → ℝ}
    (hg : Continuous g) (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) :
    ∃ C : ℝ, ∀ x ∈ (Ω : Set Cartesian), ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.bddAbove_image hg.norm.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ (subset_closure hx))⟩

theorem HasL2Representative.mul {T : TestFunctional Ω} (hT : HasL2Representative T)
    (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasL2Representative (mulDistribution hg T) := by
  obtain ⟨f, hf, rfl⟩ := hT
  obtain ⟨C, hC⟩ := exists_norm_bound hg.continuous hΩ
  have hgLp : MemLp g ⊤ (volume.restrict (Ω : Set Cartesian)) :=
    memLp_top_of_bound hg.continuous.aestronglyMeasurable C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono hC)
  apply (hasL2Representative_iff_integral _).2
  refine ⟨fun x => g x * f x, hf.mul' hgLp, fun φ => ?_⟩
  rw [mulDistribution_apply, regular_apply hf]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [mulTestOperator_apply]
    ring)

/-- Classical differentiation of a coefficient along a Cartesian coordinate. -/
def coefficientDerivative (i : Fin 3) (g : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  fderiv ℝ g x (axis i)

theorem contDiff_coefficientDerivative (i : Fin 3) {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (coefficientDerivative i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- Distributional differentiation along a Cartesian coordinate. -/
def coordinateDerivative (i : Fin 3) : TestFunctional Ω →ₗ[ℝ] TestFunctional Ω where
  toFun := physicalDerivative (testDerivative i)
  map_add' T S := by
    apply LinearMap.ext
    intro φ
    change -(T (testDerivative i φ) + S (testDerivative i φ)) =
      -T (testDerivative i φ) + -S (testDerivative i φ)
    exact neg_add _ _
  map_smul' c T := by
    apply LinearMap.ext
    intro φ
    change -(c * T (testDerivative i φ)) = c * -T (testDerivative i φ)
    exact (mul_neg _ _).symm

@[simp] theorem coordinateDerivative_apply (i : Fin 3) (T : TestFunctional Ω) (φ : ScalarTest Ω) :
    coordinateDerivative i T φ = -T (testDerivative i φ) := rfl

theorem coordinateDerivative_two (T : TestFunctional Ω) :
    coordinateDerivative 2 T = normalDerivative T := rfl

theorem coordinateDerivative_commutes (i j : Fin 3) (T : TestFunctional Ω) :
    coordinateDerivative i (coordinateDerivative j T) =
      coordinateDerivative j (coordinateDerivative i T) := by
  apply LinearMap.ext
  intro φ
  simp only [coordinateDerivative_apply, testDerivative_commute j i φ]

private theorem testDerivative_mulTestOperator (i : Fin 3) {g : Cartesian → ℝ}
    (hg : ContDiff ℝ ∞ g) (φ : ScalarTest Ω) :
    testDerivative i (mulTestOperator hg φ) = mulTestOperator hg (testDerivative i φ) +
      mulTestOperator (contDiff_coefficientDerivative i hg) φ := by
  ext x
  change testDerivative i (mulTestOperator hg φ) x = mulTestOperator hg (testDerivative i φ) x +
    mulTestOperator (contDiff_coefficientDerivative i hg) φ x
  rw [testDerivative_apply, funext (mulTestOperator_apply hg φ),
    fderiv_fun_mul (hg.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x),
    mulTestOperator_apply, mulTestOperator_apply, testDerivative_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, coefficientDerivative]
  ring

/-- The weak product rule follows by applying the ordinary product rule to the test. -/
theorem coordinateDerivative_mulDistribution (i : Fin 3) {g : Cartesian → ℝ}
    (hg : ContDiff ℝ ∞ g) (T : TestFunctional Ω) :
    coordinateDerivative i (mulDistribution hg T) =
      mulDistribution hg (coordinateDerivative i T) +
        mulDistribution (contDiff_coefficientDerivative i hg) T := by
  apply LinearMap.ext
  intro φ
  simp only [coordinateDerivative_apply, mulDistribution_apply, LinearMap.add_apply,
    testDerivative_mulTestOperator, map_add]
  ring

/-- The derivative corresponding to a list of indices, applied in list order. -/
def coordinateDerivatives : List (Fin 3) → TestFunctional Ω →ₗ[ℝ] TestFunctional Ω
  | [] => LinearMap.id
  | i :: w => (coordinateDerivatives w).comp (coordinateDerivative i)

/-- Iterated weak derivatives in the two tangential coordinate directions. -/
def horizontalDerivatives (w : List (Fin 2)) : TestFunctional Ω →ₗ[ℝ] TestFunctional Ω :=
  coordinateDerivatives (w.map Fin.castSucc)

@[simp] theorem horizontalDerivatives_nil (T : TestFunctional Ω) : horizontalDerivatives [] T = T := rfl

@[simp] theorem horizontalDerivatives_cons (i : Fin 2) (w : List (Fin 2)) (T : TestFunctional Ω) :
    horizontalDerivatives (i :: w) T = horizontalDerivatives w (coordinateDerivative i.castSucc T) := rfl

/-- Every iterated horizontal derivative is represented by a square-integrable field. -/
def AllHorizontalRepresentatives (T : TestFunctional Ω) : Prop :=
  ∀ w : List (Fin 2), HasL2Representative (horizontalDerivatives w T)

theorem AllHorizontalRepresentatives.hasL2Representative {T : TestFunctional Ω}
    (hT : AllHorizontalRepresentatives T) : HasL2Representative T := hT []

theorem AllHorizontalRepresentatives.horizontal {T : TestFunctional Ω}
    (hT : AllHorizontalRepresentatives T) (i : Fin 2) :
    AllHorizontalRepresentatives (coordinateDerivative i.castSucc T) := fun w => hT (i :: w)

theorem AllHorizontalRepresentatives.zero : AllHorizontalRepresentatives (0 : TestFunctional Ω) := by
  intro w
  rw [map_zero]
  exact HasL2Representative.zero

theorem AllHorizontalRepresentatives.add {T S : TestFunctional Ω}
    (hT : AllHorizontalRepresentatives T) (hS : AllHorizontalRepresentatives S) :
    AllHorizontalRepresentatives (T + S) := by
  intro w
  rw [map_add]
  exact (hT w).add (hS w)

theorem AllHorizontalRepresentatives.smul {T : TestFunctional Ω}
    (hT : AllHorizontalRepresentatives T) (c : ℝ) : AllHorizontalRepresentatives (c • T) := by
  intro w
  rw [map_smul]
  exact (hT w).smul c

theorem AllHorizontalRepresentatives.sub {T S : TestFunctional Ω}
    (hT : AllHorizontalRepresentatives T) (hS : AllHorizontalRepresentatives S) :
    AllHorizontalRepresentatives (T - S) := by
  intro w
  rw [map_sub]
  exact (hT w).sub (hS w)

theorem AllHorizontalRepresentatives.sum {ι : Type*} (s : Finset ι) {T : ι → TestFunctional Ω}
    (hT : ∀ i ∈ s, AllHorizontalRepresentatives (T i)) :
    AllHorizontalRepresentatives (∑ i ∈ s, T i) := by
  intro w
  rw [map_sum]
  exact HasL2Representative.sum s fun i hi => hT i hi w

theorem AllHorizontalRepresentatives.mul {T : TestFunctional Ω} (hT : AllHorizontalRepresentatives T)
    (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) :
    AllHorizontalRepresentatives (mulDistribution hg T) := by
  intro w
  induction w generalizing T g with
  | nil => exact hT.hasL2Representative.mul hΩ hg
  | cons i w ih =>
      rw [horizontalDerivatives_cons, coordinateDerivative_mulDistribution, map_add]
      exact (ih (hT.horizontal i) hg).add (ih hT (contDiff_coefficientDerivative i.castSucc hg))

theorem coordinateDerivative_regular_of_weak {u d : Cartesian → ℝ} (i : Fin 3)
    (hu : MemLp u 2 (volume.restrict (Ω : Set Cartesian)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Cartesian)))
    (h : WeakDirectionalDerivative volume (Ω : Set Cartesian) (axis i) u d) :
    coordinateDerivative i (regular u : TestFunctional Ω) = regular d := by
  apply LinearMap.ext
  intro φ
  have hφ := h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [coordinateDerivative_apply, regular_apply hu, regular_apply hd]
  simp only [testDerivative_apply]
  simpa only [smul_eq_mul, neg_neg] using congrArg Neg.neg hφ

private theorem memLp_of_continuous_on_bounded {p : ℝ≥0∞} {g : Cartesian → ℝ}
    (hg : Continuous g) (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) :
    MemLp g p (volume.restrict (Ω : Set Cartesian)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set Cartesian)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨C, hC⟩ := exists_norm_bound hg hΩ
  exact (memLp_top_of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x hx)).mono_exponent le_top

theorem coordinateDerivative_regular (i : Fin 3) {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g)
    (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) :
    coordinateDerivative i (regular g : TestFunctional Ω) = regular (coefficientDerivative i g) :=
  coordinateDerivative_regular_of_weak i (memLp_of_continuous_on_bounded hg.continuous hΩ)
    (memLp_of_continuous_on_bounded (contDiff_coefficientDerivative i hg).continuous hΩ)
    (Lemma03WeakClosure.weakDerivative_fderiv (hg.of_le (by simp)) (axis i))

/-- Smooth scalar data have square-integrable derivatives of every order on a bounded patch. -/
theorem smooth_coordinateDerivatives_hasL2Representative {g : Cartesian → ℝ}
    (hg : ContDiff ℝ ∞ g) (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) (w : List (Fin 3)) :
    HasL2Representative (coordinateDerivatives w (regular g : TestFunctional Ω)) := by
  induction w generalizing g with
  | nil => exact ⟨g, memLp_of_continuous_on_bounded hg.continuous hΩ, rfl⟩
  | cons i w ih =>
      change HasL2Representative (coordinateDerivatives w (coordinateDerivative i (regular g)))
      rw [coordinateDerivative_regular i hg hΩ]
      exact ih (contDiff_coefficientDerivative i hg)

end

end DropFormation.Manuscript.AppA.Lemma05NormalJetClosure
