import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01LocalBridge
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Chart-independent periodization, pullback, and boundary trace utilities for Lemma 7.3

Provides the three geometric and Hölder packages used by `Lemma03HalfPlaneParametrix`:

1. `PeriodizeSlabTest`: compactly supported `C^n` periodization (`periodizeSlabTest`) on an
   axial strip `|x₂ - z₀| < L / 4` (or `ball x₀ r` with `r ≤ L / 4`), periodic `tsum`
   representation, volume integral unfolding from `fundamentalTube h₀` to `liftedTube h₀`,
   and wall integral unfolding from `AppA.Lemma05Statement.tubeWallPairing` to `ℝ × [0, 2π)`.
2. `HolderPullbackAndForceBound`: extraction of `ClosedPatchJets` / `HolderBudget` /
   `HolderData` for `fderiv ℝ u` and `fderiv ℝ (fderiv ℝ u)`, `closedPatchJetsOfFDeriv`
   assemblies, `ForceBound (halfSpace ∩ ball 0 1) ν f Bf 1` from closed or open bounds,
   and `C^{1,ν}` / `C^{2,ν}` composition pullbacks `(fderiv ℝ u) ∘ Ψ`, `p ∘ Ψ`, `u ∘ Ψ`
   on `ball 0 R₁`.
3. `FlatBoundaryTrace`: boundary `C^{2,ν}` trace extraction on `Icc (z₀ - r' / α) (z₀ + r' / α)`
   from `ClosedPatchJets` or continuous-up-to-boundary `HolderData` on `halfSpace ∩ ball 0 r`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.S07.Lemma03HalfPlanePullback

open ContinuousLinearMap Filter MeasureTheory Metric Set
open DropFormation
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma03EndExtension
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppC.Lemma02Stress
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

noncomputable section

section PeriodizeSlabTest

/-- Periodize a Euclidean test field whose support lies inside an axial strip centered at `z₀`. -/
def periodizeSlabTest {L : ℝ} [Fact (0 < L)] (z₀ : ℝ) (ψ : Cartesian → Cartesian) :
    PeriodicSpace L → Cartesian :=
  let a₀ : ℝ := z₀ - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  fun q => periodize (L := L) u (q.1, q.2 - (a₀ : AddCircle L))

private lemma slab_quarter_subset_Ioo {L z₀ : ℝ} (_hL : 0 < L) {x : Cartesian}
    (hx : |x.ofLp 2 - z₀| < L / 4) :
    x.ofLp 2 ∈ Ioo (z₀ - L / 2) (z₀ + L / 2) := by
  rw [abs_lt] at hx
  exact ⟨by linarith, by linarith⟩

private lemma slab_quarter_subset_Ico {L z₀ : ℝ} (_hL : 0 < L) {x : Cartesian}
    (hx : |x.ofLp 2 - z₀| < L / 4) :
    x.ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L) := by
  rw [abs_lt] at hx
  exact ⟨by linarith, by linarith⟩

/-- A ball `ball x₀ r` of radius `r ≤ L / 4` lies inside the axial strip `|x₂ - x₀.ofLp 2| < L / 4`. -/
theorem ball_subset_slab_quarter {L r : ℝ} {x₀ : Cartesian} (hr : r ≤ L / 4) :
    ball x₀ r ⊆ {x : Cartesian | |x.ofLp 2 - x₀.ofLp 2| < L / 4} := by
  intro x hx
  have h2 : |x.ofLp 2 - x₀.ofLp 2| ≤ ‖x - x₀‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) 2
  have hxc : ‖x - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
  exact h2.trans_lt (hxc.trans_le hr)

theorem liftField_periodizeSlabTest {L : ℝ} [Fact (0 < L)] (z₀ : ℝ)
    (ψ : Cartesian → Cartesian) (x : Cartesian) :
    liftField L (periodizeSlabTest z₀ ψ) x =
      liftField L (periodize (fun y => ψ (axialShift (z₀ - L / 2) y)))
        (axialShift (-(z₀ - L / 2)) x) := by
  have hProj : periodicProjection L (axialShift (-(z₀ - L / 2)) x) =
      ((periodicProjection L x).1, (periodicProjection L x).2 - ((z₀ - L / 2 : ℝ) : AddCircle L)) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [periodicProjection, axialShift_apply]
    · simp only [periodicProjection, axialShift_apply, ↓reduceIte, AddCircle.coe_add,
        AddCircle.coe_neg, sub_eq_add_neg]
  change periodizeSlabTest z₀ ψ (periodicProjection L x) =
    periodize (fun y => ψ (axialShift (z₀ - L / 2) y))
      (periodicProjection L (axialShift (-(z₀ - L / 2)) x))
  rw [hProj]
  rfl

private lemma shifted_test_tsupport {L z₀ : ℝ} {ψ : Cartesian → Cartesian} (hL : 0 < L)
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4}) :
    HasCompactSupport (fun y => ψ (axialShift (z₀ - L / 2) y)) ∧
      tsupport (fun y => ψ (axialShift (z₀ - L / 2) y)) ⊆ {y : Cartesian | y.ofLp 2 ∈ Ioo 0 L} := by
  let a₀ : ℝ := z₀ - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  have huc : HasCompactSupport u :=
    hψc.comp_homeomorph (Homeomorph.addRight (EuclideanSpace.single 2 a₀))
  refine ⟨huc, fun y hy => ?_⟩
  have hHomeo := (Homeomorph.addRight (EuclideanSpace.single 2 a₀)).preimage_closure (Function.support ψ)
  have hSup : Function.support u = Homeomorph.addRight (EuclideanSpace.single 2 a₀) ⁻¹' Function.support ψ := by
    ext z
    simp [u, axialShift]
  rw [tsupport, hSup, ← hHomeo] at hy
  have hI := slab_quarter_subset_Ioo hL (hψs hy)
  change (axialShift a₀ y).ofLp 2 ∈ Ioo (z₀ - L / 2) (z₀ + L / 2) at hI
  rw [axialShift_apply] at hI
  simp only [↓reduceIte] at hI
  change y.ofLp 2 ∈ Ioo 0 L
  dsimp only [a₀] at hI
  exact ⟨by linarith [hI.1], by linarith [hI.2]⟩

/-- The Euclidean lift of `periodizeSlabTest z₀ ψ` retains `ContDiff ℝ n` regularity. -/
theorem contDiff_liftField_periodizeSlabTest {L : ℝ} [Fact (0 < L)] {z₀ : ℝ}
    {n : ℕ∞ω} {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ n ψ)
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4}) :
    ContDiff ℝ n (liftField L (periodizeSlabTest z₀ ψ)) := by
  have hL : 0 < L := Fact.out
  let a₀ : ℝ := z₀ - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  have hu : ContDiff ℝ n u := hψ.comp (contDiff_id.add contDiff_const)
  obtain ⟨huc, hus⟩ := shifted_test_tsupport hL hψc hψs
  have hPer := contDiff_liftField_periodize_of_hasCompactSupport hu huc hus
  have hShift : ContDiff ℝ n (fun x : Cartesian => axialShift (-a₀) x) :=
    contDiff_id.add contDiff_const
  have hEqFun : liftField L (periodizeSlabTest z₀ ψ) =
      (liftField L (periodize u)) ∘ (fun x : Cartesian => axialShift (-a₀) x) :=
    funext (liftField_periodizeSlabTest z₀ ψ)
  rw [hEqFun]
  exact hPer.comp hShift

/-- A `C²` compactly supported test on `|x₂ - z₀| < L / 4` yields a `ContDiffOn ℝ 1` periodic
test field on `liftedClosedTube h₀` matching `S07.Lemma02ClassicalWeak.stress_ibp_on_fundamentalTube`. -/
theorem contDiffOn_one_liftField_periodizeSlabTest_liftedClosedTube {L : ℝ} [Fact (0 < L)]
    {z₀ : ℝ} (h₀ : AddCircle L → ℝ) {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4}) :
    ContDiffOn ℝ 1 (liftField L (periodizeSlabTest z₀ ψ)) (liftedClosedTube h₀) :=
  ((contDiff_liftField_periodizeSlabTest hψ hψc hψs).of_le (by simp)).contDiffOn

/-- On `x₂ ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L)`, `liftField L (periodizeSlabTest z₀ ψ)` agrees with `ψ`. -/
theorem liftField_periodizeSlabTest_eqOn {L : ℝ} [Fact (0 < L)] (z₀ : ℝ)
    (ψ : Cartesian → Cartesian) :
    EqOn (liftField L (periodizeSlabTest z₀ ψ)) ψ
      {x : Cartesian | x.ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L)} := by
  intro x hx
  rw [liftField_periodizeSlabTest]
  have hCell : (axialShift (-(z₀ - L / 2)) x).ofLp 2 ∈ Ico 0 L := by
    simp only [axialShift_apply, ↓reduceIte]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [liftField_periodize_of_mem _ hCell]
  change ψ (axialShift (z₀ - L / 2) (axialShift (-(z₀ - L / 2)) x)) = ψ x
  congr 1
  ext i
  by_cases hi : i = 2
  · subst hi; simp only [axialShift_apply, ↓reduceIte]; ring
  · simp [axialShift_apply, hi]

theorem liftField_periodizeSlabTest_eqOn_quarter {L : ℝ} [Fact (0 < L)] (z₀ : ℝ)
    (ψ : Cartesian → Cartesian) :
    EqOn (liftField L (periodizeSlabTest z₀ ψ)) ψ
      {x : Cartesian | |x.ofLp 2 - z₀| < L / 4} := by
  have hL : 0 < L := Fact.out
  intro x hx
  exact liftField_periodizeSlabTest_eqOn z₀ ψ (slab_quarter_subset_Ico hL hx)

/-- On `x₂ ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L)`, `fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ))`
agrees with `fderiv ℝ ψ`. -/
theorem fderiv_liftField_periodizeSlabTest_eqOn {L : ℝ} [Fact (0 < L)] {z₀ : ℝ}
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4}) :
    EqOn (fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ))) (fderiv ℝ ψ)
      {x : Cartesian | x.ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L)} := by
  have hL : 0 < L := Fact.out
  let a₀ : ℝ := z₀ - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  have hu1 : ContDiff ℝ 1 u := hψ.comp (contDiff_id.add contDiff_const)
  obtain ⟨huc, hus⟩ := shifted_test_tsupport hL hψc hψs
  have hFd : fderiv ℝ (liftField L (periodize u)) = liftField L (periodize (fderiv ℝ u)) :=
    fderiv_liftField_periodize hu1 huc hus
  intro x hx
  have hShift : HasFDerivAt (axialShift (-a₀)) (ContinuousLinearMap.id ℝ Cartesian) x :=
    (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (-a₀))
  have hDiff : DifferentiableAt ℝ (liftField L (periodize u)) (axialShift (-a₀) x) :=
    ((contDiff_liftField_periodize_of_hasCompactSupport hu1 huc hus).differentiable one_ne_zero _)
  have hComp : HasFDerivAt (fun z => liftField L (periodize u) (axialShift (-a₀) z))
      ((fderiv ℝ (liftField L (periodize u)) (axialShift (-a₀) x)).comp
        (ContinuousLinearMap.id ℝ Cartesian)) x := hDiff.hasFDerivAt.comp x hShift
  have hEqFun : liftField L (periodizeSlabTest z₀ ψ) =
      fun z => liftField L (periodize u) (axialShift (-a₀) z) :=
    funext (liftField_periodizeSlabTest z₀ ψ)
  rw [hEqFun, hComp.fderiv, ContinuousLinearMap.comp_id, hFd]
  have hCell : (axialShift (-a₀) x).ofLp 2 ∈ Ico 0 L := by
    simp only [axialShift_apply, ↓reduceIte]
    dsimp only [a₀]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [liftField_periodize_of_mem _ hCell]
  have hShiftPos : HasFDerivAt (axialShift a₀) (ContinuousLinearMap.id ℝ Cartesian)
      (axialShift (-a₀) x) := (hasFDerivAt_id _).add_const (EuclideanSpace.single 2 a₀)
  have hBack : axialShift a₀ (axialShift (-a₀) x) = x := by
    ext i
    by_cases hi : i = 2
    · subst hi; simp only [axialShift_apply, ↓reduceIte]; ring
    · simp [axialShift_apply, hi]
  have hDiffPsi : DifferentiableAt ℝ ψ (axialShift a₀ (axialShift (-a₀) x)) := by
    rw [hBack]
    exact (hψ.differentiable one_ne_zero) x
  have hCompU : HasFDerivAt (ψ ∘ axialShift a₀)
      (fderiv ℝ ψ (axialShift a₀ (axialShift (-a₀) x))) (axialShift (-a₀) x) := by
    rw [← ContinuousLinearMap.comp_id (fderiv ℝ ψ (axialShift a₀ (axialShift (-a₀) x)))]
    exact hDiffPsi.hasFDerivAt.comp (axialShift (-a₀) x) hShiftPos
  rw [hBack] at hCompU
  exact hCompU.fderiv

private lemma unique_shift_into_slab {L : ℝ} (hL : 0 < L) (z₀ : ℝ) (x : Cartesian) :
    ∃ k₀ : ℤ, (axialShift (k₀ • L) x).ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L) ∧
      ∀ k : ℤ, k ≠ k₀ → ¬ |(axialShift (k • L) x).ofLp 2 - z₀| < L / 4 := by
  let a₀ : ℝ := z₀ - L / 2
  let m : ℤ := toIcoDiv hL 0 (x.ofLp 2 - a₀)
  let k₀ : ℤ := -m
  have hm : x.ofLp 2 - a₀ - m • L ∈ Ico 0 L := by
    dsimp only [m]
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hL 0 (x.ofLp 2 - a₀)
  have hMod : (axialShift (k₀ • L) x).ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L) := by
    simp only [axialShift_apply, ↓reduceIte, k₀, neg_zsmul]
    exact ⟨by dsimp only [a₀] at hm ⊢; linarith [hm.1],
      by dsimp only [a₀] at hm ⊢; linarith [hm.2]⟩
  refine ⟨k₀, hMod, fun k hne => ?_⟩
  simp only [axialShift_apply, ↓reduceIte] at hMod ⊢
  have hDiff : k - k₀ ≠ 0 := sub_ne_zero.mpr hne
  have hAx : x.ofLp 2 + k • L - z₀ = (x.ofLp 2 + k₀ • L - z₀) + (k - k₀) • L := by
    simp only [zsmul_eq_mul, Int.cast_sub]
    ring
  rw [hAx, abs_lt]
  rcases Int.lt_or_gt_of_ne hDiff with hlt | hgt
  · have hle : (k - k₀ : ℤ) ≤ -1 := Int.le_sub_one_of_lt hlt
    have hR : ((k - k₀ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
    have hMul : (k - k₀) • L ≤ -L := by rw [zsmul_eq_mul]; nlinarith
    intro hContra
    linarith [hMod.2, hContra.1]
  · have hge : (1 : ℤ) ≤ k - k₀ := hgt
    have hR : (1 : ℝ) ≤ ((k - k₀ : ℤ) : ℝ) := by exact_mod_cast hge
    have hMul : L ≤ (k - k₀) • L := by rw [zsmul_eq_mul]; nlinarith
    intro hContra
    linarith [hMod.1, hContra.2]

/-- Pointwise periodic `tsum` expansion of `liftField L (periodizeSlabTest z₀ ψ)`. -/
theorem liftField_periodizeSlabTest_eq_tsum {L : ℝ} [Fact (0 < L)] {z₀ : ℝ}
    {ψ : Cartesian → Cartesian} (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4})
    (x : Cartesian) :
    liftField L (periodizeSlabTest z₀ ψ) x = ∑' k : ℤ, ψ (axialShift (k • L) x) := by
  have hL : 0 < L := Fact.out
  obtain ⟨k₀, hCell, hVan⟩ := unique_shift_into_slab hL z₀ x
  have hEq : liftField L (periodizeSlabTest z₀ ψ) x = ψ (axialShift (k₀ • L) x) := by
    rw [← liftField_axialShift (periodizeSlabTest z₀ ψ) k₀ x]
    exact liftField_periodizeSlabTest_eqOn z₀ ψ hCell
  rw [hEq, tsum_eq_single k₀]
  intro k hne
  exact image_eq_zero_of_notMem_tsupport fun hk => hVan k hne (hψs hk)

/-- Pointwise periodic `tsum` expansion of `fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ))`. -/
theorem fderiv_liftField_periodizeSlabTest_eq_tsum {L : ℝ} [Fact (0 < L)] {z₀ : ℝ}
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4}) (x : Cartesian) :
    fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ)) x =
      ∑' k : ℤ, fderiv ℝ ψ (axialShift (k • L) x) := by
  have hL : 0 < L := Fact.out
  obtain ⟨k₀, hCell, hVan⟩ := unique_shift_into_slab hL z₀ x
  let F : Cartesian → Cartesian := liftField L (periodizeSlabTest z₀ ψ)
  have hShift : HasFDerivAt (axialShift (k₀ • L)) (ContinuousLinearMap.id ℝ Cartesian) x :=
    (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (k₀ • L))
  have hDiffF : DifferentiableAt ℝ F (axialShift (k₀ • L) x) :=
    ((contDiff_liftField_periodizeSlabTest hψ hψc hψs).differentiable one_ne_zero _)
  have hPerF : F ∘ axialShift (k₀ • L) = F := funext (liftField_axialShift (periodizeSlabTest z₀ ψ) k₀)
  have hComp := hDiffF.hasFDerivAt.comp x hShift
  rw [hPerF, ContinuousLinearMap.comp_id] at hComp
  have hEq : fderiv ℝ F x = fderiv ℝ ψ (axialShift (k₀ • L) x) := by
    rw [hComp.fderiv]
    exact fderiv_liftField_periodizeSlabTest_eqOn hψ hψc hψs hCell
  rw [hEq, tsum_eq_single k₀]
  intro k hne
  have hNot : axialShift (k • L) x ∉ tsupport ψ := fun hk => hVan k hne (hψs hk)
  exact (notMem_tsupport_iff_eventuallyEq.mp hNot).fderiv_eq.trans (by simp)

private lemma mem_liftedTube_axialShift_iff {L : ℝ} (h : AddCircle L → ℝ) (k : ℤ) (x : Cartesian) :
    axialShift (k • L) x ∈ liftedTube h ↔ x ∈ liftedTube h := by
  have hVec : axialShift (k • L) x = x + WithLp.toLp 2 ![0, 0, k • L] := by
    ext i
    fin_cases i <;> simp [axialShift_apply]
  have hSet := congrArg (fun S : Set Cartesian => x ∈ S) (liftedTube_axial_shift (L := L) (h := h) k)
  rw [hVec]
  exact eq_iff_iff.mp (by simpa only [mem_preimage] using hSet)

private lemma axialShift_eq_vec (a : ℝ) (x : Cartesian) :
    axialShift a x = x + EuclideanSpace.single 2 a := rfl

lemma bounded_fundamentalTube {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} (hh : Continuous h) :
    Bornology.IsBounded (fundamentalTube h) := by
  have : Fact (0 < L) := ⟨hL⟩
  obtain ⟨zmax, _, hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  let R : ℝ := 2 * |h zmax| + L
  rw [Metric.isBounded_iff_subset_closedBall (0 : Cartesian)]
  refine ⟨R, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hxTube : x ∈ liftedTube h := hx.1
  have hxZ : x.ofLp 2 ∈ Ico 0 L := hx.2
  have hxRad : ‖(periodicProjection L x).1‖ < liftCircle L h (x.ofLp 2) := hxTube
  have hH_le : liftCircle L h (x.ofLp 2) ≤ h zmax := hMax (mem_univ _)
  have hH_nn : 0 ≤ liftCircle L h (x.ofLp 2) := (norm_nonneg _).trans hxRad.le
  have hHzmax_nn : 0 ≤ h zmax := hH_nn.trans hH_le
  have hx0 : |x.ofLp 0| ≤ h zmax := by
    have hP0 : |(periodicProjection L x).1.ofLp 0| ≤ ‖(periodicProjection L x).1‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (periodicProjection L x).1 0
    exact (show |x.ofLp 0| = |(periodicProjection L x).1.ofLp 0| from rfl).trans_le
      (hP0.trans (hxRad.le.trans hH_le))
  have hx1 : |x.ofLp 1| ≤ h zmax := by
    have hP1 : |(periodicProjection L x).1.ofLp 1| ≤ ‖(periodicProjection L x).1‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (periodicProjection L x).1 1
    exact (show |x.ofLp 1| = |(periodicProjection L x).1.ofLp 1| from rfl).trans_le
      (hP1.trans (hxRad.le.trans hH_le))
  have hx2 : |x.ofLp 2| ≤ L := by
    rw [abs_of_nonneg hxZ.1]
    exact hxZ.2.le
  have hNorm : ‖x‖ ≤ |x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2| := by
    have hSq : ‖x‖ ^ 2 ≤ (|x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rw [← sq_abs (x.ofLp 0), ← sq_abs (x.ofLp 1), ← sq_abs (x.ofLp 2)]
      nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), abs_nonneg (x.ofLp 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
  have hAbs : |h zmax| = h zmax := abs_of_nonneg hHzmax_nn
  dsimp only [R]
  linarith [hNorm, hx0, hx1, hx2, hAbs]

theorem integrableOn_fundamentalTube_of_continuousOn {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) (hp : ∀ z, 0 < h z)
    {F : Cartesian → ℝ} (hF : ContinuousOn F (liftedClosedTube h)) :
    IntegrableOn F (fundamentalTube h) := by
  have hL : 0 < L := Fact.out
  obtain ⟨R, hBall⟩ := (bounded_fundamentalTube hL hh).subset_closedBall (0 : Cartesian)
  have hCl : liftedClosedTube h = closure (liftedTube h) := liftedClosedTube_eq_closure hh hp
  have hSubCl : closure (fundamentalTube h) ⊆ liftedClosedTube h := by
    rw [hCl]
    exact closure_mono (fun _ hx => hx.1)
  have hComp : IsCompact (closure (fundamentalTube h)) :=
    isCompact_closedBall (0 : Cartesian) R |>.of_isClosed_subset isClosed_closure
      (closure_minimal hBall isClosed_closedBall)
  exact ((hF.mono hSubCl).integrableOn_compact hComp).mono_set subset_closure

/-- Shift the axial period `Ico 0 L` of a periodic `fundamentalTube` integral to `Ico a₀ (a₀ + L)`. -/
theorem integral_fundamentalTube_eq_Ico_of_integrableOn {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} (hh : Continuous h) {F : Cartesian → ℝ}
    (hPer : ∀ m : ℤ, ∀ x, F (axialShift (m • L) x) = F x) (a₀ : ℝ)
    (hInt : IntegrableOn F (fundamentalTube h)) :
    (∫ x in fundamentalTube h, F x) =
      ∫ x in liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico a₀ (a₀ + L)}, F x := by
  let k : ℤ := toIcoDiv hL 0 a₀
  let r₀ : ℝ := toIcoMod hL 0 a₀
  have hr₀ : r₀ ∈ Ico 0 L := by simpa only [zero_add] using toIcoMod_mem_Ico hL 0 a₀
  have ha₀ : r₀ + k • L = a₀ := toIcoMod_add_toIcoDiv_zsmul hL 0 a₀
  let S₁ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico a₀ ((k + 1) • L)}
  let S₂ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico ((k + 1) • L) (a₀ + L)}
  let T₁ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico r₀ L}
  let T₂ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico 0 r₀}
  have hTubeOpen : IsOpen (liftedTube h) := isOpen_liftedTube hh
  have hS₁m : MeasurableSet S₁ :=
    hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hS₂m : MeasurableSet S₂ :=
    hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hT₁m : MeasurableSet T₁ :=
    hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hT₂m : MeasurableSet T₂ :=
    hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hUnionS : liftedTube h ∩ {x : Cartesian | x.ofLp 2 ∈ Ico a₀ (a₀ + L)} = S₁ ∪ S₂ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, S₁, S₂]
    constructor
    · rintro ⟨hx, ha1, ha2⟩
      by_cases hmid : x.ofLp 2 < (k + 1) • L
      · exact Or.inl ⟨hx, ha1, hmid⟩
      · exact Or.inr ⟨hx, le_of_not_gt hmid, ha2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · have hkp : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        exact ⟨hx, h1, h2.trans_le (by linarith [hr₀.1, ha₀, hkp])⟩
      · exact ⟨hx, by linarith [hr₀.2, ha₀, show (k + 1) • L = L + k • L by rw [add_zsmul, one_zsmul, add_comm]], h2⟩
  have hDisjS : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro x ⟨_, _, h2⟩ ⟨_, h1, _⟩
    linarith
  have hUnionT : fundamentalTube h = T₂ ∪ T₁ := by
    ext x
    simp only [fundamentalTube, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, T₁, T₂]
    constructor
    · rintro ⟨hx, h0, hL2⟩
      by_cases hlt : x.ofLp 2 < r₀
      · exact Or.inl ⟨hx, h0, hlt⟩
      · exact Or.inr ⟨hx, le_of_not_gt hlt, hL2⟩
    · rintro (⟨hx, h0, hlt⟩ | ⟨hx, hge, hL2⟩)
      · exact ⟨hx, h0, hlt.trans_le hr₀.2.le⟩
      · exact ⟨hx, hr₀.1.trans hge, hL2⟩
  have hDisjT : Disjoint T₂ T₁ := by
    rw [disjoint_left]
    rintro x ⟨_, _, h2⟩ ⟨_, h1, _⟩
    linarith
  have hImg1 : axialShift (k • L) '' T₁ = S₁ := by
    ext x
    simp only [mem_image, T₁, S₁, mem_inter_iff, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      refine ⟨(mem_liftedTube_axialShift_iff h k y).mpr hy1, ?_, ?_⟩
      · change y.ofLp 2 + k • L ≥ a₀; linarith [ha₀]
      · change y.ofLp 2 + k • L < (k + 1) • L; rw [add_zsmul, one_zsmul]; linarith
    · rintro ⟨hx1, hx2, hx3⟩
      refine ⟨axialShift (-(k • L)) x, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← neg_zsmul]; exact (mem_liftedTube_axialShift_iff h (-k) x).mpr hx1
      · change x.ofLp 2 + -(k • L) ≥ r₀; linarith [ha₀]
      · change x.ofLp 2 + -(k • L) < L
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith
      · ext i; by_cases hi : i = 2 <;> simp [axialShift_apply, hi]
  have hImg2 : axialShift ((k + 1) • L) '' T₂ = S₂ := by
    ext x
    simp only [mem_image, T₂, S₂, mem_inter_iff, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      refine ⟨(mem_liftedTube_axialShift_iff h (k + 1) y).mpr hy1, ?_, ?_⟩
      · change y.ofLp 2 + (k + 1) • L ≥ (k + 1) • L; linarith
      · change y.ofLp 2 + (k + 1) • L < a₀ + L
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith [ha₀]
    · rintro ⟨hx1, hx2, hx3⟩
      refine ⟨axialShift (-((k + 1) • L)) x, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← neg_zsmul]; exact (mem_liftedTube_axialShift_iff h (-(k + 1)) x).mpr hx1
      · change x.ofLp 2 + -((k + 1) • L) ≥ 0; linarith
      · change x.ofLp 2 + -((k + 1) • L) < r₀
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith [ha₀]
      · ext i; by_cases hi : i = 2 <;> simp [axialShift_apply, hi]
  have hEmb (a : ℝ) : MeasurableEmbedding (axialShift a) :=
    (Homeomorph.addRight (EuclideanSpace.single (2 : Fin 3) a)).measurableEmbedding
  have hMP1 : MeasurePreserving (axialShift (k • L)) (volume.restrict T₁) (volume.restrict S₁) := by
    rw [← hImg1]
    exact (measurePreserving_add_right volume (EuclideanSpace.single 2 (k • L))).restrict_image_emb
      (hEmb _) T₁
  have hMP2 : MeasurePreserving (axialShift ((k + 1) • L)) (volume.restrict T₂) (volume.restrict S₂) := by
    rw [← hImg2]
    exact (measurePreserving_add_right volume (EuclideanSpace.single 2 ((k + 1) • L))).restrict_image_emb
      (hEmb _) T₂
  have hIntT1 : IntegrableOn F T₁ := hInt.mono_set (fun x hx => ⟨hx.1, hr₀.1.trans hx.2.1, hx.2.2⟩)
  have hIntT2 : IntegrableOn F T₂ := hInt.mono_set (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le hr₀.2.le⟩)
  have hEqF1 : F ∘ axialShift (k • L) = F := funext (hPer k)
  have hEqF2 : F ∘ axialShift ((k + 1) • L) = F := funext (hPer (k + 1))
  have hIntS1 : IntegrableOn F S₁ :=
    (hMP1.integrable_comp_emb (hEmb (k • L)) (g := F)).mp (hEqF1.symm ▸ hIntT1)
  have hIntS2 : IntegrableOn F S₂ :=
    (hMP2.integrable_comp_emb (hEmb ((k + 1) • L)) (g := F)).mp (hEqF2.symm ▸ hIntT2)
  have hEq1 : (∫ x in S₁, F x) = ∫ y in T₁, F y := by
    rw [← hMP1.integral_comp (hEmb (k • L)) F]
    simp only [hPer k]
  have hEq2 : (∫ x in S₂, F x) = ∫ y in T₂, F y := by
    rw [← hMP2.integral_comp (hEmb ((k + 1) • L)) F]
    simp only [hPer (k + 1)]
  rw [hUnionT, setIntegral_union hDisjT hT₁m hIntT2 hIntT1,
    hUnionS, setIntegral_union hDisjS hS₂m hIntS1 hIntS2, hEq1, hEq2, add_comm]

/-- General volume integral unfolding from `fundamentalTube h₀` to `liftedTube h₀` for an
`L`-periodic integrand agreeing with a slab-supported integrand on `Ico (z₀ - L / 2) (z₀ - L / 2 + L)`. -/
theorem integral_fundamentalTube_periodizeSlabTest {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hh : Continuous h₀) (z₀ : ℝ)
    {F_per F_loc : Cartesian → ℝ}
    (hPer : ∀ m : ℤ, ∀ x, F_per (axialShift (m • L) x) = F_per x)
    (hAgree : EqOn F_per F_loc {x : Cartesian | x.ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L)})
    (hZero : ∀ x : Cartesian, ¬ |x.ofLp 2 - z₀| < L / 4 → F_loc x = 0)
    (hInt : IntegrableOn F_per (fundamentalTube h₀)) :
    (∫ x in fundamentalTube h₀, F_per x) = ∫ x in liftedTube h₀, F_loc x := by
  have hL : 0 < L := Fact.out
  let a₀ : ℝ := z₀ - L / 2
  let S : Set Cartesian := {x : Cartesian | x.ofLp 2 ∈ Ico a₀ (a₀ + L)}
  have hMesS : MeasurableSet (liftedTube h₀ ∩ S) :=
    (isOpen_liftedTube hh).measurableSet.inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  rw [integral_fundamentalTube_eq_Ico_of_integrableOn hL hh hPer a₀ hInt]
  have hEqS : (∫ x in liftedTube h₀ ∩ S, F_per x) = ∫ x in liftedTube h₀ ∩ S, F_loc x :=
    setIntegral_congr_fun hMesS (fun x hx => hAgree hx.2)
  rw [hEqS]
  have hZeroOut : ∀ x ∈ liftedTube h₀, x ∉ liftedTube h₀ ∩ S → F_loc x = 0 := by
    intro x hx hxNot
    apply hZero x
    intro hQ
    exact hxNot ⟨hx, slab_quarter_subset_Ico hL hQ⟩
  rw [← integral_indicator hMesS, ← integral_indicator (isOpen_liftedTube hh).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ liftedTube h₀
  · by_cases hxs : x ∈ liftedTube h₀ ∩ S
    · simp [hxs, hx]
    · simp [hxs, hx, hZeroOut x hx hxs]
  · have hNot : x ∉ liftedTube h₀ ∩ S := fun h => hx h.1
    simp [hx, hNot]

/-- Unfold `∫ x in fundamentalTube h₀, ⟪G x, liftField L (periodizeSlabTest z₀ ψ) x⟫_ℝ`
to `∫ x in liftedTube h₀, ⟪G x, ψ x⟫_ℝ` for any `L`-periodic field `G`. -/
theorem integral_fundamentalTube_inner_periodizeSlabTest {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hh : Continuous h₀) (z₀ : ℝ)
    {ψ : Cartesian → Cartesian} (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4})
    {G : Cartesian → Cartesian} (hGPer : ∀ m : ℤ, ∀ x, G (axialShift (m • L) x) = G x)
    (hInt : IntegrableOn
      (fun x => ⟪G x, liftField L (periodizeSlabTest z₀ ψ) x⟫_ℝ) (fundamentalTube h₀)) :
    (∫ x in fundamentalTube h₀, ⟪G x, liftField L (periodizeSlabTest z₀ ψ) x⟫_ℝ) =
      ∫ x in liftedTube h₀, ⟪G x, ψ x⟫_ℝ := by
  refine integral_fundamentalTube_periodizeSlabTest hh z₀ ?_ ?_ ?_ hInt
  · intro m x
    rw [hGPer m x, liftField_axialShift]
  · intro x hx
    dsimp only
    rw [liftField_periodizeSlabTest_eqOn z₀ ψ hx]
  · intro x hx
    have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (hψs ht)
    simp [h0]

/-- Unfold `∫ x in fundamentalTube h₀, frobeniusPairing (S x) (fderivWithin ℝ (liftField L (periodizeSlabTest z₀ ψ)) (liftedTube h₀) x)`
to `∫ x in liftedTube h₀, frobeniusPairing (S x) (fderiv ℝ ψ x)` for any `L`-periodic tensor field `S`. -/
theorem integral_fundamentalTube_frobenius_periodizeSlabTest {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hh : Continuous h₀) (z₀ : ℝ)
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4})
    {S : Cartesian → Tensor} (hSPer : ∀ m : ℤ, ∀ x, S (axialShift (m • L) x) = S x)
    (hInt : IntegrableOn (fun x => frobeniusPairing (S x)
      (fderivWithin ℝ (liftField L (periodizeSlabTest z₀ ψ)) (liftedTube h₀) x))
      (fundamentalTube h₀)) :
    (∫ x in fundamentalTube h₀, frobeniusPairing (S x)
        (fderivWithin ℝ (liftField L (periodizeSlabTest z₀ ψ)) (liftedTube h₀) x)) =
      ∫ x in liftedTube h₀, frobeniusPairing (S x) (fderiv ℝ ψ x) := by
  have hOpenU : IsOpen (liftedTube h₀) := isOpen_liftedTube hh
  have hDiffF : Differentiable ℝ (liftField L (periodizeSlabTest z₀ ψ)) :=
    (contDiff_liftField_periodizeSlabTest hψ hψc hψs).differentiable one_ne_zero
  have hFundEq : IntegrableOn (fun x => frobeniusPairing (S x)
      (fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ)) x)) (fundamentalTube h₀) := by
    refine hInt.congr_fun (fun x hx => ?_) (hOpenU.measurableSet.inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable))
    dsimp only
    rw [fderivWithin_of_isOpen hOpenU hx.1]
  have hIntEq : (∫ x in fundamentalTube h₀, frobeniusPairing (S x)
        (fderivWithin ℝ (liftField L (periodizeSlabTest z₀ ψ)) (liftedTube h₀) x)) =
      ∫ x in fundamentalTube h₀, frobeniusPairing (S x)
        (fderiv ℝ (liftField L (periodizeSlabTest z₀ ψ)) x) := by
    refine setIntegral_congr_fun (hOpenU.measurableSet.inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)) fun x hx => ?_
    rw [fderivWithin_of_isOpen hOpenU hx.1]
  rw [hIntEq]
  refine integral_fundamentalTube_periodizeSlabTest hh z₀ ?_ ?_ ?_ hFundEq
  · intro m x
    let F : Cartesian → Cartesian := liftField L (periodizeSlabTest z₀ ψ)
    have hShift : HasFDerivAt (axialShift (m • L)) (ContinuousLinearMap.id ℝ Cartesian) x :=
      (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (m • L))
    have hPerF : F ∘ axialShift (m • L) = F :=
      funext (liftField_axialShift (periodizeSlabTest z₀ ψ) m)
    have hComp := (hDiffF (axialShift (m • L) x)).hasFDerivAt.comp x hShift
    rw [hPerF, ContinuousLinearMap.comp_id] at hComp
    rw [hSPer m x, ← hComp.fderiv]
  · intro x hx
    dsimp only
    rw [fderiv_liftField_periodizeSlabTest_eqOn hψ hψc hψs hx]
  · intro x hx
    have hNot : x ∉ tsupport ψ := fun ht => hx (hψs ht)
    have hD0 : fderiv ℝ ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hNot).fderiv_eq.trans (by simp)
    rw [hD0]
    simp [frobeniusPairing]

/-- Unfold `AppA.Lemma05Statement.tubeWallPairing L h₀ b_per (liftField L (periodizeSlabTest z₀ ψ))`
to the full axial-line `wallParam` integral over `ℝ × [0, 2π)`. -/
theorem tubeWallPairing_periodizeSlabTest {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (z₀ : ℝ)
    {ψ : Cartesian → Cartesian} (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4})
    {b_per : Cartesian → Cartesian}
    (hbPer : ∀ m : ℤ, ∀ x, b_per (axialShift (m • L) x) = b_per x) :
    tubeWallPairing L h₀ b_per (liftField L (periodizeSlabTest z₀ ψ)) =
      ∫ z : ℝ, ∫ θ in Ico 0 (2 * Real.pi),
        ⟪b_per (wallParam (liftCircle L h₀) θ z), ψ (wallParam (liftCircle L h₀) θ z)⟫_ℝ *
          (liftCircle L h₀ z * Real.sqrt (1 + deriv (liftCircle L h₀) z ^ 2)) := by
  have hL : 0 < L := Fact.out
  let a₀ : ℝ := z₀ - L / 2
  let ψ_per := liftField L (periodizeSlabTest z₀ ψ)
  let g_per : ℝ → ℝ := fun z =>
    ∫ θ in Ico 0 (2 * Real.pi),
      ⟪b_per (wallParam (liftCircle L h₀) θ z), ψ_per (wallParam (liftCircle L h₀) θ z)⟫_ℝ *
        (liftCircle L h₀ z * Real.sqrt (1 + deriv (liftCircle L h₀) z ^ 2))
  let g_loc : ℝ → ℝ := fun z =>
    ∫ θ in Ico 0 (2 * Real.pi),
      ⟪b_per (wallParam (liftCircle L h₀) θ z), ψ (wallParam (liftCircle L h₀) θ z)⟫_ℝ *
        (liftCircle L h₀ z * Real.sqrt (1 + deriv (liftCircle L h₀) z ^ 2))
  have hWallEq (θ z : ℝ) :
      tubeWallPoint L h₀ (WithLp.toLp 2 ![θ, z]) = wallParam (liftCircle L h₀) θ z := rfl
  have hPairing_eq : tubeWallPairing L h₀ b_per ψ_per = ∫ z in Ico 0 L, g_per z := by
    unfold tubeWallPairing
    simp_rw [hWallEq]
    rfl
  have hPer_g : Function.Periodic g_per L := by
    intro z
    dsimp only [g_per]
    refine setIntegral_congr_fun measurableSet_Ico fun θ _ => ?_
    have hH : liftCircle L h₀ (z + L) = liftCircle L h₀ z := liftCircle_periodic h₀ z
    have hD : deriv (liftCircle L h₀) (z + L) = deriv (liftCircle L h₀) z := by
      rw [← deriv_comp_add_const (liftCircle L h₀) L z]
      rw [show (fun t => liftCircle L h₀ (t + L)) = liftCircle L h₀ from
        funext fun t => liftCircle_periodic h₀ t]
    have hW : wallParam (liftCircle L h₀) θ (z + L) =
        axialShift ((1 : ℤ) • L) (wallParam (liftCircle L h₀) θ z) := by
      ext i
      fin_cases i
      · simp [wallParam, axialShift_apply, hH]
      · simp [wallParam, axialShift_apply, hH]
      · simp [wallParam, axialShift_apply]
    dsimp only [ψ_per]
    rw [hW, hbPer 1 _, liftField_axialShift, hH, hD]
  have hIco_eq (c : ℝ) (f : ℝ → ℝ) :
      (∫ z in Ico c (c + L), f z) = ∫ z in c..c + L, f z := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  have hPerInt : (∫ z in Ico 0 L, g_per z) = ∫ z in Ico a₀ (a₀ + L), g_per z := by
    have h0 := hIco_eq 0 g_per
    rw [zero_add] at h0
    rw [h0, hIco_eq a₀ g_per]
    simpa only [zero_add] using hPer_g.intervalIntegral_add_eq 0 a₀
  have hAgree : EqOn g_per g_loc (Ico a₀ (a₀ + L)) := by
    intro z hz
    dsimp only [g_per, g_loc]
    refine setIntegral_congr_fun measurableSet_Ico fun θ _ => ?_
    have hW2 : (wallParam (liftCircle L h₀) θ z).ofLp 2 ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L) := hz
    dsimp only [ψ_per]
    rw [liftField_periodizeSlabTest_eqOn z₀ ψ hW2]
  have hZeroOut : ∀ z : ℝ, z ∉ Ico a₀ (a₀ + L) → g_loc z = 0 := by
    intro z hzNot
    have hZeroθ : ∀ θ : ℝ,
        ⟪b_per (wallParam (liftCircle L h₀) θ z), ψ (wallParam (liftCircle L h₀) θ z)⟫_ℝ *
          (liftCircle L h₀ z * Real.sqrt (1 + deriv (liftCircle L h₀) z ^ 2)) = 0 := by
      intro θ
      have hNotQ : ¬ |(wallParam (liftCircle L h₀) θ z).ofLp 2 - z₀| < L / 4 := fun hQ =>
        hzNot (slab_quarter_subset_Ico hL hQ)
      have hψ0 : ψ (wallParam (liftCircle L h₀) θ z) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hNotQ (hψs ht)
      simp [hψ0]
    dsimp only [g_loc]
    simp [hZeroθ]
  rw [hPairing_eq, hPerInt, setIntegral_congr_fun measurableSet_Ico hAgree,
    setIntegral_eq_integral_of_forall_compl_eq_zero hZeroOut]

/-- Specialization of `tubeWallPairing_periodizeSlabTest` to `b_per = liftField L b` and interval
integral `∫ θ in (0 : ℝ)..(2 * Real.pi)`. -/
theorem tubeWallPairing_liftField_periodizeSlabTest {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (z₀ : ℝ)
    {ψ : Cartesian → Cartesian} (hψs : tsupport ψ ⊆ {x : Cartesian | |x.ofLp 2 - z₀| < L / 4})
    (b : PeriodicSpace L → Cartesian) :
    tubeWallPairing L h₀ (liftField L b) (liftField L (periodizeSlabTest z₀ ψ)) =
      ∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪liftField L b (wallParam (liftCircle L h₀) θ z), ψ (wallParam (liftCircle L h₀) θ z)⟫_ℝ *
          (liftCircle L h₀ z * Real.sqrt (1 + deriv (liftCircle L h₀) z ^ 2)) := by
  rw [tubeWallPairing_periodizeSlabTest z₀ hψs (fun m x => liftField_axialShift b m x)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

end PeriodizeSlabTest

section HolderPullbackAndForceBound

private lemma continuousOn_value_of_jets {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} (J : ClosedPatchJets Q u k) :
    ContinuousOn J.value (closure Q) :=
  closedPatchJets_value_continuousOn J

/-- Convert `ClosedPatchJets Q u (k + 1)` into `ClosedPatchJets Q (fderiv ℝ u) k` on an open set `Q`. -/
def closedPatchJets_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} (J : ClosedPatchJets Q u (k + 1)) :
    ClosedPatchJets Q (fderiv ℝ u) k :=
  J.derivative.transfer fun _ hx => fderivWithin_of_isOpen J.isOpen hx

/-- `closedPatchJets_fderiv` preserves the `HolderBudget`. -/
theorem holderBudget_closedPatchJets_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} (J : ClosedPatchJets Q u (k + 1))
    {ν B : ℝ} (hJ : HolderBudget J ν B) :
    HolderBudget (closedPatchJets_fderiv J) ν B := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hD := hBound.derivative
  refine ⟨fun j => M (j + 1), H,
    ⟨hD.M_nonneg, hD.H_nonneg, fun j hj x hx => hD.jet_le j hj x hx,
      fun x hx y hy hxy => hD.increment_le x hx y hy hxy⟩, ?_⟩
  have hSub : ∑ j ∈ Finset.range (k + 1), M (j + 1) ≤ ∑ j ∈ Finset.range (k + 2), M j := by
    rw [Finset.sum_range_succ' (fun j => M j) (k + 1)]
    have hM0 : 0 ≤ M 0 := hBound.M_nonneg 0 (Nat.zero_le _)
    linarith
  linarith

/-- Convert `HolderData Q u (k + 1) ν Bu` into `HolderData Q (fderiv ℝ u) k ν Bu`. -/
theorem holderData_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} {ν Bu : ℝ}
    (hu : HolderData Q u (k + 1) ν Bu) :
    HolderData Q (fderiv ℝ u) k ν Bu := by
  obtain ⟨J, hJ⟩ := hu
  exact ⟨closedPatchJets_fderiv J, holderBudget_closedPatchJets_fderiv J hJ⟩

/-- Convert `HolderData Q u 2 ν Bu` into `HolderData Q (fderiv ℝ (fderiv ℝ u)) 0 ν Bu`. -/
theorem holderData_fderiv_two {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {ν Bu : ℝ}
    (hu : HolderData Q u 2 ν Bu) :
    HolderData Q (fderiv ℝ (fderiv ℝ u)) 0 ν Bu :=
  holderData_fderiv (holderData_fderiv hu)

/-- Assemble `HolderData Q f (k + 1) ν (M₀ + B')` via `AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfFDeriv`. -/
theorem holderData_of_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F} {k : ℕ} {ν M₀ B' : ℝ}
    (hCont : ContinuousOn f₀ (closure Q)) (hEq₀ : EqOn f₀ f Q)
    (hM₀nn : 0 ≤ M₀) (hM₀ : ∀ x ∈ closure Q, ‖f₀ x‖ ≤ M₀)
    (hDeriv : ∀ x ∈ Q, HasFDerivWithinAt f (f' x) Q x)
    (hf' : HolderData Q f' k ν B') :
    HolderData Q f (k + 1) ν (M₀ + B') := by
  obtain ⟨J', M', H', hBound', hSum'⟩ := hf'
  let J := closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J'
  refine ⟨J, fun j => match j with | 0 => M₀ | m + 1 => M' m, H',
    holderBound_closedPatchJetsOfFDeriv hCont hEq₀ hDeriv hBound' hM₀nn hM₀, ?_⟩
  rw [Finset.sum_range_succ']
  simp only
  linarith

/-- Pointwise bound on `u` from `HolderData Q u k ν Bu`. -/
theorem norm_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} {ν Bu : ℝ}
    (hu : HolderData Q u k ν Bu) {x : E} (hx : x ∈ Q) :
    ‖u x‖ ≤ Bu := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hu
  have hMnn : ∀ j ∈ Finset.range (k + 1), 0 ≤ M j := fun j hj =>
    hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hM0_le : M 0 ≤ Bu := by
    have h0 := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    linarith [hBound.H_nonneg]
  rw [← J.value_eq hx]
  have hEqV : J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) :=
    congrArg (J.jet 0 x) (Subsingleton.elim _ _)
  rw [hEqV, LinearIsometryEquiv.norm_map]
  exact (hBound.jet_le 0 (Nat.zero_le k) x (subset_closure hx)).trans hM0_le

/-- Pointwise Hölder increment bound on `u` from `HolderData Q u 0 ν Bu`. -/
theorem norm_sub_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {ν Bu : ℝ}
    (hu : HolderData Q u 0 ν Bu) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖u x - u y‖ ≤ Bu * dist x y ^ ν := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hu
  simp only [Nat.zero_add, Finset.sum_range_one] at hSum
  have hH_le : H ≤ Bu := by linarith [hBound.M_nonneg 0 le_rfl]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg (by linarith [hBound.M_nonneg 0 le_rfl, hBound.H_nonneg])
      (Real.rpow_nonneg le_rfl _)
  · rw [← J.value_eq hx, ← J.value_eq hy]
    have hEqV (z : E) : J.value z = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 z) :=
      congrArg (J.jet 0 z) (Subsingleton.elim _ _)
    rw [hEqV x, hEqV y, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (hBound.increment_le x (subset_closure hx) y (subset_closure hy) hxy).trans
      (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))

theorem norm_fderiv_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {k : ℕ} {ν Bu : ℝ}
    (hu : HolderData Q u (k + 1) ν Bu) {x : E} (hx : x ∈ Q) :
    ‖fderiv ℝ u x‖ ≤ Bu :=
  norm_le_of_holderData (holderData_fderiv hu) hx

theorem norm_fderiv_sub_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {ν Bu : ℝ}
    (hu : HolderData Q u 1 ν Bu) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ Bu * dist x y ^ ν :=
  norm_sub_le_of_holderData (holderData_fderiv hu) hx hy

theorem norm_fderiv2_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {ν Bu : ℝ}
    (hu : HolderData Q u 2 ν Bu) {x : E} (hx : x ∈ Q) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Bu :=
  norm_le_of_holderData (holderData_fderiv_two hu) hx

theorem norm_fderiv2_sub_le_of_holderData {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set E} {u : E → F} {ν Bu : ℝ}
    (hu : HolderData Q u 2 ν Bu) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ Bu * dist x y ^ ν :=
  norm_sub_le_of_holderData (holderData_fderiv_two hu) hx hy

/-- Construct `ForceBound Q ν f Bf 1` (`= HolderData Q f 0 ν Bf`) from continuous bounds on `closure Q`. -/
theorem forceBound_one_of_closed_bounds {Q : Set Cartesian} (hQ : IsOpen Q)
    {f f₀ : Cartesian → Cartesian} {ν M₀ H₀ Bf : ℝ}
    (hCont : ContinuousOn f₀ (closure Q)) (hEq : EqOn f₀ f Q)
    (hM₀nn : 0 ≤ M₀) (hH₀nn : 0 ≤ H₀) (hSum : M₀ + H₀ ≤ Bf)
    (hM₀ : ∀ x ∈ closure Q, ‖f₀ x‖ ≤ M₀)
    (hH₀ : ∀ x ∈ closure Q, ∀ y ∈ closure Q, x ≠ y → ‖f₀ x - f₀ y‖ ≤ H₀ * dist x y ^ ν) :
    ForceBound Q ν f Bf 1 := by
  let J := closedPatchJetsZero hQ hCont hEq
  refine ⟨J, fun _ => M₀, H₀, holderBound_closedPatchJetsZero hQ hCont hEq hM₀nn hH₀nn hM₀ hH₀, ?_⟩
  simp only [Nat.zero_add, Finset.sum_range_one]
  exact hSum

private lemma continuous_extension_of_open_holder {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Q : Set E} {f : E → F} {ν M₀ H₀ : ℝ}
    (hν : 0 < ν) (hH₀nn : 0 ≤ H₀)
    (hM₀ : ∀ x ∈ Q, ‖f x‖ ≤ M₀)
    (hH₀ : ∀ x ∈ Q, ∀ y ∈ Q, ‖f x - f y‖ ≤ H₀ * dist x y ^ ν) :
    ∃ f₀ : E → F, ContinuousOn f₀ (closure Q) ∧ EqOn f₀ f Q ∧
      (∀ x ∈ closure Q, ‖f₀ x‖ ≤ M₀) ∧
      (∀ x ∈ closure Q, ∀ y ∈ closure Q, ‖f₀ x - f₀ y‖ ≤ H₀ * dist x y ^ ν) := by
  classical
  have hSeqEx : ∀ x ∈ closure Q, ∃ s : ℕ → E, (∀ n, s n ∈ Q) ∧
      ∀ n, dist (s n) x < 1 / ((n : ℝ) + 1) := by
    intro x hx
    choose s hsQ hsDist using fun n : ℕ =>
      Metric.mem_closure_iff.mp hx (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨s, hsQ, fun n => by simpa [dist_comm] using hsDist n⟩
  let seq (x : E) : ℕ → E :=
    if hx : x ∈ closure Q then (hSeqEx x hx).choose else fun _ => 0
  have hSeq_mem {x : E} (hx : x ∈ closure Q) (n : ℕ) : seq x n ∈ Q := by
    simp only [seq, hx, ↓reduceDIte]
    exact (hSeqEx x hx).choose_spec.1 n
  have hSeq_dist {x : E} (hx : x ∈ closure Q) (n : ℕ) : dist (seq x n) x < 1 / ((n : ℝ) + 1) := by
    simp only [seq, hx, ↓reduceDIte]
    exact (hSeqEx x hx).choose_spec.2 n
  have hSeq_tend {x : E} (hx : x ∈ closure Q) : Tendsto (seq x) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hSeq_dist hx n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
  have hSeq_cauchy {x : E} (hx : x ∈ closure Q) : CauchySeq (fun n => f (seq x n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hPos : 0 < (ε / (H₀ + 1)) ^ (ν⁻¹) := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < (ε / (H₀ + 1)) ^ (ν⁻¹) / 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm1 : dist (seq x m) x < 1 / ((N : ℝ) + 1) := (hSeq_dist hx m).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))
    have hn1 : dist (seq x n) x < 1 / ((N : ℝ) + 1) := (hSeq_dist hx n).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn))
    have hDist : dist (seq x m) (seq x n) < (ε / (H₀ + 1)) ^ (ν⁻¹) := by
      calc
        dist (seq x m) (seq x n) ≤ dist (seq x m) x + dist x (seq x n) := dist_triangle _ _ _
        _ = dist (seq x m) x + dist (seq x n) x := by rw [dist_comm x]
        _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add hm1 hn1
        _ < (ε / (H₀ + 1)) ^ (ν⁻¹) / 2 + (ε / (H₀ + 1)) ^ (ν⁻¹) / 2 := add_lt_add hN hN
        _ = (ε / (H₀ + 1)) ^ (ν⁻¹) := add_halves _
    have hPow : dist (seq x m) (seq x n) ^ ν ≤ ε / (H₀ + 1) := by
      have h1 := Real.rpow_le_rpow dist_nonneg hDist.le hν.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hν.ne', Real.rpow_one] at h1
    rw [dist_eq_norm]
    calc
      ‖f (seq x m) - f (seq x n)‖ ≤ H₀ * dist (seq x m) (seq x n) ^ ν :=
          hH₀ _ (hSeq_mem hx m) _ (hSeq_mem hx n)
      _ ≤ H₀ * (ε / (H₀ + 1)) := mul_le_mul_of_nonneg_left hPow hH₀nn
      _ < (H₀ + 1) * (ε / (H₀ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  let f₀ (x : E) : F :=
    if hx : x ∈ closure Q then limUnder atTop (fun n => f (seq x n)) else 0
  have hf₀_tend {x : E} (hx : x ∈ closure Q) :
      Tendsto (fun n => f (seq x n)) atTop (𝓝 (f₀ x)) := by
    simp only [f₀, hx, ↓reduceDIte]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hSeq_cauchy hx)
    simpa [hy.limUnder_eq] using hy
  have hf₀_norm {x : E} (hx : x ∈ closure Q) : ‖f₀ x‖ ≤ M₀ :=
    le_of_tendsto (hf₀_tend hx).norm (Eventually.of_forall fun n => hM₀ _ (hSeq_mem hx n))
  have hf₀_hold {x : E} (hx : x ∈ closure Q) {y : E} (hy : y ∈ closure Q) :
      ‖f₀ x - f₀ y‖ ≤ H₀ * dist x y ^ ν := by
    have hLimL : Tendsto (fun n => ‖f (seq x n) - f (seq y n)‖) atTop (𝓝 ‖f₀ x - f₀ y‖) :=
      ((hf₀_tend hx).sub (hf₀_tend hy)).norm
    have hLimR : Tendsto (fun n => H₀ * dist (seq x n) (seq y n) ^ ν) atTop
        (𝓝 (H₀ * dist x y ^ ν)) :=
      tendsto_const_nhds.mul
        ((Real.continuous_rpow_const hν.le).continuousAt.tendsto.comp
          ((hSeq_tend hx).dist (hSeq_tend hy)))
    exact le_of_tendsto_of_tendsto hLimL hLimR
      (Eventually.of_forall fun n => hH₀ _ (hSeq_mem hx n) _ (hSeq_mem hy n))
  have hf₀_eq : EqOn f₀ f Q := by
    intro x hx
    have hxcl : x ∈ closure Q := subset_closure hx
    have hLimL : Tendsto (fun n => ‖f (seq x n) - f x‖) atTop (𝓝 ‖f₀ x - f x‖) :=
      ((hf₀_tend hxcl).sub tendsto_const_nhds).norm
    have hLimR : Tendsto (fun n => H₀ * dist (seq x n) x ^ ν) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := H₀)).mul
        ((Real.continuous_rpow_const hν.le).continuousAt.tendsto.comp
          ((hSeq_tend hxcl).dist (tendsto_const_nhds (x := x))))
      simpa [Real.zero_rpow hν.ne'] using h
    have hLe : ‖f₀ x - f x‖ ≤ 0 := le_of_tendsto_of_tendsto hLimL hLimR
      (Eventually.of_forall fun n => hH₀ _ (hSeq_mem hxcl n) _ hx)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hLe)
  have hf₀_cont : ContinuousOn f₀ (closure Q) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨(ε / (H₀ + 1)) ^ (ν⁻¹), Real.rpow_pos_of_pos (by positivity) _, fun y hy hdy => ?_⟩
    have hPow : dist y x ^ ν ≤ ε / (H₀ + 1) := by
      have h1 := Real.rpow_le_rpow dist_nonneg hdy.le hν.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hν.ne', Real.rpow_one] at h1
    rw [dist_eq_norm]
    calc
      ‖f₀ y - f₀ x‖ ≤ H₀ * dist y x ^ ν := hf₀_hold hy hx
      _ ≤ H₀ * (ε / (H₀ + 1)) := mul_le_mul_of_nonneg_left hPow hH₀nn
      _ < (H₀ + 1) * (ε / (H₀ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨f₀, hf₀_cont, hf₀_eq, fun x hx => hf₀_norm hx, fun x hx y hy => hf₀_hold hx hy⟩

/-- Every `HolderData Q f 0 ν Bf` gives `ForceBound Q ν f Bf 1`. -/
theorem forceBound_one_of_holderData {Q : Set Cartesian} {f : Cartesian → Cartesian} {ν Bf : ℝ}
    (hf : HolderData Q f 0 ν Bf) : ForceBound Q ν f Bf 1 := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  refine ⟨J, M, H, hBound, ?_⟩
  simpa [Nat.zero_add, Finset.sum_range_one] using hSum

/-- Construct `ForceBound Q ν f Bf 1` (`= HolderData Q f 0 ν Bf`) directly from open-set `L^∞` and
`ν`-Hölder bounds on `Q` (for `0 < ν`). -/
theorem forceBound_one_of_open_bounds {Q : Set Cartesian} (hQ : IsOpen Q)
    {f : Cartesian → Cartesian} {ν M₀ H₀ Bf : ℝ}
    (hν : 0 < ν) (hM₀nn : 0 ≤ M₀) (hH₀nn : 0 ≤ H₀) (hSum : M₀ + H₀ ≤ Bf)
    (hM₀ : ∀ x ∈ Q, ‖f x‖ ≤ M₀)
    (hH₀ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ‖f x - f y‖ ≤ H₀ * dist x y ^ ν) :
    ForceBound Q ν f Bf 1 := by
  have hH₀' : ∀ x ∈ Q, ∀ y ∈ Q, ‖f x - f y‖ ≤ H₀ * dist x y ^ ν := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, norm_zero, dist_self]
      exact mul_nonneg hH₀nn (Real.rpow_nonneg le_rfl _)
    · exact hH₀ x hx y hy hxy
  obtain ⟨f₀, hCont, hEq, hM₀_cl, hH₀_cl⟩ :=
    continuous_extension_of_open_holder hν hH₀nn hM₀ hH₀'
  exact forceBound_one_of_closed_bounds hQ hCont hEq hM₀nn hH₀nn hSum hM₀_cl
    fun x hx y hy _ => hH₀_cl x hx y hy

/-- Specialization of `forceBound_one_of_closed_bounds` to `halfSpace ∩ ball 0 1`. -/
theorem forceBound_one_halfSpace_ball_of_closed_bounds
    {f f₀ : Cartesian → Cartesian} {ν M₀ H₀ Bf : ℝ}
    (hCont : ContinuousOn f₀ (closure (halfSpace ∩ ball (0 : Cartesian) 1)))
    (hEq : EqOn f₀ f (halfSpace ∩ ball (0 : Cartesian) 1))
    (hM₀nn : 0 ≤ M₀) (hH₀nn : 0 ≤ H₀) (hSum : M₀ + H₀ ≤ Bf)
    (hM₀ : ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) 1), ‖f₀ x‖ ≤ M₀)
    (hH₀ : ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) 1),
      ∀ y ∈ closure (halfSpace ∩ ball (0 : Cartesian) 1), x ≠ y →
        ‖f₀ x - f₀ y‖ ≤ H₀ * dist x y ^ ν) :
    ForceBound (halfSpace ∩ ball (0 : Cartesian) 1) ν f Bf 1 :=
  forceBound_one_of_closed_bounds (isOpen_halfSpace.inter isOpen_ball)
    hCont hEq hM₀nn hH₀nn hSum hM₀ hH₀

/-- Specialization of `forceBound_one_of_open_bounds` to `halfSpace ∩ ball 0 1`. -/
theorem forceBound_one_halfSpace_ball_of_open_bounds
    {f : Cartesian → Cartesian} {ν M₀ H₀ Bf : ℝ}
    (hν : 0 < ν) (hM₀nn : 0 ≤ M₀) (hH₀nn : 0 ≤ H₀) (hSum : M₀ + H₀ ≤ Bf)
    (hM₀ : ∀ x ∈ halfSpace ∩ ball (0 : Cartesian) 1, ‖f x‖ ≤ M₀)
    (hH₀ : ∀ x ∈ halfSpace ∩ ball (0 : Cartesian) 1,
      ∀ y ∈ halfSpace ∩ ball (0 : Cartesian) 1, x ≠ y →
        ‖f x - f y‖ ≤ H₀ * dist x y ^ ν) :
    ForceBound (halfSpace ∩ ball (0 : Cartesian) 1) ν f Bf 1 :=
  forceBound_one_of_open_bounds (isOpen_halfSpace.inter isOpen_ball)
    hν hM₀nn hH₀nn hSum hM₀ hH₀

/-- Pullback composition for `ClosedPatchJets` on convex domains (wrapper around
`AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_comp`). -/
theorem exists_closedPatchJets_comp_budget {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {g : V → W_sp}
      (_hMaps : MapsTo φ U W) (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
      {Bg : ℝ}, HolderBudget Jφ ν Kφ → HolderBudget Jg ν Bg →
        ∃ J : ClosedPatchJets U (g ∘ φ) k, HolderBudget J ν (C * Bg) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp (E := E) (V := V) k ν Kφ hν0 hν1 hKφ
  refine ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps Jφ Jg {_} hJφ hJg => ?_⟩
  exact hComp hU hMaps Jφ Jg hJφ hJg

/-- Pullback composition for `HolderData` on convex domains. -/
theorem exists_holderData_comp {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {g : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ (max 1 k) ν Kφ →
        ∀ {Bg : ℝ}, HolderData W g k ν Bg →
          HolderData U (g ∘ φ) k ν (C * Bg) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp (E := E) (V := V) k ν Kφ hν0 hν1 hKφ
  refine ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps hφ {_} hg => ?_⟩
  obtain ⟨Jφ, hJφ⟩ := hφ
  obtain ⟨Jg, hJg⟩ := hg
  obtain ⟨J, hJ⟩ := hComp hU hMaps Jφ Jg hJφ hJg
  exact ⟨J, hJ⟩

/-- Pullback composition for `HolderData` on convex domains when the chart `φ` has `HolderData`
of order `2` and `k ≤ 2` (downcasting `φ` via `closedPatchJetsOfLe`). -/
theorem exists_holderData_comp_of_chartTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (hk : k ≤ 2) {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {g : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 2 ν Kφ →
        ∀ {Bg : ℝ}, HolderData W g k ν Bg →
          HolderData U (g ∘ φ) k ν (C * Bg) := by
  have hK4 : 0 ≤ 4 * Kφ := by positivity
  obtain ⟨C, hC0, hComp⟩ :=
    exists_closedPatchJets_comp (E := E) (V := V) k ν (4 * Kφ) hν0 hν1 hK4
  refine ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps hφ {_} hg => ?_⟩
  obtain ⟨Jφ, hJφ⟩ := hφ
  obtain ⟨Jg, hJg⟩ := hg
  have hLe : max 1 k ≤ 2 := max_le (by omega) hk
  let Jφ' := closedPatchJetsOfLe Jφ hLe
  have hJφ' : HolderBudget Jφ' ν (4 * Kφ) :=
    holderBudget_ofLe_convex hU Jφ hν0 hν1 hJφ hLe
  obtain ⟨J, hJ⟩ := hComp hU hMaps Jφ' Jg hJφ' hJg
  exact ⟨J, hJ⟩

/-- Order-`1` pullback composition for `ClosedPatchJets`. -/
theorem exists_closedPatchJets_pullback_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {g : V → W_sp}
      (_hMaps : MapsTo φ U W) (Jφ : ClosedPatchJets U φ 1) (Jg : ClosedPatchJets W g 1)
      {Bg : ℝ}, HolderBudget Jφ ν Kφ → HolderBudget Jg ν Bg →
        ∃ J : ClosedPatchJets U (g ∘ φ) 1, HolderBudget J ν (C * Bg) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp_budget (E := E) (V := V) 1 hν0 hν1 hKφ
  rw [show max 1 1 = 1 by decide] at hComp
  exact ⟨C, hC0, hComp⟩

/-- Order-`2` pullback composition for `ClosedPatchJets`. -/
theorem exists_closedPatchJets_pullback_orderTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {g : V → W_sp}
      (_hMaps : MapsTo φ U W) (Jφ : ClosedPatchJets U φ 2) (Jg : ClosedPatchJets W g 2)
      {Bg : ℝ}, HolderBudget Jφ ν Kφ → HolderBudget Jg ν Bg →
        ∃ J : ClosedPatchJets U (g ∘ φ) 2, HolderBudget J ν (C * Bg) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp_budget (E := E) (V := V) 2 hν0 hν1 hKφ
  rw [show max 1 2 = 2 by decide] at hComp
  exact ⟨C, hC0, hComp⟩

/-- Pullback of `fderiv ℝ u` along a `C^{1,ν}` chart `φ` as
`ClosedPatchJets _ ((fderiv ℝ u) ∘ φ) 1`. -/
theorem exists_closedPatchJets_pullback_fderiv_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ U W) (Jφ : ClosedPatchJets U φ 1) (Ju : ClosedPatchJets W u 2)
      {Bu : ℝ}, HolderBudget Jφ ν Kφ → HolderBudget Ju ν Bu →
        ∃ J : ClosedPatchJets U ((fderiv ℝ u) ∘ φ) 1, HolderBudget J ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp (E := E) (V := V) 1 ν Kφ hν0 hν1 hKφ
  rw [show max 1 1 = 1 by decide] at hComp
  refine ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps Jφ Ju {_} hJφ hJu => ?_⟩
  exact hComp hU hMaps Jφ (closedPatchJets_fderiv Ju) hJφ (holderBudget_closedPatchJets_fderiv Ju hJu)

/-- Order-`0` pullback for `HolderData`, yielding `HolderData U (f ∘ φ) 0 ν (C * Bf)`. -/
theorem exists_holderData_pullback_orderZero {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {f : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 1 ν Kφ →
        ∀ {Bf : ℝ}, HolderData W f 0 ν Bf →
          HolderData U (f ∘ φ) 0 ν (C * Bf) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_comp (E := E) (V := V) 0 hν0 hν1 hKφ
  rw [show max 1 0 = 1 by decide] at hComp
  exact ⟨C, hC0, hComp⟩

/-- Pullback of `ForceBound W ν f Bf 1` to `ForceBound U ν (f ∘ φ) (C * Bf) 1`. -/
theorem exists_forceBound_pullback_one
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {U W : Set Cartesian} (_hU : Convex ℝ U) {φ f : Cartesian → Cartesian}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 1 ν Kφ →
        ∀ {Bf : ℝ}, ForceBound W ν f Bf 1 →
          ForceBound U ν (f ∘ φ) (C * Bf) 1 := by
  obtain ⟨C, hC0, hPull⟩ := exists_holderData_pullback_orderZero (E := Cartesian) (V := Cartesian)
    hν0 hν1 hKφ
  refine ⟨C, hC0, fun {_ _} hU {_ _} hMaps hφ {_} hf => ?_⟩
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  have hf0 : HolderData _ _ 0 ν _ :=
    ⟨J, M, H, hBound, by simpa [Nat.zero_add, Finset.sum_range_one] using hSum⟩
  exact forceBound_one_of_holderData (hPull hU hMaps hφ hf0)

/-- Order-`1` pullback for `HolderData`, yielding `HolderData U (p ∘ φ) 1 ν (C * Bp)`. -/
theorem exists_holderData_pullback_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {p : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 1 ν Kφ →
        ∀ {Bp : ℝ}, HolderData W p 1 ν Bp →
          HolderData U (p ∘ φ) 1 ν (C * Bp) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_comp (E := E) (V := V) 1 hν0 hν1 hKφ
  rw [show max 1 1 = 1 by decide] at hComp
  exact ⟨C, hC0, hComp⟩

/-- Order-`1` pullback for `HolderData` when the chart `φ` has `HolderData` of order `2`. -/
theorem exists_holderData_pullback_orderOne_of_chartTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {p : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 2 ν Kφ →
        ∀ {Bp : ℝ}, HolderData W p 1 ν Bp →
          HolderData U (p ∘ φ) 1 ν (C * Bp) :=
  exists_holderData_comp_of_chartTwo (E := E) (V := V) 1 (by decide) hν0 hν1 hKφ

/-- Order-`2` pullback for `HolderData`, yielding `HolderData U (u ∘ φ) 2 ν (C * Bu)`. -/
theorem exists_holderData_pullback_orderTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData U (u ∘ φ) 2 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_comp (E := E) (V := V) 2 hν0 hν1 hKφ
  rw [show max 1 2 = 2 by decide] at hComp
  exact ⟨C, hC0, hComp⟩

/-- Pullback of `fderiv ℝ u` along `φ` (`HolderData U φ 1 ν Kφ`) as
`HolderData U ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu)`. -/
theorem exists_holderData_pullback_fderiv_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 1 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData U ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_pullback_orderOne (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps hφ {_} hu =>
    hComp hU hMaps hφ (holderData_fderiv hu)⟩

/-- Pullback of `fderiv ℝ u` along an order-`2` chart `φ` as
`HolderData U ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu)`. -/
theorem exists_holderData_pullback_fderiv_orderOne_of_chartTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData U ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ :=
    exists_holderData_pullback_orderOne_of_chartTwo (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps hφ {_} hu =>
    hComp hU hMaps hφ (holderData_fderiv hu)⟩

/-- Derivative `fderiv ℝ (u ∘ φ)` as `HolderData U (fderiv ℝ (u ∘ φ)) 1 ν (C * Bu)`. -/
theorem exists_holderData_pullback_fderiv_comp_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V} (_hU : Convex ℝ U) {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ U W),
      HolderData U φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData U (fderiv ℝ (u ∘ φ)) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_pullback_orderTwo (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {_ _} hU {_ _} hMaps hφ {_} hu =>
    holderData_fderiv (hComp hU hMaps hφ hu)⟩

/-- Specialization of `exists_holderData_pullback_orderOne` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {p : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 1 ν Kφ →
        ∀ {Bp : ℝ}, HolderData W p 1 ν Bp →
          HolderData (ball (0 : E) R₁) (p ∘ φ) 1 ν (C * Bp) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_pullback_orderOne (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hp =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hp⟩

/-- Specialization of `exists_holderData_pullback_orderOne_of_chartTwo` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_orderOne_of_chartTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {p : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 2 ν Kφ →
        ∀ {Bp : ℝ}, HolderData W p 1 ν Bp →
          HolderData (ball (0 : E) R₁) (p ∘ φ) 1 ν (C * Bp) := by
  obtain ⟨C, hC0, hComp⟩ :=
    exists_holderData_pullback_orderOne_of_chartTwo (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hp =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hp⟩

/-- Specialization of `exists_holderData_pullback_orderTwo` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_orderTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData (ball (0 : E) R₁) (u ∘ φ) 2 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := exists_holderData_pullback_orderTwo (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hu =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hu⟩

/-- Specialization of `exists_holderData_pullback_fderiv_orderOne` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_fderiv_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 1 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData (ball (0 : E) R₁) ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ :=
    exists_holderData_pullback_fderiv_orderOne (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hu =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hu⟩

/-- Specialization of `exists_holderData_pullback_fderiv_orderOne_of_chartTwo` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_fderiv_orderOne_of_chartTwo {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData (ball (0 : E) R₁) ((fderiv ℝ u) ∘ φ) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ :=
    exists_holderData_pullback_fderiv_orderOne_of_chartTwo (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hu =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hu⟩

/-- Specialization of `exists_holderData_pullback_fderiv_comp_orderOne` to `ball 0 R₁`. -/
theorem exists_holderData_ball_pullback_fderiv_comp_orderOne {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {R₁ : ℝ} {W : Set V} {φ : E → V} {u : V → W_sp}
      (_hMaps : MapsTo φ (ball (0 : E) R₁) W),
      HolderData (ball (0 : E) R₁) φ 2 ν Kφ →
        ∀ {Bu : ℝ}, HolderData W u 2 ν Bu →
          HolderData (ball (0 : E) R₁) (fderiv ℝ (u ∘ φ)) 1 ν (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ :=
    exists_holderData_pullback_fderiv_comp_orderOne (E := E) (V := V) hν0 hν1 hKφ
  exact ⟨C, hC0, fun {_} _ _ {R₁} {_ _ _} hMaps hφ {_} hu =>
    hComp (convex_ball (0 : E) R₁) hMaps hφ hu⟩

/-- Specialization of `exists_forceBound_pullback_one` to `ball 0 R₁`. -/
theorem exists_forceBound_ball_pullback_one
    {ν Kφ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {R₁ : ℝ} {W : Set Cartesian} {φ f : Cartesian → Cartesian}
      (_hMaps : MapsTo φ (ball (0 : Cartesian) R₁) W),
      HolderData (ball (0 : Cartesian) R₁) φ 1 ν Kφ →
        ∀ {Bf : ℝ}, ForceBound W ν f Bf 1 →
          ForceBound (ball (0 : Cartesian) R₁) ν (f ∘ φ) (C * Bf) 1 := by
  obtain ⟨C, hC0, hComp⟩ := exists_forceBound_pullback_one hν0 hν1 hKφ
  exact ⟨C, hC0, fun {R₁} {_ _ _} hMaps hφ {_} hf =>
    hComp (convex_ball (0 : Cartesian) R₁) hMaps hφ hf⟩

end HolderPullbackAndForceBound

section FlatBoundaryTrace

private lemma norm_basisVec3 (i : Fin 3) : ‖basisVec3 i‖ = 1 := by
  have h : basisVec3 i = PiLp.single (2 : ENNReal) i (1 : ℝ) := rfl
  rw [h, PiLp.norm_single]
  simp

private lemma toHalfSpace_zero_axial (y : ℝ) :
    toHalfSpace (WithLp.toLp 2 ![0, y]) 0 = y • basisVec3 1 := by
  ext i
  fin_cases i <;> simp [toHalfSpace, basisVec3]

/-- Every point of `closedHalfSpace ∩ ball 0 r` lies in `closure (halfSpace ∩ ball 0 r)`. -/
theorem closedHalfSpace_inter_ball_subset_closure (r : ℝ) :
    closedHalfSpace ∩ ball (0 : Cartesian) r ⊆ closure (halfSpace ∩ ball (0 : Cartesian) r) := by
  intro x hx
  have hx2 : 0 ≤ x.ofLp 2 := hx.1
  have hxr : ‖x‖ < r := by simpa [mem_ball, dist_zero_right] using hx.2
  set δ := r - ‖x‖
  have hδ : 0 < δ := sub_pos.mpr hxr
  let s (n : ℕ) : Cartesian := x + (δ / (2 * ((n : ℝ) + 1))) • basisVec3 2
  have hsMem (n : ℕ) : s n ∈ halfSpace ∩ ball (0 : Cartesian) r := by
    refine ⟨?_, ?_⟩
    · change 0 < (s n).ofLp 2
      have hcoord : (s n).ofLp 2 = x.ofLp 2 + δ / (2 * ((n : ℝ) + 1)) := by
        simp [s, basisVec3]
      rw [hcoord]
      positivity
    · rw [mem_ball, dist_zero_right]
      have hStep : δ / (2 * ((n : ℝ) + 1)) ≤ δ / 2 := by
        apply div_le_div_of_nonneg_left hδ.le (by positivity)
        linarith
      calc
        ‖s n‖ ≤ ‖x‖ + ‖(δ / (2 * ((n : ℝ) + 1))) • basisVec3 2‖ := norm_add_le _ _
        _ = ‖x‖ + δ / (2 * ((n : ℝ) + 1)) := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_basisVec3 2, mul_one]
        _ ≤ ‖x‖ + δ / 2 := add_le_add_right hStep _
        _ < r := by dsimp [δ]; linarith
  have hsTend : Tendsto s atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hDen : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hDen
    simpa [s] using (tendsto_const_nhds (x := x)).add
      (h0.smul (tendsto_const_nhds (x := basisVec3 2)))
  exact mem_closure_of_tendsto hsTend (Eventually.of_forall hsMem)

private lemma hasDerivAt_limit_interval {U : Set ℝ} (hUo : IsOpen U) (hUconv : Convex ℝ U)
    {z₀ : ℝ} (hz₀ : z₀ ∈ U)
    {F F' : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ} {B : ℝ}
    (hDeriv : ∀ n, ∀ z ∈ U, HasDerivAt (F n) (F' n z) z)
    (hCont : ContinuousOn f' U)
    (hContN : ∀ n, ContinuousOn (F' n) U)
    (hBound : ∀ n, ∀ z ∈ U, |F' n z| ≤ B)
    (hTendF : ∀ z ∈ U, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hTendF' : ∀ z ∈ U, Tendsto (fun n => F' n z) atTop (𝓝 (f' z))) :
    ∀ z ∈ U, HasDerivAt f (f' z) z := by
  have hU_icc {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) : Icc a b ⊆ U :=
    hUconv.ordConnected.out ha hb
  have hU_uIcc {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) : uIcc a b ⊆ U := by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab]; exact hU_icc ha hb hab
    · rw [uIcc_of_ge hba]; exact hU_icc hb ha hba
  have hFTC_le {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) :
      ∫ t in a..b, f' t = f b - f a := by
    have hSub : Icc a b ⊆ U := hU_icc ha hb hab
    have hIntEq (n : ℕ) : ∫ t in Ioc a b, F' n t = F n b - F n a := by
      rw [← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hDeriv n z (hSub (uIcc_of_le hab ▸ hz)))
        ((hContN n).mono hSub |>.intervalIntegrable_of_Icc hab)
    have hLimInt : Tendsto (fun n => ∫ t in Ioc a b, F' n t) atTop
        (𝓝 (∫ t in Ioc a b, f' t)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
      · intro n
        exact ((hContN n).mono (Ioc_subset_Icc_self.trans hSub)).aestronglyMeasurable
          measurableSet_Ioc
      · have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
        exact integrable_const B
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simpa [Real.norm_eq_abs] using hBound n t (hSub (Ioc_subset_Icc_self ht))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hTendF' t (hSub (Ioc_subset_Icc_self ht))
    have hLimRHS : Tendsto (fun n => F n b - F n a) atTop (𝓝 (f b - f a)) :=
      (hTendF b hb).sub (hTendF a ha)
    have hLimEq : Tendsto (fun n => ∫ t in Ioc a b, F' n t) atTop (𝓝 (f b - f a)) := by
      simpa only [hIntEq] using hLimRHS
    rw [intervalIntegral.integral_of_le hab]
    exact tendsto_nhds_unique hLimInt hLimEq
  have hFTC (z : ℝ) (hz : z ∈ U) : f z₀ + ∫ t in z₀..z, f' t = f z := by
    rcases le_total z₀ z with hzle | hzge
    · rw [hFTC_le hz₀ hz hzle]; ring
    · rw [intervalIntegral.integral_symm, hFTC_le hz hz₀ hzge]; ring
  intro z hz
  have hInt : IntervalIntegrable f' volume z₀ z :=
    (hCont.mono (hU_uIcc hz₀ hz)).intervalIntegrable
  have hMeas : StronglyMeasurableAtFilter f' (𝓝 z) volume :=
    hCont.stronglyMeasurableAtFilter hUo z hz
  have hContAt : ContinuousAt f' z := hCont.continuousAt (hUo.mem_nhds hz)
  have hDerivG : HasDerivAt (fun u => f z₀ + ∫ t in z₀..u, f' t) (f' z) z :=
    (intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt).const_add (f z₀)
  refine hDerivG.congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hz] with u hu
  exact (hFTC u hu).symm

private lemma contDiffOn_two_of_hasDerivAt {U : Set ℝ} (hUo : IsOpen U)
    {g₀ g₁ g₂ : ℝ → ℝ}
    (hd0 : ∀ z ∈ U, HasDerivAt g₀ (g₁ z) z)
    (hd1 : ∀ z ∈ U, HasDerivAt g₁ (g₂ z) z)
    (hc2 : ContinuousOn g₂ U) :
    ContDiffOn ℝ 2 g₀ U ∧
      (∀ z ∈ U, iteratedDeriv 0 g₀ z = g₀ z) ∧
      (∀ z ∈ U, iteratedDeriv 1 g₀ z = g₁ z) ∧
      (∀ z ∈ U, iteratedDeriv 2 g₀ z = g₂ z) := by
  have hsmul (c : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ c =
      c • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun y => by simp [mul_comm]
  have hf1_eq : EqOn (fderivWithin ℝ g₁ U) (fun z => g₂ z • ContinuousLinearMap.id ℝ ℝ) U := by
    intro z hz
    rw [(hd1 z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUo.uniqueDiffOn z hz), hsmul]
  have hDiff1 : DifferentiableOn ℝ g₁ U :=
    fun z hz => (hd1 z hz).differentiableAt.differentiableWithinAt
  have hCd_g2 : ContDiffOn ℝ 0 (fun z => g₂ z • ContinuousLinearMap.id ℝ ℝ) U :=
    (contDiffOn_zero.mpr hc2).smul contDiffOn_const
  have hCd_g1 : ContDiffOn ℝ 1 g₁ U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hUo.uniqueDiffOn]
    exact ⟨hDiff1, by simp, hCd_g2.congr hf1_eq⟩
  have hf0_eq : EqOn (fderivWithin ℝ g₀ U) (fun z => g₁ z • ContinuousLinearMap.id ℝ ℝ) U := by
    intro z hz
    rw [(hd0 z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUo.uniqueDiffOn z hz), hsmul]
  have hDiff0 : DifferentiableOn ℝ g₀ U :=
    fun z hz => (hd0 z hz).differentiableAt.differentiableWithinAt
  have hCd_g1' : ContDiffOn ℝ 1 (fun z => g₁ z • ContinuousLinearMap.id ℝ ℝ) U :=
    hCd_g1.smul contDiffOn_const
  have hCd_g0 : ContDiffOn ℝ 2 g₀ U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hUo.uniqueDiffOn]
    exact ⟨hDiff0, by simp, hCd_g1'.congr hf0_eq⟩
  refine ⟨hCd_g0, fun z _ => rfl, fun z hz => ?_, fun z hz => ?_⟩
  · rw [iteratedDeriv_one]
    exact (hd0 z hz).deriv
  · rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hev : deriv g₀ =ᶠ[𝓝 z] g₁ := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      exact (hd0 y hy).deriv
    rw [hev.deriv_eq]
    exact (hd1 z hz).deriv

private lemma trace_c2nu_open_interval_of_closedPatchJets
    {w : Cartesian → Cartesian} {r r' z₀ α ν Bw scale : ℝ}
    (hr' : 0 < r') (hrr' : r' < r) (hα : 0 < α)
    (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) r) w 2)
    (hJ : HolderBudget J ν Bw) :
    let r'' := (r' + r) / 2
    let U := Ioo (z₀ - r'' / α) (z₀ + r'' / α)
    let g : ℝ → ℝ :=
      fun z => scale * (J.value (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
    ContDiffOn ℝ 2 g U ∧
      (∀ z ∈ U, |iteratedDeriv 0 g z| ≤ |scale| * Bw) ∧
      (∀ z ∈ U, |iteratedDeriv 1 g z| ≤ |scale| * α * Bw) ∧
      (∀ z ∈ U, |iteratedDeriv 2 g z| ≤ |scale| * α ^ 2 * Bw) ∧
      (∀ z₁ ∈ U, ∀ z₂ ∈ U,
        |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤
          |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν) := by
  intro r'' U g
  let Q : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) r
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hM0nn : 0 ≤ M 0 := hBound.M_nonneg 0 (by decide)
  have hM1nn : 0 ≤ M 1 := hBound.M_nonneg 1 (by decide)
  have hM2nn : 0 ≤ M 2 := hBound.M_nonneg 2 (by decide)
  have hHnn : 0 ≤ H := hBound.H_nonneg
  have hSumExp : M 0 + M 1 + M 2 + H ≤ Bw := by
    have hs : ∑ j ∈ Finset.range 3, M j = M 0 + M 1 + M 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    linarith
  have hM0le : M 0 ≤ Bw := by linarith
  have hM1le : M 1 ≤ Bw := by linarith
  have hM2le : M 2 ≤ Bw := by linarith
  have hHle : H ≤ Bw := by linarith
  have hr''gt : r' < r'' := by dsimp [r'']; linarith
  have hr''lt : r'' < r := by dsimp [r'']; linarith
  have hr''pos : 0 < r'' := lt_trans hr' hr''gt
  have hz₀U : z₀ ∈ U := ⟨by linarith [div_pos hr''pos hα], by linarith [div_pos hr''pos hα]⟩
  let v : Cartesian := basisVec3 1
  have hvNorm : ‖v‖ = 1 := norm_basisVec3 1
  let γ (z : ℝ) : Cartesian := toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0
  have hγ_eq (z : ℝ) : γ z = (α * (z - z₀)) • v := toHalfSpace_zero_axial (α * (z - z₀))
  have hγ_cont : Continuous γ := by
    have : γ = fun z => (α * (z - z₀)) • v := funext hγ_eq
    rw [this]
    fun_prop
  have hγ_norm {z : ℝ} (hz : z ∈ U) : ‖γ z‖ < r'' := by
    rw [hγ_eq, norm_smul, hvNorm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hα]
    have hzabs : |z - z₀| < r'' / α := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    calc
      α * |z - z₀| < α * (r'' / α) := mul_lt_mul_of_pos_left hzabs hα
      _ = r'' := mul_div_cancel₀ _ hα.ne'
  have hγ_cl {z : ℝ} (hz : z ∈ U) : γ z ∈ closure Q := by
    apply closedHalfSpace_inter_ball_subset_closure r
    refine ⟨?_, ?_⟩
    · change 0 ≤ (γ z).ofLp 2
      simp [γ, toHalfSpace]
    · rw [mem_ball, dist_zero_right]
      exact (hγ_norm hz).trans hr''lt
  let δ₀ := r - r''
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hr''lt
  let εn (n : ℕ) : ℝ := δ₀ / (2 * ((n : ℝ) + 1))
  have hεn_pos (n : ℕ) : 0 < εn n := by dsimp [εn]; positivity
  let γn (n : ℕ) (z : ℝ) : Cartesian := γ z + (εn n) • basisVec3 2
  have hγn_cont (n : ℕ) : Continuous (γn n) := hγ_cont.add continuous_const
  have hγn_mem (n : ℕ) {z : ℝ} (hz : z ∈ U) : γn n z ∈ Q := by
    refine ⟨?_, ?_⟩
    · change 0 < (γn n z).ofLp 2
      have h2 : (γn n z).ofLp 2 = εn n := by simp [γn, γ, toHalfSpace, basisVec3]
      rw [h2]
      exact hεn_pos n
    · rw [mem_ball, dist_zero_right]
      have hStep : εn n ≤ δ₀ / 2 := by
        dsimp [εn]
        apply div_le_div_of_nonneg_left hδ₀.le (by positivity)
        linarith
      calc
        ‖γn n z‖ ≤ ‖γ z‖ + ‖(εn n) • basisVec3 2‖ := norm_add_le _ _
        _ = ‖γ z‖ + εn n := by
            rw [norm_smul, Real.norm_of_nonneg (hεn_pos n).le, norm_basisVec3 2, mul_one]
        _ < r'' + δ₀ / 2 := add_lt_add_of_lt_of_le (hγ_norm hz) hStep
        _ < r := by dsimp [δ₀]; linarith
  have hγn_tend (z : ℝ) : Tendsto (fun n => γn n z) atTop (𝓝 (γ z)) := by
    have h0 : Tendsto εn atTop (𝓝 0) := by
      have hDen : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hDen
    simpa [γn] using (tendsto_const_nhds (x := γ z)).add
      (h0.smul (tendsto_const_nhds (x := basisVec3 2)))
  have hγn_deriv (n : ℕ) (z : ℝ) : HasDerivAt (γn n) (α • v) z := by
    have h1 : HasDerivAt (fun t : ℝ => (α * (t - z₀)) • v) (α • v) z := by
      have ht : HasDerivAt (fun t : ℝ => α * (t - z₀)) α z := by
        simpa using ((hasDerivAt_id z).sub_const z₀).const_mul α
      simpa using ht.smul_const v
    have h2 : HasDerivAt (fun t : ℝ => (α * (t - z₀)) • v + (εn n) • basisVec3 2) (α • v) z :=
      h1.add_const _
    simpa [γn, hγ_eq] using h2
  let ϕ₀ (x : Cartesian) : ℝ := scale * (J.value x).ofLp 2
  let ϕ₁ (x : Cartesian) : ℝ := scale * α * (J.jet 1 x (fun _ => v)).ofLp 2
  let ϕ₂ (x : Cartesian) : ℝ := scale * α ^ 2 * (J.jet 2 x (fun _ => v)).ofLp 2
  let L₀ : SpatialJet Cartesian Cartesian 0 →L[ℝ] ℝ :=
    scale • ((coordProjCLM 2).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian 0))
  let L₁ : SpatialJet Cartesian Cartesian 1 →L[ℝ] ℝ :=
    (scale * α) • ((coordProjCLM 2).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cartesian) Cartesian (fun _ => v)))
  have hϕ₀_eq (x : Cartesian) : ϕ₀ x = L₀ (J.jet 0 x) := by
    change scale * (J.value x).ofLp 2 = scale * (J.jet 0 x 0).ofLp 2
    have hEqV : J.value x = J.jet 0 x 0 := congrArg (J.jet 0 x) (Subsingleton.elim _ _)
    rw [hEqV]
  have hϕ₁_eq (x : Cartesian) : ϕ₁ x = L₁ (J.jet 1 x) := rfl
  have hϕ₀_cont : ContinuousOn ϕ₀ (closure Q) := by
    have hVal := closedPatchJets_value_continuousOn J
    exact continuousOn_const.mul ((coordProjCLM 2).continuous.comp_continuousOn hVal)
  have hϕ₁_cont : ContinuousOn ϕ₁ (closure Q) := by
    let A₁ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cartesian) Cartesian (fun _ => v))
    have hJet := J.continuous 1 (by decide)
    exact continuousOn_const.mul ((coordProjCLM 2).continuous.comp_continuousOn
      (A₁.continuous.comp_continuousOn hJet))
  have hϕ₂_cont : ContinuousOn ϕ₂ (closure Q) := by
    let A₂ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Cartesian) Cartesian (fun _ => v))
    have hJet := J.continuous 2 (by decide)
    exact continuousOn_const.mul ((coordProjCLM 2).continuous.comp_continuousOn
      (A₂.continuous.comp_continuousOn hJet))
  have hϕ₀_deriv (n : ℕ) {z : ℝ} (hz : z ∈ U) :
      HasDerivAt (fun t => ϕ₀ (γn n t)) (ϕ₁ (γn n z)) z := by
    have hJetD := (hasFDerivWithinAt_jet J (by decide : 0 + 1 ≤ 2) (hγn_mem n hz)).hasFDerivAt
      (J.isOpen.mem_nhds (hγn_mem n hz))
    have hComp := (L₀.hasFDerivAt.comp (γn n z) hJetD).comp_hasDerivAt z (hγn_deriv n z)
    have hFun : (fun t => L₀ (J.jet 0 (γn n t))) = fun t => ϕ₀ (γn n t) :=
      funext fun t => (hϕ₀_eq (γn n t)).symm
    change HasDerivAt (fun t => L₀ (J.jet 0 (γn n t)))
      (L₀ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) Cartesian)
        (J.jet 1 (γn n z)) (α • v))) z at hComp
    have hVal : L₀ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) Cartesian)
        (J.jet 1 (γn n z)) (α • v)) = ϕ₁ (γn n z) := by
      rw [map_smul, map_smul, smul_eq_mul]
      change α * (scale * (((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin 1 => Cartesian) Cartesian) (J.jet 1 (γn n z)) v) 0).ofLp 2) = ϕ₁ (γn n z)
      rw [continuousMultilinearCurryLeftEquiv_apply]
      have hCons : Fin.cons v (0 : Fin 0 → Cartesian) = fun _ : Fin 1 => v := by
        ext i; fin_cases i; rfl
      rw [hCons]
      dsimp only [ϕ₁]
      ring
    rw [hFun, hVal] at hComp
    exact hComp
  have hϕ₁_deriv (n : ℕ) {z : ℝ} (hz : z ∈ U) :
      HasDerivAt (fun t => ϕ₁ (γn n t)) (ϕ₂ (γn n z)) z := by
    have hJetD := (hasFDerivWithinAt_jet J (by decide : 1 + 1 ≤ 2) (hγn_mem n hz)).hasFDerivAt
      (J.isOpen.mem_nhds (hγn_mem n hz))
    have hComp := (L₁.hasFDerivAt.comp (γn n z) hJetD).comp_hasDerivAt z (hγn_deriv n z)
    change HasDerivAt (fun t => ϕ₁ (γn n t))
      (L₁ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian)
        (J.jet 2 (γn n z)) (α • v))) z at hComp
    have hVal : L₁ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) Cartesian)
        (J.jet 2 (γn n z)) (α • v)) = ϕ₂ (γn n z) := by
      rw [map_smul, map_smul, smul_eq_mul]
      change α * (scale * α * (((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin 2 => Cartesian) Cartesian) (J.jet 2 (γn n z)) v) (fun _ => v)).ofLp 2) =
        ϕ₂ (γn n z)
      rw [continuousMultilinearCurryLeftEquiv_apply]
      have hCons : Fin.cons v (fun _ : Fin 1 => v) = fun _ : Fin 2 => v := by
        ext i; fin_cases i <;> rfl
      rw [hCons]
      dsimp only [ϕ₂]
      ring
    rw [hVal] at hComp
    exact hComp
  have hϕ₀_bound {x : Cartesian} (hx : x ∈ closure Q) : |ϕ₀ x| ≤ |scale| * Bw := by
    have hValNorm : ‖J.value x‖ ≤ M 0 := by
      have hEqV : J.value x = (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian) (J.jet 0 x) :=
        congrArg (J.jet 0 x) (Subsingleton.elim _ _)
      rw [hEqV, LinearIsometryEquiv.norm_map]
      exact hBound.jet_le 0 (by decide) x hx
    have hCoord : |(J.value x).ofLp 2| ≤ ‖J.value x‖ := PiLp.norm_apply_le (J.value x) (2 : Fin 3)
    dsimp only [ϕ₀]
    rw [abs_mul]
    calc
      |scale| * |(J.value x).ofLp 2| ≤ |scale| * ‖J.value x‖ :=
          mul_le_mul_of_nonneg_left hCoord (abs_nonneg _)
      _ ≤ |scale| * M 0 := mul_le_mul_of_nonneg_left hValNorm (abs_nonneg _)
      _ ≤ |scale| * Bw := mul_le_mul_of_nonneg_left hM0le (abs_nonneg _)
  have hϕ₁_bound {x : Cartesian} (hx : x ∈ closure Q) : |ϕ₁ x| ≤ |scale| * α * M 1 := by
    have hJetNorm : ‖J.jet 1 x (fun _ => v)‖ ≤ M 1 := by
      calc
        ‖J.jet 1 x (fun _ => v)‖ ≤ ‖J.jet 1 x‖ * ∏ _ : Fin 1, ‖v‖ :=
            (J.jet 1 x).le_opNorm _
        _ = ‖J.jet 1 x‖ := by simp [hvNorm]
        _ ≤ M 1 := hBound.jet_le 1 (by decide) x hx
    have hCoord : |(J.jet 1 x (fun _ => v)).ofLp 2| ≤ ‖J.jet 1 x (fun _ => v)‖ :=
      PiLp.norm_apply_le (J.jet 1 x fun _ => v) (2 : Fin 3)
    dsimp only [ϕ₁]
    rw [abs_mul, abs_mul, abs_of_pos hα]
    calc
      |scale| * α * |(J.jet 1 x (fun _ => v)).ofLp 2|
          ≤ |scale| * α * ‖J.jet 1 x (fun _ => v)‖ :=
          mul_le_mul_of_nonneg_left hCoord (by positivity)
      _ ≤ |scale| * α * M 1 := mul_le_mul_of_nonneg_left hJetNorm (by positivity)
  have hϕ₂_bound {x : Cartesian} (hx : x ∈ closure Q) : |ϕ₂ x| ≤ |scale| * α ^ 2 * M 2 := by
    have hJetNorm : ‖J.jet 2 x (fun _ => v)‖ ≤ M 2 := by
      calc
        ‖J.jet 2 x (fun _ => v)‖ ≤ ‖J.jet 2 x‖ * ∏ _ : Fin 2, ‖v‖ :=
            (J.jet 2 x).le_opNorm _
        _ = ‖J.jet 2 x‖ := by simp [hvNorm]
        _ ≤ M 2 := hBound.jet_le 2 (by decide) x hx
    have hCoord : |(J.jet 2 x (fun _ => v)).ofLp 2| ≤ ‖J.jet 2 x (fun _ => v)‖ :=
      PiLp.norm_apply_le (J.jet 2 x fun _ => v) (2 : Fin 3)
    dsimp only [ϕ₂]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hα 2)]
    calc
      |scale| * α ^ 2 * |(J.jet 2 x (fun _ => v)).ofLp 2|
          ≤ |scale| * α ^ 2 * ‖J.jet 2 x (fun _ => v)‖ :=
          mul_le_mul_of_nonneg_left hCoord (by positivity)
      _ ≤ |scale| * α ^ 2 * M 2 := mul_le_mul_of_nonneg_left hJetNorm (by positivity)
  let g₀ (z : ℝ) : ℝ := ϕ₀ (γ z)
  let g₁ (z : ℝ) : ℝ := ϕ₁ (γ z)
  let g₂ (z : ℝ) : ℝ := ϕ₂ (γ z)
  have hg_cont : ContinuousOn g₂ U :=
    hϕ₂_cont.comp hγ_cont.continuousOn (fun _ hz => hγ_cl hz)
  have hg₁_cont : ContinuousOn g₁ U :=
    hϕ₁_cont.comp hγ_cont.continuousOn (fun _ hz => hγ_cl hz)
  have hg₀_deriv : ∀ z ∈ U, HasDerivAt g₀ (g₁ z) z := by
    refine hasDerivAt_limit_interval isOpen_Ioo (convex_Ioo _ _) hz₀U
      (F := fun n t => ϕ₀ (γn n t)) (F' := fun n t => ϕ₁ (γn n t)) (f := g₀) (f' := g₁)
      (B := |scale| * α * M 1) ?_ hg₁_cont ?_ ?_ ?_ ?_
    · exact fun n z hz => hϕ₀_deriv n hz
    · exact fun n => hϕ₁_cont.comp (hγn_cont n).continuousOn fun z hz => subset_closure (hγn_mem n hz)
    · exact fun n z hz => hϕ₁_bound (subset_closure (hγn_mem n hz))
    · intro z hz
      exact (hϕ₀_cont.continuousWithinAt (hγ_cl hz)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγn_tend z)
          (Eventually.of_forall fun n => subset_closure (hγn_mem n hz)))
    · intro z hz
      exact (hϕ₁_cont.continuousWithinAt (hγ_cl hz)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγn_tend z)
          (Eventually.of_forall fun n => subset_closure (hγn_mem n hz)))
  have hg₁_deriv : ∀ z ∈ U, HasDerivAt g₁ (g₂ z) z := by
    refine hasDerivAt_limit_interval isOpen_Ioo (convex_Ioo _ _) hz₀U
      (F := fun n t => ϕ₁ (γn n t)) (F' := fun n t => ϕ₂ (γn n t)) (f := g₁) (f' := g₂)
      (B := |scale| * α ^ 2 * M 2) ?_ hg_cont ?_ ?_ ?_ ?_
    · exact fun n z hz => hϕ₁_deriv n hz
    · exact fun n => hϕ₂_cont.comp (hγn_cont n).continuousOn fun z hz => subset_closure (hγn_mem n hz)
    · exact fun n z hz => hϕ₂_bound (subset_closure (hγn_mem n hz))
    · intro z hz
      exact (hϕ₁_cont.continuousWithinAt (hγ_cl hz)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγn_tend z)
          (Eventually.of_forall fun n => subset_closure (hγn_mem n hz)))
    · intro z hz
      exact (hϕ₂_cont.continuousWithinAt (hγ_cl hz)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγn_tend z)
          (Eventually.of_forall fun n => subset_closure (hγn_mem n hz)))
  obtain ⟨hCd, hD0, hD1, hD2⟩ := contDiffOn_two_of_hasDerivAt isOpen_Ioo hg₀_deriv hg₁_deriv hg_cont
  refine ⟨hCd, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hD0 z hz]
    exact hϕ₀_bound (hγ_cl hz)
  · intro z hz
    rw [hD1 z hz]
    exact (hϕ₁_bound (hγ_cl hz)).trans (mul_le_mul_of_nonneg_left hM1le (by positivity))
  · intro z hz
    rw [hD2 z hz]
    exact (hϕ₂_bound (hγ_cl hz)).trans (mul_le_mul_of_nonneg_left hM2le (by positivity))
  · intro z₁ hz₁ z₂ hz₂
    rw [hD2 z₁ hz₁, hD2 z₂ hz₂]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [sub_self, abs_zero, dist_self]
      have hBw0 : 0 ≤ Bw := le_trans hM0nn hM0le
      exact mul_nonneg (mul_nonneg (by positivity) hBw0)
        (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) ν)
    · have hγNe : γ z₁ ≠ γ z₂ := by
        intro hEq
        have hSm := (hγ_eq z₁).symm.trans (hEq.trans (hγ_eq z₂))
        have h1 := congrArg (fun x : Cartesian => x.ofLp 1) hSm
        simp [v, basisVec3] at h1
        apply hz
        linarith [mul_left_cancel₀ hα.ne' (by simpa using h1 : α * (z₁ - z₀) = α * (z₂ - z₀))]
      have hSubJet : ‖J.jet 2 (γ z₁) - J.jet 2 (γ z₂)‖ ≤ H * dist (γ z₁) (γ z₂) ^ ν :=
        hBound.increment_le (γ z₁) (hγ_cl hz₁) (γ z₂) (hγ_cl hz₂) hγNe
      have hSubApp : ‖((J.jet 2 (γ z₁) - J.jet 2 (γ z₂)) (fun _ => v))‖ ≤
          ‖J.jet 2 (γ z₁) - J.jet 2 (γ z₂)‖ := by
        calc
          ‖((J.jet 2 (γ z₁) - J.jet 2 (γ z₂)) (fun _ => v))‖
              ≤ ‖J.jet 2 (γ z₁) - J.jet 2 (γ z₂)‖ * ∏ _ : Fin 2, ‖v‖ :=
              (J.jet 2 (γ z₁) - J.jet 2 (γ z₂)).le_opNorm _
          _ = ‖J.jet 2 (γ z₁) - J.jet 2 (γ z₂)‖ := by simp [hvNorm]
      have hCoord : |((J.jet 2 (γ z₁) (fun _ => v)).ofLp 2 -
          (J.jet 2 (γ z₂) (fun _ => v)).ofLp 2)| ≤
          ‖((J.jet 2 (γ z₁) - J.jet 2 (γ z₂)) (fun _ => v))‖ := by
        simpa [sub_apply] using
          PiLp.norm_apply_le ((J.jet 2 (γ z₁) - J.jet 2 (γ z₂)) (fun _ => v)) (2 : Fin 3)
      have hDistγ : dist (γ z₁) (γ z₂) = α * dist z₁ z₂ := by
        rw [dist_eq_norm, hγ_eq z₁, hγ_eq z₂, ← sub_smul, norm_smul, hvNorm, mul_one,
          Real.norm_eq_abs]
        have hSub : α * (z₁ - z₀) - α * (z₂ - z₀) = α * (z₁ - z₂) := by ring
        rw [hSub, abs_mul, abs_of_pos hα, Real.dist_eq]
      have hPowDist : dist (γ z₁) (γ z₂) ^ ν = α ^ ν * dist z₁ z₂ ^ ν := by
        rw [hDistγ, Real.mul_rpow hα.le dist_nonneg]
      have hRpow : α ^ (2 : ℕ) * α ^ ν = α ^ (2 + ν) := by
        rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα]
        norm_num
      dsimp only [g₂, ϕ₂]
      rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (pow_pos hα 2)]
      calc
        |scale| * α ^ 2 * |((J.jet 2 (γ z₁) (fun _ => v)).ofLp 2 -
            (J.jet 2 (γ z₂) (fun _ => v)).ofLp 2)|
            ≤ |scale| * α ^ 2 * ‖((J.jet 2 (γ z₁) - J.jet 2 (γ z₂)) (fun _ => v))‖ :=
            mul_le_mul_of_nonneg_left hCoord (by positivity)
        _ ≤ |scale| * α ^ 2 * ‖J.jet 2 (γ z₁) - J.jet 2 (γ z₂)‖ :=
            mul_le_mul_of_nonneg_left hSubApp (by positivity)
        _ ≤ |scale| * α ^ 2 * (H * dist (γ z₁) (γ z₂) ^ ν) :=
            mul_le_mul_of_nonneg_left hSubJet (by positivity)
        _ = |scale| * (α ^ 2 * α ^ ν) * H * dist z₁ z₂ ^ ν := by
            rw [hPowDist]; ring
        _ = |scale| * α ^ (2 + ν) * H * dist z₁ z₂ ^ ν := by rw [hRpow]
        _ ≤ |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
            exact mul_le_mul_of_nonneg_left hHle (by positivity)

/-- Flat boundary `C^{2,ν}` axial trace extraction from `ClosedPatchJets (halfSpace ∩ ball 0 r) w 2`.
Because `HolderData` on the open half-ball only fixes `w` on `x₂ > 0`, the boundary trace evaluates
the continuous jet representative `J.value` along `x = toHalfSpace ![0, α * (z - z₀)] 0`. -/
theorem trace_c2nu_of_closedPatchJets
    {w : Cartesian → Cartesian} {r r' z₀ α ν Bw scale : ℝ}
    (hr' : 0 < r') (hrr' : r' < r) (hα : 0 < α)
    (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) r) w 2)
    (hJ : HolderBudget J ν Bw) :
    let g : ℝ → ℝ :=
      fun z => scale * (J.value (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
    ContDiffOn ℝ 2 g (Icc (z₀ - r' / α) (z₀ + r' / α)) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 0 g z| ≤ |scale| * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 1 g z| ≤ |scale| * α * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 2 g z| ≤ |scale| * α ^ 2 * Bw) ∧
      (∀ z₁ ∈ Icc (z₀ - r' / α) (z₀ + r' / α), ∀ z₂ ∈ Icc (z₀ - r' / α) (z₀ + r' / α),
        |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤
          |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν) := by
  have hr''gt : r' < (r' + r) / 2 := by linarith
  have hSub : Icc (z₀ - r' / α) (z₀ + r' / α) ⊆
      Ioo (z₀ - ((r' + r) / 2) / α) (z₀ + ((r' + r) / 2) / α) := by
    intro z hz
    have hlt : r' / α < ((r' + r) / 2) / α := div_lt_div_of_pos_right hr''gt hα
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hCd, hB0, hB1, hB2, hH⟩ := trace_c2nu_open_interval_of_closedPatchJets hr' hrr' hα J hJ
  exact ⟨hCd.mono hSub, fun z hz => hB0 z (hSub hz), fun z hz => hB1 z (hSub hz),
    fun z hz => hB2 z (hSub hz), fun z₁ hz₁ z₂ hz₂ => hH z₁ (hSub hz₁) z₂ (hSub hz₂)⟩

/-- Flat boundary `C^{2,ν}` axial trace extraction for `w` itself when `w` is continuous on
`closedHalfSpace ∩ ball 0 r`. -/
theorem trace_c2nu_of_holderData_continuous
    {w : Cartesian → Cartesian} {r r' z₀ α ν Bw scale : ℝ}
    (hr' : 0 < r') (hrr' : r' < r) (hα : 0 < α)
    (hw : HolderData (halfSpace ∩ ball (0 : Cartesian) r) w 2 ν Bw)
    (hCont : ContinuousOn w (closedHalfSpace ∩ ball (0 : Cartesian) r)) :
    let g : ℝ → ℝ :=
      fun z => scale * (w (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
    ContDiffOn ℝ 2 g (Icc (z₀ - r' / α) (z₀ + r' / α)) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 0 g z| ≤ |scale| * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 1 g z| ≤ |scale| * α * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 2 g z| ≤ |scale| * α ^ 2 * Bw) ∧
      (∀ z₁ ∈ Icc (z₀ - r' / α) (z₀ + r' / α), ∀ z₂ ∈ Icc (z₀ - r' / α) (z₀ + r' / α),
        |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤
          |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν) := by
  obtain ⟨J, hJ⟩ := hw
  let Q : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) r
  let r'' := (r' + r) / 2
  let U := Ioo (z₀ - r'' / α) (z₀ + r'' / α)
  have hUo : IsOpen U := isOpen_Ioo
  have hr''gt : r' < r'' := by dsimp [r'']; linarith
  have hr''lt : r'' < r := by dsimp [r'']; linarith
  have hSub : Icc (z₀ - r' / α) (z₀ + r' / α) ⊆ U := by
    intro z hz
    have hlt : r' / α < r'' / α := div_lt_div_of_pos_right hr''gt hα
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hValEq : EqOn J.value w (closedHalfSpace ∩ ball (0 : Cartesian) r) := by
    intro x hx
    have hx2 : 0 ≤ x.ofLp 2 := hx.1
    have hxr : ‖x‖ < r := by simpa [mem_ball, dist_zero_right] using hx.2
    set δ := r - ‖x‖
    have hδ : 0 < δ := sub_pos.mpr hxr
    let s (n : ℕ) : Cartesian := x + (δ / (2 * ((n : ℝ) + 1))) • basisVec3 2
    have hsMem (n : ℕ) : s n ∈ Q := by
      refine ⟨?_, ?_⟩
      · change 0 < (s n).ofLp 2
        have hcoord : (s n).ofLp 2 = x.ofLp 2 + δ / (2 * ((n : ℝ) + 1)) := by
          simp [s, basisVec3]
        rw [hcoord]
        positivity
      · rw [mem_ball, dist_zero_right]
        have hStep : δ / (2 * ((n : ℝ) + 1)) ≤ δ / 2 := by
          apply div_le_div_of_nonneg_left hδ.le (by positivity)
          linarith
        calc
          ‖s n‖ ≤ ‖x‖ + ‖(δ / (2 * ((n : ℝ) + 1))) • basisVec3 2‖ := norm_add_le _ _
          _ = ‖x‖ + δ / (2 * ((n : ℝ) + 1)) := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_basisVec3 2, mul_one]
          _ ≤ ‖x‖ + δ / 2 := add_le_add_right hStep _
          _ < r := by dsimp [δ]; linarith
    have hsClosed (n : ℕ) : s n ∈ closedHalfSpace ∩ ball (0 : Cartesian) r :=
      ⟨show 0 ≤ (s n).ofLp 2 from le_of_lt (hsMem n).1, (hsMem n).2⟩
    have hsCl (n : ℕ) : s n ∈ closure Q := subset_closure (hsMem n)
    have hsTend : Tendsto s atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hDen : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
        exact tendsto_const_nhds.div_atTop hDen
      simpa [s] using (tendsto_const_nhds (x := x)).add
        (h0.smul (tendsto_const_nhds (x := basisVec3 2)))
    have hTendJ : Tendsto (fun n => J.value (s n)) atTop (𝓝 (J.value x)) :=
      ((closedPatchJets_value_continuousOn J).continuousWithinAt
        (closedHalfSpace_inter_ball_subset_closure r hx)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsTend (Eventually.of_forall hsCl))
    have hTendW : Tendsto (fun n => w (s n)) atTop (𝓝 (w x)) :=
      (hCont.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsTend (Eventually.of_forall hsClosed))
    have hEqSeq : (fun n => J.value (s n)) = fun n => w (s n) :=
      funext fun n => J.value_eq (hsMem n)
    rw [hEqSeq] at hTendJ
    exact tendsto_nhds_unique hTendJ hTendW
  let gJ : ℝ → ℝ :=
    fun z => scale * (J.value (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
  let gw : ℝ → ℝ :=
    fun z => scale * (w (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
  have hgEq : EqOn gw gJ U := by
    intro z hz
    have hMem : toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0 ∈
        closedHalfSpace ∩ ball (0 : Cartesian) r := by
      refine ⟨?_, ?_⟩
      · change 0 ≤ (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0).ofLp 2
        simp [toHalfSpace]
      · rw [mem_ball, dist_zero_right, toHalfSpace_zero_axial, norm_smul, norm_basisVec3 1,
          mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hα]
        have hzabs : |z - z₀| < r'' / α := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        calc
          α * |z - z₀| < α * (r'' / α) := mul_lt_mul_of_pos_left hzabs hα
          _ = r'' := mul_div_cancel₀ _ hα.ne'
          _ < r := hr''lt
    dsimp only [gw, gJ]
    rw [hValEq hMem]
  have hIterEq (j : ℕ) (hj : j ≤ 2) {z : ℝ} (hz : z ∈ U) :
      iteratedDeriv j gw z = iteratedDeriv j gJ z := by
    have hev0 : gw =ᶠ[𝓝 z] gJ := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      exact hgEq hy
    interval_cases j
    · exact hgEq hz
    · rw [iteratedDeriv_one, iteratedDeriv_one, hev0.deriv_eq]
    · rw [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one]
      have hev1 : deriv gw =ᶠ[𝓝 z] deriv gJ := by
        filter_upwards [hUo.mem_nhds hz] with y hy
        exact Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (hUo.mem_nhds hy) fun _ hw' => hgEq hw')
      exact hev1.deriv_eq
  obtain ⟨hCdJ, hB0J, hB1J, hB2J, hHJ⟩ :=
    trace_c2nu_open_interval_of_closedPatchJets hr' hrr' hα J hJ
  refine ⟨(hCdJ.congr hgEq).mono hSub, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
      fun z₁ hz₁ z₂ hz₂ => ?_⟩
  · rw [hIterEq 0 (by decide) (hSub hz)]; exact hB0J z (hSub hz)
  · rw [hIterEq 1 (by decide) (hSub hz)]; exact hB1J z (hSub hz)
  · rw [hIterEq 2 (by decide) (hSub hz)]; exact hB2J z (hSub hz)
  · rw [hIterEq 2 (by decide) (hSub hz₁), hIterEq 2 (by decide) (hSub hz₂)]
    exact hHJ z₁ (hSub hz₁) z₂ (hSub hz₂)

/-- Flat boundary `C^{2,ν}` axial trace extraction for `w` itself when `w` is continuous on
`closure (halfSpace ∩ ball 0 r)`. -/
theorem trace_c2nu_of_holderData_closure
    {w : Cartesian → Cartesian} {r r' z₀ α ν Bw scale : ℝ}
    (hr' : 0 < r') (hrr' : r' < r) (hα : 0 < α)
    (hw : HolderData (halfSpace ∩ ball (0 : Cartesian) r) w 2 ν Bw)
    (hCont : ContinuousOn w (closure (halfSpace ∩ ball (0 : Cartesian) r))) :
    let g : ℝ → ℝ :=
      fun z => scale * (w (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
    ContDiffOn ℝ 2 g (Icc (z₀ - r' / α) (z₀ + r' / α)) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 0 g z| ≤ |scale| * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 1 g z| ≤ |scale| * α * Bw) ∧
      (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 2 g z| ≤ |scale| * α ^ 2 * Bw) ∧
      (∀ z₁ ∈ Icc (z₀ - r' / α) (z₀ + r' / α), ∀ z₂ ∈ Icc (z₀ - r' / α) (z₀ + r' / α),
        |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤
          |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν) :=
  trace_c2nu_of_holderData_continuous hr' hrr' hα hw
    (hCont.mono (closedHalfSpace_inter_ball_subset_closure r))

/-- Extract a continuous-up-to-boundary representative `w₀` of `w` together with its flat
boundary `C^{2,ν}` axial trace directly from `HolderData (halfSpace ∩ ball 0 r) w 2 ν Bw`. -/
theorem exists_trace_c2nu_of_holderData
    {w : Cartesian → Cartesian} {r r' z₀ α ν Bw scale : ℝ}
    (hr' : 0 < r') (hrr' : r' < r) (hα : 0 < α)
    (hw : HolderData (halfSpace ∩ ball (0 : Cartesian) r) w 2 ν Bw) :
    ∃ w₀ : Cartesian → Cartesian,
      ContinuousOn w₀ (closure (halfSpace ∩ ball (0 : Cartesian) r)) ∧
      EqOn w₀ w (halfSpace ∩ ball (0 : Cartesian) r) ∧
      let g : ℝ → ℝ :=
        fun z => scale * (w₀ (toHalfSpace (WithLp.toLp 2 ![0, α * (z - z₀)]) 0)).ofLp 2
      ContDiffOn ℝ 2 g (Icc (z₀ - r' / α) (z₀ + r' / α)) ∧
        (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 0 g z| ≤ |scale| * Bw) ∧
        (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 1 g z| ≤ |scale| * α * Bw) ∧
        (∀ z ∈ Icc (z₀ - r' / α) (z₀ + r' / α), |iteratedDeriv 2 g z| ≤ |scale| * α ^ 2 * Bw) ∧
        (∀ z₁ ∈ Icc (z₀ - r' / α) (z₀ + r' / α), ∀ z₂ ∈ Icc (z₀ - r' / α) (z₀ + r' / α),
          |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤
            |scale| * α ^ (2 + ν) * Bw * dist z₁ z₂ ^ ν) := by
  obtain ⟨J, hJ⟩ := hw
  refine ⟨J.value, closedPatchJets_value_continuousOn J, fun _ hx => J.value_eq hx, ?_⟩
  exact trace_c2nu_of_closedPatchJets hr' hrr' hα J hJ

end FlatBoundaryTrace

end

end DropFormation.Manuscript.S07.Lemma03HalfPlanePullback
