import DropFormation.Manuscript.S07.Lemma03PeriodicCylinder
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Prop01GraphVelocityAnalytic
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppC.Prop01Perturbation
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Periodic Stokes Mobility, Graph Velocity Analyticity, and Linearized Bridge

This file completes the periodic graph-velocity analysis for Lemma 7.3.
-/

noncomputable section

open scoped Topology
open Filter Set Metric ContinuousLinearMap MeasureTheory

namespace DropFormation.Manuscript.S07.Lemma03PeriodicMobility

open DropFormation
open DropFormation.Manuscript.S07
open DropFormation.Manuscript.S07.Lemma03CylinderSpaces
open DropFormation.Manuscript.S07.Lemma03PeriodicCylinder
open DropFormation.Manuscript.S07.Lemma03HolderProduct
open DropFormation.Manuscript.S07.Prop01AxialDerivative
open DropFormation.Manuscript.AppA
open DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
open DropFormation.Manuscript.AppC
open DropFormation.Manuscript.AppC.Prop01CylinderHolder
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01Perturbation

section PositivityAndRegularity

/-- Evaluation of a `HolderProfile L k α` at a point `z : AddCircle L` is continuous. -/
theorem continuous_eval_holderProfile {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (z : AddCircle L) :
    Continuous (fun f : HolderProfile L k α ↦ (f : AddCircle L → ℝ) z) := by
  let φ : HolderProfile L k α →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (f : AddCircle L → ℝ) z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun f ↦ by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
        subst hx
        rw [one_mul]
        change |(f : AddCircle L → ℝ) (x : AddCircle L)| ≤ ‖f‖
        simpa [circleJet, iteratedDeriv_zero, liftCircle, Real.norm_eq_abs] using
          abs_circleJet_le_norm f (Nat.zero_le k) x)
  exact φ.continuous

/-- Positivity `{h : LittleHolder L 3 ν | ∀ z, 0 < h z}` is open in `LittleHolder L 3 ν`. -/
theorem isOpen_pos_littleHolder {L ν : ℝ} [Fact (0 < L)] :
    IsOpen {h : LittleHolder L 3 ν | ∀ z : AddCircle L, 0 < (h : AddCircle L → ℝ) z} := by
  rw [Metric.isOpen_iff]
  intro h₀ hh₀
  have hCont : Continuous (fun z : AddCircle L ↦ (h₀ : AddCircle L → ℝ) z) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples L)).continuous_iff]
    exact h₀.1.property.1.continuous
  obtain ⟨z₀, hz₀⟩ := isCompact_univ.exists_isMinOn
    ⟨0, Set.mem_univ _⟩ hCont.continuousOn
  have hMinPos : 0 < (h₀ : AddCircle L → ℝ) z₀ := hh₀ z₀
  refine ⟨(h₀ : AddCircle L → ℝ) z₀, hMinPos, fun h hh z ↦ ?_⟩
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
  subst hx
  let d : HolderProfile L 3 ν := h.1 - h₀.1
  have hDiff : |(h : AddCircle L → ℝ) (x : AddCircle L) -
      (h₀ : AddCircle L → ℝ) (x : AddCircle L)| ≤ dist h h₀ := by
    have hJet := abs_circleJet_le_norm d (Nat.zero_le 3) x
    have hD : ‖d‖ = dist h h₀ := (Subtype.dist_eq h h₀).symm ▸ (dist_eq_norm h.1 h₀.1).symm
    have hSub : (d : AddCircle L → ℝ) (x : AddCircle L) =
        ((h : AddCircle L → ℝ) (x : AddCircle L) - (h₀ : AddCircle L → ℝ) (x : AddCircle L)) := rfl
    rw [hD] at hJet
    change |(d : AddCircle L → ℝ) (x : AddCircle L)| ≤ dist h h₀ at hJet
    rwa [hSub] at hJet
  have hLe : (h₀ : AddCircle L → ℝ) z₀ ≤ (h₀ : AddCircle L → ℝ) (x : AddCircle L) :=
    hz₀.2 (Set.mem_univ _)
  have hDist : dist h h₀ < (h₀ : AddCircle L → ℝ) z₀ := hh
  linarith [abs_sub_le_iff.mp hDiff]

/-- Every `h : LittleHolder L 3 ν` has `C^3` periodic lift `liftCircle L h`. -/
theorem contDiff_liftCircle_of_little3 {L ν : ℝ} (h : LittleHolder L 3 ν) :
    ContDiff ℝ 3 (liftCircle L (h : AddCircle L → ℝ)) :=
  h.1.property.1

/-- A periodic `ContDiff ℝ 2` function `w : AddCircle L → ℝ` with Lipschitz second derivative
lies in `closure (smoothHolderProfiles L 2 ν)`. -/
private lemma mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {w : AddCircle L → ℝ} (hw : ContDiff ℝ (2 : ℕ) (liftCircle L w))
    {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z₁ z₂ : ℝ, |iteratedDeriv 2 (liftCircle L w) z₁ -
      iteratedDeriv 2 (liftCircle L w) z₂| ≤ C * |z₁ - z₂|) :
    ∃ (B : ℝ) (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L w) 2)
      (hJ : Lemma05Statement.HolderBudget J ν B),
      holderProfileOfClosedPatchJets hν₀.le J hJ ∈ closure (smoothHolderProfiles L 2 ν) := by
  have hL : 0 < L := Fact.out
  let J : ClosedPatchJets (univ : Set ℝ) (liftCircle L w) 2 :=
    { isOpen := isOpen_univ
      contDiffOn := hw.contDiffOn
      jet := fun j ↦ iteratedFDeriv ℝ j (liftCircle L w)
      agree := fun j _ x _ ↦ congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j hj ↦ (hw.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  have hPerW : Function.Periodic (liftCircle L w) L := liftCircle_periodic w
  have hPerDeriv (j : ℕ) : Function.Periodic (iteratedFDeriv ℝ j (liftCircle L w)) L := by
    intro x
    have hShift : (fun y ↦ liftCircle L w (L + y)) = liftCircle L w :=
      funext fun y ↦ by rw [add_comm]; exact hPerW y
    have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) x
    rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
    exact hEq
  have hBd (j : ℕ) (hj : j ≤ 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ j (liftCircle L w) x‖ ≤ M := by
    have hCont := hw.continuous_iteratedFDeriv (by exact_mod_cast hj)
    obtain ⟨M, hM⟩ := ((hPerDeriv j).isBounded_of_continuous hL.ne' hCont).exists_norm_le
    refine ⟨max 0 M, le_max_left _ _, fun x ↦ (hM _ (mem_range_self x)).trans (le_max_right _ _)⟩
  choose M hM₀ hM using fun j : Fin 3 ↦ hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ 2 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ 2
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ 2) (x : ℝ) : ‖iteratedFDeriv ℝ j (liftCircle L w) x‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ x
  let H : ℝ := max C (2 * M' 2)
  have hH₀ : 0 ≤ H := le_max_of_le_left hC
  have hNormJet2 : ∀ x y : ℝ,
      ‖J.jet 2 x - J.jet 2 y‖ =
        |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| := by
    intro x y
    have hEval1 : (J.jet 2 x - J.jet 2 y) (fun _ ↦ 1) =
        iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y := by
      simp [J, iteratedDeriv]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m ↦ ?_
      have hmEq : m = fun i : Fin 2 ↦ m i • (1 : ℝ) := funext fun i ↦ by simp
      have hMul : (J.jet 2 x - J.jet 2 y) m =
          (∏ i : Fin 2, m i) * (iteratedDeriv 2 (liftCircle L w) x -
            iteratedDeriv 2 (liftCircle L w) y) := by
        conv_lhs => rw [hmEq]
        rw [(J.jet 2 x - J.jet 2 y).map_smul_univ, smul_eq_mul, hEval1]
      rw [hMul, Real.norm_eq_abs, abs_mul, Fin.prod_univ_two, abs_mul]
      simpa [Real.norm_eq_abs, Fin.prod_univ_two] using
        (by ring : |m 0| * |m 1| * |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| =
          |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| * (|m 0| * |m 1|)).le
    · have hOp := (J.jet 2 x - J.jet 2 y).le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))
      rw [hEval1] at hOp
      simpa [Real.norm_eq_abs] using hOp
  have hHolderTop : ∀ x y : ℝ, ‖J.jet 2 x - J.jet 2 y‖ ≤ H * dist x y ^ ν := by
    intro x y
    rw [hNormJet2, Real.dist_eq]
    by_cases h1 : |x - y| ≤ 1
    · by_cases h0 : |x - y| = 0
      · have hEq : x = y := sub_eq_zero.mp (abs_eq_zero.mp h0)
        subst hEq
        simp [Real.zero_rpow hν₀.ne']
      · have hPos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        have hPow : |x - y| ≤ |x - y| ^ ν := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos h1 hν₁.le
        calc
          |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
              ≤ C * |x - y| := hLip x y
          _ ≤ C * |x - y| ^ ν := mul_le_mul_of_nonneg_left hPow hC
          _ ≤ H * |x - y| ^ ν :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hPos.le ν)
    · have hGt : 1 < |x - y| := lt_of_not_ge h1
      have hPow : 1 ≤ |x - y| ^ ν := Real.one_le_rpow hGt.le hν₀.le
      have h2B : |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| ≤
          2 * M' 2 := by
        rw [← hNormJet2]
        calc
          ‖J.jet 2 x - J.jet 2 y‖ ≤ ‖J.jet 2 x‖ + ‖J.jet 2 y‖ := norm_sub_le _ _
          _ ≤ M' 2 + M' 2 := add_le_add (hM' 2 le_rfl x) (hM' 2 le_rfl y)
          _ = 2 * M' 2 := by ring
      calc
        |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
            ≤ 2 * M' 2 := h2B
        _ = (2 * M' 2) * 1 := by ring
        _ ≤ (2 * M' 2) * |x - y| ^ ν :=
              mul_le_mul_of_nonneg_left hPow (mul_nonneg zero_le_two (hM'₀ 2))
        _ ≤ H * |x - y| ^ ν :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) ν)
  let B : ℝ := (∑ j ∈ Finset.range 3, M' j) + H
  have hB₀ : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun j _ ↦ hM'₀ j) hH₀
  have hJ : Lemma05Statement.HolderBudget J ν B :=
    ⟨M', H, ⟨fun j _ ↦ hM'₀ j, hH₀, fun j hj x _ ↦ hM' j hj x,
      fun x _ y _ _ ↦ hHolderTop x y⟩, le_rfl⟩
  have hLittle : Lemma05Statement.LittleTop J ν := by
    intro ε hε
    have h1ν : 0 < 1 - ν := sub_pos.mpr hν₁
    let C₁ : ℝ := max 1 C
    have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := min 1 ((ε / (2 * C₁)) ^ ((1 - ν)⁻¹))
    have hδPos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨δ, hδPos, fun x _ y _ hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy
    rw [hNormJet2, Real.dist_eq]
    by_cases h0 : |x - y| = 0
    · have hEq : x = y := sub_eq_zero.mp (abs_eq_zero.mp h0)
      subst hEq
      simp [Real.zero_rpow hν₀.ne']
    · have hPos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hLeδ : |x - y| ≤ δ := hxy.le
      have hPow1 : |x - y| ^ (1 - ν) ≤ ((ε / (2 * C₁)) ^ ((1 - ν)⁻¹)) ^ (1 - ν) :=
        Real.rpow_le_rpow hPos.le (hLeδ.trans (min_le_right _ _)) h1ν.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1ν.ne', Real.rpow_one] at hPow1
      have hSplit : |x - y| = |x - y| ^ (1 - ν) * |x - y| ^ ν := by
        rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
      calc
        |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
            ≤ C * |x - y| := hLip x y
        _ ≤ C₁ * |x - y| := mul_le_mul_of_nonneg_right (le_max_right _ _) hPos.le
        _ = C₁ * (|x - y| ^ (1 - ν) * |x - y| ^ ν) := by rw [← hSplit]
        _ ≤ C₁ * ((ε / (2 * C₁)) * |x - y| ^ ν) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hPow1 (Real.rpow_nonneg hPos.le ν)) hC₁.le
        _ = (ε / 2) * |x - y| ^ ν := by
              have hC₁ne : C₁ ≠ 0 := hC₁.ne'
              field_simp [hC₁ne]
        _ ≤ ε * |x - y| ^ ν := by
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hPos.le ν)
  exact ⟨B, J, hJ, littleHolder_of_littleTop hν₀ hν₁ J hJ hLittle⟩

/-- Every `HolderProfile L 3 ν` lowers into `LittleHolder L 2 ν` when `0 < ν < 1`. -/
theorem mem_littleHolder2_of_holder3 {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (f : HolderProfile L 3 ν) :
    holderProfileLowerCLM (Fact.out : 0 < L) 2 hν₀.le hν₁.le f ∈
      closure (smoothHolderProfiles L 2 ν) := by
  let g : ℝ → ℝ := liftCircle L (f : AddCircle L → ℝ)
  have hfCD3 : ContDiff ℝ (3 : ℕ) g := f.property.1
  have hfCD2 : ContDiff ℝ (2 : ℕ) g := hfCD3.of_le (by norm_num)
  have hfCD2' : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedDeriv 2 g) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ hfCD3.differentiable_iteratedDeriv 2 (by norm_num) t, ?_⟩
    have hEq : deriv (iteratedDeriv 2 g) = iteratedDeriv 3 g := by
      ext t; rw [← iteratedDeriv_succ]
    rw [hEq]
    exact (contDiff_nat_iff_iteratedDeriv.mp hfCD3).1 3 le_rfl
  have hLip : ∀ z₁ z₂ : ℝ,
      |iteratedDeriv 2 g z₁ - iteratedDeriv 2 g z₂| ≤ ‖f‖ * |z₁ - z₂| := by
    intro z₁ z₂
    have hBound : ∀ t : ℝ, ‖deriv (iteratedDeriv 2 g) t‖ ≤ ‖f‖ := by
      intro t
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact abs_circleJet_le_norm f le_rfl t
    simpa [Real.dist_eq] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ hfCD2'.differentiable one_ne_zero t) (fun t _ ↦ hBound t)
        (mem_univ z₂) (mem_univ z₁)
  obtain ⟨_, J, hJ, hMem⟩ :=
    mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2 hν₀ hν₁ hfCD2 (norm_nonneg f) hLip
  have hEq : holderProfileOfClosedPatchJets hν₀.le J hJ =
      holderProfileLowerCLM (Fact.out : 0 < L) 2 hν₀.le hν₁.le f := Subtype.ext rfl
  rwa [← hEq]

end PositivityAndRegularity

section WallTraceAndKinematic

private def spatialJetCompLeft {k : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) :
    SpatialJet Cartesian F k →L[ℝ] SpatialJet Cartesian G k :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ T.compContinuousMultilinearMap M
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖T‖
    (fun M ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ by
      calc
        ‖T (M v)‖ ≤ ‖T‖ * ‖M v‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖M‖ * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_left (M.le_opNorm v) (norm_nonneg T)
        _ = (‖T‖ * ‖M‖) * ∏ i, ‖v i‖ := by ring)

private def tubePostCompCLM (L : ℝ) (k : ℕ) (ν : ℝ) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) :
    TubeJetTuple L k ν F →L[ℝ] TubeJetTuple L k ν G :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun j ↦ cylCompLeftCLM (spatialJetCompLeft T) (w.1 j),
        fun j x hx ↦ by
          have hD := w.2.1 j x hx
          let S : SpatialJet Cartesian F j.val →L[ℝ] SpatialJet Cartesian G j.val :=
            spatialJetCompLeft T
          let S1 : SpatialJet Cartesian F j.succ.val →L[ℝ] SpatialJet Cartesian G j.succ.val :=
            spatialJetCompLeft T
          have h1 := S.hasFDerivAt.comp x hD
          have hEqFn : (cylCompLeftCLM S (w.1 j.castSucc)).toCartesian =
              S ∘ (w.1 j.castSucc).toCartesian := by
            ext y m
            by_cases hy : y ∈ cylinderClosure
            · simp [CylinderHolder.toCartesian_apply_mem _ hy, cylCompLeftCLM_apply, S,
                spatialJetCompLeft]
            · simp [CylinderHolder.toCartesian_apply_notMem _ hy]
          change HasFDerivAt (cylCompLeftCLM S (w.1 j.castSucc)).toCartesian _ x
          rw [hEqFn]
          refine h1.congr_fderiv ?_
          ext dx m
          simp [ContinuousLinearMap.comp_apply, continuousMultilinearCurryLeftEquiv_apply,
            cylCompLeftCLM_apply, S, spatialJetCompLeft,
            CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)],
        fun j x ↦ by simp [w.2.2 j x]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    (2 * ‖T‖)
    (fun w ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      let S : SpatialJet Cartesian F j.val →L[ℝ] SpatialJet Cartesian G j.val :=
        spatialJetCompLeft T
      have hS : ‖S‖ ≤ ‖T‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun M ↦
          ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ by
            calc
              ‖T (M v)‖ ≤ ‖T‖ * ‖M v‖ := T.le_opNorm _
              _ ≤ ‖T‖ * (‖M‖ * ∏ i, ‖v i‖) :=
                mul_le_mul_of_nonneg_left (M.le_opNorm v) (norm_nonneg T)
              _ = (‖T‖ * ‖M‖) * ∏ i, ‖v i‖ := by ring
      have h1 : ‖cylCompLeftCLM (σ := ν) S (w.1 j)‖ ≤ ‖cylCompLeftCLM (σ := ν) S‖ * ‖w.1 j‖ :=
        (cylCompLeftCLM (σ := ν) S).le_opNorm (w.1 j)
      have h2 : ‖cylCompLeftCLM (σ := ν) S‖ ≤ 2 * ‖S‖ := norm_cylCompLeftCLM_le (σ := ν) S
      have h3 : ‖w.1 j‖ ≤ ‖w‖ := norm_le_pi_norm w.1 j
      exact h1.trans ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS zero_le_two) (norm_nonneg _))))

private def tubeDirDerivCLM (L : ℝ) (k : ℕ) (ν : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Cartesian) :
    TubeJetTuple L (k + 1) ν F →L[ℝ] TubeJetTuple L k ν F :=
  (tubePostCompCLM L k ν (ContinuousLinearMap.apply ℝ F v)).comp (tubeDerivCLM L k ν F)

private theorem tubeVal_tubeDirDerivCLM {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Cartesian)
    (u : TubeJetTuple L (k + 1) ν F) (x : ↥cylinderClosure) :
    tubeVal (tubeDirDerivCLM L k ν v u) x = tubeFDerivCLM L k ν F u x v := by
  have h1 : tubeVal (tubeDirDerivCLM L k ν v u) x =
      (ContinuousLinearMap.apply ℝ F v) (tubeVal ((tubeDerivCLM L k ν F) u) x) := by
    change (cylCompLeftCLM (spatialJetCompLeft (ContinuousLinearMap.apply ℝ F v))
      (((tubeDerivCLM L k ν F) u).1 ⟨0, Nat.zero_lt_succ k⟩) x) Fin.elim0 = _
    rw [cylCompLeftCLM_apply]
    rfl
  rw [h1]
  exact tubeDerivCLM_val u x v

/-- Periodic wall evaluation of a scalar `TubeJetTuple L k ν ℝ`. -/
private def circleWallFun {L : ℝ} [Fact (0 < L)] {k : ℕ} {ν : ℝ}
    (u : TubeJetTuple L k ν ℝ) (q : AddCircle L) : ℝ :=
  Quotient.liftOn q
    (fun z ↦ tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩)
    fun z₁ z₂ h ↦ by
      obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp h
      have hShift : ∀ (m : ℤ) (z : ℝ),
          tubeVal u ⟨cylWallPt 1 (z + m • L), cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ =
            tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z; simp
        | succ m ih =>
          intro z
          have hS : cylWallPt 1 (z + ((m : ℤ) + 1) • L) =
              cylWallPt 1 (z + (m : ℤ) • L) + axialShift L := by
            ext i; fin_cases i <;> simp [cylWallPt, axialShift, zsmul_eq_mul]; ring
          have hMem := cylWallPt_mem_cylinderClosure (z := z + (m : ℤ) • L) zero_le_one le_rfl
          have hMem' := (mem_cylinderClosure_add_axialShift_iff L _).mpr hMem
          have hPer := u.2.2 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩
          change (u.1 ⟨0, Nat.zero_lt_succ k⟩) ⟨cylWallPt 1 (z + (m : ℤ) • L) + axialShift L, hMem'⟩ =
            (u.1 ⟨0, Nat.zero_lt_succ k⟩) ⟨cylWallPt 1 (z + (m : ℤ) • L), hMem⟩ at hPer
          have hEq : tubeVal u ⟨cylWallPt 1 (z + ((m : ℤ) + 1) • L),
              cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ =
              tubeVal u ⟨cylWallPt 1 (z + (m : ℤ) • L), hMem⟩ := by
            change u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, _⟩ Fin.elim0 =
              u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩ Fin.elim0
            have hSub : (⟨cylWallPt 1 (z + ((m : ℤ) + 1) • L),
                cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ : ↥cylinderClosure) =
                ⟨cylWallPt 1 (z + (m : ℤ) • L) + axialShift L, hMem'⟩ :=
              Subtype.ext hS
            rw [hSub]
            exact congrArg (fun M ↦ M Fin.elim0) hPer
          exact hEq.trans (ih z)
        | pred m ih =>
          intro z
          have hS : cylWallPt 1 (z + (-((m : ℤ) + 1)) • L) + axialShift L =
              cylWallPt 1 (z + (-(m : ℤ)) • L) := by
            ext i; fin_cases i <;> simp [cylWallPt, axialShift, zsmul_eq_mul]; ring
          have hMem := cylWallPt_mem_cylinderClosure (z := z + (-((m : ℤ) + 1)) • L) zero_le_one le_rfl
          have hMem' := (mem_cylinderClosure_add_axialShift_iff L _).mpr hMem
          have hPer := u.2.2 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩
          change (u.1 ⟨0, Nat.zero_lt_succ k⟩)
              ⟨cylWallPt 1 (z + (-((m : ℤ) + 1)) • L) + axialShift L, hMem'⟩ =
            (u.1 ⟨0, Nat.zero_lt_succ k⟩) ⟨cylWallPt 1 (z + (-((m : ℤ) + 1)) • L), hMem⟩ at hPer
          have hEq : tubeVal u ⟨cylWallPt 1 (z + (-((m : ℤ) + 1)) • L), hMem⟩ =
              tubeVal u ⟨cylWallPt 1 (z + (-(m : ℤ)) • L),
                cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
            change u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩ Fin.elim0 =
              u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, _⟩ Fin.elim0
            have hSub : (⟨cylWallPt 1 (z + (-(m : ℤ)) • L),
                cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ : ↥cylinderClosure) =
                ⟨cylWallPt 1 (z + (-((m : ℤ) + 1)) • L) + axialShift L, hMem'⟩ :=
              Subtype.ext hS.symm
            rw [hSub]
            exact (congrArg (fun M ↦ M Fin.elim0) hPer).symm
          have hSubIdx : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by ring
          rw [hSubIdx, hEq]
          exact ih z
      have hEq : z₂ = z₁ + n • L := by
        have : -z₁ + z₂ = (n : ℝ) * L := by simpa [zsmul_eq_mul] using hn.symm
        rw [zsmul_eq_mul]
        linarith
      rw [hEq, hShift n z₁]

private theorem liftCircle_circleWallFun {L : ℝ} [Fact (0 < L)] {k : ℕ} {ν : ℝ}
    (u : TubeJetTuple L k ν ℝ) (z : ℝ) :
    liftCircle L (circleWallFun u) z =
      tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := rfl

/-- Axial boundary derivative along `r = 1, θ = 0` for any `TubeJetTuple L (k + 1) ν ℝ`. -/
private theorem circleWallFun_hasDerivAt {L : ℝ} [Fact (0 < L)] {k : ℕ} (hk : k = 0 ∨ k = 1) {ν : ℝ}
    (u : TubeJetTuple L (k + 1) ν ℝ) (z : ℝ) :
    HasDerivAt (liftCircle L (circleWallFun u))
      (liftCircle L (circleWallFun (tubeDirDerivCLM L k ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) u)) z)
      z := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  let ev0 : SpatialJet Cartesian ℝ 0 →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).toContinuousLinearEquiv
  let U : Cartesian → ℝ := fun y ↦ ev0 ((u.1 j0.castSucc).toCartesian y)
  let curryL : SpatialJet Cartesian ℝ j0.succ.val →L[ℝ] Cartesian →L[ℝ] SpatialJet Cartesian ℝ 0 :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin j0.succ.val ↦ Cartesian) ℝ).toContinuousLinearEquiv
  let A : Cartesian → Cartesian →L[ℝ] ℝ :=
    fun y ↦ ev0.comp (curryL ((u.1 j0.succ).toCartesian y))
  have hDiff : ∀ y ∈ cylinderTube, HasFDerivAt U (A y) y := fun y hy ↦
    ev0.hasFDerivAt.comp y (u.2.1 j0 y hy)
  have hUCont : ContinuousOn U cylinderClosure := by
    have hC0 : ContinuousOn (u.1 j0.castSucc).toCartesian cylinderClosure :=
      (u.1 j0.castSucc).continuousOn_toCartesian
    exact ev0.continuous.comp_continuousOn hC0
  have hACont : ContinuousOn A cylinderClosure := by
    have hC1 : ContinuousOn (u.1 j0.succ).toCartesian cylinderClosure :=
      (u.1 j0.succ).continuousOn_toCartesian
    have hLinCont : Continuous (fun M : SpatialJet Cartesian ℝ j0.succ.val ↦ ev0.comp (curryL M)) :=
      (ContinuousLinearMap.compL ℝ Cartesian (SpatialJet Cartesian ℝ 0) ℝ ev0).continuous.comp
        curryL.continuous
    exact hLinCont.comp_continuousOn hC1
  let g : ℝ → ℝ := fun t ↦ A (cylWallPt 1 t) e₂
  have hcWallCont : Continuous (fun p : ℝ × ℝ ↦ cylWallPt p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1, 0, p.2])
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
  have hgCont : Continuous g := by
    have hMap : Continuous (fun t : ℝ ↦ cylWallPt 1 t) :=
      hcWallCont.comp (continuous_const.prodMk continuous_id)
    have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt 1 t)) :=
      hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure zero_le_one le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp hAC
  have hcWallAx : ∀ r t : ℝ, HasDerivAt (fun s : ℝ ↦ cylWallPt r s) e₂ t := fun r t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (![r, 0, s] : Fin 3 → ℝ)) (![0, 0, 1] : Fin 3 → ℝ) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const t r
      · simpa using hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_id t
    let Llp : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    have hToLp : cylWallPt r = fun s ↦ Llp ![r, 0, s] := rfl
    have hEqE2 : Llp ![0, 0, 1] = e₂ := by
      ext i; fin_cases i <;> simp [e₂, Llp]
    rw [hToLp, ← hEqE2]
    exact Llp.hasFDerivAt.comp_hasDerivAt t h1
  have hFund (z₁ : ℝ) : U (cylWallPt 1 z₁) - U (cylWallPt 1 0) = ∫ t in (0 : ℝ)..z₁, g t := by
    have hSub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
        U (cylWallPt r z₁) - U (cylWallPt r 0) = ∫ t in (0 : ℝ)..z₁, A (cylWallPt r t) e₂ := by
      have hDer : ∀ t ∈ uIcc (0 : ℝ) z₁,
          HasDerivAt (fun s : ℝ ↦ U (cylWallPt r s)) (A (cylWallPt r t) e₂) t := fun t _ ↦ by
        exact (hDiff _ (cylWallPt_mem_cylinderTube hr0.le hr1)).comp_hasDerivAt t (hcWallAx r t)
      have hInt : IntervalIntegrable (fun t ↦ A (cylWallPt r t) e₂) volume 0 z₁ := by
        have hMap : Continuous (fun t : ℝ ↦ cylWallPt r t) :=
          hcWallCont.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt r t)) :=
          hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure hr0.le hr1.le
        exact ((ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp hAC).intervalIntegrable 0 z₁
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt).symm
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) := isCompact_Icc.prod isCompact_uIcc
    have hAC2 : ContinuousOn (fun p : ℝ × ℝ ↦ A (cylWallPt p.1 p.2) e₂)
        (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) := by
      have hC0 : ContinuousOn (fun p : ℝ × ℝ ↦ A (cylWallPt p.1 p.2))
          (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) :=
        hACont.comp hcWallCont.continuousOn fun p hp ↦ cylWallPt_mem_cylinderClosure hp.1.1 hp.1.2
      exact (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp_continuousOn hC0
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hAC2
    have hLimL : Tendsto (fun r : ℝ ↦ U (cylWallPt r z₁) - U (cylWallPt r 0))
        (𝓝[<] 1) (𝓝 (U (cylWallPt 1 z₁) - U (cylWallPt 1 0))) := by
      have hU_cont (z0 : ℝ) : ContinuousWithinAt (fun r : ℝ ↦ U (cylWallPt r z0)) (Icc 0 1) 1 := by
        have h1 : ContinuousWithinAt U cylinderClosure (cylWallPt 1 z0) :=
          hUCont.continuousWithinAt (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
        have h2 : ContinuousWithinAt (fun r : ℝ ↦ cylWallPt r z0) (Icc 0 1) 1 :=
          (hcWallCont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
        exact ContinuousWithinAt.comp (g := U) (f := fun r ↦ cylWallPt r z0) h1 h2
          fun r hr ↦ cylWallPt_mem_cylinderClosure hr.1 hr.2
      have hNhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
      exact ((hU_cont z₁).mono_left (nhdsWithin_le_iff.mpr hNhds)).sub
        ((hU_cont 0).mono_left (nhdsWithin_le_iff.mpr hNhds))
    have hLimR : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..z₁, A (cylWallPt r t) e₂)
        (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..z₁, g t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun r t ↦ A (cylWallPt r t) e₂) (f := g) (a := 0) (b := z₁) (l := 𝓝[<] 1)
        (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hMap : Continuous (fun t : ℝ ↦ cylWallPt r t) :=
          hcWallCont.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt r t)) :=
          hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure hr.1.le hr.2.le
        exact ((ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp hAC).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine ae_of_all _ fun t ht ↦ hB (r, t) ⟨⟨hr.1.le, hr.2.le⟩, uIoc_subset_uIcc ht⟩
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun t _ ↦ ?_
        have h1 : ContinuousWithinAt A cylinderClosure (cylWallPt 1 t) :=
          hACont.continuousWithinAt (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
        have h2 : ContinuousWithinAt (fun r : ℝ ↦ cylWallPt r t) (Icc 0 1) 1 :=
          (hcWallCont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
        have hA_cont : ContinuousWithinAt (fun r : ℝ ↦ A (cylWallPt r t) e₂) (Icc 0 1) 1 :=
          (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.continuousAt.comp_continuousWithinAt
            (ContinuousWithinAt.comp (g := A) (f := fun r ↦ cylWallPt r t) h1 h2
              fun r hr ↦ cylWallPt_mem_cylinderClosure hr.1 hr.2)
        have hNhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
        exact hA_cont.mono_left (nhdsWithin_le_iff.mpr hNhds)
    exact tendsto_nhds_unique
      (hLimL.congr' (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hSub r hr.1 hr.2))
      hLimR
  have hDeriv := (intervalIntegral.integral_hasDerivAt_right
    (hgCont.intervalIntegrable 0 z) (hgCont.stronglyMeasurableAtFilter _ _) hgCont.continuousAt).add_const
    (U (cylWallPt 1 0))
  have hG_eq : g z = liftCircle L (circleWallFun (tubeDirDerivCLM L k ν e₂ u)) z := by
    rw [liftCircle_circleWallFun, tubeVal_tubeDirDerivCLM, tubeFDerivCLM_apply]
    have hMemW := cylWallPt_mem_cylinderClosure (z := z) zero_le_one le_rfl
    rcases hk with rfl | rfl <;>
    · dsimp [g, A, curryL, ev0, j0]
      rw [CylinderHolder.toCartesian_apply_mem (u.1 _) hMemW]
      congr 1
      funext i
      fin_cases i
      rfl
  rw [← hG_eq]
  refine hDeriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  have hU_eq : U (cylWallPt 1 t) = liftCircle L (circleWallFun u) t := by
    rw [liftCircle_circleWallFun, tubeVal]
    have hMemT := cylWallPt_mem_cylinderClosure (z := t) zero_le_one le_rfl
    rcases hk with rfl | rfl <;>
    · dsimp [U, ev0, j0]
      rw [CylinderHolder.toCartesian_apply_mem (u.1 _) hMemT]
      change (u.1 0 ⟨cylWallPt 1 t, hMemT⟩) 0 = (u.1 0 ⟨cylWallPt 1 t, hMemT⟩) Fin.elim0
      congr 1
      funext i
      exact Fin.elim0 i
  have htEq : U (cylWallPt 1 t) = (∫ s in (0 : ℝ)..t, g s) + U (cylWallPt 1 0) := by
    linarith [hFund t]
  exact hU_eq.symm.trans htEq

private theorem holderEDist_zero_le_of_real_bounds {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (_hα₀ : 0 ≤ α) {f : AddCircle L → ℝ} {M : ℕ → ℝ} {H : ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H)
    (hjet : ∀ j ≤ k, ∀ z : ℝ, |circleJet L j f z| ≤ M j)
    (hinc : ∀ z₁ z₂ : ℝ, |circleJet L k f z₁ - circleJet L k f z₂| ≤ H * |z₁ - z₂| ^ α) :
    holderEDist L k α f 0 ≤ ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), M j) + H) := by
  refine holderEDist_zero_le_of_bounds hM hH hjet fun x y ↦ ?_
  let n : ℤ := round (L⁻¹ * (x - y))
  let y' : ℝ := y + (n : ℝ) * L
  have hDist : dist (x : AddCircle L) (y : AddCircle L) = |x - y'| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    rw [show x - y - ↑(round (L⁻¹ * (x - y))) * L = x - y' by dsimp only [n, y']; ring]
  have hPer : circleJet L k f y' = circleJet L k f y := by
    have hEq : (fun t : ℝ ↦ liftCircle L f (t + (n : ℝ) * L)) = liftCircle L f := by
      ext t
      change f ((t + (n : ℝ) * L : ℝ) : AddCircle L) = f (t : AddCircle L)
      congr 1
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
    change iteratedDeriv k (liftCircle L f) (y + (n : ℝ) * L) = iteratedDeriv k (liftCircle L f) y
    have hC : iteratedDeriv k (fun t : ℝ ↦ liftCircle L f (t + (n : ℝ) * L)) y =
        iteratedDeriv k (liftCircle L f) (y + (n : ℝ) * L) :=
      congrFun (iteratedDeriv_comp_add_const k (liftCircle L f) ((n : ℝ) * L)) y
    rw [← hC, hEq]
  rw [← hPer, hDist]
  exact hinc x y'

private theorem abs_tubeVal_le_norm {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeJetTuple L k ν ℝ) (x : ↥cylinderClosure) :
    |tubeVal u x| ≤ ‖u‖ := by
  change |u.1 ⟨0, Nat.zero_lt_succ k⟩ x Fin.elim0| ≤ ‖u‖
  have hOp := (u.1 ⟨0, Nat.zero_lt_succ k⟩ x).le_opNorm Fin.elim0
  rw [Fin.prod_univ_zero, mul_one, Real.norm_eq_abs] at hOp
  exact hOp.trans (((u.1 ⟨0, Nat.zero_lt_succ k⟩).norm_apply_le x).trans
    (norm_le_pi_norm u.1 ⟨0, Nat.zero_lt_succ k⟩))

private theorem abs_tubeVal_sub_le_holder {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeJetTuple L k ν ℝ) (x₁ x₂ : ↥cylinderClosure) :
    |tubeVal u x₁ - tubeVal u x₂| ≤ ‖u‖ * dist x₁.1 x₂.1 ^ ν := by
  change |(u.1 ⟨0, Nat.zero_lt_succ k⟩ x₁ - u.1 ⟨0, Nat.zero_lt_succ k⟩ x₂) Fin.elim0| ≤ _
  have hOp := (u.1 ⟨0, Nat.zero_lt_succ k⟩ x₁ - u.1 ⟨0, Nat.zero_lt_succ k⟩ x₂).le_opNorm Fin.elim0
  rw [Fin.prod_univ_zero, mul_one, Real.norm_eq_abs] at hOp
  have hSub := (u.1 ⟨0, Nat.zero_lt_succ k⟩).norm_sub_le_holder x₁ x₂
  have hPi : ‖u.1 ⟨0, Nat.zero_lt_succ k⟩‖ ≤ ‖u‖ := norm_le_pi_norm u.1 ⟨0, Nat.zero_lt_succ k⟩
  exact hOp.trans (hSub.trans (mul_le_mul_of_nonneg_right hPi (by positivity)))

private theorem wallScalarTrace2_mem_and_bound {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (u : TubeJetTuple L 2 ν ℝ) :
    let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let D1 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 1 ν ℝ := tubeDirDerivCLM L 1 ν e₂
    let D2 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 0 ν ℝ := (tubeDirDerivCLM L 0 ν e₂).comp D1
    (ContDiff ℝ (2 : ℕ) (liftCircle L (circleWallFun u)) ∧
      holderEDist L 2 ν (circleWallFun u) 0 ≠ ⊤) ∧
      holderEDist L 2 ν (circleWallFun u) 0 ≤ ENNReal.ofReal (‖u‖ + ‖D1 u‖ + 2 * ‖D2 u‖) := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let D1 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 1 ν ℝ := tubeDirDerivCLM L 1 ν e₂
  let D2 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 0 ν ℝ := (tubeDirDerivCLM L 0 ν e₂).comp D1
  have hD1 : ∀ z, HasDerivAt (liftCircle L (circleWallFun u))
      (liftCircle L (circleWallFun (D1 u)) z) z :=
    circleWallFun_hasDerivAt (Or.inr rfl) u
  have hD2 : ∀ z, HasDerivAt (liftCircle L (circleWallFun (D1 u)))
      (liftCircle L (circleWallFun (D2 u)) z) z :=
    circleWallFun_hasDerivAt (Or.inl rfl) (D1 u)
  have hCont2 : Continuous (liftCircle L (circleWallFun (D2 u))) := by
    have hMap : Continuous (fun z : ℝ ↦ cylWallPt 1 z) := by
      change Continuous (fun z : ℝ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, z])
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const;
          exact continuous_const; exact continuous_id])
    have hC := ((D2 u).1 ⟨0, Nat.zero_lt_succ 0⟩).continuousOn_toCartesian.comp_continuous
      hMap fun z ↦ cylWallPt_mem_cylinderClosure zero_le_one le_rfl
    have hEv := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Cartesian) ℝ
      Fin.elim0).continuous.comp hC
    refine hEv.congr fun z ↦ ?_
    change ((D2 u).1 ⟨0, Nat.zero_lt_succ 0⟩).toCartesian (cylWallPt 1 z) Fin.elim0 =
      tubeVal (D2 u) ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
    rw [CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
    rfl
  have hCD1 : ContDiff ℝ (1 : WithTop ℕ∞) (liftCircle L (circleWallFun (D1 u))) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hD2 z).differentiableAt, ?_⟩
    have hEq : deriv (liftCircle L (circleWallFun (D1 u))) =
        liftCircle L (circleWallFun (D2 u)) := funext fun z ↦ (hD2 z).deriv
    rwa [hEq]
  have hCD2 : ContDiff ℝ (2 : ℕ) (liftCircle L (circleWallFun u)) := by
    have hSucc : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (liftCircle L (circleWallFun u)) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun z ↦ (hD1 z).differentiableAt, by simp, ?_⟩
      have hEq : deriv (liftCircle L (circleWallFun u)) =
          liftCircle L (circleWallFun (D1 u)) := funext fun z ↦ (hD1 z).deriv
      rwa [hEq]
    exact hSucc.of_le (by norm_num)
  have hIter1 : iteratedDeriv 1 (liftCircle L (circleWallFun u)) =
      liftCircle L (circleWallFun (D1 u)) := by
    ext z; rw [iteratedDeriv_one, (hD1 z).deriv]
  have hIter2 : iteratedDeriv 2 (liftCircle L (circleWallFun u)) =
      liftCircle L (circleWallFun (D2 u)) := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (liftCircle L (circleWallFun u)) =
        liftCircle L (circleWallFun (D1 u)) from funext fun t ↦ (hD1 t).deriv,
      (hD2 z).deriv]
  let M : ℕ → ℝ := fun j ↦ match j with | 0 => ‖u‖ | 1 => ‖D1 u‖ | _ => ‖D2 u‖
  have hM : ∀ j ≤ 2, 0 ≤ M j := fun j _ ↦ by
    rcases j with _ | _ | _ <;> exact norm_nonneg _
  have hJet : ∀ j ≤ 2, ∀ z : ℝ, |circleJet L j (circleWallFun u) z| ≤ M j := by
    intro j hj z
    rcases j with _ | _ | k'
    · simp only [circleJet, iteratedDeriv_zero, liftCircle_circleWallFun, M]
      exact abs_tubeVal_le_norm u _
    · simp only [circleJet, hIter1, liftCircle_circleWallFun, M]
      exact abs_tubeVal_le_norm (D1 u) _
    · have hk0 : k' = 0 := by omega
      subst hk0
      simp only [circleJet, hIter2, liftCircle_circleWallFun, M]
      exact abs_tubeVal_le_norm (D2 u) _
  have hInc : ∀ z₁ z₂ : ℝ,
      |circleJet L 2 (circleWallFun u) z₁ - circleJet L 2 (circleWallFun u) z₂| ≤
        ‖D2 u‖ * |z₁ - z₂| ^ ν := by
    intro z₁ z₂
    simp only [circleJet, hIter2, liftCircle_circleWallFun]
    have hDist : dist (cylWallPt 1 z₁) (cylWallPt 1 z₂) = |z₁ - z₂| := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [cylWallPt, sq_abs]
    simpa [hDist] using abs_tubeVal_sub_le_holder (D2 u)
      ⟨cylWallPt 1 z₁, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
      ⟨cylWallPt 1 z₂, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
  have hED := holderEDist_zero_le_of_real_bounds hν₀ hM (norm_nonneg _) hJet hInc
  have hSum : (∑ j ∈ Finset.range 3, M j) + ‖D2 u‖ = ‖u‖ + ‖D1 u‖ + 2 * ‖D2 u‖ := by
    simp [Finset.sum_range_succ, M]; ring
  rw [hSum] at hED
  exact ⟨⟨hCD2, (lt_of_le_of_lt hED ENNReal.ofReal_lt_top).ne⟩, hED⟩

/-- Continuous linear order-2 wall trace at `r = 1, θ = 0` for scalar `TubeJetTuple L 2 ν ℝ`. -/
def wallScalarTrace2CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) :
    TubeJetTuple L 2 ν ℝ →L[ℝ] HolderProfile L 2 ν :=
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let D1 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 1 ν ℝ := tubeDirDerivCLM L 1 ν e₂
  let D2 : TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 0 ν ℝ := (tubeDirDerivCLM L 0 ν e₂).comp D1
  let K : ℝ := 1 + ‖D1‖ + 2 * ‖D2‖
  have hK : 0 ≤ K := by positivity
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨circleWallFun u, (wallScalarTrace2_mem_and_bound hν₀ u).1⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (funext fun q ↦ Quotient.inductionOn q fun z ↦ by
        change liftCircle L (circleWallFun (u₁ + u₂)) z =
          liftCircle L (circleWallFun u₁) z + liftCircle L (circleWallFun u₂) z
        simp only [liftCircle_circleWallFun, tubeVal]
        rfl)
      map_smul' := fun r u ↦ Subtype.ext (funext fun q ↦ Quotient.inductionOn q fun z ↦ by
        change liftCircle L (circleWallFun (r • u)) z = r * liftCircle L (circleWallFun u) z
        simp only [liftCircle_circleWallFun, tubeVal]
        rfl) }
    K
    (fun u ↦ by
      have hED := (wallScalarTrace2_mem_and_bound hν₀ u).2
      let fu : HolderProfile L 2 ν := ⟨circleWallFun u, (wallScalarTrace2_mem_and_bound hν₀ u).1⟩
      have hNormLe : ‖fu‖ ≤ ‖u‖ + ‖D1 u‖ + 2 * ‖D2 u‖ := by
        change (holderEDist L 2 ν (circleWallFun u) 0).toReal ≤ _
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hED
      calc
        ‖fu‖ ≤ ‖u‖ + ‖D1 u‖ + 2 * ‖D2 u‖ := hNormLe
        _ ≤ 1 * ‖u‖ + ‖D1‖ * ‖u‖ + 2 * (‖D2‖ * ‖u‖) :=
          add_le_add (add_le_add (by linarith) (D1.le_opNorm u))
            (mul_le_mul_of_nonneg_left (D2.le_opNorm u) zero_le_two)
        _ = K * ‖u‖ := by dsimp [K]; ring)

/-- Radial velocity trace on the wall (`r = 1, θ = 0`) in `HolderProfile L 2 ν`. -/
def wallRadialTrace2CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) :
    TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν :=
  (wallScalarTrace2CLM L hν₀).comp
    ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (0 : Fin 3))).comp (Submodule.subtypeL _))

/-- Axial velocity trace on the wall (`r = 1, θ = 0`) in `HolderProfile L 2 ν`. -/
def wallAxialTrace2CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) :
    TubeVel L 2 ν →L[ℝ] HolderProfile L 2 ν :=
  (wallScalarTrace2CLM L hν₀).comp
    ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (2 : Fin 3))).comp (Submodule.subtypeL _))

theorem liftCircle_wallRadialTrace2CLM {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (u : TubeVel L 2 ν) (z : ℝ) :
    liftCircle L (wallRadialTrace2CLM L hν₀ u : AddCircle L → ℝ) z =
      (tubeVal u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).ofLp 0 := by
  change liftCircle L (circleWallFun ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (0 : Fin 3))) u.1)) z = _
  rw [liftCircle_circleWallFun]
  rfl

theorem liftCircle_wallAxialTrace2CLM {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (u : TubeVel L 2 ν) (z : ℝ) :
    liftCircle L (wallAxialTrace2CLM L hν₀ u : AddCircle L → ℝ) z =
      (tubeVal u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).ofLp 2 := by
  change liftCircle L (circleWallFun ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (2 : Fin 3))) u.1)) z = _
  rw [liftCircle_circleWallFun]
  rfl

/-- Projection `x ↦ x.u.1` on `StokesPullDom L ν` into `TubeJetTuple L 2 ν Cartesian`. -/
def stokesPullDomUTupleCLM (L : ℝ) (ν : ℝ) :
    StokesPullDom L ν →L[ℝ] TubeJetTuple L 2 ν Cartesian :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.u.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      change ‖x.u‖ ≤ ‖(x.u, x.p, x.ell)‖
      exact le_max_left ‖x.u‖ ‖(x.p, x.ell)‖)

/-- Projection `x ↦ (wallRadialTrace2CLM L hν₀ x.u)` on `StokesPullDom L ν`. -/
def wallRadialDomCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) :
    StokesPullDom L ν →L[ℝ] HolderProfile L 2 ν :=
  (wallScalarTrace2CLM L hν₀).comp
    ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (0 : Fin 3))).comp (stokesPullDomUTupleCLM L ν))

/-- Projection `x ↦ (wallAxialTrace2CLM L hν₀ x.u)` on `StokesPullDom L ν`. -/
def wallAxialDomCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) :
    StokesPullDom L ν →L[ℝ] HolderProfile L 2 ν :=
  (wallScalarTrace2CLM L hν₀).comp
    ((tubePostCompCLM L 2 ν (EuclideanSpace.proj (2 : Fin 3))).comp (stokesPullDomUTupleCLM L ν))

/-- `C^{2,ν}` kinematic wall velocity profile `u_r - h' u_z` associated to `(h, x)`. -/
def velProfile {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : HolderProfile L 3 ν) (x : StokesPullDom L ν) : HolderProfile L 2 ν :=
  wallRadialTrace2CLM L hν₀ x.u -
    holderProfileMul hν₀ hν₁ (holderProfileDerivCLM L 2 ν h) (wallAxialTrace2CLM L hν₀ x.u)

theorem analyticAt_velProfile {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {h : P → HolderProfile L 3 ν} {x : P → StokesPullDom L ν} {p₀ : P}
    (hh : AnalyticAt ℝ h p₀) (hx : AnalyticAt ℝ x p₀) :
    AnalyticAt ℝ (fun p ↦ velProfile hν₀ hν₁ (h p) (x p)) p₀ := by
  let L₁ : P → HolderProfile L 2 ν := fun p ↦ wallRadialDomCLM L hν₀ (x p)
  let L₂ : P → HolderProfile L 2 ν := fun p ↦ holderProfileDerivCLM L 2 ν (h p)
  let L₃ : P → HolderProfile L 2 ν := fun p ↦ wallAxialDomCLM L hν₀ (x p)
  have h1 : AnalyticAt ℝ L₁ p₀ :=
    ((wallRadialDomCLM L hν₀).analyticAt (x p₀)).comp hx
  have h2 : AnalyticAt ℝ L₂ p₀ :=
    ((holderProfileDerivCLM L 2 ν).analyticAt (h p₀)).comp hh
  have h3 : AnalyticAt ℝ L₃ p₀ :=
    ((wallAxialDomCLM L hν₀).analyticAt (x p₀)).comp hx
  have hMul : AnalyticAt ℝ (fun p ↦ (holderProfileMul hν₀ hν₁ (L₂ p)) (L₃ p)) p₀ :=
    ((holderProfileMul hν₀ hν₁).analyticAt_bilinear _).comp (h2.prod h3)
  exact AnalyticAt.sub h1 hMul

end WallTraceAndKinematic

section StokesPullEquivalence

open scoped InnerProductSpace

/-- Extracting `ContDiffOn ℝ 2` on `liftedTube h` and `ContDiffOn ℝ 1` on `liftedClosedTube h`
from `HasClosedTubeHolder L h 2 ν u`. -/
theorem contDiffOn_vel_of_hasClosedTubeHolder {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z)
    {ν : ℝ} {u : Velocity L} (hu : Lemma02Statement.HasClosedTubeHolder L h 2 ν u) :
    ContDiffOn ℝ 2 (liftField L u) (liftedTube h) ∧
      ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h) := by
  obtain ⟨J, hEq, _, _, _⟩ := hu
  have hcCont : Continuous h :=
    (QuotientAddGroup.isQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples L)).continuous_iff.mpr
      hh.continuous
  have hInt : ContDiffOn ℝ 2 (liftField L u) (liftedTube h) := J.contDiffOn
  have hCl := Lemma02HolderBridge.contDiffOn_one_of_closedPatchJets hcCont
    (hh.of_le (by norm_num)) hp (by omega) J hEq
  exact ⟨hInt, hCl⟩

/-- Extracting `ContDiffOn ℝ 1` on `liftedTube h` and `ContinuousOn` on `liftedClosedTube h`
from `HasClosedTubeHolder L h 1 ν p`. -/
theorem contDiffOn_pres_of_hasClosedTubeHolder {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z)
    {ν : ℝ} {p : Pressure L} (hpH : Lemma02Statement.HasClosedTubeHolder L h 1 ν p) :
    ContDiffOn ℝ 1 (liftField L p) (liftedTube h) ∧
      ContinuousOn (liftField L p) (liftedClosedTube h) := by
  obtain ⟨J, hEq, _, _, _⟩ := hpH
  have hcCont : Continuous h :=
    (QuotientAddGroup.isQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples L)).continuous_iff.mpr
      hh.continuous
  have hInt : ContDiffOn ℝ 1 (liftField L p) (liftedTube h) := J.contDiffOn
  have hCl := (Lemma02HolderBridge.contDiffOn_one_of_closedPatchJets hcCont
    (hh.of_le (by norm_num)) hp le_rfl J hEq).continuousOn
  exact ⟨hInt, hCl⟩

/-- Conjugation of `strain` and `stress` by a linear isometry equivalence `T : Cartesian ≃ₗᵢ[ℝ] Cartesian`. -/
private theorem stress_conj_linearIsometryEquiv (η q : ℝ)
    (T : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
    stress η q (T.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        T.symm.toLinearIsometry.toContinuousLinearMap) (T n) =
      T (stress η q A n) := by
  let TL : Cartesian →L[ℝ] Cartesian := T.toLinearIsometry.toContinuousLinearMap
  let Tinv : Cartesian →L[ℝ] Cartesian := T.symm.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousLinearMap.adjoint (TL ∘L A ∘L Tinv) =
      TL ∘L ContinuousLinearMap.adjoint A ∘L Tinv := by
    apply ContinuousLinearMap.ext fun v ↦ ?_
    apply ext_inner_right ℝ fun w ↦ ?_
    have hTv : T (T.symm v) = v := T.apply_symm_apply v
    have hTw : T (T.symm w) = w := T.apply_symm_apply w
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, T (A (T.symm w))⟫_ℝ = ⟪T ((ContinuousLinearMap.adjoint A) (T.symm v)), w⟫_ℝ
    conv_lhs => rw [← hTv, T.inner_map_map]
    conv_rhs => rw [← hTw, T.inner_map_map]
    exact (ContinuousLinearMap.adjoint_inner_left A (T.symm w) (T.symm v)).symm
  rw [stress, stress, strain, strain]
  have hTinv : Tinv (T n) = n := T.symm_apply_apply n
  change -q • T n + (2 * η) • ((1 / 2 : ℝ) • ((TL ∘L A ∘L Tinv) (T n) +
      (ContinuousLinearMap.adjoint (TL ∘L A ∘L Tinv)) (T n))) =
    T (-q • n + (2 * η) • ((1 / 2 : ℝ) • (A n + (ContinuousLinearMap.adjoint A) n)))
  rw [hAdj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hTinv]
  change -q • T n + (2 * η) • ((1 / 2 : ℝ) • (T (A n) + T ((ContinuousLinearMap.adjoint A) n))) =
    T (-q • n + (2 * η) • ((1 / 2 : ℝ) • (A n + (ContinuousLinearMap.adjoint A) n)))
  rw [map_add, map_smul, map_smul, map_smul, map_add]

private def rotateIsometry (θ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toFun := rotateCartesian θ
  map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  invFun := rotateCartesian (-θ)
  left_inv := fun x ↦ by
    ext i; fin_cases i
    · simp only [rotateCartesian, Real.cos_neg, Real.sin_neg]
      calc
        Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) -
            -Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [rotateCartesian, Real.cos_neg, Real.sin_neg]
      calc
        -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
            Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp [rotateCartesian]
  right_inv := fun x ↦ by
    ext i; fin_cases i
    · simp only [rotateCartesian, Real.cos_neg, Real.sin_neg]
      calc
        Real.cos θ * (Real.cos θ * x 0 - -Real.sin θ * x 1) -
            Real.sin θ * (-Real.sin θ * x 0 + Real.cos θ * x 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [rotateCartesian, Real.cos_neg, Real.sin_neg]
      calc
        Real.sin θ * (Real.cos θ * x 0 - -Real.sin θ * x 1) +
            Real.cos θ * (-Real.sin θ * x 0 + Real.cos θ * x 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp [rotateCartesian]
  norm_map' := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotateCartesian]
    change (Real.cos θ * x.ofLp 0 - Real.sin θ * x.ofLp 1) ^ 2 +
        (Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2 + x.ofLp 2 ^ 2 =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private def reflectCartesian (x : Cartesian) : Cartesian := !₂[x.ofLp 0, -x.ofLp 1, x.ofLp 2]

private def reflectIsometry : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toFun := reflectCartesian
  map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp [reflectCartesian]; try ring)
  map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [reflectCartesian]
  invFun := reflectCartesian
  left_inv := fun x ↦ by ext i; fin_cases i <;> simp [reflectCartesian]
  right_inv := fun x ↦ by ext i; fin_cases i <;> simp [reflectCartesian]
  norm_map' := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflectCartesian]

private theorem mem_liftedClosedTube_rotateCartesian {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z : AddCircle L, 0 < h z) (θ : ℝ) {x : Cartesian} :
    x ∈ liftedClosedTube h → rotateCartesian θ x ∈ liftedClosedTube h := by
  intro hx
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp] at hx ⊢
  have hDef : tubeDefiningFunction h (rotateCartesian θ x) = tubeDefiningFunction h x := by
    change (Real.cos θ * x.ofLp 0 - Real.sin θ * x.ofLp 1) ^ 2 +
        (Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2 -
        liftCircle L h (x.ofLp 2) ^ 2 =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - liftCircle L h (x.ofLp 2) ^ 2
    have hSq : (Real.cos θ * x.ofLp 0 - Real.sin θ * x.ofLp 1) ^ 2 +
        (Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
    rw [hSq, Real.cos_sq_add_sin_sq, one_mul]
  exact le_trans (le_of_eq hDef) hx

private theorem mem_liftedClosedTube_reflectCartesian {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z : AddCircle L, 0 < h z) {x : Cartesian} :
    x ∈ liftedClosedTube h → reflectCartesian x ∈ liftedClosedTube h := by
  intro hx
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp] at hx ⊢
  have hDef : tubeDefiningFunction h (reflectCartesian x) = tubeDefiningFunction h x := by
    change x.ofLp 0 ^ 2 + (-x.ofLp 1) ^ 2 - liftCircle L h (x.ofLp 2) ^ 2 =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - liftCircle L h (x.ofLp 2) ^ 2
    ring
  exact le_trans (le_of_eq hDef) hx

private theorem fderivWithin_liftedClosedTube_conj {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z : AddCircle L, 0 < h z) (hd : Differentiable ℝ (liftCircle L h))
    {u : Velocity L} (hu : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h))
    (T : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hTmem : ∀ y ∈ liftedClosedTube h, T y ∈ liftedClosedTube h)
    (hTeq : ∀ y ∈ liftedClosedTube h, liftField L u (T y) = T (liftField L u y))
    {m : Cartesian} (hm : m ∈ liftedClosedTube h) :
    fderivWithin ℝ (liftField L u) (liftedClosedTube h) (T m) =
      T.toLinearIsometry.toContinuousLinearMap ∘L
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) m ∘L
        T.symm.toLinearIsometry.toContinuousLinearMap := by
  have hm' : T m ∈ liftedClosedTube h := hTmem m hm
  have hDiff_m : HasFDerivWithinAt (liftField L u)
      (fderivWithin ℝ (liftField L u) (liftedClosedTube h) m) (liftedClosedTube h) m :=
    (hu.differentiableOn one_ne_zero m hm).hasFDerivWithinAt
  have hDiff_Tm : HasFDerivWithinAt (liftField L u)
      (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (T m)) (liftedClosedTube h) (T m) :=
    (hu.differentiableOn one_ne_zero (T m) hm').hasFDerivWithinAt
  have hLHS : HasFDerivWithinAt (fun y ↦ liftField L u (T y))
      ((fderivWithin ℝ (liftField L u) (liftedClosedTube h) (T m)).comp
        T.toLinearIsometry.toContinuousLinearMap)
      (liftedClosedTube h) m :=
    hDiff_Tm.comp m T.toLinearIsometry.toContinuousLinearMap.hasFDerivWithinAt hTmem
  have hRHS : HasFDerivWithinAt (fun y ↦ liftField L u (T y))
      (T.toLinearIsometry.toContinuousLinearMap.comp
        (fderivWithin ℝ (liftField L u) (liftedClosedTube h) m))
      (liftedClosedTube h) m :=
    (T.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt m hDiff_m).congr
      (fun y hy ↦ hTeq y hy) (hTeq m hm)
  have hEqComp := (uniqueDiffOn_liftedClosedTube hc hp hd m hm).eq hLHS hRHS
  apply ContinuousLinearMap.ext fun v ↦ ?_
  have hV := congrArg (fun M : Cartesian →L[ℝ] Cartesian ↦ M (T.symm v)) hEqComp
  simpa [ContinuousLinearMap.comp_apply] using hV

/-- Pushing `stokesPullOpOfCoeff` at exact coefficients `c` of `h` yields an augmented Stokes solution. -/
theorem stokesPullOpOfCoeff_eq_augmentedStokes {L : ℝ} [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z)
    (c : PullCoeff L ν)
    (hc1 : ∀ z : ℝ, liftCircle L (c.1 : AddCircle L → ℝ) z = (liftCircle L h z)⁻¹)
    (hc21 : ∀ z : ℝ, liftCircle L (c.2.1 : AddCircle L → ℝ) z =
      -(deriv (liftCircle L h) z / liftCircle L h z))
    (hc221 : ∀ z : ℝ, liftCircle L (c.2.2.1 : AddCircle L → ℝ) z =
      (normalFactor (liftCircle L h) z)⁻¹)
    (hc2221 : ∀ z : ℝ, liftCircle L (c.2.2.2.1 : AddCircle L → ℝ) z = deriv (liftCircle L h) z)
    (hc2222 : ∀ z : ℝ, liftCircle L (c.2.2.2.2 : AddCircle L → ℝ) z = liftCircle L h z ^ 2)
    (x : StokesPullDom L ν) :
    let res := stokesPullOpOfCoeff L η hν₀ hν₁ c x
    Lemma02Statement.IsAugmentedStokesSolution η h
      (pushPeriodicField L h hh hp res.mom.1)
      (pushPeriodicField L h hh hp res.div.1)
      (wallFieldOfProfile L res.wall)
      res.ax
      (pushPeriodicField L h hh hp x.u.1)
      (pushPeriodicField L h hh hp x.p.1)
      x.ell := by
  intro res
  let u := pushPeriodicField L h hh hp x.u.1
  let p := pushPeriodicField L h hh hp x.p.1
  let f := pushPeriodicField L h hh hp res.mom.1
  let d := pushPeriodicField L h hh hp res.div.1
  let b := wallFieldOfProfile L res.wall
  have hClosedU : Lemma02Statement.HasClosedTubeHolder L h 2 ν u :=
    ((hasClosedTubeHolder_pushPeriodicField hh hp (by omega) hν₀.le hν₁.le).choose_spec.2 x.u.1).1
  have hClosedP : Lemma02Statement.HasClosedTubeHolder L h 1 ν p :=
    ((hasClosedTubeHolder_pushPeriodicField hh hp (by omega) hν₀.le hν₁.le).choose_spec.2 x.p.1).1
  obtain ⟨hVelInt, hVelCl⟩ := contDiffOn_vel_of_hasClosedTubeHolder hh hp hClosedU
  obtain ⟨hPresInt, hPresCl⟩ := contDiffOn_pres_of_hasClosedTubeHolder hh hp hClosedP
  have hVelEqv := velocityO2EquivariantOn_pushPeriodicField hh hp x.u
  have hPresInv := scalarO2InvariantOn_pushPeriodicField hh hp x.p
  have hcCont : Continuous h :=
    (QuotientAddGroup.isQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples L)).continuous_iff.mpr
      hh.continuous
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hh1d : Differentiable ℝ (liftCircle L h) := hh1.differentiable one_ne_zero
  let φ := graphMap h hh.continuous hp
  have hJ_eq : ∀ z : Cartesian,
      radialDifferential (liftCircle L (c.1 : AddCircle L → ℝ) (z.ofLp 2))
        (liftCircle L (c.2.1 : AddCircle L → ℝ) (z.ofLp 2)) z =
      inverseDifferential 1 (liftCircle L h) z := fun z ↦ by
    simp only [inverseDifferential, hc1, hc21, one_div]
  refine ⟨hVelInt, hVelCl, hPresInt, hPresCl, hVelEqv, hPresInv, ?_, ?_, ?_, ?_⟩
  · -- 1. Momentum equation
    classical
    intro z hz
    let y : Cartesian := φ.symm z
    have hz_eq : φ y = z := φ.apply_symm_apply z
    have hy : y ∈ cylinderTube := by
      rw [← hz_eq] at hz
      exact (graphMap_mem_liftedTube_iff hh.continuous hp y).mp hz
    have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hy
    have hzCl : z ∈ liftedClosedTube h := by
      rw [← hz_eq]
      exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp y).mpr hyCl
    have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcCont
    have hLiftF : liftField L f z = tubeVal res.mom.1 ⟨y, hyCl⟩ := by
      rw [liftField_pushPeriodicField hh hp res.mom.1 hzCl]
    have hMom := stokesPullOpOfCoeff_mom_tubeVal L η hν₀ hν₁ c x hy
    let J : Cartesian → Cartesian →L[ℝ] Cartesian := fun w ↦
      radialDifferential (liftCircle L (c.1 : AddCircle L → ℝ) (w 2))
        (liftCircle L (c.2.1 : AddCircle L → ℝ) (w 2)) w
    let Gfn : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun w ↦
      if hw : w ∈ cylinderClosure then
        (tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨w, hw⟩).comp (J w)
      else 0
    have hG_ev : Gfn =ᶠ[𝓝 y] fun w ↦ fderiv ℝ (liftField L u) (φ w) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with w hw
      have hwCl : w ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hw
      have hφw : φ w ∈ liftedTube h := (graphMap_mem_liftedTube_iff hh.continuous hp w).mpr hw
      have hFd := fderivWithin_liftField_pushPeriodicField hh hp x.u.1 hw
      rw [fderivWithin_of_isOpen hOpenU hφw] at hFd
      dsimp only [Gfn]
      simp only [hwCl, ↓reduceDIte]
      change (tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨w, hwCl⟩).comp
          (radialDifferential (liftCircle L (c.1 : AddCircle L → ℝ) (w.ofLp 2))
            (liftCircle L (c.2.1 : AddCircle L → ℝ) (w.ofLp 2)) w) = _
      rw [hJ_eq w]
      exact hFd.symm
    have hφ_diff : HasFDerivAt φ (differential 1 (liftCircle L h) y) y :=
      hasFDerivAt_graphChart one_pos hh.continuous (fun w ↦ hp (w : AddCircle L))
        (hh1d (y.ofLp 2))
    have hU_cdAt : ContDiffAt ℝ 2 (liftField L u) z :=
      hVelInt.contDiffAt (hOpenU.mem_nhds hz)
    have hFU_diff : HasFDerivAt (fderiv ℝ (liftField L u))
        (fderiv ℝ (fderiv ℝ (liftField L u)) z) z := by
      have hCont1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ (liftField L u)) z := by
        simpa using hU_cdAt.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
      exact (hCont1.differentiableAt one_ne_zero).hasFDerivAt
    have hComp_diff : HasFDerivAt (fun w ↦ fderiv ℝ (liftField L u) (φ w))
        ((fderiv ℝ (fderiv ℝ (liftField L u)) z).comp (differential 1 (liftCircle L h) y)) y := by
      rw [← hz_eq] at hFU_diff
      simpa [Function.comp_def, hz_eq] using hFU_diff.comp y hφ_diff
    have hG_fderiv : fderiv ℝ Gfn y =
        (fderiv ℝ (fderiv ℝ (liftField L u)) z).comp (differential 1 (liftCircle L h) y) :=
      (hComp_diff.congr_of_eventuallyEq hG_ev).fderiv
    have hLapEq : InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) z =
        ∑ i : Fin 3, ((fderiv ℝ Gfn y) ((J y) (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1) := by
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
        (liftField L u) hOpenU.uniqueDiffOn hz (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hz, iteratedFDeriv_two_apply]
      have hB : EuclideanSpace.basisFun (Fin 3) ℝ i = EuclideanSpace.single i (1 : ℝ) :=
        EuclideanSpace.basisFun_apply (Fin 3) ℝ i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB, hG_fderiv,
        ContinuousLinearMap.comp_apply]
      dsimp only [J]
      rw [hJ_eq y]
      have hInv := congrArg (fun L : Cartesian →L[ℝ] Cartesian ↦ L (EuclideanSpace.single i 1))
        (differential_comp_inverse (R := (1 : ℝ)) one_ne_zero
          (h := liftCircle L h) (x := y) (hp ((y.ofLp 2 : ℝ) : AddCircle L)).ne')
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hInv
      rw [hInv]
    have hGradEq : gradientWithin (liftField L p) (liftedTube h) z =
        !₂[(tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 0 1)),
           (tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 1 1)),
           (tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 2 1))] := by
      ext k
      have hDual : (gradientWithin (liftField L p) (liftedTube h) z).ofLp k =
          ⟪gradientWithin (liftField L p) (liftedTube h) z, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hDual]
      unfold gradientWithin
      rw [InnerProductSpace.toDual_symm_apply]
      have hFp := fderivWithin_liftField_pushPeriodicField hh hp x.p.1 hy
      rw [← hz_eq]
      change fderivWithin ℝ (liftField L p) (liftedTube h) (φ y) (EuclideanSpace.single k 1) = _
      rw [hFp, ContinuousLinearMap.comp_apply]
      dsimp only [J]
      rw [hJ_eq y]
      fin_cases k <;> rfl
    rw [hLiftF]
    have hMom' := hMom
    dsimp only at hMom'
    change tubeVal res.mom.1 ⟨y, hyCl⟩ =
        (-η) • ∑ i : Fin 3, ((fderiv ℝ Gfn y) ((J y) (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1) +
        !₂[(tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 0 1)),
           (tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 1 1)),
           (tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨y, hyCl⟩) (J y (EuclideanSpace.single 2 1))] -
        x.ell • EuclideanSpace.single 2 1 at hMom'
    rw [← hLapEq, ← hGradEq] at hMom'
    rw [hMom', sub_add_cancel]
  · -- 2. Divergence equation
    intro z hz
    let y : Cartesian := φ.symm z
    have hz_eq : φ y = z := φ.apply_symm_apply z
    have hy : y ∈ cylinderTube := by
      rw [← hz_eq] at hz
      exact (graphMap_mem_liftedTube_iff hh.continuous hp y).mp hz
    have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hy
    have hzCl : z ∈ liftedClosedTube h := by
      rw [← hz_eq]
      exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp y).mpr hyCl
    have hLiftD : liftField L d z = tubeVal res.div.1 ⟨y, hyCl⟩ := by
      rw [liftField_pushPeriodicField hh hp res.div.1 hzCl]
    have hDiv := stokesPullOpOfCoeff_div_tubeVal L η hν₀ hν₁ c x ⟨y, hyCl⟩
    rw [hJ_eq y] at hDiv
    rw [hLiftD, hDiv, ← hz_eq]
    rw [← fderivWithin_liftField_pushPeriodicField hh hp x.u.1 hy]
  · -- 3. Traction boundary condition
    intro x₀ hx₀
    let z : ℝ := x₀.ofLp 2
    let xr : Transverse := (periodicProjection L x₀).1
    have hNormXr : ‖xr‖ = liftCircle L h z := by
      rw [liftedSurface, Set.mem_preimage, surface_eq_radiusGraph hcCont hp] at hx₀
      exact hx₀
    obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian xr z
    let m₀ : Cartesian := meridianPoint (liftCircle L h z) z
    have hm₀_eq_cyl : m₀ = φ (cylWallPt 1 z) := by
      ext i
      fin_cases i <;> simp [m₀, meridianPoint, φ, graphMap, graphChart, radialMap, cylWallPt]
    have hm₀_rot : rotateCartesian θ m₀ = x₀ := by
      change rotateCartesian θ (meridianPoint (liftCircle L h z) z) = x₀
      rw [← hNormXr, hθ]
      ext i; fin_cases i <;> rfl
    have hm₀Cl : m₀ ∈ liftedClosedTube h := by
      rw [hm₀_eq_cyl]
      exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp (cylWallPt 1 z)).mpr
        (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
    have hx₀Cl : x₀ ∈ liftedClosedTube h := by
      rw [← hm₀_rot]
      exact mem_liftedClosedTube_rotateCartesian hcCont hp θ hm₀Cl
    -- Reflect invariance at the meridian `m₀`:
    let yWall : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
    let M₀ : Cartesian →L[ℝ] Cartesian := fderivWithin ℝ (liftField L u) (liftedClosedTube h) m₀
    let q₀ : ℝ := liftField L p m₀
    let n₀ : Cartesian := outwardNormal h (periodicProjection L m₀).1 z
    have hRef_m₀ : reflectCartesian m₀ = m₀ := by
      ext i; fin_cases i <;> simp [reflectCartesian, m₀, meridianPoint]
    have hRef_n₀ : reflectCartesian n₀ = n₀ := by
      ext i; fin_cases i <;> simp [reflectCartesian, n₀, outwardNormal, m₀, meridianPoint, periodicProjection]
    have hM₀_conj : reflectIsometry.toLinearIsometry.toContinuousLinearMap ∘L M₀ ∘L
        reflectIsometry.symm.toLinearIsometry.toContinuousLinearMap = M₀ := by
      have hConj := fderivWithin_liftedClosedTube_conj hcCont hp hh1d hVelCl reflectIsometry
        (fun y hy ↦ mem_liftedClosedTube_reflectCartesian hcCont hp hy)
        (fun y hy ↦ by
          have hyTube : periodicProjection L y ∈ closure (tube h) := hy
          have hRefEq := (hVelEqv (periodicProjection L y) hyTube).2
          have hP : periodicProjection L (reflectCartesian y) =
              (!₂[(periodicProjection L y).1.ofLp 0, -(periodicProjection L y).1.ofLp 1],
               (periodicProjection L y).2) := rfl
          change liftField L u (reflectCartesian y) = reflectCartesian (liftField L u y)
          simpa [u, liftField, periodicProjection, reflectCartesian] using hRefEq)
        hm₀Cl
      rw [show reflectIsometry m₀ = m₀ from hRef_m₀] at hConj
      exact hConj.symm
    have hS₀_ref : reflectCartesian (stress η q₀ M₀ n₀) = stress η q₀ M₀ n₀ := by
      have hSc := stress_conj_linearIsometryEquiv η q₀ reflectIsometry M₀ n₀
      change stress η q₀ (reflectIsometry.toLinearIsometry.toContinuousLinearMap ∘L M₀ ∘L
          reflectIsometry.symm.toLinearIsometry.toContinuousLinearMap) (reflectCartesian n₀) =
        reflectCartesian (stress η q₀ M₀ n₀) at hSc
      rw [hRef_n₀, hM₀_conj] at hSc
      exact hSc.symm
    have hS₀_comp1 : (stress η q₀ M₀ n₀).ofLp 1 = 0 := by
      have h1 := congrArg (fun v : Cartesian ↦ v.ofLp 1) hS₀_ref
      change -(stress η q₀ M₀ n₀).ofLp 1 = (stress η q₀ M₀ n₀).ofLp 1 at h1
      linarith
    have hM₀_formula : M₀ =
        tubeFDerivCLM L 1 ν Cartesian x.u.1 yWall ∘SL
          radialDifferential (liftCircle L (c.1 : AddCircle L → ℝ) z)
            (liftCircle L (c.2.1 : AddCircle L → ℝ) z) (cylWallPt 1 z) := by
      dsimp only [M₀]
      rw [hm₀_eq_cyl, hasFDerivWithinAt_liftField_pushPeriodicField_closure
        (L := L) (k := 1) le_rfl hν₀.le hν₁.le hh hp x.u.1
        (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
      congr 1
      exact (hJ_eq (cylWallPt 1 z)).symm
    have hQ₀_formula : q₀ = tubeVal x.p.1 yWall := by
      dsimp only [q₀]
      rw [liftField_pushPeriodicField hh hp x.p.1 hm₀Cl]
      have hSub : (⟨φ.symm m₀, (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp m₀).mpr hm₀Cl⟩ :
          ↥cylinderClosure) = yWall := by
        apply Subtype.ext
        dsimp only
        rw [hm₀_eq_cyl, φ.symm_apply_apply]
      rw [hSub]
    have hWallEval := stokesPullOpOfCoeff_wall_eval L η hν₀ hν₁ c x z
    have hN₀_eq : n₀ =
        (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
          (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z * liftCircle L (c.2.2.2.1 : AddCircle L → ℝ) z) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      have hm₀_pos : 0 < liftCircle L h z := hp (z : AddCircle L)
      ext i; fin_cases i
      · simp [n₀, outwardNormal, m₀, meridianPoint, periodicProjection, hc221, normalFactor,
          div_eq_mul_inv, hm₀_pos.ne']
      · simp [n₀, outwardNormal, m₀, meridianPoint, periodicProjection]
      · simp [n₀, outwardNormal, m₀, meridianPoint, periodicProjection, hc221, hc2221,
          normalFactor, div_eq_mul_inv, neg_mul, mul_comm]
    have hS₀_eval : stress η q₀ M₀ n₀ = liftField L b m₀ := by
      have hLin : stress η q₀ M₀ n₀ =
          (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z) •
            (stress η q₀ M₀ (EuclideanSpace.single 0 1)) -
          (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z * liftCircle L (c.2.2.2.1 : AddCircle L → ℝ) z) •
            (stress η q₀ M₀ (EuclideanSpace.single 2 1)) := by
        rw [hN₀_eq, map_sub, map_smul, map_smul]
      have hB_m₀ : liftField L b m₀ =
          !₂[liftCircle L (res.wall.1 : AddCircle L → ℝ) z, 0,
            liftCircle L (res.wall.2 : AddCircle L → ℝ) z] := by
        have hPb := wallFieldOfProfile_wallPullback L h hp res.wall 0 z
        have hPeq : wallParam (liftCircle L h) 0 z = m₀ := by
          ext i; fin_cases i <;> simp [wallParam, m₀, meridianPoint]
        change Lemma02Statement.wallPullback L h b (0, z) = _ at hPb
        change liftField L b (wallParam (liftCircle L h) 0 z) = _ at hPb
        rw [hPeq] at hPb
        simpa using hPb
      rw [hB_m₀]
      ext i; fin_cases i
      · have h0 : ((stress η q₀ M₀) n₀).ofLp 0 =
            liftCircle L (res.wall.1 : AddCircle L → ℝ) z := by
          refine (congrArg (fun v : Cartesian ↦ v.ofLp 0) hLin).trans ?_
          rw [hM₀_formula, hQ₀_formula]
          change liftCircle L (c.2.2.1 : AddCircle L → ℝ) z *
              ((stress η (tubeVal x.p.1 yWall) _) (EuclideanSpace.single 0 1)).ofLp 0 -
              (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z *
                liftCircle L (c.2.2.2.1 : AddCircle L → ℝ) z) *
              ((stress η (tubeVal x.p.1 yWall) _) (EuclideanSpace.single 2 1)).ofLp 0 =
            liftCircle L (res.wall.1 : AddCircle L → ℝ) z
          rw [hWallEval.1]
        exact h0
      · exact hS₀_comp1
      · have h2 : ((stress η q₀ M₀) n₀).ofLp 2 =
            liftCircle L (res.wall.2 : AddCircle L → ℝ) z := by
          refine (congrArg (fun v : Cartesian ↦ v.ofLp 2) hLin).trans ?_
          rw [hM₀_formula, hQ₀_formula]
          change liftCircle L (c.2.2.1 : AddCircle L → ℝ) z *
              ((stress η (tubeVal x.p.1 yWall) _) (EuclideanSpace.single 0 1)).ofLp 2 -
              (liftCircle L (c.2.2.1 : AddCircle L → ℝ) z *
                liftCircle L (c.2.2.2.1 : AddCircle L → ℝ) z) *
              ((stress η (tubeVal x.p.1 yWall) _) (EuclideanSpace.single 2 1)).ofLp 2 =
            liftCircle L (res.wall.2 : AddCircle L → ℝ) z
          rw [hWallEval.2]
        exact h2
    -- Rotate from `m₀` to `x₀ = rotateCartesian θ m₀`:
    have hP_rot : ∀ y : Cartesian, periodicProjection L (rotateCartesian θ y) =
        (rotateTransverse θ (periodicProjection L y).1, (periodicProjection L y).2) :=
      fun _ ↦ rfl
    have hM_rot : fderivWithin ℝ (liftField L u) (liftedClosedTube h) x₀ =
        (rotateIsometry θ).toLinearIsometry.toContinuousLinearMap ∘L M₀ ∘L
          (rotateIsometry θ).symm.toLinearIsometry.toContinuousLinearMap := by
      rw [← hm₀_rot]
      exact fderivWithin_liftedClosedTube_conj hcCont hp hh1d hVelCl (rotateIsometry θ)
        (fun y hy ↦ mem_liftedClosedTube_rotateCartesian hcCont hp θ hy)
        (fun y hy ↦ by
          have hEq := (hVelEqv (periodicProjection L y) hy).1 θ
          change liftField L u (rotateCartesian θ y) = rotateCartesian θ (liftField L u y)
          simpa [u, liftField, hP_rot] using hEq)
        hm₀Cl
    have hQ_rot : liftField L p x₀ = q₀ := by
      rw [← hm₀_rot]
      have hEq := (hPresInv (periodicProjection L m₀) hm₀Cl).1 θ
      change liftField L p (rotateCartesian θ m₀) = liftField L p m₀
      simpa [p, liftField, hP_rot] using hEq
    have hN_rot : outwardNormal h (periodicProjection L x₀).1 z = rotateCartesian θ n₀ := by
      have hx_rot : (periodicProjection L x₀).1 = rotateTransverse θ (periodicProjection L m₀).1 := by
        rw [← hm₀_rot]; rfl
      rw [hx_rot]
      ext i; fin_cases i
      · simp [outwardNormal, rotateTransverse, rotateCartesian, n₀, m₀, meridianPoint,
          periodicProjection]
        ring
      · simp [outwardNormal, rotateTransverse, rotateCartesian, n₀, m₀, meridianPoint,
          periodicProjection]
        ring
      · simp [outwardNormal, rotateCartesian, n₀]
    have hB_rot : liftField L b x₀ = rotateCartesian θ (liftField L b m₀) := by
      rw [← hm₀_rot]
      have hm₀Surf : periodicProjection L m₀ ∈ surface h := by
        rw [surface_eq_radiusGraph hcCont hp]
        change ‖(!₂[liftCircle L h z, 0] : Transverse)‖ = liftCircle L h z
        have hPosZ : 0 ≤ liftCircle L h z := (hp (z : AddCircle L)).le
        rw [← sq_eq_sq₀ (norm_nonneg _) hPosZ,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp
      have hEq := ((velocityO2EquivariantOn_wallFieldOfProfile L h res.wall)
        (periodicProjection L m₀) hm₀Surf).1 θ
      change liftField L b (rotateCartesian θ m₀) = rotateCartesian θ (liftField L b m₀)
      simpa [b, liftField, hP_rot] using hEq
    change (stress η (liftField L p x₀)
        (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x₀))
        (outwardNormal h (periodicProjection L x₀).1 z) = liftField L b x₀
    rw [hQ_rot, hM_rot, hN_rot, hB_rot]
    simpa [rotateIsometry] using (stress_conj_linearIsometryEquiv η q₀ (rotateIsometry θ) M₀ n₀).trans
      (congrArg (rotateCartesian θ) hS₀_eval)
  · -- 4. Axial integral
    have hCont2 : ContinuousOn (fun w : Cartesian ↦ (liftField L u w).ofLp 2) (liftedClosedTube h) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn hVelCl.continuousOn
    rw [Lemma02ClassicalWeak.integral_fundamentalTube_eq_cylMap hh1 hp hCont2]
    rw [stokesPullOpOfCoeff_ax_eq L η hν₀ hν₁ c x]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := by rcases Set.mem_uIcc.mp hs with h1 | h1 <;> linarith
    have hs1 : s ≤ 1 := by rcases Set.mem_uIcc.mp hs with h1 | h1 <;> linarith
    have hClamp : min 1 (max 0 s) = s := by rw [max_eq_right hs0, min_eq_right hs1]
    have hcCyl : !₂[min 1 (max 0 s) * Real.cos θ, min 1 (max 0 s) * Real.sin θ, z] ∈
        cylinderClosure := clampedCylPt_mem_cylinderClosure θ z s
    have hMap : φ !₂[min 1 (max 0 s) * Real.cos θ, min 1 (max 0 s) * Real.sin θ, z] =
        Lemma02ClassicalWeak.cylMap h θ z s := by
      ext i
      fin_cases i <;>
        (simp [φ, graphMap, graphChart, radialMap, Lemma02ClassicalWeak.cylMap,
          Lemma02PeriodicWallPolar.radialLift, wallParam, hClamp]; try ring)
    have hMemTube : Lemma02ClassicalWeak.cylMap h θ z s ∈ liftedClosedTube h := by
      rw [← hMap]
      exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp _).mpr hcCyl
    have hLiftU : liftField L u (Lemma02ClassicalWeak.cylMap h θ z s) =
        tubeVal x.u.1 ⟨!₂[min 1 (max 0 s) * Real.cos θ, min 1 (max 0 s) * Real.sin θ, z], hcCyl⟩ := by
      rw [liftField_pushPeriodicField hh hp x.u.1 hMemTube]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [← hMap, φ.symm_apply_apply]
    rw [hc2222 z, hLiftU]

private theorem eqOn_cylinderClosure_zero_of_eqOn_cylinderTube {F : Type*}
    [NormedAddCommGroup F] {f : Cartesian → F}
    (hCont : ContinuousOn f cylinderClosure) (hTube : Set.EqOn f 0 cylinderTube) :
    ∀ y ∈ cylinderClosure, f y = 0 := fun y hy ↦ by
  have hTend0 : Tendsto f (𝓝[cylinderTube] y) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hTube hz).symm)
  have hTendY : Tendsto f (𝓝[cylinderTube] y) (𝓝 (f y)) :=
    (hCont y hy).mono_left
      (nhdsWithin_mono y fun _ hz ↦ subset_cylinderClosure_of_mem_tube hz)
  have : (𝓝[cylinderTube] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  exact tendsto_nhds_unique hTendY hTend0

/-- A `TubeJetTuple` vanishing on `cylinderTube` is identically `0`. -/
theorem tubeJetTuple_eq_zero_of_tubeVal_eqOn {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : TubeJetTuple L k ν F)
    (hw : ∀ x : ↥cylinderClosure, x.1 ∈ cylinderTube → tubeVal w x = 0) :
    w = 0 := by
  have hZero : ∀ (m : ℕ) (hm : m ≤ k) (x : ↥cylinderClosure),
      w.1 ⟨m, Nat.lt_succ_of_le hm⟩ x = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm x
      have hTube : Set.EqOn ((w.1 ⟨0, Nat.lt_succ_of_le hm⟩).toCartesian) 0 cylinderTube := by
        intro y hy
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        rw [CylinderHolder.toCartesian_apply_mem _ hyCl]
        ext v
        have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        rw [hv]
        exact hw ⟨y, hyCl⟩ hy
      have hCl := eqOn_cylinderClosure_zero_of_eqOn_cylinderTube
        (w.1 ⟨0, Nat.lt_succ_of_le hm⟩).continuousOn_toCartesian hTube x.1 x.2
      rw [← CylinderHolder.toCartesian_apply_mem (w.1 ⟨0, Nat.lt_succ_of_le hm⟩) x.2]
      exact hCl
    | succ m ih =>
      intro hm x
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      let jm : Fin k := ⟨m, hm⟩
      have hPrev : ∀ y ∈ cylinderTube, (w.1 jm.castSucc).toCartesian y = 0 := fun y hy ↦ by
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        rw [CylinderHolder.toCartesian_apply_mem _ hyCl]
        exact ih hm_le ⟨y, hyCl⟩
      have hTubeSucc : Set.EqOn ((w.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩).toCartesian) 0 cylinderTube := by
        intro y hy
        have hFdZero : fderiv ℝ (w.1 jm.castSucc).toCartesian y = 0 := by
          have hEv : (w.1 jm.castSucc).toCartesian =ᶠ[𝓝 y] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨cylinderTube, isOpen_cylinderTube.mem_nhds hy, hPrev⟩
          rw [hEv.fderiv_eq]
          simp
        have hD := (w.2.1 jm y hy).fderiv
        rw [hFdZero] at hD
        have hCurry : ((continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) ↦ Cartesian) F)
            ((w.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩).toCartesian y)) = 0 := hD.symm
        ext v
        have hApp := congrArg (fun L ↦ L (v 0) (Fin.tail v)) hCurry
        simpa [continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail] using hApp
      have hCl := eqOn_cylinderClosure_zero_of_eqOn_cylinderTube
        (w.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩).continuousOn_toCartesian hTubeSucc x.1 x.2
      rw [← CylinderHolder.toCartesian_apply_mem (w.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩) x.2]
      exact hCl
  apply Subtype.ext
  funext j
  exact CylinderHolder.ext fun x ↦ hZero j.val (Nat.lt_succ_iff.mp j.isLt) x

/-- A `WallProfile L ν` whose `wallFieldOfProfile` vanishes on `liftedSurface h` is `0`. -/
theorem wallProfile_eq_zero_of_wallField_eqOn {L : ℝ} {ν : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z : AddCircle L, 0 < h z) (w : WallProfile L ν)
    (hw : Set.EqOn (liftField L (wallFieldOfProfile L w)) 0 (liftedSurface h)) :
    w = 0 := by
  have hZ : ∀ z : ℝ, liftCircle L (w.1 : AddCircle L → ℝ) z = 0 ∧
      liftCircle L (w.2 : AddCircle L → ℝ) z = 0 := by
    intro z
    have hzSurf : wallParam (liftCircle L h) 0 z ∈ liftedSurface h := by
      rw [liftedSurface, Set.mem_preimage, surface_eq_radiusGraph hc hp]
      change ‖!₂[liftCircle L h z * Real.cos 0, liftCircle L h z * Real.sin 0]‖ = liftCircle L h z
      have hPt : (!₂[liftCircle L h z * Real.cos 0, liftCircle L h z * Real.sin 0] : Transverse) =
          !₂[liftCircle L h z, 0] := by ext i; fin_cases i <;> simp
      have hPosZ : 0 ≤ liftCircle L h z := (hp (z : AddCircle L)).le
      rw [hPt, ← sq_eq_sq₀ (norm_nonneg _) hPosZ,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    have hVal := hw hzSurf
    have hPb := wallFieldOfProfile_wallPullback L h hp w 0 z
    change liftField L (wallFieldOfProfile L w) (wallParam (liftCircle L h) 0 z) = _ at hPb
    rw [hVal, Pi.zero_apply] at hPb
    have h0 : liftCircle L (w.1 : AddCircle L → ℝ) z = 0 := by
      simpa [Real.cos_zero] using (congrArg (fun v : Cartesian ↦ v.ofLp 0) hPb.symm)
    have h2 : liftCircle L (w.2 : AddCircle L → ℝ) z = 0 := by
      simpa using (congrArg (fun v : Cartesian ↦ v.ofLp 2) hPb.symm)
    exact ⟨h0, h2⟩
  refine Prod.ext (Subtype.ext (funext fun q ↦ ?_)) (Subtype.ext (funext fun q ↦ ?_))
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q; exact (hZ z).1
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q; exact (hZ z).2

/-- At any positive `h₀ : LittleHolder L 3 ν`, `stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀` is bijective. -/
theorem stokesPullOpAt_bijective {L : ℝ} [Fact (0 < L)]
    (h5 : AppA.Lemma05Statement.statement) {η : ℝ} (hη : 0 < η)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    Function.Bijective (stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀) := by
  have hEv := (coeffLow_eventuallyEq hν₀ hν₁ h₀ hh₀).self_of_nhds
  obtain ⟨_, hc1, hc21, hc221, hc2221, hc2222⟩ := hEv
  let c₀ := coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)
  have hOpEq : stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ = stokesPullOpOfCoeff L η hν₀ hν₁ c₀ := rfl
  have hhCD3 : ContDiff ℝ 3 (liftCircle L (h₀ : AddCircle L → ℝ)) := h₀.1.property.1
  have hhCD2 : ContDiff ℝ 2 (liftCircle L (h₀ : AddCircle L → ℝ)) := hhCD3.of_le (by norm_num)
  have hhCont : Continuous (liftCircle L (h₀ : AddCircle L → ℝ)) := hhCD3.continuous
  have hcCont : Continuous (h₀ : AddCircle L → ℝ) :=
    (QuotientAddGroup.isQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples L)).continuous_iff.mpr
      hhCont
  have hh1d : Differentiable ℝ (liftCircle L (h₀ : AddCircle L → ℝ)) :=
    (hhCD3.of_le (by norm_num)).differentiable one_ne_zero
  let φ := graphMap (h₀ : AddCircle L → ℝ) hhCont hh₀
  constructor
  · -- Injectivity
    intro x₁ x₂ hEq
    have hSub : stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ (x₁ - x₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let x := x₁ - x₂
    have hSol := stokesPullOpOfCoeff_eq_augmentedStokes η hν₀ hν₁ hhCD3 hh₀ c₀
      hc1 hc21 hc221 hc2221 hc2222 x
    change _ at hSol
    rw [← hOpEq, hSub] at hSol
    have hZeroPushes : pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ (0 : StokesPullCod L ν).mom.1 = 0 ∧
        pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ (0 : StokesPullCod L ν).div.1 = 0 ∧
        wallFieldOfProfile L (0 : StokesPullCod L ν).wall = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (0 : StokesPullCod L ν).mom.1 = (0 : ℝ) • (0 : StokesPullCod L ν).mom.1 :=
          (zero_smul ℝ _).symm
        rw [h0, pushPeriodicField_smul hhCD3 hh₀, zero_smul]
      · have h0 : (0 : StokesPullCod L ν).div.1 = (0 : ℝ) • (0 : StokesPullCod L ν).div.1 :=
          (zero_smul ℝ _).symm
        rw [h0, pushPeriodicField_smul hhCD3 hh₀, zero_smul]
      · rw [show (0 : StokesPullCod L ν).wall = 0 from rfl]
        ext q i
        dsimp only [wallFieldOfProfile]
        change _ = (0 : ℝ)
        split_ifs
        · fin_cases i <;> exact (rfl : (0 : ℝ) = 0)
        · fin_cases i
          · change (0 : ℝ) * (q.1.ofLp 0 / ‖q.1‖) = 0; simp
          · change (0 : ℝ) * (q.1.ofLp 1 / ‖q.1‖) = 0; simp
          · exact (rfl : (0 : ℝ) = 0)
    have hClosedU : Lemma02Statement.HasClosedTubeHolder L (h₀ : AddCircle L → ℝ) 2 ν
        (pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ x.u.1) :=
      ((hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega) hν₀.le hν₁.le).choose_spec.2 x.u.1).1
    have hClosedP : Lemma02Statement.HasClosedTubeHolder L (h₀ : AddCircle L → ℝ) 1 ν
        (pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ x.p.1) :=
      ((hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega) hν₀.le hν₁.le).choose_spec.2 x.p.1).1
    have hZeroSol : Lemma02Statement.IsAugmentedStokesSolution η (h₀ : AddCircle L → ℝ) 0 0 0 0 0 0 0 := by
      have h0u : liftField L (0 : Velocity L) = 0 := rfl
      have h0p : liftField L (0 : Pressure L) = 0 := rfl
      refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, continuousOn_const,
        fun _ _ ↦ ⟨fun _ ↦ by ext i; fin_cases i <;> dsimp [rotateCartesian] <;> simp,
          by ext i; fin_cases i <;> simp⟩,
        fun _ _ ↦ ⟨fun _ ↦ rfl, rfl⟩,
        fun y hy ↦ ?_, fun y _ ↦ ?_, fun y _ ↦ ?_, ?_⟩
      · rw [h0u, h0p]
        have hLap0 : InnerProductSpace.laplacianWithin (0 : Cartesian → Cartesian)
            (liftedTube (h₀ : AddCircle L → ℝ)) y = 0 := by
          rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
            (0 : Cartesian → Cartesian) (isOpen_liftedTube hcCont).uniqueDiffOn hy
            (EuclideanSpace.basisFun (Fin 3) ℝ)]
          simp
        have hGrad0 : gradientWithin (0 : Cartesian → ℝ)
            (liftedTube (h₀ : AddCircle L → ℝ)) y = 0 := by
          simp [gradientWithin, fderivWithin_zero]
        rw [hLap0, hGrad0]
        simp
      · rw [h0u]
        rw [fderivWithin_zero, divergenceOf]
        simp
        rfl
      · simp [liftField, stress, strain]
      · rw [h0u]; simp
    dsimp only at hSol
    rw [hZeroPushes.1, hZeroPushes.2.1, hZeroPushes.2.2] at hSol
    obtain ⟨⟨huSame, hpSame⟩, hEllZero⟩ :=
      Lemma02ClassicalWeak.sameStokesFields_of_isAugmentedStokesSolution_eq
        hhCD2 hh₀ hη hSol hZeroSol
    have hxU : x.u = 0 := Subtype.ext (tubeJetTuple_eq_zero_of_tubeVal_eqOn x.u.1 fun y hy ↦ by
      have hφyCl : φ y.1 ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) :=
        (graphMap_mem_liftedClosedTube_iff hhCont hh₀ y.1).mpr y.2
      have hLift := liftField_pushPeriodicField hhCD3 hh₀ x.u.1 hφyCl
      have hSubVal : (⟨φ.symm (φ y.1), (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ (φ y.1)).mpr hφyCl⟩ :
          ↥cylinderClosure) = y := Subtype.ext (φ.symm_apply_apply y.1)
      rw [hSubVal] at hLift
      rw [← hLift]
      exact huSame hφyCl)
    have hxP : x.p = 0 := Subtype.ext (tubeJetTuple_eq_zero_of_tubeVal_eqOn x.p.1 fun y hy ↦ by
      have hφyCl : φ y.1 ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) :=
        (graphMap_mem_liftedClosedTube_iff hhCont hh₀ y.1).mpr y.2
      have hLift := liftField_pushPeriodicField hhCD3 hh₀ x.p.1 hφyCl
      have hSubVal : (⟨φ.symm (φ y.1), (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ (φ y.1)).mpr hφyCl⟩ :
          ↥cylinderClosure) = y := Subtype.ext (φ.symm_apply_apply y.1)
      rw [hSubVal] at hLift
      rw [← hLift]
      exact hpSame hφyCl)
    have hxZero : x = 0 := StokesPullDom.ext hxU hxP hEllZero
    exact sub_eq_zero.mp hxZero
  · -- Surjectivity
    intro y
    let fPhys := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y.mom.1
    let dPhys := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y.div.1
    let bPhys := wallFieldOfProfile L y.wall
    have hfHolder : Lemma02Statement.HasClosedTubeHolder L (h₀ : AddCircle L → ℝ) 0 ν fPhys :=
      ((hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega) hν₀.le hν₁.le).choose_spec.2 y.mom.1).1
    have hdHolder : Lemma02Statement.HasClosedTubeHolder L (h₀ : AddCircle L → ℝ) 1 ν dPhys :=
      ((hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega) hν₀.le hν₁.le).choose_spec.2 y.div.1).1
    have hbHolder : Lemma02Statement.HasWallHolder L (h₀ : AddCircle L → ℝ) 1 ν bPhys :=
      hasWallHolder_wallFieldOfProfile hh₀ hν₀.le hν₁.le y.wall
    have hfEqv := velocityO2EquivariantOn_pushPeriodicField hhCD3 hh₀ y.mom
    have hdInv := scalarO2InvariantOn_pushPeriodicField hhCD3 hh₀ y.div
    have hbEqv := velocityO2EquivariantOn_wallFieldOfProfile L (h₀ : AddCircle L → ℝ) y.wall
    obtain ⟨_, U, P, Λ, _, hEx, _, _⟩ :=
      (Lemma02.of_inputs h5) L η hη 0 ν hν₀ hν₁ h₀.1 hh₀
    obtain ⟨huHolder, hpHolder, hPhysSol, _, _⟩ :=
      hEx fPhys dPhys bPhys y.ax hfHolder hfEqv hdHolder hdInv hbHolder hbEqv
    obtain ⟨_, _, hPullU⟩ := exists_pullToTubeVel hhCD3 hh₀ (k := 2) le_rfl hν₀.le hν₁.le
    obtain ⟨uPull, huPullVal, _⟩ := hPullU huHolder hPhysSol.velocityEquivariant
    obtain ⟨_, _, hPullP⟩ := exists_pullToTubePres hhCD3 hh₀ (k := 1) (by omega) hν₀.le hν₁.le
    obtain ⟨pPull, hpPullVal, _⟩ := hPullP hpHolder hPhysSol.pressureInvariant
    let ell := Λ fPhys dPhys bPhys y.ax
    let x : StokesPullDom L ν := ⟨uPull, pPull, ell⟩
    refine ⟨x, ?_⟩
    let y' := stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ x
    have hSol' := stokesPullOpOfCoeff_eq_augmentedStokes η hν₀ hν₁ hhCD3 hh₀ c₀
      hc1 hc21 hc221 hc2221 hc2222 x
    let uPush := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ x.u.1
    let pPush := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ x.p.1
    have huEqCl : Set.EqOn (liftField L uPush) (liftField L (U fPhys dPhys bPhys y.ax))
        (liftedClosedTube (h₀ : AddCircle L → ℝ)) := by
      intro z hzCl
      have hφz : φ.symm z ∈ cylinderClosure :=
        (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ z).mpr hzCl
      rw [liftField_pushPeriodicField hhCD3 hh₀ x.u.1 hzCl]
      simpa [φ] using (huPullVal ⟨φ.symm z, hφz⟩).trans
        (congrArg (liftField L (U fPhys dPhys bPhys y.ax)) (φ.apply_symm_apply z))
    have hpEqCl : Set.EqOn (liftField L pPush) (liftField L (P fPhys dPhys bPhys y.ax))
        (liftedClosedTube (h₀ : AddCircle L → ℝ)) := by
      intro z hzCl
      have hφz : φ.symm z ∈ cylinderClosure :=
        (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ z).mpr hzCl
      rw [liftField_pushPeriodicField hhCD3 hh₀ x.p.1 hzCl]
      simpa [φ] using (hpPullVal ⟨φ.symm z, hφz⟩).trans
        (congrArg (liftField L (P fPhys dPhys bPhys y.ax)) (φ.apply_symm_apply z))
    have hOpenU : IsOpen (liftedTube (h₀ : AddCircle L → ℝ)) := isOpen_liftedTube hcCont
    have hMomEq : y'.mom = y.mom := by
      have hDiff : y'.mom.1 - y.mom.1 = 0 := tubeJetTuple_eq_zero_of_tubeVal_eqOn
        (y'.mom.1 - y.mom.1) fun z hzTube ↦ by
        have hzPhys : φ z.1 ∈ liftedTube (h₀ : AddCircle L → ℝ) :=
          (graphMap_mem_liftedTube_iff hhCont hh₀ z.1).mpr hzTube
        have hzPhysCl : φ z.1 ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) :=
          (graphMap_mem_liftedClosedTube_iff hhCont hh₀ z.1).mpr z.2
        have hEqOnTube : Set.EqOn (liftField L uPush) (liftField L (U fPhys dPhys bPhys y.ax))
            (liftedTube (h₀ : AddCircle L → ℝ)) := fun w hw ↦ by
          have hwCyl : φ.symm w ∈ cylinderTube := by
            rw [← graphMap_mem_liftedTube_iff hhCont hh₀ (φ.symm w), φ.apply_symm_apply]
            exact hw
          have hwCl : w ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) := by
            rw [← φ.apply_symm_apply w]
            exact (graphMap_mem_liftedClosedTube_iff hhCont hh₀ (φ.symm w)).mpr
              (subset_cylinderClosure_of_mem_tube hwCyl)
          exact huEqCl hwCl
        have hLapEq : InnerProductSpace.laplacianWithin (liftField L uPush)
              (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) =
            InnerProductSpace.laplacianWithin (liftField L (U fPhys dPhys bPhys y.ax))
              (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) := by
          rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
              (liftField L uPush) hOpenU.uniqueDiffOn hzPhys (EuclideanSpace.basisFun (Fin 3) ℝ),
            InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
              (liftField L (U fPhys dPhys bPhys y.ax)) hOpenU.uniqueDiffOn hzPhys
              (EuclideanSpace.basisFun (Fin 3) ℝ)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hEvU : liftField L uPush =ᶠ[𝓝 (φ z.1)]
              liftField L (U fPhys dPhys bPhys y.ax) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨liftedTube (h₀ : AddCircle L → ℝ), hOpenU.mem_nhds hzPhys, hEqOnTube⟩
          rw [(hEvU.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (hEqOnTube hzPhys) 2]
        have hGradEq : gradientWithin (liftField L pPush)
              (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) =
            gradientWithin (liftField L (P fPhys dPhys bPhys y.ax))
              (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) := by
          have hEqOnTubeP : Set.EqOn (liftField L pPush) (liftField L (P fPhys dPhys bPhys y.ax))
              (liftedTube (h₀ : AddCircle L → ℝ)) := fun w hw ↦ by
            have hwCyl : φ.symm w ∈ cylinderTube := by
              rw [← graphMap_mem_liftedTube_iff hhCont hh₀ (φ.symm w), φ.apply_symm_apply]
              exact hw
            have hwCl : w ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) := by
              rw [← φ.apply_symm_apply w]
              exact (graphMap_mem_liftedClosedTube_iff hhCont hh₀ (φ.symm w)).mpr
                (subset_cylinderClosure_of_mem_tube hwCyl)
            exact hpEqCl hwCl
          have hEvP : liftField L pPush =ᶠ[𝓝 (φ z.1)]
              liftField L (P fPhys dPhys bPhys y.ax) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨liftedTube (h₀ : AddCircle L → ℝ), hOpenU.mem_nhds hzPhys, hEqOnTubeP⟩
          unfold gradientWithin
          rw [fderivWithin_of_isOpen hOpenU hzPhys, fderivWithin_of_isOpen hOpenU hzPhys,
            Filter.EventuallyEq.fderiv_eq hEvP]
        have hm1 := hSol'.momentum (φ z.1) hzPhys
        have hm2 := hPhysSol.momentum (φ z.1) hzPhys
        rw [hLapEq, hGradEq, hm2] at hm1
        have hfDiff : liftField L (pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y'.mom.1)
            (φ z.1) = liftField L fPhys (φ z.1) :=
          (add_right_cancel hm1).symm
        have hSubZ : (⟨φ.symm (φ z.1), (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ (φ z.1)).mpr hzPhysCl⟩ :
            ↥cylinderClosure) = z := Subtype.ext (φ.symm_apply_apply z.1)
        rw [liftField_pushPeriodicField hhCD3 hh₀ y'.mom.1 hzPhysCl,
          liftField_pushPeriodicField hhCD3 hh₀ y.mom.1 hzPhysCl, hSubZ] at hfDiff
        change tubeVal y'.mom.1 z - tubeVal y.mom.1 z = 0
        rw [hfDiff, sub_self]
      exact Subtype.ext (sub_eq_zero.mp hDiff)
    have hDivEq : y'.div = y.div := by
      have hDiff : y'.div.1 - y.div.1 = 0 := tubeJetTuple_eq_zero_of_tubeVal_eqOn
        (y'.div.1 - y.div.1) fun z hzTube ↦ by
        have hzPhys : φ z.1 ∈ liftedTube (h₀ : AddCircle L → ℝ) :=
          (graphMap_mem_liftedTube_iff hhCont hh₀ z.1).mpr hzTube
        have hzPhysCl : φ z.1 ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) :=
          (graphMap_mem_liftedClosedTube_iff hhCont hh₀ z.1).mpr z.2
        have hEvU : liftField L uPush =ᶠ[𝓝 (φ z.1)]
            liftField L (U fPhys dPhys bPhys y.ax) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨liftedTube (h₀ : AddCircle L → ℝ), hOpenU.mem_nhds hzPhys, fun w hw ↦ by
              have hwCyl : φ.symm w ∈ cylinderTube := by
                rw [← graphMap_mem_liftedTube_iff hhCont hh₀ (φ.symm w), φ.apply_symm_apply]
                exact hw
              have hwCl : w ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) := by
                rw [← φ.apply_symm_apply w]
                exact (graphMap_mem_liftedClosedTube_iff hhCont hh₀ (φ.symm w)).mpr
                  (subset_cylinderClosure_of_mem_tube hwCyl)
              exact huEqCl hwCl⟩
        have hFdEq : fderivWithin ℝ (liftField L uPush) (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) =
            fderivWithin ℝ (liftField L (U fPhys dPhys bPhys y.ax))
              (liftedTube (h₀ : AddCircle L → ℝ)) (φ z.1) := by
          rw [fderivWithin_of_isOpen hOpenU hzPhys, fderivWithin_of_isOpen hOpenU hzPhys,
            Filter.EventuallyEq.fderiv_eq hEvU]
        have hd1 := hSol'.incompressible (φ z.1) hzPhys
        have hd2 := hPhysSol.incompressible (φ z.1) hzPhys
        rw [hFdEq, hd2] at hd1
        have hSubZ : (⟨φ.symm (φ z.1), (graphMap_symm_mem_cylinderClosure_iff hhCont hh₀ (φ z.1)).mpr hzPhysCl⟩ :
            ↥cylinderClosure) = z := Subtype.ext (φ.symm_apply_apply z.1)
        change liftField L dPhys (φ z.1) =
            liftField L (pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y'.div.1) (φ z.1) at hd1
        rw [liftField_pushPeriodicField hhCD3 hh₀ y'.div.1 hzPhysCl,
          liftField_pushPeriodicField hhCD3 hh₀ y.div.1 hzPhysCl, hSubZ] at hd1
        change tubeVal y'.div.1 z - tubeVal y.div.1 z = 0
        rw [← hd1, sub_self]
      exact Subtype.ext (sub_eq_zero.mp hDiff)
    have hWallEq : y'.wall = y.wall := by
      have hSubWall : ∀ w₁ w₂ : WallProfile L ν, ∀ z : Cartesian,
          liftField L (wallFieldOfProfile L (w₁ - w₂)) z =
            liftField L (wallFieldOfProfile L w₁) z - liftField L (wallFieldOfProfile L w₂) z := by
        intro w₁ w₂ z
        have h1 : ∀ q, ((w₁.1 - w₂.1 : HolderProfile L 1 ν) : AddCircle L → ℝ) q =
            (w₁.1 : AddCircle L → ℝ) q - (w₂.1 : AddCircle L → ℝ) q := fun _ ↦ rfl
        have h2 : ∀ q, ((w₁.2 - w₂.2 : HolderProfile L 1 ν) : AddCircle L → ℝ) q =
            (w₁.2 : AddCircle L → ℝ) q - (w₂.2 : AddCircle L → ℝ) q := fun _ ↦ rfl
        ext i
        dsimp only [liftField, Function.comp_apply, wallFieldOfProfile]
        split_ifs <;> fin_cases i <;> simp [h1, h2] <;> ring
      have hDiff : y'.wall - y.wall = 0 := by
        refine wallProfile_eq_zero_of_wallField_eqOn hcCont hh₀ (y'.wall - y.wall) fun z hzSurf ↦ ?_
        have hzCl : z ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) := by
          rw [mem_liftedClosedTube_iff_definingFunction_le hcCont hh₀]
          have hNorm : ‖(periodicProjection L z).1‖ = liftCircle L (h₀ : AddCircle L → ℝ) (z.ofLp 2) := by
            rw [liftedSurface, Set.mem_preimage, surface_eq_radiusGraph hcCont hh₀] at hzSurf
            exact hzSurf
          have hSq : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 = liftCircle L (h₀ : AddCircle L → ℝ) (z.ofLp 2) ^ 2 := by
            have := congrArg (fun t ↦ t ^ 2) hNorm
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
            simpa [periodicProjection, Real.norm_eq_abs] using this
          simp [tubeDefiningFunction, hSq]
        have hDiffU := (hSol'.velocityClosure.differentiableOn one_ne_zero z hzCl).hasFDerivWithinAt
        have hDiffU2 := (hPhysSol.velocityClosure.differentiableOn one_ne_zero z hzCl).hasFDerivWithinAt
        have hFdu : fderivWithin ℝ (liftField L uPush) (liftedClosedTube (h₀ : AddCircle L → ℝ)) z =
            fderivWithin ℝ (liftField L (U fPhys dPhys bPhys y.ax))
              (liftedClosedTube (h₀ : AddCircle L → ℝ)) z :=
          (uniqueDiffOn_liftedClosedTube hcCont hh₀ hh1d z hzCl).eq
            (hDiffU.congr (fun w hw ↦ (huEqCl hw).symm) (huEqCl hzCl).symm) hDiffU2
        have ht1 := hSol'.traction z hzSurf
        have ht2 := hPhysSol.traction z hzSurf
        change _ = liftField L (wallFieldOfProfile L y'.wall) z at ht1
        change _ = liftField L bPhys z at ht2
        rw [hpEqCl hzCl, hFdu, ht2] at ht1
        rw [hSubWall, ← ht1, sub_self]
        rfl
      exact sub_eq_zero.mp hDiff
    have hAxEq : y'.ax = y.ax := by
      have ha1 := hSol'.axialIntegral
      have ha2 := hPhysSol.axialIntegral
      have hIntEq : ∫ w in fundamentalTube (h₀ : AddCircle L → ℝ), (liftField L uPush w).ofLp 2 =
          ∫ w in fundamentalTube (h₀ : AddCircle L → ℝ),
            (liftField L (U fPhys dPhys bPhys y.ax) w).ofLp 2 := by
        refine setIntegral_congr_fun (measurableSet_fundamentalTube hcCont) fun w hw ↦ ?_
        have hwCl : w ∈ liftedClosedTube (h₀ : AddCircle L → ℝ) := by
          rw [mem_liftedClosedTube_iff_definingFunction_le hcCont hh₀]
          have hLt : ‖(periodicProjection L w).1‖ < liftCircle L (h₀ : AddCircle L → ℝ) (w.ofLp 2) := by
            change ‖(periodicProjection L w).1‖ < (h₀ : AddCircle L → ℝ) (periodicProjection L w).2
            simpa [liftedTube, tube] using hw.1
          have hSq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 < liftCircle L (h₀ : AddCircle L → ℝ) (w.ofLp 2) ^ 2 := by
            have h0 : 0 ≤ ‖(periodicProjection L w).1‖ := norm_nonneg _
            have := sq_lt_sq' (by linarith [hh₀ (w.ofLp 2 : AddCircle L)]) hLt
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
            simpa [periodicProjection, Real.norm_eq_abs] using this
          simp [tubeDefiningFunction]; linarith
        exact congrArg (fun v : Cartesian ↦ v.ofLp 2) (huEqCl hwCl)
      change (∫ w in fundamentalTube (h₀ : AddCircle L → ℝ), (liftField L uPush w).ofLp 2) = y'.ax at ha1
      rw [hIntEq, ha2] at ha1
      exact ha1.symm
    exact StokesPullCod.ext hMomEq hDivEq hWallEq hAxEq

/-- Continuous linear equivalence `stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀` at positive `h₀`. -/
def stokesPullEquiv (L : ℝ) [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    StokesPullDom L ν ≃L[ℝ] StokesPullCod L ν :=
  ContinuousLinearEquiv.ofBijective
    (stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀)
    (LinearMap.ker_eq_bot.mpr (stokesPullOpAt_bijective h5 hη hν₀ hν₁ h₀ hh₀).1)
    (LinearMap.range_eq_top.mpr (stokesPullOpAt_bijective h5 hη hν₀ hν₁ h₀ hh₀).2)

/-- Difference `stokesPullOpAt h - stokesPullOpAt h₀` around `h₀`. -/
def deltaOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z)
    (h : LittleHolder L 3 ν) : StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h - stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀

/-- Local Neumann-series inverse operator `(stokesPullOpAt ... h)⁻¹` around `h₀`. -/
def solOpAt (L : ℝ) [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z)
    (h : LittleHolder L 3 ν) : StokesPullCod L ν →L[ℝ] StokesPullDom L ν :=
  perturbedInverse (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀) (deltaOp L η hν₀ hν₁ h₀ hh₀ h)

theorem analyticAt_solOpAt {L : ℝ} [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    AnalyticAt ℝ (solOpAt L h5 hη hν₀ hν₁ h₀ hh₀) h₀ := by
  have hB : AnalyticAt ℝ (deltaOp L η hν₀ hν₁ h₀ hh₀) h₀ :=
    (analyticAt_stokesPullOpAt η hν₀ hν₁ h₀ hh₀).sub analyticAt_const
  have hZero : deltaOp L η hν₀ hν₁ h₀ hh₀ h₀ = 0 := sub_self _
  have hNeum : ‖neumannParameter (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
      (deltaOp L η hν₀ hν₁ h₀ hh₀ h₀)‖ < 1 := by
    rw [hZero, neumannParameter, ContinuousLinearMap.comp_zero, norm_zero]
    exact zero_lt_one
  exact analyticAt_perturbedInverse (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
    (deltaOp L η hν₀ hν₁ h₀ hh₀) h₀ hB hNeum

/-- Local analytic capillary Stokes solution `(uPull, pPull, ell)` around `h₀`. -/
def solAt (L : ℝ) [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) (γ : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z)
    (h : LittleHolder L 3 ν) : StokesPullDom L ν :=
  solOpAt L h5 hη hν₀ hν₁ h₀ hh₀ h ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩

theorem analyticAt_solAt {L : ℝ} [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) (γ : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    AnalyticAt ℝ (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀) h₀ := by
  let rhs : LittleHolder L 3 ν → StokesPullCod L ν :=
    fun h ↦ ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩
  have hRhs : AnalyticAt ℝ rhs h₀ := by
    let incl : WallProfile L ν →L[ℝ] StokesPullCod L ν :=
      LinearMap.mkContinuous
        { toFun := fun w ↦ ⟨0, 0, w, 0⟩
          map_add' := fun _ _ ↦ StokesPullCod.ext
            (Subtype.ext (zero_add (0 : TubeJetTuple L 0 ν Cartesian)).symm)
            (Subtype.ext (zero_add (0 : TubeJetTuple L 1 ν ℝ)).symm)
            rfl
            (zero_add (0 : ℝ)).symm
          map_smul' := fun c _ ↦ StokesPullCod.ext
            (Subtype.ext (by change (0 : TubeJetTuple L 0 ν Cartesian) = c • 0; rw [smul_zero]))
            (Subtype.ext (by change (0 : TubeJetTuple L 1 ν ℝ) = c • 0; rw [smul_zero]))
            rfl
            (by simp) }
        1
        (fun w ↦ by
          rw [one_mul]
          change ‖((0 : TubeVel L 0 ν), (0 : TubePres L 1 ν), w, (0 : ℝ))‖ ≤ ‖w‖
          simp)
    exact (incl.analyticAt _).comp (analyticAt_capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀)
  let idCLM := ContinuousLinearMap.id ℝ (StokesPullCod L ν →L[ℝ] StokesPullDom L ν)
  exact (idCLM.analyticAt_bilinear (solOpAt L h5 hη hν₀ hν₁ h₀ hh₀ h₀, rhs h₀)).comp
    (f := fun p ↦ (solOpAt L h5 hη hν₀ hν₁ h₀ hh₀ p, rhs p))
    ((analyticAt_solOpAt h5 hη hν₀ hν₁ h₀ hh₀).prod hRhs)

/-- On a neighborhood of `h₀`, `solAt` pushes to a `ClassicalStokes` solution with `ell = 0`. -/
theorem solAt_eventually_classicalStokes {L : ℝ} [Fact (0 < L)] (h5 : AppA.Lemma05Statement.statement)
    {η : ℝ} (hη : 0 < η) (γ : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    ∀ᶠ h : LittleHolder L 3 ν in 𝓝 h₀,
      ∃ (hp : ∀ z : AddCircle L, 0 < (h : AddCircle L → ℝ) z),
        let hhCD3 : ContDiff ℝ 3 (liftCircle L (h : AddCircle L → ℝ)) := h.1.property.1
        let x := solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h
        x.ell = 0 ∧
          ClassicalStokes η γ (h : AddCircle L → ℝ)
            (pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp x.u.1)
            (pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp x.p.1) := by
  have hB : AnalyticAt ℝ (deltaOp L η hν₀ hν₁ h₀ hh₀) h₀ :=
    (analyticAt_stokesPullOpAt η hν₀ hν₁ h₀ hh₀).sub analyticAt_const
  have hZero : deltaOp L η hν₀ hν₁ h₀ hh₀ h₀ = 0 := sub_self _
  have hNeumBall : ∀ᶠ h in 𝓝 h₀, ‖neumannParameter (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
      (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖ < 1 := by
    let T₀ := stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀
    let N₀ : ℝ := ‖(T₀.symm : StokesPullCod L ν →L[ℝ] StokesPullDom L ν)‖
    have hBlt : ∀ᶠ h in 𝓝 h₀, ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ < 1 / (2 * (N₀ + 1)) := by
      refine (continuous_norm.continuousAt.comp hB.continuousAt).eventually
        (IsOpen.mem_nhds isOpen_Iio ?_)
      change ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h₀‖ < 1 / (2 * (N₀ + 1))
      rw [hZero, norm_zero]
      positivity
    filter_upwards [hBlt] with h hh
    have hBound : ‖neumannParameter T₀ (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖ ≤
        N₀ * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have hN1 : (0 : ℝ) < N₀ + 1 := by positivity
    calc
      ‖neumannParameter T₀ (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖
        ≤ N₀ * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ := hBound
      _ ≤ (N₀ + 1) * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (N₀ + 1) * (1 / (2 * (N₀ + 1))) :=
          mul_lt_mul_of_pos_left hh hN1
      _ = 1 / 2 := by field_simp [hN1.ne']
      _ < 1 := by norm_num
  filter_upwards [coeffLow_eventuallyEq hν₀ hν₁ h₀ hh₀,
    capillaryWallProfileAt_eventuallyEqOn γ hν₀ hν₁ h₀ hh₀, hNeumBall] with h hCoeff hCap hNeum
  obtain ⟨hp, hc1, hc21, hc221, hc2221, hc2222⟩ := hCoeff
  have hInv := (perturbedInverse_isInverse (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
    (deltaOp L η hν₀ hν₁ h₀ hh₀ h) hNeum).2
  let hhCD3 : ContDiff ℝ 3 (liftCircle L (h : AddCircle L → ℝ)) := h.1.property.1
  let hhCD2 : ContDiff ℝ 2 (liftCircle L (h : AddCircle L → ℝ)) := hhCD3.of_le (by norm_num)
  let x := solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h
  have hOpX : stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h x =
      ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩ := by
    have hSum : (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀ : StokesPullDom L ν →L[ℝ] StokesPullCod L ν) +
        deltaOp L η hν₀ hν₁ h₀ hh₀ h = stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h := by
      apply ContinuousLinearMap.ext fun v ↦ ?_
      simp [stokesPullEquiv, deltaOp]
    have hComp := congrArg (fun T : StokesPullCod L ν →L[ℝ] StokesPullCod L ν ↦
      T ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩) hInv
    simp [hSum] at hComp
    exact hComp
  have hSol := stokesPullOpOfCoeff_eq_augmentedStokes η hν₀ hν₁ hhCD3 hp
    (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h))
    hc1 hc21 hc221 hc2221 hc2222 x
  change _ at hSol
  have hAtEq : stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h x =
      stokesPullOpOfCoeff L η hν₀ hν₁
        (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)) x := rfl
  rw [← hAtEq, hOpX] at hSol
  have hZeroMom : pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp (0 : TubeVel L 0 ν).1 = 0 := by
    have h0 : (0 : TubeVel L 0 ν).1 = (0 : ℝ) • (0 : TubeVel L 0 ν).1 := (zero_smul ℝ _).symm
    rw [h0, pushPeriodicField_smul hhCD3 hp, zero_smul]
  have hZeroDiv : pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp (0 : TubePres L 1 ν).1 = 0 := by
    have h0 : (0 : TubePres L 1 ν).1 = (0 : ℝ) • (0 : TubePres L 1 ν).1 := (zero_smul ℝ _).symm
    rw [h0, pushPeriodicField_smul hhCD3 hp, zero_smul]
  have hWallEq : Set.EqOn (liftField L (wallFieldOfProfile L (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h)))
      (liftField L (capillaryWall γ (h : AddCircle L → ℝ))) (liftedSurface (h : AddCircle L → ℝ)) :=
    fun z hz ↦ hCap.2 hz
  have hSolCap : Lemma02Statement.IsAugmentedStokesSolution η (h : AddCircle L → ℝ) 0 0
      (capillaryWall γ (h : AddCircle L → ℝ)) 0
      (pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp x.u.1)
      (pushPeriodicField L (h : AddCircle L → ℝ) hhCD3 hp x.p.1) x.ell :=
    { velocityInterior := hSol.velocityInterior
      velocityClosure := hSol.velocityClosure
      pressureInterior := hSol.pressureInterior
      pressureClosure := hSol.pressureClosure
      velocityEquivariant := hSol.velocityEquivariant
      pressureInvariant := hSol.pressureInvariant
      momentum := fun z hz ↦ by
        have hm := hSol.momentum z hz
        rw [hZeroMom] at hm
        exact hm
      incompressible := fun z hz ↦ by
        have hd := hSol.incompressible z hz
        rw [hZeroDiv] at hd
        exact hd
      traction := fun z hz ↦ (hSol.traction z hz).trans (hWallEq hz)
      axialIntegral := hSol.axialIntegral }
  have hEllZero : x.ell = 0 := ell_eq_zero_of_capillary hη hhCD2 hp hSolCap
  refine ⟨hp, hEllZero, ?_⟩
  refine
    { velocityInterior := hSolCap.velocityInterior
      velocityClosure := hSolCap.velocityClosure
      pressureInterior := hSolCap.pressureInterior
      pressureClosure := hSolCap.pressureClosure
      axisymmetric := Lemma02ClassicalWeak.axisymmetricOn_of_velocityO2EquivariantOn
        hSolCap.velocityEquivariant
      swirlFree := Lemma02ClassicalWeak.swirlFreeOn_of_velocityO2EquivariantOn_closure_tube
        hSolCap.velocityEquivariant
      momentum := fun z hz ↦ by
        have hm := hSolCap.momentum z hz
        rw [hEllZero, zero_smul, add_zero] at hm
        exact hm
      incompressible := hSolCap.incompressible
      traction := fun z hz ↦ hSolCap.traction z hz
      axialNormalization := hSolCap.axialIntegral }

end StokesPullEquivalence

/-! ### 3. Global graph velocity, `u₀_z ∈ c^{2,ν}`, and linearized Stokes mobility -/

section GlobalVelocityAndLinearizedBridge

open AppA.Lemma05ClosedPatchAlgebra
open AppA.Lemma05Statement (HolderBudget LittleTop)
open scoped ContDiff BigOperators ENNReal InnerProductSpace

private theorem norm_iteratedFDeriv_real_eq_abs {k : ℕ} (f : ℝ → ℝ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k f x‖ = |iteratedDeriv k f x| := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  apply le_antisymm
  · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
    intro m
    have hm : m = fun i ↦ m i • (1 : ℝ) :=
      funext fun i ↦ ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
    conv_lhs => rw [hm]
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    simp only [Real.norm_eq_abs, le_rfl]
  · simpa only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k f x).le_opNorm (fun _ ↦ (1 : ℝ))

private theorem norm_iteratedFDeriv_real_sub_eq_abs {k : ℕ} (f : ℝ → ℝ) (x y : ℝ) :
    ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ = |iteratedDeriv k f x - iteratedDeriv k f y| := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  apply le_antisymm
  · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
    intro m
    have hm : m = fun i ↦ m i • (1 : ℝ) :=
      funext fun i ↦ ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
    conv_lhs => rw [hm, sub_apply]
    rw [ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ,
      ← smul_sub, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    simp only [Real.norm_eq_abs, le_rfl]
  · simpa only [← sub_apply, Real.norm_eq_abs, abs_one,
      Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y).le_opNorm (fun _ ↦ (1 : ℝ))

private def closedPatchJetsOfHolder1 {L : ℝ} {ν : ℝ} (f : HolderProfile L 1 ν) :
    ClosedPatchJets (univ : Set ℝ) (liftCircle L f) 1 where
  isOpen := isOpen_univ
  contDiffOn := f.property.1.contDiffOn
  jet := fun j x ↦ if j ≤ 1 then iteratedFDeriv ℝ j (liftCircle L f) x else 0
  agree := fun j hj x _ ↦ by
    simp only [hj, ↓reduceIte, iteratedFDerivWithin_univ]
  continuous := fun j hj ↦ by
    rw [closure_univ]
    simp only [hj, ↓reduceIte]
    exact (f.property.1.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn

private theorem holderBudget_closedPatchJetsOfHolder1 {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (f : HolderProfile L 1 ν) :
    HolderBudget (closedPatchJetsOfHolder1 f) ν (3 * ‖f‖) := by
  refine ⟨fun _ ↦ ‖f‖, ‖f‖, ⟨fun _ _ ↦ norm_nonneg f, norm_nonneg f, fun j hj x _ ↦ ?_,
      fun x _ y _ _ ↦ ?_⟩, ?_⟩
  · simp only [closedPatchJetsOfHolder1, hj, ↓reduceIte, norm_iteratedFDeriv_real_eq_abs]
    have hJet := abs_circleJet_le_norm f hj x
    exact hJet
  · simp only [closedPatchJetsOfHolder1, le_rfl, ↓reduceIte, norm_iteratedFDeriv_real_sub_eq_abs]
    have hSub := abs_circleJet_sub_le_norm f x y
    change |iteratedDeriv 1 (liftCircle L f) x - iteratedDeriv 1 (liftCircle L f) y| ≤
      ‖f‖ * dist (x : AddCircle L) (y : AddCircle L) ^ ν at hSub
    have hDist : dist (x : AddCircle L) (y : AddCircle L) ≤ dist x y := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.dist_eq]
      exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
        (m := x - y)).trans_eq (Real.norm_eq_abs _)
    exact hSub.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg f))
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; exact le_of_eq (by ring)

private def cosSinVec (p : ℝ × ℝ) : Cartesian := !₂[Real.cos p.1, Real.sin p.1, 0]

private theorem contDiff_cosSinVec : ContDiff ℝ 2 cosSinVec := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.contDiff.of_le
    le_top |>.comp ?_
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact (Real.contDiff_cos.comp contDiff_fst).of_le le_top
  · exact (Real.contDiff_sin.comp contDiff_fst).of_le le_top
  · exact contDiff_const

private def closedPatchJets_cosSinVec : ClosedPatchJets (univ : Set (ℝ × ℝ)) cosSinVec 1 where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_cosSinVec.of_le (by norm_num)).contDiffOn
  jet := fun j p ↦ if j ≤ 1 then iteratedFDeriv ℝ j cosSinVec p else 0
  agree := fun j hj p _ ↦ by simp only [hj, ↓reduceIte, iteratedFDerivWithin_univ]
  continuous := fun j hj ↦ by
    rw [closure_univ]
    simp only [hj, ↓reduceIte]
    exact (contDiff_cosSinVec.continuous_iteratedFDeriv (by exact_mod_cast (hj.trans (by omega : 1 ≤ 2)))).continuousOn

private theorem holderBudget_cosSinVec {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderBudget closedPatchJets_cosSinVec ν 8 := by
  let toCart : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let df : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] Cartesian := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[-Real.sin p.1, Real.cos p.1, 0] : Cartesian)
  let d2f : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[-Real.cos p.1, -Real.sin p.1, 0] : Cartesian))
  have hDiff : ∀ p : ℝ × ℝ, HasFDerivAt cosSinVec (df p) p := fun p ↦ by
    have hRaw : HasFDerivAt (fun q : ℝ × ℝ ↦ ![Real.cos q.1, Real.sin q.1, (0 : ℝ)])
        (ContinuousLinearMap.pi
          ![(-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ,
            (Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ, 0]) p := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      · exact (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      · exact hasFDerivAt_const _ _
    refine (toCart.hasFDerivAt.comp p hRaw).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dθ, dz⟩ ↦ ?_
    apply PiLp.ext; intro i
    fin_cases i
    · simp [toCart, df]; ring
    · simp [toCart, df]; ring
    · simp [toCart, df]
  have hDiff2 : ∀ p : ℝ × ℝ, HasFDerivAt df (d2f p) p := fun p ↦ by
    let mkFst : Cartesian →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
          map_add' := fun v₁ v₂ ↦ by apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩; exact smul_add dθ v₁ v₂
          map_smul' := fun r v ↦ by
            apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩
            change dθ • (r • v) = r • (dθ • v); exact smul_comm dθ r v }
        1
        (fun v ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
          change ‖x.1 • v‖ ≤ ‖v‖ * ‖x‖
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right ((Real.norm_eq_abs x.1).symm.trans_le (norm_fst_le x))
            (norm_nonneg v)).trans_eq (mul_comm _ _))
    have hVec : HasFDerivAt (fun q : ℝ × ℝ ↦ (!₂[-Real.sin q.1, Real.cos q.1, 0] : Cartesian))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[-Real.cos p.1, -Real.sin p.1, 0] : Cartesian)) p := by
      have hRaw : HasFDerivAt (fun q : ℝ × ℝ ↦ ![-Real.sin q.1, Real.cos q.1, (0 : ℝ)])
          (ContinuousLinearMap.pi
            ![(-Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ,
              (-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ, 0]) p := by
        refine hasFDerivAt_pi.mpr fun i ↦ ?_
        fin_cases i
        · exact ((Real.hasDerivAt_sin p.1).neg.congr_deriv (by ring)).comp_hasFDerivAt p
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        · exact ((Real.hasDerivAt_cos p.1).congr_deriv (by ring)).comp_hasFDerivAt p
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        · exact hasFDerivAt_const _ _
      refine (toCart.hasFDerivAt.comp p hRaw).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dθ, dz⟩ ↦ ?_
      apply PiLp.ext; intro i
      fin_cases i
      · simp [toCart]; ring
      · simp [toCart]; ring
      · simp [toCart]
    refine (mkFst.hasFDerivAt.comp p hVec).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun x ↦ ?_
    apply PiLp.ext; intro i
    simp [mkFst, d2f]
  have hNorm1 : ∀ θ : ℝ, ‖(!₂[Real.cos θ, Real.sin θ, 0] : Cartesian)‖ = 1 := fun θ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [Real.cos_sq_add_sin_sq]
  have hNorm1' : ∀ θ : ℝ, ‖(!₂[-Real.sin θ, Real.cos θ, 0] : Cartesian)‖ = 1 := fun θ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [Real.sin_sq_add_cos_sq]
  have hNorm2 : ∀ θ : ℝ, ‖(!₂[-Real.cos θ, -Real.sin θ, 0] : Cartesian)‖ = 1 := fun θ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [Real.cos_sq_add_sin_sq]
  have hDf_bd : ∀ p : ℝ × ℝ, ‖df p‖ ≤ 1 := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖v.1 • (!₂[-Real.sin p.1, Real.cos p.1, 0] : Cartesian)‖ ≤ 1 * ‖v‖
    rw [one_mul, norm_smul, hNorm1', mul_one, Real.norm_eq_abs]
    exact (Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v)
  have hD2f_bd : ∀ p : ℝ × ℝ, ‖d2f p‖ ≤ 1 := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg v)) fun w ↦ ?_
    dsimp only [d2f]
    change ‖v.1 • (w.1 • (!₂[-Real.cos p.1, -Real.sin p.1, 0] : Cartesian))‖ ≤ 1 * ‖v‖ * ‖w‖
    rw [one_mul, norm_smul, norm_smul, hNorm2, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hv := (Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v)
    have hw := (Real.norm_eq_abs w.1).symm.trans_le (norm_fst_le w)
    exact mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)
  have hDf_lip : ∀ p q : ℝ × ℝ, ‖df p - df q‖ ≤ 1 * dist p q := fun p q ↦ by
    rw [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun r _ ↦ (hDiff2 r).differentiableAt)
      (fun r _ ↦ by rw [(hDiff2 r).fderiv]; exact hD2f_bd r) convex_univ (mem_univ q) (mem_univ p)
  have hMin_rpow : ∀ d : ℝ, 0 ≤ d → min 1 d ≤ d ^ ν := fun d hd ↦ by
    rcases le_total d 1 with hd1 | hd1
    · rw [min_eq_right hd1]
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simpa using Real.rpow_nonneg le_rfl ν
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hν₁
    · rw [min_eq_left hd1]; exact Real.one_le_rpow hd1 hν₀
  refine ⟨fun _ ↦ 2, 4, ⟨fun _ _ ↦ by positivity, by positivity, fun j hj p _ ↦ ?_,
      fun p _ q _ _ ↦ ?_⟩, ?_⟩
  · simp only [closedPatchJets_cosSinVec, hj, ↓reduceIte]
    cases j with
    | zero =>
      rw [show iteratedFDeriv ℝ 0 cosSinVec p = (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (cosSinVec p) from
        ContinuousMultilinearMap.ext fun _ ↦ rfl, LinearIsometryEquiv.norm_map]
      change ‖(!₂[Real.cos p.1, Real.sin p.1, 0] : Cartesian)‖ ≤ 2
      rw [hNorm1]; norm_num
    | succ j =>
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show iteratedFDeriv ℝ 1 cosSinVec p =
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p) from
        by ext v; simp [iteratedFDeriv_one_apply, (hDiff p).fderiv], LinearIsometryEquiv.norm_map]
      exact (hDf_bd p).trans (by norm_num)
  · simp only [closedPatchJets_cosSinVec, le_rfl, ↓reduceIte]
    have hEq (r : ℝ × ℝ) : iteratedFDeriv ℝ 1 cosSinVec r =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df r) := by
      ext v; simp [iteratedFDeriv_one_apply, (hDiff r).fderiv]
    rw [hEq p, hEq q, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have h1 : ‖df p - df q‖ ≤ 2 * min 1 (dist p q) := by
      rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
      refine le_min ?_ ?_
      · exact (norm_sub_le _ _).trans (add_le_add (hDf_bd p) (hDf_bd q) |>.trans_eq (by norm_num))
      · exact (hDf_lip p q).trans (by linarith [dist_nonneg (x := p) (y := q)])
    exact h1.trans (by
      calc 2 * min 1 (dist p q) ≤ 2 * dist p q ^ ν :=
            mul_le_mul_of_nonneg_left (hMin_rpow _ dist_nonneg) zero_le_two
        _ ≤ 4 * dist p q ^ ν := by gcongr; norm_num)
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num

private def closedPatchJetsPrecompSnd {L : ℝ} {ν : ℝ} (f : HolderProfile L 1 ν) :
    ClosedPatchJets (univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ ↦ liftCircle L f p.2) 1 where
  isOpen := isOpen_univ
  contDiffOn := (f.property.1.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).contDiffOn
  jet := fun j p ↦
    if j ≤ 1 then iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ liftCircle L f q.2) p else 0
  agree := fun j hj p _ ↦ by
    simp only [hj, ↓reduceIte, iteratedFDerivWithin_univ]
  continuous := fun j hj ↦ by
    rw [closure_univ]
    simp only [hj, ↓reduceIte]
    exact ((f.property.1.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).continuous_iteratedFDeriv
      (by exact_mod_cast hj)).continuousOn

private theorem holderBudget_closedPatchJetsPrecompSnd {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (f : HolderProfile L 1 ν) :
    HolderBudget (closedPatchJetsPrecompSnd f) ν (3 * ‖f‖) := by
  let sndC : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hSndNorm : ‖sndC‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul]; exact norm_snd_le p
  have hDiff : ∀ p : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ ↦ liftCircle L f q.2) (deriv (liftCircle L f) p.2 • sndC) p :=
    fun p ↦ by
      have hf := (f.property.1.differentiable (by norm_num) p.2).hasDerivAt
      exact hf.comp_hasFDerivAt p sndC.hasFDerivAt
  refine ⟨fun _ ↦ ‖f‖, ‖f‖, ⟨fun _ _ ↦ norm_nonneg f, norm_nonneg f, fun j hj p _ ↦ ?_,
      fun p _ q _ _ ↦ ?_⟩, ?_⟩
  · simp only [closedPatchJetsPrecompSnd, hj, ↓reduceIte]
    cases j with
    | zero =>
      rw [show iteratedFDeriv ℝ 0 (fun r : ℝ × ℝ ↦ liftCircle L f r.2) p =
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm (liftCircle L f p.2) from
        ContinuousMultilinearMap.ext fun _ ↦ rfl, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      simpa only [circleJet, iteratedDeriv_zero] using abs_circleJet_le_norm f (by omega : 0 ≤ 1) p.2
    | succ j =>
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show iteratedFDeriv ℝ 1 (fun r : ℝ × ℝ ↦ liftCircle L f r.2) p =
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm (deriv (liftCircle L f) p.2 • sndC) from
        by ext v; simp [iteratedFDeriv_one_apply, (hDiff p).fderiv], LinearIsometryEquiv.norm_map]
      calc ‖deriv (liftCircle L f) p.2 • sndC‖
          = ‖deriv (liftCircle L f) p.2‖ * ‖sndC‖ := norm_smul _ _
        _ ≤ |deriv (liftCircle L f) p.2| * 1 :=
            mul_le_mul_of_nonneg_left hSndNorm (abs_nonneg _)
        _ ≤ ‖f‖ * 1 := by
            gcongr
            simpa only [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm f (by omega : 1 ≤ 1) p.2
        _ = ‖f‖ := mul_one _
  · simp only [closedPatchJetsPrecompSnd, le_rfl, ↓reduceIte]
    have hEq (r : ℝ × ℝ) : iteratedFDeriv ℝ 1 (fun s : ℝ × ℝ ↦ liftCircle L f s.2) r =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm (deriv (liftCircle L f) r.2 • sndC) := by
      ext v; simp [iteratedFDeriv_one_apply, (hDiff r).fderiv]
    rw [hEq p, hEq q, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, ← sub_smul]
    calc ‖(deriv (liftCircle L f) p.2 - deriv (liftCircle L f) q.2) • sndC‖
        = ‖deriv (liftCircle L f) p.2 - deriv (liftCircle L f) q.2‖ * ‖sndC‖ := norm_smul _ _
      _ ≤ |deriv (liftCircle L f) p.2 - deriv (liftCircle L f) q.2| * 1 :=
          mul_le_mul_of_nonneg_left hSndNorm (abs_nonneg _)
      _ = |iteratedDeriv 1 (liftCircle L f) p.2 - iteratedDeriv 1 (liftCircle L f) q.2| := by
          rw [mul_one, iteratedDeriv_one]
      _ ≤ ‖f‖ * dist (p.2 : AddCircle L) (q.2 : AddCircle L) ^ ν :=
          abs_circleJet_sub_le_norm f p.2 q.2
      _ ≤ ‖f‖ * dist p q ^ ν := by
          have hDist : dist (p.2 : AddCircle L) (q.2 : AddCircle L) ≤ dist p q := by
            calc dist (p.2 : AddCircle L) (q.2 : AddCircle L)
                ≤ |p.2 - q.2| := by
                  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
                  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
                    (m := p.2 - q.2)).trans_eq (Real.norm_eq_abs _)
              _ = ‖p.2 - q.2‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖p - q‖ := norm_snd_le (p - q)
              _ = dist p q := (dist_eq_norm p q).symm
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg f)
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; exact le_of_eq (by ring)

/-- Quantitative `wallHolderNorm` bound for `wallFieldOfProfile L w` in terms of `‖w‖`. -/
theorem wallHolderNorm_wallFieldOfProfile_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ C_wall ≥ 0, ∀ w : WallProfile L ν,
      Lemma02Statement.HasWallHolder L h 1 ν (wallFieldOfProfile L w) ∧
      Lemma02Statement.wallHolderNorm L h 1 ν (wallFieldOfProfile L w) ≤ C_wall * ‖w‖ := by
  obtain ⟨Cbil, hCbil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) 1
  let Bsmul : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hBsmul : ∀ (r : ℝ) (v : Cartesian), ‖Bsmul r v‖ ≤ 1 * ‖r‖ * ‖v‖ := fun r v ↦ by
    change ‖r • v‖ ≤ 1 * ‖r‖ * ‖v‖
    rw [one_mul, norm_smul]
  let sndC : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let e2CLM : ℝ →L[ℝ] Cartesian := (1 : ℝ →L[ℝ] ℝ).smulRight (!₂[(0 : ℝ), 0, 1] : Cartesian)
  have he2Norm : ‖e2CLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
    change ‖r • (!₂[(0 : ℝ), 0, 1] : Cartesian)‖ ≤ 1 * ‖r‖
    have hE2 : ‖(!₂[(0 : ℝ), 0, 1] : Cartesian)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    rw [one_mul, norm_smul, hE2, mul_one]
  let C_wall : ℝ := Cbil * 1 * (3 * 1) * 8 + 1 * 3
  refine ⟨C_wall, by positivity, fun w ↦ ?_⟩
  let J1_snd := closedPatchJetsPrecompSnd w.1
  have hB1_snd := holderBudget_closedPatchJetsPrecompSnd hν₀ w.1
  obtain ⟨Jterm1, hBterm1⟩ := hBil Bsmul 1 zero_le_one hBsmul convex_univ J1_snd
    closedPatchJets_cosSinVec hν₀ hν₁ hB1_snd (holderBudget_cosSinVec hν₀ hν₁)
  let J2_snd := closedPatchJetsPrecompSnd w.2
  have hB2_snd := holderBudget_closedPatchJetsPrecompSnd hν₀ w.2
  let Jterm2 := closedPatchJetsCompCLM e2CLM J2_snd
  have hBterm2 := holderBudget_closedPatchJetsCompCLM e2CLM hB2_snd
  let Jsum := closedPatchJetsAdd Jterm1 Jterm2
  have hBsum := holderBudget_closedPatchJetsAdd hBterm1 hBterm2
  have hEqWall : EqOn (fun p : ℝ × ℝ ↦
      Bsmul (liftCircle L w.1 (sndC p)) (cosSinVec p) + e2CLM (liftCircle L w.2 (sndC p)))
      (Lemma02Statement.wallPullback L h (wallFieldOfProfile L w)) univ := fun p _ ↦ by
    rw [wallFieldOfProfile_wallPullback L h hp w p.1 p.2]
    ext i; fin_cases i <;> simp [Bsmul, sndC, cosSinVec, e2CLM]
  let Jwall := Jsum.transfer hEqWall
  obtain ⟨M, H, hBd, hSumBd⟩ := hBsum
  have hBd' : Jwall.HolderBound ν M H := ⟨hBd.M_nonneg, hBd.H_nonneg, hBd.jet_le, hBd.increment_le⟩
  refine ⟨⟨Jwall, M, H, hBd'⟩, ?_⟩
  rw [← Lemma02HolderBridge.wallHolderNorm_eq_holderNorm Jwall]
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  calc
    Jwall.holderNorm ν ≤ (∑ j ∈ Finset.range 2, M j) + H := hBd'.holderNorm_le
    _ ≤ Cbil * 1 * (3 * ‖w.1‖) * 8 + ‖e2CLM‖ * (3 * ‖w.2‖) := hSumBd
    _ ≤ Cbil * 1 * (3 * ‖w‖) * 8 + 1 * (3 * ‖w‖) := by
          have h1 : 0 ≤ Cbil := hCbil
          have h2 : 0 ≤ ‖w.1‖ := norm_nonneg _
          have h3 : 0 ≤ ‖w.2‖ := norm_nonneg _
          gcongr
    _ = C_wall * ‖w‖ := by dsimp [C_wall]; ring

private theorem wallTrace_contDiff2_lipschitz_of_holder3
    {L : ℝ} [Fact (0 < L)] (hL : 0 < L) {g : AddCircle L → ℝ}
    (hgSmooth : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g)) (hp : ∀ z : AddCircle L, 0 < g z)
    {ν : ℝ} {u₂ : Velocity L} (hu₂ : Lemma02Statement.HasClosedTubeHolder L g 3 ν u₂) :
    ContDiff ℝ (2 : ℕ) (fun z : ℝ ↦ liftField L u₂ (cylWallPt (liftCircle L g z) z)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ,
      ‖iteratedDeriv 2 (fun z : ℝ ↦ liftField L u₂ (cylWallPt (liftCircle L g z) z)) z₁ -
        iteratedDeriv 2 (fun z : ℝ ↦ liftField L u₂ (cylWallPt (liftCircle L g z) z)) z₂‖ ≤
        C * |z₁ - z₂| := by
  obtain ⟨Ju, hVal, M, H, hB⟩ := hu₂
  have hc0 : Continuous g := continuous_coinduced_dom.mpr hgSmooth.continuous
  have hOpen : IsOpen (liftedTube g) := isOpen_liftedTube hc0
  have hClEq : closure (liftedTube g) = liftedClosedTube g :=
    (Lemma02HolderBridge.liftedClosedTube_eq_closure hc0 hp).symm
  have hM1 : 0 ≤ M 1 := hB.M_nonneg 1 (by norm_num)
  have hM2 : 0 ≤ M 2 := hB.M_nonneg 2 (by norm_num)
  have hM3 : 0 ≤ M 3 := hB.M_nonneg 3 le_rfl
  let gLift : ℝ → ℝ := liftCircle L g
  have hPerG : Function.Periodic gLift L := liftCircle_periodic g
  have hPerD1 : Function.Periodic (deriv gLift) L := by
    intro z
    have hShift : (fun w ↦ gLift (w + L)) = gLift := funext hPerG
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD2 : Function.Periodic (deriv (deriv gLift)) L := by
    intro z
    have hShift : (fun w ↦ deriv gLift (w + L)) = deriv gLift := funext hPerD1
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hPerD3 : Function.Periodic (deriv (deriv (deriv gLift))) L := by
    intro z
    have hShift : (fun w ↦ deriv (deriv gLift) (w + L)) = deriv (deriv gLift) := funext hPerD2
    simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hShift) z
  have hgCD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv gLift) := (contDiff_infty_iff_deriv.mp hgSmooth).2
  have hgCD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv gLift)) := (contDiff_infty_iff_deriv.mp hgCD1).2
  have hgCD3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv gLift))) :=
    (contDiff_infty_iff_deriv.mp hgCD2).2
  obtain ⟨B1, hB1⟩ := (hPerD1.isBounded_of_continuous hL.ne' hgCD1.continuous).exists_norm_le
  obtain ⟨B2, hB2⟩ := (hPerD2.isBounded_of_continuous hL.ne' hgCD2.continuous).exists_norm_le
  obtain ⟨B3, hB3⟩ := (hPerD3.isBounded_of_continuous hL.ne' hgCD3.continuous).exists_norm_le
  let K1 : ℝ := max 0 B1 + 1
  let K2 : ℝ := max 0 B2
  let K3 : ℝ := max 0 B3
  have hK2 : ∀ z : ℝ, |deriv (deriv gLift) z| ≤ K2 := fun z ↦
    (hB2 _ (mem_range_self z)).trans (le_max_right _ _)
  have hK3 : ∀ z : ℝ, |deriv (deriv (deriv gLift)) z| ≤ K3 := fun z ↦
    (hB3 _ (mem_range_self z)).trans (le_max_right _ _)
  let γ : ℝ → ℝ → Cartesian := fun δ z ↦ cylWallPt ((1 - δ) * gLift z) z
  let γ' : ℝ → ℝ → Cartesian := fun δ z ↦ !₂[(1 - δ) * deriv gLift z, 0, 1]
  let γ'' : ℝ → ℝ → Cartesian := fun δ z ↦ !₂[(1 - δ) * deriv (deriv gLift) z, 0, 0]
  let γ''' : ℝ → ℝ → Cartesian := fun δ z ↦ !₂[(1 - δ) * deriv (deriv (deriv gLift)) z, 0, 0]
  have hγ_tube : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, γ δ z ∈ liftedTube g := by
    intro δ hδ0 hδ1 z
    have hPos : 0 < g (z : AddCircle L) := hp (z : AddCircle L)
    rw [mem_liftedTube_iff_definingFunction_lt hp, tubeDefiningFunction, sub_neg]
    dsimp [γ, cylWallPt, gLift]
    rw [zero_pow two_ne_zero, add_zero, mul_pow]
    have hSq : (1 - δ) ^ 2 < 1 := by nlinarith
    have hPos' : 0 < liftCircle L g z := hPos
    nlinarith [sq_pos_of_pos hPos']
  have hγ_cl : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, γ δ z ∈ liftedClosedTube g := by
    intro δ hδ0 hδ1 z
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction, sub_nonpos]
    dsimp [γ, cylWallPt]
    rw [zero_pow two_ne_zero, add_zero, mul_pow]
    have hSq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (gLift z)]
  have hγ_cont : ∀ z : ℝ, Continuous (fun δ : ℝ ↦ γ δ z) := fun z ↦ by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ'_cont : ∀ z : ℝ, Continuous (fun δ : ℝ ↦ γ' δ z) := fun z ↦ by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ''_cont : ∀ z : ℝ, Continuous (fun δ : ℝ ↦ γ'' δ z) := fun z ↦ by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hγ'_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ' δ z‖ ≤ K1 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ']
    rw [zero_pow two_ne_zero, add_zero, one_pow]
    have hAbs : |(1 - δ) * deriv gLift z| ≤ max 0 B1 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc (1 - δ) * |deriv gLift z| ≤ 1 * max 0 B1 :=
            mul_le_mul (by linarith) ((hB1 _ (mem_range_self z)).trans (le_max_right _ _))
              (abs_nonneg _) zero_le_one
        _ = max 0 B1 := one_mul _
    have hSq : ((1 - δ) * deriv gLift z) ^ 2 ≤ (max 0 B1) ^ 2 := by
      rw [← sq_abs ((1 - δ) * deriv gLift z)]
      exact sq_le_sq' (by linarith [abs_nonneg ((1 - δ) * deriv gLift z)]) hAbs
    dsimp [K1]; nlinarith [le_max_left (0 : ℝ) B1]
  have hγ''_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ'' δ z‖ ≤ K2 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_left _ _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ'']
    rw [zero_pow two_ne_zero, add_zero, add_zero, ← sq_abs ((1 - δ) * deriv (deriv gLift) z)]
    refine sq_le_sq' (by linarith [abs_nonneg ((1 - δ) * deriv (deriv gLift) z), le_max_left (0 : ℝ) B2]) ?_
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul (by linarith) (hK2 z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hγ'''_norm : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖γ''' δ z‖ ≤ K3 := by
    intro δ hδ0 hδ1 z
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_left _ _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    dsimp [γ''']
    rw [zero_pow two_ne_zero, add_zero, add_zero,
      ← sq_abs ((1 - δ) * deriv (deriv (deriv gLift)) z)]
    refine sq_le_sq'
      (by linarith [abs_nonneg ((1 - δ) * deriv (deriv (deriv gLift)) z), le_max_left (0 : ℝ) B3]) ?_
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul (by linarith) (hK3 z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hHasDeriv_γ : ∀ δ z, HasDerivAt (γ δ) (γ' δ z) z := fun δ z ↦ by
    have hPi : HasDerivAt (fun w ↦ ![(1 - δ) * gLift w, (0 : ℝ), w])
        ![(1 - δ) * deriv gLift z, 0, 1] z := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hgSmooth.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_id z
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  have hHasDeriv_γ' : ∀ δ z, HasDerivAt (γ' δ) (γ'' δ z) z := fun δ z ↦ by
    have hPi : HasDerivAt (fun w ↦ ![(1 - δ) * deriv gLift w, (0 : ℝ), 1])
        ![(1 - δ) * deriv (deriv gLift) z, 0, 0] z := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hgCD1.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 1
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  have hHasDeriv_γ'' : ∀ δ z, HasDerivAt (γ'' δ) (γ''' δ z) z := fun δ z ↦ by
    have hPi : HasDerivAt (fun w ↦ ![(1 - δ) * deriv (deriv gLift) w, (0 : ℝ), 0])
        ![(1 - δ) * deriv (deriv (deriv gLift)) z, 0, 0] z := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hgCD2.differentiable (by simp) z).hasDerivAt.const_mul (1 - δ)
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 0
    exact ((ContinuousLinearMap.hasFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp_hasDerivAt
      z hPi)
  let F₀ : ℝ → ℝ → Cartesian := fun δ z ↦ Ju.value (γ δ z)
  let F₁ : ℝ → ℝ → Cartesian := fun δ z ↦ Ju.jet 1 (γ δ z) ![γ' δ z]
  let F₂ : ℝ → ℝ → Cartesian := fun δ z ↦
    Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z] + Ju.jet 1 (γ δ z) ![γ'' δ z]
  let F₃ : ℝ → ℝ → Cartesian := fun δ z ↦
    Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] +
      Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z] +
      2 • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z] +
      Ju.jet 1 (γ δ z) ![γ''' δ z]
  let curry1 := (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
  let curry2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Cartesian) Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
  have hDF0 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₀ δ) (F₁ δ z) z := by
    intro δ hδ0 hδ1 z
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ0 := (hasFDerivWithinAt_jet Ju (by norm_num : 0 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hV0 : HasDerivAt (fun w ↦ Ju.jet 0 (γ δ w))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ Cartesian) Cartesian
          (Ju.jet 1 (γ δ z))) (γ' δ z)) z :=
      hJ0.comp_hasDerivAt z (hHasDeriv_γ δ z)
    let curry0 : SpatialJet Cartesian Cartesian 0 →L[ℝ] Cartesian :=
      (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).toContinuousLinearEquiv.toContinuousLinearMap
    have hF0eq : (fun w ↦ curry0 (Ju.jet 0 (γ δ w))) = F₀ δ := funext fun w ↦ by
      change Ju.jet 0 (γ δ w) 0 = Ju.jet 0 (γ δ w) Fin.elim0
      congr 1; ext i; exact i.elim0
    rw [← hF0eq]
    refine ((hasDerivAt_const z curry0).clm_apply hV0).congr_deriv ?_
    ext i; simp [F₁, curry0]
  have hHasDeriv_jet1_vec : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ (v : ℝ → Cartesian) (v' : Cartesian) (z : ℝ), HasDerivAt v v' z →
      HasDerivAt (fun w ↦ Ju.jet 1 (γ δ w) ![v w])
        (Ju.jet 2 (γ δ z) ![γ' δ z, v z] + Ju.jet 1 (γ δ z) ![v']) z := by
    intro δ hδ0 hδ1 v v' z hv
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ1 := (hasFDerivWithinAt_jet Ju (by norm_num : 1 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hJetComp : HasDerivAt (fun w ↦ Ju.jet 1 (γ δ w))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Cartesian) Cartesian
          (Ju.jet 2 (γ δ z)) (γ' δ z)) z :=
      hJ1.comp_hasDerivAt z (hHasDeriv_γ δ z)
    have hCLM : HasDerivAt (fun w ↦ curry1 (Ju.jet 1 (γ δ w)))
        (curry1 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Cartesian) Cartesian
          (Ju.jet 2 (γ δ z)) (γ' δ z))) z :=
      (ContinuousLinearMap.hasFDerivAt curry1).comp_hasDerivAt z hJetComp
    have hApp := hCLM.clm_apply hv
    have hAppEq : (fun w ↦ curry1 (Ju.jet 1 (γ δ w)) (v w)) =
        (fun w ↦ Ju.jet 1 (γ δ w) ![v w]) := funext fun w ↦ by
      change Ju.jet 1 (γ δ w) (fun _ ↦ v w) = Ju.jet 1 (γ δ w) ![v w]
      congr 1; ext j; fin_cases j; rfl
    rw [hAppEq] at hApp
    refine hApp.congr_deriv ?_
    change Ju.jet 2 (γ δ z) (Fin.cons (γ' δ z) (fun _ ↦ v z)) + Ju.jet 1 (γ δ z) (fun _ ↦ v') =
      Ju.jet 2 (γ δ z) ![γ' δ z, v z] + Ju.jet 1 (γ δ z) ![v']
    congr 1
    · congr 1; ext j; fin_cases j <;> rfl
    · congr 1; ext j; fin_cases j; rfl
  have hHasDeriv_jet2_vec : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ (v₁ v₂ : ℝ → Cartesian) (v₁' v₂' : Cartesian) (z : ℝ),
      HasDerivAt v₁ v₁' z → HasDerivAt v₂ v₂' z →
      HasDerivAt (fun w ↦ Ju.jet 2 (γ δ w) ![v₁ w, v₂ w])
        (Ju.jet 3 (γ δ z) ![γ' δ z, v₁ z, v₂ z] +
          Ju.jet 2 (γ δ z) ![v₁', v₂ z] +
          Ju.jet 2 (γ δ z) ![v₁ z, v₂']) z := by
    intro δ hδ0 hδ1 v₁ v₂ v₁' v₂' z hv₁ hv₂
    have hMem := hγ_tube hδ0 hδ1 z
    have hJ2 := (hasFDerivWithinAt_jet Ju (by norm_num : 2 + 1 ≤ 3) hMem).hasFDerivAt
      (hOpen.mem_nhds hMem)
    have hJetComp : HasDerivAt (fun w ↦ Ju.jet 2 (γ δ w))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z)) z :=
      hJ2.comp_hasDerivAt z (hHasDeriv_γ δ z)
    have hCurry2 : HasDerivAt (fun w ↦ curry2 (Ju.jet 2 (γ δ w)))
        (curry2 (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ Cartesian) Cartesian
          (Ju.jet 3 (γ δ z)) (γ' δ z))) z :=
      (ContinuousLinearMap.hasFDerivAt curry2).comp_hasDerivAt z hJetComp
    have hApp1 := hCurry2.clm_apply hv₁
    have hCurry1 := (ContinuousLinearMap.hasFDerivAt curry1).comp_hasDerivAt z hApp1
    have hApp2 := hCurry1.clm_apply hv₂
    have hAppEq : (fun w ↦ curry1 (curry2 (Ju.jet 2 (γ δ w)) (v₁ w)) (v₂ w)) =
        (fun w ↦ Ju.jet 2 (γ δ w) ![v₁ w, v₂ w]) := funext fun w ↦ by
      change Ju.jet 2 (γ δ w) (Fin.cons (v₁ w) (fun _ ↦ v₂ w)) = Ju.jet 2 (γ δ w) ![v₁ w, v₂ w]
      congr 1; ext j; fin_cases j <;> rfl
    have hApp2' := hApp2
    dsimp only [Function.comp_apply] at hApp2'
    rw [hAppEq] at hApp2'
    refine hApp2'.congr_deriv ?_
    rw [map_add, add_apply]
    change Ju.jet 3 (γ δ z) (Fin.cons (γ' δ z) (Fin.cons (v₁ z) (fun _ ↦ v₂ z))) +
        Ju.jet 2 (γ δ z) (Fin.cons v₁' (fun _ ↦ v₂ z)) +
        Ju.jet 2 (γ δ z) (Fin.cons (v₁ z) (fun _ ↦ v₂')) =
      Ju.jet 3 (γ δ z) ![γ' δ z, v₁ z, v₂ z] +
        Ju.jet 2 (γ δ z) ![v₁', v₂ z] +
        Ju.jet 2 (γ δ z) ![v₁ z, v₂']
    congr 1
    · congr 1
      · congr 1; ext j; fin_cases j <;> rfl
      · congr 1; ext j; fin_cases j <;> rfl
    · congr 1; ext j; fin_cases j <;> rfl
  have hDF1 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₁ δ) (F₂ δ z) z :=
    fun {δ} hδ0 hδ1 z ↦ hHasDeriv_jet1_vec hδ0 hδ1 (γ' δ) (γ'' δ z) z (hHasDeriv_γ' δ z)
  have hDF2 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∀ z : ℝ, HasDerivAt (F₂ δ) (F₃ δ z) z := by
    intro δ hδ0 hδ1 z
    have hA := hHasDeriv_jet2_vec hδ0 hδ1 (γ' δ) (γ' δ) (γ'' δ z) (γ'' δ z) z
      (hHasDeriv_γ' δ z) (hHasDeriv_γ' δ z)
    have hB := hHasDeriv_jet1_vec hδ0 hδ1 (γ'' δ) (γ''' δ z) z (hHasDeriv_γ'' δ z)
    refine (hA.add hB).congr_deriv ?_
    dsimp [F₃]; rw [two_smul]; abel
  let C₃ : ℝ := M 3 * K1 ^ 3 + 3 * M 2 * K2 * K1 + M 1 * K3
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hF3_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₃ δ z‖ ≤ C₃ := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    have h3 : ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖ ≤ M 3 * K1 ^ 3 := by
      refine (Ju.jet 3 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 3 le_rfl (γ δ z) hMemCl
      have hk := hγ'_norm hδ0 hδ1 z
      have hK1_nn : 0 ≤ K1 := (norm_nonneg _).trans hk
      have hp3 : ∏ i : Fin 3, ‖![γ' δ z, γ' δ z, γ' δ z] i‖ ≤ K1 ^ 3 := by
        rw [Fin.prod_univ_three]; dsimp
        exact (mul_le_mul (mul_le_mul hk hk (norm_nonneg _) hK1_nn) hk
          (norm_nonneg _) (mul_nonneg hK1_nn hK1_nn)).trans_eq (by ring)
      exact mul_le_mul hj hp3 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM3
    have h2a : ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ ≤ M 2 * K2 * K1 := by
      refine (Ju.jet 2 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
      have hp2 : ∏ i : Fin 2, ‖![γ'' δ z, γ' δ z] i‖ ≤ K2 * K1 := by
        rw [Fin.prod_univ_two]
        exact mul_le_mul (hγ''_norm hδ0 hδ1 z) (hγ'_norm hδ0 hδ1 z) (norm_nonneg _) (le_max_left _ _)
      exact (mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM2).trans_eq (by ring)
    have h2b : ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ ≤ M 2 * K2 * K1 := by
      refine (Ju.jet 2 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
      have hp2 : ∏ i : Fin 2, ‖![γ' δ z, γ'' δ z] i‖ ≤ K1 * K2 := by
        rw [Fin.prod_univ_two]
        exact mul_le_mul (hγ'_norm hδ0 hδ1 z) (hγ''_norm hδ0 hδ1 z) (norm_nonneg _) (by positivity)
      exact (mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM2).trans_eq (by ring)
    have h1 : ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ ≤ M 1 * K3 := by
      refine (Ju.jet 1 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
      have hp1 : ∏ i : Fin 1, ‖![γ''' δ z] i‖ ≤ K3 := by
        rw [Fin.prod_univ_one]; exact hγ'''_norm hδ0 hδ1 z
      exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM1
    dsimp [F₃]
    have htri : ‖F₃ δ z‖ ≤
        ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖ +
        ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ +
        ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ +
        ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ := by
      dsimp [F₃]
      calc ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] + Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z] +
              2 • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z] + Ju.jet 1 (γ δ z) ![γ''' δ z]‖
          ≤ ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] + Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z] +
              2 • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ + ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ := norm_add_le _ _
        _ ≤ ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z] + Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ +
              ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ + ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ ‖Ju.jet 3 (γ δ z) ![γ' δ z, γ' δ z, γ' δ z]‖ + ‖Ju.jet 2 (γ δ z) ![γ'' δ z, γ' δ z]‖ +
              ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ + ‖Ju.jet 1 (γ δ z) ![γ''' δ z]‖ := by
              gcongr; exact norm_add_le _ _
    have h2sm : ‖(2 : ℕ) • Ju.jet 2 (γ δ z) ![γ' δ z, γ'' δ z]‖ ≤ 2 * (M 2 * K2 * K1) := by
      rw [two_nsmul]; exact (norm_add_le _ _).trans (by linarith [h2b])
    calc ‖F₃ δ z‖ ≤ M 3 * K1 ^ 3 + M 2 * K2 * K1 + 2 * (M 2 * K2 * K1) + M 1 * K3 := by
          linarith [htri, h3, h2a, h2sm, h1]
      _ = C₃ := by dsimp [C₃]; ring
  have hF1_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₁ δ z‖ ≤ M 1 * K1 := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    refine (Ju.jet 1 (γ δ z)).le_opNorm _ |>.trans ?_
    have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
    have hp1 : ∏ i : Fin 1, ‖![γ' δ z] i‖ ≤ K1 := by
      rw [Fin.prod_univ_one]; exact hγ'_norm hδ0 hδ1 z
    exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM1
  have hF2_bd : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ z : ℝ, ‖F₂ δ z‖ ≤ M 2 * K1 ^ 2 + M 1 * K2 := by
    intro δ hδ0 hδ1 z
    have hMemCl : γ δ z ∈ closure (liftedTube g) := hClEq ▸ hγ_cl hδ0 hδ1 z
    have h2 : ‖Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z]‖ ≤ M 2 * K1 ^ 2 := by
      refine (Ju.jet 2 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 2 (by norm_num) (γ δ z) hMemCl
      have hp2 : ∏ i : Fin 2, ‖![γ' δ z, γ' δ z] i‖ ≤ K1 ^ 2 := by
        rw [Fin.prod_univ_two, sq]
        exact mul_le_mul (hγ'_norm hδ0 hδ1 z) (hγ'_norm hδ0 hδ1 z) (norm_nonneg _) (by positivity)
      exact mul_le_mul hj hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM2
    have h1 : ‖Ju.jet 1 (γ δ z) ![γ'' δ z]‖ ≤ M 1 * K2 := by
      refine (Ju.jet 1 (γ δ z)).le_opNorm _ |>.trans ?_
      have hj := hB.jet_le 1 (by norm_num) (γ δ z) hMemCl
      have hp1 : ∏ i : Fin 1, ‖![γ'' δ z] i‖ ≤ K2 := by
        rw [Fin.prod_univ_one]; exact hγ''_norm hδ0 hδ1 z
      exact mul_le_mul hj hp1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM1
    exact (norm_add_le _ _).trans (add_le_add h2 h1)
  have hTend_γ : ∀ z : ℝ, Tendsto (fun δ ↦ γ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (γ 0 z)) :=
    fun z ↦ (hγ_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTend_γ_within : ∀ z : ℝ,
      Tendsto (fun δ ↦ γ δ z) (𝓝[>] (0 : ℝ)) (𝓝[liftedClosedTube g] (γ 0 z)) := fun z ↦ by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hTend_γ z, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    exact hγ_cl hδ.1.le hδ.2 z
  have hContJ0 : ContinuousOn Ju.value (liftedClosedTube g) :=
    closedPatchJets_value_continuousOn Ju |>.mono hClEq.ge
  have hContJ1 : ContinuousOn (Ju.jet 1) (liftedClosedTube g) :=
    (Ju.continuous 1 (by norm_num)).mono hClEq.ge
  have hContJ2 : ContinuousOn (Ju.jet 2) (liftedClosedTube g) :=
    (Ju.continuous 2 (by norm_num)).mono hClEq.ge
  have hTend_F0 : ∀ z : ℝ, Tendsto (fun δ ↦ F₀ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ 0 z)) :=
    fun z ↦ (hContJ0.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
      (hTend_γ_within z)
  have hF1_eval : ∀ δ z, F₁ δ z = curry1 (Ju.jet 1 (γ δ z)) (γ' δ z) := fun δ z ↦ by
    change Ju.jet 1 (γ δ z) ![γ' δ z] = Ju.jet 1 (γ δ z) (fun _ ↦ γ' δ z)
    congr 1; ext j; fin_cases j; rfl
  have hF2_eval : ∀ δ z, F₂ δ z =
      curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (γ' δ z) + curry1 (Ju.jet 1 (γ δ z)) (γ'' δ z) :=
    fun δ z ↦ by
      change Ju.jet 2 (γ δ z) ![γ' δ z, γ' δ z] + Ju.jet 1 (γ δ z) ![γ'' δ z] =
        Ju.jet 2 (γ δ z) (Fin.cons (γ' δ z) (fun _ ↦ γ' δ z)) + Ju.jet 1 (γ δ z) (fun _ ↦ γ'' δ z)
      congr 1
      · congr 1; ext j; fin_cases j <;> rfl
      · congr 1; ext j; fin_cases j; rfl
  have hTend_F1 : ∀ z : ℝ, Tendsto (fun δ ↦ F₁ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₁ 0 z)) := fun z ↦ by
    simp_rw [hF1_eval]
    have hJ : Tendsto (fun δ ↦ curry1 (Ju.jet 1 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (Ju.jet 1 (γ 0 z)))) :=
      (curry1.continuous.tendsto _).comp
        ((hContJ1.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    exact ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto).comp
      (hJ.prodMk_nhds ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  let eval₁ := curry1
  let eval₂_1 : SpatialJet Cartesian Cartesian 2 →L[ℝ] Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ((ContinuousLinearMap.compL ℝ Cartesian (SpatialJet Cartesian Cartesian 1)
      (Cartesian →L[ℝ] Cartesian)) curry1).comp curry2
  have hTendCLM : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : ℝ → X →L[ℝ] Y} {L₀ : X →L[ℝ] Y} {x : ℝ → X} {x₀ : X} {s : Filter ℝ},
      Tendsto F s (𝓝 L₀) → Tendsto x s (𝓝 x₀) → Tendsto (fun t ↦ F t (x t)) s (𝓝 (L₀ x₀)) :=
    fun hF hx ↦ ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto).comp
      (hF.prodMk_nhds hx)
  have hTend_F2 : ∀ z : ℝ, Tendsto (fun δ ↦ F₂ δ z) (𝓝[>] (0 : ℝ)) (𝓝 (F₂ 0 z)) := fun z ↦ by
    simp_rw [hF2_eval]
    have hJ2 : Tendsto (fun δ ↦ curry2 (Ju.jet 2 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry2 (Ju.jet 2 (γ 0 z)))) :=
      (curry2.continuous.tendsto _).comp
        ((hContJ2.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    have hJ1 : Tendsto (fun δ ↦ curry1 (Ju.jet 1 (γ δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (Ju.jet 1 (γ 0 z)))) :=
      (curry1.continuous.tendsto _).comp
        ((hContJ1.continuousWithinAt (hγ_cl le_rfl (by norm_num) z)).tendsto.comp
          (hTend_γ_within z))
    have hA1 : Tendsto (fun δ ↦ curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z))) :=
      hTendCLM hJ2 ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hA2 : Tendsto (fun δ ↦ curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z))) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z)))) :=
      (curry1.continuous.tendsto _).comp hA1
    have hA : Tendsto (fun δ ↦ curry1 (curry2 (Ju.jet 2 (γ δ z)) (γ' δ z)) (γ' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (curry2 (Ju.jet 2 (γ 0 z)) (γ' 0 z)) (γ' 0 z))) :=
      hTendCLM hA2 ((hγ'_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hB' : Tendsto (fun δ ↦ curry1 (Ju.jet 1 (γ δ z)) (γ'' δ z)) (𝓝[>] (0 : ℝ))
        (𝓝 (curry1 (Ju.jet 1 (γ 0 z)) (γ'' 0 z))) :=
      hTendCLM hJ1 ((hγ''_cont z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact hA.add hB'
  have hCont_γ0 : Continuous (γ 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgSmooth.continuous
    · exact continuous_const
    · exact continuous_id
  have hCont_γ'0 : Continuous (γ' 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgCD1.continuous
    · exact continuous_const
    · exact continuous_const
  have hCont_γ''0 : Continuous (γ'' 0) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul hgCD2.continuous
    · exact continuous_const
    · exact continuous_const
  have hCont_F1_0 : Continuous (F₁ 0) := by
    have hEq : F₁ 0 = fun z ↦ eval₁ (Ju.jet 1 (γ 0 z)) (γ' 0 z) := funext (hF1_eval 0)
    rw [hEq]
    have hJ1 : Continuous (fun z ↦ Ju.jet 1 (γ 0 z)) :=
      hContJ1.comp_continuous hCont_γ0 fun z ↦ hγ_cl le_rfl (by norm_num) z
    exact (eval₁.continuous.comp hJ1).clm_apply hCont_γ'0
  have hCont_F2_0 : Continuous (F₂ 0) := by
    have hEq : F₂ 0 = fun z ↦
        eval₂_1 (Ju.jet 2 (γ 0 z)) (γ' 0 z) (γ' 0 z) + eval₁ (Ju.jet 1 (γ 0 z)) (γ'' 0 z) :=
      funext (hF2_eval 0)
    rw [hEq]
    have hJ2 : Continuous (fun z ↦ Ju.jet 2 (γ 0 z)) :=
      hContJ2.comp_continuous hCont_γ0 fun z ↦ hγ_cl le_rfl (by norm_num) z
    have hJ1 : Continuous (fun z ↦ Ju.jet 1 (γ 0 z)) :=
      hContJ1.comp_continuous hCont_γ0 fun z ↦ hγ_cl le_rfl (by norm_num) z
    exact (((eval₂_1.continuous.comp hJ2).clm_apply hCont_γ'0).clm_apply hCont_γ'0).add
      ((eval₁.continuous.comp hJ1).clm_apply hCont_γ''0)
  have hCont_F1_δ : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → Continuous (F₁ δ) := fun hδ0 hδ1 ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hDF1 hδ0 hδ1 z).continuousAt
  have hCont_F2_δ : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → Continuous (F₂ δ) := fun hδ0 hδ1 ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hDF2 hδ0 hδ1 z).continuousAt
  have hFTC0 : ∀ a b : ℝ, ∫ t in a..b, F₁ 0 t = F₀ 0 b - F₀ 0 a := fun a b ↦ by
    have hMeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F₁ δ) (volume.restrict (uIoc a b)) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact (hCont_F1_δ hδ.1 hδ.2).aestronglyMeasurable
    have hDom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume, t ∈ uIoc a b → ‖F₁ δ t‖ ≤ M 1 * K1 := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact Eventually.of_forall fun t _ ↦ hF1_bd hδ.1.le hδ.2 t
    have hTendInt : Tendsto (fun δ ↦ ∫ t in a..b, F₁ δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in a..b, F₁ 0 t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M 1 * K1) hMeas hDom intervalIntegrable_const
        (Eventually.of_forall fun t _ ↦ hTend_F1 t)
    have hTendRHS : Tendsto (fun δ ↦ F₀ δ b - F₀ δ a) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ 0 b - F₀ 0 a)) :=
      (hTend_F0 b).sub (hTend_F0 a)
    have hEq_ev : (fun δ ↦ ∫ t in a..b, F₁ δ t) =ᶠ[𝓝[>] (0 : ℝ)] (fun δ ↦ F₀ δ b - F₀ δ a) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDF0 hδ.1 hδ.2 t)
        ((hCont_F1_δ hδ.1 hδ.2).intervalIntegrable a b)
    exact tendsto_nhds_unique (hTendInt.congr' hEq_ev) hTendRHS
  have hFTC1 : ∀ a b : ℝ, ∫ t in a..b, F₂ 0 t = F₁ 0 b - F₁ 0 a := fun a b ↦ by
    have hMeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F₂ δ) (volume.restrict (uIoc a b)) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact (hCont_F2_δ hδ.1 hδ.2).aestronglyMeasurable
    have hDom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume, t ∈ uIoc a b →
        ‖F₂ δ t‖ ≤ M 2 * K1 ^ 2 + M 1 * K2 := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact Eventually.of_forall fun t _ ↦ hF2_bd hδ.1.le hδ.2 t
    have hTendInt : Tendsto (fun δ ↦ ∫ t in a..b, F₂ δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in a..b, F₂ 0 t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M 2 * K1 ^ 2 + M 1 * K2) hMeas hDom intervalIntegrable_const
        (Eventually.of_forall fun t _ ↦ hTend_F2 t)
    have hTendRHS : Tendsto (fun δ ↦ F₁ δ b - F₁ δ a) (𝓝[>] (0 : ℝ)) (𝓝 (F₁ 0 b - F₁ 0 a)) :=
      (hTend_F1 b).sub (hTend_F1 a)
    have hEq_ev : (fun δ ↦ ∫ t in a..b, F₂ δ t) =ᶠ[𝓝[>] (0 : ℝ)] (fun δ ↦ F₁ δ b - F₁ δ a) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDF1 hδ.1 hδ.2 t)
        ((hCont_F2_δ hδ.1 hδ.2).intervalIntegrable a b)
    exact tendsto_nhds_unique (hTendInt.congr' hEq_ev) hTendRHS
  have hD0_0 : ∀ z : ℝ, HasDerivAt (F₀ 0) (F₁ 0 z) z := fun z ↦ by
    have hIntD := intervalIntegral.integral_hasDerivAt_right
      (hCont_F1_0.intervalIntegrable 0 z) (hCont_F1_0.stronglyMeasurableAtFilter _ _)
      hCont_F1_0.continuousAt
    have hEqFun : (fun b ↦ ∫ t in (0 : ℝ)..b, F₁ 0 t) = fun b ↦ F₀ 0 b - F₀ 0 0 := funext (hFTC0 0)
    rw [hEqFun] at hIntD
    simpa only [sub_add_cancel] using hIntD.add_const (F₀ 0 0)
  have hD1_0 : ∀ z : ℝ, HasDerivAt (F₁ 0) (F₂ 0 z) z := fun z ↦ by
    have hIntD := intervalIntegral.integral_hasDerivAt_right
      (hCont_F2_0.intervalIntegrable 0 z) (hCont_F2_0.stronglyMeasurableAtFilter _ _)
      hCont_F2_0.continuousAt
    have hEqFun : (fun b ↦ ∫ t in (0 : ℝ)..b, F₂ 0 t) = fun b ↦ F₁ 0 b - F₁ 0 0 := funext (hFTC1 0)
    rw [hEqFun] at hIntD
    simpa only [sub_add_cancel] using hIntD.add_const (F₁ 0 0)
  have hF2_lip_0 : ∀ z₁ z₂ : ℝ, ‖F₂ 0 z₁ - F₂ 0 z₂‖ ≤ C₃ * |z₁ - z₂| := fun z₁ z₂ ↦ by
    have hTendL : Tendsto (fun δ ↦ ‖F₂ δ z₁ - F₂ δ z₂‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖F₂ 0 z₁ - F₂ 0 z₂‖) :=
      ((hTend_F2 z₁).sub (hTend_F2 z₂)).norm
    have hBound_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖F₂ δ z₁ - F₂ δ z₂‖ ≤ C₃ * |z₁ - z₂| := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ (hDF2 hδ.1 hδ.2 w).differentiableAt)
        (fun w _ ↦ by rw [(hDF2 hδ.1 hδ.2 w).deriv]; exact hF3_bd hδ.1.le hδ.2 w)
        (mem_univ z₂) (mem_univ z₁)
      simpa only [Real.norm_eq_abs] using hmv
    exact le_of_tendsto hTendL hBound_ev
  have hF0_eq : (fun z : ℝ ↦ liftField L u₂ (cylWallPt (liftCircle L g z) z)) = F₀ 0 := funext fun z ↦ by
    have hMem := hγ_cl le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) z
    have hEq := hVal hMem
    simpa [F₀, γ, zero_sub, sub_zero, one_mul] using hEq.symm
  rw [hF0_eq]
  have hCD1 : ContDiff ℝ (1 : ℕ) (F₁ 0) :=
    contDiff_one_iff_deriv.mpr ⟨fun z ↦ (hD1_0 z).differentiableAt,
      hCont_F2_0.congr fun z ↦ (hD1_0 z).deriv.symm⟩
  have hCD2 : ContDiff ℝ (2 : ℕ) (F₀ 0) := by
    rw [show ((2 : ℕ) : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun z ↦ (hD0_0 z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (F₀ 0) = F₁ 0 from funext fun z ↦ (hD0_0 z).deriv]
    exact hCD1
  have hIter2 : iteratedDeriv 2 (F₀ 0) = F₂ 0 := by
    ext z
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (F₀ 0) = F₁ 0 from funext fun w ↦ (hD0_0 w).deriv, (hD1_0 z).deriv]
  refine ⟨hCD2, C₃, hC₃_nn, fun z₁ z₂ ↦ ?_⟩
  rw [hIter2]
  exact hF2_lip_0 z₁ z₂

private theorem mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2_bridge
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {w : HolderProfile L 2 ν}
    {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z₁ z₂ : ℝ, |iteratedDeriv 2 (liftCircle L w) z₁ -
      iteratedDeriv 2 (liftCircle L w) z₂| ≤ C * |z₁ - z₂|) :
    w ∈ closure (smoothHolderProfiles L 2 ν) := by
  let J : ClosedPatchJets (univ : Set ℝ) (liftCircle L w) 2 :=
    { isOpen := isOpen_univ
      contDiffOn := w.property.1.contDiffOn
      jet := fun j x ↦ if j ≤ 2 then iteratedFDeriv ℝ j (liftCircle L w) x else 0
      agree := fun j hj x _ ↦ by simp only [hj, ↓reduceIte, iteratedFDerivWithin_univ]
      continuous := fun j hj ↦ by
        rw [closure_univ]
        simp only [hj, ↓reduceIte]
        exact (w.property.1.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  let B : ℝ := 4 * ‖w‖
  have hJ : HolderBudget J ν B := by
    refine ⟨fun _ ↦ ‖w‖, ‖w‖, ⟨fun _ _ ↦ norm_nonneg w, norm_nonneg w, fun j hj x _ ↦ ?_,
        fun x _ y _ _ ↦ ?_⟩, ?_⟩
    · simp only [J, hj, ↓reduceIte, norm_iteratedFDeriv_real_eq_abs]
      exact abs_circleJet_le_norm w hj x
    · simp only [J, le_rfl, ↓reduceIte, norm_iteratedFDeriv_real_sub_eq_abs]
      have hSub := abs_circleJet_sub_le_norm w x y
      change |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y| ≤
        ‖w‖ * dist (x : AddCircle L) (y : AddCircle L) ^ ν at hSub
      have hDist : dist (x : AddCircle L) (y : AddCircle L) ≤ dist x y := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.dist_eq]
        exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
          (m := x - y)).trans_eq (Real.norm_eq_abs _)
      exact hSub.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hν₀.le) (norm_nonneg w))
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; dsimp [B]; exact le_of_eq (by ring)
  have hLittle : LittleTop J ν := by
    intro ε hε
    let δ : ℝ := min 1 ((ε / (C + 1)) ^ (1 / (1 - ν)))
    have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨δ, hδ, fun x _ y _ hxy ↦ ?_⟩
    simp only [J, le_rfl, ↓reduceIte, norm_iteratedFDeriv_real_sub_eq_abs]
    by_cases hEq : x = y
    · subst hEq; simp; positivity
    · have hPos : 0 < |x - y| := abs_sub_pos.mpr hEq
      have hDlt : |x - y| < δ := by simpa [Real.dist_eq] using hxy
      have h1 : |x - y| ≤ 1 := (hDlt.trans_le (min_le_left _ _)).le
      have h2 : |x - y| ≤ (ε / (C + 1)) ^ (1 / (1 - ν)) := (hDlt.trans_le (min_le_right _ _)).le
      have h1mν : 0 < 1 - ν := sub_pos.mpr hν₁
      have hPow : |x - y| ^ (1 - ν) ≤ ε / (C + 1) := by
        have h' := Real.rpow_le_rpow hPos.le h2 h1mν.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mν.ne', Real.rpow_one] at h'
      have hSplit : |x - y| = |x - y| ^ (1 - ν) * |x - y| ^ ν := by
        calc |x - y| = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = |x - y| ^ ((1 - ν) + ν) := by ring_nf
          _ = |x - y| ^ (1 - ν) * |x - y| ^ ν := Real.rpow_add hPos (1 - ν) ν
      calc |iteratedDeriv 2 (liftCircle L w) x - iteratedDeriv 2 (liftCircle L w) y|
          ≤ C * |x - y| := hLip x y
        _ = C * (|x - y| ^ (1 - ν) * |x - y| ^ ν) := congrArg (C * ·) hSplit
        _ = C * |x - y| ^ (1 - ν) * |x - y| ^ ν := by ring
        _ ≤ C * (ε / (C + 1)) * |x - y| ^ ν := by gcongr
        _ ≤ (C + 1) * (ε / (C + 1)) * |x - y| ^ ν := by
            gcongr; linarith
        _ = ε * |x - y| ^ ν := by
            have hC1 : C + 1 ≠ 0 := by linarith
            field_simp [hC1]
        _ = ε * dist x y ^ ν := by rw [Real.dist_eq]
  have hMem := Lemma05LittleHolderBridge.littleHolder_of_littleTop hν₀ hν₁ J hJ hLittle
  have hEqW : Lemma05LittleHolderBridge.holderProfileOfClosedPatchJets hν₀.le J hJ = w :=
    Subtype.ext rfl
  rwa [hEqW] at hMem

/-- For any positive `h₀ : LittleHolder L 3 ν`, the wall axial velocity trace
`wallAxialTrace2CLM L hν₀.le (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h₀).u` belongs to
`closure (smoothHolderProfiles L 2 ν)`. -/
theorem wallAxialTrace_solAt_mem_littleHolder {L : ℝ} [Fact (0 < L)]
    (h5 : AppA.Lemma05Statement.statement) {η γ : ℝ} (hη : 0 < η)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    wallAxialTrace2CLM L hν₀.le (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h₀).u ∈
      closure (smoothHolderProfiles L 2 ν) := by
  have hL : 0 < L := Fact.out
  let F : LittleHolder L 3 ν → HolderProfile L 2 ν :=
    fun h ↦ wallAxialDomCLM L hν₀.le (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h)
  have hCont : ContinuousAt F h₀ :=
    ((wallAxialDomCLM L hν₀.le).continuous.continuousAt.comp
      (analyticAt_solAt h5 hη γ hν₀ hν₁ h₀ hh₀).continuousAt)
  have hClosed : IsClosed (closure (smoothHolderProfiles L 2 ν)) := isClosed_closure
  rw [← hClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hSolBall⟩ := Metric.eventually_nhds_iff.mp
    (solAt_eventually_classicalStokes h5 hη γ hν₀ hν₁ h₀ hh₀)
  obtain ⟨δ₂, hδ₂, hContBall⟩ := Metric.continuousAt_iff.mp hCont ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨gVal, hgSmooth, hgDist⟩ := Metric.mem_closure_iff.mp h₀.property δ hδ
  have hgMem : gVal ∈ closure (smoothHolderProfiles L 3 ν) := subset_closure hgSmooth
  let g : LittleHolder L 3 ν := ⟨gVal, hgMem⟩
  have hgDist3 : dist g h₀ < δ := by
    change dist gVal h₀.val < δ
    rw [dist_comm]
    exact hgDist
  obtain ⟨hgPos, _, hCS⟩ := hSolBall (hgDist3.trans_le (min_le_left _ _))
  have hgCDTop : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L gVal) := hgSmooth
  have hc0 : Continuous gVal := continuous_coinduced_dom.mpr hgCDTop.continuous
  let g₄ : HolderProfile L 4 ν :=
    HolderProfile.ofContDiffSucc hL hν₀.le hν₁.le (hgCDTop.of_le (WithTop.coe_le_coe.mpr le_top))
  have hCapCD : ContDiff ℝ (⊤ : ℕ∞) (liftField L (capillaryWall γ gVal)) := by
    let toCart : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    have hFun : liftField L (capillaryWall γ gVal) = fun x : Cartesian ↦
        toCart ![(-γ * curvature gVal (x 2)) *
            ((x 0 / liftCircle L gVal (x 2)) / Real.sqrt (1 + deriv (liftCircle L gVal) (x 2) ^ 2)),
          (-γ * curvature gVal (x 2)) *
            ((x 1 / liftCircle L gVal (x 2)) / Real.sqrt (1 + deriv (liftCircle L gVal) (x 2) ^ 2)),
          (-γ * curvature gVal (x 2)) *
            (-deriv (liftCircle L gVal) (x 2) / Real.sqrt (1 + deriv (liftCircle L gVal) (x 2) ^ 2))] := by
      ext x i; fin_cases i <;>
        simp [toCart, capillaryWall_liftField, outwardNormal, periodicProjection]
    rw [hFun]
    have hg0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian ↦ liftCircle L gVal (x 2)) :=
      hgCDTop.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff
    have hdg : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian ↦ deriv (liftCircle L gVal) (x 2)) :=
      (contDiff_infty_iff_deriv.mp hgCDTop).2.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff
    have hddg : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian ↦ deriv (deriv (liftCircle L gVal)) (x 2)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hgCDTop).2).2.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff
    have hNormal : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Cartesian ↦ Real.sqrt (1 + deriv (liftCircle L gVal) (x 2) ^ 2)) :=
      (contDiff_const.add (hdg.pow 2)).sqrt fun x ↦ by positivity
    have hK : ContDiff ℝ (⊤ : ℕ∞) (fun x : Cartesian ↦ -γ * curvature gVal (x 2)) := by
      refine contDiff_const.mul ((contDiff_const.div (hg0.mul hNormal) fun x ↦ ?_).sub
        (hddg.div (hNormal.pow 3) fun x ↦ ?_))
      · exact mul_ne_zero (hgPos (x 2 : AddCircle L)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
      · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    refine toCart.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hK.mul (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff.div hg0 fun x ↦
        (hgPos (x 2 : AddCircle L)).ne').div hNormal fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    · exact hK.mul (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).contDiff.div hg0 fun x ↦
        (hgPos (x 2 : AddCircle L)).ne').div hNormal fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    · exact hK.mul (hdg.neg.div hNormal fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hzW1 : Lemma02Statement.HasWallHolder L g₄ 2 ν (capillaryWall γ gVal) := by
    let bFun := Lemma02Statement.wallPullback L gVal (capillaryWall γ gVal)
    have hParamCD : ContDiff ℝ (3 : ℕ)
        (fun p : ℝ × ℝ ↦ wallParam (liftCircle L gVal) p.1 p.2) := by
      refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.contDiff.of_le
        le_top).comp (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact ((hgCDTop.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((Real.contDiff_cos.comp contDiff_fst).of_le le_top)
      · exact ((hgCDTop.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((Real.contDiff_sin.comp contDiff_fst).of_le le_top)
      · exact contDiff_snd.of_le le_top
    have hfCD : ContDiff ℝ (3 : ℕ) bFun :=
      (hCapCD.of_le (WithTop.coe_le_coe.mpr le_top)).comp hParamCD
    have hPerShift : ∀ (m n : ℤ) (p : ℝ × ℝ),
        bFun (p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L)) = bFun p := by
      intro m n p
      have hCos : Real.cos (p.1 + (m : ℝ) * (2 * Real.pi)) = Real.cos p.1 := by
        simpa [mul_comm] using Real.cos_periodic.int_mul m p.1
      have hSin : Real.sin (p.1 + (m : ℝ) * (2 * Real.pi)) = Real.sin p.1 := by
        simpa [mul_comm] using Real.sin_periodic.int_mul m p.1
      have hG : liftCircle L gVal (p.2 + (n : ℝ) * L) = liftCircle L gVal p.2 := by
        simpa only [zsmul_eq_mul] using (liftCircle_periodic gVal).zsmul n p.2
      have hPrj : periodicProjection L (wallParam (liftCircle L gVal)
            (p.1 + (m : ℝ) * (2 * Real.pi)) (p.2 + (n : ℝ) * L)) =
          periodicProjection L (wallParam (liftCircle L gVal) p.1 p.2) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [wallParam, periodicProjection, hCos, hSin, hG]
        · simp only [wallParam, periodicProjection]
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
          refine ⟨-n, ?_⟩
          simp [zsmul_eq_mul]
      exact congrArg (capillaryWall γ gVal) hPrj
    have hPerDeriv (j : ℕ) (m n : ℤ) (p : ℝ × ℝ) :
        iteratedFDeriv ℝ j bFun (p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L)) =
          iteratedFDeriv ℝ j bFun p := by
      have hShift : (fun q : ℝ × ℝ ↦ bFun (((m : ℝ) * (2 * Real.pi), (n : ℝ) * L) + q)) = bFun :=
        funext fun q ↦ by rw [add_comm]; exact hPerShift m n q
      have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) p
      rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
      exact hEq
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) L
    have hKCompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKNonempty : K.Nonempty := ⟨(0, 0), ⟨le_rfl, h2pi.le⟩, ⟨le_rfl, hL.le⟩⟩
    have hShiftInK : ∀ p : ℝ × ℝ, ∃ m n : ℤ, p + ((m : ℝ) * (2 * Real.pi), (n : ℝ) * L) ∈ K := by
      intro p
      refine ⟨-⌊p.1 / (2 * Real.pi)⌋, -⌊p.2 / L⌋, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hfl : (0 : ℝ) ≤ (p.1 / (2 * Real.pi) - ↑⌊p.1 / (2 * Real.pi)⌋) * (2 * Real.pi) :=
          mul_nonneg (sub_nonneg.mpr (Int.floor_le (p.1 / (2 * Real.pi)))) h2pi.le
        rw [sub_mul, div_mul_cancel₀ p.1 h2pi.ne'] at hfl
        dsimp only [Prod.fst_add]; push_cast; linarith
      · have hfl : (p.1 / (2 * Real.pi) - ↑⌊p.1 / (2 * Real.pi)⌋) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (by linarith [Int.lt_floor_add_one (p.1 / (2 * Real.pi))]) h2pi.le
        rw [sub_mul, div_mul_cancel₀ p.1 h2pi.ne', one_mul] at hfl
        dsimp only [Prod.fst_add]; push_cast; linarith
      · have hfl : (0 : ℝ) ≤ (p.2 / L - ↑⌊p.2 / L⌋) * L :=
          mul_nonneg (sub_nonneg.mpr (Int.floor_le (p.2 / L))) hL.le
        rw [sub_mul, div_mul_cancel₀ p.2 hL.ne'] at hfl
        dsimp only [Prod.snd_add]; push_cast; linarith
      · have hfl : (p.2 / L - ↑⌊p.2 / L⌋) * L ≤ 1 * L :=
          mul_le_mul_of_nonneg_right (by linarith [Int.lt_floor_add_one (p.2 / L)]) hL.le
        rw [sub_mul, div_mul_cancel₀ p.2 hL.ne', one_mul] at hfl
        dsimp only [Prod.snd_add]; push_cast; linarith
    have hBdJ (j : ℕ) (hj : j ≤ 3) : ∃ Mj ≥ 0, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j bFun p‖ ≤ Mj := by
      have hCont : Continuous (fun p ↦ ‖iteratedFDeriv ℝ j bFun p‖) :=
        (hfCD.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm
      obtain ⟨p₀, _, hp₀⟩ := hKCompact.exists_isMaxOn hKNonempty hCont.continuousOn
      refine ⟨‖iteratedFDeriv ℝ j bFun p₀‖, norm_nonneg _, fun p ↦ ?_⟩
      obtain ⟨m, n, hpmn⟩ := hShiftInK p
      rw [← hPerDeriv j m n p]
      exact hp₀ hpmn
    choose Mf hMf0 hMf using hBdJ
    let H' : ℝ := max (Mf 3 (by omega)) (2 * Mf 2 (by omega))
    let Jwall : ClosedPatchJets (univ : Set (ℝ × ℝ)) bFun 2 :=
      { isOpen := isOpen_univ
        contDiffOn := (hfCD.of_le (by exact_mod_cast (by omega : 2 ≤ 3))).contDiffOn
        jet := fun j p ↦ if j ≤ 2 then iteratedFDeriv ℝ j bFun p else 0
        agree := fun j hj p _ ↦ by simp only [hj, ↓reduceIte, iteratedFDerivWithin_univ]
        continuous := fun j hj ↦ by
          rw [closure_univ]; simp only [hj, ↓reduceIte]
          exact (hfCD.continuous_iteratedFDeriv
            (le_trans (by exact_mod_cast hj) (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ (3 : ℕ)))).continuousOn }
    refine ⟨Jwall, fun j ↦ if hj : j ≤ 2 then Mf j (by omega) else 0, H',
      ⟨fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hMf0 j (by omega),
        le_max_of_le_left (hMf0 3 (by omega)), fun j hj p _ ↦ ?_,
        fun p _ q _ _ ↦ ?_⟩⟩
    · simp only [Jwall, hj, ↓reduceIte, ↓reduceDIte]; exact hMf j (by omega) p
    · simp only [Jwall, le_rfl, ↓reduceIte]
      rcases le_or_gt (dist p q) 1 with hd | hd
      · have hDiff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 bFun) z := fun z ↦
          ((hfCD.contDiffAt (x := z)).differentiableAt_iteratedFDeriv
            (by norm_num : ((2 : ℕ) : ℕ∞ω) < (3 : ℕ)))
        have hSlope : ∀ z : ℝ × ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ 2 bFun) z‖ ≤ Mf 3 (by omega) := fun z ↦ by
          have hEq := congrArg (fun φ ↦ ‖φ z‖) (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := bFun) (n := 2))
          have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ 2 bFun) z‖ = ‖iteratedFDeriv ℝ 3 bFun z‖ := by
            simpa [Function.comp_apply, LinearIsometryEquiv.norm_map] using hEq.symm
          rw [hNorm]; exact hMf 3 (by omega) z
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hDiff z) (fun z _ ↦ hSlope z)
          (mem_univ q) (mem_univ p)
        rw [← dist_eq_norm p q] at hmv
        have hpow : dist p q ≤ dist p q ^ ν := by
          rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
          · rw [← h0]; exact Real.rpow_nonneg le_rfl _
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁.le
        exact hmv.trans (mul_le_mul (le_max_left _ _) hpow dist_nonneg (le_max_of_le_left (hMf0 3 (by omega))))
      · have h1 : 1 ≤ dist p q ^ ν := Real.one_le_rpow hd.le hν₀.le
        have h2 := (norm_sub_le _ _).trans (add_le_add (hMf 2 (by omega) p) (hMf 2 (by omega) q))
        have hH'0 : 0 ≤ H' := le_max_of_le_left (hMf0 3 (by omega))
        calc ‖iteratedFDeriv ℝ 2 bFun p - iteratedFDeriv ℝ 2 bFun q‖
            ≤ 2 * Mf 2 (by omega) := by linarith
          _ ≤ H' * 1 := by rw [mul_one]; exact le_max_right _ _
          _ ≤ H' * dist p q ^ ν := mul_le_mul_of_nonneg_left h1 hH'0
  have hzV1 : Lemma02Statement.HasClosedTubeHolder L g₄ 1 ν (0 : Velocity L) :=
    ⟨{ isOpen := isOpen_liftedTube hc0
       contDiffOn := contDiffOn_const
       jet := fun _ _ ↦ 0
       agree := fun j _ x _ ↦ by
         change 0 = iteratedFDerivWithin ℝ j (fun _ : Cartesian ↦ (0 : Cartesian)) (liftedTube g₄) x
         rw [iteratedFDerivWithin_fun_zero]
         rfl
       continuous := fun _ _ ↦ continuousOn_const },
      fun _ _ ↦ rfl, fun _ ↦ 0, 0,
      ⟨fun _ _ ↦ le_rfl, le_rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩⟩
  have hzP1 : Lemma02Statement.HasClosedTubeHolder L g₄ 2 ν (0 : Pressure L) :=
    ⟨{ isOpen := isOpen_liftedTube hc0
       contDiffOn := contDiffOn_const
       jet := fun _ _ ↦ 0
       agree := fun j _ x _ ↦ by
         change 0 = iteratedFDerivWithin ℝ j (fun _ : Cartesian ↦ (0 : ℝ)) (liftedTube g₄) x
         rw [iteratedFDerivWithin_fun_zero]
         rfl
       continuous := fun _ _ ↦ continuousOn_const },
      fun _ _ ↦ rfl, fun _ ↦ 0, 0,
      ⟨fun _ _ ↦ le_rfl, le_rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩⟩
  have hzVO2 : Lemma02Statement.VelocityO2EquivariantOn (closure (tube gVal)) (0 : Velocity L) :=
    fun _ _ ↦ ⟨fun θ ↦ by ext i; fin_cases i <;> simp [rotateCartesian],
      by ext i; fin_cases i <;> simp⟩
  have hzPO2 : Lemma02Statement.ScalarO2InvariantOn (closure (tube gVal)) (0 : Pressure L) :=
    fun _ _ ↦ ⟨fun _ ↦ rfl, rfl⟩
  have hCapO2 : Lemma02Statement.VelocityO2EquivariantOn (surface gVal) (capillaryWall γ gVal) := by
    intro q _
    rcases q with ⟨x, qz⟩
    refine ⟨fun θ ↦ ?_, ?_⟩
    · refine Quotient.inductionOn qz fun z ↦ ?_
      change (-γ * curvature gVal z) • outwardNormal gVal (rotateTransverse θ x) z =
        rotateCartesian θ ((-γ * curvature gVal z) • outwardNormal gVal x z)
      ext i; fin_cases i
      · simp [outwardNormal, rotateTransverse, rotateCartesian]; ring
      · simp [outwardNormal, rotateTransverse, rotateCartesian]; ring
      · simp [outwardNormal, rotateCartesian]
    · refine Quotient.inductionOn qz fun z ↦ ?_
      change (-γ * curvature gVal z) • outwardNormal gVal (WithLp.toLp 2 ![x 0, -x 1]) z =
        WithLp.toLp 2 ![((-γ * curvature gVal z) • outwardNormal gVal x z) 0,
          -((-γ * curvature gVal z) • outwardNormal gVal x z) 1,
          ((-γ * curvature gVal z) • outwardNormal gVal x z) 2]
      ext i; fin_cases i
      · simp [outwardNormal]
      · simp [outwardNormal]; ring
      · simp [outwardNormal]
  obtain ⟨_, U1, P1, Λ1, _, hMain1, _, _⟩ := (Lemma02.of_inputs h5) L η hη 1 ν hν₀ hν₁ g₄ hgPos
  let u₂ := U1 (0 : Velocity L) (0 : Pressure L) (capillaryWall γ gVal) 0
  let p₂ := P1 (0 : Velocity L) (0 : Pressure L) (capillaryWall γ gVal) 0
  let Λ₂ := Λ1 (0 : Velocity L) (0 : Pressure L) (capillaryWall γ gVal) 0
  obtain ⟨hu₂, _, hAug2, _, _⟩ :=
    hMain1 (0 : Velocity L) (0 : Pressure L) (capillaryWall γ gVal) 0 hzV1 hzVO2 hzP1 hzPO2 hzW1 hCapO2
  let x_g := solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ g
  let u₁ := pushPeriodicField L gVal gVal.property.1 hgPos x_g.u.1
  let p₁ := pushPeriodicField L gVal gVal.property.1 hgPos x_g.p.1
  have hu₁Cl : Lemma02Statement.HasClosedTubeHolder L gVal 2 ν u₁ :=
    ((hasClosedTubeHolder_pushPeriodicField gVal.property.1 hgPos (by omega) hν₀.le hν₁.le).choose_spec.2 x_g.u.1).1
  have hp₁Cl : Lemma02Statement.HasClosedTubeHolder L gVal 1 ν p₁ :=
    ((hasClosedTubeHolder_pushPeriodicField gVal.property.1 hgPos (by omega) hν₀.le hν₁.le).choose_spec.2 x_g.p.1).1
  have hAug1 : Lemma02Statement.IsAugmentedStokesSolution η gVal 0 0 (capillaryWall γ gVal) 0 u₁ p₁ 0 :=
    { velocityInterior := hCS.velocityInterior
      velocityClosure := hCS.velocityClosure
      pressureInterior := hCS.pressureInterior
      pressureClosure := hCS.pressureClosure
      velocityEquivariant := Lemma02ClassicalWeak.velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube
        hCS.axisymmetric hCS.swirlFree
      pressureInvariant := scalarO2InvariantOn_pushPeriodicField gVal.property.1 hgPos x_g.p
      momentum := fun z hz ↦ by simpa [liftField] using hCS.momentum z hz
      incompressible := hCS.incompressible
      traction := hCS.traction
      axialIntegral := hCS.axialNormalization }
  have hgCD2 : ContDiff ℝ 2 (liftCircle L gVal) := hgCDTop.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨⟨huSame, _⟩, _⟩ :=
    Lemma02ClassicalWeak.sameStokesFields_of_isAugmentedStokesSolution_eq hgCD2 hgPos hη hAug1 hAug2
  obtain ⟨hTraceCD2, Cφ, hCφ, hTraceLip⟩ :=
    wallTrace_contDiff2_lipschitz_of_holder3 hL hgCDTop hgPos hu₂
  let φ₂ : ℝ → ℝ := fun z ↦ (liftField L u₂ (cylWallPt (liftCircle L gVal z) z)).ofLp 2
  have hLiftFg : liftCircle L (F g) = φ₂ := funext fun z ↦ by
    dsimp only [F, φ₂]
    change liftCircle L (wallAxialTrace2CLM L hν₀.le x_g.u : AddCircle L → ℝ) z =
      (liftField L u₂ (cylWallPt (liftCircle L gVal z) z)).ofLp 2
    rw [liftCircle_wallAxialTrace2CLM hν₀.le]
    have hzWall : cylWallPt (liftCircle L gVal z) z =
        graphMap gVal gVal.property.1.continuous hgPos (cylWallPt 1 z) := by
      ext i; fin_cases i <;> simp [cylWallPt, graphMap, graphChart, radialMap]
    have hzCl : cylWallPt (liftCircle L gVal z) z ∈ liftedClosedTube gVal := by
      rw [hzWall]
      exact (graphMap_mem_liftedClosedTube_iff gVal.property.1.continuous hgPos _).mpr
        (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
    have hLiftU₁ := liftField_pushPeriodicField gVal.property.1 hgPos x_g.u.1 hzCl
    have hSub : (⟨(graphMap gVal gVal.property.1.continuous hgPos).symm (cylWallPt (liftCircle L gVal z) z),
        (graphMap_symm_mem_cylinderClosure_iff gVal.property.1.continuous hgPos _).mpr hzCl⟩ :
        ↥cylinderClosure) = ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
      apply Subtype.ext; dsimp only; rw [hzWall, (graphMap gVal _ hgPos).symm_apply_apply]
    rw [hSub] at hLiftU₁
    rw [← hLiftU₁]
    exact congrArg (fun v : Cartesian ↦ v.ofLp 2) (huSame hzCl)
  have hLip_φ₂ : ∀ z₁ z₂ : ℝ, |iteratedDeriv 2 (liftCircle L (F g)) z₁ -
      iteratedDeriv 2 (liftCircle L (F g)) z₂| ≤ Cφ * |z₁ - z₂| := fun z₁ z₂ ↦ by
    rw [hLiftFg]
    let π₂ : Cartesian →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
    have hProj (z : ℝ) : iteratedDeriv 2 φ₂ z =
        (iteratedDeriv 2 (fun t ↦ liftField L u₂ (cylWallPt (liftCircle L gVal t) t)) z).ofLp 2 := by
      have hEq := π₂.iteratedFDeriv_comp_left (hTraceCD2.contDiffAt (x := z)) (le_rfl : (2 : ℕ∞ω) ≤ 2)
      exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ ↦ A (fun _ ↦ 1)) hEq
    rw [hProj z₁, hProj z₂, ← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le _ (2 : Fin 3)).trans (hTraceLip z₁ z₂)
  have hgIn : F g ∈ closure (smoothHolderProfiles L 2 ν) :=
    mem_closure_smoothHolderProfiles2_of_lipschitz_deriv2_bridge hν₀ hν₁ hCφ hLip_φ₂
  have hFDist : dist (F h₀) (F g) < ε := by
    rw [dist_comm]
    exact hContBall (hgDist3.trans_le (min_le_right _ _))
  exact ⟨F g, hgIn, hFDist⟩

private theorem solAt_eventually_eq_rhs {L : ℝ} [Fact (0 < L)]
    (h5 : AppA.Lemma05Statement.statement) {η : ℝ} (hη : 0 < η) (γ : ℝ)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    ∀ᶠ h : LittleHolder L 3 ν in 𝓝 h₀,
      stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h) =
        ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩ := by
  have hDeltaAn : AnalyticAt ℝ (deltaOp L η hν₀ hν₁ h₀ hh₀) h₀ :=
    (analyticAt_stokesPullOpAt η hν₀ hν₁ h₀ hh₀).sub analyticAt_const
  have hZero : deltaOp L η hν₀ hν₁ h₀ hh₀ h₀ = 0 := sub_self _
  have hNeumBall : ∀ᶠ h in 𝓝 h₀, ‖neumannParameter (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
      (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖ < 1 := by
    let T₀ := stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀
    let N₀ : ℝ := ‖(T₀.symm : StokesPullCod L ν →L[ℝ] StokesPullDom L ν)‖
    have hBlt : ∀ᶠ h in 𝓝 h₀, ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ < 1 / (2 * (N₀ + 1)) := by
      refine (continuous_norm.continuousAt.comp hDeltaAn.continuousAt).eventually
        (IsOpen.mem_nhds isOpen_Iio ?_)
      change ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h₀‖ < 1 / (2 * (N₀ + 1))
      rw [hZero, norm_zero]
      positivity
    filter_upwards [hBlt] with h hh
    have hBound : ‖neumannParameter T₀ (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖ ≤
        N₀ * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have hN1 : (0 : ℝ) < N₀ + 1 := by positivity
    calc
      ‖neumannParameter T₀ (deltaOp L η hν₀ hν₁ h₀ hh₀ h)‖
        ≤ N₀ * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ := hBound
      _ ≤ (N₀ + 1) * ‖deltaOp L η hν₀ hν₁ h₀ hh₀ h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (N₀ + 1) * (1 / (2 * (N₀ + 1))) :=
          mul_lt_mul_of_pos_left hh hN1
      _ = 1 / 2 := by field_simp [hN1.ne']
      _ < 1 := by norm_num
  filter_upwards [hNeumBall] with h hNeum
  have hInv := (perturbedInverse_isInverse (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀)
    (deltaOp L η hν₀ hν₁ h₀ hh₀ h) hNeum).2
  have hSum : (stokesPullEquiv L h5 hη hν₀ hν₁ h₀ hh₀ : StokesPullDom L ν →L[ℝ] StokesPullCod L ν) +
      deltaOp L η hν₀ hν₁ h₀ hh₀ h = stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h := by
    apply ContinuousLinearMap.ext fun v ↦ ?_
    simp [stokesPullEquiv, deltaOp]
  have hComp := congrArg (fun T : StokesPullCod L ν →L[ℝ] StokesPullCod L ν ↦
    T ⟨0, 0, capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h, 0⟩) hInv
  simp only [ContinuousLinearMap.comp_apply, hSum] at hComp
  exact hComp

private theorem liftCircle_velProfile_eq_kinematicVelocity {L : ℝ} [Fact (0 < L)]
    {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z)
    (hProf : HolderProfile L 3 ν) (hhEq : (hProf : AddCircle L → ℝ) = h)
    (x : StokesPullDom L ν) (z : ℝ) :
    liftCircle L (velProfile hν₀ hν₁ hProf x) z =
      kinematicVelocity h (pushPeriodicField L h hh hp x.u.1) z := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hcLift : Continuous (liftCircle L h) := hh.continuous
  let u₁ := pushPeriodicField L h hh hp x.u.1
  let wall : PeriodicSpace L := (WithLp.toLp 2 ![liftCircle L h z, 0], (z : AddCircle L))
  have hzPos : 0 < liftCircle L h z := hp (z : AddCircle L)
  have hxWall : cylWallPt (liftCircle L h z) z =
      graphMap h hcLift hp (cylWallPt 1 z) := by
    ext i; fin_cases i <;> simp [cylWallPt, graphMap, graphChart, radialMap]
  have hzCl : cylWallPt (liftCircle L h z) z ∈ liftedClosedTube h := by
    rw [hxWall]
    exact (graphMap_mem_liftedClosedTube_iff hcLift hp _).mpr
      (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
  have hLiftU₁ := liftField_pushPeriodicField hh hp x.u.1 hzCl
  have hSub : (⟨(graphMap h hcLift hp).symm (cylWallPt (liftCircle L h z) z),
      (graphMap_symm_mem_cylinderClosure_iff hcLift hp _).mpr hzCl⟩ : ↥cylinderClosure) =
      ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
    apply Subtype.ext; dsimp only; rw [hxWall, (graphMap h hcLift hp).symm_apply_apply]
  rw [hSub] at hLiftU₁
  have hPrj : periodicProjection L (cylWallPt (liftCircle L h z) z) = wall := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  have hU1Wall : u₁ wall = tubeVal x.u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
    change liftField L u₁ (cylWallPt (liftCircle L h z) z) = _
    exact hLiftU₁
  have hWallNorm : ‖wall.1‖ = liftCircle L h z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hzPos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [wall]
  have hRad : radialVelocity u₁ wall =
      (tubeVal x.u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).ofLp 0 := by
    rw [radialVelocity, hWallNorm, hU1Wall]
    change (liftCircle L h z * (tubeVal x.u.1 _).ofLp 0 + 0 * (tubeVal x.u.1 _).ofLp 1) /
        liftCircle L h z = _
    field_simp [hzPos.ne']; ring
  have hAx : axialVelocity u₁ wall =
      (tubeVal x.u.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).ofLp 2 := by
    rw [axialVelocity, hU1Wall]
  rw [kinematicVelocity]
  change _ = radialVelocity u₁ wall - deriv (liftCircle L h) z * axialVelocity u₁ wall
  rw [hRad, hAx]
  change liftCircle L (wallRadialTrace2CLM L hν₀ x.u) z -
      liftCircle L (holderProfileDerivCLM L 2 ν hProf) z *
        liftCircle L (wallAxialTrace2CLM L hν₀ x.u) z = _
  rw [liftCircle_wallRadialTrace2CLM hν₀,
    liftCircle_wallAxialTrace2CLM hν₀, liftCircle_holderProfileDerivCLM, hhEq]

private theorem wall_mem_closure_tube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hp : ∀ z : AddCircle L, 0 < h z) (w : ℝ) :
    (WithLp.toLp 2 ![liftCircle L h w, 0], (w : AddCircle L)) ∈ closure (tube h) := by
  let q : PeriodicSpace L := (WithLp.toLp 2 ![liftCircle L h w, 0], (w : AddCircle L))
  have hNorm : ‖q.1‖ = liftCircle L h w := by
    have hwPos : 0 < liftCircle L h w := hp (w : AddCircle L)
    rw [← sq_eq_sq₀ (norm_nonneg _) hwPos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [q]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := max (1 - ε / (2 * (‖q.1‖ + 1))) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt (sub_lt_self 1 (by positivity)) one_pos
  have h1mt : 1 - t ≤ ε / (2 * (‖q.1‖ + 1)) := by linarith [le_max_left (1 - ε / (2 * (‖q.1‖ + 1))) 0]
  refine ⟨(t • q.1, q.2), ?_, ?_⟩
  · change ‖t • q.1‖ < h q.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hNorm]
    have hwPos : 0 < liftCircle L h w := hp (w : AddCircle L)
    exact mul_lt_of_lt_one_left hwPos ht1
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hSub : q.1 - t • q.1 = (1 - t) • q.1 := by rw [sub_smul, one_smul]
    rw [hSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
    calc (1 - t) * ‖q.1‖ ≤ (ε / (2 * (‖q.1‖ + 1))) * ‖q.1‖ :=
          mul_le_mul_of_nonneg_right h1mt (norm_nonneg _)
      _ < ε := by
          have hP : 0 < ‖q.1‖ + 1 := by positivity
          have hLt : ‖q.1‖ / (2 * (‖q.1‖ + 1)) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [norm_nonneg q.1]
          calc ε / (2 * (‖q.1‖ + 1)) * ‖q.1‖ = ε * (‖q.1‖ / (2 * (‖q.1‖ + 1))) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left hLt hε
            _ = ε := mul_one ε

theorem fderiv_eq_of_representsStokesGraphVelocity {L : ℝ} [Fact (0 < L)]
    (h5 : AppA.Lemma05Statement.statement) {η : ℝ} (hη : 0 < η) (γ : ℝ)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {G' : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hRep : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G')
    {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    DifferentiableAt ℝ G' h₀ ∧
    (littleToHolderCLM L 2 ν).comp (fderiv ℝ G' h₀) =
      fderiv ℝ (fun h ↦ velProfile hν₀.le hν₁.le h.1 (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h)) h₀ := by
  let hL2 : Lemma02Statement.statement := Lemma02.of_inputs h5
  let G_can := Prop01GraphVelocityAnalytic.stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ
  have hRep_can := Prop01GraphVelocityAnalytic.represents_stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ
  have hAn_can := Prop01GraphVelocityAnalytic.analyticAt_stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ hh₀
  have hEqCan : G' =ᶠ[𝓝 h₀] G_can := by
    filter_upwards [solAt_eventually_classicalStokes h5 hη γ hν₀ hν₁ h₀ hh₀] with h hh
    obtain ⟨hp, _, _⟩ := hh
    obtain ⟨u₁, p₁, hCS₁, hKin₁⟩ := hRep h hp
    obtain ⟨u₂, p₂, hCS₂, hKin₂⟩ := hRep_can h hp
    have hhCD2 : ContDiff ℝ 2 (liftCircle L (h : AddCircle L → ℝ)) :=
      h.1.property.1.of_le (by norm_num)
    obtain ⟨huSame, _⟩ := Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq
      hhCD2 hp hη hCS₁ hCS₂
    apply Subtype.ext; apply Subtype.ext; funext z; refine Quotient.inductionOn z fun x ↦ ?_
    change liftCircle L (G' h) x = liftCircle L (G_can h) x
    rw [hKin₁ x, hKin₂ x]
    have hWallMem : (WithLp.toLp 2 ![liftCircle L (h : AddCircle L → ℝ) x, 0], (x : AddCircle L)) ∈
        closure (tube (h : AddCircle L → ℝ)) :=
      wall_mem_closure_tube hp x
    have hEqU := huSame hWallMem
    have hEta : (fun z : AddCircle L ↦ (h : AddCircle L → ℝ) z) = (h : AddCircle L → ℝ) := rfl
    simp only [kinematicVelocity, radialVelocity, axialVelocity, hEta]
    rw [hEqU]
  have hDiffG' : DifferentiableAt ℝ G' h₀ := (hAn_can.congr hEqCan.symm).differentiableAt
  have hEqVel : (fun h ↦ (littleToHolderCLM L 2 ν) (G' h)) =ᶠ[𝓝 h₀]
      (fun h ↦ velProfile hν₀.le hν₁.le h.1 (solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h)) := by
    filter_upwards [solAt_eventually_classicalStokes h5 hη γ hν₀ hν₁ h₀ hh₀] with h hh
    obtain ⟨hp, _, hCS_sol⟩ := hh
    obtain ⟨u₁, p₁, hCS₁, hKin₁⟩ := hRep h hp
    let x := solAt L h5 hη γ hν₀ hν₁ h₀ hh₀ h
    let u₂ := pushPeriodicField L (h : AddCircle L → ℝ) h.1.property.1 hp x.u.1
    let p₂ := pushPeriodicField L (h : AddCircle L → ℝ) h.1.property.1 hp x.p.1
    have hhCD2 : ContDiff ℝ 2 (liftCircle L (h : AddCircle L → ℝ)) :=
      h.1.property.1.of_le (by norm_num)
    obtain ⟨huSame, _⟩ := Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq
      hhCD2 hp hη hCS₁ hCS_sol
    apply Subtype.ext; funext z; refine Quotient.inductionOn z fun w ↦ ?_
    change liftCircle L (G' h) w = liftCircle L (velProfile hν₀.le hν₁.le h.1 x) w
    rw [hKin₁ w, liftCircle_velProfile_eq_kinematicVelocity hν₀.le hν₁.le h.1.property.1 hp h.1 rfl x w]
    have hWallMem : (WithLp.toLp 2 ![liftCircle L (h : AddCircle L → ℝ) w, 0], (w : AddCircle L)) ∈
        closure (tube (h : AddCircle L → ℝ)) :=
      wall_mem_closure_tube hp w
    have hEqU := huSame hWallMem
    have hEta : (fun z : AddCircle L ↦ (h : AddCircle L → ℝ) z) = (h : AddCircle L → ℝ) := rfl
    simp only [kinematicVelocity, radialVelocity, axialVelocity, hEta]
    rw [hEqU]
  refine ⟨hDiffG', ?_⟩
  have hFDerivComp : fderiv ℝ (fun h ↦ (littleToHolderCLM L 2 ν) (G' h)) h₀ =
      (littleToHolderCLM L 2 ν).comp (fderiv ℝ G' h₀) :=
    ((littleToHolderCLM L 2 ν).hasFDerivAt.comp h₀ hDiffG'.hasFDerivAt).fderiv
  rw [← hFDerivComp]
  exact Filter.EventuallyEq.fderiv_eq hEqVel

private def invProfileLow {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (w : LittleHolder L 2 ν) :
    HolderProfile L 2 ν :=
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      ((h₀.val.property.1.of_le (by norm_num)).inv fun z ↦ (hh₀ (z : AddCircle L)).ne')
  let wTo2 : LittleHolder L 2 ν →L[ℝ] HolderProfile L 2 ν := littleToHolderCLM L 2 ν
  let w₀ : HolderProfile L 2 ν := wTo2 (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)
  holderProfileMul hν₀.le hν₁.le inv0
    (oneAddRpowHolder hν₀.le hν₁.le (-1 : ℝ)
      (holderProfileMul hν₀.le hν₁.le inv0 (wTo2 w - w₀)))

private theorem invProfileLow_eq_invProfileAt {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z)
    (h : LittleHolder L 3 ν) :
    invProfileLow hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h) =
      invProfileAt hν₀ hν₁ h₀ hh₀ h :=
  rfl

private theorem analyticAt_invProfileLow {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (invProfileLow hν₀ hν₁ h₀ hh₀)
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀) := by
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      ((h₀.val.property.1.of_le (by norm_num)).inv fun z ↦ (hh₀ (z : AddCircle L)).ne')
  let wTo2 : LittleHolder L 2 ν →L[ℝ] HolderProfile L 2 ν := littleToHolderCLM L 2 ν
  let w₀ : LittleHolder L 2 ν := lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀
  let mul0 : HolderProfile L 2 ν →L[ℝ] HolderProfile L 2 ν :=
    holderProfileMul hν₀.le hν₁.le inv0
  let δ : LittleHolder L 2 ν → HolderProfile L 2 ν := fun w ↦ mul0 (wTo2 w - wTo2 w₀)
  have hδ : AnalyticAt ℝ δ w₀ :=
    (mul0.analyticAt _).comp ((wTo2.analyticAt w₀).sub analyticAt_const)
  have hδ0 : δ w₀ = 0 := by simp [δ]
  have hPow : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 2) hν₀.le hν₁.le (-1 : ℝ)) (δ w₀) := by
    rw [hδ0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le (-1) 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 2 hν₀.le hν₁.le))))
  exact (mul0.analyticAt _).comp (hPow.comp hδ)

private def normFactorPowLow {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) (w : LittleHolder L 2 ν) : HolderProfile L 1 ν :=
  let hL : 0 < L := Fact.out
  let d : LittleHolder L 2 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp (littleToHolderCLM L 2 ν)
  let w₀ : LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le h₀
  let d₀ : HolderProfile L 1 ν := d w₀
  let invBase : HolderProfile L 1 ν :=
    holderProfileOfPeriodic hν₀.le hν₁.le
      (f := fun z ↦ (1 + (deriv (liftCircle L h₀) z) ^ 2)⁻¹)
      (fun z ↦ by
        have hSh : (fun t ↦ liftCircle L h₀ (t + L)) = liftCircle L h₀ :=
          funext (liftCircle_periodic _)
        have hD := deriv_comp_add_const (liftCircle L h₀) L z
        rw [hSh] at hD; simp [hD])
      ((contDiff_const.add
        (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) (liftCircle L h₀) from
          h₀.val.property.1)).2.2).pow 2)).inv
        fun z ↦ by positivity)
  let basePow : HolderProfile L 1 ν :=
    holderProfileOfPeriodic hν₀.le hν₁.le
      (f := fun z ↦ (1 + (deriv (liftCircle L h₀) z) ^ 2) ^ a)
      (fun z ↦ by
        have hSh : (fun t ↦ liftCircle L h₀ (t + L)) = liftCircle L h₀ :=
          funext (liftCircle_periodic _)
        have hD := deriv_comp_add_const (liftCircle L h₀) L z
        rw [hSh] at hD; simp [hD])
      ((contDiff_const.add
        (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) (liftCircle L h₀) from
          h₀.val.property.1)).2.2).pow 2)).rpow contDiff_const
        fun z ↦ by positivity)
  let δ := holderProfileMul hν₀.le hν₁.le invBase
    (holderProfileMul hν₀.le hν₁.le (d w - d₀) (d w + d₀))
  holderProfileMul hν₀.le hν₁.le basePow (oneAddRpowHolder hν₀.le hν₁.le a δ)

private theorem normFactorPowLow_eq_normFactorPowAt {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (a : ℝ) (h : LittleHolder L 3 ν) :
    normFactorPowLow hν₀ hν₁ h₀ a (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h) =
      normFactorPowAt hν₀ hν₁ h₀ a h :=
  Subtype.ext (funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl)

private theorem analyticAt_normFactorPowLow {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (a : ℝ) :
    AnalyticAt ℝ (normFactorPowLow hν₀ hν₁ h₀ a)
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀) := by
  let hL : 0 < L := Fact.out
  let d : LittleHolder L 2 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp (littleToHolderCLM L 2 ν)
  let w₀ : LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le h₀
  let d₀ : HolderProfile L 1 ν := d w₀
  let invBase : HolderProfile L 1 ν :=
    holderProfileOfPeriodic hν₀.le hν₁.le
      (f := fun z ↦ (1 + (deriv (liftCircle L h₀) z) ^ 2)⁻¹)
      (fun z ↦ by
        have hSh : (fun t ↦ liftCircle L h₀ (t + L)) = liftCircle L h₀ :=
          funext (liftCircle_periodic _)
        have hD := deriv_comp_add_const (liftCircle L h₀) L z
        rw [hSh] at hD; simp [hD])
      ((contDiff_const.add
        (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) (liftCircle L h₀) from
          h₀.val.property.1)).2.2).pow 2)).inv
        fun z ↦ by positivity)
  let basePow : HolderProfile L 1 ν :=
    holderProfileOfPeriodic hν₀.le hν₁.le
      (f := fun z ↦ (1 + (deriv (liftCircle L h₀) z) ^ 2) ^ a)
      (fun z ↦ by
        have hSh : (fun t ↦ liftCircle L h₀ (t + L)) = liftCircle L h₀ :=
          funext (liftCircle_periodic _)
        have hD := deriv_comp_add_const (liftCircle L h₀) L z
        rw [hSh] at hD; simp [hD])
      ((contDiff_const.add
        (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) (liftCircle L h₀) from
          h₀.val.property.1)).2.2).pow 2)).rpow contDiff_const
        fun z ↦ by positivity)
  let mul := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let δ : LittleHolder L 2 ν → HolderProfile L 1 ν :=
    fun w ↦ mul invBase (mul (d w - d₀) (d w + d₀))
  have hDiff_sq : AnalyticAt ℝ (fun w ↦ mul (d w - d₀) (d w + d₀)) w₀ :=
    (mul.analyticAt_bilinear _).comp
      (((d.analyticAt w₀).sub analyticAt_const).prod ((d.analyticAt w₀).add analyticAt_const))
  have hδ : AnalyticAt ℝ δ w₀ := ((mul invBase).analyticAt _).comp hDiff_sq
  have hδ0 : δ w₀ = 0 := by simp [δ, d₀]
  have hPow : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 1) hν₀.le hν₁.le a) (δ w₀) := by
    rw [hδ0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le a 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 1 hν₀.le hν₁.le))))
  exact ((mul basePow).analyticAt _).comp (hPow.comp hδ)

private def capillaryTopWallProfile {L : ℝ} [Fact (0 < L)] (γ : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) :
    LittleHolder L 3 ν →L[ℝ] WallProfile L ν :=
  let hL : 0 < L := Fact.out
  let mul₁ := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let w₀ : LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le h₀
  let N₁₀ : HolderProfile L 1 ν := normFactorPowLow hν₀ hν₁ h₀ (-1 / 2 : ℝ) w₀
  let N₃₀ : HolderProfile L 1 ν := normFactorPowLow hν₀ hν₁ h₀ (-3 / 2 : ℝ) w₀
  let h'₀ : HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν) (littleToHolderCLM L 2 ν w₀)
  let h'' : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  let T₁ : HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν :=
    γ • ((mul₁.flip N₁₀).comp (mul₁.flip N₃₀))
  let T₂ : HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν :=
    (-γ) • ((mul₁.flip N₁₀).comp ((mul₁.flip h'₀).comp (mul₁.flip N₃₀)))
  (ContinuousLinearMap.prod T₁ T₂).comp h''

private theorem capillaryWall_fderiv_split {L : ℝ} [Fact (0 < L)] (γ : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∃ w_low : LittleHolder L 2 ν →L[ℝ] WallProfile L ν,
      ∀ v : LittleHolder L 3 ν,
        fderiv ℝ (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀) h₀ v =
          w_low (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) +
            capillaryTopWallProfile γ hν₀ hν₁ h₀ v := by
  let hL : 0 < L := Fact.out
  let lower := lowerAxialOrder hL hν₀.le hν₁.le (k := 2) (α := ν)
  let w₀ : LittleHolder L 2 ν := lower h₀
  let mul₁ := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let h'_low : LittleHolder L 2 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp (littleToHolderCLM L 2 ν)
  let h'' : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  let N₁ := normFactorPowLow hν₀ hν₁ h₀ (-1 / 2 : ℝ)
  let N₃ := normFactorPowLow hν₀ hν₁ h₀ (-3 / 2 : ℝ)
  let κ_low : LittleHolder L 2 ν → HolderProfile L 1 ν := fun w ↦
    mul₁ ((holderProfileLowerCLM hL 1 hν₀.le hν₁.le) (invProfileLow hν₀ hν₁ h₀ hh₀ w)) (N₁ w)
  let capLow : LittleHolder L 2 ν → WallProfile L ν := fun w ↦
    ((-γ) • mul₁ (κ_low w) (N₁ w), γ • mul₁ (mul₁ (κ_low w) (h'_low w)) (N₁ w))
  let T₁ : LittleHolder L 2 ν → (HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν) := fun w ↦
    γ • ((mul₁.flip (N₁ w)).comp (mul₁.flip (N₃ w)))
  let T₂ : LittleHolder L 2 ν → (HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν) := fun w ↦
    (-γ) • ((mul₁.flip (N₁ w)).comp ((mul₁.flip (h'_low w)).comp (mul₁.flip (N₃ w))))
  let T_op : LittleHolder L 2 ν → (HolderProfile L 1 ν →L[ℝ] WallProfile L ν) := fun w ↦
    ContinuousLinearMap.prod (T₁ w) (T₂ w)
  have hCapEq : capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ =
      fun h ↦ capLow (lower h) + (T_op (lower h)) (h'' h) := funext fun h ↦ by
    apply Prod.ext
    · apply Subtype.ext; funext z
      change (-γ) * ((invProfileAt hν₀ hν₁ h₀ hh₀ h z *
            normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z -
            h'' h z * normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h z) *
            normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z) =
          (-γ) * (κ_low (lower h) z * N₁ (lower h) z) +
            γ * ((h'' h z * N₃ (lower h) z) * N₁ (lower h) z)
      have hInv : invProfileAt hν₀ hν₁ h₀ hh₀ h z =
          invProfileLow hν₀ hν₁ h₀ hh₀ (lower h) z := rfl
      have h1 : normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z = N₁ (lower h) z :=
        congrArg (fun φ : HolderProfile L 1 ν ↦ φ z)
          (normFactorPowLow_eq_normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h).symm
      have h3 : normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h z = N₃ (lower h) z :=
        congrArg (fun φ : HolderProfile L 1 ν ↦ φ z)
          (normFactorPowLow_eq_normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h).symm
      rw [hInv, h1, h3]
      dsimp [κ_low]; simp [mul₁]; ring
    · apply Subtype.ext; funext z
      change γ * (((invProfileAt hν₀ hν₁ h₀ hh₀ h z *
              normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z -
              h'' h z * normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h z) *
              h'_low (lower h) z) * normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z) =
          γ * ((κ_low (lower h) z * h'_low (lower h) z) * N₁ (lower h) z) +
            (-γ) * (((h'' h z * N₃ (lower h) z) * h'_low (lower h) z) * N₁ (lower h) z)
      have hInv : invProfileAt hν₀ hν₁ h₀ hh₀ h z =
          invProfileLow hν₀ hν₁ h₀ hh₀ (lower h) z := rfl
      have h1 : normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h z = N₁ (lower h) z :=
        congrArg (fun φ : HolderProfile L 1 ν ↦ φ z)
          (normFactorPowLow_eq_normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h).symm
      have h3 : normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h z = N₃ (lower h) z :=
        congrArg (fun φ : HolderProfile L 1 ν ↦ φ z)
          (normFactorPowLow_eq_normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h).symm
      rw [hInv, h1, h3]
      dsimp [κ_low]; simp [mul₁]; ring
  have hAnN₁ : AnalyticAt ℝ N₁ w₀ := analyticAt_normFactorPowLow hν₀ hν₁ h₀ (-1 / 2 : ℝ)
  have hAnN₃ : AnalyticAt ℝ N₃ w₀ := analyticAt_normFactorPowLow hν₀ hν₁ h₀ (-3 / 2 : ℝ)
  have hAnInv : AnalyticAt ℝ (invProfileLow hν₀ hν₁ h₀ hh₀) w₀ :=
    analyticAt_invProfileLow hν₀ hν₁ h₀ hh₀
  have hAnκ : AnalyticAt ℝ κ_low w₀ :=
    (mul₁.analyticAt_bilinear _).comp
      (((holderProfileLowerCLM hL 1 hν₀.le hν₁.le).analyticAt _ |>.comp hAnInv).prod hAnN₁)
  have hAnCapLow : AnalyticAt ℝ capLow w₀ := by
    have h1 : AnalyticAt ℝ (fun w ↦ (-γ) • mul₁ (κ_low w) (N₁ w)) w₀ :=
      ((-γ : ℝ) • ContinuousLinearMap.id ℝ (HolderProfile L 1 ν)).analyticAt _ |>.comp
        ((mul₁.analyticAt_bilinear _).comp (hAnκ.prod hAnN₁))
    have h2 : AnalyticAt ℝ (fun w ↦ γ • mul₁ (mul₁ (κ_low w) (h'_low w)) (N₁ w)) w₀ :=
      ((γ : ℝ) • ContinuousLinearMap.id ℝ (HolderProfile L 1 ν)).analyticAt _ |>.comp
        ((mul₁.analyticAt_bilinear _).comp
          (((mul₁.analyticAt_bilinear _).comp (hAnκ.prod (h'_low.analyticAt w₀))).prod hAnN₁))
    exact h1.prod h2
  have hAnT : AnalyticAt ℝ T_op w₀ := by
    let compL₁ := ContinuousLinearMap.compL ℝ (HolderProfile L 1 ν) (HolderProfile L 1 ν)
      (HolderProfile L 1 ν)
    let prodCLM : ((HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν) ×
          (HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν)) →L[ℝ]
        (HolderProfile L 1 ν →L[ℝ] WallProfile L ν) :=
      LinearMap.mkContinuous
        { toFun := fun p ↦ p.1.prod p.2
          map_add' := fun p q ↦ by ext x <;> rfl
          map_smul' := fun r p ↦ by ext x <;> rfl }
        1
        (fun p ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun x ↦ ?_
          change max ‖p.1 x‖ ‖p.2 x‖ ≤ ‖p‖ * ‖x‖
          refine max_le ?_ ?_
          · exact (p.1.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg x))
          · exact (p.2.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg x)))
    let smulL : ℝ → (HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν) →L[ℝ]
        (HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν) :=
      fun c ↦ c • ContinuousLinearMap.id ℝ _
    have hT₁ : AnalyticAt ℝ T₁ w₀ :=
      (smulL γ).analyticAt _ |>.comp
        ((compL₁.analyticAt_bilinear _).comp
          (((mul₁.flip.analyticAt _).comp hAnN₁).prod ((mul₁.flip.analyticAt _).comp hAnN₃)))
    have hT₂ : AnalyticAt ℝ T₂ w₀ := by
      have hMid : AnalyticAt ℝ (fun w ↦ (mul₁.flip (h'_low w)).comp (mul₁.flip (N₃ w))) w₀ :=
        (compL₁.analyticAt_bilinear _).comp
          (((mul₁.flip.analyticAt _).comp (h'_low.analyticAt w₀)).prod
            ((mul₁.flip.analyticAt _).comp hAnN₃))
      exact (smulL (-γ)).analyticAt _ |>.comp
        ((compL₁.analyticAt_bilinear _).comp
          (((mul₁.flip.analyticAt _).comp hAnN₁).prod hMid))
    exact (prodCLM.analyticAt _).comp (hT₁.prod hT₂)
  have hDiffCapLow : HasFDerivAt (fun h ↦ capLow (lower h))
      ((fderiv ℝ capLow w₀).comp lower) h₀ :=
    (hAnCapLow.differentiableAt.hasFDerivAt.comp h₀ lower.hasFDerivAt)
  have hDiffT := hAnT.differentiableAt.hasFDerivAt.comp h₀ lower.hasFDerivAt
  have hDiffTop : HasFDerivAt (fun h ↦ (T_op (lower h)) (h'' h))
      ((ContinuousLinearMap.apply ℝ (WallProfile L ν) (h'' h₀)).comp
        ((fderiv ℝ T_op w₀).comp lower) + (T_op w₀).comp h'') h₀ :=
    (hDiffT.clm_apply h''.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by dsimp [w₀]; exact add_comm _ _)
  have hDiffAll := hDiffCapLow.add hDiffTop
  have hCapEqFun : capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ =
      (fun h ↦ capLow (lower h)) + fun h ↦ (T_op (lower h)) (h'' h) := hCapEq
  refine ⟨fderiv ℝ capLow w₀ +
      (ContinuousLinearMap.apply ℝ (WallProfile L ν) (h'' h₀)).comp (fderiv ℝ T_op w₀),
    fun v ↦ ?_⟩
  rw [hCapEqFun, hDiffAll.fderiv]
  change (fderiv ℝ capLow w₀) (lower v) +
      ((fderiv ℝ T_op w₀) (lower v) (h'' h₀) + (T_op w₀) (h'' v)) =
    ((fderiv ℝ capLow w₀) (lower v) + (fderiv ℝ T_op w₀) (lower v) (h'' h₀)) +
      capillaryTopWallProfile γ hν₀ hν₁ h₀ v
  have hTopEq : (T_op w₀) (h'' v) = capillaryTopWallProfile γ hν₀ hν₁ h₀ v := rfl
  rw [hTopEq, add_assoc]

private theorem wallFieldOfProfile_capillaryTopWallProfile {L : ℝ} [Fact (0 < L)] (γ : ℝ)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z)
    (v : LittleHolder L 3 ν) :
    EqOn (wallFieldOfProfile L (capillaryTopWallProfile γ hν₀ hν₁ h₀ v))
      (fun q : PeriodicSpace L ↦ Quotient.liftOn q.2
        (fun z ↦ (γ * deriv (deriv (liftCircle L v)) z /
            AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3) •
          outwardNormal h₀ q.1 z)
        (fun a b hab ↦ by
          obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
          have hba : b = a + (m : ℝ) * L := by
            have : (m : ℝ) * L = -a + b := by simpa [zsmul_eq_mul] using hm
            linarith
          have hDv : Function.Periodic (deriv (liftCircle L v)) L := fun t ↦ by
            have hS : (fun s ↦ liftCircle L v (s + L)) = liftCircle L v :=
              funext (liftCircle_periodic _)
            simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
          have hD2v : Function.Periodic (deriv (deriv (liftCircle L v))) L := fun t ↦ by
            have hS : (fun s ↦ deriv (liftCircle L v) (s + L)) = deriv (liftCircle L v) :=
              funext hDv
            simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
          have hDh₀ : Function.Periodic (deriv (liftCircle L h₀)) L := fun t ↦ by
            have hS : (fun s ↦ liftCircle L h₀ (s + L)) = liftCircle L h₀ :=
              funext (liftCircle_periodic _)
            simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
          have hPerN : Function.Periodic (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀)) L :=
            fun t ↦ by simp [AppC.Prop01GraphBoundary.normalFactor, hDh₀ t]
          have h1 := hD2v.zsmul m a
          have h2 := hPerN.zsmul m a
          have h3 := (outwardNormal_periodic h₀ q.1).zsmul m a
          rw [zsmul_eq_mul] at h1 h2 h3
          rw [hba, h1, h2, h3]))
      (surface h₀) := by
  intro q hq
  rcases q with ⟨q₁, qz⟩
  revert hq
  refine Quotient.inductionOn qz fun z hq ↦ ?_
  have hSurf : ‖q₁‖ = liftCircle L h₀ z := by
    have hc0 : Continuous (h₀ : AddCircle L → ℝ) := continuous_coinduced_dom.mpr h₀.1.property.1.continuous
    rw [surface_eq_radiusGraph hc0 hh₀] at hq
    exact hq
  have hPosZ : 0 < liftCircle L h₀ z := hh₀ (z : AddCircle L)
  have hNormNe : ‖q₁‖ ≠ 0 := by rw [hSurf]; exact hPosZ.ne'
  have hN1 : liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h₀) z =
      (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) ^ (-1 : ℝ) := by
    have hEv := (normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-1 / 2 : ℝ)).self_of_nhds z
    simpa [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num] using hEv
  have hN3 : liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h₀) z =
      (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) ^ (-3 : ℝ) := by
    have hEv := (normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-3 / 2 : ℝ)).self_of_nhds z
    simpa [show (2 : ℝ) * (-3 / 2 : ℝ) = -3 by norm_num] using hEv
  have hNF_pos : 0 < AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z := by
    dsimp [AppC.Prop01GraphBoundary.normalFactor]; positivity
  have hNF1 : (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) ^ (-1 : ℝ) =
      (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z)⁻¹ := Real.rpow_neg_one _
  have hNF3 : (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) ^ (-3 : ℝ) =
      ((AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNF_pos.le, Real.rpow_natCast]
  have hD2v_eq : liftCircle L ((holderProfileDerivCLM L 1 ν)
      ((holderProfileDerivCLM L 2 ν) (littleToHolderCLM L 3 ν v))) z =
      deriv (deriv (liftCircle L v)) z := by
    rw [liftCircle_holderProfileDerivCLM, liftCircle_holderProfileDerivCLM]; rfl
  have hDh0_eq : liftCircle L ((holderProfileDerivCLM L 1 ν)
      (littleToHolderCLM L 2 ν (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀))) z =
      deriv (liftCircle L h₀) z := by
    rw [liftCircle_holderProfileDerivCLM]; rfl
  simp only [wallFieldOfProfile, hNormNe, ↓reduceIte, Quotient.liftOn_mk]
  have hw1 : liftCircle L ((capillaryTopWallProfile γ hν₀ hν₁ h₀ v).1) z =
      γ * deriv (deriv (liftCircle L v)) z /
        (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3 *
          AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) := by
    change γ * ((liftCircle L ((holderProfileDerivCLM L 1 ν)
          ((holderProfileDerivCLM L 2 ν) (littleToHolderCLM L 3 ν v))) z *
        liftCircle L (normFactorPowLow hν₀ hν₁ h₀ (-3 / 2 : ℝ)
          (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)) z) *
        liftCircle L (normFactorPowLow hν₀ hν₁ h₀ (-1 / 2 : ℝ)
          (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)) z) = _
    rw [normFactorPowLow_eq_normFactorPowAt, normFactorPowLow_eq_normFactorPowAt,
      hD2v_eq, hN3, hN1, hNF3, hNF1]
    field_simp [hNF_pos.ne']
  have hw2 : liftCircle L ((capillaryTopWallProfile γ hν₀ hν₁ h₀ v).2) z =
      (-γ) * deriv (deriv (liftCircle L v)) z * deriv (liftCircle L h₀) z /
        (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3 *
          AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z) := by
    change (-γ) * (((liftCircle L ((holderProfileDerivCLM L 1 ν)
            ((holderProfileDerivCLM L 2 ν) (littleToHolderCLM L 3 ν v))) z *
          liftCircle L (normFactorPowLow hν₀ hν₁ h₀ (-3 / 2 : ℝ)
            (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)) z) *
          liftCircle L ((holderProfileDerivCLM L 1 ν)
            (littleToHolderCLM L 2 ν (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀))) z) *
          liftCircle L (normFactorPowLow hν₀ hν₁ h₀ (-1 / 2 : ℝ)
            (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀)) z) = _
    rw [normFactorPowLow_eq_normFactorPowAt, normFactorPowLow_eq_normFactorPowAt,
      hD2v_eq, hDh0_eq, hN3, hN1, hNF3, hNF1]
    field_simp [hNF_pos.ne']
  change !₂[liftCircle L ((capillaryTopWallProfile γ hν₀ hν₁ h₀ v).1) z * (q₁ 0 / ‖q₁‖),
      liftCircle L ((capillaryTopWallProfile γ hν₀ hν₁ h₀ v).1) z * (q₁ 1 / ‖q₁‖),
      liftCircle L ((capillaryTopWallProfile γ hν₀ hν₁ h₀ v).2) z] =
    (γ * deriv (deriv (liftCircle L v)) z /
        AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3) •
      outwardNormal h₀ q₁ z
  rw [hw1, hw2, hSurf]
  ext i; fin_cases i
  · simp [outwardNormal, AppC.Prop01GraphBoundary.normalFactor]
    field_simp [hPosZ.ne', hNF_pos.ne']
  · simp [outwardNormal, AppC.Prop01GraphBoundary.normalFactor]
    field_simp [hPosZ.ne', hNF_pos.ne']
  · simp [outwardNormal, AppC.Prop01GraphBoundary.normalFactor]
    field_simp [hNF_pos.ne']

private theorem wallFieldOfProfile_add {L : ℝ} {ν : ℝ} (w₁ w₂ : WallProfile L ν) :
    wallFieldOfProfile L (w₁ + w₂) = wallFieldOfProfile L w₁ + wallFieldOfProfile L w₂ := by
  ext q i
  have hAdd1 : (w₁.1 + w₂.1) q.2 = w₁.1 q.2 + w₂.1 q.2 := rfl
  have hAdd2 : (w₁.2 + w₂.2) q.2 = w₁.2 q.2 + w₂.2 q.2 := rfl
  by_cases hr : ‖q.1‖ = 0
  · fin_cases i <;> simp [wallFieldOfProfile, hr, hAdd2]
  · fin_cases i <;> simp [wallFieldOfProfile, hr, hAdd1, hAdd2] <;> ring

private noncomputable def stokesPullWallInj (L ν : ℝ) :
    WallProfile L ν →L[ℝ] StokesPullCod L ν :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ⟨0, 0, b, 0⟩
      map_add' := fun _ _ ↦ StokesPullCod.ext
        (Subtype.ext (Subtype.ext (funext fun _ ↦ by dsimp; rw [add_zero])))
        (Subtype.ext (Subtype.ext (funext fun _ ↦ by dsimp; rw [add_zero])))
        rfl (add_zero 0).symm
      map_smul' := fun r _ ↦ StokesPullCod.ext
        (Subtype.ext (Subtype.ext (funext fun _ ↦ by dsimp; rw [smul_zero])))
        (Subtype.ext (Subtype.ext (funext fun _ ↦ by dsimp; rw [smul_zero])))
        rfl (mul_zero r).symm }
    1
    (fun b ↦ by
      rw [one_mul]
      change max ‖(0 : TubeVel L 0 ν)‖ (max ‖(0 : TubePres L 1 ν)‖ (max ‖b‖ ‖(0 : ℝ)‖)) ≤ ‖b‖
      have hZ1 : ‖(0 : TubeVel L 0 ν)‖ = 0 := by
        change ‖(0 : TubeJetTuple L 0 ν Cartesian)‖ = 0
        exact @norm_zero _ (Submodule.normedAddCommGroup (tubeJetSubmodule L 0 ν Cartesian)).toSeminormedAddCommGroup.toSeminormedAddGroup
      have hZ2 : ‖(0 : TubePres L 1 ν)‖ = 0 := by
        change ‖(0 : TubeJetTuple L 1 ν ℝ)‖ = 0
        exact @norm_zero _ (Submodule.normedAddCommGroup (tubeJetSubmodule L 1 ν ℝ)).toSeminormedAddCommGroup.toSeminormedAddGroup
      rw [hZ1, hZ2, norm_zero, max_eq_left (norm_nonneg b), max_eq_right (norm_nonneg b),
        max_eq_right (norm_nonneg b)])

@[simp] private theorem stokesPullWallInj_apply (L ν : ℝ) (b : WallProfile L ν) :
    stokesPullWallInj L ν b = ⟨0, 0, b, 0⟩ := rfl

theorem linearizedStokesMobility {L : ℝ} [Fact (0 < L)]
    (h5 : AppA.Lemma05Statement.statement) {η : ℝ} (hη : 0 < η) (γ : ℝ)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {G' : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hRep : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G')
    {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z) :
    ∃ (u₀_z : LittleHolder L 2 ν) (DG_stokes : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν),
      (∀ v : LittleHolder L 3 ν,
        fderiv ℝ G' h₀ v = DG_stokes v - littleHolderMul hν₀.le hν₁.le u₀_z (axialDerivative v)) ∧
      ∃ C_data ≥ 0, ∀ v : LittleHolder L 3 ν,
        ∃ (u₁ : Velocity L) (p₁ : Pressure L) (ℓ₁ : ℝ)
          (f : Velocity L) (d : Pressure L) (b_low : PeriodicSpace L → Cartesian) (c : ℝ),
          Lemma02Statement.HasClosedTubeHolder L h₀ 2 ν u₁ ∧
          Lemma02Statement.HasClosedTubeHolder L h₀ 1 ν p₁ ∧
          Lemma02Statement.HasClosedTubeHolder L h₀ 0 ν f ∧
          Lemma02Statement.HasClosedTubeHolder L h₀ 1 ν d ∧
          Lemma02Statement.HasWallHolder L h₀ 1 ν b_low ∧
          Lemma02Statement.VelocityO2EquivariantOn (closure (tube h₀)) f ∧
          Lemma02Statement.ScalarO2InvariantOn (closure (tube h₀)) d ∧
          Lemma02Statement.VelocityO2EquivariantOn (surface h₀) b_low ∧
          Lemma02Statement.closedTubeHolderNorm L h₀ 0 ν f ≤
            C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
          Lemma02Statement.closedTubeHolderNorm L h₀ 1 ν d ≤
            C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
          Lemma02Statement.wallHolderNorm L h₀ 1 ν b_low ≤
            C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
          |c| ≤ C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
          Lemma02Statement.IsAugmentedStokesSolution η h₀ f d
            (b_low + fun q : PeriodicSpace L ↦ Quotient.liftOn q.2
              (fun z ↦ (γ * deriv (deriv (liftCircle L v)) z /
                  AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3) •
                outwardNormal h₀ q.1 z)
              (fun a b hab ↦ by
                obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
                have hba : b = a + (m : ℝ) * L := by
                  have : (m : ℝ) * L = -a + b := by simpa [zsmul_eq_mul] using hm
                  linarith
                have hDv : Function.Periodic (deriv (liftCircle L v)) L := fun t ↦ by
                  have hS : (fun s ↦ liftCircle L v (s + L)) = liftCircle L v :=
                    funext (liftCircle_periodic _)
                  simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
                have hD2v : Function.Periodic (deriv (deriv (liftCircle L v))) L := fun t ↦ by
                  have hS : (fun s ↦ deriv (liftCircle L v) (s + L)) = deriv (liftCircle L v) :=
                    funext hDv
                  simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
                have hDh₀ : Function.Periodic (deriv (liftCircle L h₀)) L := fun t ↦ by
                  have hS : (fun s ↦ liftCircle L h₀ (s + L)) = liftCircle L h₀ :=
                    funext (liftCircle_periodic _)
                  simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
                have hPerN : Function.Periodic (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀)) L :=
                  fun t ↦ by simp [AppC.Prop01GraphBoundary.normalFactor, hDh₀ t]
                have h1 := hD2v.zsmul m a
                have h2 := hPerN.zsmul m a
                have h3 := (outwardNormal_periodic h₀ q.1).zsmul m a
                rw [zsmul_eq_mul] at h1 h2 h3
                rw [hba, h1, h2, h3]))
            c u₁ p₁ ℓ₁ ∧
          ∀ z : ℝ, liftCircle L (DG_stokes v) z = kinematicVelocity h₀ u₁ z := by
  let hL : 0 < L := Fact.out
  let lower := lowerAxialOrder hL hν₀.le hν₁.le (k := 2) (α := ν)
  let xFun := solAt L h5 hη γ hν₀ hν₁ h₀ hh₀
  let x₀ : StokesPullDom L ν := xFun h₀
  let Dx : LittleHolder L 3 ν →L[ℝ] StokesPullDom L ν := fderiv ℝ xFun h₀
  let u₀_z : LittleHolder L 2 ν :=
    ⟨wallAxialTrace2CLM L hν₀.le x₀.u, wallAxialTrace_solAt_mem_littleHolder h5 hη hν₀ hν₁ h₀ hh₀⟩
  let DG_stokes : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν :=
    fderiv ℝ G' h₀ + (littleHolderMul hν₀.le hν₁.le u₀_z).comp axialDerivative
  refine ⟨u₀_z, DG_stokes, fun v ↦ (add_sub_cancel_right _ _).symm, ?_⟩
  obtain ⟨hDiffG', hFDerivG'⟩ :=
    fderiv_eq_of_representsStokesGraphVelocity h5 hη γ hν₀ hν₁ hRep hh₀
  let dCLM : LittleHolder L 3 ν →L[ℝ] HolderProfile L 2 ν :=
    (holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν)
  have hDiffX : DifferentiableAt ℝ xFun h₀ :=
    (analyticAt_solAt h5 hη γ hν₀ hν₁ h₀ hh₀).differentiableAt
  have hDiffD : HasFDerivAt (fun h ↦ holderProfileMul hν₀.le hν₁.le (dCLM h))
      ((holderProfileMul hν₀.le hν₁.le).comp dCLM) h₀ :=
    (holderProfileMul hν₀.le hν₁.le).hasFDerivAt.comp h₀ dCLM.hasFDerivAt
  have hDiffAx : HasFDerivAt (fun h ↦ wallAxialDomCLM L hν₀.le (xFun h))
      ((wallAxialDomCLM L hν₀.le).comp Dx) h₀ :=
    (wallAxialDomCLM L hν₀.le).hasFDerivAt.comp h₀ hDiffX.hasFDerivAt
  have hDiffProd := hDiffD.clm_apply hDiffAx
  have hDiffRad : HasFDerivAt (fun h ↦ wallRadialDomCLM L hν₀.le (xFun h))
      ((wallRadialDomCLM L hν₀.le).comp Dx) h₀ :=
    (wallRadialDomCLM L hν₀.le).hasFDerivAt.comp h₀ hDiffX.hasFDerivAt
  have hDiffVel' := hDiffRad.sub hDiffProd
  have hVelEqFun : (fun h : LittleHolder L 3 ν ↦ velProfile hν₀.le hν₁.le h.1 (xFun h)) =
      ((fun h ↦ wallRadialDomCLM L hν₀.le (xFun h)) -
        fun y ↦ holderProfileMul hν₀.le hν₁.le (dCLM y) (wallAxialDomCLM L hν₀.le (xFun y))) :=
    funext fun h ↦ Subtype.ext (funext fun z ↦ rfl)
  have hFDerivVel : fderiv ℝ (fun h ↦ velProfile hν₀.le hν₁.le h.1 (xFun h)) h₀ =
      (wallRadialDomCLM L hν₀.le).comp Dx -
        ((holderProfileMul hν₀.le hν₁.le (dCLM h₀)).comp ((wallAxialDomCLM L hν₀.le).comp Dx) +
          ((holderProfileMul hν₀.le hν₁.le).comp dCLM).flip (wallAxialDomCLM L hν₀.le (xFun h₀))) := by
    rw [hVelEqFun, hDiffVel'.fderiv]
  have hDG_vel : ∀ v : LittleHolder L 3 ν,
      (littleToHolderCLM L 2 ν) (DG_stokes v) = velProfile hν₀.le hν₁.le h₀.1 (Dx v) := by
    intro v
    have hV := congrArg (fun L ↦ L v) hFDerivG'
    rw [hFDerivVel] at hV
    change (littleToHolderCLM L 2 ν)
        ((fderiv ℝ G' h₀ + (littleHolderMul hν₀.le hν₁.le u₀_z).comp axialDerivative) v) = _
    rw [add_apply, map_add]
    change (littleToHolderCLM L 2 ν ∘L fderiv ℝ G' h₀) v +
        (littleToHolderCLM L 2 ν) (littleHolderMul hν₀.le hν₁.le u₀_z (axialDerivative v)) = _
    rw [hV]
    apply Subtype.ext; funext q; refine Quotient.inductionOn q fun t ↦ ?_
    change (liftCircle L (wallRadialTrace2CLM L hν₀.le (Dx v).u) t -
        (liftCircle L (dCLM h₀) t * liftCircle L (wallAxialTrace2CLM L hν₀.le (Dx v).u) t +
          liftCircle L (dCLM v) t * liftCircle L u₀_z.1 t)) +
        liftCircle L u₀_z.1 t * liftCircle L (axialDerivative v) t =
      liftCircle L (wallRadialTrace2CLM L hν₀.le (Dx v).u) t -
        liftCircle L (dCLM h₀) t * liftCircle L (wallAxialTrace2CLM L hν₀.le (Dx v).u) t
    have hDv : liftCircle L (dCLM v) t = liftCircle L (axialDerivative v) t := by
      change liftCircle L (holderProfileDerivCLM L 2 ν v.1) t = liftCircle L (axialDerivative v) t
      rw [liftCircle_holderProfileDerivCLM, liftCircle_axialDerivative]
    rw [hDv]; ring
  let wallInj : WallProfile L ν →L[ℝ] StokesPullCod L ν := stokesPullWallInj L ν
  let S_low := stokesPullOpLow L η hν₀ hν₁ h₀ hh₀
  have hDiffS : HasFDerivAt (fun h ↦ stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h)
      ((fderiv ℝ S_low (lower h₀)).comp lower) h₀ :=
    (analyticAt_stokesPullOpLow η hν₀ hν₁ h₀ hh₀).differentiableAt.hasFDerivAt.comp h₀
      lower.hasFDerivAt
  have hDiffLHS := hDiffS.clm_apply hDiffX.hasFDerivAt
  have hDiffRHS := wallInj.hasFDerivAt.comp h₀
    (analyticAt_capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀).differentiableAt.hasFDerivAt
  have hFDerivRHS : fderiv ℝ (fun h ↦ wallInj (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h)) h₀ =
      wallInj.comp (fderiv ℝ (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀) h₀) :=
    hDiffRHS.fderiv
  have hOpRHS : (fun h ↦ stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h (xFun h)) =ᶠ[𝓝 h₀]
      (fun h ↦ wallInj (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h)) := by
    filter_upwards [solAt_eventually_eq_rhs h5 hη γ hν₀ hν₁ h₀ hh₀] with h hh
    exact hh
  have hPDEDeriv : (stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀).comp Dx +
      ((fderiv ℝ S_low (lower h₀)).comp lower).flip x₀ =
      wallInj.comp (fderiv ℝ (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀) h₀) := by
    rw [← hDiffLHS.fderiv, hOpRHS.fderiv_eq, hFDerivRHS]
  obtain ⟨w_low, hw_low⟩ := capillaryWall_fderiv_split γ hν₀ hν₁ h₀ hh₀
  let evalX₀ : (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) →L[ℝ] StokesPullCod L ν :=
    ContinuousLinearMap.apply ℝ (StokesPullCod L ν) x₀
  let y_low : LittleHolder L 2 ν →L[ℝ] StokesPullCod L ν :=
    wallInj.comp w_low - evalX₀.comp (fderiv ℝ S_low (lower h₀))
  have hOpDx : ∀ v : LittleHolder L 3 ν,
      stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ (Dx v) =
        y_low (lower v) + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v) := fun v ↦ by
    have hV := congrArg (fun T ↦ T v) hPDEDeriv
    change stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ (Dx v) +
        (fderiv ℝ S_low (lower h₀)) (lower v) x₀ =
      wallInj (fderiv ℝ (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀) h₀ v) at hV
    rw [hw_low v, map_add] at hV
    have hSub := congrArg (fun z : StokesPullCod L ν ↦
      z - (fderiv ℝ S_low (lower h₀)) (lower v) x₀) hV
    rw [add_sub_cancel_right] at hSub
    rw [hSub]
    dsimp [y_low]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    dsimp [evalX₀]
    abel
  have hhCD3 : ContDiff ℝ 3 (liftCircle L (h₀ : AddCircle L → ℝ)) := h₀.1.property.1
  obtain ⟨_, hc1, hc21, hc221, hc2221, hc2222⟩ := (coeffLow_eventuallyEq hν₀ hν₁ h₀ hh₀).self_of_nhds
  let hPushMom := hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega : 0 ≤ 2) hν₀.le hν₁.le (F := Cartesian)
  let hPushDiv := hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega : 1 ≤ 2) hν₀.le hν₁.le (F := ℝ)
  let hPushU := hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega : 2 ≤ 2) hν₀.le hν₁.le (F := Cartesian)
  let hPushP := hasClosedTubeHolder_pushPeriodicField hhCD3 hh₀ (by omega : 1 ≤ 2) hν₀.le hν₁.le (F := ℝ)
  obtain ⟨C_wall, hC_wall0, hWallBd⟩ := wallHolderNorm_wallFieldOfProfile_le hh₀ hν₀.le hν₁.le
  let C_mom := hPushMom.choose
  let C_div := hPushDiv.choose
  have hC_mom0 : 0 ≤ C_mom := hPushMom.choose_spec.1
  have hC_div0 : 0 ≤ C_div := hPushDiv.choose_spec.1
  let C_data : ℝ := max C_mom (max C_div (max C_wall 1)) * ‖y_low‖
  refine ⟨C_data, mul_nonneg (le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right zero_le_one))) le_rfl)
      (norm_nonneg _), fun v ↦ ?_⟩
  let u₁ : Velocity L := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ (Dx v).u.1
  let p₁ : Pressure L := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ (Dx v).p.1
  let ℓ₁ : ℝ := (Dx v).ell
  let y₀ := y_low (lower v)
  let f : Velocity L := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y₀.mom.1
  let d : Pressure L := pushPeriodicField L (h₀ : AddCircle L → ℝ) hhCD3 hh₀ y₀.div.1
  let b_low : PeriodicSpace L → Cartesian := wallFieldOfProfile L y₀.wall
  let c : ℝ := y₀.ax
  have hSol := stokesPullOpOfCoeff_eq_augmentedStokes η hν₀ hν₁ hhCD3 hh₀
    (coeffLow L hν₀ hν₁ h₀ hh₀ (lower h₀)) hc1 hc21 hc221 hc2221 hc2222 (Dx v)
  have hAtEq : stokesPullOpAt L η hν₀ hν₁ h₀ hh₀ h₀ (Dx v) =
      stokesPullOpOfCoeff L η hν₀ hν₁ (coeffLow L hν₀ hν₁ h₀ hh₀ (lower h₀)) (Dx v) := rfl
  rw [← hAtEq, hOpDx v] at hSol
  let b_top : PeriodicSpace L → Cartesian := fun q : PeriodicSpace L ↦ Quotient.liftOn q.2
    (fun z ↦ (γ * deriv (deriv (liftCircle L v)) z /
        AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3) •
      outwardNormal h₀ q.1 z)
    (fun a b hab ↦ by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hba : b = a + (m : ℝ) * L := by
        have : (m : ℝ) * L = -a + b := by simpa [zsmul_eq_mul] using hm
        linarith
      have hDv : Function.Periodic (deriv (liftCircle L v)) L := fun t ↦ by
        have hS : (fun s ↦ liftCircle L v (s + L)) = liftCircle L v :=
          funext (liftCircle_periodic _)
        simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
      have hD2v : Function.Periodic (deriv (deriv (liftCircle L v))) L := fun t ↦ by
        have hS : (fun s ↦ deriv (liftCircle L v) (s + L)) = deriv (liftCircle L v) :=
          funext hDv
        simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
      have hDh₀ : Function.Periodic (deriv (liftCircle L h₀)) L := fun t ↦ by
        have hS : (fun s ↦ liftCircle L h₀ (s + L)) = liftCircle L h₀ :=
          funext (liftCircle_periodic _)
        simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
      have hPerN : Function.Periodic (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀)) L :=
        fun t ↦ by simp [AppC.Prop01GraphBoundary.normalFactor, hDh₀ t]
      have h1 := hD2v.zsmul m a
      have h2 := hPerN.zsmul m a
      have h3 := (outwardNormal_periodic h₀ q.1).zsmul m a
      rw [zsmul_eq_mul] at h1 h2 h3
      rw [hba, h1, h2, h3])
  have hWallEqSurf : EqOn (wallFieldOfProfile L (y₀ + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v)).wall)
      (b_low + b_top) (surface h₀) := fun q hq ↦ by
    have hW : (y₀ + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v)).wall =
        y₀.wall + capillaryTopWallProfile γ hν₀ hν₁ h₀ v := rfl
    rw [hW, wallFieldOfProfile_add]
    exact congrArg (b_low q + ·) (wallFieldOfProfile_capillaryTopWallProfile γ hν₀ hν₁ h₀ hh₀ v hq)
  have hMomEq : (y₀ + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v)).mom.1 = y₀.mom.1 := by
    change (y₀.mom + (0 : TubeVel L 0 ν)).1 = y₀.mom.1
    exact Subtype.ext (funext fun _ ↦ by dsimp; rw [add_zero])
  have hDivEq : (y₀ + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v)).div.1 = y₀.div.1 := by
    change (y₀.div + (0 : TubePres L 1 ν)).1 = y₀.div.1
    exact Subtype.ext (funext fun _ ↦ by dsimp; rw [add_zero])
  have hAxEq : (y₀ + wallInj (capillaryTopWallProfile γ hν₀ hν₁ h₀ v)).ax = c := by
    dsimp [wallInj]
    exact add_zero y₀.ax
  have hAug : Lemma02Statement.IsAugmentedStokesSolution η h₀ f d (b_low + b_top) c u₁ p₁ ℓ₁ :=
    { velocityInterior := hSol.velocityInterior
      velocityClosure := hSol.velocityClosure
      pressureInterior := hSol.pressureInterior
      pressureClosure := hSol.pressureClosure
      velocityEquivariant := hSol.velocityEquivariant
      pressureInvariant := hSol.pressureInvariant
      momentum := fun z hz ↦ by
        have hM := hSol.momentum z hz
        rwa [hMomEq] at hM
      incompressible := fun z hz ↦ by
        have hD := hSol.incompressible z hz
        rwa [hDivEq] at hD
      traction := fun z hz ↦ by
        have hT := hSol.traction z hz
        have hB := hWallEqSurf hz
        change liftField L (wallFieldOfProfile L _) z = liftField L (b_low + b_top) z at hB
        rwa [hB] at hT
      axialIntegral := by
        have hA := hSol.axialIntegral
        rwa [hAxEq] at hA }
  have hyMom : ‖y₀.mom‖ ≤ ‖y_low‖ * ‖lower v‖ := by
    have h1 : ‖y₀.mom‖ ≤ ‖y₀‖ := _root_.norm_fst_le (y₀.mom, y₀.div, y₀.wall, y₀.ax)
    exact h1.trans (y_low.le_opNorm (lower v))
  have hyDiv : ‖y₀.div‖ ≤ ‖y_low‖ * ‖lower v‖ := by
    have h1 : ‖y₀.div‖ ≤ ‖y₀‖ :=
      (_root_.norm_fst_le (y₀.div, y₀.wall, y₀.ax)).trans
        (_root_.norm_snd_le (y₀.mom, y₀.div, y₀.wall, y₀.ax))
    exact h1.trans (y_low.le_opNorm (lower v))
  have hyWall : ‖y₀.wall‖ ≤ ‖y_low‖ * ‖lower v‖ := by
    have h1 : ‖y₀.wall‖ ≤ ‖y₀‖ :=
      (_root_.norm_fst_le (y₀.wall, y₀.ax)).trans
        ((_root_.norm_snd_le (y₀.div, y₀.wall, y₀.ax)).trans
          (_root_.norm_snd_le (y₀.mom, y₀.div, y₀.wall, y₀.ax)))
    exact h1.trans (y_low.le_opNorm (lower v))
  have hyAx : |c| ≤ ‖y_low‖ * ‖lower v‖ := by
    have h1 : |c| ≤ ‖y₀‖ :=
      (Real.norm_eq_abs c).symm.trans_le
        ((_root_.norm_snd_le (y₀.wall, y₀.ax)).trans
          ((_root_.norm_snd_le (y₀.div, y₀.wall, y₀.ax)).trans
            (_root_.norm_snd_le (y₀.mom, y₀.div, y₀.wall, y₀.ax))))
    exact h1.trans (y_low.le_opNorm (lower v))
  have hMmax : max C_mom (max C_div (max C_wall 1)) ≥ C_mom := le_max_left _ _
  have hDmax : max C_mom (max C_div (max C_wall 1)) ≥ C_div :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hWmax : max C_mom (max C_div (max C_wall 1)) ≥ C_wall :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1max : max C_mom (max C_div (max C_wall 1)) ≥ 1 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨u₁, p₁, ℓ₁, f, d, b_low, c,
    (hPushU.choose_spec.2 (Dx v).u.1).1,
    (hPushP.choose_spec.2 (Dx v).p.1).1,
    (hPushMom.choose_spec.2 y₀.mom.1).1,
    (hPushDiv.choose_spec.2 y₀.div.1).1,
    (hWallBd y₀.wall).1,
    velocityO2EquivariantOn_pushPeriodicField hhCD3 hh₀ y₀.mom,
    scalarO2InvariantOn_pushPeriodicField hhCD3 hh₀ y₀.div,
    velocityO2EquivariantOn_wallFieldOfProfile L h₀ y₀.wall,
    ?_, ?_, ?_, ?_, hAug, ?_⟩
  · calc Lemma02Statement.closedTubeHolderNorm L h₀ 0 ν f
        ≤ C_mom * ‖y₀.mom.1‖ := (hPushMom.choose_spec.2 y₀.mom.1).2
      _ = C_mom * ‖y₀.mom‖ := rfl
      _ ≤ C_mom * (‖y_low‖ * ‖lower v‖) := mul_le_mul_of_nonneg_left hyMom hC_mom0
      _ ≤ max C_mom (max C_div (max C_wall 1)) * (‖y_low‖ * ‖lower v‖) := by
          gcongr
      _ = C_data * ‖lower v‖ := by dsimp [C_data]; ring
  · calc Lemma02Statement.closedTubeHolderNorm L h₀ 1 ν d
        ≤ C_div * ‖y₀.div.1‖ := (hPushDiv.choose_spec.2 y₀.div.1).2
      _ = C_div * ‖y₀.div‖ := rfl
      _ ≤ C_div * (‖y_low‖ * ‖lower v‖) := mul_le_mul_of_nonneg_left hyDiv hC_div0
      _ ≤ max C_mom (max C_div (max C_wall 1)) * (‖y_low‖ * ‖lower v‖) := by
          gcongr
      _ = C_data * ‖lower v‖ := by dsimp [C_data]; ring
  · calc Lemma02Statement.wallHolderNorm L h₀ 1 ν b_low
        ≤ C_wall * ‖y₀.wall‖ := (hWallBd y₀.wall).2
      _ ≤ C_wall * (‖y_low‖ * ‖lower v‖) := mul_le_mul_of_nonneg_left hyWall hC_wall0
      _ ≤ max C_mom (max C_div (max C_wall 1)) * (‖y_low‖ * ‖lower v‖) := by
          gcongr
      _ = C_data * ‖lower v‖ := by dsimp [C_data]; ring
  · calc |c| ≤ 1 * (‖y_low‖ * ‖lower v‖) := by rw [one_mul]; exact hyAx
      _ ≤ max C_mom (max C_div (max C_wall 1)) * (‖y_low‖ * ‖lower v‖) := by
          gcongr
      _ = C_data * ‖lower v‖ := by dsimp [C_data]; ring
  · intro z
    rw [← liftCircle_velProfile_eq_kinematicVelocity hν₀.le hν₁.le hhCD3 hh₀ h₀.1 rfl (Dx v) z]
    exact congrArg (fun φ : HolderProfile L 2 ν ↦ liftCircle L φ z) (hDG_vel v)

end GlobalVelocityAndLinearizedBridge

end DropFormation.Manuscript.S07.Lemma03PeriodicMobility
