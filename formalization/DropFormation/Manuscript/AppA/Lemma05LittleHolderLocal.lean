import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge

/-!
# Local Boundary Assembly and Little-Hölder Propagation (`Lemma A.5`)

This module assembles the `LocalChart.boundary` branch of
`AppA.Lemma05Statement.localStatement`, parameterized by:

1. `BoundaryWeakApproxInput` (`Lemma05WeakApprox`): boundary weak-approximation
   Hölder regularity, quantitative estimate, and `LocalWeakSolution` transfer at
   the intermediate radius `r' = (r + R) / 2`.
2. `CurvedAprioriBoundaryLittleInput` (`Lemma05CurvedApriori`): the `1 ≤ k`
   curved-boundary little-Hölder propagation theorem from `U ∩ ball c r'` to
   `U ∩ ball c r`.

Once `Lemma05WeakApprox` and `Lemma05CurvedApriori` are finalized, `localStatement_boundary`
specializes `localStatement_boundary_of_inputs` directly.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal

open Filter MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma05Statement
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

noncomputable section

section BoundaryRestrictionHelpers

private theorem closedPatchJets_value_continuousOn_local {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) :
    ContinuousOn J.value (closure U) := by
  have hCont0 := J.continuous 0 (Nat.zero_le k)
  let ev : SpatialJet E F 0 →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := fun L => L Fin.elim0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun L => by
        change ‖L Fin.elim0‖ ≤ 1 * ‖L‖
        simpa only [Fin.prod_univ_zero, mul_one, one_mul] using L.le_opNorm Fin.elim0)
  exact ev.continuous.comp_continuousOn hCont0

/-- Any `HolderBudget` bound is nonnegative. -/
theorem holderBudget_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} {J : ClosedPatchJets U f k} {β B : ℝ}
    (hJ : HolderBudget J β B) : 0 ≤ B := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hM : ∀ i ∈ Finset.range (k + 1), 0 ≤ M i := fun i hi =>
    hBound.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  linarith [Finset.sum_nonneg hM, hBound.H_nonneg]

/-- Every `BoundaryChart` automatically carries a nonnegative graph bound `K`. -/
theorem boundaryChart_K_nonneg {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) : 0 ≤ K :=
  holderBudget_nonneg χ.budget

/-- Restrict `HolderData` to an open subset. -/
theorem holderData_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : E → F} {k : ℕ} {β B : ℝ} (hf : HolderData U f k β B) :
    HolderData V f k β B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  exact ⟨J.restrict hV hVU, M, H, hBound.restrict hV hVU, hSum⟩

/-- Restrict `LittleTop` to an open subset. -/
theorem littleTop_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (J : ClosedPatchJets U f k) (hL : LittleTop J β)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    LittleTop (J.restrict hV hVU) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy =>
    hMod x (closure_mono hVU hx) y (closure_mono hVU hy) hxy⟩

/-- Restrict `LittleData` to an open subset. -/
theorem littleData_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : E → F} {k : ℕ} {β : ℝ} (hf : LittleData U f k β) :
    LittleData V f k β := by
  obtain ⟨J, hL⟩ := hf
  exact ⟨J.restrict hV hVU, littleTop_restrict J hL hV hVU⟩

/-- Restrict `ForceBound` to an open subset. -/
theorem forceBound_restrict {U V : Set Cartesian} (hV : IsOpen V) (hVU : V ⊆ U)
    {β : ℝ} {f : Cartesian → Cartesian} {Bf : ℝ} {k : ℕ}
    (hf : ForceBound U β f Bf k) : ForceBound V β f Bf k := by
  cases k with
  | zero =>
    exact ⟨hf.1, hf.2.1.mono_measure (Measure.restrict_mono_set _ hVU),
      ae_restrict_of_ae_restrict_of_subset hVU hf.2.2⟩
  | succ _ =>
    exact holderData_restrict hV hVU hf

/-- Restrict `ForceLittle` to an open subset. -/
theorem forceLittle_restrict {U V : Set Cartesian} (hV : IsOpen V) (hVU : V ⊆ U)
    {β : ℝ} {f : Cartesian → Cartesian} {k : ℕ}
    (hf : ForceLittle U β f k) : ForceLittle V β f k := by
  cases k with
  | zero => trivial
  | succ _ => exact littleData_restrict hV hVU hf

/-- Restrict a `BoundaryChart` from radius `R` to a concentric radius `r ≤ R`. -/
def restrictBoundaryChart {U : Set Cartesian} {c : Cartesian} {R r : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (hrR : r ≤ R) :
    BoundaryChart U c r j β K where
  e := χ.e
  a := χ.a
  jets := χ.jets.restrict isOpen_ball (ball_subset_ball hrR)
  budget := by
    obtain ⟨M, H, hBound, hSum⟩ := χ.budget
    exact ⟨M, H, hBound.restrict isOpen_ball (ball_subset_ball hrR), hSum⟩
  domain := by
    have hBall : U ∩ ball c r = (U ∩ ball c R) ∩ ball c r := by
      ext x
      constructor
      · rintro ⟨hxU, hxr⟩; exact ⟨⟨hxU, ball_subset_ball hrR hxr⟩, hxr⟩
      · rintro ⟨⟨hxU, _⟩, hxr⟩; exact ⟨hxU, hxr⟩
    rw [hBall, χ.domain]
    ext x
    constructor
    · rintro ⟨⟨_, hxG⟩, hxr⟩; exact ⟨hxr, hxG⟩
    · rintro ⟨hxr, hxG⟩; exact ⟨⟨ball_subset_ball hrR hxr, hxG⟩, hxr⟩

theorem restrictBoundaryChart_wallPatch_subset {U : Set Cartesian} {c : Cartesian} {R r : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (hrR : r ≤ R) :
    (restrictBoundaryChart χ hrR).wallPatch ⊆ χ.wallPatch := by
  intro w hw
  exact ⟨ball_subset_ball hrR hw.1, ball_subset_ball hrR hw.2⟩

private lemma norm_w_le_graphPoint_sub {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (w : Transverse) :
    ‖w‖ ≤ ‖χ.graphPoint w - c‖ := by
  have hSub : χ.e (χ.graphPoint w - c) = WithLp.toLp 2 ![w 0, w 1, χ.a w] := by
    dsimp only [BoundaryChart.graphPoint]
    rw [add_sub_cancel_left, χ.e.apply_symm_apply]
  have hSq : ‖w‖ ^ 2 ≤ ‖WithLp.toLp 2 ![w 0, w 1, χ.a w]‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    nlinarith [sq_nonneg (χ.a w)]
  exact ((sq_le_sq₀ (norm_nonneg w) (norm_nonneg _)).mp hSq).trans_eq
    (by rw [← hSub, χ.e.norm_map])

/-- On tests supported inside `ball c r`, the wall pairing of a restricted
`BoundaryChart` coincides with that of the original chart. -/
theorem restrictBoundaryChart_wallPairing_eq {U : Set Cartesian} {c : Cartesian} {R r : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (hrR : r ≤ R)
    (b : Cartesian → Cartesian) {ψ : Cartesian → Cartesian} (hψ : tsupport ψ ⊆ ball c r) :
    (restrictBoundaryChart χ hrR).wallPairing b ψ = χ.wallPairing b ψ := by
  dsimp only [BoundaryChart.wallPairing, restrictBoundaryChart]
  have hZero : ∀ w : Transverse, w ∉ (restrictBoundaryChart χ hrR).wallPatch →
      ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w = 0 := by
    intro w hwNot
    have hψ0 : ψ (χ.graphPoint w) = 0 := by
      by_contra hne
      have hMem : χ.graphPoint w ∈ ball c r := hψ (subset_tsupport _ (Function.mem_support.mpr hne))
      have hwBall : w ∈ ball (0 : Transverse) r := by
        rw [mem_ball, dist_zero_right]
        exact (norm_w_le_graphPoint_sub χ w).trans_lt
          (by simpa [mem_ball, dist_eq_norm] using hMem)
      exact hwNot ⟨hwBall, hMem⟩
    simp [hψ0]
  have hL : (∫ w in (restrictBoundaryChart χ hrR).wallPatch,
      ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w) =
      ∫ w : Transverse, ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hZero
  have hR : (∫ w in χ.wallPatch,
      ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w) =
      ∫ w : Transverse, ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
      hZero w (fun hw' => hw (restrictBoundaryChart_wallPatch_subset χ hrR hw'))
  exact hL.trans hR.symm

private lemma continuous_horizontal : Continuous horizontal := by
  have hC0 : Continuous (fun y : Cartesian => y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have hC1 : Continuous (fun y : Cartesian => y 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have hPair : Continuous (fun y : Cartesian => (![y 0, y 1] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hC0
    · exact hC1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hPair

private lemma norm_horizontal_le (y : Cartesian) : ‖horizontal y‖ ≤ ‖y‖ := by
  have hSq : ‖horizontal y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [horizontal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- The open domain `U ∩ ball c R` of a `BoundaryChart` is open in `Cartesian`. -/
theorem isOpen_boundaryChart {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) :
    IsOpen (U ∩ ball c R) := by
  rw [χ.domain]
  have ha_cont : ContinuousOn χ.a (ball (0 : Transverse) R) :=
    χ.jets.contDiffOn.continuousOn
  have hMap : ContinuousOn (fun x : Cartesian => horizontal (χ.e (x - c))) (ball c R) :=
    (continuous_horizontal.comp (χ.e.continuous.comp (continuous_id.sub continuous_const))).continuousOn
  have hComp : ContinuousOn (fun x : Cartesian => χ.a (horizontal (χ.e (x - c)))) (ball c R) := by
    refine ha_cont.comp hMap fun x hx => ?_
    rw [mem_ball, dist_zero_right]
    have h1 := norm_horizontal_le (χ.e (x - c))
    rw [χ.e.norm_map] at h1
    exact h1.trans_lt (by simpa [mem_ball, dist_eq_norm] using hx)
  have hDiff : ContinuousOn
      (fun x : Cartesian => χ.e (x - c) 2 - χ.a (horizontal (χ.e (x - c)))) (ball c R) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (χ.e.continuous.comp (continuous_id.sub continuous_const))).continuousOn.sub hComp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxB : x ∈ ball c R := hx.1
  have hxPos : 0 < χ.e (x - c) 2 - χ.a (horizontal (χ.e (x - c))) := sub_pos.mpr hx.2
  have hAt : ContinuousAt
      (fun z : Cartesian => χ.e (z - c) 2 - χ.a (horizontal (χ.e (z - c)))) x :=
    (hDiff x hxB).continuousAt (isOpen_ball.mem_nhds hxB)
  have hPreNhds := hAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hxPos)
  filter_upwards [isOpen_ball.mem_nhds hxB, hPreNhds] with z hzB hzPos
  exact ⟨hzB, sub_pos.mp hzPos⟩

/-- The wall parameter patch `χ.wallPatch` of a `BoundaryChart` is open in `Transverse`. -/
theorem isOpen_wallPatch {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) :
    IsOpen χ.wallPatch := by
  have hContA : ContinuousOn χ.a (ball (0 : Transverse) R) := by
    refine (closedPatchJets_value_continuousOn_local χ.jets).mono subset_closure |>.congr ?_
    intro w hw
    exact (χ.jets.value_eq hw).symm
  have hContG : ContinuousOn χ.graphPoint (ball (0 : Transverse) R) := by
    refine continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn ?_)
    have hC0 : ContinuousOn (fun w : Transverse => w 0) (ball (0 : Transverse) R) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
    have hC1 : ContinuousOn (fun w : Transverse => w 1) (ball (0 : Transverse) R) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn
    have hPair : ContinuousOn (fun w : Transverse => (![w 0, w 1, χ.a w] : Fin 3 → ℝ))
        (ball (0 : Transverse) R) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact hC0
      · exact hC1
      · exact hContA
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn hPair
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hwBall : w ∈ ball (0 : Transverse) R := hw.1
  have hwG : χ.graphPoint w ∈ ball c R := hw.2
  have hEvBall : ∀ᶠ y in 𝓝 w, y ∈ ball (0 : Transverse) R := isOpen_ball.mem_nhds hwBall
  have hContAt : ContinuousAt χ.graphPoint w :=
    (hContG w hwBall).continuousAt (isOpen_ball.mem_nhds hwBall)
  have hEvG : ∀ᶠ y in 𝓝 w, χ.graphPoint y ∈ ball c R :=
    hContAt.preimage_mem_nhds (isOpen_ball.mem_nhds hwG)
  filter_upwards [hEvBall, hEvG] with y hyB hyG
  exact ⟨hyB, hyG⟩

/-- Replace `χ.wallPairing` with `(restrictBoundaryChart χ hrR).wallPairing` on `U ∩ ball c r`. -/
theorem localWeakSolution_restrictBoundaryChart {η : ℝ} {U : Set Cartesian} {c : Cartesian}
    {R r : ℝ} (hrR : r ≤ R) {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c r) (ball c r) χ.wallPairing u G p f Φ d b) :
    LocalWeakSolution η (U ∩ ball c r) (ball c r)
      (restrictBoundaryChart χ hrR).wallPairing u G p f Φ d b where
  velocity_memLp := hSol.velocity_memLp
  gradient_memLp := hSol.gradient_memLp
  pressure_memLp := hSol.pressure_memLp
  weakGradient := hSol.weakGradient
  divergence := hSol.divergence
  momentum ψ hψ hψc hψT := by
    rw [restrictBoundaryChart_wallPairing_eq χ hrR b hψT]
    exact hSol.momentum ψ hψ hψc hψT

end BoundaryRestrictionHelpers

section BoundaryAssembly

/-- Boundary weak-approximation Hölder regularity, quantitative estimate, and
`LocalWeakSolution` transfer on `U ∩ ball c r` (`Lemma05WeakApprox`). -/
def BoundaryWeakApproxInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R → 0 ≤ K →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
        (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
        LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b →
        ForceBound (U ∩ ball c R) β f Bf k →
        HolderData (U ∩ ball c R) Φ k β BΦ →
        HolderData (U ∩ ball c R) d k β Bd →
        (LocalChart.boundary χ).TractionData b k β Bb →
        ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
          ur =ᵐ[volume.restrict (U ∩ ball c r)] u ∧
          pr =ᵐ[volume.restrict (U ∩ ball c r)] p ∧
          HolderData (U ∩ ball c r) ur (k + 1) β Bu ∧
          HolderData (U ∩ ball c r) pr k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
            l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p) ∧
          LocalWeakSolution η (U ∩ ball c r) (ball c r) χ.wallPairing
            ur (fderiv ℝ ur) pr f Φ d b

/-- Qualitative `1 ≤ k` curved-boundary little-Hölder propagation for `HolderData`
boundary solutions (`Lemma05CurvedApriori`). -/
def CurvedAprioriBoundaryLittleInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ), 1 ≤ k →
    ∀ (r R K : ℝ), 0 < r → r < R → 0 ≤ K →
      ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
        (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (b : Cartesian → Cartesian) (Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ),
        LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u (fderiv ℝ u) p f Φ d b →
        HolderData (U ∩ ball c R) u (k + 1) β Bu₀ →
        HolderData (U ∩ ball c R) p k β Bp₀ →
        ForceBound (U ∩ ball c R) β f Bf k →
        HolderData (U ∩ ball c R) Φ k β BΦ →
        HolderData (U ∩ ball c R) d k β Bd →
        (LocalChart.boundary χ).TractionData b k β Bb →
        LittleTop χ.jets β →
        ForceLittle (U ∩ ball c R) β f k →
        LittleData (U ∩ ball c R) Φ k β →
        LittleData (U ∩ ball c R) d k β →
        (LocalChart.boundary χ).TractionLittle b k →
        LittleData (U ∩ ball c r) u (k + 1) β ∧ LittleData (U ∩ ball c r) p k β

/-- Assembly of the `LocalChart.boundary` branch of `AppA.Lemma05Statement.localStatement`
from weak-approximation Hölder regularity at `r' = (r + R) / 2` and curved a priori
little-Hölder propagation from `r'` to `r`. -/
theorem localStatement_boundary_of_inputs
    (hWeakApprox : BoundaryWeakApproxInput)
    (hCurvedLittle : CurvedAprioriBoundaryLittleInput) :
    ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
          LocalWeakSolution η (U ∩ ball c R) (ball c R)
            (LocalChart.boundary χ).wallPairing u G p f Φ d b →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          (LocalChart.boundary χ).TractionData b k β Bb →
          ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
            ur =ᵐ[volume.restrict (U ∩ ball c r)] u ∧
            pr =ᵐ[volume.restrict (U ∩ ball c r)] p ∧
            HolderData (U ∩ ball c r) ur (k + 1) β Bu ∧
            HolderData (U ∩ ball c r) pr k β Bp ∧
            Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
              l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p) ∧
            (1 ≤ k →
              (LocalChart.boundary χ).ChartLittle →
              ForceLittle (U ∩ ball c R) β f k →
              LittleData (U ∩ ball c R) Φ k β →
              LittleData (U ∩ ball c R) d k β →
              (LocalChart.boundary χ).TractionLittle b k →
              LittleData (U ∩ ball c r) ur (k + 1) β ∧
              LittleData (U ∩ ball c r) pr k β) := by
  intro η β hη hβ₀ hβ₁ k r R K hr hrR
  by_cases hK : 0 ≤ K
  · let r' : ℝ := (r + R) / 2
    have hr_r' : r < r' := by dsimp only [r']; linarith
    have hr'pos : 0 < r' := hr.trans hr_r'
    have hr'R : r' < R := by dsimp only [r']; linarith
    obtain ⟨C, hC0, hWA⟩ := hWeakApprox η β hη hβ₀ hβ₁ k r' R K hr'pos hr'R hK
    refine ⟨C, hC0, fun U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hFB hΦB hdB hBb => ?_⟩
    change LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b at hSol
    obtain ⟨ur, pr, Bu, Bp, hur_ae', hpr_ae', hur_hold', hpr_hold', hBound, hSol'⟩ :=
      hWA U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hFB hΦB hdB hBb
    let χ' : BoundaryChart U c r' (max 2 (k + 1)) β K := restrictBoundaryChart χ hr'R.le
    have hQr'_open : IsOpen (U ∩ ball c r') := isOpen_boundaryChart χ'
    have hQr_open : IsOpen (U ∩ ball c r) := isOpen_boundaryChart (restrictBoundaryChart χ hrR.le)
    have hSub_rr' : U ∩ ball c r ⊆ U ∩ ball c r' :=
      inter_subset_inter_right U (ball_subset_ball hr_r'.le)
    have hSub_r'R : U ∩ ball c r' ⊆ U ∩ ball c R :=
      inter_subset_inter_right U (ball_subset_ball hr'R.le)
    refine ⟨ur, pr, Bu, Bp,
      ae_restrict_of_ae_restrict_of_subset hSub_rr' hur_ae',
      ae_restrict_of_ae_restrict_of_subset hSub_rr' hpr_ae',
      holderData_restrict hQr_open hSub_rr' hur_hold',
      holderData_restrict hQr_open hSub_rr' hpr_hold',
      hBound, ?_⟩
    intro hk hChartL hFL hΦL hdL hbL
    have hSol'' : LocalWeakSolution η (U ∩ ball c r') (ball c r') χ'.wallPairing
        ur (fderiv ℝ ur) pr f Φ d b :=
      localWeakSolution_restrictBoundaryChart hr'R.le χ hSol'
    have hFB' : ForceBound (U ∩ ball c r') β f Bf k := forceBound_restrict hQr'_open hSub_r'R hFB
    have hΦB' : HolderData (U ∩ ball c r') Φ k β BΦ := holderData_restrict hQr'_open hSub_r'R hΦB
    have hdB' : HolderData (U ∩ ball c r') d k β Bd := holderData_restrict hQr'_open hSub_r'R hdB
    have hBb' : (LocalChart.boundary χ').TractionData b k β Bb :=
      holderData_restrict (isOpen_wallPatch χ') (restrictBoundaryChart_wallPatch_subset χ hr'R.le) hBb
    have hChartL' : LittleTop χ'.jets β :=
      littleTop_restrict χ.jets hChartL isOpen_ball (ball_subset_ball hr'R.le)
    have hFL' : ForceLittle (U ∩ ball c r') β f k := forceLittle_restrict hQr'_open hSub_r'R hFL
    have hΦL' : LittleData (U ∩ ball c r') Φ k β := littleData_restrict hQr'_open hSub_r'R hΦL
    have hdL' : LittleData (U ∩ ball c r') d k β := littleData_restrict hQr'_open hSub_r'R hdL
    have hbL' : (LocalChart.boundary χ').TractionLittle b k :=
      littleData_restrict (isOpen_wallPatch χ') (restrictBoundaryChart_wallPatch_subset χ hr'R.le) hbL
    exact hCurvedLittle η β hη hβ₀ hβ₁ k hk r r' K hr hr_r' hK U c χ' ur pr f Φ d b
      Bf BΦ Bd Bb Bu Bp hSol'' hur_hold' hpr_hold' hFB' hΦB' hdB' hBb'
      hChartL' hFL' hΦL' hdL' hbL'
  · refine ⟨0, le_rfl, fun U c χ => False.elim (hK (boundaryChart_K_nonneg χ))⟩

end BoundaryAssembly

end

end DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal
