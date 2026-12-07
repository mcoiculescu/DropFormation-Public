import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03GraphChart
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import DropFormation.Manuscript.AppA.Lemma03WeakExtension
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import DropFormation.Manuscript.AppA.Lemma05CapCompact
import DropFormation.Manuscript.AppA.Lemma05CapDivergence
import DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
import DropFormation.Manuscript.AppA.Lemma05CapHilbert
import DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
import DropFormation.Manuscript.AppA.Lemma05ChartCovariance
import DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
import DropFormation.Manuscript.AppA.Lemma05Hestenes
import DropFormation.Manuscript.AppA.Lemma05NormalShear
import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear
import DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
import DropFormation.Manuscript.AppA.Lemma05SobolevToSmooth
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05TubeCover
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Weak Approximation for Curved Boundary Stokes Solutions (`Lemma A.5`)

Proves `weak_approx_boundary_holder_of_inputs`, reducing `Lemma05Statement.localStatement`
on `LocalChart.boundary χ` (and the `LocalWeakSolution` / `fderiv` transfer needed for
little-Hölder bootstrapping) to:
1. `SmoothCapRegularityInput` (local smoothness upgrade on smooth-boundary caps, `Lemma05SobolevToSmooth`);
2. `CurvedAprioriBoundaryHolderInput` (uniform curved-boundary Schauder a priori estimate, `Lemma05CurvedApriori`);
3. `InteriorWeakHolderInput` (interior local Schauder estimate, `Lemma05InteriorSchauder`).
-/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter Function MeasureTheory Metric Set TopologicalSpace
open DropFormation
open DropFormation.Manuscript.AppA.Lemma03AffineTransport
open DropFormation.Manuscript.AppA.Lemma03GraphChart
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
open DropFormation.Manuscript.AppA.Lemma03WeakClosure
open DropFormation.Manuscript.AppA.Lemma03WeakCutoff
open DropFormation.Manuscript.AppA.Lemma03WeakExtension
open DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
open DropFormation.Manuscript.AppA.Lemma05CapCompact
open DropFormation.Manuscript.AppA.Lemma05CapDivergence
open DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
open DropFormation.Manuscript.AppA.Lemma05CapHilbert
open DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
open DropFormation.Manuscript.AppA.Lemma05ChartCovariance
open DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
open DropFormation.Manuscript.AppA.Lemma05Hestenes
open DropFormation.Manuscript.AppA.Lemma05MixedInverse
open DropFormation.Manuscript.AppA.Lemma05NormalShear
open DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05TubeCover
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-! ## Section 1: Parameterized Inputs, Chart Restriction, and `LocalWeakSolution` Transfer -/

section InputsAndTransfer

/-- Canonical wall graph point in normalized coordinates `(0, id)`. -/
def normGraphPoint (a : Transverse → ℝ) (w : Transverse) : Cartesian :=
  WithLp.toLp 2 ![w 0, w 1, a w]

/-- Canonical wall parameter patch inside `ball 0 R`. -/
def normWallPatch (a : Transverse → ℝ) (R : ℝ) : Set Transverse :=
  {w : Transverse | w ∈ ball (0 : Transverse) R ∧ normGraphPoint a w ∈ ball (0 : Cartesian) R}

/-- Canonical Euclidean wall area density of the graph `a`. -/
def normAreaDensity (a : Transverse → ℝ) (w : Transverse) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ a w‖ ^ 2)

/-- Canonical wall traction pairing in normalized coordinates `(0, id)`. -/
def normWallPairing (a : Transverse → ℝ) (R : ℝ) (b ψ : Cartesian → Cartesian) : ℝ :=
  ∫ w in normWallPatch a R,
    ⟪b (normGraphPoint a w), ψ (normGraphPoint a w)⟫_ℝ * normAreaDensity a w

/-- Local smoothness upgrade for normalized smooth-boundary weak Stokes solutions
(`Lemma05SobolevToSmooth`). -/
def SmoothCapRegularityInput : Prop :=
  ∀ {η : ℝ}, 0 < η → ∀ {R : ℝ}, 0 < R →
    ∀ {a : Transverse → ℝ}, ContDiff ℝ ∞ a →
    ∀ {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
      {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
      {b : Cartesian → Cartesian},
      LocalWeakSolution η
        {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
        (ball 0 R) (normWallPairing a R) u G p f Φ d b →
      ContDiffOn ℝ ∞ f (ball 0 R) →
      ContDiffOn ℝ ∞ Φ (ball 0 R) →
      ContDiffOn ℝ ∞ d (ball 0 R) →
      ContDiffOn ℝ ∞ b (ball 0 R) →
      ∀ (k : ℕ) (β : ℝ), 0 < β → β < 1 →
      ∀ {r : ℝ}, 0 < r → r < R →
      ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
        ur =ᵐ[volume.restrict {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2}] u ∧
        pr =ᵐ[volume.restrict {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2}] p ∧
        HolderData {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2} ur (k + 1) β Bu ∧
        HolderData {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2} pr k β Bp

/-- Uniform curved-boundary a priori Schauder estimate for solutions that already possess
qualitative `HolderData` on the outer chart (`Lemma05CurvedApriori.curved_apriori_boundary_holder`). -/
def CurvedAprioriBoundaryHolderInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R → 0 ≤ K →
    ∃ C : ℝ, 0 ≤ C ∧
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
        ∃ (Bu Bp : ℝ),
          HolderData (U ∩ ball c r) u (k + 1) β Bu ∧
          HolderData (U ∩ ball c r) p k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
            l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)

/-- Local interior Schauder estimate (`Lemma05InteriorSchauder.localStatement_interior`,
first five clauses). -/
def InteriorWeakHolderInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R : ℝ), 0 < r → r < R →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Cartesian)
        (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (b : Cartesian → Cartesian) (Bf BΦ Bd : ℝ),
        LocalWeakSolution η (ball c R) (ball c R) (fun _ _ => 0) u G p f Φ d b →
        ForceBound (ball c R) β f Bf k →
        HolderData (ball c R) Φ k β BΦ →
        HolderData (ball c R) d k β Bd →
        ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
          ur =ᵐ[volume.restrict (ball c r)] u ∧
          pr =ᵐ[volume.restrict (ball c r)] p ∧
          HolderData (ball c r) ur (k + 1) β Bu ∧
          HolderData (ball c r) pr k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd +
            l2Norm (ball c R) u + l2Norm (ball c R) p)

/-- Restrict a `BoundaryChart` from radius `R` to a concentric radius `r ≤ R`. -/
def restrictBoundaryChart {U : Set Cartesian} {c : Cartesian} {R r : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hrR : r ≤ R) :
    BoundaryChart U c r j β K where
  e := χ.e
  a := χ.a
  jets := χ.jets.restrict isOpen_ball (ball_subset_ball hrR)
  budget := by
    obtain ⟨M, H, hBound, hSum⟩ := χ.budget
    exact ⟨M, H, hBound.restrict isOpen_ball (ball_subset_ball hrR), hSum⟩
  domain := by
    have hBall : U ∩ ball c r = (U ∩ ball c R) ∩ ball c r := by
      ext x; constructor
      · rintro ⟨hxU, hxr⟩; exact ⟨⟨hxU, ball_subset_ball hrR hxr⟩, hxr⟩
      · rintro ⟨⟨hxU, _⟩, hxr⟩; exact ⟨hxU, hxr⟩
    rw [hBall, χ.domain]
    ext x; constructor
    · rintro ⟨⟨_, hxG⟩, hxr⟩; exact ⟨hxr, hxG⟩
    · rintro ⟨hxr, hxG⟩; exact ⟨⟨ball_subset_ball hrR hxr, hxG⟩, hxr⟩

theorem restrictBoundaryChart_wallPatch_subset {U : Set Cartesian} {c : Cartesian} {R r : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (hrR : r ≤ R) :
    (restrictBoundaryChart χ hrR).wallPatch ⊆ χ.wallPatch := by
  intro w hw
  exact ⟨ball_subset_ball hrR hw.1, ball_subset_ball hrR hw.2⟩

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
        have hSub : χ.e (χ.graphPoint w - c) = WithLp.toLp 2 ![w 0, w 1, χ.a w] := by
          dsimp only [BoundaryChart.graphPoint]
          rw [add_sub_cancel_left, χ.e.apply_symm_apply]
        have hSq : ‖w‖ ^ 2 ≤ ‖WithLp.toLp 2 ![w 0, w 1, χ.a w]‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_three]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          nlinarith [sq_nonneg (χ.a w)]
        have hW_le : ‖w‖ ≤ ‖χ.graphPoint w - c‖ := by
          refine ((sq_le_sq₀ (norm_nonneg w) (norm_nonneg _)).mp hSq).trans_eq ?_
          rw [← hSub, χ.e.norm_map]
        exact hW_le.trans_lt (by simpa [mem_ball, dist_eq_norm] using hMem)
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

@[simp] private theorem statement_horizontal_eq (y : Cartesian) :
    Lemma05Statement.horizontal y = Lemma05NormalShear.horizontal y := by
  ext i
  fin_cases i <;> rfl

theorem isOpen_boundaryChart {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) :
    IsOpen (U ∩ ball c R) := by
  rw [χ.domain]
  have ha_cont : ContinuousOn χ.a (ball (0 : Transverse) R) :=
    χ.jets.contDiffOn.continuousOn
  have hMap : ContinuousOn (fun x : Cartesian => Lemma05Statement.horizontal (χ.e (x - c)))
      (ball c R) := by
    have hEq : (fun x : Cartesian => Lemma05Statement.horizontal (χ.e (x - c))) =
        fun x => Lemma05NormalShear.horizontal (χ.e (x - c)) := funext fun x =>
      statement_horizontal_eq _
    rw [hEq]
    exact (Lemma05NormalShear.horizontal.continuous.comp
      (χ.e.continuous.comp (continuous_id.sub continuous_const))).continuousOn
  have hComp : ContinuousOn (fun x : Cartesian => χ.a (Lemma05Statement.horizontal (χ.e (x - c))))
      (ball c R) := by
    refine ha_cont.comp hMap fun x hx => ?_
    rw [mem_ball, dist_zero_right, statement_horizontal_eq]
    have h1 : ‖Lemma05NormalShear.horizontal (χ.e (x - c))‖ ≤ ‖χ.e (x - c)‖ :=
      (horizontalCLM.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_horizontalCLM_le)
    rw [χ.e.norm_map] at h1
    exact h1.trans_lt (by simpa [mem_ball, dist_eq_norm] using hx)
  have hDiff : ContinuousOn
      (fun x : Cartesian => χ.e (x - c) 2 - χ.a (Lemma05Statement.horizontal (χ.e (x - c))))
      (ball c R) :=
    ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous.comp
      (χ.e.continuous.comp (continuous_id.sub continuous_const))).continuousOn.sub hComp
  have hPre : IsOpen {x | x ∈ ball c R ∧ χ.a (Lemma05Statement.horizontal (χ.e (x - c))) < χ.e (x - c) 2} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxB : x ∈ ball c R := hx.1
    have hxPos : 0 < χ.e (x - c) 2 - χ.a (Lemma05Statement.horizontal (χ.e (x - c))) :=
      sub_pos.mpr hx.2
    have hAt : ContinuousAt (fun z : Cartesian =>
        χ.e (z - c) 2 - χ.a (Lemma05Statement.horizontal (χ.e (z - c)))) x :=
      (hDiff x hxB).continuousAt (isOpen_ball.mem_nhds hxB)
    have hPreNhds := hAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hxPos)
    filter_upwards [isOpen_ball.mem_nhds hxB, hPreNhds] with z hzB hzPos
    exact ⟨hzB, sub_pos.mp hzPos⟩
  change IsOpen {x | x ∈ ball c R ∧ χ.a (Lemma05Statement.horizontal (χ.e (x - c))) < χ.e (x - c) 2}
  exact hPre

theorem weakDerivative_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set Cartesian} (hQ : IsOpen Q) {u : Cartesian → F} (hu : ContDiffOn ℝ 1 u Q) :
    WeakDerivative volume Q u (fderiv ℝ u) := by
  classical
  intro e φ hφ hφc hφQ
  obtain ⟨κ, hκ, _hκc, hκQ, hκOne⟩ := exists_cutoff hφc.isCompact hQ hφQ
  let u_cut : Cartesian → F := fun x => if x ∈ Q then κ x • u x else 0
  have hu_cut : ContDiff ℝ 1 u_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport κ
    · have hxQ : x ∈ Q := hκQ hx
      have hEv : u_cut =ᶠ[𝓝 x] fun y => κ y • u y :=
        Filter.eventually_of_mem (hQ.mem_nhds hxQ) fun y hy => by simp [u_cut, hy]
      have hS : ContDiffAt ℝ 1 (fun y => κ y • u y) x :=
        (hκ.of_le (by simp)).contDiffAt.smul ((hu x hxQ).contDiffAt (hQ.mem_nhds hxQ))
      exact hS.congr_of_eventuallyEq hEv
    · have hEv : u_cut =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        have hy0 : κ y = 0 := hy
        dsimp only [u_cut]
        split_ifs with h
        · simp [hy0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hWD := weakDerivative_fderiv (μ := volume) (Ω := Q) hu_cut e φ hφ hφc hφQ
  have hEq_tsupp : ∀ x ∈ tsupport φ, u_cut x = u x ∧ fderiv ℝ u_cut x = fderiv ℝ u x := by
    intro x hx
    have hxQ : x ∈ Q := hφQ hx
    have hEvK : κ =ᶠ[𝓝 x] 1 := hκOne x hx
    have hEvU : u_cut =ᶠ[𝓝 x] u := by
      filter_upwards [hQ.mem_nhds hxQ, hEvK] with y hyQ hyK
      have hy1 : κ y = 1 := hyK
      simp [u_cut, hyQ, hy1]
    exact ⟨hEvU.eq_of_nhds, hEvU.fderiv_eq⟩
  have hL : (∫ x in Q, fderiv ℝ φ x e • u_cut x) = ∫ x in Q, fderiv ℝ φ x e • u x := by
    refine setIntegral_congr_fun hQ.measurableSet fun x _ => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [(hEq_tsupp x hx).1]
    · have hD0 : fderiv ℝ φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq.trans (by simp)
      simp [hD0]
  have hR : (∫ x in Q, φ x • fderiv ℝ u_cut x e) = ∫ x in Q, φ x • fderiv ℝ u x e := by
    refine setIntegral_congr_fun hQ.measurableSet fun x _ => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [(hEq_tsupp x hx).2]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  rw [hL, hR] at hWD
  exact hWD

theorem localWeakSolution_of_ae_eq_holder {η : ℝ} {U : Set Cartesian} {c : Cartesian} {R r : ℝ}
    (hrR : r ≤ R) {j k : ℕ} {β K Bu : ℝ}
    (χ : BoundaryChart U c R j β K)
    {u ur : Cartesian → Cartesian} {G : Cartesian → Tensor} {p pr : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b)
    (hur_ae : ur =ᵐ[volume.restrict (U ∩ ball c r)] u)
    (hpr_ae : pr =ᵐ[volume.restrict (U ∩ ball c r)] p)
    (hur_hold : HolderData (U ∩ ball c r) ur (k + 1) β Bu) :
    LocalWeakSolution η (U ∩ ball c r) (ball c r) χ.wallPairing ur (fderiv ℝ ur) pr f Φ d b := by
  let Qr := U ∩ ball c r
  let QR := U ∩ ball c R
  let χr := restrictBoundaryChart χ hrR
  have hQr_open : IsOpen Qr := isOpen_boundaryChart χr
  have hQR_open : IsOpen QR := isOpen_boundaryChart χ
  have hQr_sub : Qr ⊆ QR := inter_subset_inter_right U (ball_subset_ball hrR)
  have hRest_le : volume.restrict Qr ≤ volume.restrict QR := Measure.restrict_mono hQr_sub le_rfl
  obtain ⟨Ju, Mu, _Hu, hBu, _hSu⟩ := hur_hold
  have hur_c1 : ContDiffOn ℝ 1 ur Qr := Ju.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hWeak_ur : WeakDerivative volume Qr ur (fderiv ℝ ur) :=
    weakDerivative_of_contDiffOn hQr_open hur_c1
  have hWeak_u_Qr : WeakDerivative volume Qr u G := by
    intro v φ hφ hφc hφQr
    have hW := hSol.weakGradient v φ hφ hφc (hφQr.trans hQr_sub)
    have hZeroOutW : ∀ x : Cartesian, x ∉ Qr → x ∈ QR → φ x = 0 ∧ fderiv ℝ φ x = 0 := by
      intro x hxQr hxQR
      have hNotBall : x ∉ ball c r := fun hxb => hxQr ⟨hxQR.1, hxb⟩
      have hNotT : x ∉ tsupport φ := fun ht => hNotBall (hφQr ht).2
      exact ⟨image_eq_zero_of_notMem_tsupport hNotT,
        (notMem_tsupport_iff_eventuallyEq.mp hNotT).fderiv_eq.trans (by simp)⟩
    have hL : (∫ y in Qr, fderiv ℝ φ y v • u y) = ∫ y in QR, fderiv ℝ φ y v • u y := by
      rw [← integral_indicator hQr_open.measurableSet, ← integral_indicator hQR_open.measurableSet]
      congr 1; ext y
      by_cases hyQr : y ∈ Qr
      · simp [indicator_of_mem hyQr, indicator_of_mem (hQr_sub hyQr)]
      · by_cases hyQR : y ∈ QR
        · simp [indicator_of_notMem hyQr, indicator_of_mem hyQR, (hZeroOutW y hyQr hyQR).2]
        · simp [indicator_of_notMem hyQr, indicator_of_notMem hyQR]
    have hR : (∫ y in Qr, φ y • G y v) = ∫ y in QR, φ y • G y v := by
      rw [← integral_indicator hQr_open.measurableSet, ← integral_indicator hQR_open.measurableSet]
      congr 1; ext y
      by_cases hyQr : y ∈ Qr
      · simp [indicator_of_mem hyQr, indicator_of_mem (hQr_sub hyQr)]
      · by_cases hyQR : y ∈ QR
        · simp [indicator_of_notMem hyQr, indicator_of_mem hyQR, (hZeroOutW y hyQr hyQR).1]
        · simp [indicator_of_notMem hyQr, indicator_of_notMem hyQR]
    rw [hL, hR]
    exact hW
  have hWeak_ur_G : WeakDerivative volume Qr ur G := by
    intro v φ hφ hφc hφQr
    have hL : (∫ x in Qr, fderiv ℝ φ x v • ur x) = ∫ x in Qr, fderiv ℝ φ x v • u x := by
      refine integral_congr_ae ?_
      filter_upwards [hur_ae] with x hx
      rw [hx]
    rw [hL]
    exact hWeak_u_Qr v φ hφ hφc hφQr
  have hfderiv_mem : MemLp (fderiv ℝ ur) 2 (volume.restrict Qr) := by
    have hFin : IsFiniteMeasure (volume.restrict Qr) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (inter_subset_right : Qr ⊆ ball c r)) measure_ball_lt_top
    have hContF : ContinuousOn (fderiv ℝ ur) Qr :=
      hur_c1.continuousOn_fderivWithin hQr_open.uniqueDiffOn le_rfl |>.congr fun x hx =>
        (fderivWithin_eq_fderiv (hQr_open.uniqueDiffOn x hx)
          ((hur_c1.differentiableOn one_ne_zero x hx).differentiableAt (hQr_open.mem_nhds hx))).symm
    refine MemLp.of_bound (hContF.aestronglyMeasurable hQr_open.measurableSet) (Mu 1) ?_
    filter_upwards [ae_restrict_mem hQr_open.measurableSet] with x hx
    have hEqD : fderiv ℝ ur x =
        continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (Ju.jet 1 x) := by
      rw [Ju.agree 1 (by omega) hx, ← fderivWithin_eq_fderiv (hQr_open.uniqueDiffOn x hx)
        ((hur_c1.differentiableOn one_ne_zero x hx).differentiableAt (hQr_open.mem_nhds hx))]
      ext v i
      change (fderivWithin ℝ ur Qr x v).ofLp i =
        (iteratedFDerivWithin ℝ 1 ur Qr x (fun _ => v)).ofLp i
      rw [iteratedFDerivWithin_one_apply (hQr_open.uniqueDiffOn x hx)]
    rw [hEqD, LinearIsometryEquiv.norm_map]
    exact hBu.jet_le 1 (by omega) x (subset_closure hx)
  have hG_mem : MemLp G 2 (volume.restrict Qr) := hSol.gradient_memLp.mono_measure hRest_le
  have hG_ae : fderiv ℝ ur =ᵐ[volume.restrict Qr] G :=
    weakDerivative_unique hQr_open hWeak_ur hWeak_ur_G hfderiv_mem hG_mem
  refine ⟨?_, ?_, ?_, hWeak_ur, ?_, ?_⟩
  · exact (hSol.velocity_memLp.mono_measure hRest_le).ae_eq hur_ae.symm
  · exact (hSol.gradient_memLp.mono_measure hRest_le).ae_eq hG_ae.symm
  · exact (hSol.pressure_memLp.mono_measure hRest_le).ae_eq hpr_ae.symm
  · have hDiv_r : ∀ᵐ x ∂volume.restrict Qr, divergenceOf (G x) = d x :=
      ae_restrict_of_ae_restrict_of_subset hQr_sub hSol.divergence
    filter_upwards [hG_ae, hDiv_r] with x hGx hDx
    rw [hGx, hDx]
  · intro ψ hψ hψc hψr
    have hψR : tsupport ψ ⊆ ball c R := hψr.trans (ball_subset_ball hrR)
    have hZeroOut : ∀ x : Cartesian, x ∉ Qr → x ∈ QR → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
      intro x hxQr hxQR
      have hNotBall : x ∉ ball c r := fun hxb => hxQr ⟨hxQR.1, hxb⟩
      have hNotT : x ∉ tsupport ψ := fun ht => hNotBall (hψr ht)
      exact ⟨image_eq_zero_of_notMem_tsupport hNotT,
        (notMem_tsupport_iff_eventuallyEq.mp hNotT).fderiv_eq.trans (by simp)⟩
    have hLHS_congr :
        (∫ x in Qr, frobeniusPairing (stress η (pr x) (fderiv ℝ ur x) + Φ x) (fderiv ℝ ψ x)) =
          ∫ x in Qr, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hpr_ae, hG_ae] with x hpx hGx
      rw [hpx, hGx]
    have hLHS_QR :
        (∫ x in Qr, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x)) =
          ∫ x in QR, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x) := by
      rw [← integral_indicator hQr_open.measurableSet, ← integral_indicator hQR_open.measurableSet]
      congr 1; ext x
      by_cases hxQr : x ∈ Qr
      · simp [indicator_of_mem hxQr, indicator_of_mem (hQr_sub hxQr)]
      · by_cases hxQR : x ∈ QR
        · simp [indicator_of_notMem hxQr, indicator_of_mem hxQR, (hZeroOut x hxQr hxQR).2,
            frobeniusPairing]
        · simp [indicator_of_notMem hxQr, indicator_of_notMem hxQR]
    have hRHS_QR :
        (∫ x in Qr, ⟪f x, ψ x⟫_ℝ) = ∫ x in QR, ⟪f x, ψ x⟫_ℝ := by
      rw [← integral_indicator hQr_open.measurableSet, ← integral_indicator hQR_open.measurableSet]
      congr 1; ext x
      by_cases hxQr : x ∈ Qr
      · simp [indicator_of_mem hxQr, indicator_of_mem (hQr_sub hxQr)]
      · by_cases hxQR : x ∈ QR
        · simp [indicator_of_notMem hxQr, indicator_of_mem hxQR, (hZeroOut x hxQr hxQR).1]
        · simp [indicator_of_notMem hxQr, indicator_of_notMem hxQR]
    rw [hLHS_congr, hLHS_QR, hRHS_QR]
    exact hSol.momentum ψ hψ hψc hψR

end InputsAndTransfer

/-! ## Section 2: Finite Open-Cover Gluing for `ClosedPatchJets` and `HolderData` -/

section PatchGluing

private theorem closure_inter_open_sub {E : Type*} [TopologicalSpace E]
    {U B : Set E} (hB : IsOpen B) : closure U ∩ B ⊆ closure (U ∩ B) := by
  intro x ⟨hxU, hxB⟩
  rw [_root_.mem_closure_iff]
  intro s hs hxs
  obtain ⟨y, ⟨hys, hyB⟩, hyU⟩ := _root_.mem_closure_iff.mp hxU (s ∩ B) (hs.inter hB) ⟨hxs, hxB⟩
  exact ⟨y, hys, hyU, hyB⟩

private theorem eqOn_open_of_ae_eq_loc {E : Type*} [NormedAddCommGroup E]
    {O : Set Cartesian} (hO : IsOpen O) {f g : Cartesian → E}
    (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hAe : f =ᵐ[volume.restrict O] g) : EqOn f g O := by
  intro x hxO
  by_contra hNe
  have hDiff : ContinuousWithinAt (fun y => ‖f y - g y‖) O x :=
    (hf.sub hg).norm x hxO
  have hPos : 0 < ‖f x - g x‖ := norm_sub_pos_iff.mpr hNe
  have hNhds : ∀ᶠ y in 𝓝[O] x, 0 < ‖f y - g y‖ :=
    hDiff.eventually (Ioi_mem_nhds hPos)
  rw [eventually_nhdsWithin_iff] at hNhds
  obtain ⟨s, hs_prop, hs_open, hxs⟩ := _root_.eventually_nhds_iff.mp hNhds
  have hInter_open : IsOpen (s ∩ O) := hs_open.inter hO
  have hInter_ne : (s ∩ O).Nonempty := ⟨x, hxs, hxO⟩
  have hPosMeas : 0 < volume (s ∩ O) := hInter_open.measure_pos volume hInter_ne
  have hAeO := (ae_restrict_iff' hO.measurableSet).mp hAe
  have hNull : volume {y | ¬(y ∈ O → f y = g y)} = 0 := by rwa [← ae_iff]
  have hSub : s ∩ O ⊆ {y | ¬(y ∈ O → f y = g y)} := by
    intro y ⟨hys, hyO⟩ hImp
    exact (hs_prop y hys hyO).ne' (norm_sub_eq_zero_iff.mpr (hImp hyO))
  exact hPosMeas.ne' (measure_mono_null hSub hNull)

/-- Glue finitely many local `HolderData` representatives on balls covering `closure V`
into a single `HolderData` representative on the open set `V`. -/
theorem glue_open_cover_holder
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Set Cartesian} (hV : IsOpen V) (hV_ne : (closure V).Nonempty)
    {m : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β)
    {I : Type} [Fintype I] (c : I → Cartesian) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hCov : closure V ⊆ ⋃ i, ball (c i) (r i / 2))
    (w_ref : Cartesian → F) (loc : I → Cartesian → F)
    (J_loc : ∀ i, ClosedPatchJets (V ∩ ball (c i) (r i)) (loc i) m)
    (hAe : ∀ i, loc i =ᵐ[volume.restrict (V ∩ ball (c i) (r i))] w_ref)
    {B_loc : ℝ} (hB_nn : 0 ≤ B_loc) (hBud : ∀ i, HolderBudget (J_loc i) β B_loc) :
    ∃ (w_glob : Cartesian → F) (B_glob : ℝ),
      0 ≤ B_glob ∧
      w_glob =ᵐ[volume.restrict V] w_ref ∧
      HolderData V w_glob m β B_glob := by
  classical
  have hI_ne : Nonempty I := by
    obtain ⟨x₀, hx₀⟩ := hV_ne
    obtain ⟨i, _⟩ := mem_iUnion.mp (hCov hx₀)
    exact ⟨i⟩
  let O : I → Set Cartesian := fun i => V ∩ ball (c i) (r i)
  have hO_open : ∀ i, IsOpen (O i) := fun i => hV.inter isOpen_ball
  let U_cov : Set Cartesian := ⋃ i, ball (c i) (r i / 2)
  let idxOf : ∀ x : Cartesian, x ∈ U_cov → I := fun _ hx => Classical.choose (mem_iUnion.mp hx)
  have hIdxOf : ∀ x (hx : x ∈ U_cov), x ∈ ball (c (idxOf x hx)) (r (idxOf x hx) / 2) :=
    fun x hx => Classical.choose_spec (mem_iUnion.mp hx)
  let w_glob : Cartesian → F := fun x => if hx : x ∈ U_cov then loc (idxOf x hx) x else 0
  let jet_glob : ∀ q : ℕ, Cartesian → SpatialJet Cartesian F q := fun q x =>
    if hx : x ∈ U_cov then (J_loc (idxOf x hx)).jet q x else 0
  have hOverlap : ∀ i₁ i₂ : I,
      EqOn (loc i₁) (loc i₂) (O i₁ ∩ O i₂) ∧
      ∀ q ≤ m, ∀ x ∈ closure (O i₁ ∩ O i₂), (J_loc i₁).jet q x = (J_loc i₂).jet q x := by
    intro i₁ i₂
    have hO12_open : IsOpen (O i₁ ∩ O i₂) := (hO_open i₁).inter (hO_open i₂)
    have hAe1 : loc i₁ =ᵐ[volume.restrict (O i₁ ∩ O i₂)] w_ref :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAe i₁)
    have hAe2 : loc i₂ =ᵐ[volume.restrict (O i₁ ∩ O i₂)] w_ref :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAe i₂)
    have hCont1 : ContinuousOn (loc i₁) (O i₁ ∩ O i₂) :=
      ((closedPatchJets_value_continuousOn (J_loc i₁)).mono (inter_subset_left.trans subset_closure)).congr
        fun z hz => ((J_loc i₁).value_eq (show z ∈ V ∩ ball (c i₁) (r i₁) from hz.1)).symm
    have hCont2 : ContinuousOn (loc i₂) (O i₁ ∩ O i₂) :=
      ((closedPatchJets_value_continuousOn (J_loc i₂)).mono (inter_subset_right.trans subset_closure)).congr
        fun z hz => ((J_loc i₂).value_eq (show z ∈ V ∩ ball (c i₂) (r i₂) from hz.2)).symm
    have hEqO : EqOn (loc i₁) (loc i₂) (O i₁ ∩ O i₂) :=
      eqOn_open_of_ae_eq_loc hO12_open hCont1 hCont2 (hAe1.trans hAe2.symm)
    refine ⟨hEqO, fun q hq x hx => ?_⟩
    exact closedPatchJets_jet_agree_inter (J_loc i₁) (J_loc i₂) hEqO hq hx
  have hAgree_open : ∀ i : I, ∀ {x : Cartesian}, x ∈ O i →
      w_glob x = loc i x ∧ ∀ q ≤ m, jet_glob q x = (J_loc i).jet q x := by
    intro i x hxO
    have hxU : x ∈ U_cov := hCov (subset_closure hxO.1)
    have hx0 : x ∈ O (idxOf x hxU) :=
      ⟨hxO.1, ball_subset_ball (by linarith [hr (idxOf x hxU)]) (hIdxOf x hxU)⟩
    have hOv := hOverlap (idxOf x hxU) i
    refine ⟨?_, fun q hq => ?_⟩
    · dsimp only [w_glob]
      simp only [hxU, ↓reduceDIte]
      exact hOv.1 ⟨hx0, hxO⟩
    · dsimp only [jet_glob]
      simp only [hxU, ↓reduceDIte]
      exact hOv.2 q hq x (subset_closure ⟨hx0, hxO⟩)
  have hAgree_clos : ∀ i : I, ∀ {x : Cartesian}, x ∈ closure V ∩ ball (c i) (r i) →
      ∀ q ≤ m, jet_glob q x = (J_loc i).jet q x := by
    intro i x ⟨hxV, hxBi⟩ q hq
    have hxU : x ∈ U_cov := hCov hxV
    have hxBj : x ∈ ball (c (idxOf x hxU)) (r (idxOf x hxU)) :=
      ball_subset_ball (by linarith [hr (idxOf x hxU)]) (hIdxOf x hxU)
    have hxC : x ∈ closure (O (idxOf x hxU) ∩ O i) := by
      have hSub : closure V ∩ (ball (c (idxOf x hxU)) (r (idxOf x hxU)) ∩ ball (c i) (r i)) ⊆
          closure (O (idxOf x hxU) ∩ O i) := by
        have hEqSet : O (idxOf x hxU) ∩ O i =
            V ∩ (ball (c (idxOf x hxU)) (r (idxOf x hxU)) ∩ ball (c i) (r i)) := by
          ext y; simp [O]; tauto
        rw [hEqSet]
        exact closure_inter_open_sub (isOpen_ball.inter isOpen_ball)
      exact hSub ⟨hxV, hxBj, hxBi⟩
    dsimp only [jet_glob]
    simp only [hxU, ↓reduceDIte]
    exact (hOverlap (idxOf x hxU) i).2 q hq x hxC
  have hContDiff : ContDiffOn ℝ m w_glob V := by
    intro x hxV
    have hxU : x ∈ U_cov := hCov (subset_closure hxV)
    let i := idxOf x hxU
    have hxO : x ∈ O i := ⟨hxV, ball_subset_ball (by linarith [hr i]) (hIdxOf x hxU)⟩
    have hContO : ContDiffOn ℝ (m : ℕ∞ω) w_glob (O i) :=
      ((J_loc i).contDiffOn).congr fun y hy => (hAgree_open i hy).1
    exact ((hContO x hxO).contDiffAt (IsOpen.mem_nhds (hO_open i) hxO)).contDiffWithinAt
  have hAgree : ∀ q ≤ m, EqOn (jet_glob q) (iteratedFDerivWithin ℝ q w_glob V) V := by
    intro q hq x hxV
    have hxU : x ∈ U_cov := hCov (subset_closure hxV)
    let i := idxOf x hxU
    have hxO : x ∈ O i := ⟨hxV, ball_subset_ball (by linarith [hr i]) (hIdxOf x hxU)⟩
    rw [(hAgree_open i hxO).2 q hq, (J_loc i).agree q hq hxO]
    have hEqO : EqOn (loc i) w_glob (O i) := fun y hy => (hAgree_open i hy).1.symm
    have h1 := iteratedFDerivWithin_congr (𝕜 := ℝ) hEqO hxO q
    have h2 := iteratedFDerivWithin_subset (inter_subset_left : O i ⊆ V)
      (hO_open i).uniqueDiffOn hV.uniqueDiffOn (hContDiff.of_le (by exact_mod_cast hq)) hxO
    exact h1.trans h2
  have hContJ : ∀ q ≤ m, ContinuousOn (jet_glob q) (closure V) := by
    intro q hq x hxV
    have hxU : x ∈ U_cov := hCov hxV
    let i := idxOf x hxU
    have hxBi : x ∈ ball (c i) (r i) := ball_subset_ball (by linarith [hr i]) (hIdxOf x hxU)
    have hClosSub : closure V ∩ ball (c i) (r i) ⊆ closure (O i) :=
      closure_inter_open_sub isOpen_ball
    have hContLoc : ContinuousOn ((J_loc i).jet q) (closure V ∩ ball (c i) (r i)) :=
      ((J_loc i).continuous q hq).mono hClosSub
    have hCong : EqOn (jet_glob q) ((J_loc i).jet q) (closure V ∩ ball (c i) (r i)) :=
      fun y hy => hAgree_clos i hy q hq
    have hCw : ContinuousWithinAt (jet_glob q) (closure V ∩ ball (c i) (r i)) x :=
      (hContLoc.congr hCong) x ⟨hxV, hxBi⟩
    have hBallNhds : ball (c i) (r i) ∈ 𝓝[closure V] x :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxBi)
    exact hCw.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hBallNhds)
  let J_glob : ClosedPatchJets V w_glob m :=
    { isOpen := hV
      contDiffOn := hContDiff
      jet := jet_glob
      agree := hAgree
      continuous := hContJ }
  have hAe_glob : w_glob =ᵐ[volume.restrict V] w_ref := by
    change ∀ᵐ x ∂volume.restrict V, w_glob x = w_ref x
    rw [ae_restrict_iff' hV.measurableSet, ae_iff]
    let N := fun i => {x | ¬(x ∈ O i → loc i x = w_ref x)}
    have hNull_i : ∀ i, volume (N i) = 0 := fun i => by
      have hAei := (ae_restrict_iff' (hO_open i).measurableSet).mp (hAe i)
      rwa [ae_iff] at hAei
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hNull_i)
    by_contra hNot
    apply hx
    intro hxV
    have hxU : x ∈ U_cov := hCov (subset_closure hxV)
    let i := idxOf x hxU
    have hxO : x ∈ O i := ⟨hxV, ball_subset_ball (by linarith [hr i]) (hIdxOf x hxU)⟩
    have hNotNi : x ∉ N i := fun hMem => hNot (mem_iUnion.mpr ⟨i, hMem⟩)
    have hImp : x ∈ O i → loc i x = w_ref x := by
      simpa [N] using hNotNi
    exact (hAgree_open i hxO).1.trans (hImp hxO)
  have hFin_ne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  let δ_step : ℝ := (Finset.univ : Finset I).inf' hFin_ne (fun i => r i / 2)
  have hδ_pos : 0 < δ_step :=
    (Finset.lt_inf'_iff hFin_ne).mpr fun i _ => half_pos (hr i)
  have hδ_le : ∀ i, δ_step ≤ r i / 2 := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hLocJet_le : ∀ i, ∀ q ≤ m, ∀ x ∈ closure (O i), ‖(J_loc i).jet q x‖ ≤ B_loc := by
    intro i q hq x hx
    obtain ⟨Mi, Hi, hBi, hSi⟩ := hBud i
    have hMi_nn : ∀ j ∈ Finset.range (m + 1), 0 ≤ Mi j := fun j hj =>
      hBi.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hMi_le : Mi q ≤ B_loc := by
      have h1 : Mi q ≤ ∑ j ∈ Finset.range (m + 1), Mi j :=
        Finset.single_le_sum hMi_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
      linarith [hBi.H_nonneg]
    exact (hBi.jet_le q hq x hx).trans hMi_le
  have hLocInc_le : ∀ i, ∀ x ∈ closure (O i), ∀ y ∈ closure (O i), x ≠ y →
      ‖(J_loc i).jet m x - (J_loc i).jet m y‖ ≤ B_loc * dist x y ^ β := by
    intro i x hx y hy hxy
    obtain ⟨Mi, Hi, hBi, hSi⟩ := hBud i
    have hMi_nn : ∀ j ∈ Finset.range (m + 1), 0 ≤ Mi j := fun j hj =>
      hBi.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hSum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), Mi j := Finset.sum_nonneg hMi_nn
    have hHi_le : Hi ≤ B_loc := by linarith
    exact (hBi.increment_le x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right hHi_le (Real.rpow_nonneg dist_nonneg _))
  let M_glob : ℕ → ℝ := fun _ => B_loc
  let H_glob : ℝ := max 1 (2 / δ_step ^ β) * B_loc
  have hH_nn : 0 ≤ H_glob := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hB_nn
  have hBound_glob : J_glob.HolderBound β M_glob H_glob := by
    refine ⟨fun _ _ => hB_nn, hH_nn, ?_, ?_⟩
    · intro q hq x hxV
      have hxU : x ∈ U_cov := hCov hxV
      let i := idxOf x hxU
      have hxBi : x ∈ ball (c i) (r i) := ball_subset_ball (by linarith [hr i]) (hIdxOf x hxU)
      have hxOi : x ∈ closure (O i) := closure_inter_open_sub isOpen_ball ⟨hxV, hxBi⟩
      change ‖jet_glob q x‖ ≤ B_loc
      rw [hAgree_clos i ⟨hxV, hxBi⟩ q hq]
      exact hLocJet_le i q hq x hxOi
    · intro x hxV y hyV hxy
      change ‖jet_glob m x - jet_glob m y‖ ≤ H_glob * dist x y ^ β
      by_cases hNear : dist x y < δ_step
      · have hxU : x ∈ U_cov := hCov hxV
        let i := idxOf x hxU
        have hxBi_half : x ∈ ball (c i) (r i / 2) := hIdxOf x hxU
        have hxBi : x ∈ ball (c i) (r i) := ball_subset_ball (by linarith [hr i]) hxBi_half
        have hyBi : y ∈ ball (c i) (r i) := by
          rw [mem_ball] at hxBi_half ⊢
          calc dist y (c i) ≤ dist y x + dist x (c i) := dist_triangle _ _ _
            _ = dist x y + dist x (c i) := by rw [dist_comm]
            _ < δ_step + r i / 2 := add_lt_add hNear hxBi_half
            _ ≤ r i / 2 + r i / 2 := by linarith [hδ_le i]
            _ = r i := add_halves _
        have hxOi : x ∈ closure (O i) := closure_inter_open_sub isOpen_ball ⟨hxV, hxBi⟩
        have hyOi : y ∈ closure (O i) := closure_inter_open_sub isOpen_ball ⟨hyV, hyBi⟩
        rw [hAgree_clos i ⟨hxV, hxBi⟩ m le_rfl, hAgree_clos i ⟨hyV, hyBi⟩ m le_rfl]
        have h1 : B_loc ≤ H_glob :=
          le_mul_of_one_le_left hB_nn (le_max_left 1 _)
        exact (hLocInc_le i x hxOi y hyOi hxy).trans
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _))
      · have hFar : δ_step ≤ dist x y := not_lt.mp hNear
        have hxU : x ∈ U_cov := hCov hxV
        have hyU : y ∈ U_cov := hCov hyV
        let ix := idxOf x hxU
        let iy := idxOf y hyU
        have hxBx : x ∈ ball (c ix) (r ix) := ball_subset_ball (by linarith [hr ix]) (hIdxOf x hxU)
        have hyBy : y ∈ ball (c iy) (r iy) := ball_subset_ball (by linarith [hr iy]) (hIdxOf y hyU)
        have hxOx : x ∈ closure (O ix) := closure_inter_open_sub isOpen_ball ⟨hxV, hxBx⟩
        have hyOy : y ∈ closure (O iy) := closure_inter_open_sub isOpen_ball ⟨hyV, hyBy⟩
        rw [hAgree_clos ix ⟨hxV, hxBx⟩ m le_rfl, hAgree_clos iy ⟨hyV, hyBy⟩ m le_rfl]
        have hNorm : ‖(J_loc ix).jet m x - (J_loc iy).jet m y‖ ≤ 2 * B_loc := by
          calc ‖(J_loc ix).jet m x - (J_loc iy).jet m y‖
              ≤ ‖(J_loc ix).jet m x‖ + ‖(J_loc iy).jet m y‖ := norm_sub_le _ _
            _ ≤ B_loc + B_loc := add_le_add (hLocJet_le ix m le_rfl x hxOx)
                (hLocJet_le iy m le_rfl y hyOy)
            _ = 2 * B_loc := by ring
        have hPow : δ_step ^ β ≤ dist x y ^ β :=
          Real.rpow_le_rpow hδ_pos.le hFar hβ₀
        have hδPow : 0 < δ_step ^ β := Real.rpow_pos_of_pos hδ_pos β
        have h2 : 2 ≤ (2 / δ_step ^ β) * dist x y ^ β := by
          calc (2 : ℝ) = (2 / δ_step ^ β) * δ_step ^ β := by field_simp [hδPow.ne']
            _ ≤ (2 / δ_step ^ β) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (by positivity)
        calc ‖(J_loc ix).jet m x - (J_loc iy).jet m y‖
            ≤ 2 * B_loc := hNorm
          _ ≤ ((2 / δ_step ^ β) * dist x y ^ β) * B_loc :=
              mul_le_mul_of_nonneg_right h2 hB_nn
          _ = ((2 / δ_step ^ β) * B_loc) * dist x y ^ β := by ring
          _ ≤ H_glob * dist x y ^ β := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
              exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hB_nn
  let B_glob : ℝ := ((m + 1 : ℝ) + max 1 (2 / δ_step ^ β)) * B_loc
  have hB_glob_nn : 0 ≤ B_glob := by positivity
  refine ⟨w_glob, B_glob, hB_glob_nn, hAe_glob, J_glob, M_glob, H_glob, hBound_glob, ?_⟩
  have hSum : (∑ q ∈ Finset.range (m + 1), M_glob q) + H_glob = B_glob := by
    simp only [M_glob, Finset.sum_const, Finset.card_range, nsmul_eq_mul, H_glob, B_glob]
    push_cast
    ring
  exact hSum.le

end PatchGluing

/-! ## Section 3: Rigid Normalization, Smooth Graph & Data Mollification, and `C¹` Wall FTC -/

section SmoothGraphAndDataApprox

private def nPhysToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (x : Cartesian) :
    Cartesian :=
  e (x - c)

private def nChartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (y : Cartesian) :
    Cartesian :=
  c + e.symm y

private lemma nChartToPhys_nPhysToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (x : Cartesian) : nChartToPhys c e (nPhysToChart c e x) = x := by
  simp [nChartToPhys, nPhysToChart]

private lemma nPhysToChart_nChartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (y : Cartesian) : nPhysToChart c e (nChartToPhys c e y) = y := by
  simp [nChartToPhys, nPhysToChart]

private def nChartToPhysHomeo (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    Cartesian ≃ₜ Cartesian where
  toFun := nChartToPhys c e
  invFun := nPhysToChart c e
  left_inv := nPhysToChart_nChartToPhys c e
  right_inv := nChartToPhys_nPhysToChart c e
  continuous_toFun := continuous_const.add e.symm.continuous
  continuous_invFun := e.continuous.comp (continuous_id.sub continuous_const)

private lemma measurePreserving_nChartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    MeasurePreserving (nChartToPhys c e) volume volume :=
  (measurePreserving_add_left volume c).comp e.symm.measurePreserving

private lemma contDiff_nPhysToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    ContDiff ℝ ∞ (nPhysToChart c e) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma contDiff_nChartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    ContDiff ℝ ∞ (nChartToPhys c e) :=
  contDiff_const.add e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

private lemma hasFDerivAt_comp_nChartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : Cartesian → F} {y : Cartesian}
    {D : Cartesian →L[ℝ] F} (hD : HasFDerivAt ψ D (nChartToPhys c e y)) :
    HasFDerivAt (fun z => ψ (nChartToPhys c e z))
      (D.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) y := by
  have hAff : HasFDerivAt (nChartToPhys c e)
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap y :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add c
  exact hD.comp y hAff

private lemma hasFDerivAt_comp_nPhysToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : Cartesian → F} {x : Cartesian}
    {D : Cartesian →L[ℝ] F} (hD : HasFDerivAt ψ D (nPhysToChart c e x)) :
    HasFDerivAt (fun z => ψ (nPhysToChart c e z))
      (D.comp e.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have hAff : HasFDerivAt (nPhysToChart c e)
      e.toContinuousLinearEquiv.toContinuousLinearMap x :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const c)
  exact hD.comp x hAff

private def nConjCLM (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) : Tensor :=
  (e.toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] private lemma nConjCLM_apply (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) (v : Cartesian) :
    nConjCLM e A v = e (A (e.symm v)) := rfl

private lemma memLp_nConjCLM {μ : Measure Cartesian} (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {A : Cartesian → Tensor} (hA : MemLp A 2 μ) :
    MemLp (fun y => nConjCLM e (A y)) 2 μ := by
  let L : Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian e.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  exact L.comp_memLp' hA

private lemma continuousOn_nChartToPhys_closure {U : Set Cartesian} (c : Cartesian)
    (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    MapsTo (nChartToPhys c e) (closure (nPhysToChart c e '' U)) (closure U) := by
  intro y hy
  have hImg : ⇑(nChartToPhysHomeo c e) '' (nPhysToChart c e '' U) = U := by
    ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change nChartToPhys c e (nPhysToChart c e z) ∈ U
      rw [nChartToPhys_nPhysToChart]
      exact hz
    · intro hx
      refine ⟨nPhysToChart c e x, ⟨x, hx, rfl⟩, nChartToPhys_nPhysToChart c e x⟩
  have hSub := (nChartToPhysHomeo c e).continuous.continuousOn.image_closure
    (s := nPhysToChart c e '' U)
  rw [hImg] at hSub
  exact hSub (mem_image_of_mem _ hy)

private lemma norm_compContinuousLinearMap_isometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {j : ℕ} (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (T : SpatialJet Cartesian F j) :
    ‖T.compContinuousLinearMap (fun _ => e.symm.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤ ‖T‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun v => ?_
  calc ‖T (fun i => e.symm (v i))‖
      ≤ ‖T‖ * ∏ i : Fin j, ‖e.symm (v i)‖ := T.le_opNorm _
    _ = ‖T‖ * ∏ i : Fin j, ‖v i‖ := by simp only [e.symm.norm_map]

private def closedPatchJets_affineIsometry_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Cartesian} (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {g : Cartesian → F} {k : ℕ} (J : ClosedPatchJets U g k) :
    ClosedPatchJets (nPhysToChart c e '' U) (fun y => g (nChartToPhys c e y)) k := by
  let V := nPhysToChart c e '' U
  have hV_open : IsOpen V := (nChartToPhysHomeo c e).symm.isOpenMap U J.isOpen
  let L : Cartesian →L[ℝ] Cartesian := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hPreV : (fun y => c + L y) ⁻¹' U = V := by
    ext y; constructor
    · intro hy; exact ⟨c + L y, hy, by simp [nPhysToChart, L]⟩
    · rintro ⟨x, hx, rfl⟩; simpa [nPhysToChart, L] using hx
  have hU_shift_open : IsOpen ((fun z => c + z) ⁻¹' U) :=
    J.isOpen.preimage (continuous_const.add continuous_id)
  have hPreL : L ⁻¹' ((fun z => c + z) ⁻¹' U) = V := hPreV
  have hMapV : MapsTo (nChartToPhys c e) V U := fun y hy => by
    change c + L y ∈ U
    rwa [← hPreV] at hy
  have hContDiff : ContDiffOn ℝ k (fun y => g (nChartToPhys c e y)) V :=
    J.contDiffOn.comp ((contDiff_nChartToPhys c e).of_le (by simp)).contDiffOn hMapV
  let compL (j : ℕ) : SpatialJet Cartesian F j →L[ℝ] SpatialJet Cartesian F j :=
    LinearMap.mkContinuous
      { toFun := fun T => T.compContinuousLinearMap (fun _ => L)
        map_add' := fun T₁ T₂ => by ext v; simp
        map_smul' := fun r T => by ext v; simp }
      1
      (fun T => by
        change ‖T.compContinuousLinearMap (fun _ => L)‖ ≤ 1 * ‖T‖
        rw [one_mul]
        exact norm_compContinuousLinearMap_isometry e T)
  exact
    { isOpen := hV_open
      contDiffOn := hContDiff
      jet := fun j y => (J.jet j (nChartToPhys c e y)).compContinuousLinearMap (fun _ => L)
      agree := by
        intro j hj y hy
        have hyU : nChartToPhys c e y ∈ U := hMapV hy
        have hShift_agree :
            iteratedFDerivWithin ℝ j (fun z => g (c + z)) ((fun z => c + z) ⁻¹' U) (L y) =
              iteratedFDerivWithin ℝ j g U (c + L y) := by
          have hyShift : L y ∈ (fun z => c + z) ⁻¹' U := by simpa [nChartToPhys, L] using hyU
          rw [iteratedFDerivWithin_of_isOpen (f := fun z => g (c + z)) j hU_shift_open hyShift]
          change iteratedFDeriv ℝ j (fun z => g (c + z)) (L y) =
            iteratedFDerivWithin ℝ j g U (c + L y)
          rw [iteratedFDerivWithin_of_isOpen (f := g) j J.isOpen (by simpa [nChartToPhys, L] using hyU),
            iteratedFDeriv_comp_add_left]
        have hRight := e.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
          (fun z => g (c + z)) hU_shift_open.uniqueDiffOn (by simpa [nChartToPhys, L] using hyU) j
        change iteratedFDerivWithin ℝ j (fun y => g (c + L y)) (L ⁻¹' ((fun z => c + z) ⁻¹' U)) y =
          (iteratedFDerivWithin ℝ j (fun z => g (c + z)) ((fun z => c + z) ⁻¹' U) (L y)).compContinuousLinearMap
            (fun _ => L) at hRight
        rw [hPreL, hShift_agree] at hRight
        change (J.jet j (nChartToPhys c e y)).compContinuousLinearMap (fun _ => L) =
          iteratedFDerivWithin ℝ j (fun y => g (c + L y)) V y
        rw [hRight, J.agree j hj hyU]
        rfl
      continuous := fun j hj =>
        (compL j).continuous.comp_continuousOn
          ((J.continuous j hj).comp (contDiff_nChartToPhys c e).continuous.continuousOn
            (continuousOn_nChartToPhys_closure c e)) }

private lemma holderData_affineIsometry_pullback {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set Cartesian} (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {g : Cartesian → F} {k : ℕ} {β B : ℝ}
    (hg : HolderData U g k β B) :
    HolderData (nPhysToChart c e '' U) (fun y => g (nChartToPhys c e y)) k β B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hg
  let L : Cartesian →L[ℝ] Cartesian := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J_pull := closedPatchJets_affineIsometry_pullback c e J
  refine ⟨J_pull, M, H, ⟨hBound.M_nonneg, hBound.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj y hy
    refine (norm_compContinuousLinearMap_isometry e _).trans ?_
    exact hBound.jet_le j hj (nChartToPhys c e y) (continuousOn_nChartToPhys_closure c e hy)
  · intro y₁ hy₁ y₂ hy₂ hne
    change ‖((J.jet k (nChartToPhys c e y₁) - J.jet k (nChartToPhys c e y₂)).compContinuousLinearMap
        (fun _ => L))‖ ≤ H * dist y₁ y₂ ^ β
    have hD : dist (nChartToPhys c e y₁) (nChartToPhys c e y₂) = dist y₁ y₂ := by
      simp only [nChartToPhys, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, e.symm.norm_map]
    have hNe' : nChartToPhys c e y₁ ≠ nChartToPhys c e y₂ := fun h =>
      hne (by simpa [nChartToPhys, nPhysToChart, L] using congrArg (nPhysToChart c e) h)
    refine (norm_compContinuousLinearMap_isometry e _).trans ?_
    rw [← hD]
    exact hBound.increment_le _ (continuousOn_nChartToPhys_closure c e hy₁)
      _ (continuousOn_nChartToPhys_closure c e hy₂) hNe'

private lemma littleData_affineIsometry_pullback {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set Cartesian} (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {g : Cartesian → F} {k : ℕ} {β : ℝ} (hg : LittleData U g k β) :
    LittleData (nPhysToChart c e '' U) (fun y => g (nChartToPhys c e y)) k β := by
  obtain ⟨J, hLittle⟩ := hg
  let L : Cartesian →L[ℝ] Cartesian := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J_pull := closedPatchJets_affineIsometry_pullback c e J
  refine ⟨J_pull, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hLittle ε hε
  refine ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ hNear => ?_⟩
  change ‖((J.jet k (nChartToPhys c e y₁) - J.jet k (nChartToPhys c e y₂)).compContinuousLinearMap
    (fun _ => L))‖ ≤ ε * dist y₁ y₂ ^ β
  have hD : dist (nChartToPhys c e y₁) (nChartToPhys c e y₂) = dist y₁ y₂ := by
    simp only [nChartToPhys, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, e.symm.norm_map]
  refine (norm_compContinuousLinearMap_isometry e _).trans ?_
  rw [← hD]
  exact hMod _ (continuousOn_nChartToPhys_closure c e hy₁)
    _ (continuousOn_nChartToPhys_closure c e hy₂) (hD ▸ hNear)

lemma localWeakSolution_boundaryChart_normalize {η : ℝ} {U : Set Cartesian} {c : Cartesian}
    {R : ℝ} {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b) :
    LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05Statement.horizontal y) < y 2}
      (ball 0 R) (normWallPairing χ.a R)
      (fun y => χ.e (u (nChartToPhys c χ.e y)))
      (fun y => nConjCLM χ.e (G (nChartToPhys c χ.e y)))
      (fun y => p (nChartToPhys c χ.e y))
      (fun y => χ.e (f (nChartToPhys c χ.e y)))
      (fun y => nConjCLM χ.e (Φ (nChartToPhys c χ.e y)))
      (fun y => d (nChartToPhys c χ.e y))
      (fun y => χ.e (b (nChartToPhys c χ.e y))) := by
  let Q := U ∩ ball c R
  let Q₀ := {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05Statement.horizontal y) < y 2}
  have hPreQ : nChartToPhys c χ.e ⁻¹' Q = Q₀ := by
    ext y
    change nChartToPhys c χ.e y ∈ U ∩ ball c R ↔ y ∈ Q₀
    rw [χ.domain]
    simp [Q₀, nChartToPhys, mem_ball, dist_eq_norm, χ.e.apply_symm_apply]
  let mp := measurePreserving_nChartToPhys c χ.e
  let emb : MeasurableEmbedding (nChartToPhys c χ.e) :=
    (nChartToPhysHomeo c χ.e).toMeasurableEquiv.measurableEmbedding
  have mpQ : MeasurePreserving (nChartToPhys c χ.e)
      (volume.restrict Q₀) (volume.restrict Q) := by
    simpa only [hPreQ] using mp.restrict_preimage_emb emb Q
  let eL : Cartesian →L[ℝ] Cartesian := χ.e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSL : Cartesian →L[ℝ] Cartesian := χ.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eL.comp_memLp' (hSol.velocity_memLp.comp_measurePreserving mpQ)
  · exact memLp_nConjCLM χ.e (hSol.gradient_memLp.comp_measurePreserving mpQ)
  · exact hSol.pressure_memLp.comp_measurePreserving mpQ
  · intro v φ hφ hφc hφQ₀
    let φ_phys : Cartesian → ℝ := fun x => φ (nPhysToChart c χ.e x)
    have hφ_phys : ContDiff ℝ ∞ φ_phys := hφ.comp (contDiff_nPhysToChart c χ.e)
    have hφ_phys_c : HasCompactSupport φ_phys :=
      hφc.comp_homeomorph (nChartToPhysHomeo c χ.e).symm
    have hφ_phys_Q : tsupport φ_phys ⊆ Q := by
      have hSub : Function.support φ_phys ⊆ (nChartToPhysHomeo c χ.e).symm ⁻¹' tsupport φ := by
        intro x hx
        exact subset_tsupport _ (show φ ((nChartToPhysHomeo c χ.e).symm x) ≠ 0 from hx)
      have hCl : IsClosed ((nChartToPhysHomeo c χ.e).symm ⁻¹' tsupport φ) :=
        (isClosed_tsupport (f := φ)).preimage (nChartToPhysHomeo c χ.e).symm.continuous
      refine (closure_minimal hSub hCl).trans fun x hx => ?_
      have hxQ₀ : nPhysToChart c χ.e x ∈ Q₀ := hφQ₀ hx
      rw [← hPreQ] at hxQ₀
      simpa [nChartToPhys, nPhysToChart] using hxQ₀
    have hW := hSol.weakGradient (χ.e.symm v) φ_phys hφ_phys hφ_phys_c hφ_phys_Q
    have hD_mem : MemLp (fun x => fderiv ℝ φ_phys x (χ.e.symm v)) 2 (volume.restrict Q) :=
      ((hφ_phys.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφ_phys_c.fderiv_apply ℝ (χ.e.symm v))
    have hT_mem : MemLp φ_phys 2 (volume.restrict Q) :=
      hφ_phys.continuous.memLp_of_hasCompactSupport hφ_phys_c
    have hIntL : Integrable (fun x => fderiv ℝ φ_phys x (χ.e.symm v) • u x) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (hSol.velocity_memLp.smul hD_mem)
    have hIntR : Integrable (fun x => φ_phys x • G x (χ.e.symm v)) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (((ContinuousLinearMap.apply ℝ Cartesian (χ.e.symm v)).comp_memLp'
        hSol.gradient_memLp).smul hT_mem)
    have hE := congrArg eL hW
    rw [← eL.integral_comp_comm hIntL, map_neg, ← eL.integral_comp_comm hIntR] at hE
    have hChain (x : Cartesian) :
        fderiv ℝ φ_phys x (χ.e.symm v) = fderiv ℝ φ (nPhysToChart c χ.e x) v := by
      have hD := hasFDerivAt_comp_nPhysToChart c χ.e
        ((hφ.differentiable (by simp) (nPhysToChart c χ.e x)).hasFDerivAt)
      change (fderiv ℝ (fun z => φ (nPhysToChart c χ.e z)) x) (χ.e.symm v) = _
      rw [hD.fderiv]
      simp [nPhysToChart]
    have hLHS : (∫ x in Q, eL (fderiv ℝ φ_phys x (χ.e.symm v) • u x)) =
        ∫ y in Q₀, fderiv ℝ φ y v • χ.e (u (nChartToPhys c χ.e y)) := by
      rw [← mpQ.integral_comp emb (fun x => eL (fderiv ℝ φ_phys x (χ.e.symm v) • u x))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [map_smul, hChain, nPhysToChart_nChartToPhys, eL]
      rfl
    have hRHS : (∫ x in Q, eL (φ_phys x • G x (χ.e.symm v))) =
        ∫ y in Q₀, φ y • nConjCLM χ.e (G (nChartToPhys c χ.e y)) v := by
      rw [← mpQ.integral_comp emb (fun x => eL (φ_phys x • G x (χ.e.symm v)))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [map_smul, φ_phys, nPhysToChart_nChartToPhys, nConjCLM_apply, eL]
      rfl
    rw [hLHS, hRHS] at hE
    exact hE
  · have hDivQ := mpQ.quasiMeasurePreserving.ae_eq_comp hSol.divergence
    filter_upwards [hDivQ] with y hy
    change divergenceOf (G (nChartToPhys c χ.e y)) = d (nChartToPhys c χ.e y) at hy
    change divergenceOf (χ.e.toContinuousLinearMap.comp
      ((G (nChartToPhys c χ.e y)).comp χ.e.symm.toContinuousLinearMap)) = d (nChartToPhys c χ.e y)
    rw [divergenceOf_conj_isometry χ.e (G (nChartToPhys c χ.e y)), hy]
  · intro ψ hψ hψc hψB₀
    let ψ_phys : Cartesian → Cartesian := fun x => χ.e.symm (ψ (nPhysToChart c χ.e x))
    have hψ_phys : ContDiff ℝ ∞ ψ_phys := eSL.contDiff.comp (hψ.comp (contDiff_nPhysToChart c χ.e))
    have hCpt_pre : IsCompact ((nChartToPhysHomeo c χ.e).symm ⁻¹' tsupport ψ) :=
      (nChartToPhysHomeo c χ.e).symm.isCompact_preimage.mpr hψc.isCompact
    have hψ_phys_c : HasCompactSupport ψ_phys := by
      refine HasCompactSupport.of_support_subset_isCompact hCpt_pre ?_
      intro x hx
      refine subset_tsupport _ ?_
      intro h0
      exact hx (by simp [ψ_phys, show ψ (nPhysToChart c χ.e x) = 0 from h0])
    have hψ_phys_B : tsupport ψ_phys ⊆ ball c R := by
      have hSub : Function.support ψ_phys ⊆ (nChartToPhysHomeo c χ.e).symm ⁻¹' tsupport ψ := by
        intro x hx
        refine subset_tsupport _ ?_
        intro h0
        exact hx (by simp [ψ_phys, show ψ (nPhysToChart c χ.e x) = 0 from h0])
      have hCl : IsClosed ((nChartToPhysHomeo c χ.e).symm ⁻¹' tsupport ψ) :=
        (isClosed_tsupport (f := ψ)).preimage (nChartToPhysHomeo c χ.e).symm.continuous
      refine (closure_minimal hSub hCl).trans ?_
      intro x hx
      have hx0 : nPhysToChart c χ.e x ∈ ball 0 R := hψB₀ hx
      rw [mem_ball, dist_zero_right, nPhysToChart, χ.e.norm_map] at hx0
      simpa [mem_ball, dist_eq_norm] using hx0
    have hW := hSol.momentum ψ_phys hψ_phys hψ_phys_c hψ_phys_B
    have hFderiv_phys (x : Cartesian) :
        fderiv ℝ ψ_phys x = nConjCLM χ.e.symm (fderiv ℝ ψ (nPhysToChart c χ.e x)) := by
      have hD := hasFDerivAt_comp_nPhysToChart c χ.e
        ((hψ.differentiable (by simp) (nPhysToChart c χ.e x)).hasFDerivAt)
      have hL : HasFDerivAt ψ_phys
          (eSL.comp ((fderiv ℝ ψ (nPhysToChart c χ.e x)).comp
            χ.e.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
        eSL.hasFDerivAt.comp x hD
      rw [hL.fderiv]
      ext v
      simp [nConjCLM_apply, eSL]
    have hLHS :
        (∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ_phys x)) =
          ∫ y in Q₀, frobeniusPairing (stress η (p (nChartToPhys c χ.e y))
            (nConjCLM χ.e (G (nChartToPhys c χ.e y))) + nConjCLM χ.e (Φ (nChartToPhys c χ.e y)))
            (fderiv ℝ ψ y) := by
      rw [← mpQ.integral_comp emb (fun x =>
        frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ_phys x))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hFderiv_phys (nChartToPhys c χ.e y), nPhysToChart_nChartToPhys]
      have hConj : fderiv ℝ ψ y = nConjCLM χ.e (nConjCLM χ.e.symm (fderiv ℝ ψ y)) := by
        ext v; simp [nConjCLM_apply]
      have hS : nConjCLM χ.e (stress η (p (nChartToPhys c χ.e y)) (G (nChartToPhys c χ.e y)) +
            Φ (nChartToPhys c χ.e y)) =
          stress η (p (nChartToPhys c χ.e y)) (nConjCLM χ.e (G (nChartToPhys c χ.e y))) +
            nConjCLM χ.e (Φ (nChartToPhys c χ.e y)) := by
        change χ.e.toContinuousLinearMap.comp ((stress η (p (nChartToPhys c χ.e y))
            (G (nChartToPhys c χ.e y)) + Φ (nChartToPhys c χ.e y)).comp χ.e.symm.toContinuousLinearMap) =
          stress η (p (nChartToPhys c χ.e y)) (nConjCLM χ.e (G (nChartToPhys c χ.e y))) +
            nConjCLM χ.e (Φ (nChartToPhys c χ.e y))
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, stress_conj_isometry]
        rfl
      conv_rhs => rw [hConj, ← hS]
      exact (frobeniusPairing_conj_isometry χ.e _ _).symm
    have hRHS_f :
        (∫ x in Q, ⟪f x, ψ_phys x⟫_ℝ) =
          ∫ y in Q₀, ⟪χ.e (f (nChartToPhys c χ.e y)), ψ y⟫_ℝ := by
      rw [← mpQ.integral_comp emb (fun x => ⟪f x, ψ_phys x⟫_ℝ)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [ψ_phys]
      rw [nPhysToChart_nChartToPhys, ← χ.e.inner_map_map, χ.e.apply_symm_apply]
    have hWall_eq : χ.wallPairing b ψ_phys =
        normWallPairing χ.a R (fun y => χ.e (b (nChartToPhys c χ.e y))) ψ := by
      dsimp only [BoundaryChart.wallPairing, normWallPairing]
      have hPatchEq : χ.wallPatch = normWallPatch χ.a R := by
        ext w
        simp [BoundaryChart.wallPatch, normWallPatch, BoundaryChart.graphPoint, normGraphPoint,
          mem_ball, dist_eq_norm]
      rw [hPatchEq]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [ψ_phys, BoundaryChart.graphPoint, normGraphPoint, BoundaryChart.areaDensity,
        normAreaDensity]
      rw [show nPhysToChart c χ.e (c + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w])) =
        WithLp.toLp 2 ![w 0, w 1, χ.a w] by
          simp [nPhysToChart, χ.e.apply_symm_apply]]
      rw [← χ.e.inner_map_map, χ.e.apply_symm_apply]
      rfl
    rw [hLHS, hRHS_f, hWall_eq] at hW
    exact hW
lemma holderData_of_contDiff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hConv : Convex ℝ U)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (m : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ B ≥ 0, HolderData U g m β B := by
  have hg1 : ContDiff ℝ (m + 1 : ℕ) g := hg.of_le (by simp)
  let J1 : ClosedPatchJets U g (m + 1) :=
    { isOpen := hU
      contDiffOn := hg1.contDiffOn
      jet := fun q x => iteratedFDeriv ℝ q g x
      agree := fun q hq x hx => (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (hg1.contDiffAt.of_le (by exact_mod_cast hq)) hx).symm
      continuous := fun q hq =>
        (hg1.continuous_iteratedFDeriv (by exact_mod_cast hq)).continuousOn }
  have hCpt : IsCompact (closure U) := hUb.isCompact_closure
  have hM_ex : ∀ q ≤ m + 1, ∃ M_q ≥ 0, ∀ x ∈ closure U, ‖iteratedFDeriv ℝ q g x‖ ≤ M_q := fun q hq => by
    obtain ⟨M₀, hM₀⟩ := hCpt.bddAbove_image
      (hg1.continuous_iteratedFDeriv (by exact_mod_cast hq)).norm.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun x hx => ?_⟩
    exact (hM₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let M : ℕ → ℝ := fun q => if hq : q ≤ m + 1 then (hM_ex q hq).choose else 0
  have hM_nn : ∀ q, 0 ≤ M q := fun q => by
    dsimp only [M]; split_ifs with hq
    · exact (hM_ex q hq).choose_spec.1
    · exact le_rfl
  have hM_le : ∀ q ≤ m + 1, ∀ x ∈ closure U, ‖iteratedFDeriv ℝ q g x‖ ≤ M q := fun q hq x hx => by
    dsimp only [M]; simp only [hq, ↓reduceDIte]; exact (hM_ex q hq).choose_spec.2 x hx
  have hBound0 : J1.HolderBound 0 M (2 * M (m + 1)) := by
    refine ⟨fun q _ => hM_nn q, mul_nonneg (by norm_num) (hM_nn (m + 1)),
      fun q hq x hx => hM_le q hq x hx, fun x hx y hy _ => ?_⟩
    rw [Real.rpow_zero, mul_one]
    calc ‖iteratedFDeriv ℝ (m + 1) g x - iteratedFDeriv ℝ (m + 1) g y‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) g x‖ + ‖iteratedFDeriv ℝ (m + 1) g y‖ := norm_sub_le _ _
      _ ≤ M (m + 1) + M (m + 1) :=
          add_le_add (hM_le (m + 1) le_rfl x hx) (hM_le (m + 1) le_rfl y hy)
      _ = 2 * M (m + 1) := by ring
  let Jm : ClosedPatchJets U g m := closedPatchJetsOfLe J1 (Nat.le_succ m)
  let H : ℝ := max (2 * M m) (M (m + 1))
  have hH_nn : 0 ≤ H := le_max_of_le_right (hM_nn (m + 1))
  have hBound_m : Jm.HolderBound β M H := by
    refine ⟨fun q _ => hM_nn q, hH_nn,
      fun q hq x hx => hM_le q (hq.trans (Nat.le_succ m)) x hx,
      fun x hx y hy hxy => ?_⟩
    by_cases hd : dist x y ≤ 1
    · have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J1 hBound0 (Nat.lt_succ_self m) hx hy
      have hPow : dist x y ≤ dist x y ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd hβ₁
      calc ‖Jm.jet m x - Jm.jet m y‖
          ≤ M (m + 1) * dist x y := hLip
        _ ≤ M (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (hM_nn (m + 1))
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    · have h1 : (1 : ℝ) ≤ dist x y ^ β := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (le_of_not_ge hd) hβ₀
      calc ‖Jm.jet m x - Jm.jet m y‖
          ≤ ‖Jm.jet m x‖ + ‖Jm.jet m y‖ := norm_sub_le _ _
        _ ≤ M m + M m := add_le_add (hM_le m (Nat.le_succ m) x hx) (hM_le m (Nat.le_succ m) y hy)
        _ = (2 * M m) * 1 := by ring
        _ ≤ (2 * M m) * dist x y ^ β :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (hM_nn m))
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  let B : ℝ := (∑ q ∈ Finset.range (m + 1), M q) + H
  have hB_nn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun q _ => hM_nn q) hH_nn
  exact ⟨B, hB_nn, Jm, M, H, hBound_m, le_rfl⟩

private lemma holderData_ball_extend_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} (_hR : 0 < R) {S : Set E}
    {δ_gap : ℝ} (hδ : 0 < δ_gap) (hSub : ∀ x ∈ S, ‖x‖ + δ_gap ≤ R) {m : ℕ} {β B : ℝ}
    (hβ₀ : 0 ≤ β) {g : E → F} (hg : ContDiff ℝ m g)
    (hSupp : tsupport g ⊆ S) (hHold : HolderData (ball (0 : E) R) g m β B) :
    HolderData (ball (0 : E) (R + 1)) g m β ((1 + 1 / δ_gap ^ β) * B) := by
  classical
  obtain ⟨J, M, H, hBound, hSum⟩ := hHold
  have hAgree_open : ∀ q ≤ m, ∀ x ∈ ball (0 : E) R, iteratedFDeriv ℝ q g x = J.jet q x := by
    intro q hq x hx
    rw [J.agree q hq hx]
    exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      (hg.contDiffAt.of_le (by exact_mod_cast hq)) hx).symm
  have hZero_out : ∀ q ≤ m, ∀ x : E, x ∉ S → iteratedFDeriv ℝ q g x = 0 := by
    intro q _ x hxS
    have hNot : x ∉ tsupport g := fun ht => hxS (hSupp ht)
    have hEv : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
    have hEq : iteratedFDeriv ℝ q g =ᶠ[𝓝 x] iteratedFDeriv ℝ q (0 : E → F) := hEv.iteratedFDeriv ℝ q
    rw [hEq.eq_of_nhds]
    simp
  let J_ext : ClosedPatchJets (ball (0 : E) (R + 1)) g m :=
    { isOpen := isOpen_ball
      contDiffOn := hg.contDiffOn
      jet := fun q x => iteratedFDeriv ℝ q g x
      agree := fun q hq x hx => (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
        (hg.contDiffAt.of_le (by exact_mod_cast hq)) hx).symm
      continuous := fun q hq =>
        (hg.continuous_iteratedFDeriv (by exact_mod_cast hq)).continuousOn }
  have hJet_le_M : ∀ q ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ q g x‖ ≤ M q := by
    intro q hq x
    by_cases hxR : x ∈ ball (0 : E) R
    · rw [hAgree_open q hq x hxR]
      exact hBound.jet_le q hq x (subset_closure hxR)
    · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
      rw [hZero_out q hq x hxNotS, norm_zero]
      exact hBound.M_nonneg q hq
  let H' : ℝ := max H (M m / δ_gap ^ β)
  have hH'_nn : 0 ≤ H' := le_max_of_le_left hBound.H_nonneg
  have hBound' : J_ext.HolderBound β M H' := by
    refine ⟨hBound.M_nonneg, hH'_nn, fun q hq x _ => hJet_le_M q hq x, fun x _ y _ hxy => ?_⟩
    change ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ H' * dist x y ^ β
    by_cases hxR : x ∈ ball (0 : E) R <;> by_cases hyR : y ∈ ball (0 : E) R
    · rw [hAgree_open m le_rfl x hxR, hAgree_open m le_rfl y hyR]
      exact (hBound.increment_le x (subset_closure hxR) y (subset_closure hyR) hxy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · by_cases hxS : x ∈ S
      · have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
        have hy_norm : R ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hyR
        have hDist : δ_gap ≤ dist x y := by
          rw [dist_eq_norm]
          have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
            rw [norm_sub_rev]
            exact norm_sub_norm_le y x
          linarith [hSub x hxS]
        have hPow : δ_gap ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ.le hDist hβ₀
        have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
        rw [hZero_out m le_rfl y hyNotS, sub_zero]
        calc ‖iteratedFDeriv ℝ m g x‖ ≤ M m := hJet_le_M m le_rfl x
          _ = (M m / δ_gap ^ β) * δ_gap ^ β := by field_simp [hδPow.ne']
          _ ≤ (M m / δ_gap ^ β) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (div_nonneg (hBound.M_nonneg m le_rfl) hδPow.le)
          _ ≤ H' * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      · have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
        rw [hZero_out m le_rfl x hxS, hZero_out m le_rfl y hyNotS, sub_self, norm_zero]
        exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
    · by_cases hyS : y ∈ S
      · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
        have hx_norm : R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hxR
        have hDist : δ_gap ≤ dist x y := by
          rw [dist_eq_norm]
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith [hSub y hyS]
        have hPow : δ_gap ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ.le hDist hβ₀
        have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
        rw [hZero_out m le_rfl x hxNotS, zero_sub, norm_neg]
        calc ‖iteratedFDeriv ℝ m g y‖ ≤ M m := hJet_le_M m le_rfl y
          _ = (M m / δ_gap ^ β) * δ_gap ^ β := by field_simp [hδPow.ne']
          _ ≤ (M m / δ_gap ^ β) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (div_nonneg (hBound.M_nonneg m le_rfl) hδPow.le)
          _ ≤ H' * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
        rw [hZero_out m le_rfl x hxNotS, hZero_out m le_rfl y hyS, sub_self, norm_zero]
        exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
    · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
      have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
      rw [hZero_out m le_rfl x hxNotS, hZero_out m le_rfl y hyNotS, sub_self, norm_zero]
      exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
  refine ⟨J_ext, M, H', hBound', ?_⟩
  have hM_nn : ∀ q ∈ Finset.range (m + 1), 0 ≤ M q := fun q hq =>
    hBound.M_nonneg q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  have hSumM_nn : 0 ≤ ∑ q ∈ Finset.range (m + 1), M q := Finset.sum_nonneg hM_nn
  have hB_nn : 0 ≤ B := by linarith [hBound.H_nonneg]
  have hSumM_le : ∑ q ∈ Finset.range (m + 1), M q ≤ B := by linarith [hBound.H_nonneg]
  have hMm_le : M m ≤ B :=
    (Finset.single_le_sum hM_nn (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hSumM_le
  have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
  have hDiv_le : M m / δ_gap ^ β ≤ B / δ_gap ^ β := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hMm_le (inv_nonneg.mpr hδPow.le)
  have hEq : (1 + 1 / δ_gap ^ β) * B = B + B / δ_gap ^ β := by ring
  rcases le_total H (M m / δ_gap ^ β) with hle | hle
  · have hH'eq : H' = M m / δ_gap ^ β := max_eq_right hle
    linarith
  · have hH'eq : H' = H := max_eq_left hle
    have hDiv_nn : 0 ≤ B / δ_gap ^ β := div_nonneg hB_nn hδPow.le
    linarith

private lemma exists_smooth_graph_approx_uniform {R δ_w : ℝ} (hR : 0 < R)
    (hδ : 0 < δ_w) {j : ℕ} {β K : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) :
    ∃ K_ext : ℝ, 0 ≤ K_ext ∧
      ∀ {a : Transverse → ℝ} (Ja : ClosedPatchJets (ball (0 : Transverse) R) a j),
        HolderBudget Ja β K →
        ∀ {w₀ : Transverse},
          closedBall w₀ (3 * δ_w) ⊆ ball (0 : Transverse) R →
          ∃ (a_ext : Transverse → ℝ) (a_n : ℕ → Transverse → ℝ),
            ContDiff ℝ j a_ext ∧ HasCompactSupport a_ext ∧
            EqOn a_ext a (closedBall w₀ (2 * δ_w)) ∧
            (∀ n, ContDiff ℝ ∞ (a_n n)) ∧
            (∀ n, HolderData (ball (0 : Transverse) R) (a_n n) j β K_ext) ∧
            (∀ m ≤ j, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (a_n n))
              (iteratedFDeriv ℝ m a_ext) atTop (closedBall w₀ δ_w)) := by
  classical
  obtain ⟨κ₀, hκ₀_cd, _hκ₀_c, hκ₀_supp, hκ₀_one⟩ := exists_cutoff
    (isCompact_closedBall (0 : Transverse) (2 * δ_w)) isOpen_ball
    (closedBall_subset_ball (by linarith) :
      closedBall (0 : Transverse) (2 * δ_w) ⊆ ball (0 : Transverse) (5 * δ_w / 2))
  obtain ⟨Bκ, hBκ_nn, hHoldκ₀⟩ :=
    holderData_of_contDiff (E := Transverse) (F := ℝ) isOpen_ball isBounded_ball
      (convex_ball (0 : Transverse) (2 * R)) hκ₀_cd j hβ₀.le hβ₁
  obtain ⟨C_bil, hCbil_nn, hBil⟩ := exists_closedPatchJets_bilinear (E := Transverse) j
  let K_ext : ℝ := (1 + 1 / (δ_w / 2) ^ β) * (C_bil * 1 * Bκ * K)
  have hδPow : 0 < (δ_w / 2) ^ β := Real.rpow_pos_of_pos (half_pos hδ) β
  have hKext_nn : 0 ≤ K_ext := by positivity
  refine ⟨K_ext, hKext_nn, fun {a} Ja hBud {w₀} hClosed3 => ?_⟩
  have hNorm3 : ‖w₀‖ + 3 * δ_w ≤ R := by
    by_cases hw0 : w₀ = 0
    · subst hw0
      let e₀ : Transverse := WithLp.toLp 2 ![1, 0]
      have he₀ : ‖e₀‖ = 1 := by
        have hSq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [e₀]
        nlinarith [norm_nonneg e₀]
      have hMem : (3 * δ_w) • e₀ ∈ closedBall (0 : Transverse) (3 * δ_w) := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), he₀,
          mul_one]
      have hIn := hClosed3 hMem
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), he₀,
        mul_one] at hIn
      simp [hIn.le]
    · have hw0_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
      let z : Transverse := (1 + 3 * δ_w / ‖w₀‖) • w₀
      have hSub_z : z - w₀ = (3 * δ_w / ‖w₀‖) • w₀ := by
        dsimp only [z]
        rw [add_smul, one_smul, add_sub_cancel_left]
      have hMem : z ∈ closedBall w₀ (3 * δ_w) := by
        rw [mem_closedBall, dist_eq_norm, hSub_z, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0_pos.ne']
      have hIn := hClosed3 hMem
      rw [mem_ball, dist_zero_right] at hIn
      have hz_norm : ‖z‖ = ‖w₀‖ + 3 * δ_w := by
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hw0_pos.ne']
      linarith
  let κ : Transverse → ℝ := fun w => κ₀ (-w₀ + w)
  have hκ_cd : ContDiff ℝ ∞ κ := hκ₀_cd.comp (contDiff_const.add contDiff_id)
  let a_ext : Transverse → ℝ := fun w => if w ∈ ball (0 : Transverse) R then κ w * a w else 0
  have hClosed5 : closedBall w₀ (5 * δ_w / 2) ⊆ ball (0 : Transverse) R :=
    (closedBall_subset_closedBall (by linarith)).trans hClosed3
  have hSupp_sub : tsupport a_ext ⊆ closedBall w₀ (5 * δ_w / 2) := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    by_contra hNot
    have hκ0 : κ w = 0 := by
      by_contra hne
      have hMem0 : -w₀ + w ∈ ball (0 : Transverse) (5 * δ_w / 2) :=
        hκ₀_supp (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [mem_ball, dist_zero_right, neg_add_eq_sub] at hMem0
      exact hNot (by rw [mem_closedBall, dist_eq_norm]; exact hMem0.le)
    apply hw
    dsimp only [a_ext]
    split_ifs <;> simp [hκ0]
  have ha_ext_cd : ContDiff ℝ j a_ext := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball (0 : Transverse) R
    · have hEv : a_ext =ᶠ[𝓝 w] fun z => κ z * a z :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz => by
          dsimp only [a_ext]; simp only [hz, ↓reduceIte]
      have hJa_at : ContDiffAt ℝ j a w := (Ja.contDiffOn w hw).contDiffAt (isOpen_ball.mem_nhds hw)
      exact ((hκ_cd.of_le (by simp)).contDiffAt.mul hJa_at).congr_of_eventuallyEq hEv
    · have hNot : w ∉ tsupport a_ext := fun ht => hw (hClosed5 (hSupp_sub ht))
      have hEv : a_ext =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have ha_ext_cs : HasCompactSupport a_ext :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (5 * δ_w / 2))
      ((subset_tsupport _).trans hSupp_sub)
  have hAgree_ext : EqOn a_ext a (closedBall w₀ (2 * δ_w)) := by
    intro w hw
    have hwR : w ∈ ball (0 : Transverse) R :=
      hClosed3 (closedBall_subset_closedBall (by linarith) hw)
    have hShift : -w₀ + w ∈ closedBall (0 : Transverse) (2 * δ_w) := by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_closedBall, dist_zero_right, neg_add_eq_sub]
      exact hw
    have hκ1 : κ w = 1 := (hκ₀_one (-w₀ + w) hShift).self_of_nhds
    dsimp only [a_ext]
    simp only [hwR, ↓reduceIte, hκ1, one_mul]
  have hSub_tr : ball (0 : Transverse) R ⊆ translatePreimage (-w₀) (ball (0 : Transverse) (2 * R)) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    change -w₀ + w ∈ ball (0 : Transverse) (2 * R)
    rw [mem_ball, dist_zero_right]
    calc ‖-w₀ + w‖ ≤ ‖-w₀‖ + ‖w‖ := norm_add_le _ _
      _ = ‖w₀‖ + ‖w‖ := by rw [norm_neg]
      _ < 2 * R := by linarith [hNorm3, hδ, hw]
  obtain ⟨Jκ₀, Mκ₀, Hκ₀, hBκ₀, hSκ₀⟩ := holderData_translate (-w₀) hHoldκ₀
  let Jκ : ClosedPatchJets (ball (0 : Transverse) R) κ j := Jκ₀.restrict isOpen_ball hSub_tr
  have hBudκ : HolderBudget Jκ β Bκ :=
    ⟨Mκ₀, Hκ₀, hBκ₀.restrict isOpen_ball hSub_tr, hSκ₀⟩
  obtain ⟨J_mul, hJ_mul⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one
    (fun u v => by simp [one_mul, norm_mul]) (convex_ball (0 : Transverse) R)
    Jκ Ja hβ₀.le hβ₁ hBudκ hBud
  have hMul_eq : EqOn (fun w => κ w * a w) a_ext (ball (0 : Transverse) R) :=
    fun w hw => by dsimp only [a_ext]; simp only [hw, ↓reduceIte]
  let J_ball : ClosedPatchJets (ball (0 : Transverse) R) a_ext j := J_mul.transfer hMul_eq
  have hHold_ball : HolderData (ball (0 : Transverse) R) a_ext j β (C_bil * 1 * Bκ * K) :=
    ⟨J_ball, by
      obtain ⟨M, H, hB, hS⟩ := hJ_mul
      exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hS⟩⟩
  have hHold_ext : HolderData (ball (0 : Transverse) (R + 1)) a_ext j β K_ext :=
    holderData_ball_extend_zero hR
      (by positivity : 0 < δ_w / 2)
      (fun w hw => by
        rw [mem_closedBall, dist_eq_norm] at hw
        have hTri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_le_norm_sub_add w w₀
        linarith)
      hβ₀.le ha_ext_cd hSupp_sub hHold_ball
  let a_n : ℕ → Transverse → ℝ := fun n =>
    mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity)) a_ext
  refine ⟨a_ext, a_n, ha_ext_cd, ha_ext_cs, hAgree_ext, ?_, ?_, ?_⟩
  · intro n
    exact contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      ha_ext_cd.continuous.locallyIntegrable
  · intro n
    have hStep_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hHold_step : HolderData (ball (0 : Transverse) (R + 1 / ((n : ℝ) + 1))) a_ext j β K_ext := by
      obtain ⟨J, M, H, hB, hS⟩ := hHold_ext
      exact ⟨J.restrict isOpen_ball (ball_subset_ball (by linarith)), M, H,
        hB.restrict isOpen_ball (ball_subset_ball (by linarith)), hS⟩
    exact holderData_mollify_bump (E := Transverse) (F := ℝ) (by positivity) hR hβ₀
      ha_ext_cd hHold_step
  · intro m hm
    have hTend := tendsto_mollify_bump_uniform_of_compactSupport
      (ha_ext_cd.continuous_iteratedFDeriv (by exact_mod_cast hm))
      (ha_ext_cs.iteratedFDeriv m)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w _hw => ?_⟩
    rw [iteratedFDeriv_mollify_bump_eq (by positivity) ha_ext_cd m hm w]
    have hZero_ext : ∀ x : Transverse, R < ‖x‖ → iteratedFDeriv ℝ m a_ext x = 0 := by
      intro x hx
      have hNotS : x ∉ closedBall w₀ (5 * δ_w / 2) := fun hm5 => by
        rw [mem_closedBall, dist_eq_norm] at hm5
        have hTri := norm_le_norm_sub_add x w₀
        linarith
      have hNotT : x ∉ tsupport a_ext := fun ht => hNotS (hSupp_sub ht)
      have hEv : a_ext =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNotT
      rw [(hEv.iteratedFDeriv ℝ m).eq_of_nhds]
      simp
    have hSupp_mol : tsupport (mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity))
        (iteratedFDeriv ℝ m a_ext)) ⊆ closedBall (0 : Transverse) (R + 1) := by
      refine (tsupport_mollify_bump_subset (by positivity) hR.le hZero_ext).trans ?_
      refine closedBall_subset_closedBall ?_
      have hLe1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith
    have hContM : Continuous (fun x : Transverse =>
        ‖mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity))
          (iteratedFDeriv ℝ m a_ext) x - iteratedFDeriv ℝ m a_ext x‖) :=
      ((contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
        ((ha_ext_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).locallyIntegrable)).continuous.sub
        (ha_ext_cd.continuous_iteratedFDeriv (by exact_mod_cast hm))).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Transverse) (R + 1)).bddAbove_image
      hContM.continuousOn
    have hBdd : BddAbove (Set.range fun x : Transverse =>
        ‖mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity))
          (iteratedFDeriv ℝ m a_ext) x - iteratedFDeriv ℝ m a_ext x‖) := by
      refine ⟨max M₀ 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ closedBall (0 : Transverse) (R + 1)
      · exact (hM₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
      · have hM0 : mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity))
            (iteratedFDeriv ℝ m a_ext) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht => hx (hSupp_mol ht)
        have hNorm : R < ‖x‖ := by
          have : R + 1 < ‖x‖ := not_le.mp (by simpa [mem_closedBall, dist_zero_right] using hx)
          linarith
        dsimp only
        rw [hM0, hZero_ext x hNorm, sub_zero, norm_zero]
        exact le_max_right _ _
    have hSup_lt : (⨆ x : Transverse,
        ‖mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + 1)) (by positivity))
          (iteratedFDeriv ℝ m a_ext) x - iteratedFDeriv ℝ m a_ext x‖) < ε := by
      have hD := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)] at hD
    have hDist := (le_ciSup hBdd w).trans_lt hSup_lt
    simpa [dist_eq_norm, norm_sub_rev] using hDist

end SmoothGraphAndDataApprox

/-! ## Section 4A: `C²` Mixed Cap Solvability, `C¹` Wall FTC, and `H¹ × L²` Convergence -/

section CapMixedApproximation

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
local instance (Q : Set Cartesian) : NormedAddCommGroup ↥(CapVelocity Q) :=
  Submodule.normedAddCommGroup _
local instance (Q : Set Cartesian) : NormedSpace ℝ ↥(CapVelocity Q) :=
  Submodule.normedSpace _
local instance (Q : Set Cartesian) : NormedAddCommGroup (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance (Q : Set Cartesian) : NormedSpace ℝ (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def shearHomeoCont {a : Transverse → ℝ} (ha : Continuous a) : Cartesian ≃ₜ Cartesian where
  toFun := shear a
  invFun := unshear a
  left_inv := unshear_shear a
  right_inv := shear_unshear a
  continuous_toFun := continuous_id.add ((ha.comp horizontal.continuous).smul continuous_const)
  continuous_invFun := continuous_id.sub ((ha.comp horizontal.continuous).smul continuous_const)

private lemma measurePreserving_shear_cont {a : Transverse → ℝ} (ha : Continuous a) :
    MeasurePreserving (shear a) (volume : Measure Cartesian) volume := by
  let B := cartesianSplit (Fin.last 2)
  have hB := measurePreserving_cartesianSplit (Fin.last 2)
  let G := graphShear ha.measurable
  have hG := graphShear_measurePreserving (volume : Measure Transverse) ha.measurable
  have hFst (x : Cartesian) : (B x).1 = Lemma05NormalShear.horizontal x := by
    ext i
    rw [cartesianSplit_fst_apply, Lemma05NormalShear.horizontal_apply, Fin.succAbove_last]
  have hAxis : B (axis 2) = (0, 1) := by
    apply Prod.ext
    · rw [hFst]; ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, axis]
    · simp [B, axis]
  have hEq : B.symm ∘ G ∘ B = shear a := by
    funext x
    apply B.injective
    change B (B.symm (G (B x))) = B (x + a (Lemma05NormalShear.horizontal x) • axis 2)
    rw [B.apply_symm_apply, map_add, map_smul, hAxis]
    apply Prod.ext
    · change (B x).1 = (B x).1 + a (Lemma05NormalShear.horizontal x) • (0 : Transverse)
      simp
    · change a (B x).1 + (B x).2 = (B x).2 + a (Lemma05NormalShear.horizontal x) * 1
      rw [hFst]
      simp [add_comm]
  rw [← hEq]
  exact (hB.symm B.toHomeomorph.toMeasurableEquiv).comp (hG.comp hB)

set_option maxHeartbeats 800000 in
private lemma isInvertible_shearedCap_mixedOperator_c2 {η : ℝ} {a : Transverse → ℝ}
    (ha : ContDiff ℝ 2 a) {U O : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U)
    (hO : IsOpen O) (hOne : O.Nonempty) (hSub : O ⊆ shear a '' U)
    {ρ : Cartesian → ℝ} (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict (shear a '' U)))
    (hNonneg : ∀ x, 0 ≤ ρ x) (hPos : ∀ x ∈ O, 0 < ρ x) (hη : 0 < η) :
    (mixedOperator (shiftedForm η hρ) (divergence (shear a '' U))).IsInvertible := by
  let F := shearHomeoCont ha.continuous
  have hF2 : ContDiff ℝ 2 F := contDiff_shear ha
  have hI1 : ContDiff ℝ 1 F.symm := contDiff_unshear (ha.of_le (by simp))
  have hF1 : ContDiff ℝ 1 F := contDiff_shear (ha.of_le (by simp))
  obtain ⟨E, hE⟩ := exists_chartCap_fullDivergenceLift F hF2 hI1 hU hUb hUne hConv
  obtain ⟨C, hC, hFirst⟩ := exists_chartCap_firstKorn F hF2 hI1 hU hUb hUne hConv
  have hOpen : IsOpen (F '' U) := F.isOpenMap U hU
  have hConn : IsConnected (F '' U) :=
    (hConv.isConnected hUne).image _ hF1.continuous.continuousOn
  have hPre : F ⁻¹' (F '' U) = U := F.injective.preimage_image U
  have hCptU : IsCompactOperator (Lemma02WeakH1Closed.velocityProjection U) :=
    isCompactOperator_convex_cap_velocityProjection hU hUb hConv hUne
  have hCompact : IsCompactOperator (Lemma02WeakH1Closed.velocityProjection (F '' U)) :=
    isCompactOperator_chart_velocityProjection F hF1 hI1 hOpen hU hPre hUb hCptU
  exact isInvertible_shiftedCap_mixedOperator hOpen hConn hO hOne hSub hCompact hρ hNonneg hPos hη hC
    hFirst E hE

private def shearCapChart {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    CapChart (shear a '' U) U :=
  let F := shearHomeoCont ha.continuous
  CapChart.ofBounded F (contDiff_shear ha) (contDiff_unshear ha) (F.isOpenMap U hU)
    (F.injective.preimage_image U) hUb

private lemma unshearJacLp_memLp {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (U : Set Cartesian)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    MemLp (fun z => fderiv ℝ (unshear a) (shear a z)) ⊤ (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  let g : Cartesian → ChartMatrix := fun z => fderiv ℝ (unshear a) (shear a z)
  have hg_cont : Continuous g :=
    ((contDiff_unshear ha).continuous_fderiv one_ne_zero).comp (contDiff_shear ha).continuous
  obtain ⟨M₀, hM₀⟩ := hUb.isCompact_closure.bddAbove_image hg_cont.norm.continuousOn
  exact MemLp.of_bound hg_cont.aestronglyMeasurable (max M₀ 0)
    (ae_restrict_of_forall_mem hU.measurableSet fun z hz =>
      (hM₀ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))

private def unshearJacLp {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (U : Set Cartesian)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) : MatrixCoefficient U :=
  (unshearJacLp_memLp ha U hU hUb).toLp _

private lemma unshearJacLp_ae {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (U : Set Cartesian)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    (unshearJacLp ha U hU hUb : Cartesian → ChartMatrix) =ᵐ[volume.restrict U]
      fun z => fderiv ℝ (unshear a) (shear a z) :=
  (unshearJacLp_memLp ha U hU hUb).coeFn_toLp

private def oneScalarLp (U : Set Cartesian) (hUb : Bornology.IsBounded U) : ScalarCoefficient U :=
  letI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  (MemLp.of_bound aestronglyMeasurable_const (1 : ℝ)
    (Eventually.of_forall fun _ => by simp)).toLp (fun _ => 1)

private lemma oneScalarLp_ae (U : Set Cartesian) (hUb : Bornology.IsBounded U) :
    (oneScalarLp U hUb : Cartesian → ℝ) =ᵐ[volume.restrict U] fun _ => 1 :=
  MemLp.coeFn_toLp _

private def shiftScalarLp {U : Set Cartesian} {ρ : Cartesian → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) : ScalarCoefficient U :=
  (hρ.memLp_top_of_hasCompactSupport hρc (volume.restrict U)).toLp ρ

private lemma shiftScalarLp_ae {U : Set Cartesian} {ρ : Cartesian → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) :
    (shiftScalarLp (U := U) hρ hρc : Cartesian → ℝ) =ᵐ[volume.restrict U] ρ :=
  (hρ.memLp_top_of_hasCompactSupport hρc (volume.restrict U)).coeFn_toLp

private lemma capChart_gradient_ae {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (v : CapVelocity (shear a '' U)) :
    (operatorGradientProjection U ((shearCapChart ha hU hUb).velocity v) : Cartesian → Tensor) =ᵐ[volume.restrict U]
      fun z => (operatorGradientProjection (shear a '' U) v (shear a z)).comp
        (fderiv ℝ (shear a) z) := by
  let c := shearCapChart ha hU hUb
  let F := shearHomeoCont ha.continuous
  have hF1 : ContDiff ℝ 1 F := contDiff_shear ha
  have hI1 : ContDiff ℝ 1 F.symm := contDiff_unshear ha
  have hΩ_open : IsOpen (F '' U) := F.isOpenMap U hU
  have hPre : F ⁻¹' (F '' U) = U := F.injective.preimage_image U
  have hWeak_chart := Lemma02C1ChartWeak.weakDerivative_chart F hF1 hI1 hΩ_open
    (Lemma05CapHilbert.weakDerivative v)
    (Lp.memLp (velocityProjection (F '' U) v))
    (Lp.memLp (operatorGradientProjection (F '' U) v))
  rw [hPre] at hWeak_chart
  have hWeak_congr : WeakDerivative volume U (velocityProjection U (c.velocity v))
      (Lemma02C1ChartWeak.chartDerivative F (operatorGradientProjection (F '' U) v)) := by
    intro e φ hφ hφc hφU
    have hEqL : (∫ z in U, fderiv ℝ φ z e • velocityProjection U (c.velocity v) z) =
        ∫ z in U, fderiv ℝ φ z e • (velocityProjection (F '' U) v ∘ F) z := by
      refine integral_congr_ae ?_
      filter_upwards [c.velocity_value_ae v] with z hz
      rw [hz]; rfl
    rw [hEqL]
    exact hWeak_chart e φ hφ hφc hφU
  have hMem_chart : MemLp (Lemma02C1ChartWeak.chartDerivative F
      (operatorGradientProjection (F '' U) v)) 2 (volume.restrict U) := by
    have hMP : MeasurePreserving F (volume.restrict U) (volume.restrict (F '' U)) := by
      have hEmb := F.toMeasurableEquiv.measurableEmbedding
      have hPre' : shear a ⁻¹' (F '' U) = U := hPre
      change MeasurePreserving (shear a) (volume.restrict U) (volume.restrict (F '' U))
      simpa only [hPre'] using (measurePreserving_shear_cont ha.continuous).restrict_preimage_emb hEmb (F '' U)
    have hComp_mem : MemLp (fun z => operatorGradientProjection (F '' U) v (F z)) 2 (volume.restrict U) :=
      (Lp.memLp (operatorGradientProjection (F '' U) v)).comp_measurePreserving hMP
    have hDf_cont : Continuous (fun z => fderiv ℝ F z) := hF1.continuous_fderiv one_ne_zero
    obtain ⟨M₀, hM₀⟩ := hUb.isCompact_closure.bddAbove_image hDf_cont.norm.continuousOn
    let compF : Tensor × Tensor → Tensor := fun p => p.1.comp p.2
    have hCompF_cont : Continuous compF :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂
    have hMeas : AEStronglyMeasurable
        (Lemma02C1ChartWeak.chartDerivative F (operatorGradientProjection (F '' U) v))
        (volume.restrict U) :=
      hCompF_cont.comp_aestronglyMeasurable
        (hComp_mem.aestronglyMeasurable.prodMk
          (hDf_cont.continuousOn.aestronglyMeasurable hU.measurableSet))
    refine (hComp_mem.norm.const_mul (max M₀ 0)).mono hMeas ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hLe := (hM₀ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left M₀ 0)
    have hNorm : ‖Lemma02C1ChartWeak.chartDerivative F (operatorGradientProjection (F '' U) v) z‖ ≤
        max M₀ 0 * ‖operatorGradientProjection (F '' U) v (F z)‖ := by
      calc ‖(operatorGradientProjection (F '' U) v (F z)).comp (fderiv ℝ F z)‖
          ≤ ‖operatorGradientProjection (F '' U) v (F z)‖ * ‖fderiv ℝ F z‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖operatorGradientProjection (F '' U) v (F z)‖ * max M₀ 0 :=
            mul_le_mul_of_nonneg_left hLe (norm_nonneg _)
        _ = max M₀ 0 * ‖operatorGradientProjection (F '' U) v (F z)‖ := mul_comm _ _
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right M₀ 0) (norm_nonneg _))]
    exact hNorm
  exact weakDerivative_unique hU (Lemma05CapHilbert.weakDerivative (c.velocity v))
    hWeak_congr (Lp.memLp (operatorGradientProjection U (c.velocity v))) hMem_chart

private lemma chartMixedOperator_shear_conj_grad {a : Transverse → ℝ} (ha1 : ContDiff ℝ 1 a)
    {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (v : CapVelocity (shear a '' U)) :
    (fun z => (operatorGradientProjection U ((shearCapChart ha1 hU hUb).velocity v) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection (shear a '' U) v (shear a z) := by
  filter_upwards [capChart_gradient_ae ha1 hU hUb v, unshearJacLp_ae ha1 U hU hUb] with z hG hJ
  rw [hG, hJ, ContinuousLinearMap.comp_assoc]
  have hInvD : (fderiv ℝ (shear a) z).comp (fderiv ℝ (unshear a) (shear a z)) =
      ContinuousLinearMap.id ℝ Cartesian := by
    have h1 := ((contDiff_shear ha1).differentiable one_ne_zero (unshear a (shear a z))).hasFDerivAt.comp
      (shear a z) ((contDiff_unshear ha1).differentiable one_ne_zero (shear a z)).hasFDerivAt
    have hEq : shear a ∘ unshear a = id := funext (shear_unshear a)
    rw [hEq, unshear_shear] at h1
    exact h1.unique (hasFDerivAt_id (shear a z))
  rw [hInvD, ContinuousLinearMap.comp_id]

private def shearCapDomEquiv {Ω U : Set Cartesian} (c : CapChart Ω U) :
    (CapVelocity Ω × Lemma02ZeroTrace.ScalarLp Ω) ≃L[ℝ]
      (CapVelocity U × Lemma02ZeroTrace.ScalarLp U) :=
  c.velocity.prodCongr c.pressure

private def dualPullback {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (e : V₁ ≃L[ℝ] V₂) :
    (V₁ →L[ℝ] ℝ) ≃L[ℝ] (V₂ →L[ℝ] ℝ) where
  toFun := fun f => f.comp e.symm.toContinuousLinearMap
  invFun := fun f => f.comp e.toContinuousLinearMap
  left_inv := fun f => by ext v; simp
  right_inv := fun f => by ext v; simp
  map_add' := fun f g => by ext v; simp
  map_smul' := fun r f => by ext v; simp
  continuous_toFun :=
    ((ContinuousLinearMap.compL ℝ V₂ V₁ ℝ).flip e.symm.toContinuousLinearMap).continuous
  continuous_invFun :=
    ((ContinuousLinearMap.compL ℝ V₁ V₂ ℝ).flip e.toContinuousLinearMap).continuous

private def shearCapCodEquiv {Ω U : Set Cartesian} (c : CapChart Ω U) :
    ((CapVelocity Ω →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp Ω) ≃L[ℝ]
      ((CapVelocity U →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp U) :=
  (dualPullback c.velocity).prodCongr c.pressure

set_option maxHeartbeats 600000 in
private lemma chartMixedOperator_shear_conj_strain {a : Transverse → ℝ}
    (ha1 : ContDiff ℝ 1 a) {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (c : CapChart (shear a '' U) U)
    (hGrad : ∀ w : CapVelocity (shear a '' U),
      (fun z => (operatorGradientProjection U (c.velocity w) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection (shear a '' U) w (shear a z))
    (hMP : MeasurePreserving (shearHomeoCont ha1.continuous) (volume.restrict U)
      (volume.restrict (shear a '' U)))
    (u v : CapVelocity (shear a '' U)) :
    (∫ z in U, oneScalarLp U hUb z *
      ⟪Lemma03PhysicalGradient.cartesianFrobenius (strain ((operatorGradientProjection U (c.velocity u) z).comp
        (unshearJacLp ha1 U hU hUb z))),
       Lemma03PhysicalGradient.cartesianFrobenius (strain ((operatorGradientProjection U (c.velocity v) z).comp
        (unshearJacLp ha1 U hU hUb z)))⟫_ℝ) =
      ∫ y in shear a '' U, frobeniusPairing (strain (operatorGradientProjection (shear a '' U) u y))
        (operatorGradientProjection (shear a '' U) v y) := by
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a '' U
  rw [← hMP.integral_comp F.toMeasurableEquiv.measurableEmbedding
    (fun y => frobeniusPairing (strain (operatorGradientProjection Ω u y))
      (operatorGradientProjection Ω v y))]
  refine integral_congr_ae ?_
  filter_upwards [oneScalarLp_ae U hUb, hGrad u, hGrad v] with z hW hGu hGv
  rw [hW, one_mul, hGu, hGv, frobeniusInner_eq_pairing, strain_pairing_strain]
  rfl

private lemma chartMixedOperator_shear_conj_pressure {a : Transverse → ℝ}
    (ha1 : ContDiff ℝ 1 a) {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (c : CapChart (shear a '' U) U) (hc_chart : ∀ z, c.chart z = shear a z)
    (hGrad : ∀ w : CapVelocity (shear a '' U),
      (fun z => (operatorGradientProjection U (c.velocity w) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection (shear a '' U) w (shear a z))
    (hMP : MeasurePreserving (shearHomeoCont ha1.continuous) (volume.restrict U)
      (volume.restrict (shear a '' U)))
    (p : Lemma02ZeroTrace.ScalarLp (shear a '' U)) (v : CapVelocity (shear a '' U)) :
    (∫ z in U, (c.pressure p) z * (oneScalarLp U hUb z *
      divergenceOf ((operatorGradientProjection U (c.velocity v) z).comp
        (unshearJacLp ha1 U hU hUb z)))) =
      ∫ y in shear a '' U, p y * divergenceOf (operatorGradientProjection (shear a '' U) v y) := by
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a '' U
  rw [← hMP.integral_comp F.toMeasurableEquiv.measurableEmbedding
    (fun y => p y * divergenceOf (operatorGradientProjection Ω v y))]
  refine integral_congr_ae ?_
  filter_upwards [c.pressure_ae p, oneScalarLp_ae U hUb, hGrad v] with z hPz hWz hGv
  have hP_eq : (c.pressure p) z = p (F z) := by rw [hPz, hc_chart z]; rfl
  have hD_eq : oneScalarLp U hUb z *
      divergenceOf ((operatorGradientProjection U (c.velocity v) z).comp
        (unshearJacLp ha1 U hU hUb z)) =
      divergenceOf (operatorGradientProjection Ω v (F z)) :=
    (congrArg (· * _) hWz).trans ((one_mul _).trans (congrArg divergenceOf hGv))
  exact congrArg₂ (· * ·) hP_eq hD_eq

set_option maxHeartbeats 600000 in
private lemma chartMixedOperator_shear_conj_mom {η : ℝ} {a : Transverse → ℝ}
    (ha1 : ContDiff ℝ 1 a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (c : CapChart (shear a '' U) U)
    (hc_chart : ∀ z, c.chart z = shear a z)
    (hGrad : ∀ w : CapVelocity (shear a '' U),
      (fun z => (operatorGradientProjection U (c.velocity w) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection (shear a '' U) w (shear a z))
    {ρ_flat : Cartesian → ℝ} (hρ_cont : Continuous ρ_flat) (hρ_c : HasCompactSupport ρ_flat)
    (hρ_nn : ∀ z, 0 ≤ ρ_flat z)
    (hρ_mem : MemLp (fun y => Real.sqrt (ρ_flat (unshear a y))) ⊤
      (volume.restrict (shear a '' U)))
    (hMP : MeasurePreserving (shearHomeoCont ha1.continuous) (volume.restrict U)
      (volume.restrict (shear a '' U)))
    (u : CapVelocity (shear a '' U)) (p : Lemma02ZeroTrace.ScalarLp (shear a '' U))
    (v : CapVelocity (shear a '' U)) :
    (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
        (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) (c.velocity u, c.pressure p)).1
        (c.velocity v) =
      (mixedOperator (shiftedForm η hρ_mem) (divergence (shear a '' U)) (u, p)).1 v := by
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a '' U
  have hS1 := chartMixedOperator_shear_conj_strain ha1 hU hUb c hGrad hMP u v
  have hR1 : (∫ z in U, shiftScalarLp (U := U) hρ_cont hρ_c z *
      ⟪velocityProjection U (c.velocity u) z, velocityProjection U (c.velocity v) z⟫_ℝ) =
      ∫ y in Ω, ρ_flat (unshear a y) * ⟪velocityProjection Ω u y, velocityProjection Ω v y⟫_ℝ := by
    rw [← hMP.integral_comp F.toMeasurableEquiv.measurableEmbedding
      (fun y => ρ_flat (unshear a y) * ⟪velocityProjection Ω u y, velocityProjection Ω v y⟫_ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [shiftScalarLp_ae hρ_cont hρ_c, c.velocity_value_ae u,
      c.velocity_value_ae v] with z hS hVu hVv
    have hS' : shiftScalarLp (U := U) hρ_cont hρ_c z = ρ_flat (unshear a (F z)) := by
      rw [hS]
      change ρ_flat z = ρ_flat (unshear a (shear a z))
      rw [unshear_shear]
    have hU' : velocityProjection U (c.velocity u) z = velocityProjection Ω u (F z) := by
      rw [hVu, hc_chart z]; rfl
    have hV' : velocityProjection U (c.velocity v) z = velocityProjection Ω v (F z) := by
      rw [hVv, hc_chart z]; rfl
    rw [hS', hU', hV']
  have hP1 := chartMixedOperator_shear_conj_pressure ha1 hU hUb c hc_chart hGrad hMP p v
  have hPrEq : ⟪p, divergence Ω v⟫_ℝ =
      ∫ y in Ω, p y * divergenceOf (operatorGradientProjection Ω v y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [divergence_ae v] with y hy
    rw [hy, Real.inner_apply]
  have hFormEq : chartForm U η (unshearJacLp ha1 U hU hUb) (oneScalarLp U hUb)
      (shiftScalarLp hρ_cont hρ_c) (c.velocity u) (c.velocity v) =
      shiftedForm η hρ_mem u v :=
    ((chartForm_eq_integrals U η (unshearJacLp ha1 U hU hUb) (oneScalarLp U hUb)
        (shiftScalarLp hρ_cont hρ_c) (c.velocity u) (c.velocity v)).trans
      (congrArg₂ (fun x y : ℝ => 2 * η * x + y) hS1 hR1)).trans
      (shiftedForm_eq_integrals η hρ_mem (fun y => hρ_nn (unshear a y)) u v).symm
  exact ((chartMixedOperator_momentum U η (unshearJacLp ha1 U hU hUb) (oneScalarLp U hUb)
      (shiftScalarLp hρ_cont hρ_c) (c.velocity u) (c.velocity v) (c.pressure p)).trans
    (congrArg₂ (fun x y : ℝ => x - y) hFormEq (hP1.trans hPrEq.symm))).trans
    (mixedOperator_momentum (shiftedForm η hρ_mem) (divergence Ω) u p v).symm

set_option maxHeartbeats 800000 in
private lemma chartMixedOperator_shear_conj_div {η : ℝ} {a : Transverse → ℝ}
    (ha1 : ContDiff ℝ 1 a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (c : CapChart (shear a '' U) U)
    (hc_chart : ∀ z, c.chart z = shear a z)
    (hGrad : ∀ w : CapVelocity (shear a '' U),
      (fun z => (operatorGradientProjection U (c.velocity w) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection (shear a '' U) w (shear a z))
    {ρ_flat : Cartesian → ℝ} (hρ_cont : Continuous ρ_flat) (hρ_c : HasCompactSupport ρ_flat)
    (hMP : MeasurePreserving (shearHomeoCont ha1.continuous) (volume.restrict U)
      (volume.restrict (shear a '' U)))
    (u : CapVelocity (shear a '' U)) (p : Lemma02ZeroTrace.ScalarLp (shear a '' U)) :
    (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
        (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) (c.velocity u, c.pressure p)).2 =
      c.pressure (divergence (shear a '' U) u) := by
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a '' U
  have hD1 : (chartMixedOperator U η (unshearJacLp ha1 U hU hUb) (oneScalarLp U hUb)
      (shiftScalarLp hρ_cont hρ_c) (c.velocity u, c.pressure p)).2 =
      weightField U ℝ (oneScalarLp U hUb)
        (chartDivergence U (unshearJacLp ha1 U hU hUb) (c.velocity u)) := rfl
  have hGrad_u := hGrad u
  apply Lp.ext
  filter_upwards [weightField_ae U (oneScalarLp U hUb)
      (chartDivergence U (unshearJacLp ha1 U hU hUb) (c.velocity u)),
    chartDivergence_ae U (unshearJacLp ha1 U hU hUb) (c.velocity u),
    oneScalarLp_ae U hUb, hGrad_u, c.pressure_ae (divergence Ω u),
    hMP.quasiMeasurePreserving.ae_eq_comp (divergence_ae u)] with z hW hC h1 hG hP hDiv
  rw [hD1]
  change weightField U ℝ (oneScalarLp U hUb)
      (chartDivergence U (unshearJacLp ha1 U hU hUb) (c.velocity u)) z =
    (c.pressure (divergence Ω u)) z
  rw [hW, hC, h1, one_smul, hG, hP, hc_chart z]
  change divergenceOf (operatorGradientProjection Ω u (F z)) = (divergence Ω u) (F z)
  exact hDiv.symm

set_option maxHeartbeats 800000 in
private lemma chartMixedOperator_shear_conj {η : ℝ} {a : Transverse → ℝ}
    (ha : ContDiff ℝ 2 a) {U O : Set Cartesian}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U)
    (hO : IsOpen O) (hOne : O.Nonempty) (hSub : O ⊆ U)
    {ρ_flat : Cartesian → ℝ} (hρ_cont : Continuous ρ_flat) (hρ_c : HasCompactSupport ρ_flat)
    (hρ_nn : ∀ z, 0 ≤ ρ_flat z) (hρ_pos : ∀ z ∈ O, 0 < ρ_flat z) (hη : 0 < η) :
    (chartMixedOperator U η (unshearJacLp (ha.of_le (by simp)) U hU hUb)
      (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c)).IsInvertible := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  let c := shearCapChart ha1 hU hUb
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a '' U
  have hρ_mem : MemLp (fun y => Real.sqrt (ρ_flat (unshear a y))) ⊤ (volume.restrict Ω) := by
    have hSqrtCont : Continuous (fun y => Real.sqrt (ρ_flat (unshear a y))) :=
      (hρ_cont.comp (contDiff_unshear ha1).continuous).sqrt
    have hSqrtC : HasCompactSupport (fun y => Real.sqrt (ρ_flat (unshear a y))) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (F.symm.isCompact_preimage.mpr hρ_c.isCompact) ?_
      intro y hy
      refine subset_tsupport _ ?_
      intro h0
      change ρ_flat (unshear a y) = 0 at h0
      exact hy (by simp [h0])
    exact hSqrtCont.memLp_top_of_hasCompactSupport hSqrtC (volume.restrict Ω)
  have hInvPhys := isInvertible_shearedCap_mixedOperator_c2 ha hU hUb hUne hConv
    (F.isOpenMap O hO) (hOne.image F) (image_mono hSub) hρ_mem
    (fun y => hρ_nn (unshear a y))
    (fun y hy => by
      rcases hy with ⟨z, hz, rfl⟩
      change 0 < ρ_flat (unshear a (shear a z))
      rw [unshear_shear]
      exact hρ_pos z hz) hη
  obtain ⟨e_phys, he_phys⟩ := hInvPhys
  have hPre : F ⁻¹' Ω = U := F.injective.preimage_image U
  have hMP : MeasurePreserving F (volume.restrict U) (volume.restrict Ω) := by
    have hEmb := F.toMeasurableEquiv.measurableEmbedding
    have hPre' : shear a ⁻¹' Ω = U := hPre
    change MeasurePreserving (shear a) (volume.restrict U) (volume.restrict Ω)
    simpa only [hPre'] using (measurePreserving_shear_cont ha1.continuous).restrict_preimage_emb hEmb Ω
  have hc_chart : ∀ z, c.chart z = shear a z := fun _ => rfl
  have hGrad : ∀ w : CapVelocity Ω,
      (fun z => (operatorGradientProjection U (c.velocity w) z).comp
        (unshearJacLp ha1 U hU hUb z)) =ᵐ[volume.restrict U]
      fun z => operatorGradientProjection Ω w (shear a z) :=
    chartMixedOperator_shear_conj_grad ha1 hU hUb
  refine ⟨(shearCapDomEquiv c).symm.trans (e_phys.trans (shearCapCodEquiv c)), ?_⟩
  apply ContinuousLinearMap.ext
  rintro ⟨u_f, p_f⟩
  let u := c.velocity.symm u_f
  let p := c.pressure.symm p_f
  have he_apply : e_phys (u, p) = mixedOperator (shiftedForm η hρ_mem) (divergence Ω) (u, p) :=
    DFunLike.congr_fun he_phys (u, p)
  have hArg : (c.velocity u, c.pressure p) = (u_f, p_f) :=
    Prod.ext (c.velocity.apply_symm_apply u_f) (c.pressure.apply_symm_apply p_f)
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v_f
    let v := c.velocity.symm v_f
    have hV' : c.velocity v = v_f := c.velocity.apply_symm_apply v_f
    have hM := chartMixedOperator_shear_conj_mom (η := η) ha1 hU hUb c hc_chart hGrad
      hρ_cont hρ_c hρ_nn hρ_mem hMP u p v
    have hM' : (mixedOperator (shiftedForm η hρ_mem) (divergence Ω) (u, p)).1 v =
        (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
          (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) (u_f, p_f)).1 v_f :=
      hM.symm.trans (congrArg₂ (fun a b => (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
        (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) a).1 b) hArg hV')
    exact (congrArg (fun x : (CapVelocity Ω →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp Ω =>
        x.1 v) he_apply).trans hM'
  · have hD := chartMixedOperator_shear_conj_div (η := η) ha1 hU hUb c hc_chart hGrad
      hρ_cont hρ_c hMP u p
    have hD' : c.pressure (divergence Ω u) =
        (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
          (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) (u_f, p_f)).2 :=
      hD.symm.trans (congrArg (fun a => (chartMixedOperator U η (unshearJacLp ha1 U hU hUb)
        (oneScalarLp U hUb) (shiftScalarLp hρ_cont hρ_c) a).2) hArg)
    exact (congrArg (fun x : (CapVelocity Ω →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp Ω =>
        c.pressure x.2) he_apply).trans hD'

private lemma isInvertible_and_tendsto_inverse_of_tendsto {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : ℕ → X →L[ℝ] Y} {A₀ : X →L[ℝ] Y}
    (hTend : Tendsto A atTop (𝓝 A₀)) (h₀ : A₀.IsInvertible) :
    (∀ᶠ n in atTop, (A n).IsInvertible) ∧
      Tendsto (fun n => (A n).inverse) atTop (𝓝 A₀.inverse) := by
  obtain ⟨e, he⟩ := h₀
  let B : ℕ → X →L[ℝ] X := fun n => e.symm.toContinuousLinearMap.comp (A n)
  have hB : Tendsto B atTop (𝓝 (1 : X →L[ℝ] X)) := by
    have h1 : e.symm.toContinuousLinearMap.comp A₀ = 1 := by
      ext v
      have hev : A₀ v = e v := DFunLike.congr_fun he.symm v
      simp [hev]
    rw [← h1]
    exact (continuous_const.clm_comp continuous_id).continuousAt.tendsto.comp hTend
  have hUnit : ∀ᶠ n in atTop, IsUnit (B n) := hB (Units.isOpen.mem_nhds isUnit_one)
  have hInv : ∀ᶠ n in atTop, (A n).IsInvertible := by
    filter_upwards [hUnit] with n hn
    rcases hn with ⟨u, hu⟩
    refine ⟨(ContinuousLinearEquiv.ofUnit u).trans e, ?_⟩
    ext v
    have hBv : B n v = (u : X →L[ℝ] X) v := DFunLike.congr_fun hu.symm v
    have hEv : e (B n v) = A n v := by
      have h1 : e.toContinuousLinearMap.comp (B n) = A n := by
        ext w
        change e (e.symm (A n w)) = A n w
        exact e.apply_symm_apply _
      exact DFunLike.congr_fun h1 v
    change e ((u : X →L[ℝ] X) v) = A n v
    rw [← hBv, hEv]
  have h₀' : A₀.IsInvertible := ⟨e, he⟩
  have hInvTend : Tendsto (fun n => (A n).inverse) atTop (𝓝 A₀.inverse) :=
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h₀' (n := (0 : ℕ∞ω))).continuousAt.tendsto.comp hTend
  exact ⟨hInv, hInvTend⟩

private lemma chartMixedOperator_tendsto_inverse {U : Set Cartesian} (η : ℝ)
    {J : ℕ → MatrixCoefficient U} {J₀ : MatrixCoefficient U}
    (w shift : ScalarCoefficient U)
    (hJ : Tendsto J atTop (𝓝 J₀))
    (h₀ : (chartMixedOperator U η J₀ w shift).IsInvertible) :
    (∀ᶠ n in atTop, (chartMixedOperator U η (J n) w shift).IsInvertible) ∧
      Tendsto (fun n => (chartMixedOperator U η (J n) w shift).inverse) atTop
        (𝓝 (chartMixedOperator U η J₀ w shift).inverse) := by
  have hCont : ContinuousAt (fun J' : MatrixCoefficient U => chartMixedOperator U η J' w shift) J₀ :=
    (contDiffAt_chartMixedOperator U η (n := (0 : ℕ∞ω))
      contDiffAt_id contDiffAt_const contDiffAt_const).continuousAt
  exact isInvertible_and_tendsto_inverse_of_tendsto (hCont.tendsto.comp hJ) h₀

private lemma fderiv_unshear_eq {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (y : Cartesian) :
    fderiv ℝ (unshear a) y =
      ContinuousLinearMap.id ℝ Cartesian -
        ((fderiv ℝ a (Lemma05NormalShear.horizontal y)).comp
          Lemma05NormalShear.horizontal).smulRight (axis 2) := by
  have hD : HasFDerivAt (unshear a)
      (ContinuousLinearMap.id ℝ Cartesian -
        ((fderiv ℝ a (Lemma05NormalShear.horizontal y)).comp
          Lemma05NormalShear.horizontal).smulRight (axis 2)) y :=
    (hasFDerivAt_id y).sub
      ((((ha.differentiable one_ne_zero (Lemma05NormalShear.horizontal y)).hasFDerivAt.comp
        y Lemma05NormalShear.horizontal.hasFDerivAt)).smul_const (axis 2))
  exact hD.fderiv

private lemma tendsto_unshearJacLp {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {S : Set Transverse} (hMapS : ∀ z ∈ U, Lemma05NormalShear.horizontal z ∈ S)
    {a_n : ℕ → Transverse → ℝ} {a : Transverse → ℝ}
    (ha_n : ∀ n, ContDiff ℝ 1 (a_n n)) (ha : ContDiff ℝ 1 a)
    (hTend : TendstoUniformlyOn (fun n => fderiv ℝ (a_n n)) (fderiv ℝ a) atTop S) :
    Tendsto (fun n => unshearJacLp (ha_n n) U hU hUb) atTop
      (𝓝 (unshearJacLp ha U hU hUb)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hAxis : ‖axis (2 : Fin 3)‖ = 1 := by simp [axis, PiLp.norm_single]
  have hHor_le : ‖(Lemma05NormalShear.horizontal : Cartesian →L[ℝ] Transverse)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Lemma05NormalShear.horizontal_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one]
    nlinarith [sq_nonneg (v 2)]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hTend) (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hBound : ∀ᵐ z ∂volume.restrict U,
      ‖(unshearJacLp (ha_n n) U hU hUb - unshearJacLp ha U hU hUb) z‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      Lp.coeFn_sub (unshearJacLp (ha_n n) U hU hUb) (unshearJacLp ha U hU hUb),
      unshearJacLp_ae (ha_n n) U hU hUb, unshearJacLp_ae ha U hU hUb] with z hz hSub hJn hJa
    rw [hSub, Pi.sub_apply, hJn, hJa, fderiv_unshear_eq (ha_n n), fderiv_unshear_eq ha]
    have hHor_n : Lemma05NormalShear.horizontal (shear (a_n n) z) =
        Lemma05NormalShear.horizontal z := by simp [shear]
    have hHor_a : Lemma05NormalShear.horizontal (shear a z) =
        Lemma05NormalShear.horizontal z := by simp [shear]
    rw [hHor_n, hHor_a]
    have hLin : (ContinuousLinearMap.id ℝ Cartesian -
          ((fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal).smulRight (axis 2)) -
        (ContinuousLinearMap.id ℝ Cartesian -
          ((fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal).smulRight (axis 2)) =
        - (((fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
              fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal).smulRight (axis 2)) := by
      ext v
      simp [ContinuousLinearMap.smulRight_apply, sub_smul]
    rw [hLin, norm_neg]
    have hSmulRight : ‖((fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
          fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
        Lemma05NormalShear.horizontal).smulRight (axis 2)‖ ≤
        ‖(fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
          fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
        Lemma05NormalShear.horizontal‖ * ‖axis (2 : Fin 3)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖((fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
              fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal) v‖ * ‖axis (2 : Fin 3)‖
        _ ≤ (‖(fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
              fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal‖ * ‖v‖) * ‖axis (2 : Fin 3)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
        _ = (‖(fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
              fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
            Lemma05NormalShear.horizontal‖ * ‖axis (2 : Fin 3)‖) * ‖v‖ := by ring
    calc ‖((fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
            fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
          Lemma05NormalShear.horizontal).smulRight (axis 2)‖
      _ ≤ ‖(fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
            fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
          Lemma05NormalShear.horizontal‖ * ‖axis (2 : Fin 3)‖ := hSmulRight
      _ = ‖(fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
            fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
          Lemma05NormalShear.horizontal‖ := by rw [hAxis, mul_one]
      _ ≤ ‖fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
            fderiv ℝ a (Lemma05NormalShear.horizontal z)‖ *
          ‖(Lemma05NormalShear.horizontal : Cartesian →L[ℝ] Transverse)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (a_n n) (Lemma05NormalShear.horizontal z) -
            fderiv ℝ a (Lemma05NormalShear.horizontal z)‖ * 1 :=
          mul_le_mul_of_nonneg_left hHor_le (norm_nonneg _)
      _ ≤ ε / 2 := by
          rw [mul_one, ← dist_eq_norm, dist_comm]
          exact (hN n hn (Lemma05NormalShear.horizontal z) (hMapS z hz)).le
  have hELp : eLpNorm (unshearJacLp (ha_n n) U hU hUb - unshearJacLp ha U hU hUb :
      MatrixCoefficient U) ⊤ (volume.restrict U) ≤ ENNReal.ofReal (ε / 2) := by
    have h0 := eLpNorm_le_of_ae_bound hBound (p := (⊤ : ℝ≥0∞))
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h0
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hELp).trans_lt (half_lt_self hε)

lemma memLp_continuousOn_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {f : Cartesian → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  obtain ⟨M₀, hM₀⟩ := hUb.isCompact_closure.bddAbove_image hf.norm.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable (max M₀ 0)
    (ae_restrict_of_forall_mem hU.measurableSet fun z hz =>
      (hM₀ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))

private def capVelocityOfContDiff {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) : CapVelocity U :=
  let hv_mem : MemLp v 2 (volume.restrict U) := memLp_continuousOn_bounded hU hUb hv.continuous
  let hD_mem : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (fderiv ℝ v z))
      2 (volume.restrict U) :=
    Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap.comp_memLp'
      (memLp_continuousOn_bounded hU hUb (hv.continuous_fderiv one_ne_zero))
  ⟨WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _), by
    change WeakDerivative volume U ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).1
      ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).2
    have hV_ae : ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).1 =ᵐ[volume.restrict U] v :=
      hv_mem.coeFn_toLp
    have hD_ae : ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).2 =ᵐ[volume.restrict U]
        fderiv ℝ v := by
      refine (gradientLpEquiv_ae (hD_mem.toLp _)).trans ?_
      filter_upwards [hD_mem.coeFn_toLp] with z hz
      rw [hz]
      exact Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply _
    intro e φ hφ hφc hφU
    have hW := weakDerivative_of_contDiffOn hU hv.contDiffOn e φ hφ hφc hφU
    have hL : (∫ z in U, fderiv ℝ φ z e •
        ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).1 z) =
        ∫ z in U, fderiv ℝ φ z e • v z := by
      refine integral_congr_ae ?_
      filter_upwards [hV_ae] with z hz
      rw [hz]
    have hR : (∫ z in U, φ z •
        ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hD_mem.toLp _))).2 z e) =
        ∫ z in U, φ z • fderiv ℝ v z e := by
      refine integral_congr_ae ?_
      filter_upwards [hD_ae] with z hz
      rw [hz]
    rw [hL, hR]
    exact hW⟩

private lemma capVelocityOfContDiff_value_ae {U : Set Cartesian} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) :
    (velocityProjection U (capVelocityOfContDiff hU hUb hv) : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      v :=
  (memLp_continuousOn_bounded hU hUb hv.continuous).coeFn_toLp

private lemma capVelocityOfContDiff_grad_ae {U : Set Cartesian} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) :
    (operatorGradientProjection U (capVelocityOfContDiff hU hUb hv) : Cartesian → Tensor) =ᵐ[volume.restrict U]
      fderiv ℝ v := by
  let hD_mem : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (fderiv ℝ v z))
      2 (volume.restrict U) :=
    Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap.comp_memLp'
      (memLp_continuousOn_bounded hU hUb (hv.continuous_fderiv one_ne_zero))
  refine (gradientLpEquiv_ae (hD_mem.toLp _)).trans ?_
  filter_upwards [hD_mem.coeFn_toLp] with z hz
  rw [hz]
  exact Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply _

def wallTensorFlat (b₁ : ContDiffBump (0 : ℝ)) (a : Transverse → ℝ)
    (b_g : Transverse → Cartesian) (z : Cartesian) : Tensor :=
  (- (b₁ (z 2) * normAreaDensity a (Lemma05NormalShear.horizontal z))) •
    ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight
      (b_g (Lemma05NormalShear.horizontal z)))

def wallForceFlat (b₁ : ContDiffBump (0 : ℝ)) (a : Transverse → ℝ)
    (b_g : Transverse → Cartesian) (z : Cartesian) : Cartesian :=
  (- (deriv b₁ (z 2) * normAreaDensity a (Lemma05NormalShear.horizontal z))) •
    b_g (Lemma05NormalShear.horizontal z)

/-- The volume terms that lift the wall traction converge uniformly on each compact cap
when the traction and first derivatives of the wall graph converge uniformly. -/
lemma tendstoUniformlyOn_wallLift
    (b₁ : ContDiffBump (0 : ℝ)) {S : Set Cartesian} (hS : IsCompact S)
    {W : Set Transverse} (hMap : MapsTo Lemma05NormalShear.horizontal S W)
    {a_n : ℕ → Transverse → ℝ} {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a)
    {b_n : ℕ → Transverse → Cartesian} {b : Transverse → Cartesian} (hb : ContinuousOn b W)
    (hDa : TendstoUniformlyOn (fun n => fderiv ℝ (a_n n)) (fderiv ℝ a) atTop W)
    (hB : TendstoUniformlyOn b_n b atTop W) :
    TendstoUniformlyOn (fun n => wallTensorFlat b₁ (a_n n) (b_n n)) (wallTensorFlat b₁ a b) atTop S ∧
    TendstoUniformlyOn (fun n => wallForceFlat b₁ (a_n n) (b_n n)) (wallForceFlat b₁ a b) atTop S := by
  let h := Lemma05NormalShear.horizontal
  let X := Cartesian × (Transverse →L[ℝ] ℝ) × Cartesian
  let q_n (n : ℕ) (z : Cartesian) : X := (z, fderiv ℝ (a_n n) (h z), b_n n (h z))
  let q (z : Cartesian) : X := (z, fderiv ℝ a (h z), b (h z))
  have hQ : TendstoUniformlyOn q_n q atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDa ε hε,
      Metric.tendstoUniformlyOn_iff.mp hB ε hε] with n hnA hnB z hz
    change max (dist z z) (max (dist (fderiv ℝ a (h z)) (fderiv ℝ (a_n n) (h z)))
      (dist (b (h z)) (b_n n (h z)))) < ε
    rw [dist_self, max_lt_iff, max_lt_iff]
    exact ⟨hε, hnA (h z) (hMap hz), hnB (h z) (hMap hz)⟩
  have hqCont : ContinuousOn q S :=
    continuous_id.continuousOn.prodMk
      (((ha.continuous_fderiv one_ne_zero).comp h.continuous).continuousOn.prodMk
        (hb.comp h.continuous.continuousOn hMap))
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hqCont).bddAbove_image continuous_norm.continuousOn
  have hqBound : ∀ z ∈ S, ‖q z‖ ≤ M :=
    fun z hz => hM (mem_image_of_mem _ (mem_image_of_mem _ hz))
  let K : Set X := closedBall 0 (M + 1)
  have hqMem : ∀ z ∈ S, q z ∈ K := fun z hz =>
    mem_closedBall_zero_iff.mpr ((hqBound z hz).trans (by linarith))
  have hqNMem : ∀ᶠ n in atTop, ∀ z ∈ S, q_n n z ∈ K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQ 1 zero_lt_one] with n hn z hz
    apply mem_closedBall_zero_iff.mpr
    have hNear : ‖q_n n z - q z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hn z hz
    exact (norm_le_norm_sub_add (q_n n z) (q z)).trans
      (by linarith [hqBound z hz])
  let wallTensor (v : X) : Tensor :=
    (- (b₁ (v.1 2) * Real.sqrt (1 + ‖v.2.1‖ ^ 2))) •
      ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v.2.2)
  let wallForce (v : X) : Cartesian :=
    (- (deriv b₁ (v.1 2) * Real.sqrt (1 + ‖v.2.1‖ ^ 2))) • v.2.2
  have hZ : Continuous (fun v : X => v.1 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous.comp continuous_fst
  have hDens : Continuous (fun v : X => Real.sqrt (1 + ‖v.2.1‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add ((continuous_fst.comp continuous_snd).norm.pow 2))
  let P : Cartesian →L[ℝ] Tensor :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian)
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)
  have hTensor : Continuous wallTensor :=
    ((b₁.continuous.comp hZ).mul hDens).neg.smul (P.continuous.comp (continuous_snd.comp continuous_snd))
  have hDeriv : Continuous (deriv b₁ : ℝ → ℝ) :=
    (b₁.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hForce : Continuous wallForce :=
    ((hDeriv.comp hZ).mul hDens).neg.smul (continuous_snd.comp continuous_snd)
  have hK : IsCompact K := isCompact_closedBall _ _
  exact ⟨UniformContinuousOn.comp_tendstoUniformlyOn_eventually hqNMem hqMem
      (hK.uniformContinuousOn_of_continuous hTensor.continuousOn) hQ,
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually hqNMem hqMem
      (hK.uniformContinuousOn_of_continuous hForce.continuousOn) hQ⟩

private lemma frobeniusPairing_projTwo_smulRight (v : Cartesian) (A : Tensor) :
    frobeniusPairing
        ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v) A =
      ⟪v, A (axis 2)⟫_ℝ := by
  have hFrob : frobeniusPairing
      ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v) A =
      ∑ j : Fin 3,
        ⟪(((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v)
            (EuclideanSpace.single j 1)),
         A (EuclideanSpace.single j 1)⟫_ℝ := rfl
  rw [hFrob, Fin.sum_univ_three]
  have h0 : ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = 0 := by simp
  have h1 : ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = 0 := by simp
  have h2 : ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 1 := by simp
  simp only [Fin.isValue, ContinuousLinearMap.smulRight_apply, h0, h1, h2,
    zero_smul, one_smul, inner_zero_left, zero_add]
  rfl

private lemma exists_wallFTCLift_c1 {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {R_cap r_supp : ℝ} (_hRcap : 0 < R_cap) (_hr : 0 < r_supp) (_hrR : r_supp < R_cap)
    {δ_wall : ℝ} (hδ_pos : 0 < δ_wall) (hδ_sum : r_supp + δ_wall < R_cap)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < δ_wall) (hb₁_in : 0 < b₁.rIn)
    {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a)
    {b_g : Transverse → Cartesian}
    (hb_cont : ContinuousOn b_g (closedBall (Lemma05NormalShear.horizontal z₀) r_supp))
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ) (_hψc : HasCompactSupport ψ)
    (hψ_supp : tsupport (fun z => ψ (shear a z)) ⊆ ball z₀ r_supp) :
    (∫ z in ball z₀ R_cap ∩ {z | 0 < z 2},
        frobeniusPairing (wallTensorFlat b₁ a b_g z) (fderiv ℝ ψ (shear a z)) +
          ⟪wallForceFlat b₁ a b_g z, ψ (shear a z)⟫_ℝ) =
      ∫ w in ball (Lemma05NormalShear.horizontal z₀) r_supp,
        ⟪b_g w, ψ (normGraphPoint a w)⟫_ℝ * normAreaDensity a w := by
  let U_core : Set Cartesian := ball z₀ R_cap ∩ {z | 0 < z 2}
  let w₀ : Transverse := Lemma05NormalShear.horizontal z₀
  let B := cartesianSplit (Fin.last 2)
  have hB : MeasurePreserving B volume volume := measurePreserving_cartesianSplit (Fin.last 2)
  have hB_emb : MeasurableEmbedding B.symm := B.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hB_fst (z : Cartesian) : (B z).1 = Lemma05NormalShear.horizontal z := by
    ext i
    rw [cartesianSplit_fst_apply, Lemma05NormalShear.horizontal_apply, Fin.succAbove_last]
  have hB_snd (z : Cartesian) : (B z).2 = z 2 := rfl
  have hBsymm_hor (w : Transverse) (t : ℝ) :
      Lemma05NormalShear.horizontal (B.symm (w, t)) = w := by
    rw [← hB_fst, B.apply_symm_apply]
  have hBsymm_two (w : Transverse) (t : ℝ) : (B.symm (w, t)) 2 = t := by
    rw [← hB_snd, B.apply_symm_apply]
  have hBsymm_sub (w : Transverse) (t : ℝ) : B.symm (w, t) - z₀ = B.symm (w - w₀, t) := by
    apply B.injective
    rw [map_sub, B.apply_symm_apply, B.apply_symm_apply]
    ext <;> simp [hB_fst, hB_snd, hz₀2, w₀]
  have hBsymm_sq (u : Transverse) (s : ℝ) : ‖B.symm (u, s)‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
    have hEqH := hBsymm_hor u s
    have h0 : (B.symm (u, s)).ofLp 0 = u.ofLp 0 := by
      have := congrArg (fun x : Transverse => x.ofLp 0) hEqH
      exact this
    have h1 : (B.symm (u, s)).ofLp 1 = u.ofLp 1 := by
      have := congrArg (fun x : Transverse => x.ofLp 1) hEqH
      exact this
    have h2 : (B.symm (u, s)).ofLp 2 = s := hBsymm_two u s
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two, h0, h1, h2]
  have hBsymm_norm (w : Transverse) (t : ℝ) :
      ‖B.symm (w, t) - z₀‖ ≤ ‖w - w₀‖ + |t| := by
    rw [hBsymm_sub, ← sq_le_sq₀ (norm_nonneg _) (by positivity), hBsymm_sq]
    nlinarith [sq_abs t, norm_nonneg (w - w₀), abs_nonneg t]
  have hBsymm_shear0 (w : Transverse) :
      shear a (B.symm (w, 0)) = normGraphPoint a w := by
    apply B.injective
    change B (B.symm (w, 0) + a (Lemma05NormalShear.horizontal (B.symm (w, 0))) • axis 2) =
      B (normGraphPoint a w)
    rw [map_add, map_smul, B.apply_symm_apply, hBsymm_hor]
    have hAxis : B (axis 2) = (0, 1) := by
      apply Prod.ext
      · rw [hB_fst]; ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, axis]
      · simp [B, axis]
    have hNormG : B (normGraphPoint a w) = (w, a w) := by
      apply Prod.ext
      · rw [hB_fst]; ext i; fin_cases i <;> rfl
      · rfl
    rw [hAxis, hNormG]
    ext <;> simp
  have hBsymm_shear (w : Transverse) (t : ℝ) :
      shear a (B.symm (w, t)) = normGraphPoint a w + t • axis 2 := by
    have hZ : B.symm (w, t) = B.symm (w, 0) + t • axis 2 := by
      apply B.injective
      rw [map_add, map_smul, B.apply_symm_apply, B.apply_symm_apply]
      have hAxis : B (axis 2) = (0, 1) := by
        apply Prod.ext
        · rw [hB_fst]; ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, axis]
        · simp [B, axis]
      rw [hAxis]
      ext <;> simp
    rw [← hBsymm_shear0 w, hZ]
    dsimp only [shear]
    rw [map_add, map_smul, Lemma05NormalShear.horizontal_axis_two, smul_zero, add_zero]
    abel
  let integrand : Cartesian → ℝ := fun z =>
    frobeniusPairing (wallTensorFlat b₁ a b_g z) (fderiv ℝ ψ (shear a z)) +
      ⟪wallForceFlat b₁ a b_g z, ψ (shear a z)⟫_ℝ
  have hU_meas : MeasurableSet U_core :=
    (isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)).measurableSet
  have hB_symm_mp : MeasurePreserving B.symm volume volume := hB.symm B.toHomeomorph.toMeasurableEquiv
  have hInt_prod : (∫ z in U_core, integrand z) =
      ∫ p : Transverse × ℝ, U_core.indicator integrand (B.symm p) := by
    rw [← integral_indicator hU_meas]
    exact (hB_symm_mp.integral_comp hB_emb (U_core.indicator integrand)).symm
  have hZero_outside : ∀ w : Transverse, ∀ t : ℝ,
      w ∉ ball w₀ r_supp ∨ t ∉ Ioo 0 δ_wall → U_core.indicator integrand (B.symm (w, t)) = 0 := by
    intro w t hOut
    by_cases hU : B.symm (w, t) ∈ U_core
    · rw [indicator_of_mem hU]
      rcases hOut with hwOut | htOut
      · have hNotBall : B.symm (w, t) ∉ ball z₀ r_supp := by
          intro hMem
          rw [mem_ball, dist_eq_norm] at hMem
          have hW_le : ‖w - w₀‖ ≤ ‖B.symm (w, t) - z₀‖ := by
            rw [hBsymm_sub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hBsymm_sq]
            nlinarith [sq_nonneg t]
          exact hwOut (by simpa [mem_ball, dist_eq_norm] using hW_le.trans_lt hMem)
        have hNotT : B.symm (w, t) ∉ tsupport (fun z => ψ (shear a z)) := fun ht => hNotBall (hψ_supp ht)
        have hEv0 : (fun z => ψ (shear a z)) =ᶠ[𝓝 (B.symm (w, t))] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hNotT
        have hψ0 : ψ (shear a (B.symm (w, t))) = 0 := hEv0.eq_of_nhds
        have hDψ0 : fderiv ℝ ψ (shear a (B.symm (w, t))) = 0 := by
          have hComp : fderiv ℝ (fun z => ψ (shear a z)) (B.symm (w, t)) = 0 := by
            rw [hEv0.fderiv_eq]; simp
          have hChain : fderiv ℝ (fun z => ψ (shear a z)) (B.symm (w, t)) =
              (fderiv ℝ ψ (shear a (B.symm (w, t)))).comp (fderiv ℝ (shear a) (B.symm (w, t))) :=
            ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp (B.symm (w, t))
              ((contDiff_shear ha).differentiable one_ne_zero _).hasFDerivAt).fderiv
          rw [hComp] at hChain
          have hInv : (fderiv ℝ (shear a) (B.symm (w, t))).comp
              (fderiv ℝ (unshear a) (shear a (B.symm (w, t)))) =
              ContinuousLinearMap.id ℝ Cartesian := by
            have hc := ((contDiff_shear ha).differentiable one_ne_zero _).hasFDerivAt.comp
              (shear a (B.symm (w, t)))
              ((contDiff_unshear ha).differentiable one_ne_zero _).hasFDerivAt
            have hEq : shear a ∘ unshear a = id := funext (shear_unshear a)
            rw [hEq, unshear_shear] at hc
            exact hc.unique (hasFDerivAt_id _)
          apply ContinuousLinearMap.ext
          intro v
          have h1 : (fderiv ℝ ψ (shear a (B.symm (w, t))))
              ((fderiv ℝ (shear a) (B.symm (w, t))) (fderiv ℝ (unshear a) (shear a (B.symm (w, t))) v)) = 0 := by
            have := congrArg (fun L : Cartesian →L[ℝ] Cartesian =>
              L (fderiv ℝ (unshear a) (shear a (B.symm (w, t))) v)) hChain.symm
            simpa only [ContinuousLinearMap.comp_apply, zero_apply] using this
          have hId : (fderiv ℝ (shear a) (B.symm (w, t)))
              (fderiv ℝ (unshear a) (shear a (B.symm (w, t))) v) = v :=
            DFunLike.congr_fun hInv v
          rwa [hId] at h1
        simp [integrand, hψ0, hDψ0, frobeniusPairing]
      · have htPos : 0 < t := by simpa [U_core, hBsymm_two] using hU.2
        have hNotLt : ¬ t < δ_wall := fun hlt => htOut ⟨htPos, hlt⟩
        have hNotT_b : t ∉ tsupport b₁ := by
          rw [b₁.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos htPos, not_le]
          exact hb₁_out.trans_le (not_lt.mp hNotLt)
        have hEv0 : (b₁ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hNotT_b
        have hb1_0 : b₁ t = 0 := hEv0.eq_of_nhds
        have hdb1_0 : deriv b₁ t = 0 := by rw [hEv0.deriv_eq]; simp
        simp [integrand, wallTensorFlat, wallForceFlat, hBsymm_two, hb1_0, hdb1_0, frobeniusPairing]
    · rw [indicator_of_notMem hU]
  have hMem_inside : ∀ w ∈ ball w₀ r_supp, ∀ t ∈ Ioo 0 δ_wall, B.symm (w, t) ∈ U_core := by
    intro w hw t ht
    refine ⟨?_, by simpa [hBsymm_two] using ht.1⟩
    rw [mem_ball, dist_eq_norm]
    have hw_lt : ‖w - w₀‖ < r_supp := by simpa [mem_ball, dist_eq_norm] using hw
    have ht_abs : |t| < δ_wall := by rw [abs_of_pos ht.1]; exact ht.2
    linarith [hBsymm_norm w t]
  have hInd_eq : (fun p : Transverse × ℝ => U_core.indicator integrand (B.symm p)) =
      ((ball w₀ r_supp) ×ˢ Ioo 0 δ_wall).indicator (fun p => integrand (B.symm p)) := by
    ext ⟨w, t⟩
    by_cases hMem : (w, t) ∈ ball w₀ r_supp ×ˢ Ioo 0 δ_wall
    · rw [indicator_of_mem hMem, indicator_of_mem (hMem_inside w hMem.1 t hMem.2)]
    · rw [indicator_of_notMem hMem]
      refine hZero_outside w t ?_
      simpa only [mem_prod, not_and_or] using hMem
  have hCont_box : ContinuousOn (fun p : Transverse × ℝ => integrand (B.symm p))
      (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) := by
    have hBsymm_cont : Continuous (fun p : Transverse × ℝ => B.symm p) := B.symm.continuous
    have hShear_cont : Continuous (fun p : Transverse × ℝ => shear a (B.symm p)) :=
      (contDiff_shear ha).continuous.comp hBsymm_cont
    have hDψ_cont : ContinuousOn (fun p : Transverse × ℝ => (fderiv ℝ ψ (shear a (B.symm p))) (axis 2))
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      (((hψ.continuous_fderiv one_ne_zero).comp hShear_cont).clm_apply continuous_const).continuousOn
    have hψ_cont' : ContinuousOn (fun p : Transverse × ℝ => ψ (shear a (B.symm p)))
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      (hψ.continuous.comp hShear_cont).continuousOn
    have hDens_cont : ContinuousOn (fun p : Transverse × ℝ => normAreaDensity a p.1)
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      (continuous_const.add (((ha.continuous_fderiv one_ne_zero).comp continuous_fst).norm.pow 2)).sqrt.continuousOn
    have hb_box : ContinuousOn (fun p : Transverse × ℝ => b_g p.1)
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      hb_cont.comp continuousOn_fst fun p hp => hp.1
    have hb₁_cont : ContinuousOn (fun p : Transverse × ℝ => b₁ p.2)
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      (b₁.continuous.comp continuous_snd).continuousOn
    have hdb₁_cont : ContinuousOn (fun p : Transverse × ℝ => deriv b₁ p.2)
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) :=
      (((b₁.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl).comp
        continuous_snd).continuousOn
    have hScalar_eq : EqOn
        (fun p : Transverse × ℝ =>
          (- (b₁ p.2 * normAreaDensity a p.1)) *
              ⟪b_g p.1, (fderiv ℝ ψ (shear a (B.symm p))) (axis 2)⟫_ℝ +
            (- (deriv b₁ p.2 * normAreaDensity a p.1)) *
              ⟪b_g p.1, ψ (shear a (B.symm p))⟫_ℝ)
        (fun p : Transverse × ℝ => integrand (B.symm p))
        (closedBall w₀ r_supp ×ˢ Icc 0 δ_wall) := fun p _ => by
      dsimp only [integrand, wallTensorFlat, wallForceFlat]
      rw [hBsymm_hor, hBsymm_two, frobeniusPairing_smul_left, frobeniusPairing_projTwo_smulRight,
        real_inner_smul_left]
    exact ((((hb₁_cont.mul hDens_cont).neg.mul (hb_box.inner hDψ_cont)).add
      ((hdb₁_cont.mul hDens_cont).neg.mul (hb_box.inner hψ_cont')))).congr hScalar_eq.symm
  have hIntOn_prod : IntegrableOn (fun p : Transverse × ℝ => integrand (B.symm p))
      (ball w₀ r_supp ×ˢ Ioo 0 δ_wall) volume :=
    (hCont_box.integrableOn_compact
      ((isCompact_closedBall w₀ r_supp).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  rw [hInt_prod, hInd_eq, integral_indicator (measurableSet_ball.prod measurableSet_Ioo)]
  have hVol : (volume : Measure (Transverse × ℝ)) = volume.prod volume :=
    Measure.volume_eq_prod (α := Transverse) (β := ℝ)
  rw [hVol] at hIntOn_prod ⊢
  rw [setIntegral_prod _ hIntOn_prod]
  refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
  have hG_deriv : ∀ t ∈ uIcc 0 δ_wall,
      HasDerivAt (fun s : ℝ => - (b₁ s * normAreaDensity a w) *
        ⟪b_g w, ψ (shear a (B.symm (w, s)))⟫_ℝ) (integrand (B.symm (w, t))) t := by
    intro t _ht
    have h1 : HasDerivAt (fun s : ℝ => - (b₁ s * normAreaDensity a w))
        (- (deriv b₁ t * normAreaDensity a w)) t :=
      ((((b₁.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
        one_ne_zero t).hasDerivAt.mul_const _).neg)
    have hShear_d : HasDerivAt (fun s : ℝ => shear a (B.symm (w, s))) (axis 2) t := by
      have hFun : (fun s : ℝ => shear a (B.symm (w, s))) =
          fun s : ℝ => normGraphPoint a w + s • axis 2 := funext (hBsymm_shear w)
      rw [hFun]
      exact (hasDerivAt_const t (normGraphPoint a w)).add ((hasDerivAt_id t).smul_const (axis 2)) |>.congr_deriv
        (by simp only [zero_add, one_smul])
    have hψ_d : HasDerivAt (fun s : ℝ => ψ (shear a (B.symm (w, s))))
        ((fderiv ℝ ψ (shear a (B.symm (w, t)))) (axis 2)) t :=
      ((hψ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hShear_d
    have hInn_d : HasDerivAt (fun s : ℝ => ⟪b_g w, ψ (shear a (B.symm (w, s)))⟫_ℝ)
        ⟪b_g w, (fderiv ℝ ψ (shear a (B.symm (w, t)))) (axis 2)⟫_ℝ t :=
      ((hasDerivAt_const t (b_g w)).inner ℝ hψ_d).congr_deriv (by simp)
    have hProd := h1.mul hInn_d
    have hEq_val : (- (deriv b₁ t * normAreaDensity a w)) *
          ⟪b_g w, ψ (shear a (B.symm (w, t)))⟫_ℝ +
        (- (b₁ t * normAreaDensity a w)) *
          ⟪b_g w, (fderiv ℝ ψ (shear a (B.symm (w, t)))) (axis 2)⟫_ℝ =
        integrand (B.symm (w, t)) := by
      dsimp only [integrand, wallTensorFlat, wallForceFlat]
      rw [hBsymm_hor, hBsymm_two, frobeniusPairing_smul_left, frobeniusPairing_projTwo_smulRight,
        real_inner_smul_left]
      ring
    rwa [hEq_val] at hProd
  have hCont_t : ContinuousOn (fun t => integrand (B.symm (w, t))) (uIcc 0 δ_wall) := by
    rw [uIcc_of_le hδ_pos.le]
    exact hCont_box.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨ball_subset_closedBall hw, ht⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hCont_t.intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_pos.le, hFTC]
  have hb₁_0 : b₁ 0 = 1 := b₁.one_of_mem_closedBall (by simpa using hb₁_in.le)
  have hb₁_δ : b₁ δ_wall = 0 := Function.notMem_support.mp <| by
    rw [b₁.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos, not_lt]
    exact hb₁_out.le
  rw [hb₁_δ, hb₁_0, hBsymm_shear0 w]
  ring

/-- Hölder data on a bounded open patch is square integrable. -/
lemma memLp_of_holderData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set Cartesian} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q)
    {f : Cartesian → E} {k : ℕ} {β B : ℝ} (hf : HolderData Q f k β B) :
    MemLp f 2 (volume.restrict Q) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQb.measure_lt_top⟩
  obtain ⟨J, M, H, hBound, _⟩ := hf
  refine MemLp.of_bound
    ((J.contDiffOn.continuousOn).aestronglyMeasurable hQ.measurableSet) (M 0) ?_
  filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
  have h1 := hBound.jet_le 0 (Nat.zero_le k) x (subset_closure hx)
  have hEq : (J.jet 0 x Fin.elim0 : E) = f x := by
    change J.value x = f x
    exact J.value_eq hx
  calc ‖f x‖
    _ = ‖J.jet 0 x Fin.elim0‖ := congrArg norm hEq.symm
    _ ≤ ‖J.jet 0 x‖ * ∏ i : Fin 0, ‖Fin.elim0 i‖ := (J.jet 0 x).le_opNorm Fin.elim0
    _ = ‖J.jet 0 x‖ := by simp
    _ ≤ M 0 := h1

lemma memLp_of_forceBound {Q : Set Cartesian} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q)
    {β Bf : ℝ} {f : Cartesian → Cartesian} {k : ℕ} (hf : ForceBound Q β f Bf k) :
    MemLp f 2 (volume.restrict Q) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQb.measure_lt_top⟩
  cases k with
  | zero =>
    exact MemLp.of_bound hf.2.1 Bf hf.2.2
  | succ n =>
    exact memLp_of_holderData hQ hQb hf

private def rhsFunctional (U : Set Cartesian) (J : MatrixCoefficient U)
    (F : FrobeniusLp U) (g : Lemma02WeakH1Closed.VelocityLp U) : CapVelocity U →L[ℝ] ℝ :=
  (innerSL ℝ F).comp
      ((gradientLpEquiv U).symm.toContinuousLinearMap.comp (chartGradient U J)) +
    (innerSL ℝ g).comp (velocityProjection U)

set_option maxHeartbeats 400000 in
private lemma rhsFunctional_apply (U : Set Cartesian) (J : MatrixCoefficient U)
    (F : FrobeniusLp U) (g : Lemma02WeakH1Closed.VelocityLp U) (v : CapVelocity U) :
    rhsFunctional U J F g v =
      ∫ z in U, frobeniusPairing (Lemma03PhysicalGradient.cartesianFrobenius.symm (F z))
          ((operatorGradientProjection U v z).comp (J z)) +
        ⟪g z, velocityProjection U v z⟫_ℝ := by
  let Gv := (gradientLpEquiv U).symm (chartGradient U J v)
  have h0 : rhsFunctional U J F g v = ⟪F, Gv⟫_ℝ + ⟪g, velocityProjection U v⟫_ℝ := rfl
  rw [h0]
  have hEq_ae : (fun z => ⟪F z, Gv z⟫_ℝ) =ᵐ[volume.restrict U]
      fun z => frobeniusPairing (Lemma03PhysicalGradient.cartesianFrobenius.symm (F z))
        ((operatorGradientProjection U v z).comp (J z)) := by
    filter_upwards [gradientLpEquiv_symm_ae (chartGradient U J v), chartGradient_ae U J v] with z hG hC
    change ⟪F z, (gradientLpEquiv U).symm (chartGradient U J v) z⟫_ℝ = _
    rw [hG, hC]
    have hSym := frobeniusInner_eq_pairing
      (Lemma03PhysicalGradient.cartesianFrobenius.symm (F z))
      ((operatorGradientProjection U v z).comp (J z))
    rwa [Lemma03PhysicalGradient.cartesianFrobenius.apply_symm_apply] at hSym
  have h1 : ⟪F, Gv⟫_ℝ =
      ∫ z in U, frobeniusPairing (Lemma03PhysicalGradient.cartesianFrobenius.symm (F z))
        ((operatorGradientProjection U v z).comp (J z)) :=
    (L2.inner_def F Gv).trans (integral_congr_ae hEq_ae)
  have h2 : ⟪g, velocityProjection U v⟫_ℝ =
      ∫ z in U, ⟪g z, velocityProjection U v z⟫_ℝ := L2.inner_def g (velocityProjection U v)
  have hInt1 : Integrable (fun z => frobeniusPairing
      (Lemma03PhysicalGradient.cartesianFrobenius.symm (F z))
      ((operatorGradientProjection U v z).comp (J z))) (volume.restrict U) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (L2.integrable_inner (𝕜 := ℝ) F Gv)).ae_eq hEq_ae)
  have hInt2 : Integrable (fun z => ⟪g z, velocityProjection U v z⟫_ℝ) (volume.restrict U) :=
    L2.integrable_inner (𝕜 := ℝ) g (velocityProjection U v)
  rw [h1, h2, integral_add hInt1 hInt2]

private lemma tendsto_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℕ → F →L[ℝ] G} {L₀ : F →L[ℝ] G} {R : ℕ → E →L[ℝ] F} {R₀ : E →L[ℝ] F}
    (hL : Tendsto L atTop (𝓝 L₀)) (hR : Tendsto R atTop (𝓝 R₀)) :
    Tendsto (fun n => (L n).comp (R n)) atTop (𝓝 (L₀.comp R₀)) := by
  have hT0 := (ContinuousLinearMap.compL ℝ E F G).continuous₂.tendsto (L₀, R₀)
  have hT := hT0.comp (hL.prodMk_nhds hR)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.compL_apply] using hT

private lemma tendsto_rhsFunctional (U : Set Cartesian)
    {J : ℕ → MatrixCoefficient U} {J₀ : MatrixCoefficient U}
    {F : ℕ → FrobeniusLp U} {F₀ : FrobeniusLp U}
    {g : ℕ → Lemma02WeakH1Closed.VelocityLp U} {g₀ : Lemma02WeakH1Closed.VelocityLp U}
    (hJ : Tendsto J atTop (𝓝 J₀)) (hF : Tendsto F atTop (𝓝 F₀))
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => rhsFunctional U (J n) (F n) (g n)) atTop
      (𝓝 (rhsFunctional U J₀ F₀ g₀)) := by
  have h1 : Tendsto (fun n => innerSL ℝ (F n)) atTop (𝓝 (innerSL ℝ F₀)) :=
    (innerSL ℝ).continuous.continuousAt.tendsto.comp hF
  have h2 : Tendsto (fun n => (gradientLpEquiv U).symm.toContinuousLinearMap.comp (chartGradient U (J n)))
      atTop (𝓝 ((gradientLpEquiv U).symm.toContinuousLinearMap.comp (chartGradient U J₀))) :=
    tendsto_clm_comp tendsto_const_nhds ((chartGradient U).continuous.continuousAt.tendsto.comp hJ)
  have h3 : Tendsto (fun n => innerSL ℝ (g n)) atTop (𝓝 (innerSL ℝ g₀)) :=
    (innerSL ℝ).continuous.continuousAt.tendsto.comp hg
  exact (tendsto_clm_comp h1 h2).add (tendsto_clm_comp h3 tendsto_const_nhds)

set_option maxHeartbeats 600000 in
private lemma tendsto_chartMixedSolve (U : Set Cartesian) (η : ℝ)
    {J : ℕ → MatrixCoefficient U} {J₀ : MatrixCoefficient U}
    (w shift : ScalarCoefficient U)
    {F : ℕ → FrobeniusLp U} {F₀ : FrobeniusLp U}
    {g : ℕ → Lemma02WeakH1Closed.VelocityLp U} {g₀ : Lemma02WeakH1Closed.VelocityLp U}
    {d : ℕ → Lemma02ZeroTrace.ScalarLp U} {d₀ : Lemma02ZeroTrace.ScalarLp U}
    {u : CapVelocity U} {p : Lemma02ZeroTrace.ScalarLp U}
    (hJ : Tendsto J atTop (𝓝 J₀))
    (hF : Tendsto F atTop (𝓝 F₀))
    (hg : Tendsto g atTop (𝓝 g₀))
    (hd : Tendsto d atTop (𝓝 d₀))
    (hInv : (chartMixedOperator U η J₀ w shift).IsInvertible)
    (hSol : chartMixedOperator U η J₀ w shift (u, p) = (rhsFunctional U J₀ F₀ g₀, d₀)) :
    let sol : ℕ → CapVelocity U × Lemma02ZeroTrace.ScalarLp U := fun n =>
      (chartMixedOperator U η (J n) w shift).inverse (rhsFunctional U (J n) (F n) (g n), d n)
    (∀ᶠ n in atTop, chartMixedOperator U η (J n) w shift (sol n) =
        (rhsFunctional U (J n) (F n) (g n), d n)) ∧
      Tendsto sol atTop (𝓝 (u, p)) ∧
      Tendsto (fun n => velocityProjection U (sol n).1) atTop (𝓝 (velocityProjection U u)) ∧
      Tendsto (fun n => gradientProjection U (sol n).1) atTop (𝓝 (gradientProjection U u)) ∧
      Tendsto (fun n => operatorGradientProjection U (sol n).1) atTop
        (𝓝 (operatorGradientProjection U u)) ∧
      Tendsto (fun n => (sol n).2) atTop (𝓝 p) := by
  intro sol
  obtain ⟨hInv_ev, hInv_tend⟩ := chartMixedOperator_tendsto_inverse η w shift hJ hInv
  have hRhs_tend : Tendsto (fun n => (rhsFunctional U (J n) (F n) (g n), d n)) atTop
      (𝓝 (rhsFunctional U J₀ F₀ g₀, d₀)) :=
    (tendsto_rhsFunctional U hJ hF hg).prodMk_nhds hd
  have hEv_eq : ∀ᶠ n in atTop, chartMixedOperator U η (J n) w shift (sol n) =
      (rhsFunctional U (J n) (F n) (g n), d n) :=
    hInv_ev.mono fun n hn => hn.self_apply_inverse _
  have hLim_eq : (chartMixedOperator U η J₀ w shift).inverse (rhsFunctional U J₀ F₀ g₀, d₀) =
      (u, p) :=
    hInv.injective ((hInv.self_apply_inverse _).trans hSol.symm)
  have hSol_tend : Tendsto sol atTop (𝓝 (u, p)) := by
    have hApply : Tendsto
        (fun q : (((CapVelocity U →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp U) →L[ℝ]
            CapVelocity U × Lemma02ZeroTrace.ScalarLp U) ×
            ((CapVelocity U →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp U) => q.1 q.2)
        (𝓝 ((chartMixedOperator U η J₀ w shift).inverse, (rhsFunctional U J₀ F₀ g₀, d₀)))
        (𝓝 ((chartMixedOperator U η J₀ w shift).inverse (rhsFunctional U J₀ F₀ g₀, d₀))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ)
        (E := (CapVelocity U →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp U)
        (F := CapVelocity U × Lemma02ZeroTrace.ScalarLp U)).continuous.tendsto _
    have hComp := hApply.comp (hInv_tend.prodMk_nhds hRhs_tend)
    rwa [hLim_eq] at hComp
  have hU_tend : Tendsto (fun n => (sol n).1) atTop (𝓝 u) :=
    continuous_fst.continuousAt.tendsto.comp hSol_tend
  have hP_tend : Tendsto (fun n => (sol n).2) atTop (𝓝 p) :=
    continuous_snd.continuousAt.tendsto.comp hSol_tend
  exact ⟨hEv_eq, hSol_tend,
    (velocityProjection U).continuous.continuousAt.tendsto.comp hU_tend,
    (gradientProjection U).continuous.continuousAt.tendsto.comp hU_tend,
    (operatorGradientProjection U).continuous.continuousAt.tendsto.comp hU_tend,
    hP_tend⟩

private lemma weakDerivative_smul_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {u : Cartesian → F} {G : Cartesian → Cartesian →L[ℝ] F}
    (hWeak : WeakDerivative volume U u G) (hu : MemLp u 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U))
    {χ : Cartesian → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    WeakDerivative volume U (fun z => χ z • u z)
      (fun z => χ z • G z + (fderiv ℝ χ z).smulRight (u z)) := by
  intro e φ hφ hφc hφU
  let ψ : Cartesian → ℝ := fun z => χ z * φ z
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψU : tsupport ψ ⊆ U := tsupport_mul_subset_right.trans hφU
  have hW := hWeak e ψ hψ hψc hψU
  have hφ_mem : MemLp φ 2 (volume.restrict U) := memLp_continuousOn_bounded hU hUb hφ.continuous
  have hDφ_mem : MemLp (fun z => fderiv ℝ φ z e) 2 (volume.restrict U) :=
    memLp_continuousOn_bounded hU hUb ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDχ_mem : MemLp (fun z => fderiv ℝ χ z e) 2 (volume.restrict U) :=
    memLp_continuousOn_bounded hU hUb ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hχ_mem : MemLp χ ⊤ (volume.restrict U) := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    obtain ⟨M₀, hM₀⟩ := hUb.isCompact_closure.bddAbove_image hχ.continuous.norm.continuousOn
    exact MemLp.of_bound hχ.continuous.aestronglyMeasurable (max M₀ 0)
      (ae_restrict_of_forall_mem hU.measurableSet fun z hz =>
        (hM₀ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))
  have hInt1 : Integrable (fun z => fderiv ℝ ψ z e • u z) (volume.restrict U) := by
    have hDψ_mem : MemLp (fun z => fderiv ℝ ψ z e) 2 (volume.restrict U) :=
      memLp_continuousOn_bounded hU hUb ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact memLp_one_iff_integrable.mp (hu.smul hDψ_mem)
  have hInt2 : Integrable (fun z => (fderiv ℝ χ z e * φ z) • u z) (volume.restrict U) := by
    have hProd_mem : MemLp (fun z => fderiv ℝ χ z e * φ z) 2 (volume.restrict U) := by
      have hBdd_Dχ : MemLp (fun z => fderiv ℝ χ z e) ⊤ (volume.restrict U) := by
        have : IsFiniteMeasure (volume.restrict U) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
        obtain ⟨M₀, hM₀⟩ := hUb.isCompact_closure.bddAbove_image
          (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn)
        exact MemLp.of_bound
          (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
          (max M₀ 0) (ae_restrict_of_forall_mem hU.measurableSet fun z hz =>
            (hM₀ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))
      exact hφ_mem.smul hBdd_Dχ
    exact memLp_one_iff_integrable.mp (hu.smul hProd_mem)
  have hIntG1 : Integrable (fun z => ψ z • G z e) (volume.restrict U) := by
    have hGe_mem : MemLp (fun z => G z e) 2 (volume.restrict U) :=
      (ContinuousLinearMap.apply ℝ F e).comp_memLp' hG
    have hψ_mem : MemLp ψ 2 (volume.restrict U) := memLp_continuousOn_bounded hU hUb hψ.continuous
    exact memLp_one_iff_integrable.mp (hGe_mem.smul hψ_mem)
  have hChain (z : Cartesian) :
      fderiv ℝ φ z e • (χ z • u z) =
        fderiv ℝ ψ z e • u z - (fderiv ℝ χ z e * φ z) • u z := by
    have hD : fderiv ℝ ψ z e = fderiv ℝ χ z e * φ z + χ z * fderiv ℝ φ z e := by
      have h1 : fderiv ℝ (fun z => χ z * φ z) z = χ z • fderiv ℝ φ z + φ z • fderiv ℝ χ z :=
        ((hχ.differentiable (by simp) z).hasFDerivAt.mul
          (hφ.differentiable (by simp) z).hasFDerivAt).fderiv
      change fderiv ℝ (fun z => χ z * φ z) z e = _
      rw [h1]
      change χ z * fderiv ℝ φ z e + φ z * fderiv ℝ χ z e = _
      ring
    rw [hD, add_smul, add_sub_cancel_left, smul_smul, mul_comm (fderiv ℝ φ z e) (χ z)]
  have hEqL : (∫ z in U, fderiv ℝ φ z e • (χ z • u z)) =
      (∫ z in U, fderiv ℝ ψ z e • u z) - ∫ z in U, (fderiv ℝ χ z e * φ z) • u z := by
    rw [integral_congr_ae (Eventually.of_forall hChain), integral_sub hInt1 hInt2]
  have hEqR : (∫ z in U, φ z • (χ z • G z + (fderiv ℝ χ z).smulRight (u z)) e) =
      (∫ z in U, ψ z • G z e) + ∫ z in U, (fderiv ℝ χ z e * φ z) • u z := by
    have hF (z : Cartesian) : φ z • (χ z • G z + (fderiv ℝ χ z).smulRight (u z)) e =
        ψ z • G z e + (fderiv ℝ χ z e * φ z) • u z := by
      change φ z • (χ z • G z e + fderiv ℝ χ z e • u z) = _
      rw [smul_add, smul_smul, smul_smul, mul_comm (φ z) (χ z), mul_comm (φ z) (fderiv ℝ χ z e)]
    rw [integral_congr_ae (Eventually.of_forall hF), integral_add hIntG1 hInt2]
  rw [hEqL, hW, hEqR]
  abel

private lemma tendsto_integral_inner_of_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set Cartesian}
    {H w : Cartesian → E} {w_n : ℕ → Cartesian → E}
    (hH : MemLp H 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U))
    (hw_n : ∀ n, MemLp (w_n n) 2 (volume.restrict U))
    (hTend : Tendsto (fun n => eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in U, ⟪H z, w_n n z⟫_ℝ) atTop
      (𝓝 (∫ z in U, ⟪H z, w z⟫_ℝ)) := by
  let HLp : Lp E 2 (volume.restrict U) := hH.toLp H
  let wLp : Lp E 2 (volume.restrict U) := hw.toLp w
  let wnLp : ℕ → Lp E 2 (volume.restrict U) := fun n => (hw_n n).toLp (w_n n)
  have hLpTend : Tendsto wnLp atTop (𝓝 wLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp hTend) (ENNReal.ofReal (ε / 2)) hε')
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hAe : (↑(wnLp n - wLp) : Cartesian → E) =ᵐ[volume.restrict U] fun z => w_n n z - w z := by
      filter_upwards [Lp.coeFn_sub (wnLp n) wLp, (hw_n n).coeFn_toLp, hw.coeFn_toLp] with z hS h1 h2
      rw [hS, Pi.sub_apply, h1, h2]
    rw [eLpNorm_congr_ae hAe]
    have hLt : eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U) < ENNReal.ofReal ε :=
      (hN n hn).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
    exact ENNReal.toReal_lt_of_lt_ofReal hLt
  have hInner : Tendsto (fun n => ⟪HLp, wnLp n⟫_ℝ) atTop (𝓝 ⟪HLp, wLp⟫_ℝ) :=
    (tendsto_const_nhds (x := HLp)).inner hLpTend
  have hEqn (n : ℕ) : ⟪HLp, wnLp n⟫_ℝ = ∫ z in U, ⟪H z, w_n n z⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hH.coeFn_toLp, (hw_n n).coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
  have hEq0 : ⟪HLp, wLp⟫_ℝ = ∫ z in U, ⟪H z, w z⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hH.coeFn_toLp, hw.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
  simpa only [hEqn, hEq0] using hInner

private lemma weakDerivative_shear_c1 {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a)
    {U Ω : Set Cartesian} (hU : IsOpen U) (hΩ_eq : shear a '' U = Ω)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hWeak : WeakDerivative volume Ω u G) (hu : MemLp u 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) :
    WeakDerivative volume U (fun z => u (shear a z))
      (fun z => (G (shear a z)).comp (fderiv ℝ (shear a) z)) := by
  let F := shearHomeoCont ha.continuous
  have hF1 : ContDiff ℝ 1 F := contDiff_shear ha
  have hI1 : ContDiff ℝ 1 F.symm := contDiff_unshear ha
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ F.isOpenMap U hU
  have hPre : F ⁻¹' Ω = U := by
    rw [← hΩ_eq]
    exact F.injective.preimage_image U
  have hW := Lemma02C1ChartWeak.weakDerivative_chart F hF1 hI1 hΩ_open hWeak hu hG
  rwa [hPre] at hW

private lemma frobeniusPairing_smulRight_left (S : Tensor) (ℓ : Cartesian →L[ℝ] ℝ)
    (v : Cartesian) :
    frobeniusPairing S (ℓ.smulRight v) =
      ⟪∑ i : Fin 3, (ℓ (EuclideanSpace.single i 1)) • S (EuclideanSpace.single i 1), v⟫_ℝ := by
  have hFrob : frobeniusPairing S (ℓ.smulRight v) =
      ∑ i : Fin 3, ⟪S (EuclideanSpace.single i 1), (ℓ (EuclideanSpace.single i 1)) • v⟫_ℝ := rfl
  rw [hFrob, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left]

private lemma frobeniusPairing_stress_eq (η q : ℝ) (A B : Tensor) :
    frobeniusPairing (stress η q A) B =
      2 * η * frobeniusPairing (strain A) B - q * divergenceOf B := by
  have hId : frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) B = divergenceOf B := by
    have hFrob : frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) B =
        ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), B (EuclideanSpace.single j 1)⟫_ℝ := rfl
    rw [hFrob]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
  have hEq : stress η q A = (-q) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain A := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [stress, add_apply, smul_apply, ContinuousLinearMap.id_apply, neg_smul]
  rw [hEq, frobeniusPairing_add_left, frobeniusPairing_smul_left, frobeniusPairing_smul_left, hId]
  ring

private lemma memLp_clm_apply_top_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Cartesian} {A : Cartesian → E →L[ℝ] F} {w : Cartesian → E}
    (hA : AEStronglyMeasurable A μ) {M : ℝ} (_hM : 0 ≤ M) (hBnd : ∀ᵐ z ∂μ, ‖A z‖ ≤ M)
    (hw : MemLp w 2 μ) :
    MemLp (fun z => A z (w z)) 2 μ := by
  have hMeas : AEStronglyMeasurable (fun z => A z (w z)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hA.prodMk hw.aestronglyMeasurable)
  refine MemLp.mono' (hw.norm.const_mul M) hMeas ?_
  filter_upwards [hBnd] with z hz
  exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private lemma eLpNorm_tendsto_zero_clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Cartesian} {w : Cartesian → E} {w_n : ℕ → Cartesian → E}
    (_hw : MemLp w 2 (volume.restrict U)) (_hwn : ∀ n, MemLp (w_n n) 2 (volume.restrict U))
    (hTend : Tendsto (fun n => eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U)) atTop (𝓝 0))
    {A : Cartesian → E →L[ℝ] F} (_hA_meas : AEStronglyMeasurable A (volume.restrict U))
    {M : ℝ} (hM_nn : 0 ≤ M) (hA_bnd : ∀ᵐ z ∂volume.restrict U, ‖A z‖ ≤ M) :
    Tendsto (fun n => eLpNorm (fun z => A z (w_n n z) - A z (w z)) 2 (volume.restrict U))
      atTop (𝓝 0) := by
  have hBound (n : ℕ) :
      eLpNorm (fun z => A z (w_n n z) - A z (w z)) 2 (volume.restrict U) ≤
        ENNReal.ofReal M * eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U) := by
    have hSub : (fun z => A z (w_n n z) - A z (w z)) = fun z => A z (w_n n z - w z) := by
      ext z; rw [map_sub]
    rw [hSub]
    have hLe : ∀ᵐ z ∂volume.restrict U,
        ‖A z (w_n n z - w z)‖ ≤ M * ‖w_n n z - w z‖ := by
      filter_upwards [hA_bnd] with z hz
      exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    calc eLpNorm (fun z => A z (w_n n z - w z)) 2 (volume.restrict U)
      _ ≤ eLpNorm (fun z => M * ‖w_n n z - w z‖) 2 (volume.restrict U) :=
          eLpNorm_mono_ae (hLe.mono fun z hz => by
            simpa [Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _))] using hz)
      _ = ENNReal.ofReal M * eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U) := by
          rw [← eLpNorm_norm (fun z => w_n n z - w z)]
          have hSm := eLpNorm_const_smul M (fun z => ‖w_n n z - w z‖) 2 (volume.restrict U)
          simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg hM_nn, Pi.smul_def, smul_eq_mul] using hSm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hBound
  simpa using (ENNReal.Tendsto.const_mul hTend (Or.inr ENNReal.ofReal_ne_top))

set_option maxHeartbeats 400000 in
private lemma memLp_stress_comp {μ : Measure Cartesian} (η : ℝ)
    {p : Cartesian → ℝ} {G : Cartesian → Tensor}
    (hp : MemLp p 2 μ) (hG : MemLp G 2 μ) :
    MemLp (fun z => stress η (p z) (G z)) 2 μ := by
  have hStress_cont : Continuous (fun qA : ℝ × Tensor => stress η qA.1 qA.2) := by
    have hStr : Continuous (fun qA : ℝ × Tensor =>
        (2 * η) • ((1 / 2 : ℝ) • (qA.2 + ContinuousLinearMap.adjoint qA.2))) :=
      ((continuous_snd.add (ContinuousLinearMap.adjoint.continuous.comp continuous_snd)).const_smul
        (1 / 2 : ℝ)).const_smul (2 * η)
    have hPrs : Continuous (fun qA : ℝ × Tensor => -qA.1 • ContinuousLinearMap.id ℝ Cartesian) :=
      continuous_fst.neg.smul continuous_const
    have hSum : Continuous (fun qA : ℝ × Tensor =>
        -qA.1 • ContinuousLinearMap.id ℝ Cartesian +
          (2 * η) • ((1 / 2 : ℝ) • (qA.2 + ContinuousLinearMap.adjoint qA.2))) := by
      have hA := hPrs.add hStr
      exact hA.congr fun _ => rfl
    simpa only [stress, strain] using hSum
  have hMeas : AEStronglyMeasurable (fun z => stress η (p z) (G z)) μ :=
    hStress_cont.comp_aestronglyMeasurable (hp.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  have hMaj : MemLp (fun z => (2 * |η|) * ‖G z‖ + ‖ContinuousLinearMap.id ℝ Cartesian‖ * ‖p z‖) 2 μ :=
    (hG.norm.const_mul (2 * |η|)).add (hp.norm.const_mul ‖ContinuousLinearMap.id ℝ Cartesian‖)
  refine MemLp.mono hMaj hMeas (Eventually.of_forall fun z => ?_)
  have hB : ‖stress η (p z) (G z)‖ ≤ (2 * |η|) * ‖G z‖ + ‖ContinuousLinearMap.id ℝ Cartesian‖ * ‖p z‖ := by
    rw [stress, strain, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      calc |2 * η| * ((1 / 2 : ℝ) * ‖G z + ContinuousLinearMap.adjoint (G z)‖)
        _ ≤ (2 * |η|) * ((1 / 2 : ℝ) * (‖G z‖ + ‖ContinuousLinearMap.adjoint (G z)‖)) := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            gcongr
            exact norm_add_le _ _
        _ = (2 * |η|) * ‖G z‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]; ring
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      rfl
  exact hB.trans (le_abs_self _)

lemma memLp_wallTensorFlat {z₀ : Cartesian} {R_cap : ℝ} (hRcap : 0 < R_cap)
    (b₁ : ContDiffBump (0 : ℝ)) {a_ext : Transverse → ℝ} (ha1 : ContDiff ℝ 1 a_ext)
    {b_g : Transverse → Cartesian}
    (hb_cont : ContinuousOn b_g (closedBall (Lemma05NormalShear.horizontal z₀) R_cap))
    (hHor_le : ∀ z, ‖Lemma05NormalShear.horizontal z - Lemma05NormalShear.horizontal z₀‖ ≤ ‖z - z₀‖) :
    MemLp (wallTensorFlat b₁ a_ext b_g) 2
      (volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})) := by
  let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hU_fin : IsFiniteMeasure (volume.restrict U_core) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_ball.subset inter_subset_left).measure_lt_top⟩
  have hb_z : ContinuousOn (fun z => b_g (Lemma05NormalShear.horizontal z)) (closedBall z₀ R_cap) :=
    hb_cont.comp Lemma05NormalShear.horizontal.continuous.continuousOn fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢; exact (hHor_le z).trans hz
  have hDens_z : Continuous (fun z => normAreaDensity a_ext (Lemma05NormalShear.horizontal z)) :=
    (continuous_const.add (((ha1.continuous_fderiv one_ne_zero).comp
      Lemma05NormalShear.horizontal.continuous).norm.pow 2)).sqrt
  have hSc : Continuous (fun z => - (b₁ (z 2) * normAreaDensity a_ext (Lemma05NormalShear.horizontal z))) :=
    ((b₁.continuous.comp (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous).mul hDens_z).neg
  have hOp : ContinuousOn (fun z => (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight
      (b_g (Lemma05NormalShear.horizontal z))) (closedBall z₀ R_cap) :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)).continuous.comp_continuousOn hb_z
  have hb_top : ContinuousOn (wallTensorFlat b₁ a_ext b_g) (closedBall z₀ R_cap) :=
    ContinuousOn.smul hSc.continuousOn hOp
  obtain ⟨M_w, _, hM_w⟩ := (isCompact_closedBall z₀ R_cap).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hRcap.le⟩ hb_top.norm
  exact MemLp.of_bound
    ((hb_top.mono (inter_subset_left.trans ball_subset_closedBall)).aestronglyMeasurable
      hU_open.measurableSet) ‖wallTensorFlat b₁ a_ext b_g M_w‖
    (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_w (ball_subset_closedBall hz.1))

lemma memLp_wallForceFlat {z₀ : Cartesian} {R_cap : ℝ} (hRcap : 0 < R_cap)
    (b₁ : ContDiffBump (0 : ℝ)) {a_ext : Transverse → ℝ} (ha1 : ContDiff ℝ 1 a_ext)
    {b_g : Transverse → Cartesian}
    (hb_cont : ContinuousOn b_g (closedBall (Lemma05NormalShear.horizontal z₀) R_cap))
    (hHor_le : ∀ z, ‖Lemma05NormalShear.horizontal z - Lemma05NormalShear.horizontal z₀‖ ≤ ‖z - z₀‖) :
    MemLp (wallForceFlat b₁ a_ext b_g) 2
      (volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})) := by
  let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hU_fin : IsFiniteMeasure (volume.restrict U_core) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_ball.subset inter_subset_left).measure_lt_top⟩
  have hb_z : ContinuousOn (fun z => b_g (Lemma05NormalShear.horizontal z)) (closedBall z₀ R_cap) :=
    hb_cont.comp Lemma05NormalShear.horizontal.continuous.continuousOn fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢; exact (hHor_le z).trans hz
  have hDens_z : Continuous (fun z => normAreaDensity a_ext (Lemma05NormalShear.horizontal z)) :=
    (continuous_const.add (((ha1.continuous_fderiv one_ne_zero).comp
      Lemma05NormalShear.horizontal.continuous).norm.pow 2)).sqrt
  have hdb_z : Continuous (fun z : Cartesian => deriv b₁ (z 2)) :=
    ((b₁.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous
  have hWF_cont : ContinuousOn (wallForceFlat b₁ a_ext b_g) (closedBall z₀ R_cap) :=
    ContinuousOn.smul (hdb_z.mul hDens_z).neg.continuousOn hb_z
  obtain ⟨M_w, _, hM_w⟩ := (isCompact_closedBall z₀ R_cap).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hRcap.le⟩ hWF_cont.norm
  exact MemLp.of_bound
    ((hWF_cont.mono (inter_subset_left.trans ball_subset_closedBall)).aestronglyMeasurable
      hU_open.measurableSet) ‖wallForceFlat b₁ a_ext b_g M_w‖
    (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_w (ball_subset_closedBall hz.1))

private lemma memLp_cartesianFrobenius {μ : Measure Cartesian} {A : Cartesian → Tensor}
    (hA : MemLp A 2 μ) :
    MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (A z)) 2 μ :=
  Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap.comp_memLp' hA

private lemma integrable_inner_of_memLp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Cartesian} {u v : Cartesian → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun z => ⟪u z, v z⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with z h1 h2
  rw [h1, h2]

private lemma integrable_frobeniusPairing {μ : Measure Cartesian} {A B : Cartesian → Tensor}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun z => frobeniusPairing (A z) (B z)) μ := by
  have hAf := memLp_cartesianFrobenius hA
  have hBf := memLp_cartesianFrobenius hB
  refine (integrable_inner_of_memLp hAf hBf).congr ?_
  exact Eventually.of_forall fun z => frobeniusInner_eq_pairing _ _

private lemma memLp_add_fun {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z => f z + g z) 2 μ :=
  hf.add hg

private lemma eLpNorm_add_fun_le {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun z => f z + g z) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
  eLpNorm_add_le hf hg (by norm_num)

private lemma memLp_sub_fun {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z => f z - g z) 2 μ :=
  hf.sub hg

private lemma continuousOn_wallGraph_comp {R : ℝ} {k_tr : ℕ} {β Bb : ℝ}
    {a a_ext : Transverse → ℝ} {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {R_cap δ_w : ℝ} (hRcap : 0 < R_cap) (hR_le : R_cap ≤ δ_w)
    (ha_eq : EqOn a_ext a (closedBall (Lemma05NormalShear.horizontal z₀) (2 * δ_w)))
    (hCapBall : shear a_ext '' closedBall z₀ R_cap ⊆ ball 0 R)
    {b : Cartesian → Cartesian}
    (hb_trac : HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k_tr β Bb) :
    ContinuousOn (fun w => b (normGraphPoint a_ext w))
      (closedBall (Lemma05NormalShear.horizontal z₀) R_cap) := by
  let w₀ := Lemma05NormalShear.horizontal z₀
  obtain ⟨Jb, _, _, _, _⟩ := hb_trac
  have hEq_b : EqOn (fun w => b (normGraphPoint a_ext w)) (b ∘ normGraphPoint a) (closedBall w₀ R_cap) := by
    intro w hw
    have hw2 : w ∈ closedBall w₀ (2 * δ_w) := closedBall_subset_closedBall (by linarith) hw
    simp [normGraphPoint, ha_eq hw2]
  refine (Jb.contDiffOn.continuousOn.mono ?_).congr hEq_b
  intro w hw
  have hw2 : w ∈ closedBall w₀ (2 * δ_w) := closedBall_subset_closedBall (by linarith) hw
  have hMem_z : WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] ∈ closedBall z₀ R_cap := by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have hSub_norm : ‖WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] - z₀‖ = ‖w - w₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [w₀, hz₀2]
    rw [hSub_norm]
    exact hw
  have hImg := hCapBall ⟨_, hMem_z, rfl⟩
  have hShear_pt : shear a_ext (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = normGraphPoint a w := by
    have hH : Lemma05NormalShear.horizontal (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = w := by
      ext i; fin_cases i <;> rfl
    ext i; fin_cases i <;> simp [shear, normGraphPoint, axis, hH, ha_eq hw2]
  rw [hShear_pt] at hImg
  refine ⟨?_, hImg⟩
  rw [mem_ball, dist_zero_right]
  have hW_le : ‖w‖ ≤ ‖normGraphPoint a w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [normGraphPoint]; nlinarith [sq_nonneg (a w)]
  exact hW_le.trans_lt (by simpa [mem_ball, dist_zero_right] using hImg)

set_option maxHeartbeats 800000 in
private lemma capCutoffSol_momentum_c1_test {η R : ℝ} {j k_tr : ℕ} (hj : 1 ≤ j)
    {β K Bb : ℝ} {a a_ext : Transverse → ℝ} (ha1 : ContDiff ℝ 1 a_ext)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_cap δ_w : ℝ} (hRcap : 0 < R_cap) (hR_le : R_cap ≤ δ_w)
    (ha_eq : EqOn a_ext a (closedBall (Lemma05NormalShear.horizontal z₀) (2 * δ_w)))
    (hCapBall : shear a_ext '' closedBall z₀ R_cap ⊆ ball 0 R)
    (χ_norm : BoundaryChart {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2} 0 R j β K)
    (hχ_e : χ_norm.e = LinearIsometryEquiv.refl ℝ Cartesian) (hχ_a : χ_norm.a = a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      (ball 0 R) (normWallPairing a R) u G p f Φ d b)
    (hΦ_mem : MemLp Φ 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hf_mem : MemLp f 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hb_trac : HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k_tr β Bb)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < R_cap / 16) (hb₁_in : 0 < b₁.rIn)
    {r_out : ℝ} (hr_out : r_out < 7 * R_cap / 8)
    {φ_flat : Cartesian → Cartesian} (hφ_cd : ContDiff ℝ ∞ φ_flat)
    (hφ_supp : tsupport φ_flat ⊆ closedBall z₀ r_out) :
    let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
    let b_g := fun w => b (normGraphPoint a_ext w)
    (∫ z in U_core, frobeniusPairing
        (stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
          wallTensorFlat b₁ a_ext b_g z)
        ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)))) =
      ∫ z in U_core, ⟪f (shear a_ext z) + wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ := by
  intro U_core b_g
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a_ext '' U_core
  let Q₀ : Set Cartesian := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
  let w₀ : Transverse := Lemma05NormalShear.horizontal z₀
  have hQ₀_dom : Q₀ ∩ ball 0 R = Q₀ := inter_eq_left.mpr fun _ hy => hy.1
  have hHor_le (z : Cartesian) : ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    rw [← map_sub Lemma05NormalShear.horizontal z z₀, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Lemma05NormalShear.horizontal_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one]
    nlinarith [sq_nonneg ((z - z₀) 2)]
  have hΩ_sub : Ω ⊆ Q₀ := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨hCapBall ⟨z, ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    have hw_mem : Lemma05NormalShear.horizontal z ∈ closedBall w₀ (2 * δ_w) := by
      rw [mem_closedBall, dist_eq_norm]
      have hzR : ‖z - z₀‖ < R_cap := by simpa [mem_ball, dist_eq_norm] using hz.1
      linarith [hHor_le z]
    have hEq_a : a_ext (Lemma05NormalShear.horizontal z) = a (Lemma05NormalShear.horizontal z) :=
      ha_eq hw_mem
    have hHor_s : Lemma05Statement.horizontal (shear a_ext z) = Lemma05NormalShear.horizontal z := by
      rw [statement_horizontal_eq]; simp [shear]
    have h2 : (shear a_ext z) 2 = z 2 + a_ext (Lemma05NormalShear.horizontal z) := by
      simp [shear, axis]
    have hz2 : 0 < z.ofLp 2 := hz.2
    rw [hHor_s, ← hEq_a, h2]
    linarith
  have hPre : F ⁻¹' Ω = U_core := F.injective.preimage_image U_core
  have hMP : MeasurePreserving F (volume.restrict U_core) (volume.restrict Ω) := by
    have hEmb := F.toMeasurableEquiv.measurableEmbedding
    have hPre' : shear a_ext ⁻¹' Ω = U_core := hPre
    change MeasurePreserving (shear a_ext) (volume.restrict U_core) (volume.restrict Ω)
    simpa only [hPre'] using (measurePreserving_shear_cont ha1.continuous).restrict_preimage_emb hEmb Ω
  have hRest_le : volume.restrict Ω ≤ volume.restrict Q₀ := Measure.restrict_mono hΩ_sub le_rfl
  have hU_bnd : Bornology.IsBounded U_core := isBounded_ball.subset inter_subset_left
  let φ_phys : Cartesian → Cartesian := fun y => φ_flat (unshear a_ext y)
  have hφ_phys_cd : ContDiff ℝ 1 φ_phys :=
    (hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (contDiff_unshear ha1)
  have hφ_phys_cs : HasCompactSupport φ_phys := by
    refine HasCompactSupport.of_support_subset_isCompact
      (F.symm.isCompact_preimage.mpr (isCompact_closedBall z₀ r_out)) ?_
    intro y hy
    refine hφ_supp (subset_tsupport _ ?_)
    intro h0
    exact hy h0
  have hφ_phys_supp_flat :
      tsupport (fun z => φ_phys (shear a_ext z)) ⊆ ball z₀ (7 * R_cap / 8) := by
    have hEq : (fun z => φ_phys (shear a_ext z)) = φ_flat := by
      ext z; simp [φ_phys]
    rw [hEq]
    exact hφ_supp.trans (closedBall_subset_ball hr_out)
  have hφ_phys_B : tsupport φ_phys ⊆ ball (0 : Cartesian) R := by
    have hSub : Function.support φ_phys ⊆ F '' closedBall z₀ r_out := by
      intro y hy
      refine ⟨unshear a_ext y, hφ_supp (subset_tsupport _ hy), shear_unshear a_ext y⟩
    have hCpt : IsCompact (F '' closedBall z₀ r_out) :=
      (isCompact_closedBall z₀ r_out).image F.continuous
    refine (closure_minimal hSub hCpt.isClosed).trans ?_
    rintro y ⟨z, hz, rfl⟩
    exact hCapBall ⟨z, closedBall_subset_closedBall
      (hr_out.le.trans (by linarith)) hz, rfl⟩
  have hReflSymm : ∀ v : Cartesian, (LinearIsometryEquiv.refl ℝ Cartesian).symm v = v := fun _ => rfl
  have hWall_eq_χ : ∀ b' ψ', χ_norm.wallPairing b' ψ' = normWallPairing a R b' ψ' := by
    intro b' ψ'
    have hGP : χ_norm.graphPoint = normGraphPoint a := by
      ext w i
      simp [BoundaryChart.graphPoint, normGraphPoint, hχ_e, hχ_a, hReflSymm]
    have hAD : χ_norm.areaDensity = normAreaDensity a := by
      ext w
      simp [BoundaryChart.areaDensity, normAreaDensity, hχ_a]
    have hWP : χ_norm.wallPatch = normWallPatch a R := by
      ext w
      simp [BoundaryChart.wallPatch, normWallPatch, hGP]
    simp [BoundaryChart.wallPairing, normWallPairing, hGP, hAD, hWP]
  have hSol' : LocalWeakSolution η (Q₀ ∩ ball 0 R) (ball 0 R) χ_norm.wallPairing u G p f Φ d b := by
    rw [hQ₀_dom]
    refine ⟨hSol.velocity_memLp, hSol.gradient_memLp, hSol.pressure_memLp, hSol.weakGradient,
      hSol.divergence, fun ψ hψ hψc hψT => ?_⟩
    rw [hWall_eq_χ]
    exact hSol.momentum ψ hψ hψc hψT
  have hb_cont_core : ContinuousOn b_g (closedBall w₀ R_cap) :=
    continuousOn_wallGraph_comp hz₀2 hRcap hR_le ha_eq hCapBall hb_trac
  obtain ⟨Jb, Mb, Hb, hBnd_b, _⟩ := hb_trac
  have hWP_eq : χ_norm.wallPatch = normWallPatch a R := by
    ext w
    simp [BoundaryChart.wallPatch, normWallPatch, BoundaryChart.graphPoint, normGraphPoint,
      hχ_e, hχ_a, hReflSymm]
  have hWP_open : IsOpen χ_norm.wallPatch := by
    rw [hWP_eq]
    exact Jb.isOpen
  have hb_meas : AEStronglyMeasurable (b ∘ χ_norm.graphPoint) (volume.restrict χ_norm.wallPatch) := by
    have hGP : b ∘ χ_norm.graphPoint = b ∘ normGraphPoint a := by
      ext w; simp [BoundaryChart.graphPoint, normGraphPoint, hχ_e, hχ_a, hReflSymm]
    rw [hGP, hWP_eq]
    exact Jb.contDiffOn.continuousOn.aestronglyMeasurable Jb.isOpen.measurableSet
  have hb_int : IntegrableOn (fun w => ‖b (χ_norm.graphPoint w)‖ * χ_norm.areaDensity w)
      χ_norm.wallPatch volume := by
    have hWP_sub : χ_norm.wallPatch ⊆ ball (0 : Transverse) R := fun _ hw => hw.1
    obtain ⟨Ma, Ha, hBnd_a, _⟩ := χ_norm.budget
    have hBnd_f : ∀ w ∈ χ_norm.wallPatch, ‖b (χ_norm.graphPoint w)‖ * χ_norm.areaDensity w ≤
        Mb 0 * Real.sqrt (1 + Ma 1 ^ 2) := by
      intro w hw
      have hw_norm : w ∈ normWallPatch a R := by rwa [← hWP_eq]
      have hb_le : ‖b (χ_norm.graphPoint w)‖ ≤ Mb 0 := by
        have h1 := hBnd_b.jet_le 0 (Nat.zero_le k_tr) w (subset_closure hw_norm)
        have hEq : (Jb.jet 0 w Fin.elim0 : Cartesian) = b (normGraphPoint a w) := by
          change Jb.value w = _; exact Jb.value_eq hw_norm
        have hGP : b (χ_norm.graphPoint w) = b (normGraphPoint a w) := by
          simp [BoundaryChart.graphPoint, normGraphPoint, hχ_e, hχ_a, hReflSymm]
        rw [hGP, ← hEq]
        calc ‖Jb.jet 0 w Fin.elim0‖
          _ ≤ ‖Jb.jet 0 w‖ * ∏ i : Fin 0, ‖Fin.elim0 i‖ := (Jb.jet 0 w).le_opNorm Fin.elim0
          _ = ‖Jb.jet 0 w‖ := by simp
          _ ≤ Mb 0 := h1
      have ha_le : χ_norm.areaDensity w ≤ Real.sqrt (1 + Ma 1 ^ 2) := by
        have h1 := hBnd_a.jet_le 1 hj w (subset_closure hw.1)
        have hEq : (χ_norm.jets.jet 1 w) = (continuousMultilinearCurryFin1 ℝ Transverse ℝ).symm
            (fderiv ℝ χ_norm.a w) := by
          rw [χ_norm.jets.agree 1 hj hw.1,
            iteratedFDerivWithin_of_isOpen 1 isOpen_ball hw.1]
          ext v; simp [iteratedFDeriv_one_apply]
        have hNorm_df : ‖fderiv ℝ χ_norm.a w‖ ≤ Ma 1 := by
          have hIso : ‖fderiv ℝ χ_norm.a w‖ = ‖χ_norm.jets.jet 1 w‖ := by
            rw [hEq]
            exact ((continuousMultilinearCurryFin1 ℝ Transverse ℝ).symm.norm_map _).symm
          exact hIso ▸ h1
        rw [BoundaryChart.areaDensity]
        exact Real.sqrt_le_sqrt (by gcongr)
      exact mul_le_mul hb_le ha_le (Real.sqrt_nonneg _) (norm_nonneg _ |>.trans hb_le)
    refine IntegrableOn.of_bound (isBounded_ball.subset hWP_sub).measure_lt_top ?_
      (Mb 0 * Real.sqrt (1 + Ma 1 ^ 2)) ?_
    · have hCont_d : ContinuousOn χ_norm.areaDensity (ball (0 : Transverse) R) := by
        refine (continuousOn_const.add ?_).sqrt
        have hDf : ContinuousOn (fderivWithin ℝ χ_norm.a (ball (0 : Transverse) R)) (ball (0 : Transverse) R) :=
          χ_norm.jets.contDiffOn.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by exact_mod_cast hj)
        exact ((hDf.congr fun w hw => (fderivWithin_of_isOpen isOpen_ball hw).symm).norm.pow 2)
      exact (hb_meas.norm.mul ((hCont_d.mono hWP_sub).aestronglyMeasurable hWP_open.measurableSet))
    · filter_upwards [ae_restrict_mem hWP_open.measurableSet] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by unfold BoundaryChart.areaDensity; positivity))]
      exact hBnd_f w hw
  have hf_int : ∀ K_sub : Set Cartesian, IsCompact K_sub → K_sub ⊆ ball (0 : Cartesian) R →
      IntegrableOn f (Q₀ ∩ ball 0 R ∩ K_sub) volume := by
    intro K_sub _ _
    rw [hQ₀_dom]
    have : IsFiniteMeasure (volume.restrict Q₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_ball.subset fun _ hy => hy.1).measure_lt_top⟩
    exact IntegrableOn.mono_set (hf_mem.integrable (by norm_num)) inter_subset_left
  have hQ₀_open : IsOpen Q₀ := by
    have h1 := isOpen_boundaryChart χ_norm
    rwa [hQ₀_dom] at h1
  have hTest := localWeakSolution_momentum_c1_test hj χ_norm isOpen_ball hSol'
    (by rwa [hQ₀_dom]) hf_int hb_meas hb_int hφ_phys_cd hφ_phys_cs hφ_phys_B
  rw [hQ₀_dom, hWall_eq_χ] at hTest
  have hNotΩ (y : Cartesian) (hyQ : y ∈ Q₀) (hyNotΩ : y ∉ Ω) :
      φ_phys y = 0 ∧ fderiv ℝ φ_phys y = 0 := by
    have hyNotT : y ∉ tsupport φ_phys := by
      intro hyT
      have hSub_img : tsupport φ_phys ⊆ F '' closedBall z₀ r_out := by
        have hSub0 : Function.support φ_phys ⊆ F '' closedBall z₀ r_out := fun x hx =>
          ⟨unshear a_ext x, hφ_supp (subset_tsupport _ hx), shear_unshear a_ext x⟩
        exact closure_minimal hSub0 ((isCompact_closedBall z₀ r_out).image F.continuous).isClosed
      rcases hSub_img hyT with ⟨z, hzC, rfl⟩
      have hzB : z ∈ ball z₀ R_cap :=
        closedBall_subset_ball (hr_out.trans (by linarith)) hzC
      have hzPos : 0 < z 2 := by
        have hw2 : Lemma05NormalShear.horizontal z ∈ closedBall w₀ (2 * δ_w) := by
          rw [mem_closedBall, dist_eq_norm]
          have hzR : ‖z - z₀‖ < R_cap := by simpa [mem_ball, dist_eq_norm] using hzB
          linarith [hHor_le z]
        have hy2 := hyQ.2
        have hF_apply (x : Cartesian) : F x = shear a_ext x := rfl
        have hHor_s : Lemma05Statement.horizontal (F z) = Lemma05NormalShear.horizontal z := by
          rw [hF_apply, statement_horizontal_eq]; simp [shear]
        have hF2 : (F z) 2 = z 2 + a_ext (Lemma05NormalShear.horizontal z) := by
          rw [hF_apply]; simp [shear, axis]
        rw [hHor_s, ← ha_eq hw2, hF2] at hy2
        linarith
      exact hyNotΩ ⟨z, ⟨hzB, hzPos⟩, rfl⟩
    have hEv : φ_phys =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNotT
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hΩ_open : IsOpen Ω := F.isOpenMap U_core hU_open
  have hL_dom : (∫ y in Q₀, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ φ_phys y)) =
      ∫ y in Ω, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ φ_phys y) := by
    rw [← integral_indicator hQ₀_open.measurableSet, ← integral_indicator hΩ_open.measurableSet]
    congr 1; ext y
    by_cases hyΩ : y ∈ Ω
    · simp [indicator_of_mem hyΩ, indicator_of_mem (hΩ_sub hyΩ)]
    · by_cases hyQ : y ∈ Q₀
      · simp [indicator_of_notMem hyΩ, indicator_of_mem hyQ, (hNotΩ y hyQ hyΩ).2, frobeniusPairing]
      · simp [indicator_of_notMem hyΩ, indicator_of_notMem hyQ]
  have hR_dom : (∫ y in Q₀, ⟪f y, φ_phys y⟫_ℝ) = ∫ y in Ω, ⟪f y, φ_phys y⟫_ℝ := by
    rw [← integral_indicator hQ₀_open.measurableSet, ← integral_indicator hΩ_open.measurableSet]
    congr 1; ext y
    by_cases hyΩ : y ∈ Ω
    · simp [indicator_of_mem hyΩ, indicator_of_mem (hΩ_sub hyΩ)]
    · by_cases hyQ : y ∈ Q₀
      · simp [indicator_of_notMem hyΩ, indicator_of_mem hyQ, (hNotΩ y hyQ hyΩ).1]
      · simp [indicator_of_notMem hyΩ, indicator_of_notMem hyQ]
  have hWall_m : normWallPairing a R b φ_phys =
      ∫ w in ball w₀ (7 * R_cap / 8),
        ⟪b_g w, φ_phys (normGraphPoint a_ext w)⟫_ℝ * normAreaDensity a_ext w := by
    dsimp only [normWallPairing]
    rw [← integral_indicator Jb.isOpen.measurableSet, ← integral_indicator measurableSet_ball]
    congr 1; ext w
    by_cases hwB : w ∈ ball w₀ (7 * R_cap / 8)
    · have hw2 : w ∈ closedBall w₀ (2 * δ_w) :=
        closedBall_subset_closedBall (show R_cap ≤ 2 * δ_w by linarith)
          (ball_subset_ball (show 7 * R_cap / 8 ≤ R_cap by linarith) hwB |> ball_subset_closedBall)
      have hInBall2 : w ∈ ball w₀ (2 * δ_w) := by
        rw [mem_ball, dist_eq_norm] at hwB ⊢; linarith
      have hEv_a : a =ᶠ[𝓝 w] a_ext := Filter.Eventually.mono (isOpen_ball.mem_nhds hInBall2) fun w' hw' =>
        (ha_eq (ball_subset_closedBall hw')).symm
      have hDf : fderiv ℝ a w = fderiv ℝ a_ext w := hEv_a.fderiv_eq
      have hMem_z : WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] ∈ ball z₀ R_cap := by
        rw [mem_ball, dist_eq_norm] at hwB ⊢
        have hSub_norm : ‖WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] - z₀‖ = ‖w - w₀‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [w₀, hz₀2]
        rw [hSub_norm]
        linarith
      have hImg := hCapBall ⟨_, ball_subset_closedBall hMem_z, rfl⟩
      have hShear_pt : shear a_ext (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = normGraphPoint a w := by
        have hH : Lemma05NormalShear.horizontal (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = w := by
          ext i; fin_cases i <;> rfl
        ext i; fin_cases i <;> simp [shear, normGraphPoint, axis, hH, ha_eq hw2]
      rw [hShear_pt] at hImg
      have hwWP : w ∈ normWallPatch a R := by
        refine ⟨?_, hImg⟩
        rw [mem_ball, dist_zero_right]
        have hW_le : ‖w‖ ≤ ‖normGraphPoint a w‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
          simp [normGraphPoint]; nlinarith [sq_nonneg (a w)]
        exact hW_le.trans_lt (by simpa [mem_ball, dist_zero_right] using hImg)
      have hGP_eq : normGraphPoint a w = normGraphPoint a_ext w := by
        ext i; fin_cases i <;> simp [normGraphPoint, ha_eq hw2]
      have hAD_eq : normAreaDensity a w = normAreaDensity a_ext w := by
        simp [normAreaDensity, hDf]
      simp [indicator_of_mem hwB, indicator_of_mem hwWP, b_g, hGP_eq, hAD_eq]
    · have hNotT : WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] ∉ tsupport φ_flat := fun ht => by
        have hMem := (hφ_supp.trans (closedBall_subset_ball hr_out)) ht
        rw [mem_ball, dist_eq_norm] at hMem
        have hW_le : ‖w - w₀‖ ≤ ‖WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)] - z₀‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
          simp [w₀, hz₀2]
        exact hwB (by simpa [mem_ball, dist_eq_norm] using hW_le.trans_lt hMem)
      have hφ0 : φ_flat (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = 0 :=
        image_eq_zero_of_notMem_tsupport hNotT
      by_cases hwWP : w ∈ normWallPatch a R
      · have hZero_w : φ_phys (normGraphPoint a w) = 0 := by
          by_cases hwR : w ∈ closedBall w₀ R_cap
          · have hw2 : w ∈ closedBall w₀ (2 * δ_w) :=
              closedBall_subset_closedBall (show R_cap ≤ 2 * δ_w by linarith) hwR
            have hEq : normGraphPoint a w = shear a_ext (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) := by
              have hH : Lemma05NormalShear.horizontal (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) = w := by
                ext i; fin_cases i <;> rfl
              ext i; fin_cases i <;> simp [shear, normGraphPoint, axis, hH, ha_eq hw2]
            rw [hEq]; simp [φ_phys, hφ0]
          · by_contra hne
            have hMemT : normGraphPoint a w ∈ tsupport φ_phys := subset_tsupport _ hne
            have hSub_img : tsupport φ_phys ⊆ F '' closedBall z₀ r_out := by
              have hSub0 : Function.support φ_phys ⊆ F '' closedBall z₀ r_out := fun x hx =>
                ⟨unshear a_ext x, hφ_supp (subset_tsupport _ hx), shear_unshear a_ext x⟩
              exact closure_minimal hSub0 ((isCompact_closedBall z₀ r_out).image F.continuous).isClosed
            rcases hSub_img hMemT with ⟨z, hzC, hzEq⟩
            change shear a_ext z = normGraphPoint a w at hzEq
            have hHor_z : Lemma05NormalShear.horizontal z = w := by
              have h0 : z 0 = w 0 := by
                simpa [shear, normGraphPoint, axis] using congrArg (fun p : Cartesian => p 0) hzEq
              have h1 : z 1 = w 1 := by
                simpa [shear, normGraphPoint, axis] using congrArg (fun p : Cartesian => p 1) hzEq
              ext i; fin_cases i
              · exact h0
              · exact h1
            have hW_mem : w ∈ closedBall w₀ R_cap := by
              rw [← hHor_z, mem_closedBall, dist_eq_norm]
              exact (hHor_le z).trans ((mem_closedBall.mp hzC).trans (hr_out.le.trans (by linarith)))
            exact hwR hW_mem
        simp [indicator_of_notMem hwB, hZero_w]
      · simp [indicator_of_notMem hwB, indicator_of_notMem hwWP]
  have hFTC_m := exists_wallFTCLift_c1 hz₀2 hRcap (by positivity) (by linarith)
    (by positivity : 0 < R_cap / 16) (by linarith) b₁ hb₁_out hb₁_in ha1
    (hb_cont_core.mono (closedBall_subset_closedBall (show 7 * R_cap / 8 ≤ R_cap by linarith)))
    hφ_phys_cd hφ_phys_cs hφ_phys_supp_flat
  have hFderiv_phys (z : Cartesian) :
      fderiv ℝ φ_phys (shear a_ext z) =
        (fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)) := by
    have hD := ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero _).hasFDerivAt.comp (shear a_ext z)
      ((contDiff_unshear ha1).differentiable one_ne_zero _).hasFDerivAt
    change fderiv ℝ (φ_flat ∘ unshear a_ext) (shear a_ext z) = _
    rw [hD.fderiv, unshear_shear]
  rw [hL_dom, hR_dom, hWall_m, ← hFTC_m] at hTest
  rw [← hMP.integral_comp F.toMeasurableEquiv.measurableEmbedding
    (fun y => frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ φ_phys y)),
    ← hMP.integral_comp F.toMeasurableEquiv.measurableEmbedding
    (fun y => ⟪f y, φ_phys y⟫_ℝ)] at hTest
  have hD_mem : MemLp (fun z => (fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)))
      2 (volume.restrict U_core) :=
    memLp_continuousOn_bounded hU_open hU_bnd
      (((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero).clm_comp
        (((contDiff_unshear ha1).continuous_fderiv one_ne_zero).comp (contDiff_shear ha1).continuous))
  have hL_int : Integrable (fun z => frobeniusPairing (stress η (p (shear a_ext z)) (G (shear a_ext z)) +
      Φ (shear a_ext z)) ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z))))
      (volume.restrict U_core) := by
    have hP : MemLp (fun z => p (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hSol.pressure_memLp.mono_measure hRest_le).comp_measurePreserving hMP
    have hG : MemLp (fun z => G (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hSol.gradient_memLp.mono_measure hRest_le).comp_measurePreserving hMP
    have hΦ : MemLp (fun z => Φ (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hΦ_mem.mono_measure hRest_le).comp_measurePreserving hMP
    exact integrable_frobeniusPairing (memLp_add_fun (memLp_stress_comp η hP hG) hΦ) hD_mem
  have hW_int : Integrable (fun z => frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
      ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z))))
      (volume.restrict U_core) :=
    integrable_frobeniusPairing (memLp_wallTensorFlat hRcap b₁ ha1 hb_cont_core hHor_le) hD_mem
  have hWF_int : Integrable (fun z => ⟪wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ)
      (volume.restrict U_core) :=
    integrable_inner_of_memLp (memLp_wallForceFlat hRcap b₁ ha1 hb_cont_core hHor_le)
      (memLp_continuousOn_bounded hU_open hU_bnd hφ_cd.continuous)
  have hf_int_u : Integrable (fun z => ⟪f (shear a_ext z), φ_flat z⟫_ℝ) (volume.restrict U_core) :=
    integrable_inner_of_memLp ((hf_mem.mono_measure hRest_le).comp_measurePreserving hMP)
      (memLp_continuousOn_bounded hU_open hU_bnd hφ_cd.continuous)
  have hF_apply (x : Cartesian) : F x = shear a_ext x := rfl
  have hL_eq : (∫ z in U_core, frobeniusPairing (stress η (p (F z)) (G (F z)) + Φ (F z))
        (fderiv ℝ φ_phys (F z))) =
      ∫ z in U_core, frobeniusPairing (stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z))
        ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z))) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF_apply, hFderiv_phys z]
  have hR_eq : (∫ z in U_core, ⟪f (F z), φ_phys (F z)⟫_ℝ) =
      ∫ z in U_core, ⟪f (shear a_ext z), φ_flat z⟫_ℝ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF_apply, φ_phys, unshear_shear]
  have hFTC_eq : (∫ z in U_core, frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
        (fderiv ℝ φ_phys (shear a_ext z)) + ⟪wallForceFlat b₁ a_ext b_g z, φ_phys (shear a_ext z)⟫_ℝ) =
      (∫ z in U_core, frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
        ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)))) +
        ∫ z in U_core, ⟪wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ := by
    have h1 : (fun z => frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
          (fderiv ℝ φ_phys (shear a_ext z)) + ⟪wallForceFlat b₁ a_ext b_g z, φ_phys (shear a_ext z)⟫_ℝ) =
        fun z => frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
          ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z))) +
          ⟪wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ := by
      ext z; rw [hFderiv_phys z]; simp [φ_phys]
    rw [h1, integral_add hW_int hWF_int]
  rw [hL_eq, hR_eq, hFTC_eq] at hTest
  have hLHS_sub : (∫ z in U_core, frobeniusPairing
        (stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
          wallTensorFlat b₁ a_ext b_g z)
        ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)))) =
      (∫ z in U_core, frobeniusPairing (stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z))
        ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z)))) -
        ∫ z in U_core, frobeniusPairing (wallTensorFlat b₁ a_ext b_g z)
          ((fderiv ℝ φ_flat z).comp (fderiv ℝ (unshear a_ext) (shear a_ext z))) := by
    rw [← integral_sub hL_int hW_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [sub_eq_add_neg, frobeniusPairing_add_left]
    rw [← neg_one_smul ℝ (wallTensorFlat b₁ a_ext b_g z), frobeniusPairing_smul_left]
    ring
  have hRHS_add : (∫ z in U_core, ⟪f (shear a_ext z) + wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ) =
      (∫ z in U_core, ⟪f (shear a_ext z), φ_flat z⟫_ℝ) +
        ∫ z in U_core, ⟪wallForceFlat b₁ a_ext b_g z, φ_flat z⟫_ℝ := by
    rw [← integral_add hf_int_u hWF_int]
    refine integral_congr_ae (Eventually.of_forall fun z => inner_add_left _ _ _)
  linarith [hTest, hLHS_sub, hRHS_add]

set_option maxHeartbeats 800000 in
private lemma capCutoffSol_momentum_approx {η R : ℝ} {j k_tr : ℕ} (hj : 1 ≤ j)
    {β K Bb : ℝ} {a a_ext : Transverse → ℝ} (ha_ext : ContDiff ℝ j a_ext)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_cap δ_w : ℝ} (hRcap : 0 < R_cap) (hR_le : R_cap ≤ δ_w)
    (ha_eq : EqOn a_ext a (closedBall (Lemma05NormalShear.horizontal z₀) (2 * δ_w)))
    (hCapBall : shear a_ext '' closedBall z₀ R_cap ⊆ ball (0 : Cartesian) R)
    (χ_norm : BoundaryChart
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2} 0 R j β K)
    (hχ_e : χ_norm.e = LinearIsometryEquiv.refl ℝ Cartesian) (hχ_a : χ_norm.a = a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      (ball 0 R) (normWallPairing a R) u G p f Φ d b)
    (hΦ_mem : MemLp Φ 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hf_mem : MemLp f 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hb_trac : HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k_tr β Bb)
    (χ_rad χ_outer : ContDiffBump z₀)
    (hχ_rad_out : χ_rad.rOut < χ_outer.rIn) (hχ_outer_out : χ_outer.rOut < 7 * R_cap / 8)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < R_cap / 16) (hb₁_in : 0 < b₁.rIn)
    (v_cap : CapVelocity (ball z₀ R_cap ∩ {z | 0 < z 2})) :
    let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
    let b_g := fun w => b (normGraphPoint a_ext w)
    let D_y_v := fun z => (operatorGradientProjection U_core v_cap z).comp
      (fderiv ℝ (unshear a_ext) (shear a_ext z))
    let f_chi := fun z => - ∑ i : Fin 3,
      ((fderiv ℝ χ_rad z) (fderiv ℝ (unshear a_ext) (shear a_ext z) (EuclideanSpace.single i 1))) •
        ((stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
          wallTensorFlat b₁ a_ext b_g z) (EuclideanSpace.single i 1))
    (∫ z in U_core,
        frobeniusPairing (χ_rad z • (stress η (p (shear a_ext z)) (G (shear a_ext z)) +
          Φ (shear a_ext z) - wallTensorFlat b₁ a_ext b_g z)) (D_y_v z)) =
      ∫ z in U_core, ⟪χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z + f_chi z,
        velocityProjection U_core v_cap z⟫_ℝ := by
  intro U_core b_g D_y_v f_chi
  have ha1 : ContDiff ℝ 1 a_ext := ha_ext.of_le (by exact_mod_cast hj)
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hU_bnd : Bornology.IsBounded U_core := isBounded_ball.subset inter_subset_left
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a_ext '' U_core
  let Q₀ : Set Cartesian := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
  let w₀ : Transverse := Lemma05NormalShear.horizontal z₀
  have hQ₀_dom : Q₀ ∩ ball 0 R = Q₀ := inter_eq_left.mpr fun _ hy => hy.1
  have hHor_le (z : Cartesian) : ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    rw [← map_sub Lemma05NormalShear.horizontal z z₀, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Lemma05NormalShear.horizontal_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one]
    nlinarith [sq_nonneg ((z - z₀) 2)]
  have hΩ_sub : Ω ⊆ Q₀ := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨hCapBall ⟨z, ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    have hw_mem : Lemma05NormalShear.horizontal z ∈ closedBall w₀ (2 * δ_w) := by
      rw [mem_closedBall, dist_eq_norm]
      have hzR : ‖z - z₀‖ < R_cap := by simpa [mem_ball, dist_eq_norm] using hz.1
      linarith [hHor_le z]
    have hEq_a : a_ext (Lemma05NormalShear.horizontal z) = a (Lemma05NormalShear.horizontal z) :=
      ha_eq hw_mem
    have hHor_s : Lemma05Statement.horizontal (shear a_ext z) = Lemma05NormalShear.horizontal z := by
      rw [statement_horizontal_eq]; simp [shear]
    have h2 : (shear a_ext z) 2 = z 2 + a_ext (Lemma05NormalShear.horizontal z) := by
      simp [shear, axis]
    have hz2 : 0 < z.ofLp 2 := hz.2
    rw [hHor_s, ← hEq_a, h2]
    linarith
  have hPre : F ⁻¹' Ω = U_core := F.injective.preimage_image U_core
  have hMP : MeasurePreserving F (volume.restrict U_core) (volume.restrict Ω) := by
    have hEmb := F.toMeasurableEquiv.measurableEmbedding
    have hPre' : shear a_ext ⁻¹' Ω = U_core := hPre
    change MeasurePreserving (shear a_ext) (volume.restrict U_core) (volume.restrict Ω)
    simpa only [hPre'] using (measurePreserving_shear_cont ha1.continuous).restrict_preimage_emb hEmb Ω
  have hRest_le : volume.restrict Ω ≤ volume.restrict Q₀ := Measure.restrict_mono hΩ_sub le_rfl
  let v_flat : Cartesian → Cartesian := velocityProjection U_core v_cap
  let D_flat : Cartesian → Tensor := operatorGradientProjection U_core v_cap
  let v_cut : Cartesian → Cartesian := fun z => χ_rad z • v_flat z
  let D_cut : Cartesian → Tensor := fun z => χ_rad z • D_flat z + (fderiv ℝ χ_rad z).smulRight (v_flat z)
  have hWeak_cut : WeakDerivative volume U_core v_cut D_cut :=
    weakDerivative_smul_cutoff hU_open hU_bnd (Lemma05CapHilbert.weakDerivative v_cap)
      (Lp.memLp _) (Lp.memLp _) χ_rad.contDiff
  have hIsFin : IsFiniteMeasure (volume.restrict U_core) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU_bnd.measure_lt_top⟩
  have hχ_rad_bnd : ∀ z, 0 ≤ χ_rad z ∧ χ_rad z ≤ 1 := fun z => ⟨χ_rad.nonneg, χ_rad.le_one⟩
  have hχ_rad_mem : MemLp χ_rad ⊤ (volume.restrict U_core) :=
    MemLp.of_bound χ_rad.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hχ_rad_bnd z).1]; exact (hχ_rad_bnd z).2)
  have hDχ_cont : Continuous (fderiv ℝ χ_rad) :=
    (χ_rad.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  have hDχ_smul_cont : Continuous (fun z => ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_rad z)) :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous.comp hDχ_cont
  obtain ⟨M_χr, hM_χr⟩ := hU_bnd.isCompact_closure.bddAbove_image hDχ_smul_cont.norm.continuousOn
  have hDχ_bnd : ∀ᵐ z ∂volume.restrict U_core,
      ‖ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_rad z)‖ ≤ max M_χr 0 :=
    ae_restrict_of_forall_mem hU_open.measurableSet fun z hz =>
      (hM_χr ⟨z, subset_closure hz, rfl⟩).trans (le_max_left _ _)
  have mul_χ_rad_memLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Cartesian → E} (hw : MemLp w 2 (volume.restrict U_core)) :
      MemLp (fun z => χ_rad z • w z) 2 (volume.restrict U_core) := by
    refine MemLp.mono hw (χ_rad.continuous.aestronglyMeasurable.smul hw.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (hχ_rad_bnd z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rad_bnd z).2
  have hv_flat_mem : MemLp v_flat 2 (volume.restrict U_core) := Lp.memLp _
  have hD_flat_mem : MemLp D_flat 2 (volume.restrict U_core) := Lp.memLp _
  have hv_cut_mem : MemLp v_cut 2 (volume.restrict U_core) := mul_χ_rad_memLp hv_flat_mem
  have hD_cut_mem : MemLp D_cut 2 (volume.restrict U_core) := by
    refine (mul_χ_rad_memLp hD_flat_mem).add ?_
    exact memLp_clm_apply_top_two hDχ_smul_cont.aestronglyMeasurable (le_max_right M_χr 0)
      hDχ_bnd hv_flat_mem
  have hK_rad_sub : closedBall z₀ χ_rad.rOut ⊆ ball z₀ R_cap :=
    closedBall_subset_ball (hχ_rad_out.trans (χ_outer.rIn_lt_rOut.trans (hχ_outer_out.trans (by linarith))))
  have hχ_rad_zero_ev : ∀ z, z ∉ closedBall z₀ χ_rad.rOut → (χ_rad : Cartesian → ℝ) =ᶠ[𝓝 z] 0 :=
    fun z hzOut => notMem_tsupport_iff_eventuallyEq.mp (by rw [χ_rad.tsupport_eq]; exact hzOut)
  have hv_cut_zero : ∀ z ∈ U_core, z ∉ closedBall z₀ χ_rad.rOut → v_cut z = 0 := by
    intro z _ hzOut
    simp [v_cut, (hχ_rad_zero_ev z hzOut).eq_of_nhds]
  have hD_cut_zero : ∀ z ∈ U_core, z ∉ closedBall z₀ χ_rad.rOut → D_cut z = 0 := by
    intro z _ hzOut
    have hEv := hχ_rad_zero_ev z hzOut
    have hχ0 : χ_rad z = 0 := hEv.eq_of_nhds
    have hDχ0 : fderiv ℝ χ_rad z = 0 := by rw [hEv.fderiv_eq]; simp
    ext v; simp [D_cut, hχ0, hDχ0]
  let s₀ : ℝ := (R_cap - χ_rad.rOut) / 2
  have hs₀ : 0 < s₀ := by
    have : χ_rad.rOut < R_cap :=
      hχ_rad_out.trans (χ_outer.rIn_lt_rOut.trans (hχ_outer_out.trans (by linarith)))
    dsimp [s₀]; linarith
  have hCover : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ closure U_core,
      x + s • axis 2 ∈ U_core ∪ (closedBall z₀ χ_rad.rOut)ᶜ := by
    intro s hs x hx
    by_cases hIn : x + s • axis 2 ∈ closedBall z₀ χ_rad.rOut
    · refine Or.inl ⟨hK_rad_sub hIn, ?_⟩
      have hClosure_nonneg : closure U_core ⊆ {y : Cartesian | 0 ≤ y 2} := by
        refine closure_minimal ?_
          (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
        intro y hy
        exact show 0 ≤ y 2 from le_of_lt hy.2
      have hx2 : 0 ≤ x 2 := hClosure_nonneg hx
      change 0 < (x + s • axis 2) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, axis, PiLp.single_apply,
        smul_eq_mul, ↓reduceIte, mul_one]
      linarith [hs.1]
    · exact Or.inr hIn
  have hApprox : ∀ m : ℕ, ∃ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - v_cut) 2 (volume.restrict U_core) < (1 : ENNReal) / ((m : ENNReal) + 1) ∧
      eLpNorm (fderiv ℝ ψ - D_cut) 2 (volume.restrict U_core) < (1 : ENNReal) / ((m : ENNReal) + 1) := by
    intro m
    have hEps_pos : (0 : ℝ≥0∞) < 1 / ((m : ENNReal) + 1) :=
      ENNReal.div_pos one_ne_zero (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, by simp⟩)
    have hEps_top : (1 : ENNReal) / ((m : ENNReal) + 1) ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)
    exact exists_smooth_approximation volume hU_open hU_bnd isClosed_closedBall hWeak_cut
      hv_cut_mem hD_cut_mem hv_cut_zero hD_cut_zero (axis 2) hs₀ hCover hEps_pos hEps_top
  choose ψ_m hψ_cd hψ_cs hψ_v hψ_D using hApprox
  let φ_flat : ℕ → Cartesian → Cartesian := fun m z => χ_outer z • ψ_m m z
  have hχ_outer_eq_rad : ∀ z ∈ closedBall z₀ χ_rad.rOut, χ_outer z = 1 ∧ fderiv ℝ χ_outer z = 0 := by
    intro z hz
    have hIn : z ∈ ball z₀ χ_outer.rIn := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hχ_rad_out)
    have hEv : (χ_outer : Cartesian → ℝ) =ᶠ[𝓝 z] 1 :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hIn) fun w hw =>
        χ_outer.one_of_mem_closedBall (ball_subset_closedBall hw)
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hφ_flat_cd (m : ℕ) : ContDiff ℝ ∞ (φ_flat m) := χ_outer.contDiff.smul (hψ_cd m)
  have hφ_flat_supp (m : ℕ) : tsupport (φ_flat m) ⊆ closedBall z₀ χ_outer.rOut := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [← χ_outer.tsupport_eq]
    refine subset_tsupport _ ?_
    intro h0
    have hz0 : χ_outer z = 0 := h0
    exact hz (by simp [φ_flat, hz0])
  have hb_cont_core : ContinuousOn b_g (closedBall w₀ R_cap) :=
    continuousOn_wallGraph_comp hz₀2 hRcap hR_le ha_eq hCapBall hb_trac
  have hMom_m (m : ℕ) := capCutoffSol_momentum_c1_test hj ha1 hz₀2 hRcap hR_le ha_eq hCapBall
    χ_norm hχ_e hχ_a hSol hΦ_mem hf_mem hb_trac b₁ hb₁_out hb₁_in hχ_outer_out
    (hφ_flat_cd m) (hφ_flat_supp m)
  -- Now pass m → ∞ using tendsto_integral_inner_of_eLpNorm!
  have hχ_outer_bnd : ∀ z, 0 ≤ χ_outer z ∧ χ_outer z ≤ 1 := fun z => ⟨χ_outer.nonneg, χ_outer.le_one⟩
  have hDχo_cont : Continuous (fderiv ℝ χ_outer) :=
    (χ_outer.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  have hDχo_smul_cont : Continuous (fun z => ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_outer z)) :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous.comp hDχo_cont
  obtain ⟨M_χo_s, hM_χo_s⟩ := hU_bnd.isCompact_closure.bddAbove_image hDχo_smul_cont.norm.continuousOn
  have hDχo_bnd : ∀ᵐ z ∂volume.restrict U_core,
      ‖ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_outer z)‖ ≤ max M_χo_s 0 :=
    ae_restrict_of_forall_mem hU_open.measurableSet fun z hz =>
      (hM_χo_s ⟨z, subset_closure hz, rfl⟩).trans (le_max_left _ _)
  have hφ_sub (m : ℕ) (z : Cartesian) (hz : z ∈ U_core) :
      φ_flat m z - v_cut z = χ_outer z • (ψ_m m z - v_cut z) := by
    by_cases hzR : z ∈ closedBall z₀ χ_rad.rOut
    · rw [(hχ_outer_eq_rad z hzR).1, one_smul]; simp [φ_flat, (hχ_outer_eq_rad z hzR).1]
    · simp [φ_flat, hv_cut_zero z hz hzR]
  have hDφ_sub (m : ℕ) (z : Cartesian) (hz : z ∈ U_core) :
      fderiv ℝ (φ_flat m) z - D_cut z =
        χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z) +
          (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z) := by
    have hDer : fderiv ℝ (φ_flat m) z =
        χ_outer z • fderiv ℝ (ψ_m m) z + (fderiv ℝ χ_outer z).smulRight (ψ_m m z) := by
      have h1 := ((χ_outer.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
        one_ne_zero z).hasFDerivAt.smul
        (((hψ_cd m).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero z).hasFDerivAt
      have hFun : (fun w => χ_outer w • ψ_m m w) = (χ_outer : Cartesian → ℝ) • ψ_m m := rfl
      change fderiv ℝ (fun w => χ_outer w • ψ_m m w) z = _
      rw [hFun, h1.fderiv]
    rw [hDer]
    by_cases hzR : z ∈ closedBall z₀ χ_rad.rOut
    · obtain ⟨h1, h0⟩ := hχ_outer_eq_rad z hzR
      rw [h1, h0, one_smul, one_smul]; simp
    · rw [hv_cut_zero z hz hzR, hD_cut_zero z hz hzR, sub_zero, sub_zero, sub_zero]
  have hOneDiv_tend : Tendsto (fun m : ℕ => (1 : ENNReal) / ((m : ENNReal) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hφ_tend : Tendsto (fun m => eLpNorm (fun z => φ_flat m z - v_cut z) 2 (volume.restrict U_core))
      atTop (𝓝 0) := by
    have hLe (m : ℕ) : eLpNorm (fun z => φ_flat m z - v_cut z) 2 (volume.restrict U_core) ≤
        (1 : ENNReal) / ((m : ENNReal) + 1) := by
      have hAe : (fun z => φ_flat m z - v_cut z) =ᵐ[volume.restrict U_core]
          fun z => χ_outer z • (ψ_m m z - v_cut z) :=
        (ae_restrict_mem hU_open.measurableSet).mono fun z hz => hφ_sub m z hz
      rw [eLpNorm_congr_ae hAe]
      refine (eLpNorm_mono_ae ((ae_restrict_mem hU_open.measurableSet).mono fun z _ => by
        rw [norm_smul, Real.norm_of_nonneg (hχ_outer_bnd z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_outer_bnd z).2)).trans (hψ_v m).le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOneDiv_tend
      (fun _ => zero_le) hLe
  have hDφ_tend : Tendsto (fun m => eLpNorm (fun z => fderiv ℝ (φ_flat m) z - D_cut z) 2
      (volume.restrict U_core)) atTop (𝓝 0) := by
    have hT1 : Tendsto (fun m => eLpNorm (fun z => χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z)) 2
        (volume.restrict U_core)) atTop (𝓝 0) := by
      have hLe (m : ℕ) : eLpNorm (fun z => χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z)) 2
          (volume.restrict U_core) ≤ (1 : ENNReal) / ((m : ENNReal) + 1) :=
        (eLpNorm_mono_ae ((ae_restrict_mem hU_open.measurableSet).mono fun z _ => by
          rw [norm_smul, Real.norm_of_nonneg (hχ_outer_bnd z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ_outer_bnd z).2)).trans (hψ_D m).le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOneDiv_tend
        (fun _ => zero_le) hLe
    have hT2 : Tendsto (fun m => eLpNorm (fun z => (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z)) 2
        (volume.restrict U_core)) atTop (𝓝 0) := by
      have hψ_mem (m : ℕ) : MemLp (ψ_m m) 2 (volume.restrict U_core) :=
        memLp_continuousOn_bounded hU_open hU_bnd (hψ_cd m).continuous
      have hV_tend : Tendsto (fun m => eLpNorm (fun z => ψ_m m z - v_cut z) 2 (volume.restrict U_core))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOneDiv_tend
          (fun _ => zero_le) (fun m => (hψ_v m).le)
      have hRes := eLpNorm_tendsto_zero_clm_apply hv_cut_mem hψ_mem hV_tend
        hDχo_smul_cont.aestronglyMeasurable (le_max_right M_χo_s 0) hDχo_bnd
      refine hRes.congr fun m => eLpNorm_congr_ae (Eventually.of_forall fun z => ?_)
      change ((ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_outer z)) (ψ_m m z) -
          (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_outer z)) (v_cut z)) =
        (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z)
      rw [← map_sub]
      rfl
    have hSum : ∀ m, eLpNorm (fun z => fderiv ℝ (φ_flat m) z - D_cut z) 2 (volume.restrict U_core) ≤
        eLpNorm (fun z => χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z)) 2 (volume.restrict U_core) +
          eLpNorm (fun z => (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z)) 2 (volume.restrict U_core) := by
      intro m
      have hAe : (fun z => fderiv ℝ (φ_flat m) z - D_cut z) =ᵐ[volume.restrict U_core]
          fun z => χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z) +
            (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z) :=
        (ae_restrict_mem hU_open.measurableSet).mono fun z hz => hDφ_sub m z hz
      rw [eLpNorm_congr_ae hAe]
      have hM1 : AEStronglyMeasurable (fun z => χ_outer z • (fderiv ℝ (ψ_m m) z - D_cut z))
          (volume.restrict U_core) :=
        χ_outer.continuous.aestronglyMeasurable.smul
          ((memLp_continuousOn_bounded hU_open hU_bnd
            (((hψ_cd m).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
              one_ne_zero)).aestronglyMeasurable.sub hD_cut_mem.aestronglyMeasurable)
      have hM2 : AEStronglyMeasurable (fun z => (fderiv ℝ χ_outer z).smulRight (ψ_m m z - v_cut z))
          (volume.restrict U_core) :=
        (memLp_clm_apply_top_two hDχo_smul_cont.aestronglyMeasurable (le_max_right M_χo_s 0) hDχo_bnd
          ((memLp_continuousOn_bounded hU_open hU_bnd (hψ_cd m).continuous).sub
            hv_cut_mem)).aestronglyMeasurable
      exact eLpNorm_add_fun_le hM1 hM2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hT1.add hT2) (fun _ => zero_le) hSum
  let J_ext : Cartesian → ChartMatrix := fun z => fderiv ℝ (unshear a_ext) (shear a_ext z)
  have hJ_cont : Continuous J_ext :=
    ((contDiff_unshear ha1).continuous_fderiv one_ne_zero).comp (contDiff_shear ha1).continuous
  let preJ : Cartesian → Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient := fun z =>
    Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (J_ext z))
  have hPreJ_cont : Continuous preJ :=
    (ContinuousLinearMap.compL ℝ Tensor Tensor Lemma01ZeroTraceGraph.FrobeniusGradient
      Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap).continuous.comp
      (((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip).continuous.comp hJ_cont)
  obtain ⟨M_J, hM_J⟩ := hU_bnd.isCompact_closure.bddAbove_image hJ_cont.norm.continuousOn
  let M_pJ : ℝ := ‖(Lemma03PhysicalGradient.cartesianFrobenius : Tensor →L[ℝ]
      Lemma01ZeroTraceGraph.FrobeniusGradient)‖ * max M_J 0
  have hM_pJ_nn : 0 ≤ M_pJ := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (le_max_right _ _)
  have hM_pJ_bnd : ∀ z ∈ closure U_core, ‖preJ z‖ ≤ M_pJ := fun z hz => by
    calc ‖preJ z‖
      _ ≤ ‖(Lemma03PhysicalGradient.cartesianFrobenius : Tensor →L[ℝ]
            Lemma01ZeroTraceGraph.FrobeniusGradient)‖ *
          ‖((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (J_ext z))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(Lemma03PhysicalGradient.cartesianFrobenius : Tensor →L[ℝ]
            Lemma01ZeroTraceGraph.FrobeniusGradient)‖ * (1 * ‖J_ext z‖) := by
          gcongr
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
          rw [one_mul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
          calc ‖A.comp (J_ext z)‖
            _ ≤ ‖A‖ * ‖J_ext z‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖J_ext z‖ * ‖A‖ := mul_comm _ _
      _ ≤ M_pJ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left ((hM_J (mem_image_of_mem _ hz)).trans (le_max_left _ _))
            (ContinuousLinearMap.opNorm_nonneg _)
  have hD_y_tend : Tendsto (fun m => eLpNorm (fun z =>
        preJ z (fderiv ℝ (φ_flat m) z) - preJ z (D_cut z)) 2 (volume.restrict U_core)) atTop (𝓝 0) :=
    eLpNorm_tendsto_zero_clm_apply hD_cut_mem
      (fun m => memLp_continuousOn_bounded hU_open hU_bnd
        (((hφ_flat_cd m).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero))
      hDφ_tend hPreJ_cont.aestronglyMeasurable hM_pJ_nn
      (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_pJ_bnd z (subset_closure hz))
  -- Build MemLp of S_eff and f_eff to pass hMom_m to the limit!
  let S_eff : Cartesian → Tensor := fun z =>
    stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) - wallTensorFlat b₁ a_ext b_g z
  let f_eff : Cartesian → Cartesian := fun z =>
    f (shear a_ext z) + wallForceFlat b₁ a_ext b_g z
  have hS_t_mem : MemLp S_eff 2 (volume.restrict U_core) := by
    have hP : MemLp (fun z => p (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hSol.pressure_memLp.mono_measure hRest_le).comp_measurePreserving hMP
    have hG : MemLp (fun z => G (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hSol.gradient_memLp.mono_measure hRest_le).comp_measurePreserving hMP
    have hΦ : MemLp (fun z => Φ (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hΦ_mem.mono_measure hRest_le).comp_measurePreserving hMP
    have hStr := memLp_stress_comp η hP hG
    have hWT_mem := memLp_wallTensorFlat hRcap b₁ ha1 hb_cont_core hHor_le
    exact memLp_sub_fun (memLp_add_fun hStr hΦ) hWT_mem
  have hS_eff_mem : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (S_eff z))
      2 (volume.restrict U_core) := memLp_cartesianFrobenius hS_t_mem
  have hf_eff_mem : MemLp f_eff 2 (volume.restrict U_core) := by
    have hf_u : MemLp (fun z => f (shear a_ext z)) 2 (volume.restrict U_core) :=
      (hf_mem.mono_measure hRest_le).comp_measurePreserving hMP
    have hWF_mem := memLp_wallForceFlat hRcap b₁ ha1 hb_cont_core hHor_le
    exact memLp_add_fun hf_u hWF_mem
  have hPre_mem : MemLp (fun z => preJ z (D_cut z)) 2 (volume.restrict U_core) :=
    memLp_clm_apply_top_two hPreJ_cont.aestronglyMeasurable hM_pJ_nn
      (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_pJ_bnd z (subset_closure hz)) hD_cut_mem
  have hPren_mem (m : ℕ) : MemLp (fun z => preJ z (fderiv ℝ (φ_flat m) z)) 2 (volume.restrict U_core) :=
    memLp_clm_apply_top_two hPreJ_cont.aestronglyMeasurable hM_pJ_nn
      (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_pJ_bnd z (subset_closure hz))
      (memLp_continuousOn_bounded hU_open hU_bnd
        (((hφ_flat_cd m).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero))
  have hLimL := tendsto_integral_inner_of_eLpNorm hS_eff_mem hPre_mem hPren_mem hD_y_tend
  have hLimR := tendsto_integral_inner_of_eLpNorm hf_eff_mem hv_cut_mem
    (fun m => memLp_continuousOn_bounded hU_open hU_bnd (hφ_flat_cd m).continuous) hφ_tend
  have hEq_lim : (∫ z in U_core, ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z), preJ z (D_cut z)⟫_ℝ) =
      ∫ z in U_core, ⟪f_eff z, v_cut z⟫_ℝ := by
    refine tendsto_nhds_unique hLimL ?_
    refine hLimR.congr fun m => ?_
    have hL' : (∫ z in U_core, ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z),
          preJ z (fderiv ℝ (φ_flat m) z)⟫_ℝ) =
        ∫ z in U_core, frobeniusPairing (S_eff z) ((fderiv ℝ (φ_flat m) z).comp (J_ext z)) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z),
        Lemma03PhysicalGradient.cartesianFrobenius ((fderiv ℝ (φ_flat m) z).comp (J_ext z))⟫_ℝ = _
      exact frobeniusInner_eq_pairing _ _
    rw [hL']
    exact (hMom_m m).symm
  -- Rewrite LHS and RHS of hEq_lim into the conclusion!
  have hIntB : Integrable (fun z => ⟪f_chi z, v_flat z⟫_ℝ) (volume.restrict U_core) := by
    have hf_chi_mem : MemLp f_chi 2 (volume.restrict U_core) := by
      have hLχ_cont : Continuous (fun z => (fderiv ℝ χ_rad z).comp (J_ext z)) :=
        hDχ_cont.clm_comp hJ_cont
      obtain ⟨M_c, hM_c⟩ := hU_bnd.isCompact_closure.bddAbove_image hLχ_cont.norm.continuousOn
      have hf_chi_meas : AEStronglyMeasurable f_chi (volume.restrict U_core) := by
        have hTerm (i : Fin 3) : AEStronglyMeasurable
            (fun z => ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
              (S_eff z (EuclideanSpace.single i (1 : ℝ)))) (volume.restrict U_core) := by
          have hc : Continuous (fun z => (fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) :=
            hLχ_cont.clm_apply continuous_const
          have hs : AEStronglyMeasurable (fun z => S_eff z (EuclideanSpace.single i (1 : ℝ)))
              (volume.restrict U_core) :=
            (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp_aestronglyMeasurable
              hS_t_mem.aestronglyMeasurable
          exact hc.aestronglyMeasurable.smul hs
        have hEq : f_chi = fun z => - ∑ i : Fin 3,
            ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
              (S_eff z (EuclideanSpace.single i (1 : ℝ))) := rfl
        rw [hEq]
        exact (Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hTerm i).neg
      have hMaj : MemLp (fun z => (3 * max M_c 0) * ‖S_eff z‖) 2 (volume.restrict U_core) :=
        hS_t_mem.norm.const_mul (3 * max M_c 0)
      refine MemLp.mono hMaj hf_chi_meas ((ae_restrict_mem hU_open.measurableSet).mono fun z hz => ?_)
      have hB : ‖f_chi z‖ ≤ (3 * max M_c 0) * ‖S_eff z‖ := by
        change ‖- ∑ i : Fin 3, ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
            (S_eff z (EuclideanSpace.single i (1 : ℝ)))‖ ≤ (3 * max M_c 0) * ‖S_eff z‖
        rw [norm_neg]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin 3, ‖((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
              (S_eff z (EuclideanSpace.single i (1 : ℝ)))‖
          _ ≤ ∑ _i : Fin 3, max M_c 0 * ‖S_eff z‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
              rw [norm_smul, Real.norm_eq_abs]
              calc |((fderiv ℝ χ_rad z).comp (J_ext z)) (EuclideanSpace.single i (1 : ℝ))| *
                    ‖S_eff z (EuclideanSpace.single i (1 : ℝ))‖
                _ ≤ (‖(fderiv ℝ χ_rad z).comp (J_ext z)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
                      (‖S_eff z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) :=
                    mul_le_mul (((fderiv ℝ χ_rad z).comp (J_ext z)).le_opNorm _)
                      ((S_eff z).le_opNorm _) (norm_nonneg _) (by positivity)
                _ = ‖(fderiv ℝ χ_rad z).comp (J_ext z)‖ * ‖S_eff z‖ := by rw [hi, mul_one, mul_one]
                _ ≤ max M_c 0 * ‖S_eff z‖ :=
                    mul_le_mul_of_nonneg_right
                      ((hM_c (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))
                      (norm_nonneg _)
          _ = (3 * max M_c 0) * ‖S_eff z‖ := by simp; ring
      exact hB.trans (le_abs_self _)
    exact integrable_inner_of_memLp hf_chi_mem hv_flat_mem
  have hL_split : (∫ z in U_core, ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z), preJ z (D_cut z)⟫_ℝ) =
      (∫ z in U_core, frobeniusPairing (χ_rad z • S_eff z) (D_y_v z)) -
        ∫ z in U_core, ⟪f_chi z, v_flat z⟫_ℝ := by
    have hFrob1 (z : Cartesian) :
        ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z), preJ z (D_cut z)⟫_ℝ =
          frobeniusPairing (χ_rad z • S_eff z) (D_y_v z) - ⟪f_chi z, v_flat z⟫_ℝ := by
      have hF : ⟪Lemma03PhysicalGradient.cartesianFrobenius (S_eff z), preJ z (D_cut z)⟫_ℝ =
          frobeniusPairing (S_eff z) ((D_cut z).comp (J_ext z)) := frobeniusInner_eq_pairing _ _
      have hComp : (D_cut z).comp (J_ext z) =
          χ_rad z • D_y_v z + ((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (v_flat z) := by
        ext w; simp [D_cut, D_y_v, D_flat, J_ext, ContinuousLinearMap.smulRight_apply]
      have hAdd : frobeniusPairing (S_eff z)
            (χ_rad z • D_y_v z + ((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (v_flat z)) =
          frobeniusPairing (S_eff z) (χ_rad z • D_y_v z) +
            frobeniusPairing (S_eff z) (((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (v_flat z)) := by
        unfold frobeniusPairing
        simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
      have hSmul : frobeniusPairing (S_eff z) (χ_rad z • D_y_v z) =
          frobeniusPairing (χ_rad z • S_eff z) (D_y_v z) := by
        unfold frobeniusPairing
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [real_inner_smul_left, real_inner_smul_right]
      have hChi : frobeniusPairing (S_eff z) (((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (v_flat z)) =
          - ⟪f_chi z, v_flat z⟫_ℝ := by
        rw [frobeniusPairing_smulRight_left]
        dsimp only [f_chi, S_eff, b_g]
        rw [inner_neg_left, neg_neg]
        rfl
      rw [hF, hComp, hAdd, hSmul, hChi]; ring
    have hIntA : Integrable (fun z => frobeniusPairing (χ_rad z • S_eff z) (D_y_v z))
        (volume.restrict U_core) := by
      have hSχ : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (χ_rad z • S_eff z))
          2 (volume.restrict U_core) := by
        have hEq : (fun z => Lemma03PhysicalGradient.cartesianFrobenius (χ_rad z • S_eff z)) =
            fun z => χ_rad z • Lemma03PhysicalGradient.cartesianFrobenius (S_eff z) := by
          ext z; rw [map_smul]
        rw [hEq]
        exact mul_χ_rad_memLp hS_eff_mem
      have hD_y_mem : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (D_y_v z))
          2 (volume.restrict U_core) :=
        memLp_clm_apply_top_two hPreJ_cont.aestronglyMeasurable hM_pJ_nn
          (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => hM_pJ_bnd z (subset_closure hz)) hD_flat_mem
      exact (integrable_inner_of_memLp hSχ hD_y_mem).congr
        (Eventually.of_forall fun z => frobeniusInner_eq_pairing _ _)
    rw [integral_congr_ae (Eventually.of_forall hFrob1), integral_sub hIntA hIntB]
  have hR_split : (∫ z in U_core, ⟪f_eff z, v_cut z⟫_ℝ) =
      ∫ z in U_core, ⟪χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z, v_flat z⟫_ℝ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [f_eff, v_cut]
    rw [inner_add_left, inner_add_left, real_inner_smul_right, real_inner_smul_right,
      ← real_inner_smul_left, ← real_inner_smul_left]
  have hRHS_add : (∫ z in U_core, ⟪χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z + f_chi z,
        v_flat z⟫_ℝ) =
      (∫ z in U_core, ⟪χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z, v_flat z⟫_ℝ) +
        ∫ z in U_core, ⟪f_chi z, v_flat z⟫_ℝ := by
    have hInt1 : Integrable (fun z => ⟪χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z, v_flat z⟫_ℝ)
        (volume.restrict U_core) := by
      have hEq (z : Cartesian) : χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z =
          χ_rad z • f_eff z := by simp [f_eff, smul_add]
      simp_rw [hEq]
      exact integrable_inner_of_memLp (mul_χ_rad_memLp hf_eff_mem) hv_flat_mem
    rw [← integral_add hInt1 hIntB]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact inner_add_left _ _ _
  linarith [hEq_lim, hL_split, hR_split, hRHS_add]

end CapMixedApproximation

section SmoothCapRegularity

private lemma canonicalWallPairing_eq_normWallPairing (a : Transverse → ℝ) (R : ℝ) :
    Lemma05SobolevToSmooth.RigidNormalization.canonicalWallPairing a R = normWallPairing a R := by
  funext b ψ
  have hGP : Lemma05SobolevToSmooth.RigidNormalization.canonicalGraphPoint a = normGraphPoint a := rfl
  have hAD : Lemma05SobolevToSmooth.RigidNormalization.canonicalAreaDensity a = normAreaDensity a := rfl
  have hWP : Lemma05SobolevToSmooth.RigidNormalization.canonicalWallPatch a R = normWallPatch a R := rfl
  simp [Lemma05SobolevToSmooth.RigidNormalization.canonicalWallPairing, normWallPairing, hGP, hAD, hWP]

private lemma holderData_of_contDiffOn_convex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (hU_ne : U.Nonempty) (hUb : Bornology.IsBounded U)
    (hConv : Convex ℝ U) (m : ℕ) {g : E → F} (hg1 : ContDiffOn ℝ (m + 1 : ℕ) g (closure U))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ B ≥ 0, HolderData U g m β B := by
  have hClosConv : Convex ℝ (closure U) := hConv.closure
  have hIntClos : (interior (closure U)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hU_ne
    exact ⟨x₀, interior_maximal subset_closure hU hx₀⟩
  have hUnique : UniqueDiffOn ℝ (closure U) := uniqueDiffOn_convex hClosConv hIntClos
  let J1 : ClosedPatchJets U g (m + 1) :=
    { isOpen := hU
      contDiffOn := (hg1.mono subset_closure).of_le (by simp)
      jet := fun q x => iteratedFDerivWithin ℝ q g (closure U) x
      agree := fun q hq x hx =>
        (iteratedFDerivWithin_subset subset_closure hU.uniqueDiffOn hUnique
          (hg1.of_le (by exact_mod_cast hq)) hx).symm
      continuous := fun q hq =>
        hg1.continuousOn_iteratedFDerivWithin (by exact_mod_cast hq) hUnique }
  have hCpt : IsCompact (closure U) := hUb.isCompact_closure
  have hM_ex : ∀ q ≤ m + 1, ∃ M_q ≥ 0, ∀ x ∈ closure U, ‖J1.jet q x‖ ≤ M_q := fun q hq => by
    obtain ⟨M₀, hM₀⟩ := hCpt.bddAbove_image ((J1.continuous q hq).norm)
    refine ⟨max M₀ 0, le_max_right _ _, fun x hx => ?_⟩
    exact (hM₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let M : ℕ → ℝ := fun q => if hq : q ≤ m + 1 then (hM_ex q hq).choose else 0
  have hM_nn : ∀ q, 0 ≤ M q := fun q => by
    dsimp only [M]; split_ifs with hq
    · exact (hM_ex q hq).choose_spec.1
    · exact le_rfl
  have hM_le : ∀ q ≤ m + 1, ∀ x ∈ closure U, ‖J1.jet q x‖ ≤ M q := fun q hq x hx => by
    dsimp only [M]; simp only [hq, ↓reduceDIte]; exact (hM_ex q hq).choose_spec.2 x hx
  have hBound0 : J1.HolderBound 0 M (2 * M (m + 1)) := by
    refine ⟨fun q _ => hM_nn q, mul_nonneg (by norm_num) (hM_nn (m + 1)),
      fun q hq x hx => hM_le q hq x hx, fun x hx y hy _ => ?_⟩
    rw [Real.rpow_zero, mul_one]
    calc ‖J1.jet (m + 1) x - J1.jet (m + 1) y‖
        ≤ ‖J1.jet (m + 1) x‖ + ‖J1.jet (m + 1) y‖ := norm_sub_le _ _
      _ ≤ M (m + 1) + M (m + 1) :=
          add_le_add (hM_le (m + 1) le_rfl x hx) (hM_le (m + 1) le_rfl y hy)
      _ = 2 * M (m + 1) := by ring
  let Jm : ClosedPatchJets U g m := closedPatchJetsOfLe J1 (Nat.le_succ m)
  let H : ℝ := max (2 * M m) (M (m + 1))
  have hH_nn : 0 ≤ H := le_max_of_le_right (hM_nn (m + 1))
  have hBound_m : Jm.HolderBound β M H := by
    refine ⟨fun q _ => hM_nn q, hH_nn,
      fun q hq x hx => hM_le q (hq.trans (Nat.le_succ m)) x hx,
      fun x hx y hy hxy => ?_⟩
    by_cases hd : dist x y ≤ 1
    · have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J1 hBound0 (Nat.lt_succ_self m) hx hy
      have hPow : dist x y ≤ dist x y ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd hβ₁
      calc ‖Jm.jet m x - Jm.jet m y‖
          ≤ M (m + 1) * dist x y := hLip
        _ ≤ M (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (hM_nn (m + 1))
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    · have h1 : (1 : ℝ) ≤ dist x y ^ β := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (le_of_not_ge hd) hβ₀
      calc ‖Jm.jet m x - Jm.jet m y‖
          ≤ ‖Jm.jet m x‖ + ‖Jm.jet m y‖ := norm_sub_le _ _
        _ ≤ M m + M m := add_le_add (hM_le m (Nat.le_succ m) x hx) (hM_le m (Nat.le_succ m) y hy)
        _ = (2 * M m) * 1 := by ring
        _ ≤ (2 * M m) * dist x y ^ β :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (hM_nn m))
        _ ≤ H * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  let B : ℝ := (∑ q ∈ Finset.range (m + 1), M q) + H
  have hB_nn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun q _ => hM_nn q) hH_nn
  exact ⟨B, hB_nn, Jm, M, H, hBound_m, le_rfl⟩

private lemma normalizedCap_contDiffOn_to_holderData {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {r r_mid : ℝ} (_hr : 0 < r) (hrr : r < r_mid) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Cartesian → F}
    (hg : ContDiffOn ℝ (m + 1 : ℕ) g
      (closedBall 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) ≤ y 2})) :
    let Q_r : Set Cartesian :=
      {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2}
    ∃ (g_loc : Cartesian → F) (B : ℝ),
      0 ≤ B ∧ g_loc =ᵐ[volume.restrict Q_r] g ∧ HolderData Q_r g_loc m β B := by
  intro Q_r
  let K_mid : Set Cartesian :=
    closedBall 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) ≤ y 2}
  have hHor_cont : Continuous Lemma05Statement.horizontal := by
    have hHor_eq : Lemma05Statement.horizontal = Lemma05NormalShear.horizontal :=
      funext statement_horizontal_eq
    rw [hHor_eq]
    exact Lemma05NormalShear.horizontal.continuous
  have hQr_open : IsOpen Q_r :=
    isOpen_ball.inter (isOpen_lt (ha.continuous.comp hHor_cont)
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  by_cases hQr_ne : Q_r.Nonempty
  · have hClos_sub : closure Q_r ⊆ K_mid := by
      have hK_closed : IsClosed K_mid := isClosed_closedBall.inter
        (isClosed_le (ha.continuous.comp hHor_cont)
          (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
      refine closure_minimal (fun y hy => ⟨?_, show a (Lemma05Statement.horizontal y) ≤ y 2 from hy.2.le⟩)
        hK_closed
      exact closedBall_subset_closedBall hrr.le (ball_subset_closedBall hy.1)
    have hClos_cpt : IsCompact (closure Q_r) :=
      (isCompact_closedBall 0 r_mid).of_isClosed_subset isClosed_closure
        (hClos_sub.trans inter_subset_left)
    have hLoc : ∀ q ∈ closure Q_r, ∃ (r_q : ℝ) (loc_q : Cartesian → F) (B_q : ℝ),
        0 < r_q ∧ 0 ≤ B_q ∧ loc_q =ᵐ[volume.restrict (Q_r ∩ ball q r_q)] g ∧
        HolderData (Q_r ∩ ball q r_q) loc_q m β B_q := by
      intro q hq
      have hqK := hClos_sub hq
      rcases lt_or_eq_of_le (show a (Lemma05Statement.horizontal q) ≤ q 2 from hqK.2) with hStrict | hEqWall
      · have hQ_mid_open : IsOpen (ball 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) < y 2}) :=
          isOpen_ball.inter (isOpen_lt (ha.continuous.comp hHor_cont)
            (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
        have hqIn : q ∈ ball 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) < y 2} := by
          refine ⟨?_, hStrict⟩
          have hSubR : closure Q_r ⊆ closedBall 0 r :=
            closure_minimal (fun y hy => ball_subset_closedBall hy.1) isClosed_closedBall
          exact closedBall_subset_ball hrr (hSubR hq)
        obtain ⟨ρ, hρ_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hQ_mid_open q hqIn
        have hCl_sub : closure (ball q (ρ / 2)) ⊆ K_mid := by
          rw [closure_ball q (half_pos hρ_pos).ne']
          exact (closedBall_subset_ball (half_lt_self hρ_pos)).trans hBall_sub |>.trans
            fun y hy => ⟨ball_subset_closedBall hy.1, show a (Lemma05Statement.horizontal y) ≤ y 2 from le_of_lt hy.2⟩
        obtain ⟨B_q, hB_q_nn, J_q, M_q, H_q, hBound_q, hSum_q⟩ :=
          holderData_of_contDiffOn_convex isOpen_ball (nonempty_ball.mpr (half_pos hρ_pos))
            isBounded_ball (convex_ball q (ρ / 2)) m (hg.mono hCl_sub) hβ₀.le hβ₁.le
        refine ⟨ρ / 2, g, B_q, half_pos hρ_pos, hB_q_nn, EventuallyEq.rfl, ?_⟩
        exact ⟨J_q.restrict (hQr_open.inter isOpen_ball) inter_subset_right, M_q, H_q,
          hBound_q.restrict (hQr_open.inter isOpen_ball) inter_subset_right, hSum_q⟩
      · have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
        let z_q : Cartesian := unshear a q
        have hz_q2 : z_q 2 = 0 := by
          dsimp only [z_q, unshear]
          simp only [PiLp.sub_apply, PiLp.smul_apply, axis, PiLp.single_apply, smul_eq_mul,
            mul_one, ↓reduceIte]
          rw [statement_horizontal_eq] at hEqWall
          linarith
        have hq_norm_lt : ‖shear a z_q‖ < r_mid := by
          have hS : shear a z_q = q := shear_unshear a q
          rw [hS]
          have hSubR : closure Q_r ⊆ closedBall 0 r :=
            closure_minimal (fun y hy => ball_subset_closedBall hy.1) isClosed_closedBall
          simpa only [mem_ball, dist_zero_right] using closedBall_subset_ball hrr (hSubR hq)
        have hShear_cont : ContinuousAt (shear a) z_q := (contDiff_shear ha1).continuous.continuousAt
        obtain ⟨ρ₁, hρ₁_pos, hShear_ball⟩ :=
          Metric.continuousAt_iff.mp hShear_cont (r_mid - ‖shear a z_q‖) (sub_pos.mpr hq_norm_lt)
        let R₀ : ℝ := ρ₁ / 2
        have hR₀ : 0 < R₀ := half_pos hρ₁_pos
        let χ₀ : ContDiffBump (0 : Cartesian) := ⟨R₀ / 3, 2 * R₀ / 3, by positivity, by linarith⟩
        let g_shift : Cartesian → F := fun w => χ₀ w • g (shear a (z_q + w))
        let U_half : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball 0 R₀
        have hU_half_open : IsOpen U_half := by
          change IsOpen ({w : Cartesian | 0 < w 2} ∩ ball 0 R₀)
          exact (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous).inter
            isOpen_ball
        have hU_half_ne : U_half.Nonempty := by
          refine ⟨(R₀ / 2) • axis 2, ?_, ?_⟩
          · change 0 < ((R₀ / 2) • axis (2 : Fin 3)) 2
            simp [axis, hR₀]
          · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
              show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
            linarith
        have hU_half_conv : Convex ℝ U_half := by
          refine (Convex.inter ?_ (convex_ball 0 R₀))
          intro x hx y hy a₁ a₂ ha₁ ha₂ hsum
          have hx' : 0 < x 2 := hx
          have hy' : 0 < y 2 := hy
          change 0 < (a₁ • x + a₂ • y) 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases lt_or_eq_of_le ha₁ with ha₁_pos | rfl
          · exact add_pos_of_pos_of_nonneg (mul_pos ha₁_pos hx') (mul_nonneg ha₂ hy'.le)
          · have ha₂_one : a₂ = 1 := by linarith
            simpa [ha₂_one] using hy'
        have hMaps_K : MapsTo (fun w => shear a (z_q + w)) (closure U_half) K_mid := by
          intro w hw
          have hClos_sub_half : closure U_half ⊆ closedBall 0 R₀ ∩ {w : Cartesian | 0 ≤ w 2} :=
            closure_minimal (fun x hx => ⟨ball_subset_closedBall hx.2, show 0 ≤ x 2 from le_of_lt hx.1⟩)
              (isClosed_closedBall.inter (isClosed_le continuous_const
                (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous))
          obtain ⟨hwB, hw2⟩ := hClos_sub_half hw
          have hDist_w : dist (z_q + w) z_q < ρ₁ := by
            rw [dist_eq_norm, add_sub_cancel_left]
            have h0 : ‖w‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hwB
            dsimp only [R₀] at h0
            linarith
          have hNorm_s : ‖shear a (z_q + w)‖ < r_mid := by
            have hTri : ‖shear a (z_q + w)‖ ≤ ‖shear a (z_q + w) - shear a z_q‖ + ‖shear a z_q‖ := by
              calc ‖shear a (z_q + w)‖
                _ = ‖(shear a (z_q + w) - shear a z_q) + shear a z_q‖ := by rw [sub_add_cancel]
                _ ≤ ‖shear a (z_q + w) - shear a z_q‖ + ‖shear a z_q‖ := norm_add_le _ _
            have hSub_lt : ‖shear a (z_q + w) - shear a z_q‖ < r_mid - ‖shear a z_q‖ := by
              simpa [dist_eq_norm] using hShear_ball hDist_w
            linarith
          refine ⟨by simpa [mem_closedBall, dist_zero_right] using hNorm_s.le, ?_⟩
          change a (Lemma05Statement.horizontal (shear a (z_q + w))) ≤ (shear a (z_q + w)) 2
          have h2 : (shear a (z_q + w)) 2 =
              (z_q + w) 2 + a (Lemma05NormalShear.horizontal (shear a (z_q + w))) := by
            have hH : Lemma05NormalShear.horizontal (shear a (z_q + w)) =
                Lemma05NormalShear.horizontal (z_q + w) := by
              simp [shear]
            rw [hH]
            simp [shear, axis]
          rw [statement_horizontal_eq, h2]
          have hzw2 : (z_q + w) 2 = w 2 := by
            change z_q 2 + w 2 = w 2
            rw [hz_q2, zero_add]
          have hw2' : 0 ≤ w 2 := hw2
          linarith
        have hg_shift_cd : ContDiffOn ℝ (m + 1 : ℕ) g_shift (closure U_half) := by
          have hMap_cd : ContDiffOn ℝ (m + 1 : ℕ) (fun w => shear a (z_q + w)) (closure U_half) :=
            ((contDiff_shear (ha.of_le (by exact_mod_cast le_top))).comp
              (contDiff_const.add contDiff_id)).contDiffOn
          exact (χ₀.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn.smul (hg.comp hMap_cd hMaps_K)
        obtain ⟨B_half, _, J_half, M_half, H_half, hBound_half, hSum_half⟩ :=
          holderData_of_contDiffOn_convex hU_half_open hU_half_ne
            (isBounded_ball.subset inter_subset_right) hU_half_conv m hg_shift_cd hβ₀.le hβ₁.le
        have hSupp_shift : ∀ w ∈ Lemma05HalfSpaceTraction.halfSpace,
            2 * R₀ / 3 ≤ ‖w‖ → g_shift w = 0 := by
          intro w _ hw
          have hNot : w ∉ Function.support (χ₀ : Cartesian → ℝ) := by
            rw [χ₀.support_eq]
            simpa [mem_ball, dist_zero_right] using not_lt_of_ge hw
          simp [g_shift, Function.notMem_support.mp hNot]
        obtain ⟨C_ext, _, hExt_cd, _, _, hExt_eq, hExt_hold⟩ :=
          Lemma05Hestenes.hestenesPatchExtend_contDiff_holder hR₀ (by positivity : (0 : ℝ) < 2 * R₀ / 3)
            (by linarith : 2 * R₀ / 3 < R₀) hβ₀ hβ₁ J_half
            ⟨M_half, H_half, hBound_half, hSum_half⟩ hSupp_shift
        let G_ext := Lemma05Hestenes.hestenesPatchExtend m J_half
        obtain ⟨JG_ext, MG_ext, HG_ext, hBG_ext, hSG_ext⟩ := hExt_hold (R₀ / 3) (by positivity)
        let φ_q : Cartesian → Cartesian := fun y => unshear a y - z_q
        have hφ_cont : ContinuousAt φ_q q :=
          ((contDiff_unshear ha1).continuous.sub continuous_const).continuousAt
        have hφ_q0 : φ_q q = 0 := by simp [φ_q, z_q]
        obtain ⟨ρ_q, hρ_q_pos, hφ_maps⟩ :=
          Metric.continuousAt_iff.mp hφ_cont (R₀ / 3) (by positivity)
        have hMaps_ball : MapsTo φ_q (ball q ρ_q) (ball 0 (R₀ / 3)) := fun y hy => by
          rw [mem_ball, dist_zero_right]
          calc ‖φ_q y‖ = dist (φ_q y) (φ_q q) := by rw [hφ_q0, dist_zero_right]
            _ < R₀ / 3 := hφ_maps hy
        obtain ⟨Bφ, hBφ_nn, Jφ, Mφ, Hφ, hBφ, hSφ⟩ :=
          holderData_of_contDiff isOpen_ball isBounded_ball (convex_ball q ρ_q)
            ((contDiff_unshear ha).sub contDiff_const) (max 1 m) hβ₀.le hβ₁.le
        obtain ⟨_, _, hComp_all⟩ :=
          @exists_closedPatchJets_comp Cartesian Cartesian _ _ _ _ m β Bφ hβ₀.le hβ₁.le hBφ_nn
        obtain ⟨J_comp, hB_comp⟩ :=
          hComp_all (convex_ball q ρ_q) hMaps_ball Jφ JG_ext
            ⟨Mφ, Hφ, hBφ, hSφ⟩ ⟨MG_ext, HG_ext, hBG_ext, hSG_ext⟩
        let loc_q : Cartesian → F := fun y => G_ext (φ_q y)
        have hEq_g : EqOn loc_q g (Q_r ∩ ball q ρ_q) := by
          intro y ⟨hyQ, hyBall⟩
          have hMemB := hMaps_ball hyBall
          have hHalf : φ_q y ∈ Lemma05HalfSpaceTraction.halfSpace := by
            change 0 < (unshear a y - z_q) 2
            have h1 : (unshear a y) 2 = y 2 - a (Lemma05NormalShear.horizontal y) := by
              simp [unshear, axis]
            rw [PiLp.sub_apply, h1, hz_q2, sub_zero]
            have hy2 : a (Lemma05Statement.horizontal y) < y 2 := hyQ.2
            rw [statement_horizontal_eq] at hy2
            linarith
          have hEq1 : G_ext (φ_q y) = g_shift (φ_q y) := hExt_eq _ hHalf
          have hχ1 : χ₀ (φ_q y) = 1 :=
            χ₀.one_of_mem_closedBall (ball_subset_closedBall hMemB)
          have hS : shear a (z_q + φ_q y) = y := by
            have hAdd : z_q + φ_q y = unshear a y := by dsimp [φ_q]; abel
            rw [hAdd, shear_unshear]
          change G_ext (φ_q y) = g y
          rw [hEq1]
          dsimp [g_shift]
          rw [hχ1, one_smul, hS]
        obtain ⟨Mc, Hc, hBc, hSc⟩ := hB_comp
        let J_res : ClosedPatchJets (Q_r ∩ ball q ρ_q) loc_q m :=
          J_comp.restrict (hQr_open.inter isOpen_ball) inter_subset_right
        let Bc := (∑ i ∈ Finset.range (m + 1), Mc i) + Hc
        have hBc_nn : 0 ≤ Bc := add_nonneg (Finset.sum_nonneg fun i hi =>
          hBc.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hBc.H_nonneg
        have hAe_q : loc_q =ᵐ[volume.restrict (Q_r ∩ ball q ρ_q)] g :=
          ae_restrict_of_forall_mem (hQr_open.inter isOpen_ball).measurableSet hEq_g
        refine ⟨ρ_q, loc_q, Bc, hρ_q_pos, hBc_nn, hAe_q, J_res, Mc, Hc,
          hBc.restrict (hQr_open.inter isOpen_ball) inter_subset_right, le_rfl⟩
    choose r_q loc_q B_q hr_q hB_q_nn hAe_q hHold_q using hLoc
    obtain ⟨s, hs_cov⟩ := hClos_cpt.elim_finite_subcover
      (fun q : closure Q_r => ball q.1 (r_q q.1 q.2 / 2))
      (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_q x hx))⟩)
    obtain ⟨x₀, hx₀⟩ := hQr_ne
    have hs_ne : s.Nonempty := by
      have hx_cov := hs_cov (subset_closure hx₀)
      rcases mem_iUnion₂.mp hx_cov with ⟨q, hqs, _⟩
      exact ⟨q, hqs⟩
    let B_loc : ℝ := s.sup' hs_ne (fun q => B_q q.1 q.2)
    have hB_loc_nn : 0 ≤ B_loc := by
      obtain ⟨q₀, hq₀⟩ := hs_ne
      exact (hB_q_nn q₀.1 q₀.2).trans (Finset.le_sup' (fun q : closure Q_r => B_q q.1 q.2) hq₀)
    have hCov_sub : closure Q_r ⊆ ⋃ q : s, ball q.1.1 (r_q q.1.1 q.1.2 / 2) := by
      intro x hx
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨q, hqs, hxB⟩
      exact mem_iUnion.mpr ⟨⟨q, hqs⟩, hxB⟩
    let J_cov : ∀ q : s, ClosedPatchJets (Q_r ∩ ball q.1.1 (r_q q.1.1 q.1.2)) (loc_q q.1.1 q.1.2) m :=
      fun q => (hHold_q q.1.1 q.1.2).choose
    have hBud_cov : ∀ q : s, HolderBudget (J_cov q) β B_loc := by
      intro q
      obtain ⟨Mq, Hq, hBq, hSq⟩ := (hHold_q q.1.1 q.1.2).choose_spec
      refine ⟨Mq, Hq, hBq, hSq.trans (Finset.le_sup' (fun q' : closure Q_r => B_q q'.1 q'.2) q.2)⟩
    exact glue_open_cover_holder hQr_open ⟨x₀, subset_closure hx₀⟩ hβ₀.le
      (fun q : s => q.1.1) (fun q : s => r_q q.1.1 q.1.2) (fun q => hr_q q.1.1 q.1.2)
      hCov_sub g (fun q : s => loc_q q.1.1 q.1.2) J_cov (fun q => hAe_q q.1.1 q.1.2)
      hB_loc_nn hBud_cov
  · have hEmpty : Q_r = ∅ := Set.not_nonempty_iff_eq_empty.mp hQr_ne
    let J0 : ClosedPatchJets Q_r (fun _ : Cartesian => (0 : F)) m :=
      { isOpen := hQr_open
        contDiffOn := contDiffOn_const
        jet := fun _ _ => 0
        agree := fun _ _ x hx => by simp [hEmpty] at hx
        continuous := fun _ _ => continuousOn_const }
    have hBound0 : J0.HolderBound β (fun _ => 0) 0 :=
      ⟨fun _ _ => le_rfl, le_rfl, fun _ _ x hx => by simp [hEmpty] at hx,
        fun x hx => by simp [hEmpty] at hx⟩
    refine ⟨fun _ => 0, 0, le_rfl, ?_, J0, fun _ => 0, 0, hBound0, by simp⟩
    rw [hEmpty, Measure.restrict_empty]
    simp [EventuallyEq]

theorem smoothCapRegularity_input : SmoothCapRegularityInput := by
  intro η hη R hR a ha u G p f Φ d b hSol hf hΦ hd hb k β hβ₀ hβ₁ r hr hrR
  let r_mid : ℝ := (r + R) / 2
  have hrm_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hrm_R : r_mid < R := by dsimp [r_mid]; linarith
  have hr_rm : r < r_mid := by dsimp [r_mid]; linarith
  have hSol_can : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (Lemma05SobolevToSmooth.RigidNormalization.canonicalWallPairing a R) u G p f Φ d b := by
    rw [canonicalWallPairing_eq_normWallPairing]
    simpa only [statement_horizontal_eq] using hSol
  obtain ⟨u_sm, p_sm, hu_cd, hp_cd, hu_ae, hp_ae⟩ :=
    Lemma05SobolevToSmooth.sobolevToSmooth_normalizedBoundaryFull hη ha hSol_can hf hΦ hd hb
      hrm_pos hrm_R (k + 2)
  have hu_cd' : ContDiffOn ℝ ((k + 1) + 1 : ℕ) u_sm
      (closedBall 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) ≤ y 2}) :=
    (hu_cd.of_le (by norm_cast : ((k + 1 + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞))).mono
      fun y hy => by simpa [statement_horizontal_eq] using hy
  have hp_cd' : ContDiffOn ℝ (k + 1 : ℕ) p_sm
      (closedBall 0 r_mid ∩ {y : Cartesian | a (Lemma05Statement.horizontal y) ≤ y 2}) :=
    (hp_cd.of_le (by exact_mod_cast Nat.le_succ (k + 1))).mono fun y hy => by
      simpa [statement_horizontal_eq] using hy
  obtain ⟨ur, Bu, _, hur_ae, hur_hold⟩ :=
    normalizedCap_contDiffOn_to_holderData ha hr hr_rm hβ₀ hβ₁ (k + 1) hu_cd'
  obtain ⟨pr, Bp, _, hpr_ae, hpr_hold⟩ :=
    normalizedCap_contDiffOn_to_holderData ha hr hr_rm hβ₀ hβ₁ k hp_cd'
  let Q_r : Set Cartesian := {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05Statement.horizontal y) < y 2}
  let Q_mid : Set Cartesian := {y : Cartesian | y ∈ ball 0 r_mid ∧ a (Lemma05NormalShear.horizontal y) < y 2}
  have hSub : Q_r ⊆ Q_mid := fun y hy =>
    ⟨ball_subset_ball hr_rm.le hy.1, by simpa [statement_horizontal_eq] using hy.2⟩
  refine ⟨ur, pr, Bu, Bp, ?_, ?_, hur_hold, hpr_hold⟩
  · exact hur_ae.trans (ae_restrict_of_ae_restrict_of_subset hSub hu_ae)
  · exact hpr_ae.trans (ae_restrict_of_ae_restrict_of_subset hSub hp_ae)

end SmoothCapRegularity

section CapCutoffAndApproximation

private local instance capVelNormedAddCommGroup (Q : Set Cartesian) :
    NormedAddCommGroup ↥(CapVelocity Q) :=
  Submodule.normedAddCommGroup _

private local instance capVelNormedSpace (Q : Set Cartesian) :
    NormedSpace ℝ ↥(CapVelocity Q) :=
  Submodule.normedSpace _

private local instance dualCapNormedAddCommGroup (Q : Set Cartesian) :
    NormedAddCommGroup (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance dualCapNormedSpace (Q : Set Cartesian) :
    NormedSpace ℝ (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def capVelocityOfWeakDerivative (U : Set Cartesian)
    {v : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hv_mem : MemLp v 2 (volume.restrict U)) (hD_mem : MemLp D 2 (volume.restrict U))
    (hW : WeakDerivative volume U v D) : CapVelocity U :=
  let hDf_mem : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius (D z))
      2 (volume.restrict U) := memLp_cartesianFrobenius hD_mem
  ⟨WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _), by
    change WeakDerivative volume U ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).1
      ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).2
    have hV_ae : ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).1 =ᵐ[volume.restrict U] v :=
      hv_mem.coeFn_toLp
    have hD_ae : ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).2 =ᵐ[volume.restrict U] D := by
      refine (gradientLpEquiv_ae (hDf_mem.toLp _)).trans ?_
      filter_upwards [hDf_mem.coeFn_toLp] with z hz
      rw [hz]
      exact Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply _
    intro e φ hφ hφc hφU
    have hL : (∫ z in U, fderiv ℝ φ z e •
        ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).1 z) =
        ∫ z in U, fderiv ℝ φ z e • v z := by
      refine integral_congr_ae ?_
      filter_upwards [hV_ae] with z hz; rw [hz]
    have hR : (∫ z in U, φ z •
        ((capAmbientEquiv U) (WithLp.toLp 2 (hv_mem.toLp v, hDf_mem.toLp _))).2 z e) =
        ∫ z in U, φ z • D z e := by
      refine integral_congr_ae ?_
      filter_upwards [hD_ae] with z hz; rw [hz]
    rw [hL, hR]
    exact hW e φ hφ hφc hφU⟩

private lemma capVelocityOfWeakDerivative_value_ae (U : Set Cartesian)
    {v : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hv_mem : MemLp v 2 (volume.restrict U)) (hD_mem : MemLp D 2 (volume.restrict U))
    (hW : WeakDerivative volume U v D) :
    (velocityProjection U (capVelocityOfWeakDerivative U hv_mem hD_mem hW) : Cartesian → Cartesian) =ᵐ[volume.restrict U] v :=
  hv_mem.coeFn_toLp

private lemma capVelocityOfWeakDerivative_grad_ae (U : Set Cartesian)
    {v : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hv_mem : MemLp v 2 (volume.restrict U)) (hD_mem : MemLp D 2 (volume.restrict U))
    (hW : WeakDerivative volume U v D) :
    (operatorGradientProjection U (capVelocityOfWeakDerivative U hv_mem hD_mem hW) : Cartesian → Tensor) =ᵐ[volume.restrict U] D := by
  let hDf_mem := memLp_cartesianFrobenius hD_mem
  refine (gradientLpEquiv_ae (hDf_mem.toLp _)).trans ?_
  filter_upwards [hDf_mem.coeFn_toLp] with z hz
  change Lemma03PhysicalGradient.cartesianFrobenius.symm (hDf_mem.toLp _ z) = D z
  rw [hz]
  exact Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply _

private lemma weakDerivative_restrict {Ω Q : Set Cartesian} (hΩ : IsOpen Ω) (hQ : IsOpen Q)
    (hΩQ : Ω ⊆ Q) {u : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hW : WeakDerivative volume Q u G) :
    WeakDerivative volume Ω u G := by
  intro e φ hφ hφc hφΩ
  have hφQ : tsupport φ ⊆ Q := hφΩ.trans hΩQ
  have hNot : ∀ x, x ∉ Ω → φ x = 0 ∧ fderiv ℝ φ x = 0 := by
    intro x hx
    have hEv : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun ht => hx (hφΩ ht)
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hL : (∫ x in Ω, fderiv ℝ φ x e • u x) = ∫ x in Q, fderiv ℝ φ x e • u x := by
    rw [← integral_indicator hΩ.measurableSet, ← integral_indicator hQ.measurableSet]
    congr 1; ext x
    by_cases hxΩ : x ∈ Ω
    · simp [indicator_of_mem hxΩ, indicator_of_mem (hΩQ hxΩ)]
    · by_cases hxQ : x ∈ Q
      · simp [indicator_of_notMem hxΩ, indicator_of_mem hxQ, (hNot x hxΩ).2]
      · simp [indicator_of_notMem hxΩ, indicator_of_notMem hxQ]
  have hR : (∫ x in Ω, φ x • G x e) = ∫ x in Q, φ x • G x e := by
    rw [← integral_indicator hΩ.measurableSet, ← integral_indicator hQ.measurableSet]
    congr 1; ext x
    by_cases hxΩ : x ∈ Ω
    · simp [indicator_of_mem hxΩ, indicator_of_mem (hΩQ hxΩ)]
    · by_cases hxQ : x ∈ Q
      · simp [indicator_of_notMem hxΩ, indicator_of_mem hxQ, (hNot x hxΩ).1]
      · simp [indicator_of_notMem hxΩ, indicator_of_notMem hxQ]
  rw [hL, hR]
  exact hW e φ hφ hφc hφQ

private lemma fderiv_shear_comp_unshear {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (z : Cartesian) :
    (fderiv ℝ (shear a) z).comp (fderiv ℝ (unshear a) (shear a z)) = ContinuousLinearMap.id ℝ Cartesian := by
  have hS := ((contDiff_shear ha).differentiable one_ne_zero z).hasFDerivAt
  have hU := ((contDiff_unshear ha).differentiable one_ne_zero (shear a z)).hasFDerivAt
  have hId : (shear a ∘ unshear a) = id := funext (shear_unshear a)
  have hC' : HasFDerivAt (shear a ∘ unshear a)
      ((fderiv ℝ (shear a) z).comp (fderiv ℝ (unshear a) (shear a z))) (shear a z) := by
    simpa only [unshear_shear] using
      (((contDiff_shear ha).differentiable one_ne_zero (unshear a (shear a z))).hasFDerivAt.comp
        (shear a z) hU)
  rw [hId] at hC'
  exact hC'.unique (hasFDerivAt_id (shear a z))

private def divergenceCLM : Tensor →L[ℝ] ℝ where
  toFun := divergenceOf
  map_add' A B := by
    change ∑ j : Fin 3, ((A + B) (EuclideanSpace.single j (1 : ℝ))).ofLp j =
      (∑ j : Fin 3, (A (EuclideanSpace.single j (1 : ℝ))).ofLp j) +
      (∑ j : Fin 3, (B (EuclideanSpace.single j (1 : ℝ))).ofLp j)
    simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' r A := by
    change ∑ j : Fin 3, ((r • A) (EuclideanSpace.single j (1 : ℝ))).ofLp j =
      r * (∑ j : Fin 3, (A (EuclideanSpace.single j (1 : ℝ))).ofLp j)
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  cont := continuous_finsetSum Finset.univ fun j _ =>
    (EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j (1 : ℝ))).continuous)

private lemma divergenceOf_memLp {μ : Measure Cartesian} {A : Cartesian → Tensor}
    (hA : MemLp A 2 μ) : MemLp (fun z => divergenceOf (A z)) 2 μ :=
  MemLp.ae_eq (Eventually.of_forall fun _ => rfl) (divergenceCLM.comp_memLp' hA)

private lemma capCutoffSol_momentum_algebra (η χ_r q : ℝ) (G_s E_u D_u_J Φ_s WT_s F_ten D_v : Tensor)
    (hDu : D_u_J = χ_r • G_s + E_u)
    (hF : F_ten = (2 * η) • strain E_u - χ_r • Φ_s + χ_r • WT_s) :
    2 * η * frobeniusPairing (strain D_u_J) D_v - (χ_r * q) * divergenceOf D_v =
      frobeniusPairing (χ_r • (stress η q G_s + Φ_s - WT_s)) D_v +
        frobeniusPairing F_ten D_v := by
  have hStr_sum : strain D_u_J = χ_r • strain G_s + strain E_u := by
    rw [hDu]
    apply ContinuousLinearMap.ext
    intro x
    have hAdjSmul : ContinuousLinearMap.adjoint (χ_r • G_s) = χ_r • ContinuousLinearMap.adjoint G_s := by
      rw [map_smulₛₗ, starRingEnd_apply, star_trivial]
    have hAdjAdd : ContinuousLinearMap.adjoint (χ_r • G_s + E_u) =
        ContinuousLinearMap.adjoint (χ_r • G_s) + ContinuousLinearMap.adjoint E_u :=
      map_add ContinuousLinearMap.adjoint _ _
    change ((1 / 2 : ℝ) • ((χ_r • G_s + E_u) + ContinuousLinearMap.adjoint (χ_r • G_s + E_u))) x =
      (χ_r • ((1 / 2 : ℝ) • (G_s + ContinuousLinearMap.adjoint G_s)) +
        (1 / 2 : ℝ) • (E_u + ContinuousLinearMap.adjoint E_u)) x
    rw [hAdjAdd, hAdjSmul]
    simp only [add_apply, smul_apply]
    module
  have hF_lin1 : frobeniusPairing (χ_r • strain G_s + strain E_u) D_v =
      χ_r * frobeniusPairing (strain G_s) D_v + frobeniusPairing (strain E_u) D_v := by
    simp only [← frobeniusInner_eq_pairing, map_add, map_smul, inner_add_left, real_inner_smul_left]
  have hF_lin2 : frobeniusPairing (χ_r • stress η q G_s + (2 * η) • strain E_u) D_v =
      χ_r * frobeniusPairing (stress η q G_s) D_v + (2 * η) * frobeniusPairing (strain E_u) D_v := by
    simp only [← frobeniusInner_eq_pairing, map_add, map_smul, inner_add_left, real_inner_smul_left]
  have hLHS : 2 * η * frobeniusPairing (strain D_u_J) D_v - (χ_r * q) * divergenceOf D_v =
      frobeniusPairing (χ_r • stress η q G_s + (2 * η) • strain E_u) D_v := by
    rw [hStr_sum, hF_lin1, hF_lin2, frobeniusPairing_stress_eq]
    ring
  have hTen : χ_r • (stress η q G_s + Φ_s - WT_s) + F_ten =
      χ_r • stress η q G_s + (2 * η) • strain E_u := by
    rw [hF]
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, sub_apply, smul_apply]
    module
  rw [hLHS, ← frobeniusInner_eq_pairing, ← frobeniusInner_eq_pairing, ← frobeniusInner_eq_pairing,
    ← inner_add_left, ← map_add, hTen]

private lemma capCutoffSol_momentum_lhs {U : Set Cartesian} (η : ℝ)
    (J_a : MatrixCoefficient U) (w_1 shift_rho : ScalarCoefficient U)
    (u_cut_cap v_cap : CapVelocity U) (p_cut_cap : Lemma02ZeroTrace.ScalarLp U)
    {J_ext : Cartesian → Tensor} {D_u_flat : Cartesian → Tensor}
    {u_flat : Cartesian → Cartesian} {χ_rad p_flat ρ_flat : Cartesian → ℝ}
    (hJ_ae : (J_a : Cartesian → Tensor) =ᵐ[volume.restrict U] J_ext)
    (hw_ae : (w_1 : Cartesian → ℝ) =ᵐ[volume.restrict U] fun _ => 1)
    (hρ_ae : (shift_rho : Cartesian → ℝ) =ᵐ[volume.restrict U] ρ_flat)
    (hu_ae : (velocityProjection U u_cut_cap : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      fun z => χ_rad z • u_flat z)
    (hDu_ae : (operatorGradientProjection U u_cut_cap : Cartesian → Tensor) =ᵐ[volume.restrict U] D_u_flat)
    (hp_ae : (p_cut_cap : Cartesian → ℝ) =ᵐ[volume.restrict U] fun z => χ_rad z * p_flat z)
    (hDisj : ∀ᵐ z ∂volume.restrict U, χ_rad z ≠ 0 → ρ_flat z = 0) :
    (chartMixedOperator U η J_a w_1 shift_rho (u_cut_cap, p_cut_cap)).1 v_cap =
      (∫ z in U, 2 * η * frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
          ((operatorGradientProjection U v_cap z).comp (J_ext z))) -
        ∫ z in U, (χ_rad z * p_flat z) *
          divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
  have hShift_zero : (∫ x in U, (shift_rho x) *
      ⟪velocityProjection U u_cut_cap x, velocityProjection U v_cap x⟫_ℝ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hρ_ae, hu_ae, hDisj] with z hzρ hzu hzD
    rw [hzρ, hzu]
    by_cases hχz : χ_rad z = 0
    · simp [hχz]
    · simp [hzD hχz]
  have hVis_eq : (∫ x in U, w_1 x *
      ⟪Lemma03PhysicalGradient.cartesianFrobenius
          (strain ((operatorGradientProjection U u_cut_cap x).comp (J_a x))),
        Lemma03PhysicalGradient.cartesianFrobenius
          (strain ((operatorGradientProjection U v_cap x).comp (J_a x)))⟫_ℝ) =
      ∫ z in U, frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
        ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
    refine integral_congr_ae ?_
    filter_upwards [hw_ae, hDu_ae, hJ_ae] with z hzw hDu hJa
    have hD : (operatorGradientProjection U u_cut_cap z).comp (J_a z) = (D_u_flat z).comp (J_ext z) :=
      congrArg₂ ContinuousLinearMap.comp hDu hJa
    have hV : (operatorGradientProjection U v_cap z).comp (J_a z) =
        (operatorGradientProjection U v_cap z).comp (J_ext z) :=
      congrArg (fun M : Tensor => (operatorGradientProjection U v_cap z).comp M) hJa
    have hS : ⟪Lemma03PhysicalGradient.cartesianFrobenius
          (strain ((operatorGradientProjection U u_cut_cap z).comp (J_a z))),
        Lemma03PhysicalGradient.cartesianFrobenius
          (strain ((operatorGradientProjection U v_cap z).comp (J_a z)))⟫_ℝ =
        frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
          ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
      rw [hD, hV, frobeniusInner_eq_pairing, strain_pairing_strain]
    exact (congrArg₂ (· * ·) hzw hS).trans (one_mul _)
  have hP_eq : (∫ x in U, p_cut_cap x *
      (w_1 x * divergenceOf ((operatorGradientProjection U v_cap x).comp (J_a x)))) =
      ∫ z in U, (χ_rad z * p_flat z) * divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
    refine integral_congr_ae ?_
    filter_upwards [hp_ae, hw_ae, hJ_ae] with z hzp hzw hJa
    have hR : w_1 z * divergenceOf ((operatorGradientProjection U v_cap z).comp (J_a z)) =
        divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z)) :=
      (congrArg₂ (· * ·) hzw (congrArg (fun M : Tensor =>
        divergenceOf ((operatorGradientProjection U v_cap z).comp M)) hJa)).trans (one_mul _)
    exact congrArg₂ (· * ·) hzp hR
  have hForm : chartForm U η J_a w_1 shift_rho u_cut_cap v_cap =
      ∫ z in U, 2 * η * frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
        ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
    rw [chartForm_eq_integrals, hShift_zero, add_zero, hVis_eq, ← integral_const_mul]
  exact (chartMixedOperator_momentum U η J_a w_1 shift_rho u_cut_cap v_cap p_cut_cap).trans
    (congrArg₂ (fun a b : ℝ => a - b) hForm hP_eq)

private lemma capCutoffSol_momentum_rhs {U : Set Cartesian}
    (J_a : MatrixCoefficient U) (v_cap : CapVelocity U)
    (F_a : FrobeniusLp U) (g_a : Lemma02WeakH1Closed.VelocityLp U)
    {J_ext F_a_ten : Cartesian → Tensor} {g_a_fun : Cartesian → Cartesian}
    (hJ_ae : (J_a : Cartesian → Tensor) =ᵐ[volume.restrict U] J_ext)
    (hF_ae : (F_a : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (F_a_ten z))
    (hg_ae : (g_a : Cartesian → Cartesian) =ᵐ[volume.restrict U] g_a_fun)
    (hJ_mem : MemLp (fun z => (operatorGradientProjection U v_cap z).comp (J_ext z)) 2 (volume.restrict U))
    (hF_ten_mem : MemLp F_a_ten 2 (volume.restrict U)) :
    rhsFunctional U J_a F_a g_a v_cap =
      (∫ z in U, frobeniusPairing (F_a_ten z)
          ((operatorGradientProjection U v_cap z).comp (J_ext z))) +
        ∫ z in U, ⟪g_a_fun z, velocityProjection U v_cap z⟫_ℝ := by
  have hFrob_Fa : (∫ z in U, frobeniusPairing
      (Lemma03PhysicalGradient.cartesianFrobenius.symm (F_a z))
      ((operatorGradientProjection U v_cap z).comp (J_a z))) =
      ∫ z in U, frobeniusPairing (F_a_ten z) ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
    refine integral_congr_ae ?_
    filter_upwards [hF_ae, hJ_ae] with z hzF hJa
    have hFz : F_a z = Lemma03PhysicalGradient.cartesianFrobenius (F_a_ten z) := hzF
    have hJaz : J_a z = J_ext z := hJa
    rw [hFz, Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply, hJaz]
  have hG_eq : (∫ z in U, ⟪g_a z, velocityProjection U v_cap z⟫_ℝ) =
      ∫ z in U, ⟪g_a_fun z, velocityProjection U v_cap z⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with z hzg
    have hgz : g_a z = g_a_fun z := hzg
    rw [hgz]
  have hFa_l2 : MemLp (fun z => Lemma03PhysicalGradient.cartesianFrobenius.symm (F_a z))
      2 (volume.restrict U) :=
    MemLp.ae_eq (hF_ae.symm.mono fun z hz => by
      dsimp only
      have hFz : F_a z = Lemma03PhysicalGradient.cartesianFrobenius (F_a_ten z) := hz.symm
      rw [hFz, Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply]) hF_ten_mem
  have hJa_l2 : MemLp (fun z => (operatorGradientProjection U v_cap z).comp (J_a z))
      2 (volume.restrict U) :=
    MemLp.ae_eq (hJ_ae.symm.mono fun z hz => by
      dsimp only
      have hJaz : J_a z = J_ext z := hz.symm
      rw [hJaz]) hJ_mem
  have hIntA : Integrable (fun z => frobeniusPairing
      (Lemma03PhysicalGradient.cartesianFrobenius.symm (F_a z))
      ((operatorGradientProjection U v_cap z).comp (J_a z))) (volume.restrict U) :=
    integrable_frobeniusPairing hFa_l2 hJa_l2
  have hIntB : Integrable (fun z => ⟪g_a z, velocityProjection U v_cap z⟫_ℝ) (volume.restrict U) :=
    integrable_inner_of_memLp (Lp.memLp g_a) (Lp.memLp (velocityProjection U v_cap))
  exact (rhsFunctional_apply U J_a F_a g_a v_cap).trans
    ((integral_add hIntA hIntB).trans (congrArg₂ (· + ·) hFrob_Fa hG_eq))

private lemma capCutoffSol_momentum_step {U : Set Cartesian} (η : ℝ)
    (J_a : MatrixCoefficient U) (w_1 shift_rho : ScalarCoefficient U)
    (u_cut_cap v_cap : CapVelocity U) (p_cut_cap : Lemma02ZeroTrace.ScalarLp U)
    (F_a : FrobeniusLp U) (g_a : Lemma02WeakH1Closed.VelocityLp U)
    {J_ext : Cartesian → Tensor} {D_u_flat F_a_ten S_eff : Cartesian → Tensor}
    {u_flat g_a_fun : Cartesian → Cartesian} {χ_rad p_flat ρ_flat : Cartesian → ℝ}
    (hJ_ae : (J_a : Cartesian → Tensor) =ᵐ[volume.restrict U] J_ext)
    (hw_ae : (w_1 : Cartesian → ℝ) =ᵐ[volume.restrict U] fun _ => 1)
    (hρ_ae : (shift_rho : Cartesian → ℝ) =ᵐ[volume.restrict U] ρ_flat)
    (hu_ae : (velocityProjection U u_cut_cap : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      fun z => χ_rad z • u_flat z)
    (hDu_ae : (operatorGradientProjection U u_cut_cap : Cartesian → Tensor) =ᵐ[volume.restrict U] D_u_flat)
    (hp_ae : (p_cut_cap : Cartesian → ℝ) =ᵐ[volume.restrict U] fun z => χ_rad z * p_flat z)
    (hF_ae : (F_a : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (F_a_ten z))
    (hg_ae : (g_a : Cartesian → Cartesian) =ᵐ[volume.restrict U] g_a_fun)
    (hDisj : ∀ᵐ z ∂volume.restrict U, χ_rad z ≠ 0 → ρ_flat z = 0)
    (hJ_mem : MemLp (fun z => (operatorGradientProjection U v_cap z).comp (J_ext z)) 2 (volume.restrict U))
    (hStrain_Du_mem : MemLp (fun z => strain ((D_u_flat z).comp (J_ext z))) 2 (volume.restrict U))
    (hp_cut_mem : MemLp (fun z => χ_rad z * p_flat z) 2 (volume.restrict U))
    (hS_eff_mem : MemLp (fun z => χ_rad z • S_eff z) 2 (volume.restrict U))
    (hF_ten_mem : MemLp F_a_ten 2 (volume.restrict U))
    (hPt_eq : ∀ z, 2 * η * frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
        ((operatorGradientProjection U v_cap z).comp (J_ext z)) -
        (χ_rad z * p_flat z) * divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z)) =
        frobeniusPairing (χ_rad z • S_eff z)
          ((operatorGradientProjection U v_cap z).comp (J_ext z)) +
        frobeniusPairing (F_a_ten z)
          ((operatorGradientProjection U v_cap z).comp (J_ext z)))
    (hMom_approx : (∫ z in U, frobeniusPairing (χ_rad z • S_eff z)
        ((operatorGradientProjection U v_cap z).comp (J_ext z))) =
      ∫ z in U, ⟪g_a_fun z, velocityProjection U v_cap z⟫_ℝ) :
    (chartMixedOperator U η J_a w_1 shift_rho (u_cut_cap, p_cut_cap)).1 v_cap =
      rhsFunctional U J_a F_a g_a v_cap := by
  have hLHS := capCutoffSol_momentum_lhs η J_a w_1 shift_rho u_cut_cap v_cap p_cut_cap
    hJ_ae hw_ae hρ_ae hu_ae hDu_ae hp_ae hDisj
  have hRHS := capCutoffSol_momentum_rhs J_a v_cap F_a g_a hJ_ae hF_ae hg_ae hJ_mem hF_ten_mem
  have hDiv_Dv_mem : MemLp (fun z => divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z)))
      2 (volume.restrict U) :=
    divergenceOf_memLp hJ_mem
  have hInt_vis : Integrable (fun z => 2 * η * frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
      ((operatorGradientProjection U v_cap z).comp (J_ext z))) (volume.restrict U) :=
    (integrable_frobeniusPairing hStrain_Du_mem hJ_mem).const_mul (2 * η)
  have hInt_p : Integrable (fun z => (χ_rad z * p_flat z) *
      divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z))) (volume.restrict U) := by
    refine (integrable_inner_of_memLp hp_cut_mem hDiv_Dv_mem).congr ?_
    exact Eventually.of_forall fun z => by dsimp only; rw [Real.inner_apply, mul_comm]
  have hInt_Seff : Integrable (fun z => frobeniusPairing (χ_rad z • S_eff z)
      ((operatorGradientProjection U v_cap z).comp (J_ext z))) (volume.restrict U) :=
    integrable_frobeniusPairing hS_eff_mem hJ_mem
  have hInt_Fa : Integrable (fun z => frobeniusPairing (F_a_ten z)
      ((operatorGradientProjection U v_cap z).comp (J_ext z))) (volume.restrict U) :=
    integrable_frobeniusPairing hF_ten_mem hJ_mem
  have hComb : (∫ z in U, 2 * η * frobeniusPairing (strain ((D_u_flat z).comp (J_ext z)))
        ((operatorGradientProjection U v_cap z).comp (J_ext z))) -
      (∫ z in U, (χ_rad z * p_flat z) *
        divergenceOf ((operatorGradientProjection U v_cap z).comp (J_ext z))) =
      (∫ z in U, frobeniusPairing (χ_rad z • S_eff z)
        ((operatorGradientProjection U v_cap z).comp (J_ext z))) +
      ∫ z in U, frobeniusPairing (F_a_ten z)
        ((operatorGradientProjection U v_cap z).comp (J_ext z)) := by
    rw [← integral_sub hInt_vis hInt_p, ← integral_add hInt_Seff hInt_Fa]
    exact integral_congr_ae (Eventually.of_forall hPt_eq)
  exact hLHS.trans (hComb.trans (congrArg (· + _) hMom_approx |>.trans (add_comm _ _) |>.trans hRHS.symm))

set_option maxHeartbeats 800000 in
lemma capCutoffSol_identity {η R : ℝ} {j k_tr : ℕ} (hj : 1 ≤ j)
    {β K Bb : ℝ} {a a_ext : Transverse → ℝ} (ha_ext : ContDiff ℝ j a_ext)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_cap δ_w : ℝ} (hRcap : 0 < R_cap) (hR_le : R_cap ≤ δ_w)
    (ha_eq : EqOn a_ext a (closedBall (Lemma05NormalShear.horizontal z₀) (2 * δ_w)))
    (hCapBall : shear a_ext '' closedBall z₀ R_cap ⊆ ball 0 R)
    (χ_norm : BoundaryChart {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2} 0 R j β K)
    (hχ_e : χ_norm.e = LinearIsometryEquiv.refl ℝ Cartesian) (hχ_a : χ_norm.a = a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      (ball 0 R) (normWallPairing a R) u G p f Φ d b)
    (hΦ_mem : MemLp Φ 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hf_mem : MemLp f 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hd_mem : MemLp d 2 (volume.restrict {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}))
    (hb_trac : HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k_tr β Bb)
    (χ_rad χ_outer : ContDiffBump z₀)
    (hχ_rad_out : χ_rad.rOut < χ_outer.rIn) (hχ_outer_out : χ_outer.rOut < 7 * R_cap / 8)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < R_cap / 16) (hb₁_in : 0 < b₁.rIn)
    {ρ_flat : Cartesian → ℝ} (hρ_cont : Continuous ρ_flat) (hρ_hc : HasCompactSupport ρ_flat)
    (hρ_disj : ∀ z ∈ ball z₀ R_cap ∩ {z | 0 < z 2}, χ_rad z ≠ 0 → ρ_flat z = 0) :
    let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
    have ha1 : ContDiff ℝ 1 a_ext := ha_ext.of_le (by exact_mod_cast hj)
    have hU_open : IsOpen U_core :=
      isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
    have hU_bnd : Bornology.IsBounded U_core := isBounded_ball.subset inter_subset_left
    let J_a := unshearJacLp ha1 U_core hU_open hU_bnd
    let w_1 := oneScalarLp U_core hU_bnd
    let shift_rho := shiftScalarLp (U := U_core) hρ_cont hρ_hc
    let b_g := fun w => b (normGraphPoint a_ext w)
    let J_ext := fun z => fderiv ℝ (unshear a_ext) (shear a_ext z)
    let E_u := fun z => ((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (u (shear a_ext z))
    let F_a_ten := fun z => (2 * η) • strain (E_u z) - χ_rad z • Φ (shear a_ext z) +
      χ_rad z • wallTensorFlat b₁ a_ext b_g z
    let f_chi := fun z => - ∑ i : Fin 3,
      ((fderiv ℝ χ_rad z) (J_ext z (EuclideanSpace.single i 1))) •
        ((stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
          wallTensorFlat b₁ a_ext b_g z) (EuclideanSpace.single i 1))
    let g_a_fun := fun z => χ_rad z • f (shear a_ext z) + χ_rad z • wallForceFlat b₁ a_ext b_g z + f_chi z
    let d_a_fun := fun z => χ_rad z * d (shear a_ext z) + divergenceOf (E_u z)
    ∃ (u_cut_cap : CapVelocity U_core) (p_cut_cap : Lemma02ZeroTrace.ScalarLp U_core)
      (F_a : FrobeniusLp U_core) (g_a : Lemma02WeakH1Closed.VelocityLp U_core)
      (d_a : Lemma02ZeroTrace.ScalarLp U_core),
      (velocityProjection U_core u_cut_cap : Cartesian → Cartesian) =ᵐ[volume.restrict U_core]
        (fun z => χ_rad z • u (shear a_ext z)) ∧
      (p_cut_cap : Cartesian → ℝ) =ᵐ[volume.restrict U_core] (fun z => χ_rad z • p (shear a_ext z)) ∧
      (F_a : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U_core]
        (fun z => Lemma03PhysicalGradient.cartesianFrobenius (F_a_ten z)) ∧
      (g_a : Cartesian → Cartesian) =ᵐ[volume.restrict U_core] g_a_fun ∧
      (d_a : Cartesian → ℝ) =ᵐ[volume.restrict U_core] d_a_fun ∧
      chartMixedOperator U_core η J_a w_1 shift_rho (u_cut_cap, p_cut_cap) =
        (rhsFunctional U_core J_a F_a g_a, d_a) := by
  intro U_core ha1 hU_open hU_bnd J_a w_1 shift_rho b_g J_ext E_u F_a_ten f_chi g_a_fun d_a_fun
  let F := shearHomeoCont ha1.continuous
  let Ω := shear a_ext '' U_core
  let Q₀ : Set Cartesian := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
  let w₀ : Transverse := Lemma05NormalShear.horizontal z₀
  have hHor_le (z : Cartesian) : ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    rw [← map_sub Lemma05NormalShear.horizontal z z₀, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Lemma05NormalShear.horizontal_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one]
    nlinarith [sq_nonneg ((z - z₀) 2)]
  have hΩ_sub : Ω ⊆ Q₀ := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨hCapBall ⟨z, ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    have hw_mem : Lemma05NormalShear.horizontal z ∈ closedBall w₀ (2 * δ_w) := by
      rw [mem_closedBall, dist_eq_norm]
      have hzR : ‖z - z₀‖ < R_cap := by simpa [mem_ball, dist_eq_norm] using hz.1
      linarith [hHor_le z]
    have hEq_a : a_ext (Lemma05NormalShear.horizontal z) = a (Lemma05NormalShear.horizontal z) :=
      ha_eq hw_mem
    have hHor_s : Lemma05Statement.horizontal (shear a_ext z) = Lemma05NormalShear.horizontal z := by
      rw [statement_horizontal_eq]; simp [shear]
    have h2 : (shear a_ext z) 2 = z 2 + a_ext (Lemma05NormalShear.horizontal z) := by
      simp [shear, axis]
    have hz2 : 0 < z.ofLp 2 := hz.2
    rw [hHor_s, ← hEq_a, h2]
    linarith
  have hΩ_open : IsOpen Ω := F.isOpenMap U_core hU_open
  have hQ₀_open : IsOpen Q₀ := by
    have h1 := isOpen_boundaryChart χ_norm
    rwa [inter_eq_left.mpr fun _ hy => hy.1] at h1
  have hPre : F ⁻¹' Ω = U_core := F.injective.preimage_image U_core
  have hMP : MeasurePreserving F (volume.restrict U_core) (volume.restrict Ω) := by
    have hEmb := F.toMeasurableEquiv.measurableEmbedding
    have hPre' : shear a_ext ⁻¹' Ω = U_core := hPre
    change MeasurePreserving (shear a_ext) (volume.restrict U_core) (volume.restrict Ω)
    simpa only [hPre'] using (measurePreserving_shear_cont ha1.continuous).restrict_preimage_emb hEmb Ω
  have hRest_le : volume.restrict Ω ≤ volume.restrict Q₀ := Measure.restrict_mono hΩ_sub le_rfl
  have hQ₀_dom : Q₀ ∩ ball 0 R = Q₀ := inter_eq_left.mpr fun _ hy => hy.1
  have hu_Ω : MemLp u 2 (volume.restrict Ω) :=
    hSol.velocity_memLp.mono_measure hRest_le
  have hG_Ω : MemLp G 2 (volume.restrict Ω) :=
    hSol.gradient_memLp.mono_measure hRest_le
  have hp_Ω : MemLp p 2 (volume.restrict Ω) :=
    hSol.pressure_memLp.mono_measure hRest_le
  have hu_flat : MemLp (fun z => u (shear a_ext z)) 2 (volume.restrict U_core) :=
    hu_Ω.comp_measurePreserving hMP
  have hG_flat : MemLp (fun z => G (shear a_ext z)) 2 (volume.restrict U_core) :=
    hG_Ω.comp_measurePreserving hMP
  have hp_flat : MemLp (fun z => p (shear a_ext z)) 2 (volume.restrict U_core) :=
    hp_Ω.comp_measurePreserving hMP
  have hΦ_flat : MemLp (fun z => Φ (shear a_ext z)) 2 (volume.restrict U_core) :=
    (hΦ_mem.mono_measure hRest_le).comp_measurePreserving hMP
  have hf_flat : MemLp (fun z => f (shear a_ext z)) 2 (volume.restrict U_core) :=
    (hf_mem.mono_measure hRest_le).comp_measurePreserving hMP
  have hd_flat : MemLp (fun z => d (shear a_ext z)) 2 (volume.restrict U_core) :=
    (hd_mem.mono_measure hRest_le).comp_measurePreserving hMP
  have hχ_rad_bnd : ∀ z, 0 ≤ χ_rad z ∧ χ_rad z ≤ 1 := fun z => ⟨χ_rad.nonneg, χ_rad.le_one⟩
  have mul_χ_rad_memLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Cartesian → E} (hw : MemLp w 2 (volume.restrict U_core)) :
      MemLp (fun z => χ_rad z • w z) 2 (volume.restrict U_core) := by
    refine MemLp.mono hw (χ_rad.continuous.aestronglyMeasurable.smul hw.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (hχ_rad_bnd z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rad_bnd z).2
  let u_cut_flat : Cartesian → Cartesian := fun z => χ_rad z • u (shear a_ext z)
  let p_cut_flat : Cartesian → ℝ := fun z => χ_rad z • p (shear a_ext z)
  let D_u_flat : Cartesian → Tensor := fun z =>
    χ_rad z • ((G (shear a_ext z)).comp (fderiv ℝ (shear a_ext) z)) +
      (fderiv ℝ χ_rad z).smulRight (u (shear a_ext z))
  have hW_shear : WeakDerivative volume U_core (fun z => u (shear a_ext z))
      (fun z => (G (shear a_ext z)).comp (fderiv ℝ (shear a_ext) z)) :=
    weakDerivative_shear_c1 ha1 hU_open rfl
      (weakDerivative_restrict hΩ_open hQ₀_open hΩ_sub hSol.weakGradient) hu_Ω hG_Ω
  have hGs_mem : MemLp (fun z => (G (shear a_ext z)).comp (fderiv ℝ (shear a_ext) z))
      2 (volume.restrict U_core) := by
    have hDs_cont : Continuous (fun z => fderiv ℝ (shear a_ext) z) :=
      (contDiff_shear ha1).continuous_fderiv one_ne_zero
    obtain ⟨M_s, hM_s⟩ := hU_bnd.isCompact_closure.bddAbove_image hDs_cont.norm.continuousOn
    let flipComp : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
    have hFlip_cont : Continuous (fun z => flipComp (fderiv ℝ (shear a_ext) z)) :=
      flipComp.continuous.comp hDs_cont
    have hFlip_bnd : ∀ᵐ z ∂volume.restrict U_core, ‖flipComp (fderiv ℝ (shear a_ext) z)‖ ≤ max M_s 0 := by
      refine ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun A => ?_
      change ‖A.comp (fderiv ℝ (shear a_ext) z)‖ ≤ max M_s 0 * ‖A‖
      calc ‖A.comp (fderiv ℝ (shear a_ext) z)‖
        _ ≤ ‖A‖ * ‖fderiv ℝ (shear a_ext) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A‖ * max M_s 0 := mul_le_mul_of_nonneg_left
            ((hM_s (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max M_s 0 * ‖A‖ := mul_comm _ _
    exact memLp_clm_apply_top_two hFlip_cont.aestronglyMeasurable (le_max_right M_s 0) hFlip_bnd hG_flat
  have hW_cut : WeakDerivative volume U_core u_cut_flat D_u_flat :=
    weakDerivative_smul_cutoff hU_open hU_bnd hW_shear hu_flat hGs_mem χ_rad.contDiff
  have hDχ_cont : Continuous (fderiv ℝ χ_rad) :=
    (χ_rad.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  have hDχ_smul_cont : Continuous (fun z => ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_rad z)) :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous.comp hDχ_cont
  obtain ⟨M_χr, hM_χr⟩ := hU_bnd.isCompact_closure.bddAbove_image hDχ_smul_cont.norm.continuousOn
  have hDχ_bnd : ∀ᵐ z ∂volume.restrict U_core,
      ‖ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (fderiv ℝ χ_rad z)‖ ≤ max M_χr 0 :=
    ae_restrict_of_forall_mem hU_open.measurableSet fun z hz =>
      (hM_χr (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)
  have hu_cut_mem : MemLp u_cut_flat 2 (volume.restrict U_core) := mul_χ_rad_memLp hu_flat
  have hp_cut_mem : MemLp p_cut_flat 2 (volume.restrict U_core) := mul_χ_rad_memLp hp_flat
  have hD_u_mem : MemLp D_u_flat 2 (volume.restrict U_core) :=
    memLp_add_fun (mul_χ_rad_memLp hGs_mem)
      (memLp_clm_apply_top_two hDχ_smul_cont.aestronglyMeasurable (le_max_right M_χr 0) hDχ_bnd hu_flat)
  have hJ_cont : Continuous J_ext :=
    ((contDiff_unshear ha1).continuous_fderiv one_ne_zero).comp (contDiff_shear ha1).continuous
  have hLχ_cont : Continuous (fun z => (fderiv ℝ χ_rad z).comp (J_ext z)) :=
    hDχ_cont.clm_comp hJ_cont
  have hEu_mem : MemLp E_u 2 (volume.restrict U_core) := by
    have hEu_smul_cont : Continuous (fun z => ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
        ((fderiv ℝ χ_rad z).comp (J_ext z))) :=
      (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous.comp hLχ_cont
    obtain ⟨M_e, hM_e⟩ := hU_bnd.isCompact_closure.bddAbove_image hEu_smul_cont.norm.continuousOn
    exact memLp_clm_apply_top_two hEu_smul_cont.aestronglyMeasurable (le_max_right M_e 0)
      (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz =>
        (hM_e (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)) hu_flat
  have hStrain_Eu_mem : MemLp (fun z => (2 * η) • strain (E_u z)) 2 (volume.restrict U_core) := by
    have hCont : Continuous (fun A : Tensor => (2 * η) • strain A) :=
      (continuous_id.add ContinuousLinearMap.adjoint.continuous).const_smul (1 / 2 : ℝ) |>.const_smul (2 * η)
    refine MemLp.mono (hEu_mem.norm.const_mul (2 * |η|))
      (hCont.comp_aestronglyMeasurable hEu_mem.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    have hB : ‖(2 * η) • strain (E_u z)‖ ≤ 2 * |η| * ‖E_u z‖ := by
      rw [strain, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc (2 * |η|) * ((1 / 2 : ℝ) * ‖E_u z + ContinuousLinearMap.adjoint (E_u z)‖)
        _ ≤ (2 * |η|) * ((1 / 2 : ℝ) * (‖E_u z‖ + ‖ContinuousLinearMap.adjoint (E_u z)‖)) := by
            gcongr; exact norm_add_le _ _
        _ = 2 * |η| * ‖E_u z‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    exact hB.trans (le_abs_self _)
  have hb_cont_core : ContinuousOn b_g (closedBall w₀ R_cap) :=
    continuousOn_wallGraph_comp hz₀2 hRcap hR_le ha_eq hCapBall hb_trac
  have hWT_mem := memLp_wallTensorFlat hRcap b₁ ha1 hb_cont_core hHor_le
  have hWF_mem := memLp_wallForceFlat hRcap b₁ ha1 hb_cont_core hHor_le
  have hF_ten_mem : MemLp F_a_ten 2 (volume.restrict U_core) :=
    memLp_add_fun (memLp_sub_fun hStrain_Eu_mem (mul_χ_rad_memLp hΦ_flat)) (mul_χ_rad_memLp hWT_mem)
  have hF_frob_mem := memLp_cartesianFrobenius hF_ten_mem
  have hf_chi_mem : MemLp f_chi 2 (volume.restrict U_core) := by
    let S_eff := fun z =>
      stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) - wallTensorFlat b₁ a_ext b_g z
    have hS_t_mem : MemLp S_eff 2 (volume.restrict U_core) :=
      memLp_sub_fun (memLp_add_fun (memLp_stress_comp η hp_flat hG_flat) hΦ_flat) hWT_mem
    obtain ⟨M_c, hM_c⟩ := hU_bnd.isCompact_closure.bddAbove_image hLχ_cont.norm.continuousOn
    have hf_chi_meas : AEStronglyMeasurable f_chi (volume.restrict U_core) := by
      have hTerm (i : Fin 3) : AEStronglyMeasurable
          (fun z => ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
            (S_eff z (EuclideanSpace.single i (1 : ℝ)))) (volume.restrict U_core) := by
        have hc : Continuous (fun z => (fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) :=
          hLχ_cont.clm_apply continuous_const
        have hs : AEStronglyMeasurable (fun z => S_eff z (EuclideanSpace.single i (1 : ℝ)))
            (volume.restrict U_core) :=
          (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp_aestronglyMeasurable
            hS_t_mem.aestronglyMeasurable
        exact hc.aestronglyMeasurable.smul hs
      have hEq : f_chi = fun z => - ∑ i : Fin 3,
          ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
            (S_eff z (EuclideanSpace.single i (1 : ℝ))) := rfl
      rw [hEq]
      exact (Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hTerm i).neg
    have hMaj : MemLp (fun z => (3 * max M_c 0) * ‖S_eff z‖) 2 (volume.restrict U_core) :=
      hS_t_mem.norm.const_mul (3 * max M_c 0)
    refine MemLp.mono hMaj hf_chi_meas ((ae_restrict_mem hU_open.measurableSet).mono fun z hz => ?_)
    have hB : ‖f_chi z‖ ≤ (3 * max M_c 0) * ‖S_eff z‖ := by
      change ‖- ∑ i : Fin 3, ((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
          (S_eff z (EuclideanSpace.single i (1 : ℝ)))‖ ≤ (3 * max M_c 0) * ‖S_eff z‖
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin 3, ‖((fderiv ℝ χ_rad z).comp (J_ext z) (EuclideanSpace.single i (1 : ℝ))) •
            (S_eff z (EuclideanSpace.single i (1 : ℝ)))‖
        _ ≤ ∑ _i : Fin 3, max M_c 0 * ‖S_eff z‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
            rw [norm_smul, Real.norm_eq_abs]
            calc |((fderiv ℝ χ_rad z).comp (J_ext z)) (EuclideanSpace.single i (1 : ℝ))| *
                  ‖S_eff z (EuclideanSpace.single i (1 : ℝ))‖
              _ ≤ (‖(fderiv ℝ χ_rad z).comp (J_ext z)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
                    (‖S_eff z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) :=
                  mul_le_mul (((fderiv ℝ χ_rad z).comp (J_ext z)).le_opNorm _)
                    ((S_eff z).le_opNorm _) (norm_nonneg _) (by positivity)
              _ = ‖(fderiv ℝ χ_rad z).comp (J_ext z)‖ * ‖S_eff z‖ := by rw [hi, mul_one, mul_one]
              _ ≤ max M_c 0 * ‖S_eff z‖ :=
                  mul_le_mul_of_nonneg_right
                    ((hM_c (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _))
                    (norm_nonneg _)
        _ = (3 * max M_c 0) * ‖S_eff z‖ := by simp; ring
    exact hB.trans (le_abs_self _)
  have hg_a_mem : MemLp g_a_fun 2 (volume.restrict U_core) :=
    memLp_add_fun (memLp_add_fun (mul_χ_rad_memLp hf_flat) (mul_χ_rad_memLp hWF_mem)) hf_chi_mem
  have hd_a_mem : MemLp d_a_fun 2 (volume.restrict U_core) := by
    have hDiv_Eu : MemLp (fun z => divergenceOf (E_u z)) 2 (volume.restrict U_core) :=
      divergenceOf_memLp hEu_mem
    have hχd : MemLp (fun z => χ_rad z * d (shear a_ext z)) 2 (volume.restrict U_core) := by
      simpa only [smul_eq_mul] using mul_χ_rad_memLp hd_flat
    exact memLp_add_fun hχd hDiv_Eu
  let u_cut_cap := capVelocityOfWeakDerivative U_core hu_cut_mem hD_u_mem hW_cut
  let p_cut_cap := hp_cut_mem.toLp p_cut_flat
  let F_a := hF_frob_mem.toLp _
  let g_a := hg_a_mem.toLp g_a_fun
  let d_a := hd_a_mem.toLp d_a_fun
  have hDu_comp_eq (z : Cartesian) :
      (D_u_flat z).comp (J_ext z) = χ_rad z • G (shear a_ext z) + E_u z := by
    apply ContinuousLinearMap.ext
    intro x
    have hId : fderiv ℝ (shear a_ext) z (J_ext z x) = x :=
      congrArg (fun L : Tensor => L x) (fderiv_shear_comp_unshear ha1 z)
    change (χ_rad z • ((G (shear a_ext z)).comp (fderiv ℝ (shear a_ext) z)) +
        (fderiv ℝ χ_rad z).smulRight (u (shear a_ext z))) (J_ext z x) =
      (χ_rad z • G (shear a_ext z) +
        ((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (u (shear a_ext z))) x
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, hId]
  refine ⟨u_cut_cap, p_cut_cap, F_a, g_a, d_a,
    capVelocityOfWeakDerivative_value_ae U_core hu_cut_mem hD_u_mem hW_cut,
    hp_cut_mem.coeFn_toLp, hF_frob_mem.coeFn_toLp, hg_a_mem.coeFn_toLp, hd_a_mem.coeFn_toLp, ?_⟩
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v_cap
    have hMom_approx := capCutoffSol_momentum_approx hj ha_ext hz₀2 hRcap hR_le ha_eq hCapBall
      χ_norm hχ_e hχ_a hSol hΦ_mem hf_mem hb_trac χ_rad χ_outer hχ_rad_out hχ_outer_out
      b₁ hb₁_out hb₁_in v_cap
    let D_y_v := fun z => (operatorGradientProjection U_core v_cap z).comp (J_ext z)
    have hDv_mem : MemLp D_y_v 2 (volume.restrict U_core) := by
      let flipComp : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
        (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
      have hFlip_cont : Continuous (fun z => flipComp (J_ext z)) := flipComp.continuous.comp hJ_cont
      obtain ⟨M_j, hM_j⟩ := hU_bnd.isCompact_closure.bddAbove_image hJ_cont.norm.continuousOn
      refine memLp_clm_apply_top_two hFlip_cont.aestronglyMeasurable (le_max_right M_j 0)
        (ae_restrict_of_forall_mem hU_open.measurableSet fun z hz => ?_)
        (Lp.memLp (operatorGradientProjection U_core v_cap))
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun A => ?_
      change ‖A.comp (J_ext z)‖ ≤ max M_j 0 * ‖A‖
      calc ‖A.comp (J_ext z)‖
        _ ≤ ‖A‖ * ‖J_ext z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A‖ * max M_j 0 := mul_le_mul_of_nonneg_left
            ((hM_j (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max M_j 0 * ‖A‖ := mul_comm _ _
    let S_eff := fun z => stress η (p (shear a_ext z)) (G (shear a_ext z)) +
      Φ (shear a_ext z) - wallTensorFlat b₁ a_ext b_g z
    have hS_eff_mem : MemLp (fun z => χ_rad z • S_eff z) 2 (volume.restrict U_core) :=
      mul_χ_rad_memLp (memLp_sub_fun (memLp_add_fun (memLp_stress_comp η hp_flat hG_flat) hΦ_flat) hWT_mem)
    have hStrain_Du_mem : MemLp (fun z => strain ((D_u_flat z).comp (J_ext z))) 2 (volume.restrict U_core) := by
      have hDuJ_mem : MemLp (fun z => (D_u_flat z).comp (J_ext z)) 2 (volume.restrict U_core) :=
        MemLp.ae_eq (Eventually.of_forall fun z => (hDu_comp_eq z).symm)
          (memLp_add_fun (mul_χ_rad_memLp hG_flat) hEu_mem)
      have hCont : Continuous (strain : Tensor → Tensor) :=
        (continuous_id.add ContinuousLinearMap.adjoint.continuous).const_smul (1 / 2 : ℝ)
      refine MemLp.mono hDuJ_mem.norm (hCont.comp_aestronglyMeasurable hDuJ_mem.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      have hN : ‖strain ((D_u_flat z).comp (J_ext z))‖ ≤ ‖(D_u_flat z).comp (J_ext z)‖ := by
        rw [strain, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        calc (1 / 2 : ℝ) * ‖(D_u_flat z).comp (J_ext z) + ContinuousLinearMap.adjoint ((D_u_flat z).comp (J_ext z))‖
          _ ≤ (1 / 2 : ℝ) * (‖(D_u_flat z).comp (J_ext z)‖ + ‖ContinuousLinearMap.adjoint ((D_u_flat z).comp (J_ext z))‖) := by
              gcongr; exact norm_add_le _ _
          _ = ‖(D_u_flat z).comp (J_ext z)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
      exact hN.trans (le_abs_self _)
    exact capCutoffSol_momentum_step η J_a w_1 shift_rho u_cut_cap v_cap p_cut_cap F_a g_a
      (unshearJacLp_ae ha1 U_core hU_open hU_bnd)
      (oneScalarLp_ae U_core hU_bnd)
      (shiftScalarLp_ae (U := U_core) hρ_cont hρ_hc)
      (capVelocityOfWeakDerivative_value_ae U_core hu_cut_mem hD_u_mem hW_cut)
      (capVelocityOfWeakDerivative_grad_ae U_core hu_cut_mem hD_u_mem hW_cut)
      hp_cut_mem.coeFn_toLp hF_frob_mem.coeFn_toLp hg_a_mem.coeFn_toLp
      ((ae_restrict_mem hU_open.measurableSet).mono fun z hzU hχz => hρ_disj z hzU hχz)
      hDv_mem hStrain_Du_mem hp_cut_mem hS_eff_mem hF_ten_mem
      (fun z => capCutoffSol_momentum_algebra η (χ_rad z) (p (shear a_ext z))
        (G (shear a_ext z)) (E_u z) ((D_u_flat z).comp (J_ext z))
        (Φ (shear a_ext z)) (wallTensorFlat b₁ a_ext b_g z) (F_a_ten z) (D_y_v z)
        (hDu_comp_eq z) rfl)
      hMom_approx
  · refine Lp.ext ?_
    have hDiv_Ω : ∀ᵐ y ∂volume.restrict Ω, divergenceOf (G y) = d y :=
      hSol.divergence.filter_mono (ae_mono hRest_le)
    have hDivG_ae : ∀ᵐ z ∂volume.restrict U_core, divergenceOf (G (shear a_ext z)) = d (shear a_ext z) :=
      hMP.quasiMeasurePreserving.ae hDiv_Ω
    change (weightField U_core ℝ w_1 (chartDivergence U_core J_a u_cut_cap) : Cartesian → ℝ) =ᵐ[volume.restrict U_core] d_a
    filter_upwards [weightField_ae U_core w_1 (chartDivergence U_core J_a u_cut_cap),
      chartDivergence_ae U_core J_a u_cut_cap, oneScalarLp_ae U_core hU_bnd,
      unshearJacLp_ae ha1 U_core hU_open hU_bnd,
      capVelocityOfWeakDerivative_grad_ae U_core hu_cut_mem hD_u_mem hW_cut,
      hDivG_ae, hd_a_mem.coeFn_toLp] with z hzw hcd hz1 hJa hDu hDivG hda
    rw [hzw, hcd, hz1, one_smul, hJa, hDu, hDu_comp_eq, hda]
    change divergenceCLM (χ_rad z • G (shear a_ext z) + E_u z) = d_a_fun z
    rw [divergenceCLM.map_add, divergenceCLM.map_smul, smul_eq_mul]
    change χ_rad z * divergenceOf (G (shear a_ext z)) + divergenceOf (E_u z) = d_a_fun z
    rw [hDivG]

/-! ### Part 4C: Approximation, mollification, and compactness helpers -/

private lemma tendsto_toLp_of_eLpNorm {E : Type} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {f_n : ℕ → Cartesian → E} {f : Cartesian → E}
    (hf_n : ∀ n, MemLp (f_n n) 2 μ) (hf : MemLp f 2 μ)
    (hTend : Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf_n n).toLp (f_n n)) atTop (𝓝 (hf.toLp f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hTendR : Tendsto (fun n => (eLpNorm (fun x => f_n n x - f x) 2 μ).toReal)
      atTop (𝓝 0) := by
    have hC := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hTend
    rw [ENNReal.toReal_zero] at hC
    exact hC
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTendR ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hDist : dist ((hf_n n).toLp (f_n n)) (hf.toLp f) =
      ENNReal.toReal (eLpNorm (fun x => f_n n x - f x) 2 μ) := by
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf_n n).toLp (f_n n)) (hf.toLp f),
      (hf_n n).coeFn_toLp, hf.coeFn_toLp] with x hSub hfn hf0
    rw [hSub, Pi.sub_apply, hfn, hf0]
  rw [hDist]
  have hLt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hLt
  exact hLt

lemma tendsto_eLpNorm_of_tendstoUniformlyOn {E : Type} [NormedAddCommGroup E]
    {U : Set Cartesian} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {f_n : ℕ → Cartesian → E} {f : Cartesian → E}
    (_hm_n : ∀ n, AEStronglyMeasurable (f_n n) (volume.restrict U))
    (_hm : AEStronglyMeasurable f (volume.restrict U))
    (hUnif : TendstoUniformlyOn f_n f atTop U) :
    Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have hμ_fin : volume U < ⊤ := hUb.measure_lt_top
  have hMeas_pow : (volume U) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ_fin.ne
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let M_meas : ℝ := ((volume U) ^ (1 / 2 : ℝ)).toReal + 1
  have hM_pos : 0 < M_meas := by positivity
  let δ : ℝ := if ε = ⊤ then 1 else ε.toReal / (2 * M_meas)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hTop
    · norm_num
    · have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
      positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hUnif) δ hδ_pos)
  refine ⟨N, fun n hn => ?_⟩
  have hBnd : ∀ᵐ x ∂volume.restrict U, ‖f_n n x - f x‖ ≤ δ := by
    refine (ae_restrict_mem hU).mono fun x hx => ?_
    have hD := (hN n hn x hx).le
    rwa [dist_eq_norm, norm_sub_rev] at hD
  have hLe : eLpNorm (fun x => f_n n x - f x) 2 (volume.restrict U) ≤
      ENNReal.ofReal δ * (volume U) ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_le_of_ae_bound (p := 2) hBnd).trans_eq ?_
    rw [Measure.restrict_apply_univ, mul_comm]
    congr 2
    norm_num
  refine hLe.trans ?_
  by_cases hTop : ε = ⊤
  · subst hTop
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMeas_pow.lt_top).le
  · have hδ_eq : δ = ε.toReal / (2 * M_meas) := by dsimp [δ]; split_ifs; rfl
    have hMul_lt : ENNReal.ofReal δ * (volume U) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ε.toReal / 2) := by
      rw [← ENNReal.ofReal_toReal hMeas_pow, ← ENNReal.ofReal_mul hδ_pos.le]
      apply ENNReal.ofReal_le_ofReal
      rw [hδ_eq]
      have hM_le : ((volume U) ^ (1 / 2 : ℝ)).toReal ≤ M_meas := le_add_of_nonneg_right zero_le_one
      calc (ε.toReal / (2 * M_meas)) * ((volume U) ^ (1 / 2 : ℝ)).toReal
        _ ≤ (ε.toReal / (2 * M_meas)) * M_meas :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = ε.toReal / 2 := by field_simp [hM_pos.ne']
    refine hMul_lt.trans ?_
    calc ENNReal.ofReal (ε.toReal / 2)
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
      _ = ε := ENNReal.ofReal_toReal hTop

private lemma holderData_mono {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β B₁ B₂ : ℝ}
    (h : HolderData U f k β B₁) (hLe : B₁ ≤ B₂) : HolderData U f k β B₂ := by
  obtain ⟨J, M, H, hB, hS⟩ := h
  exact ⟨J, M, H, hB, hS.trans hLe⟩

private lemma holderData_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (h : HolderData U f k β B) (hV : IsOpen V) (hVU : V ⊆ U) :
    HolderData V f k β B := by
  obtain ⟨J, M, H, hB, hS⟩ := h
  exact ⟨J.restrict hV hVU, M, H, hB.restrict hV hVU, hS⟩

private lemma holderData_smul_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {U : Set Cartesian} (hU_open : IsOpen U) (hUb : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C_s ≥ 0, ∀ {f : Cartesian → F} {B : ℝ},
      HolderData U f k β B → HolderData U (fun x => ψ x • f x) k β (C_s * B) := by
  obtain ⟨B_ψ, hBψ_nn, J_ψ, M_ψ, H_ψ, hBψ_b, hBψ_s⟩ :=
    holderData_of_contDiff (E := Cartesian) (F := ℝ) hU_open hUb hU_conv hψ k hβ₀ hβ₁
  obtain ⟨C_bil, hCbil_nn, hBil⟩ := exists_closedPatchJets_bilinear (E := Cartesian) k
  refine ⟨C_bil * 1 * B_ψ, by positivity, ?_⟩
  intro f B hf
  obtain ⟨J_f, M_f, H_f, hB_f, hS_f⟩ := hf
  obtain ⟨J, M, H, hB, hS⟩ := hBil (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) 1 zero_le_one
    (fun r v => by simp [norm_smul]) hU_conv J_ψ J_f hβ₀ hβ₁
    ⟨M_ψ, H_ψ, hBψ_b, hBψ_s⟩ ⟨M_f, H_f, hB_f, hS_f⟩
  have hEq_s : EqOn (fun x => ((ContinuousLinearMap.lsmul ℝ ℝ) (ψ x)) (f x)) (fun x => ψ x • f x) U :=
    fun _ _ => rfl
  refine ⟨J.transfer hEq_s, M, H,
    ⟨hB.M_nonneg, hB.H_nonneg, fun m hm x hx => hB.jet_le m hm x hx,
      fun x hx y hy hne => hB.increment_le x hx y hy hne⟩, ?_⟩
  simpa only [mul_assoc] using hS

def recenterContDiffBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ₀ : ContDiffBump (0 : E)) (c : E) : ContDiffBump c :=
  ⟨ψ₀.rIn, ψ₀.rOut, ψ₀.rIn_pos, ψ₀.rIn_lt_rOut⟩

private lemma recenterContDiffBump_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (ψ₀ : ContDiffBump (0 : E)) (c x : E) :
    recenterContDiffBump ψ₀ c (x + c) = ψ₀ x := by
  rw [ContDiffBump.apply, ContDiffBump.apply, add_sub_cancel_right, sub_zero]
  rfl

private lemma hestenes_halfSpace_mollify {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} {R_in β : ℝ}
    (hRin : 0 < R_in) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ₀ : ContDiffBump (0 : Cartesian)) (hψ_out : ψ₀.rOut < R_in) :
    ∃ C ≥ 0, ∀ {z₀ : Cartesian}, z₀ 2 = 0 →
      ∀ {U : Set Cartesian}, IsOpen U → Bornology.IsBounded U →
        U ⊆ {z : Cartesian | 0 < z 2} →
        ∀ {f : Cartesian → F} {B : ℝ}, HolderData (ball z₀ R_in ∩ {z | 0 < z 2}) f k β B →
          ∃ f_mol : ℕ → Cartesian → F,
            (∀ n, ContDiff ℝ ∞ (f_mol n)) ∧
            (∀ n, HasCompactSupport (f_mol n)) ∧
            (∀ n, HolderData (ball z₀ (R_in / 4)) (f_mol n) k β (C * B)) ∧
            Tendsto (fun n => eLpNorm (fun z => f_mol n z - recenterContDiffBump ψ₀ z₀ z • f z) 2
              (volume.restrict U)) atTop (𝓝 0) := by
  let S_half : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R_in
  have hS_open : IsOpen S_half :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous).inter
      isOpen_ball
  have hS_bnd : Bornology.IsBounded S_half := isBounded_ball.subset inter_subset_right
  have hS_conv : Convex ℝ S_half := by
    have hHalf_conv : Convex ℝ Lemma05HalfSpaceTraction.halfSpace := by
      intro x hx y hy a b ha hb _hab
      change 0 < (a • x + b • y).ofLp 2
      change 0 < x.ofLp 2 at hx
      change 0 < y.ofLp 2 at hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · nlinarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
    exact hHalf_conv.inter (convex_ball 0 R_in)
  let ψ_shift : Cartesian → ℝ := ψ₀
  have hψ_cd : ContDiff ℝ ∞ ψ_shift := ψ₀.contDiff
  obtain ⟨C_s, hCs_nn, hSmul⟩ :=
    holderData_smul_contDiff (F := F) (k := k) hβ₀.le hβ₁.le hS_open hS_bnd hS_conv hψ_cd
  have hψr_pos : 0 < ψ₀.rOut := ψ₀.rOut_pos
  obtain ⟨C_ext, hCext_nn, hExt⟩ :=
    hestenesPatchExtend_contDiff_holder_uniform (F := F) k hRin hψr_pos hψ_out hβ₀ hβ₁
  refine ⟨C_ext * C_s, mul_nonneg hCext_nn hCs_nn, ?_⟩
  intro z₀ hz₀2 U hU_open hUb hU_pos f B hf
  let ψ : ContDiffBump z₀ := recenterContDiffBump ψ₀ z₀
  have hMap_add : MapsTo (fun x => x + z₀) S_half (ball z₀ R_in ∩ {z | 0 < z 2}) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact mem_ball_zero_iff.mp hx.2
    · change 0 < (x + z₀) 2
      simp only [PiLp.add_apply, hz₀2, add_zero]
      exact hx.1
  have hf_half : HolderData S_half (fun x => f (x + z₀)) k β B := by
    have hSub : S_half ⊆ translatePreimage z₀ (ball z₀ R_in ∩ {z | 0 < z 2}) := by
      intro x hx
      change z₀ + x ∈ ball z₀ R_in ∩ {z | 0 < z 2}
      simpa only [add_comm z₀ x] using hMap_add hx
    exact holderData_congr (fun x _ => congrArg f (add_comm z₀ x))
      (holderData_restrict (Lemma05CurvedFlattening.holderData_translate z₀ hf) hS_open hSub)
  obtain ⟨J_g, M_g, H_g, hBg, hSg⟩ := hSmul hf_half
  have hSupp_g : ∀ x ∈ Lemma05HalfSpaceTraction.halfSpace,
      ψ₀.rOut ≤ ‖x‖ → ψ_shift x • f (x + z₀) = 0 := by
    intro x _ hx
    have hψ0 : ψ₀ x = 0 := Function.notMem_support.mp (by
      rw [ψ₀.support_eq, mem_ball_zero_iff]
      linarith)
    simp [ψ_shift, hψ0]
  obtain ⟨hExt_cd, hExt_supp, hExt_tsupp, hExt_eq, hExt_hold⟩ :=
    hExt J_g ⟨M_g, H_g, hBg, hSg⟩ hSupp_g
  let g_ext : Cartesian → F := hestenesPatchExtend k J_g
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < R_in / 4 by positivity)
  have hN₀_le : ∀ n : ℕ, 1 / ((n : ℝ) + N₀ + 1) ≤ R_in / 4 := fun n => by
    have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) + N₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + N₀ + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    exact h2.trans hN₀.le
  let g_mol : ℕ → Cartesian → F := fun n =>
    mollify volume (bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity)) g_ext
  let f_mol : ℕ → Cartesian → F := fun n z => g_mol n (z - z₀)
  have hHold_big := hExt_hold (R_in / 4 + R_in / 4) (by positivity)
  have hHold_gmol : ∀ n, HolderData (ball (0 : Cartesian) (R_in / 4)) (g_mol n) k β
      (C_ext * (C_s * B)) := by
    intro n
    let r_n : ℝ := 1 / ((n : ℝ) + N₀ + 1)
    have hSub_r : ball (0 : Cartesian) (R_in / 4 + r_n) ⊆ ball (0 : Cartesian) (R_in / 4 + R_in / 4) :=
      ball_subset_ball (by dsimp only [r_n]; linarith [hN₀_le n])
    exact holderData_mollify_bump (by positivity) (by positivity) hβ₀ hExt_cd
      (holderData_restrict hHold_big isOpen_ball hSub_r)
  have hB_fmol : ∀ n, HolderData (ball z₀ (R_in / 4)) (f_mol n) k β
      (C_ext * C_s * B) := by
    intro n
    simpa only [mul_assoc] using
      (Lemma05CurvedFlattening.holderData_translateSub_ball z₀ (by positivity) (hHold_gmol n))
  have hgm_supp : ∀ n, HasCompactSupport (g_mol n) := fun n =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (ψ₀.rOut + R_in / 4))
      (fun x hx => by
        have hSub := tsupport_mollify_bump_subset (r := 1 / ((n : ℝ) + N₀ + 1)) (by positivity)
          hψr_pos.le (f := g_ext) (fun y hy => by
            by_contra hy0
            have := hExt_tsupp (subset_closure hy0)
            rw [mem_closedBall_zero_iff] at this
            linarith) (subset_closure hx)
        rw [mem_closedBall_zero_iff] at hSub ⊢
        linarith [hN₀_le n])
  refine ⟨f_mol, ?_, ?_, hB_fmol, ?_⟩
  · intro n
    have hgm : ContDiff ℝ ∞ (g_mol n) :=
      contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
        hExt_cd.continuous.locallyIntegrable
    exact hgm.comp (contDiff_id.sub contDiff_const)
  · intro n
    exact (hgm_supp n).comp_homeomorph (Homeomorph.subRight z₀)
  · have hUnif_g : TendstoUniformlyOn (fun n => g_mol n) g_ext atTop univ := by
      have hBase := tendsto_mollify_bump_uniform_of_compactSupport hExt_cd.continuous hExt_supp
      have hShift : Tendsto (fun n : ℕ => ⨆ x : Cartesian,
          ‖g_mol n x - g_ext x‖) atTop (𝓝 0) := by
        refine (hBase.comp (tendsto_add_atTop_nat N₀)).congr fun n => ?_
        have hKer : bumpKernel (E := Cartesian) (1 / (↑(n + N₀) + 1)) (by positivity) =
            bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity) := by
          congr 1; push_cast; ring
        dsimp only [Function.comp_apply, g_mol]
        rw [hKer]
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hShift ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x _ => ?_⟩
      have hBnd_g : BddAbove (range fun y : Cartesian => ‖g_mol n y - g_ext y‖) := by
        have hCont_n : Continuous (g_mol n) :=
          (contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
            hExt_cd.continuous.locallyIntegrable).continuous
        have hSupp_n : HasCompactSupport (fun y => g_mol n y - g_ext y) :=
          (hgm_supp n).sub hExt_supp
        obtain ⟨M_s, hM_s⟩ := hSupp_n.isCompact.bddAbove_image (hCont_n.sub hExt_cd.continuous).norm.continuousOn
        refine ⟨max M_s 0, ?_⟩
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ tsupport (fun z => g_mol n z - g_ext z)
        · exact (hM_s (mem_image_of_mem _ hy)).trans (le_max_left _ _)
        · have hy0 : (fun z => g_mol n z - g_ext z) y = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun z => g_mol n z - g_ext z) hy
          dsimp only at hy0
          change ‖g_mol n y - g_ext y‖ ≤ max M_s 0
          rw [hy0, norm_zero]
          exact le_max_right _ _
      have hLt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)] at hLt
      rw [dist_eq_norm, norm_sub_rev]
      exact (le_ciSup hBnd_g x).trans_lt hLt
    have hUnif_f : TendstoUniformlyOn f_mol (fun z => ψ z • f z) atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine ((Metric.tendstoUniformlyOn_iff.mp hUnif_g) ε hε).mono fun n hn z hz => ?_
      have hz_half : z - z₀ ∈ Lemma05HalfSpaceTraction.halfSpace := by
        change 0 < (z - z₀) 2
        simp only [PiLp.sub_apply, hz₀2, sub_zero]
        exact hU_pos hz
      have hEq_z : g_ext (z - z₀) = ψ z • f z := by
        trans ψ_shift (z - z₀) • f ((z - z₀) + z₀)
        · exact hExt_eq (z - z₀) hz_half
        · dsimp only [ψ_shift, ψ]
          rw [← recenterContDiffBump_add ψ₀ z₀ (z - z₀), sub_add_cancel]
      simpa only [f_mol, hEq_z] using hn (z - z₀) (mem_univ _)
    have hm_n : ∀ n, AEStronglyMeasurable (f_mol n) (volume.restrict U) := fun n =>
      ((contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
        hExt_cd.continuous.locallyIntegrable).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    have hm_f : AEStronglyMeasurable (fun z => ψ z • f z) (volume.restrict U) := by
      have hEq_on : EqOn (fun z => g_ext (z - z₀)) (fun z => ψ z • f z) U := fun z hz => by
        have hz_half : z - z₀ ∈ Lemma05HalfSpaceTraction.halfSpace := by
          change 0 < (z - z₀) 2
          simp only [PiLp.sub_apply, hz₀2, sub_zero]
          exact hU_pos hz
        trans ψ_shift (z - z₀) • f ((z - z₀) + z₀)
        · exact hExt_eq (z - z₀) hz_half
        · dsimp only [ψ_shift, ψ]
          rw [← recenterContDiffBump_add ψ₀ z₀ (z - z₀), sub_add_cancel]
      exact (hExt_cd.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.congr
        ((ae_restrict_mem hU_open.measurableSet).mono fun z hz => hEq_on hz)
    exact tendsto_eLpNorm_of_tendstoUniformlyOn hU_open.measurableSet hUb hm_n hm_f hUnif_f

/-- Order-zero (`m = -1`) bounded half-space reflection and mollification:
localize an `L^∞` field on the half-ball `ball z₀ R_in ∩ {z | 0 < z 2}` by `ψ`,
reflect once across `{z 2 = 0}` via `hestenesExtend 0`, and mollify with `bumpKernel`
to obtain smooth compactly supported approximants with uniform pointwise bound `B`
and `L²(U)` convergence to `ψ • f`. -/
lemma hestenes_halfSpace_mollify_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_in B : ℝ}
    (_hRin : 0 < R_in) (hB : 0 ≤ B)
    {U : Set Cartesian} (hU_open : IsOpen U) (hU_pos : U ⊆ {z : Cartesian | 0 < z 2})
    {f : Cartesian → F}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball z₀ R_in ∩ {z | 0 < z 2})))
    (hf_bd : ∀ᵐ z ∂volume.restrict (ball z₀ R_in ∩ {z | 0 < z 2}), ‖f z‖ ≤ B)
    (ψ : ContDiffBump z₀) (hψ_out : ψ.rOut < R_in) :
    ∃ (f_mol : ℕ → Cartesian → F),
      (∀ n, ContDiff ℝ ∞ (f_mol n)) ∧
      (∀ n, HasCompactSupport (f_mol n)) ∧
      (∀ n, tsupport (f_mol n) ⊆ ball z₀ R_in) ∧
      (∀ n, ∀ z : Cartesian, ‖f_mol n z‖ ≤ B) ∧
      Tendsto (fun n => eLpNorm (fun z => f_mol n z - ψ z • f z) 2 (volume.restrict U))
        atTop (𝓝 0) := by
  classical
  let Q_in : Set Cartesian := ball z₀ R_in ∩ {z | 0 < z 2}
  let S_half : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R_in
  have hQ_open : IsOpen Q_in :=
    isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hS_open : IsOpen S_half :=
    Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hAdd_pre : (fun x : Cartesian => x + z₀) ⁻¹' Q_in = S_half := by
    ext x
    constructor
    · rintro ⟨hxB, hx2⟩
      refine ⟨?_, ?_⟩
      · change 0 < x 2
        have hx2' : 0 < (x + z₀) 2 := hx2
        rw [PiLp.add_apply, hz₀2, add_zero] at hx2'
        exact hx2'
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right] at hxB
        exact mem_ball_zero_iff.mpr hxB
    · rintro ⟨hx2, hxB⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact mem_ball_zero_iff.mp hxB
      · change 0 < (x + z₀) 2
        rw [PiLp.add_apply, hz₀2, add_zero]
        exact hx2
  let addZ₀ : Cartesian ≃ₜ Cartesian :=
    { toFun := fun x => x + z₀
      invFun := fun z => z - z₀
      left_inv := fun x => add_sub_cancel_right x z₀
      right_inv := fun z => sub_add_cancel z z₀
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  have hEmb_add : MeasurableEmbedding (fun x : Cartesian => x + z₀) :=
    addZ₀.toMeasurableEquiv.measurableEmbedding
  have hMP_S : MeasurePreserving (fun x : Cartesian => x + z₀)
      (volume.restrict S_half) (volume.restrict Q_in) := by
    simpa only [hAdd_pre] using
      (measurePreserving_add_right volume z₀).restrict_preimage_emb hEmb_add Q_in
  have hf_shift_meas : AEStronglyMeasurable (fun x => f (x + z₀)) (volume.restrict S_half) :=
    hf_meas.comp_quasiMeasurePreserving hMP_S.quasiMeasurePreserving
  have hf_shift_bd : ∀ᵐ x ∂volume.restrict S_half, ‖f (x + z₀)‖ ≤ B :=
    hMP_S.quasiMeasurePreserving.ae hf_bd
  let g_loc : Cartesian → F := fun x =>
    if x ∈ S_half ∧ ‖f (x + z₀)‖ ≤ B then ψ (x + z₀) • f (x + z₀) else 0
  have hg_loc_bd : ∀ x : Cartesian, ‖g_loc x‖ ≤ B := by
    intro x
    dsimp only [g_loc]
    split_ifs with hx
    · have hψ_nn : 0 ≤ ψ (x + z₀) := ψ.nonneg
      have hψ_le : ψ (x + z₀) ≤ 1 := ψ.le_one
      rw [norm_smul, Real.norm_of_nonneg hψ_nn]
      calc ψ (x + z₀) * ‖f (x + z₀)‖
        _ ≤ 1 * ‖f (x + z₀)‖ := mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
        _ = ‖f (x + z₀)‖ := one_mul _
        _ ≤ B := hx.2
    · rw [norm_zero]
      exact hB
  have hg_loc_zero : ∀ x ∈ Lemma05HalfSpaceTraction.closedHalfSpace, ψ.rOut ≤ ‖x‖ → g_loc x = 0 := by
    intro x _ hx
    dsimp only [g_loc]
    split_ifs with hxS
    · have hψ0 : ψ (x + z₀) = 0 := Function.notMem_support.mp (by
        rw [ψ.support_eq, mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact not_lt.mpr hx)
      rw [hψ0, zero_smul]
    · rfl
  let g_ind : Cartesian → F :=
    (ball (0 : Cartesian) R_in).indicator (fun x => ψ (x + z₀) • f (x + z₀))
  have hg_ind_meas : AEStronglyMeasurable g_ind (volume.restrict Lemma05HalfSpaceTraction.halfSpace) := by
    have hψ_cont : Continuous (fun x : Cartesian => ψ (x + z₀)) :=
      ψ.continuous.comp (continuous_id.add continuous_const)
    refine (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).mpr ?_
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm]
    exact hψ_cont.aestronglyMeasurable.smul hf_shift_meas
  have hg_ind_ae : g_ind =ᵐ[volume.restrict Lemma05HalfSpaceTraction.halfSpace] g_loc := by
    have hS_ae : ∀ᵐ x ∂volume, x ∈ S_half → ‖f (x + z₀)‖ ≤ B :=
      (ae_restrict_iff' hS_open.measurableSet).mp hf_shift_bd
    rw [EventuallyEq, ae_restrict_iff' Lemma05HalfSpaceTraction.isOpen_halfSpace.measurableSet]
    filter_upwards [hS_ae] with x hxS hxH
    by_cases hxB : x ∈ ball (0 : Cartesian) R_in
    · have hxIn : x ∈ S_half := ⟨hxH, hxB⟩
      have hBd : ‖f (x + z₀)‖ ≤ B := hxS hxIn
      dsimp only [g_ind, g_loc]
      rw [indicator_of_mem hxB, ite_eq_left ⟨hxIn, hBd⟩]
    · have hxNot : x ∉ S_half := fun h => hxB h.2
      dsimp only [g_ind, g_loc]
      rw [indicator_of_notMem hxB, ite_eq_right (fun h => hxNot h.1)]
  have hg_loc_meas : AEStronglyMeasurable g_loc (volume.restrict Lemma05HalfSpaceTraction.halfSpace) :=
    hg_ind_meas.congr hg_ind_ae
  let g_ext : Cartesian → F := hestenesExtend 0 g_loc
  have hg_ext_meas : AEStronglyMeasurable g_ext volume :=
    hestenesExtend_aestronglyMeasurable 0 hg_loc_meas
  have hg_ext_bd : ∀ x : Cartesian, ‖g_ext x‖ ≤ B :=
    hestenesExtend_zero_norm_le hB (fun x _ => hg_loc_bd x)
  have hg_ext_zero : ∀ x : Cartesian, ψ.rOut ≤ ‖x‖ → g_ext x = 0 :=
    hestenesExtend_eq_zero_of_ball 0 hg_loc_zero
  have hg_ext_mem : MemLp g_ext 2 volume := by
    have hEq_ind : g_ext = (closedBall (0 : Cartesian) ψ.rOut).indicator g_ext := by
      funext x
      by_cases hx : x ∈ closedBall (0 : Cartesian) ψ.rOut
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hg_ext_zero x (le_of_lt (not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)))
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Cartesian) ψ.rOut)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hMem_ball : MemLp g_ext 2 (volume.restrict (closedBall (0 : Cartesian) ψ.rOut)) :=
      MemLp.of_bound (hg_ext_meas.mono_measure Measure.restrict_le_self) B
        (Eventually.of_forall hg_ext_bd)
    have hNorm_eq : eLpNorm g_ext 2 volume =
        eLpNorm g_ext 2 (volume.restrict (closedBall (0 : Cartesian) ψ.rOut)) := by
      conv_lhs => rw [hEq_ind]
      exact eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet
    refine ⟨hg_ext_meas, ?_⟩
    rw [hNorm_eq]
    exact hMem_ball.2
  have hg_ext_loc : LocallyIntegrable g_ext volume :=
    hg_ext_mem.locallyIntegrable (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (R_in - ψ.rOut) / 2 by linarith)
  have hN₀_le : ∀ n : ℕ, 1 / ((n : ℝ) + N₀ + 1) ≤ (R_in - ψ.rOut) / 2 := fun n => by
    have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) + N₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hN₀.le
  let g_mol : ℕ → Cartesian → F := fun n =>
    mollify volume (bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity)) g_ext
  let f_mol : ℕ → Cartesian → F := fun n z => g_mol n (z - z₀)
  have hgm_cd : ∀ n, ContDiff ℝ ∞ (g_mol n) := fun n =>
    contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      hg_ext_loc
  have hgm_tsupp : ∀ n, tsupport (g_mol n) ⊆ closedBall (0 : Cartesian) (ψ.rOut + (R_in - ψ.rOut) / 2) := by
    intro n
    have hSub := tsupport_mollify_bump_subset (r := 1 / ((n : ℝ) + N₀ + 1)) (by positivity)
      ψ.rOut_pos.le (f := g_ext) (fun y hy => hg_ext_zero y hy.le)
    exact hSub.trans (closedBall_subset_closedBall (by linarith [hN₀_le n]))
  have hgm_supp : ∀ n, HasCompactSupport (g_mol n) := fun n =>
    (isCompact_closedBall (0 : Cartesian) (ψ.rOut + (R_in - ψ.rOut) / 2)).of_isClosed_subset
      (isClosed_tsupport _) (hgm_tsupp n)
  refine ⟨f_mol, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hgm_cd n).comp (contDiff_id.sub contDiff_const)
  · intro n
    exact (hgm_supp n).comp_homeomorph (Homeomorph.subRight z₀)
  · intro n
    have hSub_f : tsupport (f_mol n) ⊆ closedBall z₀ (ψ.rOut + (R_in - ψ.rOut) / 2) := by
      refine closure_minimal (fun z hz => ?_) isClosed_closedBall
      have hz_mem : z - z₀ ∈ closedBall (0 : Cartesian) (ψ.rOut + (R_in - ψ.rOut) / 2) :=
        hgm_tsupp n (subset_tsupport (g_mol n) (show z - z₀ ∈ Function.support (g_mol n) from hz))
      rw [mem_closedBall, dist_eq_norm]
      exact mem_closedBall_zero_iff.mp hz_mem
    exact hSub_f.trans (closedBall_subset_ball (by linarith))
  · intro n z
    exact mollify_bump_norm_le (r := 1 / ((n : ℝ) + N₀ + 1)) (by positivity) hB
      hg_ext_loc hg_ext_bd (z - z₀)
  · have hTend_vol : Tendsto (fun n => eLpNorm (fun x => g_mol n x - g_ext x) 2 volume) atTop (𝓝 0) := by
      refine ((tendsto_mollify_bump_L2 hg_ext_mem).comp (tendsto_add_atTop_nat N₀)).congr fun n => ?_
      have hKer : bumpKernel (E := Cartesian) (1 / (↑(n + N₀) + 1)) (by positivity) =
          bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity) := by
        congr 1; push_cast; ring
      dsimp only [Function.comp_apply, g_mol]
      rw [hKer]
    let subZ₀ : Cartesian → Cartesian := fun z => z + (-z₀)
    have hMP_sub : MeasurePreserving subZ₀ volume volume :=
      measurePreserving_add_right volume (-z₀)
    have hShift_eq : ∀ n, eLpNorm (fun z => g_mol n (z - z₀) - g_ext (z - z₀)) 2 volume =
        eLpNorm (fun x => g_mol n x - g_ext x) 2 volume := by
      intro n
      have hDiff_meas : AEStronglyMeasurable (fun x => g_mol n x - g_ext x) volume :=
        (hgm_cd n).continuous.aestronglyMeasurable.sub hg_ext_meas
      have hFun : (fun z => g_mol n (z - z₀) - g_ext (z - z₀)) =
          (fun x => g_mol n x - g_ext x) ∘ subZ₀ := by
        funext z
        simp [subZ₀, sub_eq_add_neg]
      rw [hFun]
      exact eLpNorm_comp_measurePreserving hDiff_meas hMP_sub
    have hg_ext_ae_U : (fun z => g_ext (z - z₀)) =ᵐ[volume.restrict U] (fun z => ψ z • f z) := by
      have hQ_ae : ∀ᵐ z ∂volume, z ∈ Q_in → ‖f z‖ ≤ B :=
        (ae_restrict_iff' hQ_open.measurableSet).mp hf_bd
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      filter_upwards [hQ_ae] with z hzQ hzU
      have hz2 : 0 < (z - z₀) 2 := by
        rw [PiLp.sub_apply, hz₀2, sub_zero]
        exact hU_pos hzU
      have hExt_eq : g_ext (z - z₀) = g_loc (z - z₀) :=
        hestenesExtend_eq_of_mem 0 g_loc hz2.le
      rw [hExt_eq]
      dsimp only [g_loc]
      by_cases hzB : z ∈ ball z₀ R_in
      · have hz_in_Q : z ∈ Q_in := ⟨hzB, hU_pos hzU⟩
        have hz_in_S : z - z₀ ∈ S_half :=
          ⟨hz2, mem_ball_zero_iff.mpr (by simpa [mem_ball, dist_eq_norm] using hzB)⟩
        have hz_bd : ‖f ((z - z₀) + z₀)‖ ≤ B := by
          rw [sub_add_cancel]
          exact hzQ hz_in_Q
        rw [ite_eq_left ⟨hz_in_S, hz_bd⟩, sub_add_cancel]
      · have hz_not_S : z - z₀ ∉ S_half := fun h =>
          hzB (by simpa [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp h.2)
        have hGe : R_in ≤ ‖z - z₀‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hzB)
        have hψ0 : ψ z = 0 := Function.notMem_support.mp (by
          rw [ψ.support_eq, mem_ball, dist_eq_norm]
          exact not_lt.mpr (hψ_out.le.trans hGe))
        rw [ite_eq_right (fun h => hz_not_S h.1), hψ0, zero_smul]
    have hLe_U : ∀ n, eLpNorm (fun z => f_mol n z - ψ z • f z) 2 (volume.restrict U) ≤
        eLpNorm (fun x => g_mol n x - g_ext x) 2 volume := by
      intro n
      have hCongr : (fun z => f_mol n z - ψ z • f z) =ᵐ[volume.restrict U]
          fun z => g_mol n (z - z₀) - g_ext (z - z₀) := by
        filter_upwards [hg_ext_ae_U] with z hz
        change g_mol n (z - z₀) - ψ z • f z = g_mol n (z - z₀) - g_ext (z - z₀)
        rw [hz]
      rw [eLpNorm_congr_ae hCongr]
      calc eLpNorm (fun z => g_mol n (z - z₀) - g_ext (z - z₀)) 2 (volume.restrict U)
        _ ≤ eLpNorm (fun z => g_mol n (z - z₀) - g_ext (z - z₀)) 2 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fun x => g_mol n x - g_ext x) 2 volume := hShift_eq n
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend_vol
      (fun _ => zero_le) hLe_U

lemma collar_mollify_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {z₀ : Cartesian} {R_in : ℝ} (hRin : 0 < R_in)
    {U : Set Cartesian} (hU_open : IsOpen U)
    {g : Cartesian → F} (hg_mem : MemLp g 2 (volume.restrict U))
    (hZero : ∀ z ∈ ball z₀ R_in ∩ {z | 0 < z 2}, g z = 0)
    (hU_pos : U ⊆ {z : Cartesian | 0 < z 2}) :
    ∃ (g_mol : ℕ → Cartesian → F),
      (∀ n, ContDiff ℝ ∞ (g_mol n)) ∧
      (∀ n, ∀ z ∈ ball z₀ (R_in / 2), g_mol n z = 0) ∧
      Tendsto (fun n => eLpNorm (fun z => g_mol n z - g z) 2 (volume.restrict U)) atTop (𝓝 0) := by
  let g_ext : Cartesian → F := U.indicator g
  have hg_ext_mem : MemLp g_ext 2 volume := by
    refine ⟨(aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr hg_mem.aestronglyMeasurable, ?_⟩
    simpa only [g_ext, eLpNorm_indicator_eq_eLpNorm_restrict hU_open.measurableSet] using hg_mem.2
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < R_in / 4 by positivity)
  have hN₀_le : ∀ n : ℕ, 1 / ((n : ℝ) + N₀ + 1) ≤ R_in / 4 := fun n => by
    have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) + N₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hN₀.le
  let g_mol : ℕ → Cartesian → F := fun n =>
    mollify volume (bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity)) g_ext
  refine ⟨g_mol, ?_, ?_, ?_⟩
  · intro n
    exact contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      (hg_ext_mem.locallyIntegrable (by norm_num))
  · intro n z hz
    let r_n : ℝ := 1 / ((n : ℝ) + N₀ + 1)
    have hr_n : 0 < r_n := by positivity
    rw [show g_mol n z = mollify volume (bumpKernel (E := Cartesian) r_n hr_n) g_ext z from rfl,
      mollify_bump_eq_translate_integral hr_n]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => show _ = (0 : F) from ?_)
    by_cases ht : r_n < ‖t‖
    · simp [bumpKernel_eq_zero_of_lt hr_n ht]
    · have ht_le : ‖t‖ ≤ R_in / 4 := (not_lt.mp ht).trans (hN₀_le n)
      by_cases hzt : z - t ∈ U
      · have hz_ball : z - t ∈ ball z₀ R_in ∩ {w | 0 < w 2} := by
          refine ⟨?_, hU_pos hzt⟩
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hSub_eq : z - t - z₀ = (z - z₀) - t := by abel
          rw [hSub_eq]
          calc ‖(z - z₀) - t‖ ≤ ‖z - z₀‖ + ‖t‖ := norm_sub_le _ _
            _ < R_in / 2 + R_in / 4 := add_lt_add_of_lt_of_le hz ht_le
            _ < R_in := by linarith
        simp [g_ext, indicator_of_mem hzt, hZero (z - t) hz_ball]
      · simp [g_ext, indicator_of_notMem hzt]
  · have hTend_vol : Tendsto (fun n => eLpNorm (fun z => g_mol n z - g_ext z) 2 volume) atTop (𝓝 0) := by
      refine ((tendsto_mollify_bump_L2 hg_ext_mem).comp (tendsto_add_atTop_nat N₀)).congr fun n => ?_
      have hKer : bumpKernel (E := Cartesian) (1 / (↑(n + N₀) + 1)) (by positivity) =
          bumpKernel (E := Cartesian) (1 / ((n : ℝ) + N₀ + 1)) (by positivity) := by
        congr 1; push_cast; ring
      dsimp only [Function.comp_apply, g_mol]
      rw [hKer]
    have hLe : ∀ n, eLpNorm (fun z => g_mol n z - g_ext z) 2 (volume.restrict U) ≤
        eLpNorm (fun z => g_mol n z - g_ext z) 2 volume :=
      fun n => eLpNorm_mono_measure (fun z => g_mol n z - g_ext z)
        (Measure.restrict_le_self (μ := volume) (s := U))
    have hTend_U : Tendsto (fun n => eLpNorm (fun z => g_mol n z - g_ext z) 2 (volume.restrict U))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend_vol (fun _ => zero_le) hLe
    refine hTend_U.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
    simp [g_ext, indicator_of_mem hz]

/-- Combined order-zero (`m = -1`) cap force approximation: combine single reflection and
mollification of the localized inner `L^∞` force with collar mollification of the outer `L²`
remainder to produce smooth cap forces uniformly bounded by `B` on `ball z₀ (r_core / 2)`
and converging in `L²(U)`. -/
lemma bounded_capForce_mollify_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_in r_core B : ℝ}
    (hRin : 0 < R_in) (hr_core : 0 < r_core) (hB : 0 ≤ B)
    {U : Set Cartesian} (hU_open : IsOpen U) (hU_pos : U ⊆ {z : Cartesian | 0 < z 2})
    {f_in g_out : Cartesian → F}
    (hf_meas : AEStronglyMeasurable f_in (volume.restrict (ball z₀ R_in ∩ {z | 0 < z 2})))
    (hf_bd : ∀ᵐ z ∂volume.restrict (ball z₀ R_in ∩ {z | 0 < z 2}), ‖f_in z‖ ≤ B)
    (ψ : ContDiffBump z₀) (hψ_out : ψ.rOut < R_in)
    (hg_mem : MemLp g_out 2 (volume.restrict U))
    (hg_zero : ∀ z ∈ ball z₀ r_core ∩ {z | 0 < z 2}, g_out z = 0) :
    ∃ (f_cap : ℕ → Cartesian → F),
      (∀ n, ContDiff ℝ ∞ (f_cap n)) ∧
      (∀ n, ∀ z ∈ ball z₀ (r_core / 2), ‖f_cap n z‖ ≤ B) ∧
      Tendsto (fun n => eLpNorm (fun z => f_cap n z - (ψ z • f_in z + g_out z)) 2
        (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨f_in_mol, hf_cd, _hf_cs, _hf_tsupp, hf_mol_bd, hf_tend⟩ :=
    hestenes_halfSpace_mollify_zero hz₀2 hRin hB hU_open hU_pos hf_meas hf_bd ψ hψ_out
  obtain ⟨g_out_mol, hg_cd, hg_mol_zero, hg_tend⟩ :=
    collar_mollify_zero hr_core hU_open hg_mem hg_zero hU_pos
  let f_cap : ℕ → Cartesian → F := fun n z => f_in_mol n z + g_out_mol n z
  refine ⟨f_cap, ?_, ?_, ?_⟩
  · intro n
    exact (hf_cd n).add (hg_cd n)
  · intro n z hz
    dsimp only [f_cap]
    rw [hg_mol_zero n z hz, add_zero]
    exact hf_mol_bd n z
  · have hEq_ind : (fun z => ψ z • f_in z) =
        (ball z₀ R_in).indicator (fun z => ψ z • f_in z) := by
      funext z
      by_cases hz : z ∈ ball z₀ R_in
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        have hGe : R_in ≤ dist z z₀ := not_lt.mp (by simpa [mem_ball] using hz)
        have hψ0 : ψ z = 0 := Function.notMem_support.mp (by
          rw [ψ.support_eq, mem_ball]
          exact not_lt.mpr (hψ_out.le.trans hGe))
        rw [hψ0, zero_smul]
    have hψf_meas : AEStronglyMeasurable (fun z => ψ z • f_in z) (volume.restrict U) := by
      rw [hEq_ind, aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet,
        Measure.restrict_restrict isOpen_ball.measurableSet]
      have hSub : ball z₀ R_in ∩ U ⊆ ball z₀ R_in ∩ {z : Cartesian | 0 < z 2} :=
        inter_subset_inter_right _ hU_pos
      exact ψ.continuous.aestronglyMeasurable.smul
        (hf_meas.mono_measure (Measure.restrict_mono hSub le_rfl))
    have hSum : ∀ n, eLpNorm (fun z => f_cap n z - (ψ z • f_in z + g_out z)) 2 (volume.restrict U) ≤
        eLpNorm (fun z => f_in_mol n z - ψ z • f_in z) 2 (volume.restrict U) +
          eLpNorm (fun z => g_out_mol n z - g_out z) 2 (volume.restrict U) := by
      intro n
      have hEq : (fun z => f_cap n z - (ψ z • f_in z + g_out z)) =
          fun z => (f_in_mol n z - ψ z • f_in z) + (g_out_mol n z - g_out z) := by
        funext z
        dsimp only [f_cap]
        abel
      rw [hEq]
      exact eLpNorm_add_fun_le
        ((hf_cd n).continuous.aestronglyMeasurable.sub hψf_meas)
        ((hg_cd n).continuous.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf_tend.add hg_tend) (fun _ => zero_le) hSum

/-- Pull back an order-zero `L^∞` force bound along the measure-preserving graph shear. -/
lemma bounded_force_order_zero_shear {a_ext : Transverse → ℝ} (ha_cont : Continuous a_ext)
    {Q₀ S : Set Cartesian} (hMaps : MapsTo (shear a_ext) S Q₀)
    {B : ℝ} {f : Cartesian → Cartesian}
    (hB : 0 ≤ B) (hf_meas : AEStronglyMeasurable f (volume.restrict Q₀))
    (hf_bd : ∀ᵐ y ∂volume.restrict Q₀, ‖f y‖ ≤ B) :
    0 ≤ B ∧ AEStronglyMeasurable (fun z => f (shear a_ext z)) (volume.restrict S) ∧
      (∀ᵐ z ∂volume.restrict S, ‖f (shear a_ext z)‖ ≤ B) := by
  let F := shearHomeoCont ha_cont
  let Ω := shear a_ext '' S
  have hΩ_sub : Ω ⊆ Q₀ := by
    rintro y ⟨z, hz, rfl⟩
    exact hMaps hz
  have hPre : shear a_ext ⁻¹' Ω = S := F.injective.preimage_image S
  have hEmb : MeasurableEmbedding (shear a_ext) := F.toMeasurableEquiv.measurableEmbedding
  have hMP : MeasurePreserving (shear a_ext) (volume.restrict S) (volume.restrict Ω) := by
    simpa only [hPre] using
      (measurePreserving_shear_cont ha_cont).restrict_preimage_emb hEmb Ω
  have hRest_le : volume.restrict Ω ≤ volume.restrict Q₀ :=
    Measure.restrict_mono hΩ_sub le_rfl
  exact ⟨hB,
    (hf_meas.mono_measure hRest_le).comp_quasiMeasurePreserving hMP.quasiMeasurePreserving,
    hMP.quasiMeasurePreserving.ae (ae_mono hRest_le hf_bd)⟩

/-- Transfer a continuous pointwise cap-force bound to the order-zero `L^∞` predicate on a
physical patch `Q` via a continuous map `T : Q → S`. -/
lemma bounded_force_order_zero_comp {Q S : Set Cartesian} (hQ : MeasurableSet Q)
    {B : ℝ} (hB : 0 ≤ B) {f : Cartesian → Cartesian} (hf_cont : Continuous f)
    (hf_bd : ∀ z ∈ S, ‖f z‖ ≤ B) {T : Cartesian → Cartesian} (hT_cont : Continuous T)
    (hMaps : MapsTo T Q S) :
    0 ≤ B ∧ AEStronglyMeasurable (fun x => f (T x)) (volume.restrict Q) ∧
      (∀ᵐ x ∂volume.restrict Q, ‖f (T x)‖ ≤ B) :=
  ⟨hB, (hf_cont.comp hT_cont).aestronglyMeasurable,
    ae_restrict_of_forall_mem hQ fun x hx => hf_bd (T x) (hMaps hx)⟩

lemma transverse_mollify {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} {R_in β : ℝ}
    (hRin : 0 < R_in) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ₀ : ContDiffBump (0 : Transverse)) (hψ_out : ψ₀.rOut < R_in) :
    ∃ C ≥ 0, ∀ (w₀ : Transverse) {b : Transverse → F} {B : ℝ},
      HolderData (ball w₀ R_in) b k β B →
      ∃ b_mol : ℕ → Transverse → F,
        (∀ n, ContDiff ℝ ∞ (b_mol n)) ∧
        (∀ n, HolderData (ball w₀ (R_in / 4)) (b_mol n) k β (C * B)) ∧
        TendstoUniformlyOn b_mol (fun w => recenterContDiffBump ψ₀ w₀ w • b w) atTop univ := by
  classical
  obtain ⟨B_ψ, hBψ_nn, J_ψ, M_ψ, H_ψ, hBψ_b, hBψ_s⟩ :=
    holderData_of_contDiff (E := Transverse) (F := ℝ) isOpen_ball isBounded_ball
      (convex_ball (0 : Transverse) R_in) ψ₀.contDiff k hβ₀.le hβ₁.le
  obtain ⟨C_bil, hCbil_nn, hBil⟩ := exists_closedPatchJets_bilinear (E := Transverse) k
  refine ⟨C_bil * 1 * B_ψ, by positivity, ?_⟩
  intro w₀ b B hb
  let ψ : ContDiffBump w₀ := recenterContDiffBump ψ₀ w₀
  have hSub_tr : ball (0 : Transverse) R_in ⊆ translatePreimage w₀ (ball w₀ R_in) := by
    intro w hw
    change w₀ + w ∈ ball w₀ R_in
    simpa [mem_ball, dist_eq_norm] using hw
  have hb_shift : HolderData (ball (0 : Transverse) R_in) (fun w => b (w + w₀)) k β B :=
    Lemma05CurvedFlattening.holderData_congr (fun w _ => congrArg b (add_comm w₀ w))
      (Lemma05CurvedFlattening.holderData_restrict isOpen_ball hSub_tr
        (Lemma05CurvedFlattening.holderData_translate w₀ hb))
  obtain ⟨J_bt, M_bt, H_bt, hB_bt, hS_bt⟩ := hb_shift
  obtain ⟨J_mul, M_mul, H_mul, hB_mul, hS_mul⟩ := hBil (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    1 zero_le_one (fun r v => by simp [norm_smul]) (convex_ball (0 : Transverse) R_in)
    J_ψ J_bt hβ₀.le hβ₁.le ⟨M_ψ, H_ψ, hBψ_b, hBψ_s⟩ ⟨M_bt, H_bt, hB_bt, hS_bt⟩
  let g_ext : Transverse → F := fun w => if w ∈ ball (0 : Transverse) R_in then ψ₀ w • b (w + w₀) else 0
  have hg_eq : EqOn (fun x => ((ContinuousLinearMap.lsmul ℝ ℝ) (ψ₀ x)) (b (x + w₀)))
      g_ext (ball (0 : Transverse) R_in) :=
    fun w hw => by dsimp only [g_ext]; split_ifs; rfl
  have hg_zero_out : ∀ w : Transverse, ψ₀.rOut ≤ ‖w‖ → g_ext w = 0 := by
    intro w hw
    dsimp only [g_ext]
    split_ifs with hwB
    · have hψ0 : ψ₀ w = 0 := Function.notMem_support.mp (by
        rw [ψ₀.support_eq, mem_ball_zero_iff]
        linarith)
      simp [hψ0]
    · rfl
  have hg_cd : ContDiff ℝ k g_ext := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < R_in
    · exact (J_mul.transfer hg_eq).contDiffOn.contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
    · have hLt : ψ₀.rOut < ‖w‖ := hψ_out.trans_le (not_lt.mp hw)
      have hOpen_out : IsOpen {y : Transverse | ψ₀.rOut < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hEv : g_ext =ᶠ[𝓝 w] 0 :=
        Eventually.mono (hOpen_out.mem_nhds hLt) fun y hy => hg_zero_out y (le_of_lt hy)
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hg_supp : HasCompactSupport g_ext :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Transverse) ψ₀.rOut)
      fun w hw => by
        rw [mem_closedBall_zero_iff]
        by_contra hGt
        exact hw (hg_zero_out w (le_of_lt (not_le.mp hGt)))
  have hHold_ball : HolderData (ball (0 : Transverse) R_in) g_ext k β (C_bil * 1 * B_ψ * B) :=
    ⟨J_mul.transfer hg_eq, M_mul, H_mul,
      ⟨hB_mul.M_nonneg, hB_mul.H_nonneg, fun m hm w hw => hB_mul.jet_le m hm w hw,
        fun w₁ hw₁ w₂ hw₂ hne => hB_mul.increment_le w₁ hw₁ w₂ hw₂ hne⟩, hS_mul⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < R_in / 4 by positivity)
  have hN₀_le : ∀ n : ℕ, 1 / ((n : ℝ) + N₀ + 1) ≤ R_in / 4 := fun n => by
    have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) + N₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hN₀.le
  let g_mol : ℕ → Transverse → F := fun n =>
    mollify volume (bumpKernel (E := Transverse) (1 / ((n : ℝ) + N₀ + 1)) (by positivity)) g_ext
  let b_mol : ℕ → Transverse → F := fun n w => g_mol n (w - w₀)
  have hHold_gmol : ∀ n, HolderData (ball (0 : Transverse) (R_in / 4)) (g_mol n) k β
      (C_bil * 1 * B_ψ * B) := fun n =>
    holderData_mollify_bump (by positivity) (by positivity) hβ₀ hg_cd
      (holderData_restrict hHold_ball isOpen_ball (ball_subset_ball (by
        have := hN₀_le n
        linarith)))
  have hHold_bmol : ∀ n, HolderData (ball w₀ (R_in / 4)) (b_mol n) k β
      (C_bil * 1 * B_ψ * B) := fun n =>
    Lemma05CurvedFlattening.holderData_translateSub_ball w₀ (by positivity) (hHold_gmol n)
  refine ⟨b_mol, ?_, hHold_bmol, ?_⟩
  · intro n
    have hgm : ContDiff ℝ ∞ (g_mol n) :=
      contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
        hg_cd.continuous.locallyIntegrable
    exact hgm.comp (contDiff_id.sub contDiff_const)
  · have hBase := tendsto_mollify_bump_uniform_of_compactSupport hg_cd.continuous hg_supp
    have hShift : Tendsto (fun n : ℕ => ⨆ w : Transverse, ‖g_mol n w - g_ext w‖) atTop (𝓝 0) := by
      refine (hBase.comp (tendsto_add_atTop_nat N₀)).congr fun n => ?_
      have hKer : bumpKernel (E := Transverse) (1 / (↑(n + N₀) + 1)) (by positivity) =
          bumpKernel (E := Transverse) (1 / ((n : ℝ) + N₀ + 1)) (by positivity) := by
        congr 1; push_cast; ring
      dsimp only [Function.comp_apply, g_mol]
      rw [hKer]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hShift ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w _ => ?_⟩
    have hgm_supp : HasCompactSupport (g_mol n) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (ψ₀.rOut + R_in / 4))
        (fun y hy => by
          have hSub := tsupport_mollify_bump_subset (r := 1 / ((n : ℝ) + N₀ + 1)) (by positivity)
            ψ₀.rOut_pos.le (f := g_ext) (fun z hz => hg_zero_out z hz.le) (subset_closure hy)
          rw [mem_closedBall_zero_iff] at hSub ⊢
          linarith [hN₀_le n])
    have hCont_n : Continuous (g_mol n) :=
      (contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
        hg_cd.continuous.locallyIntegrable).continuous
    have hBnd_g : BddAbove (range fun y : Transverse => ‖g_mol n y - g_ext y‖) := by
      obtain ⟨M_s, hM_s⟩ := ((hgm_supp.sub hg_supp).isCompact).bddAbove_image
        (hCont_n.sub hg_cd.continuous).norm.continuousOn
      refine ⟨max M_s 0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      by_cases hy : y ∈ tsupport (fun z => g_mol n z - g_ext z)
      · exact (hM_s (mem_image_of_mem _ hy)).trans (le_max_left _ _)
      · have hy0 : (fun z => g_mol n z - g_ext z) y = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z => g_mol n z - g_ext z) hy
        dsimp only at hy0
        change ‖g_mol n y - g_ext y‖ ≤ max M_s 0
        rw [hy0, norm_zero]
        exact le_max_right _ _
    have hLt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)] at hLt
    have hEq_w : g_ext (w - w₀) = ψ w • b w := by
      have hψ_eq : ψ w = ψ₀ (w - w₀) := by
        simpa only [sub_add_cancel] using recenterContDiffBump_add ψ₀ w₀ (w - w₀)
      by_cases hw : w - w₀ ∈ ball (0 : Transverse) R_in
      · dsimp only [g_ext]
        simp only [hw, ↓reduceIte, hψ_eq, sub_add_cancel]
      · have hw_out : ψ₀.rOut ≤ ‖w - w₀‖ :=
          hψ_out.le.trans (not_lt.mp (by simpa [mem_ball_zero_iff] using hw))
        have hψ0 : ψ₀ (w - w₀) = 0 := Function.notMem_support.mp (by
          rw [ψ₀.support_eq, mem_ball_zero_iff]
          linarith)
        rw [hg_zero_out (w - w₀) hw_out, hψ_eq, hψ0, zero_smul]
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖b_mol n w - ψ w • b w‖ = ‖g_mol n (w - w₀) - g_ext (w - w₀)‖ := by rw [hEq_w]
      _ ≤ ⨆ y : Transverse, ‖g_mol n y - g_ext y‖ := le_ciSup hBnd_g (w - w₀)
      _ < ε := hLt

private lemma finiteDimensional_cmm (m : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m => Cartesian) F) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearEquiv.symm.finiteDimensional
  | succ m ih =>
    have := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cartesian) F).toLinearEquiv.symm.finiteDimensional

private lemma exists_subseq_uniform_of_equi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {z₀ : Cartesian} {r_h B : ℝ} (_hr : 0 < r_h) (_hB : 0 ≤ B)
    {g_n : ℕ → Cartesian → Y} (hg_cont : ∀ n, ContinuousOn (g_n n) (closedBall z₀ r_h))
    (hg_bd : ∀ n, ∀ x ∈ closedBall z₀ r_h, ‖g_n n x‖ ≤ B)
    (hg_equi : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ closedBall z₀ r_h, ∀ y ∈ closedBall z₀ r_h,
      dist x y < δ → ‖g_n n x - g_n n y‖ < ε) :
    ∃ (φ : ℕ → ℕ) (g_lim : Cartesian → Y), StrictMono φ ∧ ContinuousOn g_lim (closedBall z₀ r_h) ∧
      TendstoUniformlyOn (fun n => g_n (φ n)) g_lim atTop (closedBall z₀ r_h) := by
  classical
  let K_sub := closedBall z₀ r_h
  have : CompactSpace K_sub := isCompact_iff_compactSpace.mp (isCompact_closedBall z₀ r_h)
  let pack (n : ℕ) : BoundedContinuousFunction K_sub Y :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K_sub => g_n n x, (hg_cont n).domRestrict⟩
  have hComp : IsCompact (closure (Set.range pack)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) B) (isCompact_closedBall 0 B)
      (Set.range pack)
    · rintro _ x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖g_n n ↑x‖ ≤ B
      exact hg_bd n x x.2
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hEq⟩ := hg_equi ε hε
      refine ⟨δ, hδ_pos, fun y hy p => ?_⟩
      obtain ⟨n, hn⟩ := p.2
      rw [← hn]
      change dist (g_n n x) (g_n n y) < ε
      rw [dist_eq_norm]
      exact hEq n x x.2 y y.2 (by simpa only [Subtype.dist_eq, dist_comm] using Metric.mem_ball.mp hy)
  obtain ⟨g_lim_b, _, φ, hφ, hTend_b⟩ :=
    hComp.tendsto_subseq (x := pack) (fun n => subset_closure (mem_range_self n))
  let g_lim : Cartesian → Y := fun x => if hx : x ∈ closedBall z₀ r_h then g_lim_b ⟨x, hx⟩ else 0
  have hUnif : TendstoUniformlyOn (fun n => g_n (φ n)) g_lim atTop (closedBall z₀ r_h) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTend_b ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    have hDist := (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt (hN n hn)
    dsimp only [g_lim, Function.comp_apply, pack, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] at hDist ⊢
    split_ifs
    rw [dist_comm]
    exact hDist
  have hCont_lim : ContinuousOn g_lim (closedBall z₀ r_h) :=
    hUnif.continuousOn (Eventually.of_forall fun n => hg_cont (φ n)).frequently
  exact ⟨φ, g_lim, hφ, hCont_lim, hUnif⟩

private lemma exists_subseq_iteratedFDeriv_uniform {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {z₀ : Cartesian} {r_h B : ℝ} (hr : 0 < r_h)
    (hB : 0 ≤ B) (k : ℕ) {f_n : ℕ → Cartesian → F} (hf_cd : ∀ n, ContDiff ℝ k (f_n n))
    (hJet_bd : ∀ n, ∀ j ≤ k, ∀ x ∈ closedBall z₀ r_h, ‖iteratedFDeriv ℝ j (f_n n) x‖ ≤ B)
    (hJet_equi : ∀ j ≤ k, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ closedBall z₀ r_h, ∀ y ∈ closedBall z₀ r_h,
      dist x y < δ → ‖iteratedFDeriv ℝ j (f_n n) x - iteratedFDeriv ℝ j (f_n n) y‖ < ε) :
    ∀ m ≤ k, ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j ≤ m, ∃ g : Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F,
        ContinuousOn g (closedBall z₀ r_h) ∧
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (f_n (φ n))) g atTop (closedBall z₀ r_h) := by
  intro m hm
  induction m with
  | zero =>
    have := finiteDimensional_cmm 0 F
    obtain ⟨φ, g₀, hφ, hCont0, hUnif0⟩ := exists_subseq_uniform_of_equi hr hB
      (fun n => ((hf_cd n).continuous_iteratedFDeriv (by simp)).continuousOn)
      (fun n x hx => hJet_bd n 0 (Nat.zero_le _) x hx)
      (hJet_equi 0 (Nat.zero_le _))
    refine ⟨φ, hφ, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨g₀, hCont0, hUnif0⟩
  | succ m ih =>
    obtain ⟨φ₁, hφ₁, hPrev⟩ := ih (Nat.le_of_succ_le hm)
    have := finiteDimensional_cmm (m + 1) F
    obtain ⟨φ₂, g_m1, hφ₂, hCont_m1, hUnif_m1⟩ := exists_subseq_uniform_of_equi hr hB
      (fun n => ((hf_cd (φ₁ n)).continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousOn)
      (fun n x hx => hJet_bd (φ₁ n) (m + 1) hm x hx)
      (fun ε hε => by
        obtain ⟨δ, hδ, hEq⟩ := hJet_equi (m + 1) hm ε hε
        exact ⟨δ, hδ, fun n => hEq (φ₁ n)⟩)
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun j hj => ?_⟩
    by_cases hj_le : j ≤ m
    · obtain ⟨g_j, hCont_j, hUnif_j⟩ := hPrev j hj_le
      refine ⟨g_j, hCont_j, ?_⟩
      rw [Metric.tendstoUniformlyOn_iff] at hUnif_j ⊢
      exact fun ε hε => hφ₂.tendsto_atTop.eventually (hUnif_j ε hε)
    · obtain rfl : j = m + 1 := by omega
      exact ⟨g_m1, hCont_m1, hUnif_m1⟩

private lemma holderData_subseq_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {z₀ : Cartesian} {r_h β B : ℝ} (hr : 0 < r_h)
    (hβ₀ : 0 < β) (_hβ₁ : β < 1) (hB : 0 ≤ B)
    (k : ℕ) {f_n : ℕ → Cartesian → F}
    (hf_cd : ∀ n, ContDiff ℝ k (f_n n))
    (hf_hold : ∀ n, HolderData (ball z₀ r_h) (f_n n) k β B) :
    ∃ (φ : ℕ → ℕ) (f_lim : Cartesian → F), StrictMono φ ∧
      ContDiffOn ℝ k f_lim (ball z₀ r_h) ∧
      HolderData (ball z₀ r_h) f_lim k β B ∧
      TendstoUniformlyOn (fun n => f_n (φ n)) f_lim atTop (closedBall z₀ r_h) := by
  classical
  let packB (n : ℕ) : Fin (k + 2) → ℝ := fun i =>
    let M := Classical.choose (Classical.choose_spec (hf_hold n))
    let H := Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold n)))
    if _hi : i.1 ≤ k then M i.1 else H
  have hPack_mem : ∀ n, packB n ∈ Set.pi univ (fun _ : Fin (k + 2) => Icc (0 : ℝ) B) := by
    intro n i _
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold n)))
    have hBound := hSpec.1
    have hSum := hSpec.2
    let M := Classical.choose (Classical.choose_spec (hf_hold n))
    let H := Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold n)))
    have hSumM : ∑ j ∈ Finset.range (k + 1), M j + H ≤ B := hSum
    dsimp only [packB]
    split_ifs with hi
    · refine ⟨hBound.M_nonneg i.1 hi, ?_⟩
      have hMi : M i.1 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
        Finset.single_le_sum (fun j hj => hBound.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      linarith [hBound.H_nonneg]
    · refine ⟨hBound.H_nonneg, ?_⟩
      have hM_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
        Finset.sum_nonneg fun j hj => hBound.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      linarith
  have hComp_box : IsCompact (Set.pi univ (fun _ : Fin (k + 2) => Icc (0 : ℝ) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b_lim, hb_mem, φ₀, hφ₀, hTend_b⟩ := hComp_box.tendsto_subseq hPack_mem
  let M_lim : ℕ → ℝ := fun m => if _hm : m ≤ k then b_lim ⟨m, Nat.lt_succ_of_le (Nat.le_succ_of_le _hm)⟩ else 0
  let H_lim : ℝ := b_lim ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
  have hAgree_n : ∀ n, ∀ m ≤ k, ∀ x ∈ closedBall z₀ r_h,
      iteratedFDeriv ℝ m (f_n n) x = (Classical.choose (hf_hold n)).jet m x := by
    intro n m hm x hx
    let J := Classical.choose (hf_hold n)
    by_cases hxB : x ∈ ball z₀ r_h
    · rw [J.agree m hm hxB]
      exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
        ((hf_cd n).contDiffAt.of_le (by exact_mod_cast hm)) hxB).symm
    · have hLim : Tendsto (fun t : ℕ => z₀ + (1 - 1 / ((t : ℝ) + 2)) • (x - z₀)) atTop (𝓝 x) := by
        have h1 : Tendsto (fun t : ℕ => 1 - 1 / ((t : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using (tendsto_const_nhds (x := z₀)).add (h1.smul_const (x - z₀))
      have hEv : ∀ᶠ t : ℕ in atTop, z₀ + (1 - 1 / ((t : ℝ) + 2)) • (x - z₀) ∈ ball z₀ r_h := by
        refine Eventually.of_forall fun t => ?_
        have h1t_nn : 0 ≤ 1 - 1 / ((t : ℝ) + 2) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
        have hlt1 : 1 - 1 / ((t : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((t : ℝ) + 2) by positivity]
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1t_nn]
        calc (1 - 1 / ((t : ℝ) + 2)) * ‖x - z₀‖ ≤ (1 - 1 / ((t : ℝ) + 2)) * r_h :=
            mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h1t_nn
          _ < 1 * r_h := mul_lt_mul_of_pos_right hlt1 hr
          _ = r_h := one_mul _
      have hLHS : Tendsto (fun t : ℕ => iteratedFDeriv ℝ m (f_n n) (z₀ + (1 - 1 / ((t : ℝ) + 2)) • (x - z₀)))
          atTop (𝓝 (iteratedFDeriv ℝ m (f_n n) x)) :=
        (((hf_cd n).continuous_iteratedFDeriv (by exact_mod_cast hm)).tendsto x).comp hLim
      have hRHS : Tendsto (fun t : ℕ => J.jet m (z₀ + (1 - 1 / ((t : ℝ) + 2)) • (x - z₀)))
          atTop (𝓝 (J.jet m x)) := by
        have hJC := (J.continuous m hm x (by rw [closure_ball _ hr.ne']; exact hx)).tendsto
        refine hJC.comp (tendsto_nhdsWithin_iff.mpr ⟨hLim, hEv.mono fun _ ht => subset_closure ht⟩)
      refine tendsto_nhds_unique hLHS (hRHS.congr' (hEv.mono fun t ht => ?_))
      rw [J.agree m hm ht]
      exact iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
        ((hf_cd n).contDiffAt.of_le (by exact_mod_cast hm)) ht
  have hJet_bd : ∀ n, ∀ j ≤ k, ∀ x ∈ closedBall z₀ r_h, ‖iteratedFDeriv ℝ j (f_n n) x‖ ≤ B := by
    intro n j hj x hx
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold n)))
    rw [hAgree_n n j hj x hx]
    have hJet := hSpec.1.jet_le j hj x (by rw [closure_ball _ hr.ne']; exact hx)
    have hM_le : Classical.choose (Classical.choose_spec (hf_hold n)) j ≤ B := by
      have := hPack_mem n ⟨j, by omega⟩ (mem_univ _)
      simpa only [packB, hj, ↓reduceDIte] using this.2
    exact hJet.trans hM_le
  have hJet_equi : ∀ j ≤ k, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ closedBall z₀ r_h, ∀ y ∈ closedBall z₀ r_h,
      dist x y < δ → ‖iteratedFDeriv ℝ j (f_n n) x - iteratedFDeriv ℝ j (f_n n) y‖ < ε := by
    intro j hj ε hε
    by_cases hjk : j = k
    · subst hjk
      have hBp : 0 < B + 1 := by positivity
      let δ : ℝ := (ε / (B + 1)) ^ (1 / β)
      refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε hBp) _, fun n x hx y hy hxy => ?_⟩
      by_cases heq : x = y
      · subst heq; simpa using hε
      · have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold n)))
        rw [hAgree_n n j le_rfl x hx, hAgree_n n j le_rfl y hy]
        have hInc := hSpec.1.increment_le x (by rw [closure_ball _ hr.ne']; exact hx) y
          (by rw [closure_ball _ hr.ne']; exact hy) heq
        have hH_le : Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold n))) ≤ B := by
          have := hPack_mem n ⟨j + 1, Nat.lt_succ_self _⟩ (mem_univ _)
          have hNot : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
          simpa only [packB, hNot, ↓reduceDIte] using this.2
        calc ‖(Classical.choose (hf_hold n)).jet j x - (Classical.choose (hf_hold n)).jet j y‖
          _ ≤ B * dist x y ^ β := hInc.trans (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
          _ ≤ B * δ ^ β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy.le hβ₀.le) hB
          _ = B * (ε / (B + 1)) := by
              congr 1; rw [← Real.rpow_mul (div_pos hε hBp).le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
          _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε hBp)
          _ = ε := by field_simp [hBp.ne']
    · have hj_lt : j + 1 ≤ k := Nat.lt_of_le_of_ne hj hjk
      have hBp : 0 < B + 1 := by positivity
      refine ⟨ε / (B + 1), div_pos hε hBp, fun n x hx y hy hxy => ?_⟩
      have hDiff : ∀ z ∈ closedBall z₀ r_h, DifferentiableAt ℝ (iteratedFDeriv ℝ j (f_n n)) z :=
        fun z _ => (hf_cd n).differentiable_iteratedFDeriv (by exact_mod_cast hj_lt) z
      have hDerivBd : ∀ z ∈ closedBall z₀ r_h, ‖fderiv ℝ (iteratedFDeriv ℝ j (f_n n)) z‖ ≤ B := by
        intro z hz
        have hEq := congrArg (fun L => L z)
          (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f_n n) (n := j))
        dsimp only [Function.comp_apply] at hEq
        have hFeq : fderiv ℝ (iteratedFDeriv ℝ j (f_n n)) z =
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
              (iteratedFDeriv ℝ (j + 1) (f_n n) z) := by
          rw [hEq, LinearIsometryEquiv.apply_symm_apply]
        rw [hFeq, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F).norm_map]
        exact hJet_bd n (j + 1) hj_lt z hz
      have hMV := (convex_closedBall z₀ r_h).norm_image_sub_le_of_norm_fderiv_le hDiff hDerivBd hy hx
      calc ‖iteratedFDeriv ℝ j (f_n n) x - iteratedFDeriv ℝ j (f_n n) y‖
        _ ≤ B * ‖x - y‖ := hMV
        _ = B * dist x y := by rw [dist_eq_norm]
        _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hxy.le hB
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε hBp)
        _ = ε := by field_simp [hBp.ne']
  obtain ⟨φ_sub, hφ_sub, hUnif_all⟩ := exists_subseq_iteratedFDeriv_uniform hr hB k
    (fun n => hf_cd (φ₀ n))
    (fun n => hJet_bd (φ₀ n))
    (fun j hj ε hε => by
      obtain ⟨δ, hδ, hEq⟩ := hJet_equi j hj ε hε
      exact ⟨δ, hδ, fun n => hEq (φ₀ n)⟩)
    k le_rfl
  let φ : ℕ → ℕ := φ₀ ∘ φ_sub
  have hφ : StrictMono φ := hφ₀.comp hφ_sub
  let g (j : ℕ) (hj : j ≤ k) : Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F :=
    Classical.choose (hUnif_all j hj)
  have hg_cont : ∀ j (hj : j ≤ k), ContinuousOn (g j hj) (closedBall z₀ r_h) :=
    fun j hj => (Classical.choose_spec (hUnif_all j hj)).1
  have hg_unif : ∀ j (hj : j ≤ k), TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (f_n (φ n)))
      (g j hj) atTop (closedBall z₀ r_h) :=
    fun j hj => (Classical.choose_spec (hUnif_all j hj)).2
  let f_lim : Cartesian → F := fun x => (g 0 (Nat.zero_le k)) x Fin.elim0
  have hf_unif : TendstoUniformlyOn (fun n => f_n (φ n)) f_lim atTop (closedBall z₀ r_h) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.mp (hg_unif 0 (Nat.zero_le k))) ε hε).mono fun n hn x hx => ?_
    have hDist := hn x hx
    have hEq0 : dist (f_lim x) (f_n (φ n) x) = dist (g 0 (Nat.zero_le k) x) (iteratedFDeriv ℝ 0 (f_n (φ n)) x) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hEv1 : f_lim x = (continuousMultilinearCurryFin0 ℝ Cartesian F) (g 0 (Nat.zero_le k) x) := by
        dsimp only [f_lim, continuousMultilinearCurryFin0_apply]
        exact congrArg (g 0 (Nat.zero_le k) x) (Subsingleton.elim Fin.elim0 0)
      have hEv2 : f_n (φ n) x = (continuousMultilinearCurryFin0 ℝ Cartesian F) (iteratedFDeriv ℝ 0 (f_n (φ n)) x) := by
        simp [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
      rw [hEv1, hEv2, ← map_sub]
      exact (continuousMultilinearCurryFin0 ℝ Cartesian F).norm_map _
    rwa [hEq0]
  have hDiff_step : ∀ j (hj : j + 1 ≤ k), ∀ x ∈ ball z₀ r_h,
      HasFDerivAt (g j (Nat.le_of_succ_le hj))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F) (g (j + 1) hj x)) x := by
    intro j hj x hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
    have hEq_fun : ∀ n z, fderiv ℝ (iteratedFDeriv ℝ j (f_n (φ n))) z =
        L (iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z) := by
      intro n z
      have hSucc := congrArg (fun fn => fn z)
        (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f_n (φ n)) (n := j))
      dsimp only [Function.comp_apply] at hSucc
      rw [hSucc, L.apply_symm_apply]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ₁ : 0 < r_h - dist x z₀ := sub_pos.mpr (mem_ball.mp hx)
    have hCont_next : ContinuousAt (g (j + 1) hj) x :=
      ((hg_cont (j + 1) hj).mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hx)
    obtain ⟨δ₂, hδ₂, hOsc⟩ := Metric.continuousAt_iff.mp hCont_next (ε / 4) (by positivity)
    let δ : ℝ := min (r_h - dist x z₀) δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy => ?_
    have hy_norm : ‖y‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
    have hSub_cl : closedBall x ‖y‖ ⊆ ball z₀ r_h := fun z hz => by
      rw [mem_ball]
      have h1 : dist z z₀ ≤ dist z x + dist x z₀ := dist_triangle z x z₀
      have h2 : dist z x ≤ ‖y‖ := mem_closedBall.mp hz
      linarith [min_le_left (r_h - dist x z₀) δ₂]
    have hSub_osc : closedBall x ‖y‖ ⊆ ball x δ₂ := fun z hz => by
      rw [mem_ball]
      have h2 : dist z x ≤ ‖y‖ := mem_closedBall.mp hz
      linarith [min_le_right (r_h - dist x z₀) δ₂]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hg_unif (j + 1) hj) (ε / 4) (by positivity))
    have hN_est : ∀ n ≥ N, ‖(iteratedFDeriv ℝ j (f_n (φ n)) (x + y) - iteratedFDeriv ℝ j (f_n (φ n)) x) -
        (L (g (j + 1) hj x)) y‖ ≤ (ε / 2) * ‖y‖ := by
      intro n hn
      let ψ_n : Cartesian → Cartesian [×j]→L[ℝ] F :=
        fun z => iteratedFDeriv ℝ j (f_n (φ n)) z - (L (g (j + 1) hj x)) z
      have hDiff_ψ : ∀ z ∈ closedBall x ‖y‖,
          HasFDerivAt ψ_n (L (iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z - g (j + 1) hj x)) z := by
        intro z _
        have hD1 : HasFDerivAt (iteratedFDeriv ℝ j (f_n (φ n))) (L (iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z)) z := by
          rw [← hEq_fun n z]
          exact ((hf_cd (φ n)).differentiable_iteratedFDeriv
            (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj) z).hasFDerivAt
        have hD2 := (L (g (j + 1) hj x)).hasFDerivAt (x := z)
        rw [L.map_sub]
        exact hD1.sub hD2
      have hDeriv_bd : ∀ z ∈ closedBall x ‖y‖, ‖fderiv ℝ ψ_n z‖ ≤ ε / 2 := by
        intro z hz
        rw [(hDiff_ψ z hz).fderiv, L.norm_map]
        have h1 : ‖iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z - g (j + 1) hj z‖ < ε / 4 := by
          rw [← dist_eq_norm, dist_comm]
          exact hN n hn z (ball_subset_closedBall (hSub_cl hz))
        have h2 : ‖g (j + 1) hj z - g (j + 1) hj x‖ < ε / 4 := by
          rw [← dist_eq_norm]
          exact hOsc (mem_ball.mp (hSub_osc hz))
        calc ‖iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z - g (j + 1) hj x‖
          _ ≤ ‖iteratedFDeriv ℝ (j + 1) (f_n (φ n)) z - g (j + 1) hj z‖ +
              ‖g (j + 1) hj z - g (j + 1) hj x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add h1.le h2.le
          _ = ε / 2 := by ring
      have hx_ball : x ∈ closedBall x ‖y‖ := mem_closedBall_self (norm_nonneg y)
      have hxy_ball : x + y ∈ closedBall x ‖y‖ := by simp [mem_closedBall, dist_eq_norm]
      have hMV := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hDiff_ψ z hz).differentiableAt) hDeriv_bd hx_ball hxy_ball
      have hEq_ψ : ψ_n (x + y) - ψ_n x =
          (iteratedFDeriv ℝ j (f_n (φ n)) (x + y) - iteratedFDeriv ℝ j (f_n (φ n)) x) -
            (L (g (j + 1) hj x)) y := by
        dsimp only [ψ_n]
        rw [map_add]
        abel
      calc ‖(iteratedFDeriv ℝ j (f_n (φ n)) (x + y) - iteratedFDeriv ℝ j (f_n (φ n)) x) -
            (L (g (j + 1) hj x)) y‖
        _ = ‖ψ_n (x + y) - ψ_n x‖ := by rw [hEq_ψ]
        _ ≤ (ε / 2) * ‖(x + y) - x‖ := hMV
        _ = (ε / 2) * ‖y‖ := by rw [add_sub_cancel_left]
    have hLim_LHS : Tendsto (fun n => ‖(iteratedFDeriv ℝ j (f_n (φ n)) (x + y) - iteratedFDeriv ℝ j (f_n (φ n)) x) -
        (L (g (j + 1) hj x)) y‖) atTop
        (𝓝 ‖(g j (Nat.le_of_succ_le hj) (x + y) - g j (Nat.le_of_succ_le hj) x) - (L (g (j + 1) hj x)) y‖) := by
      have hx_cl : x ∈ closedBall z₀ r_h := ball_subset_closedBall hx
      have hxy_cl : x + y ∈ closedBall z₀ r_h :=
        ball_subset_closedBall (hSub_cl (by simp [mem_closedBall, dist_eq_norm]))
      exact (continuous_norm.continuousAt.tendsto).comp
        ((((hg_unif j (Nat.le_of_succ_le hj)).tendsto_at hxy_cl).sub
          ((hg_unif j (Nat.le_of_succ_le hj)).tendsto_at hx_cl)).sub_const _)
    have hHalf_le : ‖g j (Nat.le_of_succ_le hj) (x + y) - g j (Nat.le_of_succ_le hj) x -
        (L (g (j + 1) hj x)) y‖ ≤ (ε / 2) * ‖y‖ :=
      le_of_tendsto hLim_LHS (Filter.eventually_atTop.mpr ⟨N, hN_est⟩)
    exact hHalf_le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
  have hIter_eq : ∀ j (hj : j ≤ k), ∀ x ∈ ball z₀ r_h,
      iteratedFDerivWithin ℝ j f_lim (ball z₀ r_h) x = g j hj x := by
    intro j hj
    induction j with
    | zero =>
      intro x hx
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hv
      simp [iteratedFDerivWithin_zero_apply, f_lim]
    | succ j ih =>
      intro x hx
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      have hHasD := (hDiff_step j hj x hx).hasFDerivWithinAt (s := ball z₀ r_h)
      have hNear : EqOn (iteratedFDerivWithin ℝ j f_lim (ball z₀ r_h)) (g j (Nat.le_of_succ_le hj)) (ball z₀ r_h) :=
        fun y hy => ih (Nat.le_of_succ_le hj) y hy
      have hHasD' := hHasD.congr (fun y hy => hNear hy) (hNear hx)
      have hF_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ j f_lim (ball z₀ r_h)) (ball z₀ r_h) x =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F) (g (j + 1) hj x) :=
        hHasD'.fderivWithin (isOpen_ball.uniqueDiffWithinAt hx)
      dsimp only [Function.comp_apply]
      rw [hF_eq]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F).symm_apply_apply _
  have hg_cd : ∀ d ≤ k, ∀ (j : ℕ) (hj : j + d ≤ k), ∀ x ∈ ball z₀ r_h,
      ContDiffAt ℝ d (g j (Nat.le_trans (Nat.le_add_right j d) hj)) x := by
    intro d
    induction d with
    | zero =>
      intro _ j hj x hx
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨ball z₀ r_h, isOpen_ball.mem_nhds hx,
        (hg_cont j (Nat.le_trans (Nat.le_add_right j 0) hj)).mono ball_subset_closedBall⟩
    | succ d ih =>
      intro hd_le j hjd x hx
      have hj : j ≤ k := by omega
      change ContDiffAt ℝ ((d : WithTop ℕ∞) + 1) (g j hj) x
      rw [contDiffAt_succ_iff_hasFDerivAt]
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
      refine ⟨fun y => L (g (j + 1) (by omega) y), ?_, ?_⟩
      · exact ⟨ball z₀ r_h, isOpen_ball.mem_nhds hx, fun y hy => hDiff_step j (by omega) y hy⟩
      · have hCD_next : ContDiffAt ℝ d (g (j + 1) (Nat.le_trans (Nat.le_add_right (j + 1) d) (by omega))) x :=
          ih (Nat.le_of_succ_le hd_le) (j + 1) (by omega) x hx
        have hB_L : IsBoundedLinearMap ℝ (fun u : Cartesian [×j + 1]→L[ℝ] F => L u) :=
          { map_add := L.map_add
            map_smul := L.map_smul
            bound := ⟨1, zero_lt_one, fun u => by rw [one_mul, L.norm_map]⟩ }
        exact hB_L.contDiff.contDiffAt.comp x hCD_next
  have hCD_lim : ContDiffOn ℝ k f_lim (ball z₀ r_h) := by
    rw [isOpen_ball.contDiffOn_iff]
    intro x hx
    have hCD0 : ContDiffAt ℝ k (g 0 (Nat.zero_le k)) x := hg_cd k le_rfl 0 (by omega) x hx
    let e0 := continuousMultilinearCurryFin0 ℝ Cartesian F
    have hf_eq : f_lim = fun y => e0 (g 0 (Nat.zero_le k) y) := by
      ext y; exact congrArg (g 0 (Nat.zero_le k) y) (Subsingleton.elim Fin.elim0 0)
    rw [hf_eq]
    have hB_e0 : IsBoundedLinearMap ℝ (fun u : Cartesian [×0]→L[ℝ] F => e0 u) :=
      { map_add := e0.map_add
        map_smul := e0.map_smul
        bound := ⟨1, zero_lt_one, fun u => by rw [one_mul, e0.norm_map]⟩ }
    exact hB_e0.contDiff.contDiffAt.comp x hCD0
  let J_lim : ClosedPatchJets (ball z₀ r_h) f_lim k :=
    { isOpen := isOpen_ball
      contDiffOn := hCD_lim
      jet := fun m => if hm : m ≤ k then g m hm else 0
      agree := fun m hm x hx => by
        simp only [hm, ↓reduceDIte]
        exact (hIter_eq m hm x hx).symm
      continuous := fun m hm => by
        simp only [hm, ↓reduceDIte]
        rw [closure_ball _ hr.ne']
        exact hg_cont m hm }
  have hBound_lim : J_lim.HolderBound β M_lim H_lim := by
    have hM_lim_nn : ∀ m ≤ k, 0 ≤ M_lim m := by
      intro m hm
      have hMem := hb_mem ⟨m, by omega⟩ (mem_univ _)
      simpa only [M_lim, hm, ↓reduceDIte] using hMem.1
    have hH_lim_nn : 0 ≤ H_lim := (hb_mem ⟨k + 1, Nat.lt_succ_self _⟩ (mem_univ _)).1
    refine ⟨hM_lim_nn, hH_lim_nn, ?_, ?_⟩
    · intro m hm x hx
      rw [closure_ball _ hr.ne'] at hx
      have hJet_eq : J_lim.jet m x = g m hm x := by simp [J_lim, hm]
      rw [hJet_eq]
      have hLHS : Tendsto (fun n => ‖iteratedFDeriv ℝ m (f_n (φ n)) x‖) atTop (𝓝 ‖g m hm x‖) :=
        (continuous_norm.continuousAt.tendsto).comp ((hg_unif m hm).tendsto_at hx)
      have hRHS : Tendsto (fun n => Classical.choose (Classical.choose_spec (hf_hold (φ n))) m)
          atTop (𝓝 (M_lim m)) := by
        have hEv := (continuous_apply ⟨m, by omega⟩).continuousAt.tendsto.comp
          (hTend_b.comp hφ_sub.tendsto_atTop)
        have hM_eq : M_lim m = b_lim ⟨m, by omega⟩ := by simp [M_lim, hm]
        rw [hM_eq]
        refine hEv.congr fun n => ?_
        simp [Function.comp_apply, packB, hm]
      refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n => ?_)
      dsimp only
      have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n))))
      rw [hAgree_n (φ n) m hm x hx]
      exact hSpec.1.jet_le m hm x (by rw [closure_ball _ hr.ne']; exact hx)
    · intro x hx y hy heq
      rw [closure_ball _ hr.ne'] at hx hy
      have hJet_eq : ∀ z, J_lim.jet k z = g k le_rfl z := fun z => by simp [J_lim]
      rw [hJet_eq x, hJet_eq y]
      have hLHS : Tendsto (fun n => ‖iteratedFDeriv ℝ k (f_n (φ n)) x - iteratedFDeriv ℝ k (f_n (φ n)) y‖)
          atTop (𝓝 ‖g k le_rfl x - g k le_rfl y‖) :=
        (continuous_norm.continuousAt.tendsto).comp
          (((hg_unif k le_rfl).tendsto_at hx).sub ((hg_unif k le_rfl).tendsto_at hy))
      have hRHS : Tendsto (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n)))) *
          dist x y ^ β) atTop (𝓝 (H_lim * dist x y ^ β)) := by
        have hEv := (continuous_apply ⟨k + 1, Nat.lt_succ_self _⟩).continuousAt.tendsto.comp
          (hTend_b.comp hφ_sub.tendsto_atTop)
        have hNot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        have hEv' : Tendsto (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n)))))
            atTop (𝓝 H_lim) := by
          refine hEv.congr fun n => ?_
          simp [Function.comp_apply, packB, hNot]
        exact hEv'.mul_const _
      refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n => ?_)
      dsimp only
      have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n))))
      rw [hAgree_n (φ n) k le_rfl x hx, hAgree_n (φ n) k le_rfl y hy]
      exact hSpec.1.increment_le x (by rw [closure_ball _ hr.ne']; exact hx) y
        (by rw [closure_ball _ hr.ne']; exact hy) heq
  have hSum_lim : ∑ m ∈ Finset.range (k + 1), M_lim m + H_lim ≤ B := by
    have hTend_sum : Tendsto (fun n =>
        ∑ m ∈ Finset.range (k + 1), Classical.choose (Classical.choose_spec (hf_hold (φ n))) m +
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n)))))
        atTop (𝓝 (∑ m ∈ Finset.range (k + 1), M_lim m + H_lim)) := by
      refine Tendsto.add (tendsto_finsetSum _ fun m hm => ?_) ?_
      · have hm_k : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hEv := (continuous_apply ⟨m, by omega⟩).continuousAt.tendsto.comp
          (hTend_b.comp hφ_sub.tendsto_atTop)
        have hM_eq : M_lim m = b_lim ⟨m, by omega⟩ := by simp [M_lim, hm_k]
        rw [hM_eq]
        refine hEv.congr fun n => ?_
        simp [Function.comp_apply, packB, hm_k]
      · have hEv := (continuous_apply ⟨k + 1, Nat.lt_succ_self _⟩).continuousAt.tendsto.comp
          (hTend_b.comp hφ_sub.tendsto_atTop)
        have hNot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        refine hEv.congr fun n => ?_
        simp [Function.comp_apply, packB, hNot]
    exact le_of_tendsto hTend_sum (Eventually.of_forall fun n =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_hold (φ n))))).2)
  exact ⟨φ, f_lim, hφ, hCD_lim, ⟨J_lim, M_lim, H_lim, hBound_lim, hSum_lim⟩, hf_unif⟩

/-- Uniform Hölder compactness on concentric half-balls: given `0 < r < R`, `β ∈ (0, 1)`, and
`k : ℕ`, there exists a constant `C ≥ 0` chosen before the fields such that any sequence `f_n`
with uniform `HolderData` budget `B` on `halfSpace ∩ ball 0 R` has a subsequence converging
uniformly on `halfSpace ∩ ball 0 r` to a limit `f_lim` with `HolderData` budget `C * B` on
`halfSpace ∩ ball 0 r`. -/
lemma halfBall_holderData_subseq_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f_n : ℕ → Cartesian → F} {B : ℝ},
        (∀ n, HolderData (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R)
          (f_n n) k β B) →
        ∃ (φ : ℕ → ℕ) (f_lim : Cartesian → F), StrictMono φ ∧
          HolderData (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r)
            f_lim k β (C * B) ∧
          TendstoUniformlyOn (fun n => f_n (φ n)) f_lim atTop
            (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r) := by
  classical
  let S_R : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R
  let S_r : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r
  have hR_pos : 0 < R := hr.trans hrR
  let r_mid : ℝ := (r + R) / 2
  have hrm_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hr_rm : r < r_mid := by dsimp [r_mid]; linarith
  have hrm_R : r_mid < R := by dsimp [r_mid]; linarith
  have hSR_open : IsOpen S_R :=
    Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hSr_open : IsOpen S_r :=
    Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hSR_bnd : Bornology.IsBounded S_R := isBounded_ball.subset inter_subset_right
  have hSR_conv : Convex ℝ S_R := Lemma05CurvedFlattening.convex_flatQ R
  let χ : ContDiffBump (0 : Cartesian) := ⟨r, r_mid, hr, hr_rm⟩
  have hχ_cd : ContDiff ℝ ∞ (fun x : Cartesian => χ x) := χ.contDiff
  obtain ⟨C_s, hCs_nn, hSmul⟩ :=
    holderData_smul_contDiff (F := F) (k := k) hβ₀.le hβ₁.le hSR_open hSR_bnd hSR_conv hχ_cd
  obtain ⟨C_ext, hCext_nn, hExt⟩ :=
    hestenesPatchExtend_contDiff_holder_uniform (F := F) k hR_pos hrm_pos hrm_R hβ₀ hβ₁
  refine ⟨C_ext * C_s, mul_nonneg hCext_nn hCs_nn, ?_⟩
  intro f_n B hf_hold
  have hB_nn : 0 ≤ B := by
    obtain ⟨_, hBud₀⟩ := hf_hold 0
    exact holderBudget_nonneg hBud₀
  have hg_hold : ∀ n, ∃ J : ClosedPatchJets S_R (fun x => χ x • f_n n x) k,
      HolderBudget J β (C_s * B) :=
    fun n => hSmul (hf_hold n)
  choose J_n hBud_n using hg_hold
  have hg_supp : ∀ n, ∀ x ∈ Lemma05HalfSpaceTraction.halfSpace,
      r_mid ≤ ‖x‖ → χ x • f_n n x = 0 := by
    intro n x _ hx
    have hNot : x ∉ Function.support (χ : Cartesian → ℝ) := by
      rw [χ.support_eq]
      simpa [mem_ball, dist_zero_right] using not_lt_of_ge hx
    simp [Function.notMem_support.mp hNot]
  let ext_n : ℕ → Cartesian → F := fun n => hestenesPatchExtend k (J_n n)
  have hExt_n : ∀ n,
      ContDiff ℝ k (ext_n n) ∧
      HasCompactSupport (ext_n n) ∧
      tsupport (ext_n n) ⊆ closedBall (0 : Cartesian) r_mid ∧
      (∀ x ∈ Lemma05HalfSpaceTraction.halfSpace, ext_n n x = χ x • f_n n x) ∧
      ∀ R₁ > 0, HolderData (ball (0 : Cartesian) R₁) (ext_n n) k β (C_ext * (C_s * B)) :=
    fun n => hExt (J_n n) (hBud_n n) (hg_supp n)
  have hExt_hold_r : ∀ n, HolderData (ball (0 : Cartesian) r) (ext_n n) k β (C_ext * C_s * B) := by
    intro n
    rw [mul_assoc]
    exact (hExt_n n).2.2.2.2 r hr
  obtain ⟨φ, f_lim, hφ, _hCD_lim, hHold_ball, hUnif_ball⟩ :=
    holderData_subseq_limit hr hβ₀ hβ₁ (mul_nonneg (mul_nonneg hCext_nn hCs_nn) hB_nn) k
      (fun n => (hExt_n n).1) hExt_hold_r
  have hHold_Sr : HolderData S_r f_lim k β (C_ext * C_s * B) :=
    holderData_restrict hHold_ball hSr_open inter_subset_right
  have hExt_eq_r : ∀ n, ∀ x ∈ S_r, ext_n n x = f_n n x := by
    intro n x hx
    have h1 : ext_n n x = χ x • f_n n x := (hExt_n n).2.2.2.1 x hx.1
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx.2)
    rw [h1, hχ1, one_smul]
  have hUnif_Sr : TendstoUniformlyOn (fun n => f_n (φ n)) f_lim atTop S_r := by
    rw [Metric.tendstoUniformlyOn_iff] at hUnif_ball ⊢
    intro ε hε
    refine (hUnif_ball ε hε).mono fun n hn x hx => ?_
    rw [← hExt_eq_r (φ n) x hx]
    exact hn x (ball_subset_closedBall hx.2)
  exact ⟨φ, f_lim, hφ, hHold_Sr, hUnif_Sr⟩

/-- Half-ball Hölder compactness from strong `L²` convergence: given `0 < r < R`, `β ∈ (0, 1)`,
and `k : ℕ`, there exists a constant `C ≥ 0` chosen before the fields such that if `f_n` has
uniform `HolderData` budget `B` on `halfSpace ∩ ball 0 R`, `f ∈ L²(halfSpace ∩ ball 0 R)`, and
`eLpNorm (f_n - f) 2 → 0` there, then `f` has an a.e.-equal representative on `halfSpace ∩ ball 0 r`
with `HolderData` budget `C * B`. -/
lemma halfBall_holderData_of_tendsto_L2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f_n : ℕ → Cartesian → F} {f : Cartesian → F} {B : ℝ},
        (∀ n, HolderData (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R)
          (f_n n) k β B) →
        MemLp f 2 (volume.restrict (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R)) →
        Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2
          (volume.restrict (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R)))
          atTop (𝓝 0) →
        ∃ f_lim : Cartesian → F,
          f_lim =ᵐ[volume.restrict (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r)] f ∧
          HolderData (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r)
            f_lim k β (C * B) := by
  obtain ⟨C, hC_nn, hSubseq⟩ :=
    halfBall_holderData_subseq_limit (F := F) hr hrR hβ₀ hβ₁ k
  refine ⟨C, hC_nn, ?_⟩
  intro f_n f B hf_hold hf_mem hTend
  let S_R : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R
  let S_r : Set Cartesian := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r
  have hSR_open : IsOpen S_R :=
    Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hSr_open : IsOpen S_r :=
    Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hSR_bnd : Bornology.IsBounded S_R := isBounded_ball.subset inter_subset_right
  have hSr_bnd : Bornology.IsBounded S_r := isBounded_ball.subset inter_subset_right
  have hSr_sub_SR : S_r ⊆ S_R :=
    inter_subset_inter_right Lemma05HalfSpaceTraction.halfSpace (ball_subset_ball hrR.le)
  have hRest_le : volume.restrict S_r ≤ volume.restrict S_R :=
    Measure.restrict_mono hSr_sub_SR le_rfl
  obtain ⟨φ, f_lim, hφ, hHold_Sr, hUnif_Sr⟩ := hSubseq hf_hold
  have hfn_mem_r : ∀ n, MemLp (f_n n) 2 (volume.restrict S_r) := fun n =>
    (memLp_of_holderData hSR_open hSR_bnd (hf_hold n)).mono_measure hRest_le
  have hf_lim_mem : MemLp f_lim 2 (volume.restrict S_r) :=
    memLp_of_holderData hSr_open hSr_bnd hHold_Sr
  have hf_mem_r : MemLp f 2 (volume.restrict S_r) := hf_mem.mono_measure hRest_le
  have hL2_subseq : Tendsto (fun n => eLpNorm (fun x => f_n (φ n) x - f_lim x) 2
      (volume.restrict S_r)) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_tendstoUniformlyOn hSr_open.measurableSet hSr_bnd
      (fun n => (hfn_mem_r (φ n)).aestronglyMeasurable)
      hf_lim_mem.aestronglyMeasurable hUnif_Sr
  have hTend_Sr : Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2
      (volume.restrict S_r)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hRest_le
  have hTend_subseq : Tendsto (fun n => eLpNorm (fun x => f_n (φ n) x - f x) 2
      (volume.restrict S_r)) atTop (𝓝 0) :=
    hTend_Sr.comp hφ.tendsto_atTop
  have hTri : ∀ n, eLpNorm (fun x => f_lim x - f x) 2 (volume.restrict S_r) ≤
      eLpNorm (fun x => f_n (φ n) x - f_lim x) 2 (volume.restrict S_r) +
        eLpNorm (fun x => f_n (φ n) x - f x) 2 (volume.restrict S_r) := by
    intro n
    have hSplit : (fun x => f_lim x - f x) =
        fun x => (f_lim x - f_n (φ n) x) + (f_n (φ n) x - f x) := by
      funext x; abel
    have hm1 : AEStronglyMeasurable (fun x => f_lim x - f_n (φ n) x) (volume.restrict S_r) :=
      hf_lim_mem.aestronglyMeasurable.sub (hfn_mem_r (φ n)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x => f_n (φ n) x - f x) (volume.restrict S_r) :=
      (hfn_mem_r (φ n)).aestronglyMeasurable.sub hf_mem_r.aestronglyMeasurable
    have hRev : eLpNorm (fun x => f_lim x - f_n (φ n) x) 2 (volume.restrict S_r) ≤
        eLpNorm (fun x => f_n (φ n) x - f_lim x) 2 (volume.restrict S_r) :=
      eLpNorm_mono_ae (Eventually.of_forall fun x => (norm_sub_rev (f_lim x) (f_n (φ n) x)).le)
    rw [hSplit]
    exact (eLpNorm_add_fun_le hm1 hm2).trans (add_le_add hRev le_rfl)
  have hSum_tend : Tendsto (fun n =>
      eLpNorm (fun x => f_n (φ n) x - f_lim x) 2 (volume.restrict S_r) +
        eLpNorm (fun x => f_n (φ n) x - f x) 2 (volume.restrict S_r))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hL2_subseq.add hTend_subseq
  have hConst_tend : Tendsto (fun _ : ℕ => eLpNorm (fun x => f_lim x - f x) 2 (volume.restrict S_r))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum_tend (fun _ => zero_le) hTri
  have hNorm_zero : eLpNorm (fun x => f_lim x - f x) 2 (volume.restrict S_r) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hConst_tend
  have hDiff_meas : AEStronglyMeasurable (fun x => f_lim x - f x) (volume.restrict S_r) :=
    hf_lim_mem.aestronglyMeasurable.sub hf_mem_r.aestronglyMeasurable
  have hTwo_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hAe_zero : (fun x => f_lim x - f x) =ᵐ[volume.restrict S_r] 0 :=
    (eLpNorm_eq_zero_iff hDiff_meas hTwo_ne).mp hNorm_zero
  have hAe_eq : f_lim =ᵐ[volume.restrict S_r] f :=
    hAe_zero.mono fun x hx => sub_eq_zero.mp hx
  exact ⟨f_lim, hAe_eq, hHold_Sr⟩

private lemma normGraphPoint_holderData {j : ℕ} {w₀ : Transverse} {r_s β K : ℝ}
    (_hr : 0 < r_s) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {a : Transverse → ℝ}
    (ha : HolderData (ball w₀ r_s) a j β K) :
    ∃ (C_ng : ℝ), 0 ≤ C_ng ∧ HolderData (ball w₀ r_s) (normGraphPoint a) j β C_ng := by
  let L_tr : Transverse →L[ℝ] Cartesian :=
    ((EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight (axis 0)) +
      ((EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight (axis 1))
  let L_ax : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis 2)
  have hNG_eq : EqOn (fun w => L_tr w + L_ax (a w)) (normGraphPoint a) (ball w₀ r_s) := by
    intro w _
    ext i
    fin_cases i <;> simp [L_tr, L_ax, axis, normGraphPoint]
  obtain ⟨B_tr, hBtr_nn, J_tr, M_tr, H_tr, hBtr_b, hBtr_s⟩ :=
    holderData_of_contDiff (E := Transverse) (F := Cartesian) isOpen_ball isBounded_ball
      (convex_ball w₀ r_s) L_tr.contDiff j hβ₀ hβ₁
  obtain ⟨J_a, M_a, H_a, hBa, hSa⟩ := ha
  let J_ax := closedPatchJetsCompCLM L_ax J_a
  have hB_ax : HolderBudget J_ax β (‖L_ax‖ * K) :=
    holderBudget_closedPatchJetsCompCLM L_ax ⟨M_a, H_a, hBa, hSa⟩
  let J_sum := closedPatchJetsAdd J_tr J_ax
  have hB_sum : HolderBudget J_sum β (B_tr + ‖L_ax‖ * K) :=
    holderBudget_closedPatchJetsAdd ⟨M_tr, H_tr, hBtr_b, hBtr_s⟩ hB_ax
  obtain ⟨M_sum, H_sum, hB_m, hS_m⟩ := hB_sum
  refine ⟨B_tr + ‖L_ax‖ * K, add_nonneg hBtr_nn (mul_nonneg (norm_nonneg L_ax) hK),
    J_sum.transfer hNG_eq, M_sum, H_sum,
    ⟨hB_m.M_nonneg, hB_m.H_nonneg, fun m hm w hw => hB_m.jet_le m hm w hw,
      fun w₁ hw₁ w₂ hw₂ hne => hB_m.increment_le w₁ hw₁ w₂ hw₂ hne⟩, hS_m⟩

/-- Recentering an approximant graph `a_n` at `w₀` and subtracting `a_n w₀` yields a normalized
`BoundaryChart` on `ball 0 r_sm` with uniform `C^{j,β}` bound `2 * K_ext` independent of `w₀`
and `a_n`. -/
lemma shiftedGraph_boundaryChart {R r_sm : ℝ} {j : ℕ} {β K_ext : ℝ}
    (hr : 0 < r_sm) {w₀ : Transverse} (hw₀ : ‖w₀‖ + r_sm ≤ R) {a_n : Transverse → ℝ}
    (ha_n : HolderData (ball (0 : Transverse) R) a_n j β K_ext) :
    ∃ (χ_n : BoundaryChart
        {y' : Cartesian | y' ∈ ball 0 r_sm ∧
          (a_n (Lemma05Statement.horizontal y' + w₀) - a_n w₀) < y' 2}
        0 r_sm j β (2 * K_ext)),
      χ_n.e = LinearIsometryEquiv.refl ℝ Cartesian ∧
      χ_n.a = fun w' => a_n (w' + w₀) - a_n w₀ := by
  let a_sh : Transverse → ℝ := fun w' => a_n (w' + w₀) - a_n w₀
  have hMap : MapsTo (fun w' => w' + w₀) (ball (0 : Transverse) r_sm) (ball (0 : Transverse) R) := by
    intro w' hw'
    dsimp only
    rw [mem_ball, dist_zero_right] at hw' ⊢
    calc ‖w' + w₀‖ ≤ ‖w'‖ + ‖w₀‖ := norm_add_le _ _
      _ < r_sm + ‖w₀‖ := by linarith
      _ = ‖w₀‖ + r_sm := add_comm _ _
      _ ≤ R := hw₀
  have hSub : ball (0 : Transverse) r_sm ⊆
      Lemma05CurvedFlattening.translatePreimage w₀ (ball (0 : Transverse) R) := by
    intro w' hw'
    change w₀ + w' ∈ ball (0 : Transverse) R
    rw [add_comm]
    exact hMap hw'
  obtain ⟨J_tr, hBud_tr⟩ := Lemma05CurvedFlattening.holderData_congr
    (fun w' _ => congrArg a_n (add_comm w₀ w'))
    (Lemma05CurvedFlattening.holderData_restrict isOpen_ball hSub
      (Lemma05CurvedFlattening.holderData_translate w₀ ha_n))
  have hw₀_mem : w₀ ∈ ball (0 : Transverse) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hNorm_w₀ : ‖- a_n w₀‖ ≤ K_ext := by
    rw [norm_neg]
    exact Lemma05CurvedFlattening.norm_le_of_holderData ha_n hw₀_mem
  let J_const := closedPatchJetsConst (isOpen_ball : IsOpen (ball (0 : Transverse) r_sm)) (- a_n w₀) j
  have hB_const : HolderBudget J_const β ‖- a_n w₀‖ :=
    holderBudget_closedPatchJetsConst isOpen_ball (- a_n w₀) j
  let J_add := closedPatchJetsAdd J_tr J_const
  have hB_add : HolderBudget J_add β (K_ext + ‖- a_n w₀‖) :=
    holderBudget_closedPatchJetsAdd hBud_tr hB_const
  have hEq_sh : EqOn (fun w' => a_n (w' + w₀) + (- a_n w₀)) a_sh (ball (0 : Transverse) r_sm) :=
    fun w' _ => (sub_eq_add_neg _ _).symm
  let J_sh : ClosedPatchJets (ball (0 : Transverse) r_sm) a_sh j := J_add.transfer hEq_sh
  obtain ⟨M_sh, H_sh, hB_sh, hS_sh⟩ := hB_add
  have hBud_sh : HolderBudget J_sh β (2 * K_ext) :=
    ⟨M_sh, H_sh, ⟨hB_sh.M_nonneg, hB_sh.H_nonneg, hB_sh.jet_le, hB_sh.increment_le⟩, by linarith⟩
  refine ⟨⟨LinearIsometryEquiv.refl ℝ Cartesian, a_sh, J_sh, hBud_sh, ?_⟩, rfl, rfl⟩
  ext y'
  simp only [mem_inter_iff, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_refl, id_eq, sub_zero, a_sh]
  tauto

/-- Uniform `C^{j,β}` `HolderData` estimate on `ball 0 r` (`1 ≤ j`) for the affine-shifted normal
shear maps `y ↦ y + offset + (s * g (Lemma05Statement.horizontal y)) • axis 2` appearing in
`hT_eq`, with a budget independent of `g`, its `HolderData` budget, `offset`, and `s`. -/
private lemma shiftedShear_holderData {r : ℝ} (hr : 0 < r) {j : ℕ} (_hj : 1 ≤ j)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ (C_id : ℝ), 0 ≤ C_id ∧
      ∀ {M Bg s : ℝ} {offset : Cartesian} {g : Transverse → ℝ},
        ‖offset‖ ≤ M →
        HolderData (ball (0 : Transverse) r) g j β Bg →
        HolderData (ball (0 : Cartesian) r)
          (fun y : Cartesian => y + offset + (s * g (Lemma05Statement.horizontal y)) • axis 2)
          j β (C_id + M + |s| * Bg) := by
  obtain ⟨C_id, hCid_nn, hId⟩ := holderData_of_contDiff (E := Cartesian) (F := Cartesian)
    isOpen_ball isBounded_ball (convex_ball (0 : Cartesian) r) contDiff_id j hβ₀ hβ₁
  refine ⟨C_id, hCid_nn, ?_⟩
  intro M Bg s offset g hOff hg
  have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hg.choose_spec
  have hConst : HolderData (ball (0 : Cartesian) r) (fun _ : Cartesian => offset) j β M :=
    Lemma05CurvedFlattening.holderData_mono
      (holderData_const (isOpen_ball : IsOpen (ball (0 : Cartesian) r)) offset j) hOff
  have hHor_ball : ∀ y ∈ ball (0 : Cartesian) r,
      horizontalCLM y ∈ ball (0 : Transverse) r := fun y hy => by
    rw [mem_ball, dist_zero_right] at hy ⊢
    exact ((horizontalCLM.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) norm_horizontalCLM_le)).trans_lt hy
  have hHor_cl : ∀ y ∈ closure (ball (0 : Cartesian) r),
      horizontalCLM y ∈ closure (ball (0 : Transverse) r) := fun y hy => by
    have hyC : y ∈ closedBall (0 : Cartesian) r :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
    have hyN : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hyC
    rw [closure_ball (0 : Transverse) hr.ne', mem_closedBall, dist_zero_right]
    exact ((horizontalCLM.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) norm_horizontalCLM_le)).trans hyN
  have hg_cart : HolderData (ball (0 : Cartesian) r)
      (fun y => g (horizontalCLM y)) j β Bg :=
    holderData_compLinear horizontalCLM norm_horizontalCLM_le hβ₀ hHor_ball hHor_cl hg
  let L_ax : ℝ →L[ℝ] Cartesian := (s • ContinuousLinearMap.id ℝ ℝ).smulRight (axis 2)
  have hLax_norm : ‖L_ax‖ ≤ |s| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s) fun t => ?_
    have hAx : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    change ‖(s * t) • axis 2‖ ≤ |s| * ‖t‖
    rw [norm_smul, hAx, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hShear : HolderData (ball (0 : Cartesian) r)
      (fun y => L_ax (g (horizontalCLM y))) j β (|s| * Bg) :=
    Lemma05CurvedFlattening.holderData_mono (holderData_compCLM L_ax hg_cart)
      (mul_le_mul_of_nonneg_right hLax_norm hBg_nn)
  have hSum := holderData_add (holderData_add hId hConst) hShear
  refine Lemma05CurvedFlattening.holderData_congr (fun y _ => ?_) hSum
  change y + offset + (s * g (horizontalCLM y)) • axis 2 =
    y + offset + (s * g (Lemma05Statement.horizontal y)) • axis 2
  rw [horizontalCLM_apply]

lemma capChart_smallRadius_lip {R r_mid r_core β Bg : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hr_mid : r_mid < R) (hr_core : 0 < r_core) (hBg : 0 ≤ Bg) :
    let r_sm : ℝ := min ((R - r_mid) / 2) (r_core / (2 * (1 + Bg)))
    0 < r_sm ∧ r_sm ≤ r_core ∧ r_mid + r_sm < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β Bg →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y' ∈ ball (0 : Cartesian) r_sm,
          ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| < r_core := by
  intro r_sm
  have hle_left : r_sm ≤ (R - r_mid) / 2 := min_le_left _ _
  have hle_right : r_sm ≤ r_core / (2 * (1 + Bg)) := min_le_right _ _
  have hr_sm_pos : 0 < r_sm :=
    lt_min (by linarith) (div_pos hr_core (by linarith))
  have hr_sm_core : r_sm ≤ r_core := by
    have hle : r_core / (2 * (1 + Bg)) ≤ r_core / 2 :=
      div_le_div_of_nonneg_left hr_core.le (by positivity) (by linarith)
    linarith
  have hr_sm_R : r_mid + r_sm < R := by linarith
  refine ⟨hr_sm_pos, hr_sm_core, hr_sm_R, fun g w₀ hg hw₀ y' hy' => ?_⟩
  obtain ⟨J, M, H, hBound, hSum⟩ := hg
  have hM1_le : M 1 ≤ Bg := by
    have hM_nn : ∀ i ∈ Finset.range (j + 1), 0 ≤ M i := fun i hi =>
      hBound.M_nonneg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have h1 : M 1 ≤ ∑ i ∈ Finset.range (j + 1), M i :=
      Finset.single_le_sum hM_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    linarith [hBound.H_nonneg]
  have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : Transverse) R) :=
    J.contDiffOn.of_le (by exact_mod_cast hj)
  have hg_diff : ∀ w ∈ ball (0 : Transverse) R, DifferentiableAt ℝ g w := fun w hw =>
    (hg_c1.differentiableOn one_ne_zero w hw).differentiableAt (isOpen_ball.mem_nhds hw)
  have hg_fderiv_le : ∀ w ∈ ball (0 : Transverse) R, ‖fderiv ℝ g w‖ ≤ Bg := by
    intro w hw
    have hEqD : fderiv ℝ g w = continuousMultilinearCurryFin1 ℝ Transverse ℝ (J.jet 1 w) := by
      rw [J.agree 1 hj hw, ← fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn w hw) (hg_diff w hw)]
      ext v
      change fderivWithin ℝ g (ball (0 : Transverse) R) w v =
        iteratedFDerivWithin ℝ 1 g (ball (0 : Transverse) R) w (fun _ => v)
      rw [iteratedFDerivWithin_one_apply (isOpen_ball.uniqueDiffOn w hw)]
    rw [hEqD, LinearIsometryEquiv.norm_map]
    exact (hBound.jet_le 1 hj w (subset_closure hw)).trans hM1_le
  have hw₀_le : ‖w₀‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw₀
  have hy'_lt : ‖y'‖ < r_sm := mem_ball_zero_iff.mp hy'
  have hHor_le : ‖Lemma05NormalShear.horizontal y'‖ ≤ ‖y'‖ :=
    (horizontalCLM.le_opNorm y').trans (mul_le_of_le_one_left (norm_nonneg y') norm_horizontalCLM_le)
  have hw₀_ball : w₀ ∈ ball (0 : Transverse) R := by
    rw [mem_ball_zero_iff]
    linarith
  have hw_ball : Lemma05NormalShear.horizontal y' + w₀ ∈ ball (0 : Transverse) R := by
    rw [mem_ball_zero_iff]
    calc ‖Lemma05NormalShear.horizontal y' + w₀‖
        ≤ ‖Lemma05NormalShear.horizontal y'‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ ‖y'‖ + r_mid := add_le_add hHor_le hw₀_le
      _ < r_sm + r_mid := by linarith
      _ < R := by linarith
  have hMV := (convex_ball (0 : Transverse) R).norm_image_sub_le_of_norm_fderiv_le
    hg_diff hg_fderiv_le hw₀_ball hw_ball
  rw [Real.norm_eq_abs, add_sub_cancel_right] at hMV
  have hLip : |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| ≤ Bg * ‖y'‖ :=
    hMV.trans (mul_le_mul_of_nonneg_left hHor_le hBg)
  have hMul : (1 + Bg) * r_sm ≤ r_core / 2 := by
    calc (1 + Bg) * r_sm
        ≤ (1 + Bg) * (r_core / (2 * (1 + Bg))) :=
          mul_le_mul_of_nonneg_left hle_right (by linarith)
      _ = r_core / 2 := by
          have h2Bg : 2 * (1 + Bg) ≠ 0 := by linarith
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          calc (1 + Bg) * (r_core / (2 * (1 + Bg))) * 2
              = r_core / (2 * (1 + Bg)) * (2 * (1 + Bg)) := by ring
            _ = r_core := div_mul_cancel₀ r_core h2Bg
  calc ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀|
      ≤ ‖y'‖ + Bg * ‖y'‖ := add_le_add le_rfl hLip
    _ = (1 + Bg) * ‖y'‖ := by ring
    _ < (1 + Bg) * r_sm := mul_lt_mul_of_pos_left hy'_lt (by linarith)
    _ ≤ r_core / 2 := hMul
    _ < r_core := by linarith

set_option maxHeartbeats 4500000 in
private lemma capApproxSol_physical_pde {η R_cap r_core r_sm : ℝ}
    {a_n : Transverse → ℝ} (ha_n_cd : ContDiff ℝ ∞ a_n)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    (hRcap : 0 < R_cap) (hr_core_pos : 0 < r_core) (hr_sm_core : r_sm ≤ r_core)
    (ha_lip : ∀ y' ∈ ball (0 : Cartesian) r_sm,
      ‖y'‖ + |a_n (Lemma05NormalShear.horizontal y' + Lemma05NormalShear.horizontal z₀) -
        a_n (Lemma05NormalShear.horizontal z₀)| < r_core)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < R_cap / 16) (hb₁_in : 0 < b₁.rIn)
    (hCore_wall : r_core + R_cap / 16 < R_cap)
    {ρ_flat : Cartesian → ℝ} (hρ_cont : Continuous ρ_flat) (hρ_hc : HasCompactSupport ρ_flat)
    (hρ_zero_core : ∀ z ∈ ball z₀ r_core, ρ_flat z = 0)
    {u_n_flat : CapVelocity (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {p_n_flat : Lemma02ZeroTrace.ScalarLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {F_n_frob : FrobeniusLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {g_n_lp : Lemma02WeakH1Closed.VelocityLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {d_n_lp : Lemma02ZeroTrace.ScalarLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {Φ_n_flat : Cartesian → Tensor} {f_n_flat : Cartesian → Cartesian} {d_n_flat : Cartesian → ℝ}
    {b_n_g : Transverse → Cartesian}
    (hΦ_mem_U : MemLp Φ_n_flat 2 (volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})))
    (hb_cont : Continuous b_n_g)
    (hF_ae : (F_n_frob : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (- Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z))
    (hg_ae : (g_n_lp : Cartesian → Cartesian) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})]
      fun z => f_n_flat z + wallForceFlat b₁ a_n b_n_g z)
    (hd_ae : (d_n_lp : Cartesian → ℝ) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})] d_n_flat)
    (hEq : ∀ (hU_open : IsOpen (ball z₀ R_cap ∩ {z | 0 < z 2}))
      (hU_bnd : Bornology.IsBounded (ball z₀ R_cap ∩ {z | 0 < z 2})),
      chartMixedOperator (ball z₀ R_cap ∩ {z | 0 < z 2}) η
        (unshearJacLp (ha_n_cd.of_le (by simp)) _ hU_open hU_bnd)
        (oneScalarLp _ hU_bnd) (shiftScalarLp hρ_cont hρ_hc) (u_n_flat, p_n_flat) =
        (rhsFunctional _ (unshearJacLp (ha_n_cd.of_le (by simp)) _ hU_open hU_bnd)
          F_n_frob g_n_lp, d_n_lp)) :
    let U_core := ball z₀ R_cap ∩ {z | 0 < z 2}
    let w₀ := Lemma05NormalShear.horizontal z₀
    let a_sh : Transverse → ℝ := fun w' => a_n (w' + w₀) - a_n w₀
    let Q_n : Set Cartesian := {y' : Cartesian | y' ∈ ball 0 r_sm ∧ a_sh (Lemma05Statement.horizontal y') < y' 2}
    let y'_n : Cartesian := normGraphPoint a_n w₀
    let T_inv : Cartesian → Cartesian := fun y' => unshear a_n (y' + y'_n)
    let u_phys := fun y' => (velocityProjection U_core u_n_flat) (T_inv y')
    let p_phys := fun y' => (p_n_flat : Cartesian → ℝ) (T_inv y')
    let G_phys := fun y' => (operatorGradientProjection U_core u_n_flat (T_inv y')).comp
      (fderiv ℝ (unshear a_n) (y' + y'_n))
    let f_phys := fun y' => f_n_flat (T_inv y')
    let Φ_phys := fun y' => Φ_n_flat (T_inv y')
    let d_phys := fun y' => d_n_flat (T_inv y')
    let b_phys := fun y' => b_n_g (Lemma05Statement.horizontal y' + w₀)
    LocalWeakSolution η Q_n (ball 0 r_sm) (normWallPairing a_sh r_sm)
      u_phys G_phys p_phys f_phys Φ_phys d_phys b_phys := by
  intro U_core w₀ a_sh Q_n y'_n T_inv u_phys p_phys G_phys f_phys Φ_phys d_phys b_phys
  have ha1 : ContDiff ℝ 1 a_n := ha_n_cd.of_le (by simp)
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hU_bnd : Bornology.IsBounded U_core := isBounded_ball.subset inter_subset_left
  have hEq_sol := hEq hU_open hU_bnd
  let T_fwd : Cartesian → Cartesian := fun z => shear a_n z - y'_n
  have hFwd_inv (y' : Cartesian) : T_fwd (T_inv y') = y' := by
    dsimp only [T_fwd, T_inv]; rw [shear_unshear, add_sub_cancel_right]
  have hInv_fwd (z : Cartesian) : T_inv (T_fwd z) = z := by
    dsimp only [T_inv, T_fwd]; rw [sub_add_cancel, unshear_shear]
  have hT_inv_cont : Continuous T_inv :=
    (contDiff_unshear ha1).continuous.comp (continuous_id.add continuous_const)
  have hT_fwd_cont : Continuous T_fwd :=
    (contDiff_shear ha1).continuous.sub continuous_const
  let T_homeo : Cartesian ≃ₜ Cartesian :=
    { toFun := T_inv
      invFun := T_fwd
      left_inv := hFwd_inv
      right_inv := hInv_fwd
      continuous_toFun := hT_inv_cont
      continuous_invFun := hT_fwd_cont }
  have ha_sh_cont : Continuous (fun y' : Cartesian => a_sh (Lemma05Statement.horizontal y')) :=
    ((ha1.continuous.comp (Lemma05NormalShear.horizontal.continuous.add continuous_const)).sub continuous_const).congr
      fun y' => by
        change a_n (Lemma05NormalShear.horizontal y' + w₀) - a_n w₀ =
          a_n (Lemma05Statement.horizontal y' + w₀) - a_n w₀
        rw [statement_horizontal_eq]
  have hQ_open : IsOpen Q_n :=
    isOpen_ball.inter (isOpen_lt ha_sh_cont (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hy₀ : y'_n = z₀ + a_n w₀ • axis 2 := by
    ext i
    fin_cases i <;>
      simp [y'_n, normGraphPoint, w₀, axis, PiLp.add_apply, PiLp.smul_apply, hz₀2]
  have hHor_eq (y' : Cartesian) :
      Lemma05NormalShear.horizontal (y' + y'_n) = Lemma05NormalShear.horizontal y' + w₀ := by
    simp only [hy₀, map_add, map_smul, horizontal_axis_two, smul_zero, add_zero, w₀]
  have hT_eq (y' : Cartesian) :
      T_inv y' = y' + z₀ - a_sh (Lemma05Statement.horizontal y') • axis 2 := by
    dsimp only [T_inv, unshear, a_sh]
    rw [hHor_eq, hy₀, statement_horizontal_eq, sub_smul]
    abel
  have hT_ball_core : ∀ y' ∈ ball (0 : Cartesian) r_sm, T_inv y' ∈ ball z₀ r_core := by
    intro y' hy'
    rw [mem_ball, dist_eq_norm]
    have hDiff : T_inv y' - z₀ = y' - a_sh (Lemma05Statement.horizontal y') • axis 2 := by
      rw [hT_eq]
      abel
    have hAxis : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    rw [hDiff]
    refine (norm_sub_le _ _).trans_lt ?_
    simpa only [norm_smul, Real.norm_eq_abs, hAxis, mul_one, a_sh, statement_horizontal_eq] using
      ha_lip y' hy'
  have hT_pos_iff (y' : Cartesian) :
      0 < (T_inv y') 2 ↔ a_sh (Lemma05Statement.horizontal y') < y' 2 := by
    have hAxis : axis 2 2 = 1 := by simp [axis]
    rw [hT_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, hz₀2, add_zero,
      hAxis, smul_eq_mul, mul_one, sub_pos]
  have hT_mem_core : ∀ y' ∈ Q_n, T_inv y' ∈ ball z₀ r_core ∩ {z | 0 < z 2} := fun y' hy' =>
    ⟨hT_ball_core y' hy'.1, (hT_pos_iff y').mpr hy'.2⟩
  have hT_mem_U : ∀ y' ∈ Q_n, T_inv y' ∈ U_core := fun y' hy' =>
    ⟨ball_subset_ball (by linarith) (hT_mem_core y' hy').1, (hT_mem_core y' hy').2⟩
  have hT_pre_Q : ∀ z ∈ U_core, T_fwd z ∈ Q_n ↔ T_fwd z ∈ ball (0 : Cartesian) r_sm := by
    intro z hz
    constructor
    · exact fun h => h.1
    · intro hBall
      refine ⟨hBall, ?_⟩
      rw [← hT_pos_iff (T_fwd z), hInv_fwd z]
      exact hz.2
  have hMP_vol : MeasurePreserving T_inv volume volume := by
    have h1 : MeasurePreserving (fun y' : Cartesian => y' + y'_n) volume volume :=
      measurePreserving_add_right volume y'_n
    have hUnshear : unshear a_n = shear (-a_n) := by
      funext y
      simp [unshear, shear, neg_smul, sub_eq_add_neg]
    change MeasurePreserving (unshear a_n ∘ fun y' : Cartesian => y' + y'_n) volume volume
    rw [hUnshear]
    exact (measurePreserving_shear_cont ha1.continuous.neg).comp h1
  have hEmb : MeasurableEmbedding T_inv := T_homeo.toMeasurableEquiv.measurableEmbedding
  have hMP_Q : MeasurePreserving T_inv (volume.restrict Q_n) (volume.restrict (T_inv '' Q_n)) := by
    have hPre : T_inv ⁻¹' (T_inv '' Q_n) = Q_n := T_homeo.injective.preimage_image Q_n
    simpa only [hPre] using hMP_vol.restrict_preimage_emb hEmb (T_inv '' Q_n)
  have hImg_sub_U : T_inv '' Q_n ⊆ U_core := by
    rintro z ⟨y', hy', rfl⟩; exact hT_mem_U y' hy'
  have hRest_le : volume.restrict (T_inv '' Q_n) ≤ volume.restrict U_core :=
    Measure.restrict_mono hImg_sub_U le_rfl
  have hu_mem_U : MemLp (velocityProjection U_core u_n_flat) 2 (volume.restrict U_core) :=
    Lp.memLp _
  have hG_mem_U : MemLp (operatorGradientProjection U_core u_n_flat) 2 (volume.restrict U_core) :=
    Lp.memLp _
  have hp_mem_U : MemLp (p_n_flat : Cartesian → ℝ) 2 (volume.restrict U_core) :=
    Lp.memLp _
  have hu_mem : MemLp u_phys 2 (volume.restrict Q_n) :=
    (hu_mem_U.mono_measure hRest_le).comp_measurePreserving hMP_Q
  have hp_mem : MemLp p_phys 2 (volume.restrict Q_n) :=
    (hp_mem_U.mono_measure hRest_le).comp_measurePreserving hMP_Q
  have hJ_cont : Continuous (fun y' => fderiv ℝ (unshear a_n) (y' + y'_n)) :=
    ((contDiff_unshear ha1).continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)
  have hQb : Bornology.IsBounded Q_n := isBounded_ball.subset fun _ hy => hy.1
  obtain ⟨MJ, hMJ⟩ := hQb.isCompact_closure.bddAbove_image hJ_cont.norm.continuousOn
  have hG_mem : MemLp G_phys 2 (volume.restrict Q_n) := by
    have hG_pull : MemLp (fun y' => operatorGradientProjection U_core u_n_flat (T_inv y'))
        2 (volume.restrict Q_n) :=
      (hG_mem_U.mono_measure hRest_le).comp_measurePreserving hMP_Q
    have hMeas : AEStronglyMeasurable G_phys (volume.restrict Q_n) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
        hG_pull.aestronglyMeasurable hJ_cont.aestronglyMeasurable
    refine MemLp.mono' (hG_pull.norm.const_mul (max MJ 0)) hMeas ?_
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with y' hy'
    have hJ_le : ‖fderiv ℝ (unshear a_n) (y' + y'_n)‖ ≤ max MJ 0 :=
      (hMJ (mem_image_of_mem _ (subset_closure hy'))).trans (le_max_left _ _)
    calc ‖G_phys y'‖
      _ ≤ ‖operatorGradientProjection U_core u_n_flat (T_inv y')‖ * ‖fderiv ℝ (unshear a_n) (y' + y'_n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖operatorGradientProjection U_core u_n_flat (T_inv y')‖ * max MJ 0 :=
          mul_le_mul_of_nonneg_left hJ_le (norm_nonneg _)
      _ = max MJ 0 * ‖operatorGradientProjection U_core u_n_flat (T_inv y')‖ := mul_comm _ _
  have hWeak_G : WeakDerivative volume Q_n u_phys G_phys := by
    have hImg_open : IsOpen (T_inv '' Q_n) := T_homeo.isOpenMap Q_n hQ_open
    have hW_img : WeakDerivative volume (T_inv '' Q_n)
        (velocityProjection U_core u_n_flat) (operatorGradientProjection U_core u_n_flat) :=
      weakDerivative_restrict hImg_open hU_open hImg_sub_U (Lemma05CapHilbert.weakDerivative u_n_flat)
    have hPreQ : T_homeo ⁻¹' (T_inv '' Q_n) = Q_n := T_homeo.injective.preimage_image Q_n
    have hT_inv_c1 : ContDiff ℝ 1 T_inv := (contDiff_unshear ha1).comp (contDiff_id.add contDiff_const)
    have hT_fwd_c1 : ContDiff ℝ 1 T_fwd := (contDiff_shear ha1).sub contDiff_const
    have hW_ch := Lemma02C1ChartWeak.weakDerivative_chart T_homeo hT_inv_c1 hT_fwd_c1 hImg_open
      hW_img (hu_mem_U.mono_measure hRest_le) (hG_mem_U.mono_measure hRest_le)
    rw [hPreQ] at hW_ch
    intro e φ hφ hφc hφQ
    have hEqD : ∀ y', fderiv ℝ T_inv y' = fderiv ℝ (unshear a_n) (y' + y'_n) := fun y' => by
      have hD1 := ((contDiff_unshear ha1).differentiable one_ne_zero (y' + y'_n)).hasFDerivAt
      have hD2 : HasFDerivAt (fun x : Cartesian => x + y'_n) (ContinuousLinearMap.id ℝ Cartesian) y' := by
        simpa using (hasFDerivAt_id y').add_const y'_n
      exact (hD1.comp y' hD2).fderiv
    have hR : (∫ y' in Q_n, φ y' • G_phys y' e) =
        ∫ y' in Q_n, φ y' • (Lemma02C1ChartWeak.chartDerivative T_homeo
          (operatorGradientProjection U_core u_n_flat)) y' e := by
      refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
      change φ y' • G_phys y' e =
        φ y' • ((operatorGradientProjection U_core u_n_flat (T_inv y')).comp
          (fderiv ℝ T_inv y')) e
      rw [hEqD]
    rw [hR]
    exact hW_ch e φ hφ hφc hφQ
  have hDiv_U : ∀ᵐ z ∂volume.restrict U_core,
      divergenceOf ((operatorGradientProjection U_core u_n_flat z).comp
        (fderiv ℝ (unshear a_n) (shear a_n z))) = d_n_flat z := by
    have hD_eq : weightField U_core ℝ (oneScalarLp U_core hU_bnd)
        (chartDivergence U_core (unshearJacLp ha1 U_core hU_open hU_bnd) u_n_flat) = d_n_lp :=
      congrArg Prod.snd hEq_sol
    have hD_ae : (weightField U_core ℝ (oneScalarLp U_core hU_bnd)
        (chartDivergence U_core (unshearJacLp ha1 U_core hU_open hU_bnd) u_n_flat) : Cartesian → ℝ) =ᵐ[volume.restrict U_core]
        d_n_lp := by rw [hD_eq]
    filter_upwards [weightField_ae U_core (oneScalarLp U_core hU_bnd)
        (chartDivergence U_core (unshearJacLp ha1 U_core hU_open hU_bnd) u_n_flat),
      chartDivergence_ae U_core (unshearJacLp ha1 U_core hU_open hU_bnd) u_n_flat,
      oneScalarLp_ae U_core hU_bnd, unshearJacLp_ae ha1 U_core hU_open hU_bnd,
      hD_ae, hd_ae] with z hW hC h1 hJ hDl hDf
    rw [← hDf, ← hDl, hW, hC, h1, one_smul, hJ]
  have hDiv : ∀ᵐ y' ∂volume.restrict Q_n, divergenceOf (G_phys y') = d_phys y' := by
    have hPull' : ∀ᵐ y' ∂volume.restrict Q_n,
        divergenceOf ((operatorGradientProjection U_core u_n_flat (T_inv y')).comp
          (fderiv ℝ (unshear a_n) (shear a_n (T_inv y')))) = d_n_flat (T_inv y') :=
      ae_restrict_of_ae_restrict_of_subset hImg_sub_U hDiv_U |> fun h => hMP_Q.quasiMeasurePreserving.ae_eq_comp h
    filter_upwards [hPull'] with y' hy'
    simpa only [G_phys, d_phys, T_inv, shear_unshear] using hy'
  refine ⟨hu_mem, hG_mem, hp_mem, hWeak_G, hDiv, ?_⟩
  intro ψ hψ hψc hψ_sub
  let ψ_phys : Cartesian → Cartesian := fun y => ψ (y - y'_n)
  let ψ_flat : Cartesian → Cartesian := fun z => ψ_phys (shear a_n z)
  have hψp_cd : ContDiff ℝ ∞ ψ_phys := hψ.comp (contDiff_id.sub contDiff_const)
  have hψp_c : HasCompactSupport ψ_phys := hψc.comp_homeomorph (Homeomorph.subRight y'_n)
  have hψf_cd : ContDiff ℝ ∞ ψ_flat := hψp_cd.comp (contDiff_shear ha_n_cd)
  have hψf_supp : tsupport ψ_flat ⊆ ball z₀ r_core := by
    have hSupport_preimage : tsupport ψ_flat ⊆ T_fwd ⁻¹' tsupport ψ := by
      refine closure_minimal (fun z hz => ?_) (isClosed_closure.preimage hT_fwd_cont)
      exact subset_tsupport ψ (Function.mem_support.mpr hz)
    intro z hz
    have hz_in : T_fwd z ∈ ball (0 : Cartesian) r_sm :=
      hψ_sub (hSupport_preimage hz)
    have hEqz : z = T_inv (T_fwd z) := (hInv_fwd z).symm
    rw [hEqz]
    exact hT_ball_core (T_fwd z) hz_in
  have hψf_zero_out : ∀ z, z ∉ ball z₀ r_core → ψ_flat z = 0 ∧ fderiv ℝ ψ_flat z = 0 := by
    intro z hz
    have hEv : ψ_flat =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun ht => hz (hψf_supp ht)
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  let v_cap : CapVelocity U_core := capVelocityOfContDiff hU_open hU_bnd (hψf_cd.of_le (by simp))
  have hv_val : (velocityProjection U_core v_cap : Cartesian → Cartesian) =ᵐ[volume.restrict U_core]
      ψ_flat := capVelocityOfContDiff_value_ae hU_open hU_bnd (hψf_cd.of_le (by simp))
  have hv_grad : (operatorGradientProjection U_core v_cap : Cartesian → Tensor) =ᵐ[volume.restrict U_core]
      fderiv ℝ ψ_flat := capVelocityOfContDiff_grad_ae hU_open hU_bnd (hψf_cd.of_le (by simp))
  have hMom_flat := congrArg (fun p => p.1 v_cap) hEq_sol
  let J_ext : Cartesian → Tensor := fun z => fderiv ℝ (unshear a_n) (shear a_n z)
  have hMom_lhs : (chartMixedOperator U_core η (unshearJacLp ha1 U_core hU_open hU_bnd)
      (oneScalarLp U_core hU_bnd) (shiftScalarLp hρ_cont hρ_hc) (u_n_flat, p_n_flat)).1 v_cap =
      (∫ z in U_core, 2 * η * frobeniusPairing (strain ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) -
      ∫ z in U_core, p_n_flat z * divergenceOf ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
    have hShift_z : (∫ x in U_core, (shiftScalarLp (U := U_core) hρ_cont hρ_hc x) *
        ⟪velocityProjection U_core u_n_flat x, velocityProjection U_core v_cap x⟫_ℝ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [shiftScalarLp_ae (U := U_core) hρ_cont hρ_hc, hv_val] with z hzρ hzv
      rw [hzρ, hzv]
      by_cases hzc : z ∈ ball z₀ r_core
      · simp [hρ_zero_core z hzc]
      · simp [(hψf_zero_out z hzc).1]
    have hVis : (∫ x in U_core, (oneScalarLp U_core hU_bnd x) *
        ⟪Lemma03PhysicalGradient.cartesianFrobenius
            (strain ((operatorGradientProjection U_core u_n_flat x).comp (unshearJacLp ha1 U_core hU_open hU_bnd x))),
          Lemma03PhysicalGradient.cartesianFrobenius
            (strain ((operatorGradientProjection U_core v_cap x).comp (unshearJacLp ha1 U_core hU_open hU_bnd x)))⟫_ℝ) =
        ∫ z in U_core, frobeniusPairing
          (strain ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
          ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
      refine integral_congr_ae ?_
      filter_upwards [oneScalarLp_ae U_core hU_bnd, unshearJacLp_ae ha1 U_core hU_open hU_bnd, hv_grad] with z h1 hJ hGv
      rw [h1, one_mul, hJ, hGv, frobeniusInner_eq_pairing, strain_pairing_strain]
    have hPres : (∫ x in U_core, (p_n_flat x) *
        ((oneScalarLp U_core hU_bnd x) * divergenceOf ((operatorGradientProjection U_core v_cap x).comp
          (unshearJacLp ha1 U_core hU_open hU_bnd x)))) =
        ∫ z in U_core, p_n_flat z * divergenceOf ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
      refine integral_congr_ae ?_
      filter_upwards [oneScalarLp_ae U_core hU_bnd, unshearJacLp_ae ha1 U_core hU_open hU_bnd, hv_grad] with z h1 hJ hGv
      rw [h1, one_mul, hJ, hGv]
    have hForm : chartForm U_core η (unshearJacLp ha1 U_core hU_open hU_bnd)
        (oneScalarLp U_core hU_bnd) (shiftScalarLp hρ_cont hρ_hc) u_n_flat v_cap =
        ∫ z in U_core, 2 * η * frobeniusPairing (strain ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
          ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
      rw [chartForm_eq_integrals, hShift_z, add_zero, hVis, ← integral_const_mul]
    exact (chartMixedOperator_momentum U_core η (unshearJacLp ha1 U_core hU_open hU_bnd)
      (oneScalarLp U_core hU_bnd) (shiftScalarLp hρ_cont hρ_hc) u_n_flat v_cap p_n_flat).trans
      (congrArg₂ (fun a b : ℝ => a - b) hForm hPres)
  have hJ_cont_U : Continuous J_ext :=
    ((contDiff_unshear ha1).continuous_fderiv one_ne_zero).comp (contDiff_shear ha1).continuous
  have hG2_cont : Continuous (fun z => (fderiv ℝ ψ_flat z).comp (J_ext z)) :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp
      ((hψf_cd.continuous_fderiv (by simp)).prodMk hJ_cont_U)
  have hG2_mem : MemLp (fun z => (fderiv ℝ ψ_flat z).comp (J_ext z)) 2 (volume.restrict U_core) :=
    memLp_continuousOn_bounded hU_open hU_bnd hG2_cont
  have hG1_mem : MemLp (fun z => (operatorGradientProjection U_core u_n_flat z).comp (J_ext z))
      2 (volume.restrict U_core) := by
    obtain ⟨MJ_U, hMJ_U⟩ := hU_bnd.isCompact_closure.bddAbove_image hJ_cont_U.norm.continuousOn
    let A : Cartesian → Tensor →L[ℝ] Tensor :=
      fun z => (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (J_ext z)
    have hA_cont : Continuous A :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip.continuous.comp hJ_cont_U
    have hA_bnd : ∀ᵐ z ∂volume.restrict U_core, ‖A z‖ ≤ max MJ_U 0 := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun T => ?_
      change ‖T.comp (J_ext z)‖ ≤ max MJ_U 0 * ‖T‖
      calc ‖T.comp (J_ext z)‖ ≤ ‖T‖ * ‖J_ext z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖T‖ * max MJ_U 0 := mul_le_mul_of_nonneg_left
            ((hMJ_U (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max MJ_U 0 * ‖T‖ := mul_comm _ _
    exact memLp_clm_apply_top_two hA_cont.aestronglyMeasurable (le_max_right _ _) hA_bnd hG_mem_U
  have hStrain_mem : MemLp (fun z => strain ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
      2 (volume.restrict U_core) := by
    let strainL : Tensor →L[ℝ] Tensor :=
      (1 / 2 : ℝ) •
        (ContinuousLinearMap.id ℝ Tensor + ContinuousLinearMap.adjoint.toContinuousLinearMap)
    exact strainL.comp_memLp' hG1_mem
  have hStr1 : Integrable (fun z => 2 * η * frobeniusPairing
      (strain ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
      ((fderiv ℝ ψ_flat z).comp (J_ext z))) (volume.restrict U_core) :=
    (integrable_frobeniusPairing hStrain_mem hG2_mem).const_mul (2 * η)
  have hPres_int : Integrable (fun z => p_n_flat z * divergenceOf ((fderiv ℝ ψ_flat z).comp (J_ext z)))
      (volume.restrict U_core) := by
    have hDiv_mem : MemLp (fun z => divergenceOf ((fderiv ℝ ψ_flat z).comp (J_ext z)))
        2 (volume.restrict U_core) :=
      divergenceCLM.comp_memLp' hG2_mem
    simpa only [Real.inner_apply] using integrable_inner_of_memLp hp_mem_U hDiv_mem
  have hMom_lhs_stress : (chartMixedOperator U_core η (unshearJacLp ha1 U_core hU_open hU_bnd)
      (oneScalarLp U_core hU_bnd) (shiftScalarLp hρ_cont hρ_hc) (u_n_flat, p_n_flat)).1 v_cap =
      ∫ z in U_core, frobeniusPairing (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
        ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
    rw [hMom_lhs, ← integral_sub hStr1 hPres_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (frobeniusPairing_stress_eq η (p_n_flat z)
      ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z))
      ((fderiv ℝ ψ_flat z).comp (J_ext z))).symm
  have hHor_le (z : Cartesian) : ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    rw [← map_sub Lemma05NormalShear.horizontal z z₀, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Lemma05NormalShear.horizontal_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one]
    nlinarith [sq_nonneg ((z - z₀) 2)]
  have hWT_mem : MemLp (wallTensorFlat b₁ a_n b_n_g) 2 (volume.restrict U_core) :=
    memLp_wallTensorFlat hRcap b₁ ha1 hb_cont.continuousOn hHor_le
  have hF_ten_mem : MemLp (fun z => - Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z) 2 (volume.restrict U_core) :=
    hΦ_mem_U.neg.add hWT_mem
  have hJv_mem : MemLp (fun z => (operatorGradientProjection U_core v_cap z).comp (J_ext z)) 2 (volume.restrict U_core) :=
    hG2_mem.ae_eq (hv_grad.mono fun z hz => congrArg (fun A : Tensor => A.comp (J_ext z)) hz.symm)
  have hMom_rhs := capCutoffSol_momentum_rhs (unshearJacLp ha1 U_core hU_open hU_bnd) v_cap F_n_frob g_n_lp
    (unshearJacLp_ae ha1 U_core hU_open hU_bnd) hF_ae hg_ae hJv_mem hF_ten_mem
  have hStress_tot : MemLp (fun z => stress η (p_n_flat z)
      ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z))) 2 (volume.restrict U_core) :=
    memLp_stress_comp η hp_mem_U hG1_mem
  have hInt_stress : Integrable (fun z => frobeniusPairing
      (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
      ((fderiv ℝ ψ_flat z).comp (J_ext z))) (volume.restrict U_core) :=
    integrable_frobeniusPairing hStress_tot hG2_mem
  have hInt_Phi : Integrable (fun z => frobeniusPairing (Φ_n_flat z)
      ((fderiv ℝ ψ_flat z).comp (J_ext z))) (volume.restrict U_core) :=
    integrable_frobeniusPairing hΦ_mem_U hG2_mem
  have hInt_WT : Integrable (fun z => frobeniusPairing (wallTensorFlat b₁ a_n b_n_g z)
      ((fderiv ℝ ψ_flat z).comp (J_ext z))) (volume.restrict U_core) :=
    integrable_frobeniusPairing hWT_mem hG2_mem
  have hψ_mem_U : MemLp ψ_flat 2 (volume.restrict U_core) :=
    memLp_continuousOn_bounded hU_open hU_bnd hψf_cd.continuous
  have hf_mem_U : MemLp f_n_flat 2 (volume.restrict U_core) := by
    have hMemG := (Lp.memLp g_n_lp).ae_eq hg_ae
    have hWF_mem := memLp_wallForceFlat hRcap b₁ ha1 hb_cont.continuousOn hHor_le
    simpa only [add_sub_cancel_right] using memLp_sub_fun hMemG hWF_mem
  have hWF_mem : MemLp (wallForceFlat b₁ a_n b_n_g) 2 (volume.restrict U_core) :=
    memLp_wallForceFlat hRcap b₁ ha1 hb_cont.continuousOn hHor_le
  have hInt_f : Integrable (fun z => ⟪f_n_flat z, ψ_flat z⟫_ℝ) (volume.restrict U_core) :=
    integrable_inner_of_memLp hf_mem_U hψ_mem_U
  have hInt_WF : Integrable (fun z => ⟪wallForceFlat b₁ a_n b_n_g z, ψ_flat z⟫_ℝ) (volume.restrict U_core) :=
    integrable_inner_of_memLp hWF_mem hψ_mem_U
  have hMom_rhs_eq : rhsFunctional U_core (unshearJacLp ha1 U_core hU_open hU_bnd) F_n_frob g_n_lp v_cap =
      ∫ z in U_core,
        frobeniusPairing (- Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z) ((fderiv ℝ ψ_flat z).comp (J_ext z)) +
        ⟪f_n_flat z + wallForceFlat b₁ a_n b_n_g z, ψ_flat z⟫_ℝ := by
    have hStress_rhs_int := integrable_frobeniusPairing hF_ten_mem hG2_mem
    have hForce_rhs_int : Integrable (fun z => ⟪f_n_flat z + wallForceFlat b₁ a_n b_n_g z, ψ_flat z⟫_ℝ)
        (volume.restrict U_core) := integrable_inner_of_memLp (hf_mem_U.add hWF_mem) hψ_mem_U
    rw [hMom_rhs, integral_add hStress_rhs_int hForce_rhs_int]
    refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · filter_upwards [hv_grad] with z hGv
      exact congrArg (fun A : Tensor =>
        frobeniusPairing (-Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z) (A.comp (J_ext z))) hGv
    · filter_upwards [hv_val] with z hVv
      exact congrArg (fun v : Cartesian => ⟪f_n_flat z + wallForceFlat b₁ a_n b_n_g z, v⟫_ℝ) hVv
  have hDeriv_chain (z : Cartesian) :
      (fderiv ℝ ψ_flat z).comp (J_ext z) = fderiv ℝ ψ_phys (shear a_n z) := by
    have hD_p := (hψp_cd.differentiable (by simp) (shear a_n z)).hasFDerivAt
    have hD_s := ((contDiff_shear ha1).differentiable one_ne_zero z).hasFDerivAt
    have hD_f : fderiv ℝ ψ_flat z = (fderiv ℝ ψ_phys (shear a_n z)).comp (fderiv ℝ (shear a_n) z) :=
      (hD_p.comp z hD_s).fderiv
    rw [hD_f, ContinuousLinearMap.comp_assoc, fderiv_shear_comp_unshear ha1 z,
      ContinuousLinearMap.comp_id]
  have hFTC := exists_wallFTCLift_c1 hz₀2 hRcap hr_core_pos (by linarith)
    (show 0 < R_cap / 16 by positivity) hCore_wall b₁ hb₁_out hb₁_in ha1
    hb_cont.continuousOn (hψp_cd.of_le (by simp)) hψp_c hψf_supp
  rw [hMom_lhs_stress, hMom_rhs_eq] at hMom_flat
  have hSplit_rhs : (∫ z in U_core,
        frobeniusPairing (- Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z) ((fderiv ℝ ψ_flat z).comp (J_ext z)) +
        ⟪f_n_flat z + wallForceFlat b₁ a_n b_n_g z, ψ_flat z⟫_ℝ) =
      (- ∫ z in U_core, frobeniusPairing (Φ_n_flat z) ((fderiv ℝ ψ_flat z).comp (J_ext z))) +
      (∫ z in U_core, ⟪f_n_flat z, ψ_flat z⟫_ℝ) +
      ∫ z in U_core, frobeniusPairing (wallTensorFlat b₁ a_n b_n_g z) (fderiv ℝ ψ_phys (shear a_n z)) +
        ⟪wallForceFlat b₁ a_n b_n_g z, ψ_phys (shear a_n z)⟫_ℝ := by
    have hEq_integrand (z : Cartesian) :
        frobeniusPairing (- Φ_n_flat z + wallTensorFlat b₁ a_n b_n_g z) ((fderiv ℝ ψ_flat z).comp (J_ext z)) +
          ⟪f_n_flat z + wallForceFlat b₁ a_n b_n_g z, ψ_flat z⟫_ℝ =
        (- frobeniusPairing (Φ_n_flat z) ((fderiv ℝ ψ_flat z).comp (J_ext z))) +
          ⟪f_n_flat z, ψ_flat z⟫_ℝ +
          (frobeniusPairing (wallTensorFlat b₁ a_n b_n_g z) (fderiv ℝ ψ_phys (shear a_n z)) +
            ⟪wallForceFlat b₁ a_n b_n_g z, ψ_phys (shear a_n z)⟫_ℝ) := by
      simp only [← frobeniusInner_eq_pairing, map_add, map_neg, inner_add_left, inner_neg_left,
        hDeriv_chain z]
      dsimp only [ψ_flat]; ring
    simp_rw [hEq_integrand]
    have hInt_W1 : Integrable (fun z => frobeniusPairing (wallTensorFlat b₁ a_n b_n_g z)
        (fderiv ℝ ψ_phys (shear a_n z))) (volume.restrict U_core) := by
      simpa only [← hDeriv_chain] using hInt_WT
    have hInt_W2 : Integrable (fun z => ⟪wallForceFlat b₁ a_n b_n_g z, ψ_phys (shear a_n z)⟫_ℝ)
        (volume.restrict U_core) := hInt_WF
    have hSum := integral_add (hInt_Phi.neg.add hInt_f) (hInt_W1.add hInt_W2)
    have hLeft := integral_add hInt_Phi.neg hInt_f
    simp only [Pi.neg_apply, integral_neg] at hLeft
    simpa only [Pi.add_apply, Pi.neg_apply, hLeft] using hSum
  rw [hSplit_rhs, hFTC] at hMom_flat
  have hLHS_comb : (∫ z in U_core, frobeniusPairing
        (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) =
      (∫ z in U_core, frobeniusPairing
        (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)))
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) +
        ∫ z in U_core, frobeniusPairing (Φ_n_flat z) ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
    rw [← integral_add hInt_stress hInt_Phi]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [← frobeniusInner_eq_pairing, map_add, inner_add_left]
  have hMom_U : (∫ z in U_core, frobeniusPairing
        (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) =
      (∫ z in U_core, ⟪f_n_flat z, ψ_flat z⟫_ℝ) +
        ∫ w in ball w₀ r_core, ⟪b_n_g w, ψ_phys (normGraphPoint a_n w)⟫_ℝ * normAreaDensity a_n w := by
    linarith [hMom_flat, hLHS_comb]
  have hWall_eq : (∫ w in ball w₀ r_core, ⟪b_n_g w, ψ_phys (normGraphPoint a_n w)⟫_ℝ * normAreaDensity a_n w) =
      normWallPairing a_sh r_sm b_phys ψ := by
    have hMP_w : MeasurePreserving (fun w' : Transverse => w' + w₀) volume volume :=
      measurePreserving_add_right volume w₀
    have hPre_w : (fun w' : Transverse => w' + w₀) ⁻¹' ball w₀ r_core = ball (0 : Transverse) r_core := by
      ext w'; simp [mem_ball, dist_eq_norm]
    have hEmb_w : MeasurableEmbedding (fun w' : Transverse => w' + w₀) :=
      (Homeomorph.addRight w₀).toMeasurableEquiv.measurableEmbedding
    have hMP_ball : MeasurePreserving (fun w' : Transverse => w' + w₀)
        (volume.restrict (ball (0 : Transverse) r_core)) (volume.restrict (ball w₀ r_core)) := by
      simpa only [hPre_w] using hMP_w.restrict_preimage_emb hEmb_w (ball w₀ r_core)
    have hCont_w : Continuous (fun w : Transverse => ⟪b_n_g w, ψ_phys (normGraphPoint a_n w)⟫_ℝ * normAreaDensity a_n w) := by
      have hNG_cont : Continuous (normGraphPoint a_n) := by
        have hEqNG : normGraphPoint a_n = fun w : Transverse =>
            (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) + (a_n w) • axis 2 := by
          ext w i; fin_cases i <;> simp [normGraphPoint, axis]
        rw [hEqNG]
        have hL0 : Continuous (fun w : Transverse => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ)]) :=
          (((EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight (axis 0)) +
            ((EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight (axis 1))).continuous.congr fun w => by
              ext i; fin_cases i <;> simp [axis]
        exact hL0.add (ha1.continuous.smul continuous_const)
      have hDens_cont : Continuous (normAreaDensity a_n) :=
        (continuous_const.add ((ha1.continuous_fderiv one_ne_zero).norm.pow 2)).sqrt
      exact ((hb_cont.inner (hψp_cd.continuous.comp hNG_cont)).mul hDens_cont)
    rw [← hMP_ball.map_eq, integral_map hEmb_w.measurable.aemeasurable
      hCont_w.aestronglyMeasurable]
    have hNG_sub (w' : Transverse) : normGraphPoint a_n (w' + w₀) - y'_n = normGraphPoint a_sh w' := by
      ext i
      fin_cases i <;> simp [normGraphPoint, y'_n, a_sh]
    have hDens_eq (w' : Transverse) : normAreaDensity a_n (w' + w₀) = normAreaDensity a_sh w' := by
      have hD : fderiv ℝ a_sh w' = fderiv ℝ a_n (w' + w₀) := by
        have hAdd : HasFDerivAt (fun y : Transverse => y + w₀)
            (ContinuousLinearMap.id ℝ Transverse) w' := (hasFDerivAt_id w').add_const w₀
        have hAn := (ha1.differentiable one_ne_zero (w' + w₀)).hasFDerivAt
        have hComp := (hAn.comp w' hAdd).sub_const (a_n w₀)
        simpa only [a_sh, Function.comp_def, ContinuousLinearMap.comp_id] using hComp.fderiv
      simp [normAreaDensity, hD]
    have hB_eq (w' : Transverse) : b_n_g (w' + w₀) = b_phys (normGraphPoint a_sh w') := by
      have hH : Lemma05Statement.horizontal (normGraphPoint a_sh w') = w' := by
        ext i; fin_cases i <;> simp [normGraphPoint]
      change b_n_g (w' + w₀) = b_n_g (Lemma05Statement.horizontal (normGraphPoint a_sh w') + w₀)
      rw [hH]
    have hEq_int : (∫ w' in ball (0 : Transverse) r_core,
        ⟪b_n_g (w' + w₀), ψ_phys (normGraphPoint a_n (w' + w₀))⟫_ℝ * normAreaDensity a_n (w' + w₀)) =
        ∫ w' in ball (0 : Transverse) r_core,
          ⟪b_phys (normGraphPoint a_sh w'), ψ (normGraphPoint a_sh w')⟫_ℝ * normAreaDensity a_sh w' := by
      refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
      simp only [ψ_phys, hNG_sub w', hDens_eq w', hB_eq w']
    rw [hEq_int]
    have hZero_out : ∀ w' : Transverse, w' ∉ normWallPatch a_sh r_sm →
        ⟪b_phys (normGraphPoint a_sh w'), ψ (normGraphPoint a_sh w')⟫_ℝ * normAreaDensity a_sh w' = 0 := by
      intro w' hw'
      have hNG_out : normGraphPoint a_sh w' ∉ ball (0 : Cartesian) r_sm := by
        intro hMem
        apply hw'
        refine ⟨?_, hMem⟩
        rw [mem_ball, dist_zero_right] at hMem ⊢
        have hSq : ‖w'‖ ^ 2 ≤ ‖normGraphPoint a_sh w'‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_three]
          simp only [normGraphPoint, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          nlinarith [sq_nonneg (a_sh w')]
        exact ((sq_le_sq₀ (norm_nonneg w') (norm_nonneg _)).mp hSq).trans_lt hMem
      have hψ0 : ψ (normGraphPoint a_sh w') = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hNG_out (hψ_sub ht)
      simp [hψ0]
    have h1 : (∫ w' in ball (0 : Transverse) r_core,
        ⟪b_phys (normGraphPoint a_sh w'), ψ (normGraphPoint a_sh w')⟫_ℝ * normAreaDensity a_sh w') =
        ∫ w' : Transverse,
          ⟪b_phys (normGraphPoint a_sh w'), ψ (normGraphPoint a_sh w')⟫_ℝ * normAreaDensity a_sh w' :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w' hw' =>
        hZero_out w' fun hp => hw' (ball_subset_ball hr_sm_core hp.1)
    have h2 : normWallPairing a_sh r_sm b_phys ψ =
        ∫ w' : Transverse,
          ⟪b_phys (normGraphPoint a_sh w'), ψ (normGraphPoint a_sh w')⟫_ℝ * normAreaDensity a_sh w' :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hZero_out
    exact h1.trans h2.symm
  have hImg_open : IsOpen (T_inv '' Q_n) := T_homeo.isOpenMap Q_n hQ_open
  have hZero_U_diff : ∀ z ∈ U_core, z ∉ T_inv '' Q_n → ψ_flat z = 0 ∧ fderiv ℝ ψ_flat z = 0 := by
    intro z hzU hzNot
    have hNotBall : T_fwd z ∉ ball (0 : Cartesian) r_sm := by
      intro hMem
      apply hzNot
      refine ⟨T_fwd z, (hT_pre_Q z hzU).mpr hMem, hInv_fwd z⟩
    have hψ0 : ψ (T_fwd z) = 0 := image_eq_zero_of_notMem_tsupport fun ht => hNotBall (hψ_sub ht)
    have hD0 : fderiv ℝ ψ (T_fwd z) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun ht => hNotBall (hψ_sub ht)).fderiv_eq.trans (by simp)
    have hD_f : fderiv ℝ ψ_flat z = (fderiv ℝ ψ (T_fwd z)).comp (fderiv ℝ (shear a_n) z) := by
      have hD_p : HasFDerivAt ψ_phys (fderiv ℝ ψ (T_fwd z)) (shear a_n z) := by
        have hSub : HasFDerivAt (fun y : Cartesian => y - y'_n)
            (ContinuousLinearMap.id ℝ Cartesian) (shear a_n z) :=
          (hasFDerivAt_id (shear a_n z)).sub_const y'_n
        simpa only [ψ_phys, T_fwd, Function.comp_def, ContinuousLinearMap.comp_id] using
          ((hψ.differentiable (by simp) (T_fwd z)).hasFDerivAt.comp (shear a_n z) hSub)
      have hD_s := ((contDiff_shear ha1).differentiable one_ne_zero z).hasFDerivAt
      exact (hD_p.comp z hD_s).fderiv
    exact ⟨hψ0, by rw [hD_f, hD0, ContinuousLinearMap.zero_comp]⟩
  have hVol_LHS : (∫ z in U_core, frobeniusPairing
        (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) =
      ∫ y' in Q_n, frobeniusPairing (stress η (p_phys y') (G_phys y') + Φ_phys y') (fderiv ℝ ψ y') := by
    have hSub_img : (∫ z in U_core, frobeniusPairing
          (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
          ((fderiv ℝ ψ_flat z).comp (J_ext z))) =
        ∫ z in T_inv '' Q_n, frobeniusPairing
          (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
          ((fderiv ℝ ψ_flat z).comp (J_ext z)) := by
      rw [← integral_indicator hU_open.measurableSet, ← integral_indicator hImg_open.measurableSet]
      congr 1; ext z
      by_cases hzImg : z ∈ T_inv '' Q_n
      · simp [indicator_of_mem hzImg, indicator_of_mem (hImg_sub_U hzImg)]
      · by_cases hzU : z ∈ U_core
        · simp [indicator_of_notMem hzImg, indicator_of_mem hzU, (hZero_U_diff z hzU hzImg).2,
            frobeniusPairing]
        · simp [indicator_of_notMem hzImg, indicator_of_notMem hzU]
    rw [hSub_img]
    have hAESM : AEStronglyMeasurable (fun z => frobeniusPairing
        (stress η (p_n_flat z) ((operatorGradientProjection U_core u_n_flat z).comp (J_ext z)) + Φ_n_flat z)
        ((fderiv ℝ ψ_flat z).comp (J_ext z))) (volume.restrict (T_inv '' Q_n)) :=
      ((hInt_stress.add hInt_Phi).mono_measure hRest_le).aestronglyMeasurable.congr
        (Eventually.of_forall fun z => by
          simp only [Pi.add_apply, ← frobeniusInner_eq_pairing, map_add, inner_add_left])
    rw [← hMP_Q.map_eq, integral_map hEmb.measurable.aemeasurable (hMP_Q.map_eq.symm ▸ hAESM)]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    have hShear_T : shear a_n (T_inv y') = y' + y'_n := by dsimp [T_inv]; rw [shear_unshear]
    have hJ_T : J_ext (T_inv y') = fderiv ℝ (unshear a_n) (y' + y'_n) := by dsimp [J_ext]; rw [hShear_T]
    have hDf_T : (fderiv ℝ ψ_flat (T_inv y')).comp (J_ext (T_inv y')) = fderiv ℝ ψ y' := by
      rw [hDeriv_chain (T_inv y'), hShear_T]
      have hD_p : HasFDerivAt ψ_phys (fderiv ℝ ψ y') (y' + y'_n) := by
        have hSub : HasFDerivAt (fun y : Cartesian => y - y'_n)
            (ContinuousLinearMap.id ℝ Cartesian) (y' + y'_n) :=
          (hasFDerivAt_id (y' + y'_n)).sub_const y'_n
        have hD : HasFDerivAt ψ (fderiv ℝ ψ y') (y' + y'_n - y'_n) := by
          rw [add_sub_cancel_right]
          exact (hψ.differentiable (by simp) y').hasFDerivAt
        simpa only [ψ_phys, Function.comp_def, ContinuousLinearMap.comp_id] using
          hD.comp (y' + y'_n) hSub
      exact hD_p.fderiv
    dsimp only
    rw [hDf_T]
    simp only [p_phys, G_phys, Φ_phys, hJ_T]
  have hVol_RHS : (∫ z in U_core, ⟪f_n_flat z, ψ_flat z⟫_ℝ) =
      ∫ y' in Q_n, ⟪f_phys y', ψ y'⟫_ℝ := by
    have hSub_img : (∫ z in U_core, ⟪f_n_flat z, ψ_flat z⟫_ℝ) =
        ∫ z in T_inv '' Q_n, ⟪f_n_flat z, ψ_flat z⟫_ℝ := by
      rw [← integral_indicator hU_open.measurableSet, ← integral_indicator hImg_open.measurableSet]
      congr 1; ext z
      by_cases hzImg : z ∈ T_inv '' Q_n
      · simp [indicator_of_mem hzImg, indicator_of_mem (hImg_sub_U hzImg)]
      · by_cases hzU : z ∈ U_core
        · simp [indicator_of_notMem hzImg, indicator_of_mem hzU, (hZero_U_diff z hzU hzImg).1]
        · simp [indicator_of_notMem hzImg, indicator_of_notMem hzU]
    rw [hSub_img]
    have hAESM : AEStronglyMeasurable (fun z => ⟪f_n_flat z, ψ_flat z⟫_ℝ) (volume.restrict (T_inv '' Q_n)) :=
      (hInt_f.mono_measure hRest_le).aestronglyMeasurable
    rw [← hMP_Q.map_eq, integral_map hEmb.measurable.aemeasurable (hMP_Q.map_eq.symm ▸ hAESM)]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    have hPsi_T : ψ_flat (T_inv y') = ψ y' := by dsimp [ψ_flat, ψ_phys, T_inv]; rw [shear_unshear, add_sub_cancel_right]
    simp only [f_phys, hPsi_T]
  rw [hVol_LHS, hVol_RHS, hWall_eq] at hMom_U
  exact hMom_U

lemma exists_capShift_halfBall {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {R_cap : ℝ} (hRcap : 0 < R_cap) :
    ∃ (ρ_flat : Cartesian → ℝ) (O : Set Cartesian),
      ContDiff ℝ ∞ ρ_flat ∧
      HasCompactSupport ρ_flat ∧
      (∀ z, 0 ≤ ρ_flat z) ∧
      (∀ z ∈ ball z₀ (R_cap / 2), ρ_flat z = 0) ∧
      IsOpen O ∧ O.Nonempty ∧ O ⊆ ball z₀ R_cap ∩ {z | 0 < z 2} ∧
      (∀ z ∈ O, 0 < ρ_flat z) := by
  let c_sh : Cartesian := z₀ + (3 * R_cap / 4) • axis 2
  have hrIn : 0 < R_cap / 32 := by linarith
  have hrOut : R_cap / 32 < R_cap / 16 := by linarith
  let ρb : ContDiffBump c_sh := ⟨R_cap / 32, R_cap / 16, hrIn, hrOut⟩
  let ρ_flat : Cartesian → ℝ := ρb
  let O : Set Cartesian := ball c_sh (R_cap / 32)
  have hAxis_norm : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
  have hDist_c_z₀ : dist c_sh z₀ = 3 * R_cap / 4 := by
    rw [dist_eq_norm]
    have hSub : c_sh - z₀ = (3 * R_cap / 4) • axis 2 := add_sub_cancel_left z₀ _
    rw [hSub, norm_smul, Real.norm_of_nonneg (by positivity), hAxis_norm, mul_one]
  refine ⟨ρ_flat, O, ρb.contDiff, ρb.hasCompactSupport, fun _ => ρb.nonneg, ?_,
    isOpen_ball, ⟨c_sh, mem_ball_self hrIn⟩, ?_, ?_⟩
  · intro z hz
    have hz_lt : dist z z₀ < R_cap / 2 := mem_ball.mp hz
    have hNotSupp : z ∉ Function.support ρ_flat := by
      rw [ρb.support_eq, mem_ball, not_lt]
      have hTri : dist c_sh z₀ ≤ dist c_sh z + dist z z₀ := dist_triangle c_sh z z₀
      rw [dist_comm c_sh z, hDist_c_z₀] at hTri
      change R_cap / 16 ≤ dist z c_sh
      linarith
    exact Function.notMem_support.mp hNotSupp
  · intro z hz
    have hz_lt : dist z c_sh < R_cap / 32 := mem_ball.mp hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      calc
        dist z z₀ ≤ dist z c_sh + dist c_sh z₀ := dist_triangle z c_sh z₀
        _ < R_cap / 32 + 3 * R_cap / 4 := by linarith [hDist_c_z₀]
        _ < R_cap := by linarith
    · change 0 < z 2
      have hDiff2 : |z 2 - c_sh 2| < R_cap / 32 := by
        have hProj : ‖(EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ) (z - c_sh)‖ ≤
            ‖(EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)‖ * ‖z - c_sh‖ :=
          (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).le_opNorm (z - c_sh)
        have hProj_norm : ‖(EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]
            exact PiLp.norm_apply_le v 2
        have hAbs : |z 2 - c_sh 2| ≤ ‖z - c_sh‖ := by
          calc
            |z 2 - c_sh 2| = ‖(EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ) (z - c_sh)‖ := by
              rw [Real.norm_eq_abs]; rfl
            _ ≤ 1 * ‖z - c_sh‖ :=
              hProj.trans (mul_le_mul_of_nonneg_right hProj_norm (norm_nonneg _))
            _ = ‖z - c_sh‖ := one_mul _
        exact hAbs.trans_lt (by rwa [← dist_eq_norm])
      have hc2 : c_sh 2 = 3 * R_cap / 4 := by
        dsimp only [c_sh]
        simp [axis, hz₀2]
      have hLow : -(R_cap / 32) < z 2 - c_sh 2 := (abs_lt.mp hDiff2).1
      linarith
  · intro z hz
    have hOne : ρ_flat z = 1 := ρb.one_of_mem_closedBall (ball_subset_closedBall hz)
    linarith

/-- A cap around a point on the flattened wall maps into the outer physical chart
when its horizontal projection stays in the graph extension region and its displacement
from the wall point is less than the remaining radial margin. -/
lemma shear_closedBall_subset_of_local_graph_control
    {a a_ext : Transverse → ℝ} {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {R r_mid r_cap r_control δ_w : ℝ} (hcap_control : r_cap < r_control)
    (hcap_delta : r_cap ≤ δ_w)
    (hWall : normGraphPoint a (Lemma05NormalShear.horizontal z₀) ∈ closedBall (0 : Cartesian) r_mid)
    (hAgree : EqOn a_ext a (closedBall (Lemma05NormalShear.horizontal z₀) δ_w))
    (hGraph : ∀ y ∈ ball (0 : Cartesian) r_control,
      ‖y‖ + |a (Lemma05NormalShear.horizontal y + Lemma05NormalShear.horizontal z₀) - a (Lemma05NormalShear.horizontal z₀)| < R - r_mid) :
    shear a_ext '' closedBall z₀ r_cap ⊆ ball (0 : Cartesian) R := by
  rintro _ ⟨z, hz, rfl⟩
  have hDz : ‖z - z₀‖ ≤ r_cap := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hDX : z - z₀ ∈ ball (0 : Cartesian) r_control :=
    mem_ball_zero_iff.mpr (hDz.trans_lt hcap_control)
  have hHor : ‖Lemma05NormalShear.horizontal (z - z₀)‖ ≤ ‖z - z₀‖ := by
    have hNorm := (Lemma05CurvedFlattening.horizontalCLM.le_opNorm (z - z₀)).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)
    have hEq : Lemma05CurvedFlattening.horizontalCLM (z - z₀) = Lemma05NormalShear.horizontal (z - z₀) := by
      ext i
      fin_cases i <;> rfl
    rw [hEq] at hNorm
    exact hNorm
  have hw : Lemma05NormalShear.horizontal z ∈ closedBall (Lemma05NormalShear.horizontal z₀) δ_w := by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    exact hHor.trans (hDz.trans hcap_delta)
  have hWall_eq : normGraphPoint a (Lemma05NormalShear.horizontal z₀) = z₀ + a (Lemma05NormalShear.horizontal z₀) • axis 2 := by
    ext i
    fin_cases i <;> simp [normGraphPoint, axis, hz₀2, horizontal_apply]
  have hDisplacement : shear a_ext z - normGraphPoint a (Lemma05NormalShear.horizontal z₀) =
      (z - z₀) + (a (Lemma05NormalShear.horizontal z) - a (Lemma05NormalShear.horizontal z₀)) • axis 2 := by
    rw [hWall_eq]
    dsimp only [shear]
    rw [hAgree hw, sub_smul]
    abel
  have hAxis : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
  have hL : ‖z - z₀‖ + |a (Lemma05NormalShear.horizontal z) - a (Lemma05NormalShear.horizontal z₀)| < R - r_mid := by
    simpa only [map_sub, sub_add_cancel] using hGraph (z - z₀) hDX
  rw [mem_ball_zero_iff]
  calc
    ‖shear a_ext z‖ ≤ ‖shear a_ext z - normGraphPoint a (Lemma05NormalShear.horizontal z₀)‖ +
        ‖normGraphPoint a (Lemma05NormalShear.horizontal z₀)‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖z - z₀‖ + |a (Lemma05NormalShear.horizontal z) - a (Lemma05NormalShear.horizontal z₀)| + r_mid := by
      rw [hDisplacement]
      exact add_le_add
        ((norm_add_le _ _).trans_eq (by rw [norm_smul, hAxis, mul_one, Real.norm_eq_abs]))
        (mem_closedBall_zero_iff.mp hWall)
    _ < R := by linarith only [hL]

lemma capCutoffData_collar_split
    (η : ℝ) (b₁ : ContDiffBump (0 : ℝ)) (a_ext : Transverse → ℝ)
    (b_g : Transverse → Cartesian) (ψ_w : Transverse → ℝ)
    (χ_rad : Cartesian → ℝ) (J_ext : Cartesian → Tensor)
    (u f : Cartesian → Cartesian) (G Φ : Cartesian → Tensor) (p d : Cartesian → ℝ)
    (E_u : Cartesian → Tensor) (f_chi : Cartesian → Cartesian)
    (hEu_def : ∀ z, E_u z = ((fderiv ℝ χ_rad z).comp (J_ext z)).smulRight (u (shear a_ext z)))
    (hf_chi_def : ∀ z, f_chi z = - ∑ i : Fin 3,
      ((fderiv ℝ χ_rad z) (J_ext z (EuclideanSpace.single i 1))) •
        ((stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
          wallTensorFlat b₁ a_ext b_g z) (EuclideanSpace.single i 1))) :
    let F_a_ten := fun z => (2 * η) • strain (E_u z) - χ_rad z • Φ (shear a_ext z) +
      χ_rad z • wallTensorFlat b₁ a_ext b_g z
    let g_a_fun := fun z => χ_rad z • f (shear a_ext z) +
      χ_rad z • wallForceFlat b₁ a_ext b_g z + f_chi z
    let d_a_fun := fun z => χ_rad z * d (shear a_ext z) + divergenceOf (E_u z)
    let F_collar := fun z => (2 * η) • strain (E_u z) +
      (χ_rad z • wallTensorFlat b₁ a_ext b_g z -
        wallTensorFlat b₁ a_ext (fun w => ψ_w w • b_g w) z)
    let g_collar := fun z =>
      (χ_rad z • wallForceFlat b₁ a_ext b_g z -
        wallForceFlat b₁ a_ext (fun w => ψ_w w • b_g w) z) + f_chi z
    let d_collar := fun z => divergenceOf (E_u z)
    (∀ z, F_a_ten z = - (χ_rad z • Φ (shear a_ext z)) +
        wallTensorFlat b₁ a_ext (fun w => ψ_w w • b_g w) z + F_collar z) ∧
    (∀ z, g_a_fun z = χ_rad z • f (shear a_ext z) +
        wallForceFlat b₁ a_ext (fun w => ψ_w w • b_g w) z + g_collar z) ∧
    (∀ z, d_a_fun z = χ_rad z * d (shear a_ext z) + d_collar z) ∧
    (∀ {S : Set Cartesian},
      (∀ z ∈ S, χ_rad z = 1 ∧ fderiv ℝ χ_rad z = 0 ∧
        ψ_w (Lemma05NormalShear.horizontal z) = 1) →
      ∀ z ∈ S, F_collar z = 0 ∧ g_collar z = 0 ∧ d_collar z = 0) := by
  intro F_a_ten g_a_fun d_a_fun F_collar g_collar d_collar
  refine ⟨fun z => ?_, fun z => ?_, fun _ => rfl, fun hS z hz => ?_⟩
  · dsimp only [F_a_ten, F_collar]
    abel
  · dsimp only [g_a_fun, g_collar]
    abel
  · obtain ⟨hχ1, hDχ0, hψ1⟩ := hS z hz
    have hEu0 : E_u z = 0 := by
      rw [hEu_def z, hDχ0, ContinuousLinearMap.zero_comp]
      apply ContinuousLinearMap.ext
      intro v
      simp
    have hf0 : f_chi z = 0 := by
      rw [hf_chi_def z, hDχ0]
      simp
    have hWT_eq : wallTensorFlat b₁ a_ext (fun w => ψ_w w • b_g w) z =
        wallTensorFlat b₁ a_ext b_g z := by
      dsimp only [wallTensorFlat]
      rw [hψ1, one_smul]
    have hWF_eq : wallForceFlat b₁ a_ext (fun w => ψ_w w • b_g w) z =
        wallForceFlat b₁ a_ext b_g z := by
      dsimp only [wallForceFlat]
      rw [hψ1, one_smul]
    have hStrain0 : strain (0 : Tensor) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [strain]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [F_collar]
      rw [hEu0, hStrain0, hχ1, one_smul, hWT_eq, sub_self, add_zero]
      ext v i
      simp
    · dsimp only [g_collar]
      rw [hf0, add_zero, hχ1, one_smul, hWF_eq, sub_self]
    · dsimp only [d_collar]
      rw [hEu0]
      exact divergenceCLM.map_zero

/-- The cap mixed equation and its exact Hilbert right-hand side, retained
to transport an approximant to a different reference graph. -/
def CapMixedEquationWitness
    (η : ℝ) (z₀ : Cartesian) (R_cap : ℝ)
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (b₁ : ContDiffBump (0 : ℝ))
    {ρ : Cartesian → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (Φ : Cartesian → Tensor) (f : Cartesian → Cartesian) (d : Cartesian → ℝ)
    (b : Transverse → Cartesian)
    (u : CapVelocity (ball z₀ R_cap ∩ {z : Cartesian | 0 < z 2}))
    (p : Lemma02ZeroTrace.ScalarLp (ball z₀ R_cap ∩ {z : Cartesian | 0 < z 2})) : Prop :=
  let U := ball z₀ R_cap ∩ {z : Cartesian | 0 < z 2}
  ∃ (F : FrobeniusLp U) (g : Lemma02WeakH1Closed.VelocityLp U) (d₀ : Lemma02ZeroTrace.ScalarLp U),
    ((F : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (- Φ z + wallTensorFlat b₁ a b z)) ∧
    ((g : Cartesian → Cartesian) =ᵐ[volume.restrict U] fun z => f z + wallForceFlat b₁ a b z) ∧
    ((d₀ : Cartesian → ℝ) =ᵐ[volume.restrict U] d) ∧
    ∀ (hU : IsOpen U) (hUb : Bornology.IsBounded U),
      let J := unshearJacLp (ha.of_le (by simp)) U hU hUb
      chartMixedOperator U η J (oneScalarLp U hUb) (shiftScalarLp hρ hρc) (u, p) =
        (rhsFunctional U J F g, d₀)

/-- A smooth approximating sequence of volume and wall data gives exact
weak Stokes solutions on the recentered physical patches, eventually in
the approximation index. Their fixed-cap velocity and pressure converge
in the mixed Hilbert norm, with no change of the local momentum equation. -/
theorem exists_smooth_mixed_cap_sequence_with_witnesses
    {η R_cap r_core r_sm : ℝ} (hη : 0 < η) (hRcap : 0 < R_cap)
    (hCore : 0 < r_core) (hSmCore : r_sm ≤ r_core)
    (hCoreWall : r_core + R_cap / 16 < R_cap)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {a_ext : Transverse → ℝ} {a_n : ℕ → Transverse → ℝ}
    (ha_ext : ContDiff ℝ 2 a_ext) (ha_n : ∀ n, ContDiff ℝ ∞ (a_n n))
    {S : Set Transverse}
    (hGraphFit : ∀ n (y : Cartesian), y ∈ ball 0 r_sm →
      ‖y‖ + |a_n n (Lemma05NormalShear.horizontal y + Lemma05NormalShear.horizontal z₀) -
        a_n n (Lemma05NormalShear.horizontal z₀)| < r_core)
    (hDa : TendstoUniformlyOn (fun n => fderiv ℝ (a_n n)) (fderiv ℝ a_ext) atTop S)
    (b₁ : ContDiffBump (0 : ℝ)) (hBump : b₁.rOut < R_cap / 16)
    {ρ_flat : Cartesian → ℝ} (hρ : Continuous ρ_flat) (hρc : HasCompactSupport ρ_flat)
    (hρnn : ∀ z, 0 ≤ ρ_flat z) (hρZero : ∀ z ∈ ball z₀ r_core, ρ_flat z = 0)
    {O : Set Cartesian} (hO : IsOpen O) (hONe : O.Nonempty)
    (hρPos : ∀ z ∈ O, 0 < ρ_flat z)
    {Φ_n : ℕ → Cartesian → Tensor} {f_n : ℕ → Cartesian → Cartesian}
    {d_n : ℕ → Cartesian → ℝ} {b_n : ℕ → Transverse → Cartesian}
    (hΦ : ∀ n, ContDiff ℝ ∞ (Φ_n n)) (hf : ∀ n, ContDiff ℝ ∞ (f_n n))
    (hd : ∀ n, ContDiff ℝ ∞ (d_n n)) (hb : ∀ n, ContDiff ℝ ∞ (b_n n)) :
    let U := ball z₀ R_cap ∩ {z : Cartesian | 0 < z 2}
    (∀ z ∈ U, Lemma05NormalShear.horizontal z ∈ S) →
    O ⊆ U →
    ∀ (u₀ : CapVelocity U) (p₀ : Lemma02ZeroTrace.ScalarLp U)
      (F₀ : FrobeniusLp U) (g₀ : Lemma02WeakH1Closed.VelocityLp U) (d₀ : Lemma02ZeroTrace.ScalarLp U),
      let F_n_raw := fun n z =>
        Lemma03PhysicalGradient.cartesianFrobenius (- Φ_n n z + wallTensorFlat b₁ (a_n n) (b_n n) z)
      let g_n_raw := fun n z => f_n n z + wallForceFlat b₁ (a_n n) (b_n n) z
      (∀ (hU : IsOpen U) (hUb : Bornology.IsBounded U),
        let J₀ := unshearJacLp (ha_ext.of_le (by simp)) U hU hUb
        chartMixedOperator U η J₀ (oneScalarLp U hUb) (shiftScalarLp hρ hρc) (u₀, p₀) =
          (rhsFunctional U J₀ F₀ g₀, d₀)) →
      Tendsto (fun n => eLpNorm (fun z => F_n_raw n z - F₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => g_n_raw n z - g₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => d_n n z - d₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      ∃ u_n : ℕ → CapVelocity U, ∃ p_n : ℕ → Lemma02ZeroTrace.ScalarLp U,
        Tendsto (fun n => (u_n n, p_n n)) atTop (𝓝 (u₀, p₀)) ∧
        Tendsto (fun n => velocityProjection U (u_n n)) atTop (𝓝 (velocityProjection U u₀)) ∧
        Tendsto (fun n => p_n n) atTop (𝓝 p₀) ∧
        (∀ᶠ n in atTop, CapMixedEquationWitness η z₀ R_cap (ha_n n) b₁ hρ hρc
          (Φ_n n) (f_n n) (d_n n) (b_n n) (u_n n) (p_n n)) ∧
        ∀ᶠ n in atTop,
          let w₀ := Lemma05NormalShear.horizontal z₀
          let a_sh : Transverse → ℝ := fun w => a_n n (w + w₀) - a_n n w₀
          let y₀ := normGraphPoint (a_n n) w₀
          let T : Cartesian → Cartesian := fun y => unshear (a_n n) (y + y₀)
          let Q := {y : Cartesian | y ∈ ball 0 r_sm ∧ a_sh (Lemma05Statement.horizontal y) < y 2}
          LocalWeakSolution η Q (ball 0 r_sm) (normWallPairing a_sh r_sm)
            (fun y => velocityProjection U (u_n n) (T y))
            (fun y => (operatorGradientProjection U (u_n n) (T y)).comp
              (fderiv ℝ (unshear (a_n n)) (y + y₀)))
            (fun y => p_n n (T y)) (fun y => f_n n (T y)) (fun y => Φ_n n (T y)) (fun y => d_n n (T y))
            (fun y => b_n n (Lemma05Statement.horizontal y + w₀)) := by
  intro U hS hOU u₀ p₀ F₀ g₀ d₀ F_n_raw g_n_raw hInitial hF₀ hg₀ hd₀
  have hU : IsOpen U := isOpen_ball.inter Lemma05HalfSpaceTraction.isOpen_halfSpace
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hUne : U.Nonempty := by
    refine ⟨z₀ + (R_cap / 2) • axis 2, ?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hRcap), show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single],
        mul_one]
      linarith
    · simp [axis, hz₀2]
      linarith
  have hUC : Convex ℝ U := (convex_ball z₀ R_cap).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).isLinear 0)
  have hHor (z : Cartesian) :
      ‖Lemma05NormalShear.horizontal z - Lemma05NormalShear.horizontal z₀‖ ≤ ‖z - z₀‖ := by
    rw [← map_sub]
    exact (Lemma05CurvedFlattening.horizontalCLM.le_opNorm (z - z₀)).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)
  have ha_n' (n : ℕ) : ContDiff ℝ 1 (a_n n) := (ha_n n).of_le (by simp)
  have hFMem (n : ℕ) : MemLp (F_n_raw n) 2 (volume.restrict U) :=
    memLp_cartesianFrobenius <| memLp_add_fun
      (memLp_continuousOn_bounded hU hUb (hΦ n).continuous.neg)
      (memLp_wallTensorFlat hRcap b₁ (ha_n' n) (hb n).continuous.continuousOn hHor)
  have hgMem (n : ℕ) : MemLp (g_n_raw n) 2 (volume.restrict U) :=
    memLp_add_fun (memLp_continuousOn_bounded hU hUb (hf n).continuous)
      (memLp_wallForceFlat hRcap b₁ (ha_n' n) (hb n).continuous.continuousOn hHor)
  have hdMem (n : ℕ) : MemLp (d_n n) 2 (volume.restrict U) :=
    memLp_continuousOn_bounded hU hUb (hd n).continuous
  let F_lp : ℕ → FrobeniusLp U := fun n => (hFMem n).toLp (F_n_raw n)
  let g_lp : ℕ → Lemma02WeakH1Closed.VelocityLp U := fun n => (hgMem n).toLp (g_n_raw n)
  let d_lp : ℕ → Lemma02ZeroTrace.ScalarLp U := fun n => (hdMem n).toLp (d_n n)
  have hFT : Tendsto F_lp atTop (𝓝 F₀) := by
    simpa only [Lp.toLp_coeFn] using tendsto_toLp_of_eLpNorm hFMem (Lp.memLp F₀) hF₀
  have hgT : Tendsto g_lp atTop (𝓝 g₀) := by
    simpa only [Lp.toLp_coeFn] using tendsto_toLp_of_eLpNorm hgMem (Lp.memLp g₀) hg₀
  have hdT : Tendsto d_lp atTop (𝓝 d₀) := by
    simpa only [Lp.toLp_coeFn] using tendsto_toLp_of_eLpNorm hdMem (Lp.memLp d₀) hd₀
  have hJT := tendsto_unshearJacLp hU hUb hS ha_n' (ha_ext.of_le (by simp)) hDa
  have hInv := chartMixedOperator_shear_conj ha_ext hU hUb hUne hUC hO hONe hOU hρ hρc hρnn hρPos hη
  let J_n := fun n => unshearJacLp (ha_n' n) U hU hUb
  let w_one := oneScalarLp U hUb
  let s_shift := shiftScalarLp (U := U) hρ hρc
  let sol : ℕ → CapVelocity U × Lemma02ZeroTrace.ScalarLp U := fun n =>
    (chartMixedOperator U η (J_n n) w_one s_shift).inverse (rhsFunctional U (J_n n) (F_lp n) (g_lp n), d_lp n)
  obtain ⟨hEq, hSol, hu, _, _, hp⟩ :=
    tendsto_chartMixedSolve U η w_one s_shift hJT hFT hgT hdT hInv (hInitial hU hUb)
  refine ⟨fun n => (sol n).1, fun n => (sol n).2, hSol, hu, hp, ?_, ?_⟩
  · exact hEq.mono fun n hn => ⟨F_lp n, g_lp n, d_lp n, (hFMem n).coeFn_toLp,
      (hgMem n).coeFn_toLp, (hdMem n).coeFn_toLp, fun _ _ => hn⟩
  · filter_upwards [hEq] with n hn
    exact capApproxSol_physical_pde (ha_n n) hz₀2 hRcap hCore hSmCore (fun y hy => hGraphFit n y hy)
      b₁ hBump b₁.rIn_pos hCoreWall hρ hρc hρZero
      (memLp_continuousOn_bounded hU hUb (hΦ n).continuous) (hb n).continuous
      (hFMem n).coeFn_toLp (hgMem n).coeFn_toLp (hdMem n).coeFn_toLp (fun _ _ => hn)

theorem exists_smooth_mixed_cap_sequence
    {η R_cap r_core r_sm : ℝ} (hη : 0 < η) (hRcap : 0 < R_cap)
    (hCore : 0 < r_core) (hSmCore : r_sm ≤ r_core)
    (hCoreWall : r_core + R_cap / 16 < R_cap)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    {a_ext : Transverse → ℝ} {a_n : ℕ → Transverse → ℝ}
    (ha_ext : ContDiff ℝ 2 a_ext) (ha_n : ∀ n, ContDiff ℝ ∞ (a_n n))
    {S : Set Transverse}
    (hGraphFit : ∀ n (y : Cartesian), y ∈ ball 0 r_sm →
      ‖y‖ + |a_n n (Lemma05NormalShear.horizontal y + Lemma05NormalShear.horizontal z₀) -
        a_n n (Lemma05NormalShear.horizontal z₀)| < r_core)
    (hDa : TendstoUniformlyOn (fun n => fderiv ℝ (a_n n)) (fderiv ℝ a_ext) atTop S)
    (b₁ : ContDiffBump (0 : ℝ)) (hBump : b₁.rOut < R_cap / 16)
    {ρ_flat : Cartesian → ℝ} (hρ : Continuous ρ_flat) (hρc : HasCompactSupport ρ_flat)
    (hρnn : ∀ z, 0 ≤ ρ_flat z) (hρZero : ∀ z ∈ ball z₀ r_core, ρ_flat z = 0)
    {O : Set Cartesian} (hO : IsOpen O) (hONe : O.Nonempty)
    (hρPos : ∀ z ∈ O, 0 < ρ_flat z)
    {Φ_n : ℕ → Cartesian → Tensor} {f_n : ℕ → Cartesian → Cartesian}
    {d_n : ℕ → Cartesian → ℝ} {b_n : ℕ → Transverse → Cartesian}
    (hΦ : ∀ n, ContDiff ℝ ∞ (Φ_n n)) (hf : ∀ n, ContDiff ℝ ∞ (f_n n))
    (hd : ∀ n, ContDiff ℝ ∞ (d_n n)) (hb : ∀ n, ContDiff ℝ ∞ (b_n n)) :
    let U := ball z₀ R_cap ∩ {z : Cartesian | 0 < z 2}
    (∀ z ∈ U, Lemma05NormalShear.horizontal z ∈ S) →
    O ⊆ U →
    ∀ (u₀ : CapVelocity U) (p₀ : Lemma02ZeroTrace.ScalarLp U)
      (F₀ : FrobeniusLp U) (g₀ : Lemma02WeakH1Closed.VelocityLp U) (d₀ : Lemma02ZeroTrace.ScalarLp U),
      let F_n_raw := fun n z =>
        Lemma03PhysicalGradient.cartesianFrobenius (- Φ_n n z + wallTensorFlat b₁ (a_n n) (b_n n) z)
      let g_n_raw := fun n z => f_n n z + wallForceFlat b₁ (a_n n) (b_n n) z
      (∀ (hU : IsOpen U) (hUb : Bornology.IsBounded U),
        let J₀ := unshearJacLp (ha_ext.of_le (by simp)) U hU hUb
        chartMixedOperator U η J₀ (oneScalarLp U hUb) (shiftScalarLp hρ hρc) (u₀, p₀) =
          (rhsFunctional U J₀ F₀ g₀, d₀)) →
      Tendsto (fun n => eLpNorm (fun z => F_n_raw n z - F₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => g_n_raw n z - g₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => d_n n z - d₀ z) 2 (volume.restrict U)) atTop (𝓝 0) →
      ∃ u_n : ℕ → CapVelocity U, ∃ p_n : ℕ → Lemma02ZeroTrace.ScalarLp U,
        Tendsto (fun n => (u_n n, p_n n)) atTop (𝓝 (u₀, p₀)) ∧
        Tendsto (fun n => velocityProjection U (u_n n)) atTop (𝓝 (velocityProjection U u₀)) ∧
        Tendsto (fun n => p_n n) atTop (𝓝 p₀) ∧
        ∀ᶠ n in atTop,
          let w₀ := Lemma05NormalShear.horizontal z₀
          let a_sh : Transverse → ℝ := fun w => a_n n (w + w₀) - a_n n w₀
          let y₀ := normGraphPoint (a_n n) w₀
          let T : Cartesian → Cartesian := fun y => unshear (a_n n) (y + y₀)
          let Q := {y : Cartesian | y ∈ ball 0 r_sm ∧ a_sh (Lemma05Statement.horizontal y) < y 2}
          LocalWeakSolution η Q (ball 0 r_sm) (normWallPairing a_sh r_sm)
            (fun y => velocityProjection U (u_n n) (T y))
            (fun y => (operatorGradientProjection U (u_n n) (T y)).comp
              (fderiv ℝ (unshear (a_n n)) (y + y₀)))
            (fun y => p_n n (T y)) (fun y => f_n n (T y)) (fun y => Φ_n n (T y)) (fun y => d_n n (T y))
            (fun y => b_n n (Lemma05Statement.horizontal y + w₀)) := by
  intro U hS hOU u₀ p₀ F₀ g₀ d₀ F_n_raw g_n_raw hInitial hF₀ hg₀ hd₀
  obtain ⟨u_n, p_n, hSol, hu, hp, _, hPDE⟩ :=
    exists_smooth_mixed_cap_sequence_with_witnesses hη hRcap hCore hSmCore hCoreWall hz₀2 ha_ext ha_n
      hGraphFit hDa b₁ hBump hρ hρc hρnn hρZero hO hONe hρPos hΦ hf hd hb
      hS hOU u₀ p₀ F₀ g₀ d₀ hInitial hF₀ hg₀ hd₀
  exact ⟨u_n, p_n, hSol, hu, hp, hPDE⟩

end CapCutoffAndApproximation

section AffineWallPatch

/-- Wall-centered weak Hölder estimate in coordinates in which the ambient
chart ball is centered at zero and the written graph gives the wall. -/
def NormalizedWallPatchWeakHolderInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 →
    ∀ (k : ℕ) (r_mid R K : ℝ), 0 < r_mid → r_mid < R → 0 ≤ K →
      ∃ r_sub C : ℝ, 0 < r_sub ∧ 0 ≤ C ∧
        ∀ (a : Transverse → ℝ), HolderData (ball (0 : Transverse) R) a (max 2 (k + 1)) β K →
          ∀ (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
            (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
            (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
            let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
            LocalWeakSolution η Q (ball 0 R) (normWallPairing a R) u G p f Φ d b →
            ForceBound Q β f Bf k →
            HolderData Q Φ k β BΦ →
            HolderData Q d k β Bd →
            HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k β Bb →
            ∀ w ∈ normWallPatch a R, normGraphPoint a w ∈ closedBall 0 r_mid →
            let Vw := Q ∩ ball (normGraphPoint a w) r_sub
            let B := C * (Bf + BΦ + Bd + Bb + l2Norm Q u + l2Norm Q p)
            ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
              ur =ᵐ[volume.restrict Vw] u ∧ pr =ᵐ[volume.restrict Vw] p ∧
              HolderData Vw ur (k + 1) β B ∧ HolderData Vw pr k β B

private lemma holderData_compCLM_contraction {E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) (hL : ‖L‖ ≤ 1) {S : Set E} {g : E → F₁}
    {k : ℕ} {β B : ℝ} (hg : HolderData S g k β B) :
    HolderData S (fun x => L (g x)) k β B :=
  Lemma05CurvedFlattening.holderData_mono
    (Lemma05CurvedFlattening.holderData_compCLM L hg)
    (mul_le_of_le_one_left (holderBudget_nonneg hg.choose_spec) hL)

private def normConjTensor (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) : Tensor →L[ℝ] Tensor :=
  (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian e.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma normConjTensor_le_one (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    ‖normConjTensor e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro v
  change ‖e (A (e.symm v))‖ ≤ ‖A‖ * ‖v‖
  rw [e.norm_map, ← e.symm.norm_map v]
  exact A.le_opNorm (e.symm v)

private lemma nChartToPhys_dist (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (x y : Cartesian) : dist (nChartToPhys c e x) (nChartToPhys c e y) = dist x y := by
  simp only [nChartToPhys, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, e.symm.norm_map]

private lemma nPhysToChart_eq_affine (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    nPhysToChart c e = nChartToPhys (-e c) e.symm := by
  funext x
  simp only [nPhysToChart, nChartToPhys, LinearIsometryEquiv.symm_symm, map_sub]
  abel

private lemma nChartToPhys_eq_affine (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    nChartToPhys c e = nPhysToChart (-e c) e.symm := by
  funext y
  simp only [nPhysToChart, nChartToPhys, sub_neg_eq_add, map_add, e.symm_apply_apply]
  abel

/-- Transport the normalized wall-centered estimate back through the outer
chart's rigid motion, preserving its radius and budget. -/
theorem wall_patch_weak_holder_of_normalized
    (hNormalized : NormalizedWallPatchWeakHolderInput) :
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 →
    ∀ (k : ℕ) (r_mid R K : ℝ), 0 < r_mid → r_mid < R → 0 ≤ K →
      ∃ r_sub C : ℝ, 0 < r_sub ∧ 0 ≤ C ∧
        ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
          LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          (LocalChart.boundary χ).TractionData b k β Bb →
          ∀ w ∈ χ.wallPatch, χ.graphPoint w ∈ closedBall c r_mid →
          let Vw := (U ∩ ball c R) ∩ ball (χ.graphPoint w) r_sub
          let B := C * (Bf + BΦ + Bd + Bb +
            l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)
          ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
            ur =ᵐ[volume.restrict Vw] u ∧ pr =ᵐ[volume.restrict Vw] p ∧
            HolderData Vw ur (k + 1) β B ∧ HolderData Vw pr k β B := by
  intro η β hη hβ₀ hβ₁ k r_mid R K hMid hMidR hK
  obtain ⟨r_sub, C, hSub, hC, hPatch⟩ := hNormalized η β hη hβ₀ hβ₁ k r_mid R K hMid hMidR hK
  refine ⟨r_sub, C, hSub, hC, ?_⟩
  intro U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb w hw hwMid Vw B
  let T := nPhysToChart c χ.e
  let S := nChartToPhys c χ.e
  let Q := U ∩ ball c R
  let Q₀ := {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05Statement.horizontal y) < y 2}
  have hTS (x : Cartesian) : T (S x) = x := nPhysToChart_nChartToPhys c χ.e x
  have hST (x : Cartesian) : S (T x) = x := nChartToPhys_nPhysToChart c χ.e x
  have hS₀ : S 0 = c := by simp [S, nChartToPhys]
  have hPreQ : S ⁻¹' Q = Q₀ := by
    ext y
    change nChartToPhys c χ.e y ∈ U ∩ ball c R ↔ y ∈ Q₀
    rw [χ.domain]
    simp [Q₀, nChartToPhys, mem_ball, dist_eq_norm, χ.e.apply_symm_apply]
  have hImgQ : T '' Q = Q₀ := by
    rw [← hPreQ]
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, hST] using hx,
      fun hy => ⟨S y, hy, hTS y⟩⟩
  have hMPQ : MeasurePreserving S (volume.restrict Q₀) (volume.restrict Q) := by
    rw [← hPreQ]
    exact (measurePreserving_nChartToPhys c χ.e).restrict_preimage_emb
      (nChartToPhysHomeo c χ.e).toMeasurableEquiv.measurableEmbedding Q
  let eL : Cartesian →L[ℝ] Cartesian := χ.e.toContinuousLinearEquiv.toContinuousLinearMap
  let eInv : Cartesian →L[ℝ] Cartesian := χ.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heL : ‖eL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (χ.e.norm_map x).le
  have heInv : ‖eInv‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (χ.e.symm.norm_map x).le
  have hPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} {j : ℕ} {Bg : ℝ} (hg : HolderData Q g j β Bg) :
      HolderData Q₀ (fun y => g (S y)) j β Bg := by
    rw [← hImgQ]
    exact holderData_affineIsometry_pullback c χ.e hg
  let u₀ := fun y => χ.e (u (S y))
  let G₀ := fun y => nConjCLM χ.e (G (S y))
  let p₀ := fun y => p (S y)
  let f₀ := fun y => χ.e (f (S y))
  let Φ₀ := fun y => nConjCLM χ.e (Φ (S y))
  let d₀ := fun y => d (S y)
  let b₀ := fun y => χ.e (b (S y))
  have hSol₀ : LocalWeakSolution η Q₀ (ball 0 R) (normWallPairing χ.a R) u₀ G₀ p₀ f₀ Φ₀ d₀ b₀ :=
    localWeakSolution_boundaryChart_normalize χ hSol
  have hf₀ : ForceBound Q₀ β f₀ Bf k := by
    cases k with
    | zero =>
      exact ⟨hf.1, eL.continuous.comp_aestronglyMeasurable (hf.2.1.comp_measurePreserving hMPQ),
        (hMPQ.quasiMeasurePreserving.ae hf.2.2).mono fun y hy => by simpa only [f₀, χ.e.norm_map] using hy⟩
    | succ _ => exact holderData_compCLM_contraction eL heL (hPull hf)
  have hΦ₀ : HolderData Q₀ Φ₀ k β BΦ :=
    holderData_compCLM_contraction (normConjTensor χ.e) (normConjTensor_le_one χ.e) (hPull hΦ)
  have hd₀ : HolderData Q₀ d₀ k β Bd := hPull hd
  have hPoint (v : Transverse) : χ.graphPoint v = S (normGraphPoint χ.a v) := rfl
  have hPointDist (v : Transverse) : dist (χ.graphPoint v) c = dist (normGraphPoint χ.a v) 0 := by
    calc dist (χ.graphPoint v) c = dist (S (normGraphPoint χ.a v)) c := by rw [hPoint]
      _ = dist (S (normGraphPoint χ.a v)) (S 0) := congrArg (dist (S (normGraphPoint χ.a v))) hS₀.symm
      _ = dist (normGraphPoint χ.a v) 0 := nChartToPhys_dist c χ.e _ _
  have hPatch_eq : χ.wallPatch = normWallPatch χ.a R := by
    ext v
    change (v ∈ ball (0 : Transverse) R ∧ dist (χ.graphPoint v) c < R) ↔
      (v ∈ ball (0 : Transverse) R ∧ dist (normGraphPoint χ.a v) 0 < R)
    rw [hPointDist]
  have hbData : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb := hb
  have hb₀ : HolderData (normWallPatch χ.a R) (b₀ ∘ normGraphPoint χ.a) k β Bb := by
    rw [← hPatch_eq]
    exact Lemma05CurvedFlattening.holderData_congr (fun v _ => by simp [b₀, hPoint, eL])
      (holderData_compCLM_contraction eL heL hbData)
  have hw₀ : w ∈ normWallPatch χ.a R := hPatch_eq ▸ hw
  have hwMid₀ : normGraphPoint χ.a w ∈ closedBall 0 r_mid := by
    exact mem_closedBall.mpr ((hPointDist w) ▸ mem_closedBall.mp hwMid)
  have huNorm : l2Norm Q₀ u₀ = l2Norm Q u := by
    unfold l2Norm
    rw [show eLpNorm u₀ 2 (volume.restrict Q₀) =
      eLpNorm (u ∘ S) 2 (volume.restrict Q₀) from
      le_antisymm (eLpNorm_mono_ae (Eventually.of_forall fun y => (χ.e.norm_map (u (S y))).le))
        (eLpNorm_mono_ae (Eventually.of_forall fun y => (χ.e.norm_map (u (S y))).ge))]
    rw [eLpNorm_comp_measurePreserving hSol.velocity_memLp.aestronglyMeasurable hMPQ]
  have hpNorm : l2Norm Q₀ p₀ = l2Norm Q p := by
    unfold l2Norm
    change (eLpNorm (p ∘ S) 2 (volume.restrict Q₀)).toReal = _
    rw [eLpNorm_comp_measurePreserving hSol.pressure_memLp.aestronglyMeasurable hMPQ]
  let V₀ := Q₀ ∩ ball (normGraphPoint χ.a w) r_sub
  obtain ⟨ur₀, pr₀, hu₀, hp₀, hUr₀, hPr₀⟩ :=
    hPatch χ.a ⟨χ.jets, χ.budget⟩ u₀ G₀ p₀ f₀ Φ₀ d₀ b₀ Bf BΦ Bd Bb
      hSol₀ hf₀ hΦ₀ hd₀ hb₀ w hw₀ hwMid₀
  rw [huNorm, hpNorm] at hUr₀ hPr₀
  have hPreV : T ⁻¹' V₀ = Vw := by
    ext y
    have hDist : dist (T y) (normGraphPoint χ.a w) = dist y (χ.graphPoint w) := by
      calc dist (T y) (normGraphPoint χ.a w)
          = dist (S (T y)) (S (normGraphPoint χ.a w)) := (nChartToPhys_dist c χ.e _ _).symm
        _ = dist y (χ.graphPoint w) := by rw [hST, ← hPoint]
    change (T y ∈ Q₀ ∧ dist (T y) (normGraphPoint χ.a w) < r_sub) ↔
      (y ∈ Q ∧ dist y (χ.graphPoint w) < r_sub)
    rw [← hPreQ, mem_preimage, hST, hDist]
  have hImgV : S '' V₀ = Vw := by
    rw [← hPreV]
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, hTS] using hx,
      fun hy => ⟨T y, hy, hST y⟩⟩
  have hMPV : MeasurePreserving T (volume.restrict Vw) (volume.restrict V₀) := by
    rw [← hPreV]
    have hT : T = nChartToPhys (-χ.e c) χ.e.symm := nPhysToChart_eq_affine c χ.e
    rw [hT]
    exact (measurePreserving_nChartToPhys (-χ.e c) χ.e.symm).restrict_preimage_emb
      (nChartToPhysHomeo (-χ.e c) χ.e.symm).toMeasurableEquiv.measurableEmbedding V₀
  have hPush {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} {j : ℕ} (hg : HolderData V₀ g j β B) :
      HolderData Vw (fun y => g (T y)) j β B := by
    rw [← hImgV]
    change HolderData (nChartToPhys c χ.e '' V₀) (fun y => g (nPhysToChart c χ.e y)) j β B
    rw [nChartToPhys_eq_affine c χ.e, nPhysToChart_eq_affine c χ.e]
    exact holderData_affineIsometry_pullback (-χ.e c) χ.e.symm hg
  refine ⟨fun y => χ.e.symm (ur₀ (T y)), fun y => pr₀ (T y), ?_, ?_,
    holderData_compCLM_contraction eInv heInv (hPush hUr₀), hPush hPr₀⟩
  · exact (hMPV.quasiMeasurePreserving.ae_eq_comp hu₀).mono fun y hy => by
      change ur₀ (T y) = χ.e (u (S (T y))) at hy
      change χ.e.symm (ur₀ (T y)) = u y
      rw [hy, hST, χ.e.symm_apply_apply]
  · exact (hMPV.quasiMeasurePreserving.ae_eq_comp hp₀).mono fun y hy => by
      change pr₀ (T y) = p (S (T y)) at hy
      rwa [hST] at hy

end AffineWallPatch

section ReverseWallChart

/-- A uniform wall patch fits inside a prescribed flattened half-ball.
The inverse shear has a uniform Hölder jet budget on the surrounding
physical ball and transports a.e. equalities on the flattened half-ball. -/
theorem exists_wallPatch_unshear_holder
    {R r_mid r_flat δ β K : ℝ} (hMidR : r_mid < R) (hFlat : 0 < r_flat)
    (hδ : 0 < δ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ r_sub Kφ : ℝ, 0 < r_sub ∧ 0 ≤ Kφ ∧
      ∀ {a a_ext : Transverse → ℝ} {z₀ : Cartesian}, z₀ 2 = 0 → Continuous a_ext →
      HolderData (ball (0 : Transverse) R) a j β K →
      let w₀ := Lemma05NormalShear.horizontal z₀
      w₀ ∈ closedBall (0 : Transverse) r_mid →
      EqOn a_ext a (closedBall w₀ δ) →
      let y₀ := normGraphPoint a w₀
      let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      let V := Q ∩ ball y₀ r_sub
      let W := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_flat
      let φ : Cartesian → Cartesian := fun y => unshear a_ext y - z₀
      HolderData (ball y₀ r_sub) φ j β Kφ ∧ MapsTo φ V W ∧
        Measure.QuasiMeasurePreserving φ (volume.restrict V) (volume.restrict W) := by
  let r₀ := min ((R - r_mid) / 2) (r_flat / (2 * (1 + K)))
  have hGeometry : 0 < r₀ ∧ r₀ ≤ r_flat ∧ r_mid + r₀ < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β K →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y' ∈ ball (0 : Cartesian) r₀,
          ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| < r_flat :=
    capChart_smallRadius_lip hj hMidR hFlat hK
  let r_sub := min r₀ δ
  have hSub : 0 < r_sub := lt_min hGeometry.1 hδ
  have hSub₀ : r_sub ≤ r₀ := min_le_left _ _
  have hSubδ : r_sub ≤ δ := min_le_right _ _
  obtain ⟨C_id, hC_id, hMapHolder⟩ := shiftedShear_holderData hSub hj hβ₀ hβ₁
  refine ⟨r_sub, C_id + 2 * K, hSub, by positivity, ?_⟩
  intro a a_ext z₀ hz₀ ha_ext ha w₀ hw₀ hAgree y₀ Q V W φ
  have hw₀_norm : ‖w₀‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw₀
  have hw₀_sub : ‖w₀‖ + r_sub ≤ R := by linarith [hGeometry.2.2.1]
  obtain ⟨χ, _, hχ⟩ := shiftedGraph_boundaryChart hSub hw₀_sub ha
  let g := fun w' => a (w' + w₀) - a w₀
  have hg : HolderData (ball (0 : Transverse) r_sub) g j β (2 * K) := by
    change HolderData _ (fun w' => a (w' + w₀) - a w₀) _ _ _
    rw [← hχ]
    exact ⟨χ.jets, χ.budget⟩
  have hWall : y₀ = z₀ + a w₀ • axis 2 := by
    ext i
    fin_cases i <;> simp [y₀, normGraphPoint, axis, hz₀, w₀, Lemma05NormalShear.horizontal_apply]
  have hWallHor : Lemma05NormalShear.horizontal y₀ = w₀ := by
    simp [hWall, w₀, horizontal_axis_two]
  have hNormHor (y : Cartesian) : ‖Lemma05NormalShear.horizontal y‖ ≤ ‖y‖ :=
    (Lemma05CurvedFlattening.horizontalCLM.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) Lemma05CurvedFlattening.norm_horizontalCLM_le)
  have hHor (y : Cartesian) :
      Lemma05NormalShear.horizontal (y - y₀) + w₀ = Lemma05NormalShear.horizontal y := by
    rw [map_sub, hWallHor, sub_add_cancel]
  have hNear (y : Cartesian) (hy : y ∈ ball y₀ r_sub) :
      Lemma05NormalShear.horizontal y ∈ closedBall w₀ δ := by
    rw [mem_closedBall, dist_eq_norm, ← hWallHor, ← map_sub]
    exact (hNormHor (y - y₀)).trans
      (((show ‖y - y₀‖ < r_sub by simpa only [mem_ball, dist_eq_norm] using hy).le).trans hSubδ)
  have hφ (y : Cartesian) (hy : y ∈ ball y₀ r_sub) :
      φ y = (y - y₀) - g (Lemma05NormalShear.horizontal (y - y₀)) • axis 2 := by
    dsimp only [φ, unshear, g]
    rw [hHor, hAgree (hNear y hy), hWall, sub_smul]
    abel
  let φ₀ : Cartesian → Cartesian := fun x => x + (0 : Cartesian) +
    (-1 * g (Lemma05Statement.horizontal x)) • axis 2
  have hΦ₀ : HolderData (ball (0 : Cartesian) r_sub) φ₀ j β (C_id + 2 * K) := by
    simpa [φ₀] using hMapHolder (M := 0) (s := -1) (offset := (0 : Cartesian)) (by simp) hg
  have hΦ : HolderData (ball y₀ r_sub) φ j β (C_id + 2 * K) := by
    refine Lemma05CurvedFlattening.holderData_congr (fun y hy => ?_)
      (Lemma05CurvedFlattening.holderData_translateSub_ball y₀ hSub hΦ₀)
    rw [hφ y hy]
    simp [φ₀, statement_horizontal_eq, sub_eq_add_neg]
  have hMaps : MapsTo φ V W := by
    intro y hy
    change y ∈ Q ∩ ball y₀ r_sub at hy
    have hPos : a (Lemma05NormalShear.horizontal y) < y 2 := by
      simpa only [statement_horizontal_eq] using hy.1.2
    have hPosφ : 0 < (φ y) 2 := by
      dsimp only [φ, unshear]
      simp only [PiLp.sub_apply, PiLp.smul_apply, axis, PiLp.single_apply, smul_eq_mul,
        mul_one, ↓reduceIte, hz₀, sub_zero]
      rw [hAgree (hNear y hy.2)]
      exact sub_pos.mpr hPos
    have hX : y - y₀ ∈ ball (0 : Cartesian) r₀ := by
      apply ball_subset_ball hSub₀
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hy.2
    have hFit := hGeometry.2.2.2 a w₀ ha hw₀ (y - y₀) hX
    refine ⟨hPosφ, mem_ball_zero_iff.mpr ?_⟩
    have hAxis : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    rw [hφ y hy.2]
    refine (norm_sub_le _ _).trans_lt ?_
    simpa only [g, norm_smul, Real.norm_eq_abs, hAxis, mul_one] using hFit
  let H := (shearHomeoCont ha_ext).symm.trans (Homeomorph.addRight (-z₀))
  have hEqH : ⇑H = φ := by
    funext y
    change unshear a_ext y + -z₀ = unshear a_ext y - z₀
    rw [sub_eq_add_neg]
  have hMP : MeasurePreserving H (volume : Measure Cartesian) volume :=
    (measurePreserving_add_right volume (-z₀)).comp
      ((measurePreserving_shear_cont ha_ext).symm (shearHomeoCont ha_ext).toMeasurableEquiv)
  have hMPV := hMP.restrict_image_emb H.toMeasurableEquiv.measurableEmbedding V
  have hSubW : H '' V ⊆ W := by rw [hEqH]; exact hMaps.image_subset
  refine ⟨hΦ, hMaps, ?_⟩
  rw [← hEqH]
  exact hMPV.quasiMeasurePreserving.mono_right (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono hSubW le_rfl))

end ReverseWallChart

section ForwardWallChart

/-- Choose a common flat half-ball inside the recentered physical charts.
The forward shear is volume-preserving on its image and has a uniform
Hölder bound there. -/
theorem exists_halfBall_shear_into_recentered_chart
    {R r_mid r_phys β K : ℝ} (hMidR : r_mid < R) (hPhys : 0 < r_phys)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ r_flat Kφ : ℝ, 0 < r_flat ∧ 0 ≤ Kφ ∧
      ∀ {a : Transverse → ℝ} {z₀ : Cartesian}, z₀ 2 = 0 → Continuous a →
      HolderData (ball (0 : Transverse) R) a j β K →
      let w₀ := Lemma05NormalShear.horizontal z₀
      w₀ ∈ closedBall (0 : Transverse) r_mid →
      let y₀ := normGraphPoint a w₀
      let g : Transverse → ℝ := fun w => a (w + w₀) - a w₀
      let Q := {y : Cartesian | y ∈ ball 0 r_phys ∧ g (Lemma05Statement.horizontal y) < y 2}
      let S := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_flat
      let φ : Cartesian → Cartesian := fun x => shear a (x + z₀) - y₀
      HolderData (ball (0 : Cartesian) r_flat) φ j β Kφ ∧ MapsTo φ S Q ∧
        Measure.QuasiMeasurePreserving φ (volume.restrict S) (volume.restrict Q) ∧
        (∀ x, unshear a (φ x + y₀) = x + z₀) := by
  let r_flat := min ((R - r_mid) / 2) (r_phys / (2 * (1 + K)))
  have hGeometry : 0 < r_flat ∧ r_flat ≤ r_phys ∧ r_mid + r_flat < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β K →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y' ∈ ball (0 : Cartesian) r_flat,
          ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| < r_phys :=
    capChart_smallRadius_lip hj hMidR hPhys hK
  obtain ⟨C_id, hC_id, hMapHolder⟩ := shiftedShear_holderData hGeometry.1 hj hβ₀ hβ₁
  refine ⟨r_flat, C_id + 2 * K, hGeometry.1, by positivity, ?_⟩
  intro a z₀ hz₀ ha_cont ha w₀ hw₀ y₀ g Q S φ
  have hw₀_norm : ‖w₀‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw₀
  have hw₀_sub : ‖w₀‖ + r_flat ≤ R := by linarith [hGeometry.2.2.1]
  obtain ⟨χ, _, hχ⟩ := shiftedGraph_boundaryChart hGeometry.1 hw₀_sub ha
  have hg : HolderData (ball (0 : Transverse) r_flat) g j β (2 * K) := by
    change HolderData _ (fun w' => a (w' + w₀) - a w₀) _ _ _
    rw [← hχ]
    exact ⟨χ.jets, χ.budget⟩
  have hWall : y₀ = z₀ + a w₀ • axis 2 := by
    ext i
    fin_cases i <;> simp [y₀, normGraphPoint, axis, hz₀, w₀, Lemma05NormalShear.horizontal_apply]
  have hφ (x : Cartesian) : φ x = x + g (Lemma05NormalShear.horizontal x) • axis 2 := by
    dsimp only [φ, shear, g]
    rw [map_add, hWall, sub_smul]
    change x + z₀ + a (Lemma05NormalShear.horizontal x + w₀) • axis 2 -
      (z₀ + a w₀ • axis 2) = _
    abel
  have hΦ : HolderData (ball (0 : Cartesian) r_flat) φ j β (C_id + 2 * K) := by
    have hAux : HolderData (ball (0 : Cartesian) r_flat)
        (fun x => x + g (Lemma05NormalShear.horizontal x) • axis 2) j β (C_id + 2 * K) := by
      simpa only [zero_add, add_zero, one_mul, abs_one, statement_horizontal_eq] using
        hMapHolder (M := 0) (s := 1) (offset := (0 : Cartesian)) (by simp) hg
    exact Lemma05CurvedFlattening.holderData_congr (fun x _ => (hφ x).symm) hAux
  have hMaps : MapsTo φ S Q := by
    intro x hx
    change x ∈ Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_flat at hx
    have hFit := hGeometry.2.2.2 a w₀ ha hw₀ x hx.2
    have hAxis : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [hφ x]
      refine (norm_add_le _ _).trans_lt ?_
      simpa only [g, norm_smul, Real.norm_eq_abs, hAxis, mul_one] using hFit
    · have hxPos : 0 < x 2 := hx.1
      change g (Lemma05Statement.horizontal (φ x)) < (φ x) 2
      have hHor : Lemma05NormalShear.horizontal (φ x) = Lemma05NormalShear.horizontal x := by
        rw [hφ, map_add, map_smul, horizontal_axis_two, smul_zero, add_zero]
      have hVert : (φ x) 2 = x 2 + g (Lemma05NormalShear.horizontal x) := by
        rw [hφ]
        simp [PiLp.add_apply, PiLp.smul_apply, axis]
      rw [statement_horizontal_eq, hHor, hVert]
      linarith
  let H := ((Homeomorph.addRight z₀).trans (shearHomeoCont ha_cont)).trans (Homeomorph.addRight (-y₀))
  have hEqH : ⇑H = φ := by
    funext x
    change shear a (x + z₀) + -y₀ = shear a (x + z₀) - y₀
    rw [sub_eq_add_neg]
  have hMP : MeasurePreserving H (volume : Measure Cartesian) volume :=
    (measurePreserving_add_right volume (-y₀)).comp
      ((measurePreserving_shear_cont ha_cont).comp (measurePreserving_add_right volume z₀))
  have hMPS := hMP.restrict_image_emb H.toMeasurableEquiv.measurableEmbedding S
  have hSubQ : H '' S ⊆ Q := by rw [hEqH]; exact hMaps.image_subset
  refine ⟨hΦ, hMaps, ?_, ?_⟩
  · rw [← hEqH]
    exact hMPS.quasiMeasurePreserving.mono_right (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hSubQ le_rfl))
  · intro x
    dsimp only [φ]
    rw [sub_add_cancel, unshear_shear]

end ForwardWallChart

section CapShearMap

/-- The graph shear sends the flat cap and its planar wall into their
corresponding physical data patches, with a uniform chart jet budget. -/
theorem exists_wall_cap_shear_map
    {R r_mid r_cap β K : ℝ} (hCap : 0 < r_cap) (hMid : 0 ≤ r_mid)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ Kφ : ℝ, 0 ≤ Kφ ∧
      ∀ {a a_ext : Transverse → ℝ} {z₀ : Cartesian}, z₀ 2 = 0 → Continuous a_ext →
      HolderData (ball (0 : Transverse) R) a j β K →
      let w₀ := Lemma05NormalShear.horizontal z₀
      let y₀ := normGraphPoint a w₀
      ‖w₀‖ + r_cap ≤ R → ‖y₀‖ ≤ r_mid →
      EqOn a_ext a (closedBall w₀ r_cap) →
      shear a_ext '' closedBall z₀ r_cap ⊆ ball (0 : Cartesian) R →
      let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      let U := ball z₀ r_cap ∩ Lemma05HalfSpaceTraction.halfSpace
      HolderData (ball z₀ r_cap) (shear a_ext) j β Kφ ∧
        MapsTo (shear a_ext) U Q ∧
        MeasurePreserving (shear a_ext) (volume.restrict U) (volume.restrict (shear a_ext '' U)) ∧
        ball w₀ r_cap ⊆ normWallPatch a R ∧
        EqOn (normGraphPoint a_ext) (normGraphPoint a) (ball w₀ r_cap) := by
  obtain ⟨C_id, hC_id, hMapHolder⟩ := shiftedShear_holderData hCap hj hβ₀ hβ₁
  refine ⟨C_id + r_mid + 2 * K, by positivity, ?_⟩
  intro a a_ext z₀ hz₀ ha_ext ha w₀ y₀ hwRoom hyMid hAgree hFit Q U
  obtain ⟨χ, _, hχ⟩ := shiftedGraph_boundaryChart hCap hwRoom ha
  let g : Transverse → ℝ := fun w => a (w + w₀) - a w₀
  have hg : HolderData (ball (0 : Transverse) r_cap) g j β (2 * K) := by
    change HolderData _ (fun w => a (w + w₀) - a w₀) _ _ _
    rw [← hχ]
    exact ⟨χ.jets, χ.budget⟩
  have hWall : y₀ = z₀ + a w₀ • axis 2 := by
    ext i
    fin_cases i <;> simp [y₀, normGraphPoint, axis, hz₀, w₀, Lemma05NormalShear.horizontal_apply]
  have hNormHor (y : Cartesian) : ‖Lemma05NormalShear.horizontal y‖ ≤ ‖y‖ :=
    (Lemma05CurvedFlattening.horizontalCLM.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) Lemma05CurvedFlattening.norm_horizontalCLM_le)
  have hNear (z : Cartesian) (hz : z ∈ ball z₀ r_cap) :
      Lemma05NormalShear.horizontal z ∈ closedBall w₀ r_cap := by
    rw [mem_closedBall, dist_eq_norm, show w₀ = Lemma05NormalShear.horizontal z₀ from rfl, ← map_sub]
    exact (hNormHor (z - z₀)).trans
      (show ‖z - z₀‖ ≤ r_cap from (mem_ball.mp hz).le.trans_eq (by rfl))
  have hShear (z : Cartesian) (hz : z ∈ ball z₀ r_cap) :
      shear a_ext z = z - z₀ + y₀ + g (Lemma05NormalShear.horizontal (z - z₀)) • axis 2 := by
    have hHor : Lemma05NormalShear.horizontal (z - z₀) + w₀ = Lemma05NormalShear.horizontal z := by
      dsimp only [w₀]
      rw [map_sub, sub_add_cancel]
    dsimp only [shear, g]
    rw [hAgree (hNear z hz), hHor, hWall, sub_smul]
    abel
  have hAux : HolderData (ball (0 : Cartesian) r_cap)
      (fun x => x + y₀ + g (Lemma05NormalShear.horizontal x) • axis 2) j β (C_id + r_mid + 2 * K) := by
    simpa only [one_mul, abs_one, statement_horizontal_eq] using hMapHolder (s := 1) hyMid hg
  refine ⟨Lemma05CurvedFlattening.holderData_congr (fun z hz => (hShear z hz).symm)
    (Lemma05CurvedFlattening.holderData_translateSub_ball z₀ hCap hAux), ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ ball z₀ r_cap ∩ Lemma05HalfSpaceTraction.halfSpace at hz
    refine ⟨hFit ⟨z, ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    rw [statement_horizontal_eq]
    have hHor : Lemma05NormalShear.horizontal (shear a_ext z) = Lemma05NormalShear.horizontal z := by
      simp [shear]
    have hVer : (shear a_ext z) 2 = z 2 + a_ext (Lemma05NormalShear.horizontal z) := by
      simp [shear, axis, PiLp.add_apply, PiLp.smul_apply]
    rw [hHor, hVer, hAgree (hNear z hz.1)]
    linarith [show 0 < z 2 from hz.2]
  · exact (measurePreserving_shear_cont ha_ext).restrict_image_emb
      (shearHomeoCont ha_ext).toMeasurableEquiv.measurableEmbedding U
  · intro w hw
    have hwN : ‖w - w₀‖ < r_cap := by rwa [mem_ball, dist_eq_norm] at hw
    refine ⟨mem_ball_zero_iff.mpr ((norm_le_norm_sub_add w w₀).trans_lt (by linarith)), ?_⟩
    let z : Cartesian := normGraphPoint (fun _ => 0) w
    have hzH : Lemma05NormalShear.horizontal z = w := by
      ext i
      fin_cases i <;> rfl
    have hzDist : ‖z - z₀‖ = ‖w - w₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      simp [z, w₀, normGraphPoint, PiLp.sub_apply, Lemma05NormalShear.horizontal_apply, hz₀]
    have hz : z ∈ closedBall z₀ r_cap := by
      rw [mem_closedBall, dist_eq_norm, hzDist]
      exact hwN.le
    have hShearW : shear a_ext z = normGraphPoint a w := by
      dsimp only [shear]
      rw [hzH, hAgree (ball_subset_closedBall hw)]
      ext i
      fin_cases i <;> simp [z, normGraphPoint, axis, PiLp.add_apply, PiLp.smul_apply]
    exact hShearW ▸ hFit ⟨z, hz, rfl⟩
  · intro w hw
    simp only [normGraphPoint, hAgree (ball_subset_closedBall hw)]

end CapShearMap

section UniformVolumeCap

/-- Approximate a volume channel on the cap by mollifying the Hölder part
and the (L^2) collar separately. The collar creates no term on the
central ball, so its size enters only the convergence statement. -/
lemma holder_capData_mollify {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (k : ℕ) {R r_core β : ℝ}
    (hR : 0 < R) (hCore : 0 < r_core) (hCoreR : r_core ≤ R / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ₀ : ContDiffBump (0 : Cartesian)) (hψ : ψ₀.rOut < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z₀ : Cartesian}, z₀ 2 = 0 →
      ∀ {f h : Cartesian → F} {B : ℝ},
        let U := ball z₀ R ∩ {z : Cartesian | 0 < z 2}
        HolderData U f k β B → MemLp h 2 (volume.restrict U) →
        (∀ z ∈ ball z₀ r_core ∩ {z : Cartesian | 0 < z 2}, h z = 0) →
        ∃ f_n : ℕ → Cartesian → F,
          (∀ n, ContDiff ℝ ∞ (f_n n)) ∧
          (∀ n, HolderData (ball z₀ (r_core / 2)) (f_n n) k β (C * B)) ∧
          Tendsto (fun n => eLpNorm (fun z => f_n n z - (recenterContDiffBump ψ₀ z₀ z • f z + h z)) 2
            (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hInner⟩ := hestenes_halfSpace_mollify (F := F) (k := k) hR hβ₀ hβ₁ ψ₀ hψ
  refine ⟨C, hC, ?_⟩
  intro z₀ hz₀ f h B U hf hh hZero
  have hU : IsOpen U := isOpen_ball.inter Lemma05HalfSpaceTraction.isOpen_halfSpace
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  obtain ⟨v, hvCD, _, hvHold, hvT⟩ :=
    hInner hz₀ hU hUb inter_subset_right hf
  obtain ⟨w, hwCD, hwZero, hwT⟩ :=
    collar_mollify_zero hCore hU hh hZero inter_subset_right
  let f_n : ℕ → Cartesian → F := fun n x => v n x + w n x
  refine ⟨f_n, fun n => (hvCD n).add (hwCD n), ?_, ?_⟩
  · intro n
    refine Lemma05CurvedFlattening.holderData_congr (fun z hz => ?_)
      (Lemma05CurvedFlattening.holderData_restrict isOpen_ball
        (ball_subset_ball (by linarith : r_core / 2 ≤ R / 4)) (hvHold n))
    change v n z = v n z + w n z
    rw [hwZero n z hz, add_zero]
  · let ψ : Cartesian → ℝ := recenterContDiffBump ψ₀ z₀
    have hψCont : Continuous ψ := (recenterContDiffBump ψ₀ z₀).continuous
    have hMeas : AEStronglyMeasurable (fun z => ψ z • f z) (volume.restrict U) :=
      hψCont.aestronglyMeasurable.smul (memLp_of_holderData hU hUb hf).aestronglyMeasurable
    have hBound (n : ℕ) :
        eLpNorm (fun z => f_n n z - (ψ z • f z + h z)) 2 (volume.restrict U) ≤
          eLpNorm (fun z => v n z - ψ z • f z) 2 (volume.restrict U) +
            eLpNorm (fun z => w n z - h z) 2 (volume.restrict U) := by
      have hEq : (fun z => f_n n z - (ψ z • f z + h z)) =
          fun z => (v n z - ψ z • f z) + (w n z - h z) := by
        funext z
        dsimp only [f_n]
        abel
      rw [hEq]
      exact eLpNorm_add_fun_le
        ((hvCD n).continuous.aestronglyMeasurable.sub hMeas)
        ((hwCD n).continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hvT.add hwT) (fun _ => zero_le) hBound

end UniformVolumeCap
section UniformCapGraph

/-- The graph extension and the smooth approximant graph sequence on the
common flat cap. All cap scales and the graph estimate are uniform across
wall points with the specified radial margin. -/
theorem exists_uniform_wall_cap_graph
    {R r_mid β K : ℝ} (hMid : 0 < r_mid) (hMidR : r_mid < R)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ δ r_cap K_ext : ℝ, 0 < δ ∧ 0 < r_cap ∧ r_cap ≤ δ ∧ 0 ≤ K_ext ∧
      ∀ {a : Transverse → ℝ}, HolderData (ball (0 : Transverse) R) a j β K →
      ∀ {z₀ : Cartesian}, z₀ 2 = 0 →
      let w₀ := Lemma05NormalShear.horizontal z₀
      normGraphPoint a w₀ ∈ closedBall (0 : Cartesian) r_mid →
      ∃ (a_ext : Transverse → ℝ) (a_n : ℕ → Transverse → ℝ),
        ContDiff ℝ j a_ext ∧ HasCompactSupport a_ext ∧
        EqOn a_ext a (closedBall w₀ (2 * δ)) ∧
        (∀ n, ContDiff ℝ ∞ (a_n n)) ∧
        (∀ n, HolderData (ball (0 : Transverse) R) (a_n n) j β K_ext) ∧
        (∀ m ≤ j, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (a_n n))
          (iteratedFDeriv ℝ m a_ext) atTop (closedBall w₀ δ)) ∧
        shear a_ext '' closedBall z₀ r_cap ⊆ ball (0 : Cartesian) R ∧
        w₀ ∈ closedBall (0 : Transverse) r_mid := by
  let δ := (R - r_mid) / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r_control := min ((R - r_mid) / 2) ((R - r_mid) / (2 * (1 + K)))
  have hGeometry : 0 < r_control ∧ r_control ≤ R - r_mid ∧ r_mid + r_control < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β K →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y' ∈ ball (0 : Cartesian) r_control,
          ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| < R - r_mid :=
    capChart_smallRadius_lip hj hMidR (sub_pos.mpr hMidR) hK
  let r_cap := min (r_control / 2) δ
  have hCap : 0 < r_cap := lt_min (half_pos hGeometry.1) hδ
  have hCapδ : r_cap ≤ δ := min_le_right _ _
  have hCapControl : r_cap < r_control := (min_le_left _ _).trans_lt (half_lt_self hGeometry.1)
  obtain ⟨K_ext, hKe, hExtension⟩ := exists_smooth_graph_approx_uniform
    (hMid.trans hMidR) hδ hβ₀ hβ₁ hK
  refine ⟨δ, r_cap, K_ext, hδ, hCap, hCapδ, hKe, ?_⟩
  intro a ha z₀ hz₀ w₀ hw
  have hw₀ : w₀ ∈ closedBall (0 : Transverse) r_mid := by
    have hHoriz : Lemma05NormalShear.horizontal (normGraphPoint a w₀) = w₀ := by
      ext i
      fin_cases i <;> rfl
    rw [mem_closedBall_zero_iff, ← hHoriz]
    exact ((Lemma05CurvedFlattening.horizontalCLM.le_opNorm (normGraphPoint a w₀)).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)).trans
        (mem_closedBall_zero_iff.mp hw)
  have hWallRoom : closedBall w₀ (3 * δ) ⊆ ball (0 : Transverse) R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hwNorm := mem_closedBall_zero_iff.mp hw₀
    apply mem_ball_zero_iff.mpr
    have hNear : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_le_norm_sub_add _ _
    dsimp [δ] at hw
    linarith
  obtain ⟨a_ext, a_n, hExt, hExtCpt, hEq, hAn, hAnHold, hAnLimit⟩ :=
    hExtension ha.choose ha.choose_spec hWallRoom
  refine ⟨a_ext, a_n, hExt, hExtCpt, hEq, hAn, hAnHold, hAnLimit, ?_, hw₀⟩
  apply shear_closedBall_subset_of_local_graph_control hz₀ hCapControl hCapδ hw
  · exact hEq.mono (closedBall_subset_closedBall (by linarith))
  · exact hGeometry.2.2.2 a w₀ ha hw₀

end UniformCapGraph

set_option maxHeartbeats 500000 in
/-- Subtract two weak Stokes equations on the common chart using the linearity
of the wall functional on their tractions. -/
lemma localWeakSolution_sub_on_common_patch
    {η : ℝ} {Q T : Set Cartesian}
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u₁ u₂ f₁ f₂ b₁ b₂ : Cartesian → Cartesian}
    {G₁ G₂ Φ₁ Φ₂ : Cartesian → Tensor} {p₁ p₂ d₁ d₂ : Cartesian → ℝ}
    (h₁ : LocalWeakSolution η Q T wall u₁ G₁ p₁ f₁ Φ₁ d₁ b₁)
    (h₂ : LocalWeakSolution η Q T wall u₂ G₂ p₂ f₂ Φ₂ d₂ b₂)
    (hf₁ : MemLp f₁ 2 (volume.restrict Q)) (hf₂ : MemLp f₂ 2 (volume.restrict Q))
    (hΦ₁ : MemLp Φ₁ 2 (volume.restrict Q)) (hΦ₂ : MemLp Φ₂ 2 (volume.restrict Q))
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ T →
      wall (fun x => b₁ x - b₂ x) ψ = wall b₁ ψ - wall b₂ ψ) :
    LocalWeakSolution η Q T wall
      (fun x => u₁ x - u₂ x) (fun x => G₁ x - G₂ x) (fun x => p₁ x - p₂ x)
      (fun x => f₁ x - f₂ x) (fun x => Φ₁ x - Φ₂ x) (fun x => d₁ x - d₂ x)
      (fun x => b₁ x - b₂ x) := by
  have hNegU : (fun x => -u₂ x) = (-1 : ℝ) • u₂ := by funext x; simp
  have hNegG : (fun x => -G₂ x) = (-1 : ℝ) • G₂ := by funext x; ext v; simp
  have hNeg := Lemma03PhysicalH1.weakDerivative_const_smul h₂.weakGradient (-1)
  rw [← hNegU, ← hNegG] at hNeg
  have hGrad := Lemma03PhysicalH1.weakDerivative_add h₁.weakGradient hNeg
    h₁.velocity_memLp h₂.velocity_memLp.neg h₁.gradient_memLp h₂.gradient_memLp.neg
  refine ⟨h₁.velocity_memLp.sub h₂.velocity_memLp, h₁.gradient_memLp.sub h₂.gradient_memLp,
    h₁.pressure_memLp.sub h₂.pressure_memLp, ?_, ?_, ?_⟩
  · have hU : (fun x => u₁ x - u₂ x) = u₁ + fun x => -u₂ x := by
      funext x
      simp [sub_eq_add_neg]
    have hG : (fun x => G₁ x - G₂ x) = G₁ + fun x => -G₂ x := by
      funext x
      simp [sub_eq_add_neg]
    rw [hU, hG]
    exact hGrad
  · filter_upwards [h₁.divergence, h₂.divergence] with x hdiv₁ hdiv₂
    have hDiv : divergenceOf (G₁ x - G₂ x) = divergenceOf (G₁ x) - divergenceOf (G₂ x) := by
      dsimp only [divergenceOf]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp [sub_apply]
    rw [hDiv, hdiv₁, hdiv₂]
  · intro ψ hψ hψc hψT
    let S₁ : Cartesian → Tensor := fun x => stress η (p₁ x) (G₁ x) + Φ₁ x
    let S₂ : Cartesian → Tensor := fun x => stress η (p₂ x) (G₂ x) + Φ₂ x
    have hStress₁ : MemLp (fun x => stress η (p₁ x) (G₁ x)) 2 (volume.restrict Q) :=
      memLp_stress_comp η h₁.pressure_memLp h₁.gradient_memLp
    have hStress₂ : MemLp (fun x => stress η (p₂ x) (G₂ x)) 2 (volume.restrict Q) :=
      memLp_stress_comp η h₂.pressure_memLp h₂.gradient_memLp
    have ht₁ : MemLp S₁ 2 (volume.restrict Q) := memLp_add_fun hStress₁ hΦ₁
    have ht₂ : MemLp S₂ 2 (volume.restrict Q) := memLp_add_fun hStress₂ hΦ₂
    have hDψ : MemLp (fderiv ℝ ψ) 2 (volume.restrict Q) :=
      ((hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hψc.fderiv ℝ)).restrict Q
    have hψ₂ : MemLp ψ 2 (volume.restrict Q) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict Q
    have hL : (fun x => frobeniusPairing
        (stress η (p₁ x - p₂ x) (G₁ x - G₂ x) + (Φ₁ x - Φ₂ x)) (fderiv ℝ ψ x)) =
        fun x => frobeniusPairing (S₁ x) (fderiv ℝ ψ x) -
          frobeniusPairing (S₂ x) (fderiv ℝ ψ x) := by
      funext x
      have hStress : stress η (p₁ x - p₂ x) (G₁ x - G₂ x) =
          stress η (p₁ x) (G₁ x) - stress η (p₂ x) (G₂ x) := by
        ext v i
        simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub,
          sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have hFlux : stress η (p₁ x - p₂ x) (G₁ x - G₂ x) + (Φ₁ x - Φ₂ x) = S₁ x - S₂ x := by
        rw [hStress]
        dsimp [S₁, S₂]
        abel
      rw [hFlux]
      dsimp only [frobeniusPairing]
      simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    have hR : (fun x => ⟪f₁ x - f₂ x, ψ x⟫_ℝ) =
        fun x => ⟪f₁ x, ψ x⟫_ℝ - ⟪f₂ x, ψ x⟫_ℝ := funext fun x => inner_sub_left _ _ _
    change (∫ x in Q, frobeniusPairing
      (stress η (p₁ x - p₂ x) (G₁ x - G₂ x) + (Φ₁ x - Φ₂ x)) (fderiv ℝ ψ x)) =
      (∫ x in Q, ⟪f₁ x - f₂ x, ψ x⟫_ℝ) + wall (fun x => b₁ x - b₂ x) ψ
    rw [hL, hR, integral_sub (integrable_frobeniusPairing ht₁ hDψ)
      (integrable_frobeniusPairing ht₂ hDψ),
      integral_sub (integrable_inner_of_memLp hf₁ hψ₂) (integrable_inner_of_memLp hf₂ hψ₂),
      hWall ψ hψ hψc hψT]
    change (∫ x in Q, frobeniusPairing (S₁ x) (fderiv ℝ ψ x)) -
      (∫ x in Q, frobeniusPairing (S₂ x) (fderiv ℝ ψ x)) = _
    rw [show (∫ x in Q, frobeniusPairing (S₁ x) (fderiv ℝ ψ x)) = _ from h₁.momentum ψ hψ hψc hψT,
      show (∫ x in Q, frobeniusPairing (S₂ x) (fderiv ℝ ψ x)) = _ from h₂.momentum ψ hψ hψc hψT]
    ring


section ApproximationUnshear

/-- The inverse chart of each smooth physical patch maps it into the central
flat cap. Its ambient Hölder jet budget and the physical cap radius are
independent of the approximant and the wall point. -/
theorem exists_cap_approximation_unshear
    {R r_mid r_core β K : ℝ} (hMidR : r_mid < R) (hMid : 0 ≤ r_mid) (hCore : 0 < r_core)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ r_sm Kφ : ℝ, 0 < r_sm ∧ r_sm ≤ r_core ∧ r_mid + r_sm < R ∧ 0 ≤ Kφ ∧
      ∀ {a : Transverse → ℝ} {z₀ : Cartesian}, z₀ 2 = 0 → Continuous a →
      HolderData (ball (0 : Transverse) R) a j β K →
      let w₀ := Lemma05NormalShear.horizontal z₀
      w₀ ∈ closedBall (0 : Transverse) r_mid →
      let y₀ := normGraphPoint a w₀
      let g : Transverse → ℝ := fun w => a (w + w₀) - a w₀
      let Q := {y : Cartesian | y ∈ ball 0 r_sm ∧ g (Lemma05Statement.horizontal y) < y 2}
      let U := ball z₀ r_core ∩ Lemma05HalfSpaceTraction.halfSpace
      let T : Cartesian → Cartesian := fun y => unshear a (y + y₀)
      (∀ y ∈ ball (0 : Cartesian) r_sm,
        ‖y‖ + |a (Lemma05NormalShear.horizontal y + w₀) - a w₀| < r_core) ∧
      HolderData (ball (0 : Cartesian) r_sm) T j β Kφ ∧ MapsTo T Q U ∧
        MeasurePreserving T (volume.restrict Q) (volume.restrict (T '' Q)) := by
  let r_sm := min ((R - r_mid) / 2) (r_core / (2 * (1 + K)))
  have hGeometry : 0 < r_sm ∧ r_sm ≤ r_core ∧ r_mid + r_sm < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β K →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y' ∈ ball (0 : Cartesian) r_sm,
          ‖y'‖ + |g (Lemma05NormalShear.horizontal y' + w₀) - g w₀| < r_core :=
    capChart_smallRadius_lip hj hMidR hCore hK
  obtain ⟨C_id, hC_id, hMapHolder⟩ := shiftedShear_holderData hGeometry.1 hj hβ₀ hβ₁
  refine ⟨r_sm, C_id + r_mid + 2 * K, hGeometry.1, hGeometry.2.1, hGeometry.2.2.1, by positivity, ?_⟩
  intro a z₀ hz₀ ha_cont ha w₀ hw₀ y₀ g Q U T
  have hw₀_norm : ‖w₀‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw₀
  have hz₀_norm : ‖z₀‖ ≤ r_mid := by
    have hNorm : ‖z₀‖ = ‖w₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      simp [w₀, Lemma05NormalShear.horizontal_apply, hz₀]
    rwa [hNorm]
  have hw₀_sub : ‖w₀‖ + r_sm ≤ R := by linarith [hGeometry.2.2.1]
  obtain ⟨χ, _, hχ⟩ := shiftedGraph_boundaryChart hGeometry.1 hw₀_sub ha
  have hg : HolderData (ball (0 : Transverse) r_sm) g j β (2 * K) := by
    change HolderData _ (fun w' => a (w' + w₀) - a w₀) _ _ _
    rw [← hχ]
    exact ⟨χ.jets, χ.budget⟩
  have hWall : y₀ = z₀ + a w₀ • axis 2 := by
    ext i
    fin_cases i <;> simp [y₀, normGraphPoint, axis, hz₀, w₀, Lemma05NormalShear.horizontal_apply]
  have hT (y : Cartesian) : T y = y + z₀ - g (Lemma05NormalShear.horizontal y) • axis 2 := by
    dsimp only [T, unshear, g]
    rw [hWall, map_add, map_add, map_smul, horizontal_axis_two, smul_zero, add_zero, sub_smul]
    abel
  have hTJ : HolderData (ball (0 : Cartesian) r_sm) T j β (C_id + r_mid + 2 * K) := by
    have hAux : HolderData (ball (0 : Cartesian) r_sm)
        (fun y => y + z₀ - g (Lemma05NormalShear.horizontal y) • axis 2) j β (C_id + r_mid + 2 * K) := by
      simpa only [statement_horizontal_eq, neg_one_mul, neg_smul, abs_neg, abs_one, one_mul, sub_eq_add_neg] using
        hMapHolder (s := -1) hz₀_norm hg
    exact Lemma05CurvedFlattening.holderData_congr (fun y _ => (hT y).symm) hAux
  have hFit := hGeometry.2.2.2 a w₀ ha hw₀
  have hMaps : MapsTo T Q U := by
    intro y hy
    change y ∈ ball 0 r_sm ∧ g (Lemma05Statement.horizontal y) < y 2 at hy
    have hAxis : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    refine ⟨mem_ball.mpr ?_, ?_⟩
    · rw [dist_eq_norm, hT]
      have hSub : y + z₀ - g (Lemma05NormalShear.horizontal y) • axis 2 - z₀ =
          y - g (Lemma05NormalShear.horizontal y) • axis 2 := by abel
      rw [hSub]
      refine (norm_sub_le _ _).trans_lt ?_
      simpa only [g, norm_smul, Real.norm_eq_abs, hAxis, mul_one] using hFit y hy.1
    · have hPos := hy.2
      rw [statement_horizontal_eq] at hPos
      change 0 < (T y) 2
      rw [hT]
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, axis, hz₀]
      linarith
  let H := (Homeomorph.addRight y₀).trans (shearHomeoCont ha_cont).symm
  have hMP : MeasurePreserving H (volume : Measure Cartesian) volume :=
    ((measurePreserving_shear_cont ha_cont).symm (shearHomeoCont ha_cont).toMeasurableEquiv).comp
      (measurePreserving_add_right volume y₀)
  exact ⟨hFit, hTJ, hMaps, hMP.restrict_image_emb H.toMeasurableEquiv.measurableEmbedding Q⟩

end ApproximationUnshear

set_option maxHeartbeats 800000 in
private lemma tendsto_eLpNorm_add_sub {F : Type} [NormedAddCommGroup F]
    {U : Set Cartesian} {v_n w_n : ℕ → Cartesian → F} {v w : Cartesian → F}
    (hvM : AEStronglyMeasurable v (volume.restrict U))
    (hwM : AEStronglyMeasurable w (volume.restrict U))
    (hvNM : ∀ n, AEStronglyMeasurable (v_n n) (volume.restrict U))
    (hwNM : ∀ n, AEStronglyMeasurable (w_n n) (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (fun z => v_n n z - v z) 2 (volume.restrict U)) atTop (𝓝 0))
    (hw : Tendsto (fun n => eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => (v_n n z + w_n n z) - (v z + w z)) 2 (volume.restrict U))
      atTop (𝓝 0) := by
  have hB (n : ℕ) : eLpNorm (fun z => (v_n n z + w_n n z) - (v z + w z)) 2 (volume.restrict U) ≤
      eLpNorm (fun z => v_n n z - v z) 2 (volume.restrict U) +
      eLpNorm (fun z => w_n n z - w z) 2 (volume.restrict U) := by
    have hEq : (fun z => (v_n n z + w_n n z) - (v z + w z)) =
        fun z => (v_n n z - v z) + (w_n n z - w z) := by
      funext z
      abel
    rw [hEq]
    exact eLpNorm_add_fun_le ((hvNM n).sub hvM) ((hwNM n).sub hwM)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hv.add hw) (fun _ => zero_le) hB

set_option maxHeartbeats 800000 in
/-- Combine the separate volume and lifted traction convergences to obtain
the three exact (L^2) right-hand sides of the mixed cap solve. -/
theorem tendsto_smooth_cap_rhs_of_slot_limits
    {U : Set Cartesian} {a_ext : Transverse → ℝ} {a_n : ℕ → Transverse → ℝ}
    (b₁ : ContDiffBump (0 : ℝ))
    {Φ_n : ℕ → Cartesian → Tensor} {f_n : ℕ → Cartesian → Cartesian}
    {d_n : ℕ → Cartesian → ℝ} {b_n : ℕ → Transverse → Cartesian}
    {Φ : Cartesian → Tensor} {f : Cartesian → Cartesian} {d : Cartesian → ℝ}
    {b : Transverse → Cartesian}
    (hΦM : MemLp Φ 2 (volume.restrict U)) (hfM : MemLp f 2 (volume.restrict U))
    (hWΦM : MemLp (wallTensorFlat b₁ a_ext b) 2 (volume.restrict U))
    (hWfM : MemLp (wallForceFlat b₁ a_ext b) 2 (volume.restrict U))
    (hΦNM : ∀ n, MemLp (Φ_n n) 2 (volume.restrict U))
    (hfNM : ∀ n, MemLp (f_n n) 2 (volume.restrict U))
    (hWΦNM : ∀ n, MemLp (wallTensorFlat b₁ (a_n n) (b_n n)) 2 (volume.restrict U))
    (hWfNM : ∀ n, MemLp (wallForceFlat b₁ (a_n n) (b_n n)) 2 (volume.restrict U))
    (hΦ : Tendsto (fun n => eLpNorm (fun z => Φ_n n z - Φ z) 2 (volume.restrict U)) atTop (𝓝 0))
    (hf : Tendsto (fun n => eLpNorm (fun z => f_n n z - f z) 2 (volume.restrict U)) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (fun z => d_n n z - d z) 2 (volume.restrict U)) atTop (𝓝 0))
    (hWΦ : Tendsto (fun n => eLpNorm (fun z =>
      wallTensorFlat b₁ (a_n n) (b_n n) z - wallTensorFlat b₁ a_ext b z) 2 (volume.restrict U)) atTop (𝓝 0))
    (hWf : Tendsto (fun n => eLpNorm (fun z =>
      wallForceFlat b₁ (a_n n) (b_n n) z - wallForceFlat b₁ a_ext b z) 2 (volume.restrict U)) atTop (𝓝 0))
    {F₀ : FrobeniusLp U} {g₀ : Lemma02WeakH1Closed.VelocityLp U} {d₀ : Lemma02ZeroTrace.ScalarLp U}
    (hF₀ : (F₀ : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (- Φ z + wallTensorFlat b₁ a_ext b z))
    (hg₀ : (g₀ : Cartesian → Cartesian) =ᵐ[volume.restrict U] fun z => f z + wallForceFlat b₁ a_ext b z)
    (hd₀ : (d₀ : Cartesian → ℝ) =ᵐ[volume.restrict U] d) :
    (Tendsto (fun n => eLpNorm (fun z =>
      Lemma03PhysicalGradient.cartesianFrobenius (- Φ_n n z + wallTensorFlat b₁ (a_n n) (b_n n) z) -
        F₀ z) 2 (volume.restrict U)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => eLpNorm (fun z =>
      (f_n n z + wallForceFlat b₁ (a_n n) (b_n n) z) - g₀ z) 2 (volume.restrict U)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => eLpNorm (fun z => d_n n z - d₀ z) 2 (volume.restrict U)) atTop (𝓝 0)) := by
  have hΦneg : Tendsto (fun n => eLpNorm (fun z => - Φ_n n z - - Φ z) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine hΦ.congr fun n => ?_
    have hNeg : (fun z => - Φ_n n z - - Φ z) =
        -(fun z => Φ_n n z - Φ z) := funext fun z => by
      change - Φ_n n z - - Φ z = -(Φ_n n z - Φ z)
      abel
    rw [hNeg, eLpNorm_neg]
  have hT : Tendsto (fun n => eLpNorm (fun z =>
      (- Φ_n n z + wallTensorFlat b₁ (a_n n) (b_n n) z) -
        (- Φ z + wallTensorFlat b₁ a_ext b z)) 2 (volume.restrict U)) atTop (𝓝 0) :=
    tendsto_eLpNorm_add_sub hΦM.aestronglyMeasurable.neg hWΦM.aestronglyMeasurable
      (fun n => (hΦNM n).aestronglyMeasurable.neg) (fun n => (hWΦNM n).aestronglyMeasurable)
      hΦneg hWΦ
  let L := Lemma03PhysicalGradient.cartesianFrobenius.toContinuousLinearMap
  have hLT := eLpNorm_tendsto_zero_clm_apply
    (memLp_add_fun hΦM.neg hWΦM) (fun n => memLp_add_fun (hΦNM n).neg (hWΦNM n)) hT
    (A := fun _ => L) aestronglyMeasurable_const (norm_nonneg L) (Eventually.of_forall fun _ => le_rfl)
  have hG := tendsto_eLpNorm_add_sub hfM.aestronglyMeasurable hWfM.aestronglyMeasurable
    (fun n => (hfNM n).aestronglyMeasurable) (fun n => (hWfNM n).aestronglyMeasurable) hf hWf
  refine ⟨hLT.congr ?_, hG.congr ?_, hd.congr ?_⟩
  · intro n
    exact eLpNorm_congr_ae (hF₀.symm.mono fun z hz => congrArg (fun t => L (- Φ_n n z +
      wallTensorFlat b₁ (a_n n) (b_n n) z) - t) hz)
  · intro n
    exact eLpNorm_congr_ae (hg₀.symm.mono fun z hz => congrArg (fun t =>
      (f_n n z + wallForceFlat b₁ (a_n n) (b_n n) z) - t) hz)
  · intro n
    exact eLpNorm_congr_ae (hd₀.symm.mono fun z hz => congrArg (d_n n z - ·) hz)

/-- The inverse graph shear preserves volume on its image of a measurable
patch. -/
theorem measurePreserving_unshear_restrict_image {a : Transverse → ℝ}
    (ha : Continuous a) (V : Set Cartesian) :
    MeasurePreserving (unshear a) (volume.restrict V) (volume.restrict (unshear a '' V)) :=
  ((measurePreserving_shear_cont ha).symm (shearHomeoCont ha).toMeasurableEquiv).restrict_image_emb
    (shearHomeoCont ha).symm.toMeasurableEquiv.measurableEmbedding V
set_option maxHeartbeats 800000 in
/-- Express the residual of the chart momentum equation as a total stress,
with the same shift and force terms for every graph on the cap. -/
private lemma chartMomentum_sub_rhs {U : Set Cartesian} (η : ℝ) (J : MatrixCoefficient U)
    (w shift : ScalarCoefficient U) (u v : CapVelocity U) (p : Lemma02ZeroTrace.ScalarLp U)
    (F : FrobeniusLp U) (g : Lemma02WeakH1Closed.VelocityLp U)
    (hw : (w : Cartesian → ℝ) =ᵐ[volume.restrict U] fun _ => 1) :
    (chartMixedOperator U η J w shift (u, p)).1 v - rhsFunctional U J F g v =
      (∫ x in U, frobeniusPairing
        (stress η (p x) ((operatorGradientProjection U u x).comp (J x)) -
          Lemma03PhysicalGradient.cartesianFrobenius.symm (F x))
        ((operatorGradientProjection U v x).comp (J x))) +
      (∫ x in U, shift x * ⟪velocityProjection U u x, velocityProjection U v x⟫_ℝ) -
      ∫ x in U, ⟪g x, velocityProjection U v x⟫_ℝ := by
  let Du : Cartesian → Tensor := fun x => (operatorGradientProjection U u x).comp (J x)
  let Dv : Cartesian → Tensor := fun x => (operatorGradientProjection U v x).comp (J x)
  let Ft : Cartesian → Tensor := fun x => Lemma03PhysicalGradient.cartesianFrobenius.symm (F x)
  have hDu : MemLp Du 2 (volume.restrict U) :=
    (Lp.memLp (chartGradient U J u)).ae_eq (chartGradient_ae U J u)
  have hDv : MemLp Dv 2 (volume.restrict U) :=
    (Lp.memLp (chartGradient U J v)).ae_eq (chartGradient_ae U J v)
  have hF : MemLp Ft 2 (volume.restrict U) :=
    Lemma03PhysicalGradient.cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp' (Lp.memLp F)
  have hV :
      (∫ x in U, (w x) * ⟪Lemma03PhysicalGradient.cartesianFrobenius (strain (Du x)),
        Lemma03PhysicalGradient.cartesianFrobenius (strain (Dv x))⟫_ℝ) =
      ∫ x in U, frobeniusPairing (strain (Du x)) (Dv x) := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change w x = 1 at hx
    rw [hx, one_mul, frobeniusInner_eq_pairing, strain_pairing_strain]
  have hpw :
      (∫ x in U, p x * (w x * divergenceOf (Dv x))) =
      ∫ x in U, p x * divergenceOf (Dv x) := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change w x = 1 at hx
    rw [hx, one_mul]
  have hDiv : MemLp (fun x => divergenceOf (Dv x)) 2 (volume.restrict U) :=
    (Lp.memLp (chartDivergence U J v)).ae_eq (chartDivergence_ae U J v)
  have hStr : MemLp (fun x => strain (Du x)) 2 (volume.restrict U) := by
    apply (Lp.memLp (Lemma02ZeroTrace.strainLp U (chartGradient U J u))).ae_eq
    filter_upwards [Lemma02ZeroTrace.strainLp_ae U (chartGradient U J u),
      chartGradient_ae U J u] with x hx hg
    dsimp only [Du]
    rw [hx, hg]
  have hIntV := (integrable_frobeniusPairing hStr hDv).const_mul (2 * η)
  have hIntP : Integrable (fun x => p x * divergenceOf (Dv x)) (volume.restrict U) :=
    (Lp.memLp p).integrable_mul hDiv
  have hIntF := integrable_frobeniusPairing hF hDv
  have hIntG := L2.integrable_inner (𝕜 := ℝ) g (velocityProjection U v)
  have hS : (∫ x in U, frobeniusPairing (stress η (p x) (Du x) - Ft x) (Dv x)) =
      (2 * η) * (∫ x in U, frobeniusPairing (strain (Du x)) (Dv x)) -
      (∫ x in U, p x * divergenceOf (Dv x)) -
      (∫ x in U, frobeniusPairing (Ft x) (Dv x)) := by
    have hEq (x : Cartesian) : frobeniusPairing (stress η (p x) (Du x) - Ft x) (Dv x) =
        ((2 * η) * frobeniusPairing (strain (Du x)) (Dv x) - p x * divergenceOf (Dv x)) -
          frobeniusPairing (Ft x) (Dv x) := by
      have hSub : frobeniusPairing (stress η (p x) (Du x) - Ft x) (Dv x) =
          frobeniusPairing (stress η (p x) (Du x)) (Dv x) - frobeniusPairing (Ft x) (Dv x) := by
        unfold frobeniusPairing
        simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]
      rw [hSub, frobeniusPairing_stress_eq]
    have hSplit :
        (∫ x in U, (2 * η) * frobeniusPairing (strain (Du x)) (Dv x) -
            p x * divergenceOf (Dv x) - frobeniusPairing (Ft x) (Dv x)) =
        (∫ x in U, (2 * η) * frobeniusPairing (strain (Du x)) (Dv x) -
            p x * divergenceOf (Dv x)) - ∫ x in U, frobeniusPairing (Ft x) (Dv x) := by
      simpa only [Pi.sub_apply] using integral_sub (hIntV.sub hIntP) hIntF
    have hSplitVP :
        (∫ x in U, (2 * η) * frobeniusPairing (strain (Du x)) (Dv x) - p x * divergenceOf (Dv x)) =
        (∫ x in U, (2 * η) * frobeniusPairing (strain (Du x)) (Dv x)) -
          ∫ x in U, p x * divergenceOf (Dv x) := by
      simpa only [Pi.sub_apply] using integral_sub hIntV hIntP
    rw [show (fun x => frobeniusPairing (stress η (p x) (Du x) - Ft x) (Dv x)) = _ from funext hEq,
      hSplit, hSplitVP, integral_const_mul]
  rw [chartMixedOperator_momentum, chartForm_eq_integrals, rhsFunctional_apply]
  change (2 * η * (∫ x in U, (w x) * ⟪Lemma03PhysicalGradient.cartesianFrobenius (strain (Du x)),
    Lemma03PhysicalGradient.cartesianFrobenius (strain (Dv x))⟫_ℝ) + _) -
      (∫ x in U, p x * (w x * divergenceOf (Dv x))) -
      (∫ x in U, frobeniusPairing (Ft x) (Dv x) + ⟪g x, velocityProjection U v x⟫_ℝ) =
      (∫ x in U, frobeniusPairing (stress η (p x) (Du x) - Ft x) (Dv x)) + _ - _
  rw [hV, hpw, integral_add hIntF hIntG, hS]
  ring

set_option maxHeartbeats 800000 in
/-- Express the same mixed solution using the reference graph. The correction
to the flux changes the test Jacobian, and the divergence uses the reference
Jacobian on the same velocity derivative. -/
private lemma chartMixedOperator_on_reference_graph {U : Set Cartesian}
    (η : ℝ) (J J₀ : MatrixCoefficient U) (w shift : ScalarCoefficient U)
    (u : CapVelocity U) (p : Lemma02ZeroTrace.ScalarLp U)
    (F F₀ : FrobeniusLp U) (g : Lemma02WeakH1Closed.VelocityLp U)
    (d d₀ : Lemma02ZeroTrace.ScalarLp U) (K₀ : Cartesian → Tensor)
    (hw : (w : Cartesian → ℝ) =ᵐ[volume.restrict U] fun _ => 1)
    (hInv : ∀ᵐ x ∂volume.restrict U, (J₀ x).comp (K₀ x) = ContinuousLinearMap.id ℝ Cartesian)
    (hFlux : ∀ᵐ x ∂volume.restrict U,
      Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ x) =
      Lemma03PhysicalGradient.cartesianFrobenius.symm (F x) -
        Lemma05CurvedFlattening.graphChangeFlux η (p x) (operatorGradientProjection U u x)
          (-Lemma03PhysicalGradient.cartesianFrobenius.symm (F x)) (J x) (J₀ x) (K₀ x))
    (hDiv : ∀ᵐ x ∂volume.restrict U, d₀ x =
      d x + (divergenceOf ((operatorGradientProjection U u x).comp (J₀ x)) -
        divergenceOf ((operatorGradientProjection U u x).comp (J x))))
    (hOld : chartMixedOperator U η J w shift (u, p) = (rhsFunctional U J F g, d)) :
    chartMixedOperator U η J₀ w shift (u, p) = (rhsFunctional U J₀ F₀ g, d₀) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    change (chartMixedOperator U η J₀ w shift (u, p)).1 v = rhsFunctional U J₀ F₀ g v
    apply sub_eq_zero.mp
    rw [chartMomentum_sub_rhs η J₀ w shift u v p F₀ g hw]
    have hSame :
        (∫ x in U, frobeniusPairing
          (stress η (p x) ((operatorGradientProjection U u x).comp (J₀ x)) -
            Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ x))
          ((operatorGradientProjection U v x).comp (J₀ x))) =
        ∫ x in U, frobeniusPairing
          (stress η (p x) ((operatorGradientProjection U u x).comp (J x)) -
            Lemma03PhysicalGradient.cartesianFrobenius.symm (F x))
          ((operatorGradientProjection U v x).comp (J x)) := by
      apply integral_congr_ae
      filter_upwards [hInv, hFlux] with x hx hF
      let G := operatorGradientProjection U u x
      let A := operatorGradientProjection U v x
      let Φ := -Lemma03PhysicalGradient.cartesianFrobenius.symm (F x)
      let Δ := Lemma05CurvedFlattening.graphChangeFlux η (p x) G Φ (J x) (J₀ x) (K₀ x)
      have hF' : -Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ x) = Φ + Δ := by
        rw [hF]
        dsimp only [Φ, Δ, G]
        abel
      rw [sub_eq_add_neg, hF', sub_eq_add_neg]
      exact Lemma05CurvedFlattening.frobeniusPairing_graphChangeFlux η (p x) G Φ
        (J x) (J₀ x) (K₀ x) A hx
    rw [hSame, ← chartMomentum_sub_rhs η J w shift u v p F g hw, hOld, sub_self]
  · change weightField U ℝ w (chartDivergence U J₀ u) = d₀
    have hOldDiv : weightField U ℝ w (chartDivergence U J u) = d := congrArg Prod.snd hOld
    apply Lp.ext
    filter_upwards [weightField_ae U w (chartDivergence U J₀ u),
      weightField_ae U w (chartDivergence U J u), hw, hDiv,
      chartDivergence_ae U J₀ u, chartDivergence_ae U J u] with x hRef hMoving hUnit hd hRefDiv hMovingDiv
    change w x = 1 at hUnit
    rw [smul_eq_mul, hUnit, one_mul, hRefDiv] at hRef
    rw [hOldDiv, smul_eq_mul, hUnit, one_mul, hMovingDiv] at hMoving
    have hDiv₀ :
        d₀ x = divergenceOf ((operatorGradientProjection U u x).comp (J₀ x)) := by
      calc d₀ x = d x + (divergenceOf ((operatorGradientProjection U u x).comp (J₀ x)) -
          divergenceOf ((operatorGradientProjection U u x).comp (J x))) := hd
        _ = divergenceOf ((operatorGradientProjection U u x).comp (J₀ x)) := by
          rw [hMoving]
          ring
    exact hRef.trans hDiv₀.symm

/-- Choosing representatives of the volume data leaves the local weak
equation unchanged. -/
lemma localWeakSolution_volume_data_ae {η : ℝ} {Q T : Set Cartesian}
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u f f' b : Cartesian → Cartesian} {G Φ Φ' : Cartesian → Tensor}
    {p d d' : Cartesian → ℝ}
    (hSol : LocalWeakSolution η Q T wall u G p f Φ d b)
    (hf : f =ᵐ[volume.restrict Q] f') (hΦ : Φ =ᵐ[volume.restrict Q] Φ')
    (hd : d =ᵐ[volume.restrict Q] d') :
    LocalWeakSolution η Q T wall u G p f' Φ' d' b := by
  refine ⟨hSol.velocity_memLp, hSol.gradient_memLp, hSol.pressure_memLp,
    hSol.weakGradient, ?_, ?_⟩
  · filter_upwards [hSol.divergence, hd] with x hD hx
    exact hD.trans hx
  · intro ψ hψ hψc hψT
    have hLeft : (∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x)) =
        ∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ' x) (fderiv ℝ ψ x) :=
      integral_congr_ae (hΦ.mono fun x hx => by simp only [hx])
    have hRight : (∫ x in Q, ⟪f x, ψ x⟫_ℝ) = ∫ x in Q, ⟪f' x, ψ x⟫_ℝ :=
      integral_congr_ae (hf.mono fun x hx => by simp only [hx])
    rw [← hLeft, ← hRight]
    exact hSol.momentum ψ hψ hψc hψT



/-- Pair an L² tensor with the adjoint of an essentially bounded change
of coordinates. -/
private lemma memLp_comp_adjoint_coefficient {U : Set Cartesian}
    (J : MatrixCoefficient U) {A : Cartesian → Tensor}
    (hA : MemLp A 2 (volume.restrict U)) :
    MemLp (fun x => (A x).comp (J x).adjoint) 2 (volume.restrict U) := by
  let Adj : Tensor →L[ℝ] Tensor := Lemma05CurvedFlattening.adjointCLM
  let Jadj := Adj.compLp J
  let B : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
  let Y := B.holderL (volume.restrict U) ⊤ 2 2 Jadj (hA.toLp A)
  refine (Lp.memLp Y).ae_eq ((B.coeFn_holder (r := 2) Jadj (hA.toLp A)).trans ?_)
  filter_upwards [Adj.coeFn_compLp' J, hA.coeFn_toLp] with x hj ha
  change B (Jadj x) (hA.toLp A x) = _
  have hj' : Jadj x = (J x).adjoint := hj
  rw [hj', ha]
  rfl

/-- The exact corrected volume and divergence data are still square integrable
on the fixed cap, so they define the reference-graph mixed problem. -/
private lemma reference_mixedRhs_exists {U : Set Cartesian} (η : ℝ)
    (J J₀ K₀ : MatrixCoefficient U) (u : CapVelocity U) (p : Lemma02ZeroTrace.ScalarLp U)
    (F : FrobeniusLp U) (d : Lemma02ZeroTrace.ScalarLp U) :
    ∃ (F₀ : FrobeniusLp U) (d₀ : Lemma02ZeroTrace.ScalarLp U),
      (∀ᵐ x ∂volume.restrict U, Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ x) =
        Lemma03PhysicalGradient.cartesianFrobenius.symm (F x) -
          Lemma05CurvedFlattening.graphChangeFlux η (p x) (operatorGradientProjection U u x)
            (-Lemma03PhysicalGradient.cartesianFrobenius.symm (F x)) (J x) (J₀ x) (K₀ x)) ∧
      (∀ᵐ x ∂volume.restrict U, d₀ x = d x +
        (divergenceOf ((operatorGradientProjection U u x).comp (J₀ x)) -
          divergenceOf ((operatorGradientProjection U u x).comp (J x)))) := by
  let G := fun x => operatorGradientProjection U u x
  let Ft := fun x => Lemma03PhysicalGradient.cartesianFrobenius.symm (F x)
  let S := fun x => stress η (p x) ((G x).comp (J x)) - Ft x
  let S₀ := fun x => stress η (p x) ((G x).comp (J₀ x)) - Ft x
  let D := fun x => (S x).comp (J x).adjoint - (S₀ x).comp (J₀ x).adjoint
  let F_data := fun x => Ft x - (D x).comp (K₀ x).adjoint
  let d_data := fun x => d x +
    (divergenceOf ((G x).comp (J₀ x)) - divergenceOf ((G x).comp (J x)))
  have hFt : MemLp Ft 2 (volume.restrict U) :=
    Lemma03PhysicalGradient.cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp' (Lp.memLp F)
  have hGJ : MemLp (fun x => (G x).comp (J x)) 2 (volume.restrict U) :=
    (Lp.memLp (chartGradient U J u)).ae_eq (chartGradient_ae U J u)
  have hGJ₀ : MemLp (fun x => (G x).comp (J₀ x)) 2 (volume.restrict U) :=
    (Lp.memLp (chartGradient U J₀ u)).ae_eq (chartGradient_ae U J₀ u)
  have hS : MemLp S 2 (volume.restrict U) := (memLp_stress_comp η (Lp.memLp p) hGJ).sub hFt
  have hS₀ : MemLp S₀ 2 (volume.restrict U) := (memLp_stress_comp η (Lp.memLp p) hGJ₀).sub hFt
  have hD : MemLp D 2 (volume.restrict U) :=
    (memLp_comp_adjoint_coefficient J hS).sub (memLp_comp_adjoint_coefficient J₀ hS₀)
  have hF_data : MemLp F_data 2 (volume.restrict U) :=
    hFt.sub (memLp_comp_adjoint_coefficient K₀ hD)
  have hF_frob : MemLp (fun x => Lemma03PhysicalGradient.cartesianFrobenius (F_data x))
      2 (volume.restrict U) := memLp_cartesianFrobenius hF_data
  have hDJ : MemLp (fun x => divergenceOf ((G x).comp (J x))) 2 (volume.restrict U) :=
    (Lp.memLp (chartDivergence U J u)).ae_eq (chartDivergence_ae U J u)
  have hDJ₀ : MemLp (fun x => divergenceOf ((G x).comp (J₀ x))) 2 (volume.restrict U) :=
    (Lp.memLp (chartDivergence U J₀ u)).ae_eq (chartDivergence_ae U J₀ u)
  have hd_data : MemLp d_data 2 (volume.restrict U) := (Lp.memLp d).add (hDJ₀.sub hDJ)
  refine ⟨hF_frob.toLp _, hd_data.toLp _, ?_, hd_data.coeFn_toLp⟩
  filter_upwards [hF_frob.coeFn_toLp] with x hx
  rw [hx, Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply]
  simp only [F_data, D, S, S₀, G, Ft, Lemma05CurvedFlattening.graphChangeFlux, sub_eq_add_neg]


/-- The same traction density with respect to horizontal coordinates, written
as traction per unit area of a fixed reference graph. -/
noncomputable def wallTraction_on_reference (a a₀ : Transverse → ℝ)
    (b : Transverse → Cartesian) (w : Transverse) : Cartesian :=
  (normAreaDensity a w / normAreaDensity a₀ w) • b w

lemma wallLift_on_reference (b₁ : ContDiffBump (0 : ℝ)) (a a₀ : Transverse → ℝ)
    (b : Transverse → Cartesian) (z : Cartesian) :
    wallTensorFlat b₁ a₀ (wallTraction_on_reference a a₀ b) z = wallTensorFlat b₁ a b z ∧
    wallForceFlat b₁ a₀ (wallTraction_on_reference a a₀ b) z = wallForceFlat b₁ a b z := by
  let w := Lemma05NormalShear.horizontal z
  have hPos : 0 < normAreaDensity a₀ w := by
    apply Real.sqrt_pos.2
    positivity
  have hCancel : normAreaDensity a₀ w * (normAreaDensity a w / normAreaDensity a₀ w) =
      normAreaDensity a w := by
    field_simp [hPos.ne']
  constructor
  · unfold wallTensorFlat wallTraction_on_reference
    ext v i
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
    change -(b₁ (z 2) * normAreaDensity a₀ w) *
      ((EuclideanSpace.proj (2 : Fin 3) v) * (normAreaDensity a w / normAreaDensity a₀ w * b w i)) =
      -(b₁ (z 2) * normAreaDensity a w) * (EuclideanSpace.proj (2 : Fin 3) v * b w i)
    calc _ = -(b₁ (z 2) * (normAreaDensity a₀ w *
          (normAreaDensity a w / normAreaDensity a₀ w))) *
          (EuclideanSpace.proj (2 : Fin 3) v * b w i) := by ring
      _ = _ := by rw [hCancel]
  · unfold wallForceFlat wallTraction_on_reference
    rw [smul_smul]
    change (- (deriv b₁ (z 2) * normAreaDensity a₀ w) *
      (normAreaDensity a w / normAreaDensity a₀ w)) • b w =
      (- (deriv b₁ (z 2) * normAreaDensity a w)) • b w
    congr 1
    calc _ = -(deriv b₁ (z 2) *
          (normAreaDensity a₀ w * (normAreaDensity a w / normAreaDensity a₀ w))) := by ring
      _ = _ := by rw [hCancel]


/-- A lifting flux with only a normal column is unchanged by multiplication
with the adjoint of a shear differential. -/
theorem normalColumn_comp_adjoint (J : Tensor) (hJ : J (axis 2) = axis 2)
    (v : Cartesian) :
    ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v).comp J.adjoint =
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v := by
  apply ContinuousLinearMap.ext
  intro x
  have hcoord (y : Cartesian) : (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ) y =
      ⟪axis 2, y⟫_ℝ := by
    simp only [axis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
    rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, hcoord, hcoord]
  congr 1
  calc
    ⟪axis 2, J.adjoint x⟫_ℝ = ⟪J.adjoint x, axis 2⟫_ℝ := real_inner_comm _ _
    _ = ⟪x, J (axis 2)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left J _ _
    _ = ⟪axis 2, x⟫_ℝ := by rw [hJ, real_inner_comm]

/-- The wall lift cancels from the change-of-graph flux. -/
theorem graphChangeFlux_sub_normalColumn (η p : ℝ) (G Φ J J₀ K₀ : Tensor)
    (hJ : J (axis 2) = axis 2) (hJ₀ : J₀ (axis 2) = axis 2) (q : ℝ) (v : Cartesian) :
    graphChangeFlux η p G
      (Φ - q • (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight v) J J₀ K₀ =
      graphChangeFlux η p G Φ J J₀ K₀ := by
  unfold graphChangeFlux
  simp only [← add_sub_assoc, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    normalColumn_comp_adjoint J hJ v, normalColumn_comp_adjoint J₀ hJ₀ v]
  abel


set_option maxHeartbeats 1600000 in
/-- Rewrite an approximating cap solve on any smooth reference graph.
Only the volume flux, divergence and surface density acquire correction terms. -/
theorem capApproxSol_reference_physical_pde {η R_cap r_core r_sm : ℝ}
    {a a₀ : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : ContDiff ℝ ∞ a₀)
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0)
    (hRcap : 0 < R_cap) (hr_core_pos : 0 < r_core) (hr_sm_core : r_sm ≤ r_core)
    (ha_lip : ∀ y' ∈ ball (0 : Cartesian) r_sm,
      ‖y'‖ + |a₀ (Lemma05NormalShear.horizontal y' + Lemma05NormalShear.horizontal z₀) -
        a₀ (Lemma05NormalShear.horizontal z₀)| < r_core)
    (b₁ : ContDiffBump (0 : ℝ)) (hb₁_out : b₁.rOut < R_cap / 16) (hb₁_in : 0 < b₁.rIn)
    (hCore_wall : r_core + R_cap / 16 < R_cap)
    {ρ : Cartesian → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρ_core : ∀ z ∈ ball z₀ r_core, ρ z = 0)
    {u : CapVelocity (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {p : Lemma02ZeroTrace.ScalarLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {F : FrobeniusLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {g : Lemma02WeakH1Closed.VelocityLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {d : Lemma02ZeroTrace.ScalarLp (ball z₀ R_cap ∩ {z | 0 < z 2})}
    {f_flat : Cartesian → Cartesian} {Φ_flat : Cartesian → Tensor} {d_flat : Cartesian → ℝ}
    {b_g : Transverse → Cartesian} (hb : Continuous b_g)
    (hF : (F : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (-Φ_flat z + wallTensorFlat b₁ a b_g z))
    (hg : (g : Cartesian → Cartesian) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})]
      fun z => f_flat z + wallForceFlat b₁ a b_g z)
    (hd : (d : Cartesian → ℝ) =ᵐ[volume.restrict (ball z₀ R_cap ∩ {z | 0 < z 2})] d_flat)
    (hEq : ∀ (hU : IsOpen (ball z₀ R_cap ∩ {z | 0 < z 2}))
      (hUb : Bornology.IsBounded (ball z₀ R_cap ∩ {z | 0 < z 2})),
      let U := ball z₀ R_cap ∩ {z | 0 < z 2}
      let J := unshearJacLp (ha.of_le (by simp)) U hU hUb
      chartMixedOperator U η J (oneScalarLp U hUb) (shiftScalarLp hρ hρc) (u, p) =
        (rhsFunctional U J F g, d)) :
    let U := ball z₀ R_cap ∩ {z | 0 < z 2}
    let w₀ := Lemma05NormalShear.horizontal z₀
    let a_sh : Transverse → ℝ := fun w => a₀ (w + w₀) - a₀ w₀
    let Q : Set Cartesian :=
      {y : Cartesian | y ∈ ball 0 r_sm ∧ a_sh (Lemma05Statement.horizontal y) < y 2}
    let y₀ := normGraphPoint a₀ w₀
    let T : Cartesian → Cartesian := fun y => unshear a₀ (y + y₀)
    let Jfun : Cartesian → Tensor := fun z => fderiv ℝ (unshear a) (shear a z)
    let Jref : Cartesian → Tensor := fun z => fderiv ℝ (unshear a₀) (shear a₀ z)
    let Kref := fderiv ℝ (shear a₀)
    let b_ref := wallTraction_on_reference a a₀ b_g
    ∃ (Φ_ref : Cartesian → Tensor) (d_ref : Cartesian → ℝ),
      (∀ᵐ z ∂volume.restrict U, Φ_ref z = Φ_flat z +
        Lemma05CurvedFlattening.graphChangeFlux η (p z) (operatorGradientProjection U u z)
          (Φ_flat z) (Jfun z) (Jref z) (Kref z)) ∧
      (∀ᵐ z ∂volume.restrict U, d_ref z = d_flat z +
        (divergenceOf ((operatorGradientProjection U u z).comp (Jref z)) -
          divergenceOf ((operatorGradientProjection U u z).comp (Jfun z)))) ∧
      LocalWeakSolution η Q (ball 0 r_sm) (normWallPairing a_sh r_sm)
        (fun y => velocityProjection U u (T y))
        (fun y => (operatorGradientProjection U u (T y)).comp (fderiv ℝ (unshear a₀) (y + y₀)))
        (fun y => p (T y)) (f_flat ∘ T) (Φ_ref ∘ T) (d_ref ∘ T)
        (fun y => b_ref (Lemma05Statement.horizontal y + w₀)) := by
  intro U w₀ a_sh Q y₀ T Jfun Jref Kref b_ref
  have hU : IsOpen U :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have ha₀1 : ContDiff ℝ 1 a₀ := ha₀.of_le (by simp)
  let _ : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 ((measure_mono (show U ⊆ ball z₀ R_cap from inter_subset_left)).trans_lt
      measure_ball_lt_top).ne
  let J := unshearJacLp ha1 U hU hUb
  let J₀ := unshearJacLp ha₀1 U hU hUb
  have hJ : (J : Cartesian → Tensor) =ᵐ[volume.restrict U] Jfun := unshearJacLp_ae ha1 U hU hUb
  have hJ₀ : (J₀ : Cartesian → Tensor) =ᵐ[volume.restrict U] Jref := unshearJacLp_ae ha₀1 U hU hUb
  have hK_cont : Continuous Kref := (contDiff_shear ha₀1).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.bddAbove_image hK_cont.norm.continuousOn
  have hK_mem : MemLp Kref ⊤ (volume.restrict U) :=
    MemLp.of_bound hK_cont.aestronglyMeasurable (max M 0)
      (ae_restrict_of_forall_mem hU.measurableSet fun x hx =>
        (hM (mem_image_of_mem _ (subset_closure hx))).trans (le_max_left _ _))
  let K₀ : MatrixCoefficient U := hK_mem.toLp Kref
  have hK : (K₀ : Cartesian → Tensor) =ᵐ[volume.restrict U] Kref := hK_mem.coeFn_toLp
  have hInv : ∀ᵐ z ∂volume.restrict U, (J₀ z).comp (K₀ z) = ContinuousLinearMap.id ℝ Cartesian := by
    filter_upwards [hJ₀, hK] with z hj hk
    rw [hj, hk]
    exact Lemma05SobolevToSmooth.TangentialDiffeo.fderiv_unshear_comp_shear ha₀ z
  obtain ⟨F₀, d₀, hF₀, hd₀⟩ := reference_mixedRhs_exists η J J₀ K₀ u p F d
  have hRef := chartMixedOperator_on_reference_graph η J J₀
    (oneScalarLp U hUb) (shiftScalarLp hρ hρc) u p F F₀ g d d₀ K₀
    (oneScalarLp_ae U hUb) hInv hF₀ hd₀ (hEq hU hUb)
  have hDens (g : Transverse → ℝ) (hg : ContDiff ℝ 1 g) :
      Continuous (normAreaDensity g) :=
    (continuous_const.add ((hg.continuous_fderiv one_ne_zero).norm.pow 2)).sqrt
  have hb_ref : Continuous b_ref :=
    ((hDens a ha1).div (hDens a₀ ha₀1) fun x => (Real.sqrt_pos.2 (by positivity :
      0 < 1 + ‖fderiv ℝ a₀ x‖ ^ 2)).ne').smul hb
  let Φ_ref := fun z => wallTensorFlat b₁ a₀ b_ref z -
    Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ z)
  have hNormHor (z : Cartesian) : ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    have hH : Lemma05NormalShear.horizontal = Lemma05CurvedFlattening.horizontalCLM := by
      ext v i
      fin_cases i <;> rfl
    rw [show w₀ = Lemma05NormalShear.horizontal z₀ from rfl, ← map_sub, hH]
    exact (Lemma05CurvedFlattening.horizontalCLM.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)
  have hWT : MemLp (wallTensorFlat b₁ a₀ b_ref) 2 (volume.restrict U) :=
    memLp_wallTensorFlat hRcap b₁ ha₀1 hb_ref.continuousOn hNormHor
  have hΦ_mem : MemLp Φ_ref 2 (volume.restrict U) :=
    hWT.sub (Lemma03PhysicalGradient.cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp' (Lp.memLp F₀))
  have hF_ref : (F₀ : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (-Φ_ref z + wallTensorFlat b₁ a₀ b_ref z) := by
    exact Eventually.of_forall fun z => by
      have hS : -Φ_ref z + wallTensorFlat b₁ a₀ b_ref z =
          Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ z) := by
        dsimp only [Φ_ref]
        abel
      change F₀ z = Lemma03PhysicalGradient.cartesianFrobenius (-Φ_ref z + wallTensorFlat b₁ a₀ b_ref z)
      rw [hS, Lemma03PhysicalGradient.cartesianFrobenius.apply_symm_apply]
  have hg_ref : (g : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      fun z => f_flat z + wallForceFlat b₁ a₀ b_ref z :=
    hg.mono fun z hz => hz.trans (congrArg (fun v => f_flat z + v) (wallLift_on_reference b₁ a a₀ b_g z).2.symm)
  refine ⟨Φ_ref, d₀, ?_, ?_, ?_⟩
  · filter_upwards [hF, hF₀, hJ, hJ₀, hK] with z hf hnew hj hj₀ hk
    have hFt : Lemma03PhysicalGradient.cartesianFrobenius.symm (F z) =
        -Φ_flat z + wallTensorFlat b₁ a b_g z := by
      rw [hf, Lemma03PhysicalGradient.cartesianFrobenius.symm_apply_apply]
    have hNeg : -Lemma03PhysicalGradient.cartesianFrobenius.symm (F z) =
        Φ_flat z - wallTensorFlat b₁ a b_g z := by rw [hFt]; abel
    dsimp only [Φ_ref]
    rw [hnew, hNeg, hj, hj₀, hk, (wallLift_on_reference b₁ a a₀ b_g z).1, hFt]
    have hJv : Jfun z (axis 2) = axis 2 := by
      dsimp only [Jfun]
      rw [fderiv_unshear_axis (ha1.differentiable one_ne_zero _) 2, slope_two, zero_smul, sub_zero]
    have hJ₀v : Jref z (axis 2) = axis 2 := by
      dsimp only [Jref]
      rw [fderiv_unshear_axis (ha₀1.differentiable one_ne_zero _) 2, slope_two, zero_smul, sub_zero]
    have hFlux := graphChangeFlux_sub_normalColumn η (p z) (operatorGradientProjection U u z)
      (Φ_flat z) (Jfun z) (Jref z) (Kref z) hJv hJ₀v
      (-(b₁ (z 2) * normAreaDensity a (Lemma05NormalShear.horizontal z)))
      (b_g (Lemma05NormalShear.horizontal z))
    change Lemma05CurvedFlattening.graphChangeFlux η (p z) (operatorGradientProjection U u z)
      (Φ_flat z - wallTensorFlat b₁ a b_g z) (Jfun z) (Jref z) (Kref z) = _ at hFlux
    rw [hFlux]
    abel
  · filter_upwards [hd, hd₀, hJ, hJ₀] with z hz hnew hj hj₀
    rw [hnew, hz, hj, hj₀]
  · exact capApproxSol_physical_pde ha₀ hz₀2 hRcap hr_core_pos hr_sm_core ha_lip b₁ hb₁_out hb₁_in
      hCore_wall hρ hρc hρ_core hΦ_mem hb_ref hF_ref hg_ref Filter.EventuallyEq.rfl
      (fun _ _ => hRef)

/-- The regular representative of the flat cap velocity represents its square
integrable flat gradient as well. -/
theorem capGradient_ae_of_holderRepresentative {V U : Set Cartesian}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) (hVb : Bornology.IsBounded V)
    {u : CapVelocity U} {ur : Cartesian → Cartesian} {k : ℕ} {β B : ℝ}
    (hUr : HolderData V ur (k + 1) β B)
    (hu : ur =ᵐ[volume.restrict V] velocityProjection U u) :
    HolderData V (fderiv ℝ ur) k β B ∧
      fderiv ℝ ur =ᵐ[volume.restrict V] operatorGradientProjection U u := by
  have hC1 : ContDiffOn ℝ 1 ur V := hUr.choose.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hDiff (x : Cartesian) (hx : x ∈ V) : DifferentiableAt ℝ ur x :=
    (hC1.differentiableOn one_ne_zero x hx).differentiableAt (hV.mem_nhds hx)
  have hD : HolderData V (fderiv ℝ ur) k β B := holderData_congr
    (fun x hx => fderivWithin_eq_fderiv (hV.uniqueDiffOn x hx) (hDiff x hx))
    (holderData_fderivWithin hUr)
  refine ⟨hD, weakDerivative_unique hV (weakDerivative_of_contDiffOn hV hC1) ?_
    (memLp_of_holderData hV hVb hD) ((Lp.memLp (operatorGradientProjection U u)).mono_measure
      (Measure.restrict_mono hVU le_rfl))⟩
  exact Lemma03PhysicalH1.weakDerivative_congr (weakDerivative_restrict hV hU hVU (Lemma05CapHilbert.weakDerivative u))
    hu.symm Filter.EventuallyEq.rfl

/-- The normalized wall pairing is additive in smooth traction data. -/
theorem normWallPairing_sub {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (R : ℝ)
    {b c ψ : Cartesian → Cartesian} (hb : Continuous b) (hc : Continuous c) (hψ : Continuous ψ) :
    normWallPairing a R (fun x => b x - c x) ψ = normWallPairing a R b ψ - normWallPairing a R c ψ := by
  have hVertical : Continuous (fun w : Transverse => WithLp.toLp 2 ![w 0, w 1, a w]) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).continuous
      · exact (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).continuous
      · exact ha.continuous)
  have hPoint : Continuous (normGraphPoint a) := hVertical
  have hDens : Continuous (normAreaDensity a) :=
    (continuous_const.add ((ha.continuous_fderiv one_ne_zero).norm.pow 2)).sqrt
  have hInt (d : Cartesian → Cartesian) (hd : Continuous d) :
      IntegrableOn (fun w => ⟪d (normGraphPoint a w), ψ (normGraphPoint a w)⟫_ℝ * normAreaDensity a w)
        (normWallPatch a R) volume :=
    (((hd.comp hPoint).inner (hψ.comp hPoint)).mul hDens).continuousOn.integrableOn_compact
       (isCompact_closedBall (0 : Transverse) R) |>.mono_set (fun _ h => ball_subset_closedBall h.1)
  unfold normWallPairing
  rw [← integral_sub (hInt b hb) (hInt c hc)]
  congr 1
  funext w
  rw [inner_sub_left, sub_mul]

/-- Uniform charts for comparing two pulled-back cap solutions. A fixed small
physical patch sits in the common outer flat patch, and its smaller physical
patch contains a second common flat half-ball. -/
theorem exists_cap_comparison_charts
    {R r_mid r_core r_flat β K : ℝ} {j : ℕ}
    (hMidR : r_mid < R) (hMid : 0 ≤ r_mid) (hCore : 0 < r_core) (hFlat : 0 < r_flat)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) (hj : 1 ≤ j) :
    ∃ R' s KT Kφ, 0 < R' ∧ R' ≤ r_core ∧ 0 < s ∧ s < r_flat ∧ 0 ≤ KT ∧ 0 ≤ Kφ ∧
      ∀ {a : Transverse → ℝ} {z₀ : Cartesian}, z₀ 2 = 0 → Continuous a →
      HolderData (ball (0 : Transverse) R) a j β K →
      let w₀ := Lemma05NormalShear.horizontal z₀
      w₀ ∈ closedBall (0 : Transverse) r_mid →
      let y₀ := normGraphPoint a w₀
      let g : Transverse → ℝ := fun w => a (w + w₀) - a w₀
      let Q := {y : Cartesian | y ∈ ball 0 R' ∧ g (Lemma05Statement.horizontal y) < y 2}
      let Qsmall := {y : Cartesian | y ∈ ball 0 (R' / 2) ∧ g (Lemma05Statement.horizontal y) < y 2}
      let T : Cartesian → Cartesian := fun y => unshear a (y + y₀)
      let φ : Cartesian → Cartesian := fun x => shear a (x + z₀) - y₀
      ∃ χ : BoundaryChart Q 0 R' j β (2 * K),
        χ.e = LinearIsometryEquiv.refl ℝ Cartesian ∧ χ.a = g ∧
        (∀ y ∈ ball (0 : Cartesian) R',
          ‖y‖ + |a (Lemma05NormalShear.horizontal y + w₀) - a w₀| < r_core) ∧
        HolderData (ball (0 : Cartesian) R') T j β KT ∧
        MapsTo T Q (ball z₀ r_flat ∩ Lemma05HalfSpaceTraction.halfSpace) ∧
        MeasurePreserving T (volume.restrict Q) (volume.restrict (T '' Q)) ∧
        MapsTo φ (Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) s) Qsmall ∧
        HolderData (ball (0 : Cartesian) s) φ j β Kφ ∧
        (∀ x, T (φ x) = x + z₀) := by
  let t := min r_core (r_flat / 2)
  have ht : 0 < t := lt_min hCore (half_pos hFlat)
  obtain ⟨R', KT, hR', hR't, hMargin, hKT, hInverse⟩ :=
    exists_cap_approximation_unshear hMidR hMid ht hβ₀ hβ₁ hK hj
  obtain ⟨s₀, Kφ, hs₀, hKφ, hForward⟩ :=
    exists_halfBall_shear_into_recentered_chart hMidR (half_pos hR') hβ₀ hβ₁ hK hj
  let s := min s₀ (r_flat / 2)
  have hs : 0 < s := lt_min hs₀ (half_pos hFlat)
  have hsL : s ≤ s₀ := min_le_left _ _
  have hslt : s < r_flat := (min_le_right _ _).trans_lt (half_lt_self hFlat)
  refine ⟨R', s, KT, Kφ, hR', hR't.trans (min_le_left _ _), hs, hslt, hKT, hKφ, ?_⟩
  intro a z₀ hz₀ ha hA w₀ hw₀ y₀ g Q Qsmall T φ
  obtain ⟨hFit, hT, hMapT, hMP⟩ := hInverse hz₀ ha hA hw₀
  obtain ⟨hφ, hMapφ, _hφMP, hId⟩ := hForward hz₀ ha hA hw₀
  have hwNorm : ‖w₀‖ + R' ≤ R := by
    linarith [mem_closedBall_zero_iff.mp hw₀]
  obtain ⟨χ, hχe, hχa⟩ := shiftedGraph_boundaryChart hR' hwNorm hA
  refine ⟨χ, hχe, hχa, ?_, hT, ?_, hMP, ?_, ?_, hId⟩
  · exact fun y hy => (hFit y hy).trans_le (min_le_left _ _)
  · exact hMapT.mono_right (inter_subset_inter_left _ (ball_subset_ball ((min_le_right _ _).trans (half_le_self hFlat.le))))
  · exact hMapφ.mono_left (inter_subset_inter_right _ (ball_subset_ball hsL))
  · exact Lemma05CurvedFlattening.holderData_restrict isOpen_ball (ball_subset_ball hsL) hφ

/-- On the comparison patch, the weak equation with transformed volume data
uses the pressure and flat velocity gradient of the regular representatives. -/
theorem referenceVolumeData_of_flatRepresentatives
    {η : ℝ} {U V Q W : Set Cartesian} {T : Cartesian → Cartesian}
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u : CapVelocity U} {p : Lemma02ZeroTrace.ScalarLp U}
    {G Φ Φref J J₀ K₀ : Cartesian → Tensor} {f b : Cartesian → Cartesian}
    {d dref : Cartesian → ℝ} {ur : Cartesian → Cartesian} {pr : Cartesian → ℝ}
    (hMP : Measure.QuasiMeasurePreserving T (volume.restrict Q) (volume.restrict V))
    (hVU : V ⊆ U)
    (hGrad : fderiv ℝ ur =ᵐ[volume.restrict V] operatorGradientProjection U u)
    (hPr : pr =ᵐ[volume.restrict V] (p : Cartesian → ℝ))
    (hΦ : ∀ᵐ z ∂volume.restrict U, Φref z = Φ z +
      graphChangeFlux η (p z) (operatorGradientProjection U u z) (Φ z) (J z) (J₀ z) (K₀ z))
    (hd : ∀ᵐ z ∂volume.restrict U, dref z = d z +
      (divergenceOf ((operatorGradientProjection U u z).comp (J₀ z)) -
        divergenceOf ((operatorGradientProjection U u z).comp (J z))))
    (hSol : LocalWeakSolution η Q W wall (velocityProjection U u ∘ T) G (p ∘ T)
      f (Φref ∘ T) (dref ∘ T) b) :
    let Φr : Cartesian → Tensor := fun z => Φ z +
      graphChangeFlux η (pr z) (fderiv ℝ ur z) (Φ z) (J z) (J₀ z) (K₀ z)
    let dr : Cartesian → ℝ := fun z => d z +
      (divergenceOf ((fderiv ℝ ur z).comp (J₀ z)) - divergenceOf ((fderiv ℝ ur z).comp (J z)))
    LocalWeakSolution η Q W wall (velocityProjection U u ∘ T) G (p ∘ T) f (Φr ∘ T) (dr ∘ T) b := by
  intro Φr dr
  have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  have hΦr : Φref =ᵐ[volume.restrict V] Φr := by
    filter_upwards [ae_mono hμ hΦ, hGrad, hPr] with z hΦz hGz hpz
    change Φref z = Φ z + graphChangeFlux η (pr z) (fderiv ℝ ur z) (Φ z) (J z) (J₀ z) (K₀ z)
    rwa [hGz, hpz]
  have hdr : dref =ᵐ[volume.restrict V] dr := by
    filter_upwards [ae_mono hμ hd, hGrad] with z hdz hGz
    change dref z = d z + (divergenceOf ((fderiv ℝ ur z).comp (J₀ z)) -
      divergenceOf ((fderiv ℝ ur z).comp (J z)))
    rwa [hGz]
  exact localWeakSolution_volume_data_ae hSol Filter.EventuallyEq.rfl
    (hMP.ae_eq_comp hΦr) (hMP.ae_eq_comp hdr)

/-- Little Hölder regularity at a boundary point in normalized graph coordinates. -/
def NormalizedWallPatchWeakLittleInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 →
    ∀ (k : ℕ), 1 ≤ k → ∀ (r_mid R K : ℝ), 0 < r_mid → r_mid < R → 0 ≤ K →
      ∃ r_sub : ℝ, 0 < r_sub ∧
        ∀ (a : Transverse → ℝ), HolderData (ball (0 : Transverse) R) a (max 2 (k + 1)) β K →
          LittleData (ball (0 : Transverse) R) a (max 2 (k + 1)) β →
          ∀ (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
            (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
            (b : Cartesian → Cartesian) (Bf BΦ Bd Bb Bu Bp : ℝ),
            let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
            LocalWeakSolution η Q (ball 0 R) (normWallPairing a R) u G p f Φ d b →
            HolderData Q u (k + 1) β Bu → HolderData Q p k β Bp →
            ForceBound Q β f Bf k → HolderData Q Φ k β BΦ → HolderData Q d k β Bd →
            HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k β Bb →
            ForceLittle Q β f k → LittleData Q Φ k β → LittleData Q d k β →
            LittleData (normWallPatch a R) (b ∘ normGraphPoint a) k β →
            ∀ w ∈ normWallPatch a R, normGraphPoint a w ∈ closedBall 0 r_mid →
            let V := Q ∩ ball (normGraphPoint a w) r_sub
            LittleData V u (k + 1) β ∧ LittleData V p k β

/-- Rigid changes of coordinates preserve the little Hölder conclusion
at a boundary point and carry the weak solution and traction data with them. -/
theorem wall_patch_weak_little_of_normalized (hNorm : NormalizedWallPatchWeakLittleInput) :
    ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∀ (r_mid R K : ℝ), 0 < R → r_mid < R → 0 ≤ K →
      ∃ r_sub : ℝ, 0 < r_sub ∧
        ∀ {U : Set Cartesian} {c : Cartesian}
          (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          {w : Transverse}, w ∈ χ.wallPatch → χ.graphPoint w ∈ closedBall c r_mid →
          ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
            {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
            {b : Cartesian → Cartesian} {Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ},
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
            LittleData (U ∩ ball (χ.graphPoint w) r_sub) u (k + 1) β ∧
            LittleData (U ∩ ball (χ.graphPoint w) r_sub) p k β := by
  intro η β hη hβ₀ hβ₁ k hk r_mid R K hR hMidR hK
  let r_mid' := max (R / 2) r_mid
  have hMid' : 0 < r_mid' := (half_pos hR).trans_le (le_max_left _ _)
  have hMid'R : r_mid' < R := max_lt (half_lt_self hR) hMidR
  obtain ⟨r₀, hr₀, hPatch⟩ := hNorm η β hη hβ₀ hβ₁ k hk r_mid' R K hMid' hMid'R hK
  let r_sub := min r₀ (R - r_mid')
  have hrsub : 0 < r_sub := lt_min hr₀ (sub_pos.mpr hMid'R)
  refine ⟨r_sub, hrsub, ?_⟩
  intro U c χ w hw hwMid u p f Φ d b Bf BΦ Bd Bb Bu Bp hSol hu hp hf hΦ hd hb hχL hfL hΦL hdL hbL
  let G := fderiv ℝ u
  let Vw := (U ∩ ball c R) ∩ ball (χ.graphPoint w) r₀
  let T := nPhysToChart c χ.e
  let S := nChartToPhys c χ.e
  let Q := U ∩ ball c R
  let Q₀ := {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05Statement.horizontal y) < y 2}
  have hTS (x : Cartesian) : T (S x) = x := nPhysToChart_nChartToPhys c χ.e x
  have hST (x : Cartesian) : S (T x) = x := nChartToPhys_nPhysToChart c χ.e x
  have hS₀ : S 0 = c := by simp [S, nChartToPhys]
  have hPreQ : S ⁻¹' Q = Q₀ := by
    ext y
    change nChartToPhys c χ.e y ∈ U ∩ ball c R ↔ y ∈ Q₀
    rw [χ.domain]
    simp [Q₀, nChartToPhys, mem_ball, dist_eq_norm, χ.e.apply_symm_apply]
  have hImgQ : T '' Q = Q₀ := by
    rw [← hPreQ]
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, hST] using hx,
      fun hy => ⟨S y, hy, hTS y⟩⟩
  let eL : Cartesian →L[ℝ] Cartesian := χ.e.toContinuousLinearEquiv.toContinuousLinearMap
  have heL : ‖eL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (χ.e.norm_map x).le
  have hPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} {j : ℕ} {Bg : ℝ} (hg : HolderData Q g j β Bg) :
      HolderData Q₀ (fun y => g (S y)) j β Bg := by
    rw [← hImgQ]
    exact holderData_affineIsometry_pullback c χ.e hg
  let u₀ := fun y => χ.e (u (S y))
  let G₀ := fun y => nConjCLM χ.e (G (S y))
  let p₀ := fun y => p (S y)
  let f₀ := fun y => χ.e (f (S y))
  let Φ₀ := fun y => nConjCLM χ.e (Φ (S y))
  let d₀ := fun y => d (S y)
  let b₀ := fun y => χ.e (b (S y))
  have hSol₀ : LocalWeakSolution η Q₀ (ball 0 R) (normWallPairing χ.a R) u₀ G₀ p₀ f₀ Φ₀ d₀ b₀ :=
    localWeakSolution_boundaryChart_normalize χ hSol
  have hf₀ : ForceBound Q₀ β f₀ Bf k := by
    cases k with
    | zero => omega
    | succ _ => exact holderData_compCLM_contraction eL heL (hPull hf)
  have hΦ₀ : HolderData Q₀ Φ₀ k β BΦ :=
    holderData_compCLM_contraction (normConjTensor χ.e) (normConjTensor_le_one χ.e) (hPull hΦ)
  have hd₀ : HolderData Q₀ d₀ k β Bd := hPull hd
  have hPoint (v : Transverse) : χ.graphPoint v = S (normGraphPoint χ.a v) := rfl
  have hPointDist (v : Transverse) : dist (χ.graphPoint v) c = dist (normGraphPoint χ.a v) 0 := by
    calc dist (χ.graphPoint v) c = dist (S (normGraphPoint χ.a v)) c := by rw [hPoint]
      _ = dist (S (normGraphPoint χ.a v)) (S 0) := congrArg (dist (S (normGraphPoint χ.a v))) hS₀.symm
      _ = dist (normGraphPoint χ.a v) 0 := nChartToPhys_dist c χ.e _ _
  have hPatch_eq : χ.wallPatch = normWallPatch χ.a R := by
    ext v
    change (v ∈ ball (0 : Transverse) R ∧ dist (χ.graphPoint v) c < R) ↔
      (v ∈ ball (0 : Transverse) R ∧ dist (normGraphPoint χ.a v) 0 < R)
    rw [hPointDist]
  have hbData : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb := hb
  have hb₀ : HolderData (normWallPatch χ.a R) (b₀ ∘ normGraphPoint χ.a) k β Bb := by
    rw [← hPatch_eq]
    exact Lemma05CurvedFlattening.holderData_congr (fun v _ => by simp [b₀, hPoint, eL])
      (holderData_compCLM_contraction eL heL hbData)
  have hw₀ : w ∈ normWallPatch χ.a R := hPatch_eq ▸ hw
  have hwMid₀ : normGraphPoint χ.a w ∈ closedBall 0 r_mid' := by
    exact closedBall_subset_closedBall (le_max_right _ _)
      (mem_closedBall.mpr ((hPointDist w) ▸ mem_closedBall.mp hwMid))
  have hPullLittle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} {j : ℕ} (hg : LittleData Q g j β) :
      LittleData Q₀ (fun y => g (S y)) j β := by
    rw [← hImgQ]
    exact littleData_affineIsometry_pullback c χ.e hg
  have hu₀ : HolderData Q₀ u₀ (k + 1) β Bu := holderData_compCLM_contraction eL heL (hPull hu)
  have hp₀ : HolderData Q₀ p₀ k β Bp := hPull hp
  have hfL₀ : ForceLittle Q₀ β f₀ k := by
    cases k with
    | zero => omega
    | succ _ => exact littleData_compCLM eL (hPullLittle hfL)
  have hΦL₀ : LittleData Q₀ Φ₀ k β := littleData_compCLM (normConjTensor χ.e) (hPullLittle hΦL)
  have hbL₀ : LittleData (normWallPatch χ.a R) (b₀ ∘ normGraphPoint χ.a) k β := by
    rw [← hPatch_eq]
    exact littleData_congr (fun v _ => by simp [b₀, hPoint, eL]) (littleData_compCLM eL hbL)
  let V₀ := Q₀ ∩ ball (normGraphPoint χ.a w) r₀
  obtain ⟨hUL, hPL⟩ := hPatch χ.a ⟨χ.jets, χ.budget⟩ ⟨χ.jets, hχL⟩
    u₀ G₀ p₀ f₀ Φ₀ d₀ b₀ Bf BΦ Bd Bb Bu Bp hSol₀ hu₀ hp₀ hf₀ hΦ₀ hd₀ hb₀
    hfL₀ hΦL₀ (hPullLittle hdL) hbL₀ w hw₀ hwMid₀
  have hPreV : T ⁻¹' V₀ = Vw := by
    ext y
    have hDist : dist (T y) (normGraphPoint χ.a w) = dist y (χ.graphPoint w) := by
      calc dist (T y) (normGraphPoint χ.a w)
          = dist (S (T y)) (S (normGraphPoint χ.a w)) := (nChartToPhys_dist c χ.e _ _).symm
        _ = dist y (χ.graphPoint w) := by rw [hST, ← hPoint]
    change (T y ∈ Q₀ ∧ dist (T y) (normGraphPoint χ.a w) < r₀) ↔
      (y ∈ Q ∧ dist y (χ.graphPoint w) < r₀)
    rw [← hPreQ, mem_preimage, hST, hDist]
  have hImgV : S '' V₀ = Vw := by
    rw [← hPreV]
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, hTS] using hx,
      fun hy => ⟨T y, hy, hST y⟩⟩
  have hPushLittle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} {j : ℕ} (hg : LittleData V₀ g j β) :
      LittleData Vw (fun y => g (T y)) j β := by
    rw [← hImgV]
    change LittleData (nChartToPhys c χ.e '' V₀) (fun y => g (nPhysToChart c χ.e y)) j β
    rw [nChartToPhys_eq_affine c χ.e, nPhysToChart_eq_affine c χ.e]
    exact littleData_affineIsometry_pullback (-χ.e c) χ.e.symm hg
  let eInv : Cartesian →L[ℝ] Cartesian := χ.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUV : LittleData Vw u (k + 1) β := by
    refine littleData_congr (fun y _ => ?_) (littleData_compCLM eInv (hPushLittle hUL))
    change χ.e.symm (χ.e (u (S (T y)))) = u y
    rw [hST, χ.e.symm_apply_apply]
  have hPV : LittleData Vw p k β := by
    exact littleData_congr (fun y _ => congrArg p (hST y)) (hPushLittle hPL)
  have hBallR : ball (χ.graphPoint w) r_sub ⊆ ball c R := by
    intro x hx
    have hMidDist := mem_closedBall.mp hwMid
    have hsub := min_le_right r₀ (R - r_mid')
    exact mem_ball.mpr ((dist_triangle x (χ.graphPoint w) c).trans_lt (by
      linarith [mem_ball.mp hx, le_max_right (R / 2) r_mid]))
  have hS : U ∩ ball (χ.graphPoint w) r_sub ⊆ Vw := fun x hx =>
    ⟨⟨hx.1, hBallR hx.2⟩, ball_subset_ball (min_le_left _ _) hx.2⟩
  have hOpen : IsOpen (U ∩ ball (χ.graphPoint w) r_sub) := by
    have hEq : U ∩ ball (χ.graphPoint w) r_sub = Q ∩ ball (χ.graphPoint w) r_sub := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1,hBallR hx.2⟩,hx.2⟩, fun hx => ⟨hx.1.1,hx.2⟩⟩
    rw [hEq]
    exact (isOpen_boundaryChart χ).inter isOpen_ball
  exact ⟨Lemma05CurvedFlattening.littleData_restrict hOpen hS hUV,
    Lemma05CurvedFlattening.littleData_restrict hOpen hS hPV⟩
end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
