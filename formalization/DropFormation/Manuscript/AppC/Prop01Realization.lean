import DropFormation.Manuscript.AppA.Lemma02C1ChartWeak
import DropFormation.Manuscript.AppA.Lemma02ChartMeasure
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppB.Lemma01StressAction
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppB.Lemma01StressAction
import DropFormation.Manuscript.AppC.Lemma03WindowBridge
import DropFormation.Manuscript.AppC.Prop01AnalyticOperator
import DropFormation.Manuscript.AppC.Prop01GraphWallTransport
import DropFormation.Manuscript.AppC.Prop01GraphWeakStress

/-!
# Fixed-force Stokes realization of the analytic operator `unitVelocityOp`

Shows that for every perturbation `w : WindowPerturbation σ M` inside the small
analyticity ball (`‖w‖ < perturbationRadius (rOpConst L.C) M` and `‖w‖ ≤ 1 / 56`),
the pulled-back velocity field built from `solOp hσ₀ hσ₁ hM L (backgroundStrain 1 T) w`
is a regular fixed-force capillary solution on `graphTube (windowGraph 1 w)`, and its
`reducedGraphVelocity` equals `(unitVelocityOp hσ₀ hσ₁ hM L T w).onReal`.
-/

set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace Real Topology

namespace DropFormation.Manuscript.AppC.Prop01Realization

open AppA.Lemma02C1ChartWeak (weakDerivative_chart)
open AppA.Lemma02ChartMeasure (memLp_comp_chart)
open AppA.Lemma03AffineTransport (cartesianSplit cartesianSplit_symm_apply
  measurePreserving_cartesianSplit)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_add weakDerivative_congr)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppB.Lemma01OrthogonalAction (angleHaar rotation_apply)
open AppB.Lemma01PolarAverage (wallPoint)
open AppB.Lemma01Pressure (integrable_frobeniusPairing)
open AppB.Lemma01StressAction (memLp_stress)
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02RampCancellation (rampSlab measurableSet_rampSlab)
open Lemma02Stress (frobeniusPairing)
open Lemma03WindowBridge (integral_stretchStress_tubeTest stretchingGradient_eq_stretchGradient
  stretchingVelocity_eq_stretchGradient)
open Lemma06Kinematics (reducedGraphVelocity sectionAxialMean sectionAxialMean_eq_disc)
open Prop01AnalyticOperator
open Prop01CylinderHolder (CylinderSupportedHolder cylinderClosure isClosed_cylinderClosure
  mem_cylinderClosure_iff)
open Prop01GraphBoundary
open Prop01GraphChange
open Prop01GraphWallTransport (integral_wallPairing_pullback)
open Prop01GraphWeakPullback (pulledWeakDerivative)
open Prop01GraphWeakStress (integral_weakStress_pullback stressOfWeakGradient)
open Prop01LinearInverse (LinearCylinderInverse Prop01O2DataSpace cylinderWallVector unitCylH)
open Prop01Perturbation (perturbationRadius)
open Prop01RadialTrace (radialMean)
open Prop01RemoteGraphVelocity (WindowPerturbation graphVelocityAtFixedForce windowGraph)
open S02.Prop01Balance (sectionPoint)
open WindowSetting

noncomputable section

/-- The disturbance velocity on `Cartesian` realized by `solOp` via the radial
graph inverse chart `Θ.symm`. -/
def unitDisturbance {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) (w : WindowPerturbation σ M)
    (x : Cartesian) : Cartesian :=
  let h : ℝ → ℝ := windowGraph 1 w
  if hCont : Continuous h ∧ ∀ z, 0 < h z then
    let Θ := graphChart one_pos hCont.1 hCont.2
    L.linVel (solOp hσ₀ hσ₁ hM L (backgroundStrain 1 T) w).toProd (Θ.symm x)
  else 0

private lemma windowGraph_bounds_of_norm_le {σ M : ℝ} {w : WindowPerturbation σ M}
    (hw : ‖w‖ ≤ 1 / 56) :
    let h := windowGraph 1 w
    ContDiff ℝ 2 h ∧
    (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) ∧
    (∀ z, |deriv h z| ≤ 1 / 40) ∧
    (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) ∧
    (∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1) := by
  intro h
  have hw_val : ‖w.val‖ ≤ 1 / 56 := hw
  have hCont : ContDiff ℝ 2 h := contDiff_const.add w.val.contDiff
  have hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10 := fun z => by
    have h0 : |w.val.onReal z| ≤ 1 / 56 := (w.val.abs_apply_le z).trans hw_val
    obtain ⟨hl, hu⟩ := abs_le.mp h0
    dsimp only [h, windowGraph]
    change 9 / 10 ≤ 1 + w.val.onReal z ∧ 1 + w.val.onReal z ≤ 11 / 10
    exact ⟨by linarith, by linarith⟩
  have hDerivEq : deriv h = deriv w.val.onReal := by
    ext z
    exact ((w.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hDeriv2Eq : deriv (deriv h) = deriv (deriv w.val.onReal) := by
    rw [hDerivEq]
  have hSlope : ∀ z, |deriv h z| ≤ 1 / 40 := fun z => by
    rw [hDerivEq]
    have hEq1 : deriv w.val.onReal z = iteratedDeriv 1 w.val.onReal z := by
      rw [iteratedDeriv_one]
    rw [hEq1]
    have h1 : |iteratedDeriv 1 w.val.onReal z| ≤ 1 / 56 :=
      (w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z).trans hw_val
    linarith
  have hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40 := fun z => by
    rw [hDeriv2Eq]
    have hEq2 : deriv (deriv w.val.onReal) z = iteratedDeriv 2 w.val.onReal z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hEq2]
    have h2 : |iteratedDeriv 2 w.val.onReal z| ≤ 1 / 56 :=
      (w.val.abs_iteratedDeriv_le (j := 2) (by norm_num) z).trans hw_val
    have hUp : |h z| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [(hRad z).1], (hRad z).2⟩
    rw [abs_mul]
    calc
      |h z| * |iteratedDeriv 2 w.val.onReal z| ≤ (11 / 10) * (1 / 56) :=
        mul_le_mul hUp h2 (abs_nonneg _) (by positivity)
      _ ≤ 1 / 40 := by norm_num
  have hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1 := fun z hz => by
    dsimp only [h, windowGraph]
    rw [w.zero_of_not_mem hz, add_zero]
  exact ⟨hCont, hRad, hSlope, hCurv, hFlat⟩

private lemma meridianPoint_mem_cylinderClosure_local {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    meridianPoint r z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have ht : (WithLp.toLp 2 ![meridianPoint r z 0, meridianPoint r z 1] : Transverse) =
      r • WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [meridianPoint]
  rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hUnit : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Transverse)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [hUnit, mul_one]
  exact hr1

private lemma graphChart_symm_mem_tube_iff {h : ℝ → ℝ} (hc : Continuous h) (hh : ∀ z, 0 < h z)
    (x : Cartesian) :
    (graphChart one_pos hc hh).symm x ∈ graphTube unitCylH ↔ x ∈ graphTube h := by
  let Θ := graphChart one_pos hc hh
  change Θ.symm x ∈ graphTube unitCylH ↔ x ∈ graphTube h
  calc
    Θ.symm x ∈ graphTube unitCylH
        ↔ Θ (Θ.symm x) ∈ Θ '' graphTube unitCylH := by
          refine ⟨fun hx => ⟨Θ.symm x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ => ?_⟩
          exact Θ.injective hEq ▸ hy
    _ ↔ x ∈ graphTube h := by
          rw [Θ.apply_symm_apply, graphChart_image_cylinder one_pos hc hh]

private lemma graphChart_symm_mem_cylinderClosure_iff {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ z, 0 < h z) (x : Cartesian) :
    (graphChart one_pos hc hh).symm x ∈ cylinderClosure ↔ x ∈ closure (graphTube h) := by
  let Θ := graphChart one_pos hc hh
  have hImg : Θ '' graphTube unitCylH = graphTube h := graphChart_image_cylinder one_pos hc hh
  have hClosTube : closure (graphTube unitCylH) = cylinderClosure := by
    apply Subset.antisymm
    · exact isClosed_cylinderClosure.closure_subset_iff.mpr fun z hz => by
        rw [mem_cylinderClosure_iff]
        exact (show ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ < 1 from hz).le
    · intro z hz
      let seq : ℕ → Cartesian := fun k =>
        WithLp.toLp 2 ![(1 - 1 / ((k : ℝ) + 2)) * z 0, (1 - 1 / ((k : ℝ) + 2)) * z 1, z 2]
      have hMem (k : ℕ) : seq k ∈ graphTube unitCylH := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          linarith [show 1 / ((k : ℝ) + 2) < 1 by rw [div_lt_one hkpos]; linarith]
        have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
        change ‖(WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse)‖ < unitCylH ((seq k) 2)
        have ht : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
            (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![z 0, z 1] : Transverse) := by
          ext i; fin_cases i <;> simp [seq]
        rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
        calc
          (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖
              ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 :=
            mul_le_mul_of_nonneg_left ((mem_cylinderClosure_iff z).mp hz) hc0.le
          _ < 1 := by linarith only [hc1]
      have hLim : Tendsto seq atTop (𝓝 z) := by
        have hDiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [show (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k => k + 1) by
            ext k; simp [Nat.cast_add]; ring]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h1ε : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
        have heqSeq : seq = fun k : ℕ =>
            (1 - 1 / ((k : ℝ) + 2)) • WithLp.toLp 2 ![z 0, z 1, 0] +
              WithLp.toLp 2 ![0, 0, z 2] := by
          ext k i; fin_cases i <;> simp [seq]
        rw [heqSeq]
        have hZ : WithLp.toLp 2 ![z 0, z 1, 0] + WithLp.toLp 2 ![0, 0, z 2] = z := by
          ext i; fin_cases i <;> simp
        convert (h1ε.smul (tendsto_const_nhds (x := WithLp.toLp 2 ![z 0, z 1, 0]))).add
          (tendsto_const_nhds (x := WithLp.toLp 2 ![0, 0, z 2])) using 1
        · simp [one_smul, hZ]
      exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩
  have hClosImg : Θ.symm '' closure (graphTube h) = cylinderClosure := by
    have hPreImg : Θ.symm '' graphTube h = graphTube unitCylH := by
      ext y
      simp only [mem_image]
      exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (graphChart_symm_mem_tube_iff hc hh z).mpr hz,
        fun hy => ⟨Θ y, by rw [← hImg]; exact mem_image_of_mem _ hy, Θ.symm_apply_apply y⟩⟩
    rw [Θ.symm.image_closure, hPreImg, hClosTube]
  rw [← hClosImg]
  exact Θ.symm.injective.mem_set_image

private lemma norm_le_of_mem_rampSlab {h : ℝ → ℝ}
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) {a b : ℝ}
    {x : Cartesian} (hx : x ∈ rampSlab h (Icc a b)) :
    ‖x‖ ≤ max (|a|) (|b|) + 2 := by
  have hxT : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 11 / 10 :=
    (show ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2) from hx.2).le.trans (hRad (x 2)).2
  have hx0 : |x 0| ≤ 11 / 10 :=
    (show |x 0| ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ from by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 0).trans hxT
  have hx1 : |x 1| ≤ 11 / 10 :=
    (show |x 1| ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ from by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 1).trans hxT
  have hx2 : |x 2| ≤ max (|a|) (|b|) := abs_le.mpr
    ⟨by linarith [hx.1.1, neg_abs_le a, le_max_left (|a|) (|b|)],
      by linarith [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hSq0 := sq_le_sq' (abs_le.mp hx0).1 (abs_le.mp hx0).2
  have hSq1 := sq_le_sq' (abs_le.mp hx1).1 (abs_le.mp hx1).2
  have hSq2 := sq_le_sq' (abs_le.mp hx2).1 (abs_le.mp hx2).2
  simp only [Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg a, abs_nonneg b, le_max_left (|a|) (|b|), le_max_right (|a|) (|b|)]

private lemma isBounded_rampSlab {h : ℝ → ℝ}
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (a b : ℝ) :
    Bornology.IsBounded (rampSlab h (Icc a b)) :=
  isBounded_iff_forall_norm_le.mpr ⟨max (|a|) (|b|) + 2, fun _ hx =>
    norm_le_of_mem_rampSlab hRad hx⟩

private lemma inverseDifferential_symm_norm_le {h : ℝ → ℝ}
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    {z : Cartesian} (hz : z ∈ cylinderClosure) :
    ‖inverseDifferential 1 h z‖ ≤ 10 := by
  have hzT : ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ ≤ 1 := (mem_cylinderClosure_iff z).mp hz
  have hz0 : |z 0| ≤ 1 := by
    have h0 : |z 0| ≤ ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![z 0, z 1] : Transverse) 0
    exact h0.trans hzT
  have hz1 : |z 1| ≤ 1 := by
    have h1 : |z 1| ≤ ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![z 0, z 1] : Transverse) 1
    exact h1.trans hzT
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  have hv2 : |v 2| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 2
  have ha : |1 / h (z 2)| ≤ 10 / 9 := by
    have hp : 0 < h (z 2) := by linarith [(hRad (z 2)).1]
    rw [abs_of_pos (one_div_pos.mpr hp), one_div, inv_le_comm₀ hp (by norm_num)]
    linarith [(hRad (z 2)).1]
  have hb : |-(deriv h (z 2) / h (z 2))| ≤ 1 / 36 := by
    have hp : 0 < h (z 2) := by linarith [(hRad (z 2)).1]
    rw [abs_neg, abs_div, abs_of_pos hp]
    calc
      |deriv h (z 2)| / h (z 2) ≤ (1 / 40) / (9 / 10) :=
        div_le_div₀ (by positivity) (hSlope (z 2)) (by norm_num) (hRad (z 2)).1
      _ = 1 / 36 := by norm_num
  have hC0 : |inverseDifferential 1 h z v 0| ≤ (10 / 9 + 1 / 36) * ‖v‖ := by
    rw [inverseDifferential, radialDifferential_zero]
    calc
      |1 / h (z 2) * v 0 + -(deriv h (z 2) / h (z 2)) * z 0 * v 2|
          ≤ |1 / h (z 2)| * |v 0| + |-(deriv h (z 2) / h (z 2))| * |z 0| * |v 2| := by
            refine (abs_add_le _ _).trans ?_
            simp only [abs_mul]
            gcongr
      _ ≤ (10 / 9) * ‖v‖ + (1 / 36) * 1 * ‖v‖ := by gcongr
      _ = (10 / 9 + 1 / 36) * ‖v‖ := by ring
  have hC1 : |inverseDifferential 1 h z v 1| ≤ (10 / 9 + 1 / 36) * ‖v‖ := by
    rw [inverseDifferential, radialDifferential_one]
    calc
      |1 / h (z 2) * v 1 + -(deriv h (z 2) / h (z 2)) * z 1 * v 2|
          ≤ |1 / h (z 2)| * |v 1| + |-(deriv h (z 2) / h (z 2))| * |z 1| * |v 2| := by
            refine (abs_add_le _ _).trans ?_
            simp only [abs_mul]
            gcongr
      _ ≤ (10 / 9) * ‖v‖ + (1 / 36) * 1 * ‖v‖ := by gcongr
      _ = (10 / 9 + 1 / 36) * ‖v‖ := by ring
  have hC2 : |inverseDifferential 1 h z v 2| ≤ 1 * ‖v‖ := by
    rw [inverseDifferential, radialDifferential_two]
    simpa using hv2
  rw [EuclideanSpace.norm_eq]
  have hSq : ∑ i : Fin 3, ‖inverseDifferential 1 h z v i‖ ^ 2 ≤
      ((10 / 9 + 1 / 36) ^ 2 + (10 / 9 + 1 / 36) ^ 2 + 1) * ‖v‖ ^ 2 := by
    rw [Fin.sum_univ_three]
    have hs0 := sq_le_sq' (abs_le.mp hC0).1 (abs_le.mp hC0).2
    have hs1 := sq_le_sq' (abs_le.mp hC1).1 (abs_le.mp hC1).2
    have hs2 := sq_le_sq' (abs_le.mp hC2).1 (abs_le.mp hC2).2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖v‖]
  calc
    Real.sqrt (∑ i : Fin 3, ‖inverseDifferential 1 h z v i‖ ^ 2)
        ≤ Real.sqrt (100 * ‖v‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_nonneg ‖v‖]
    _ = 10 * ‖v‖ := by
          rw [show (100 : ℝ) * ‖v‖ ^ 2 = (10 * ‖v‖) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]

private def strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) +
    ContinuousLinearMap.adjoint.toContinuousLinearMap)

private lemma memLp_preimage_rampSlab {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (a b : ℝ) :
    let Θ := graphChart one_pos hc.continuous hPos
    MemLp (fun x => L.linVel y (Θ.symm x)) 2 (volume.restrict (rampSlab h (Icc a b))) ∧
    MemLp (fun x => ((L.linGrad y).toCartesian (Θ.symm x)).comp
      (inverseDifferential 1 h (Θ.symm x))) 2 (volume.restrict (rampSlab h (Icc a b))) := by
  intro Θ
  have hMeas : MeasurableSet (rampSlab unitCylH (Icc a b)) :=
    measurableSet_rampSlab measurable_const measurableSet_Icc
  have hPre : Θ.symm ⁻¹' rampSlab unitCylH (Icc a b) = rampSlab h (Icc a b) := by
    ext x
    change ((Θ.symm x) 2 ∈ Icc a b ∧
        ‖(WithLp.toLp 2 ![(Θ.symm x) 0, (Θ.symm x) 1] : Transverse)‖ < unitCylH ((Θ.symm x) 2)) ↔
      (x 2 ∈ Icc a b ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2))
    have h2 : (Θ.symm x) 2 = x 2 := by simp [Θ, graphChart]
    have hxTube : ‖(WithLp.toLp 2 ![(Θ.symm x) 0, (Θ.symm x) 1] : Transverse)‖ < unitCylH ((Θ.symm x) 2) ↔
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2) :=
      graphChart_symm_mem_tube_iff hc.continuous hPos x
    rw [h2, hxTube]
  have hJac : ∀ z ∈ rampSlab unitCylH (Icc a b),
      AppA.Lemma01Piola.jacobian Θ z ≤ (11 / 10 : ℝ) ^ 2 := fun z _ => by
    rw [graphChart_jacobian one_pos hc hPos z, div_one]
    have hLo : 0 ≤ h (z 2) := by linarith [(hRad (z 2)).1]
    exact pow_le_pow_left₀ hLo (hRad (z 2)).2 2
  have hVelMem := (memLp_comp_chart Θ.symm (graphChart_contDiff one_pos hc hPos) hMeas hJac
    (L.vel_locallyH1 y a b).1).1
  have hGradMem := (memLp_comp_chart Θ.symm (graphChart_contDiff one_pos hc hPos) hMeas hJac
    (L.vel_locallyH1 y a b).2).1
  rw [hPre] at hVelMem hGradMem
  refine ⟨hVelMem, ?_⟩
  let g : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun x =>
    ((L.linGrad y).toCartesian (Θ.symm x)).comp (inverseDifferential 1 h (Θ.symm x))
  have hgMeas : AEStronglyMeasurable g (volume.restrict (rampSlab h (Icc a b))) := by
    have hCompMeas : AEStronglyMeasurable (fun x => (L.linGrad y).toCartesian (Θ.symm x))
        (volume.restrict (rampSlab h (Icc a b))) := hGradMem.aestronglyMeasurable
    have hInvCont : Continuous (fun x => inverseDifferential 1 h (Θ.symm x)) := by
      let E00 : Cartesian →L[ℝ] Cartesian :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1)
      let E11 : Cartesian →L[ℝ] Cartesian :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)
      let E22 : Cartesian →L[ℝ] Cartesian :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
      let E20 : Cartesian →L[ℝ] Cartesian :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 0 1)
      let E21 : Cartesian →L[ℝ] Cartesian :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 1 1)
      have hInvEq : (fun z => inverseDifferential 1 h z) = fun z =>
          (1 / h (z 2)) • (E00 + E11) +
            (-(deriv h (z 2) / h (z 2)) * z 0) • E20 +
            (-(deriv h (z 2) / h (z 2)) * z 1) • E21 + E22 := by
        ext z v i
        fin_cases i <;>
          simp [inverseDifferential, radialDifferential_zero, radialDifferential_one,
            radialDifferential_two, E00, E11, E22, E20, E21]
      have hInv : Continuous (fun z => inverseDifferential 1 h z) := by
        rw [hInvEq]
        refine ((((continuous_const.div (hc.continuous.comp (EuclideanSpace.proj 2).continuous)
          fun z => (hPos _).ne').smul continuous_const).add
          ((((hc.continuous_deriv_one.comp (EuclideanSpace.proj 2).continuous).div
            (hc.continuous.comp (EuclideanSpace.proj 2).continuous) fun z => (hPos _).ne').neg.mul
            (EuclideanSpace.proj 0).continuous).smul continuous_const)).add
          ((((hc.continuous_deriv_one.comp (EuclideanSpace.proj 2).continuous).div
            (hc.continuous.comp (EuclideanSpace.proj 2).continuous) fun z => (hPos _).ne').neg.mul
            (EuclideanSpace.proj 1).continuous).smul continuous_const)).add continuous_const
      exact hInv.comp Θ.symm.continuous
    exact (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable
      (hCompMeas.prodMk hInvCont.aestronglyMeasurable)
  have hBound : MemLp (fun x => (10 : ℝ) • ((L.linGrad y).toCartesian (Θ.symm x))) 2
      (volume.restrict (rampSlab h (Icc a b))) := hGradMem.const_smul (10 : ℝ)
  refine hBound.of_le hgMeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_rampSlab hc.continuous.measurable measurableSet_Icc)] with x hx
  have hxCyl : Θ.symm x ∈ cylinderClosure := by
    rw [graphChart_symm_mem_cylinderClosure_iff hc.continuous hPos]
    exact subset_closure hx.2
  have hInvNorm := inverseDifferential_symm_norm_le hRad hSlope hxCyl
  have hSmulNorm : ‖(10 : ℝ) • (L.linGrad y).toCartesian (Θ.symm x)‖ =
      10 * ‖(L.linGrad y).toCartesian (Θ.symm x)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hSmulNorm]
  calc
    ‖g x‖ ≤ ‖(L.linGrad y).toCartesian (Θ.symm x)‖ * ‖inverseDifferential 1 h (Θ.symm x)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(L.linGrad y).toCartesian (Θ.symm x)‖ * 10 := by
      gcongr
    _ = 10 * ‖(L.linGrad y).toCartesian (Θ.symm x)‖ := mul_comm _ _

private lemma radialMean_stretching_add {h : ℝ → ℝ} (hh : ∀ z, 0 < h z) (e z : ℝ)
    {f : Cartesian → Cartesian} (hf : ContinuousOn f cylinderClosure) :
    radialMean (h z) (fun r => (stretchingVelocity e (meridianPoint r z) +
      f (meridianPoint ((h z)⁻¹ * r) z)) 2) =
      e * z + radialMean 1 (fun r => f (meridianPoint r z) 2) := by
  have hzPos : 0 < h z := hh z
  have hStretch : ∀ r : ℝ, stretchingVelocity e (meridianPoint r z) 2 = e * z := fun r => by
    rw [stretchingVelocity, stretchingGradient_apply]
    simp [stretchingRate, meridianPoint]
  simp only [PiLp.add_apply, hStretch]
  have hfCont : ContinuousOn (fun r : ℝ => f (meridianPoint ((h z)⁻¹ * r) z) 2) (Icc 0 (h z)) := by
    have hMap : ContinuousOn (fun r : ℝ => meridianPoint ((h z)⁻¹ * r) z) (Icc 0 (h z)) := by
      refine Continuous.continuousOn ?_
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i; fin_cases i <;> [exact continuous_const.mul continuous_id; exact continuous_const; exact continuous_const]
    refine (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn (hf.comp hMap ?_)
    intro r hr
    refine meridianPoint_mem_cylinderClosure_local (mul_nonneg (inv_nonneg.mpr hzPos.le) hr.1) ?_
    rw [inv_mul_le_one₀ hzPos]
    exact hr.2
  have hfInt : IntervalIntegrable (fun r : ℝ => r * f (meridianPoint ((h z)⁻¹ * r) z) 2) volume 0 (h z) :=
    ((continuous_id.continuousOn.mul hfCont).intervalIntegrable_of_Icc hzPos.le)
  have hConstInt : IntervalIntegrable (fun r : ℝ => r * (e * z)) volume 0 (h z) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hAdd : (∫ r in (0 : ℝ)..(h z), r * (e * z + f (meridianPoint ((h z)⁻¹ * r) z) 2)) =
      (∫ r in (0 : ℝ)..(h z), r * (e * z)) +
        ∫ r in (0 : ℝ)..(h z), r * f (meridianPoint ((h z)⁻¹ * r) z) 2 := by
    have hEq : (fun r : ℝ => r * (e * z + f (meridianPoint ((h z)⁻¹ * r) z) 2)) =
        (fun r : ℝ => r * (e * z) + r * f (meridianPoint ((h z)⁻¹ * r) z) 2) := by
      ext r; ring
    rw [hEq, intervalIntegral.integral_add hConstInt hfInt]
  have hFirst : (2 / (h z) ^ 2) * (∫ r in (0 : ℝ)..(h z), r * (e * z)) = e * z := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    field_simp [hzPos.ne']
    ring
  have hSecond : (2 / (h z) ^ 2) * (∫ r in (0 : ℝ)..(h z), r * f (meridianPoint ((h z)⁻¹ * r) z) 2) =
      2 / (1 : ℝ) ^ 2 * ∫ r in (0 : ℝ)..1, r * f (meridianPoint r z) 2 := by
    have hSub := intervalIntegral.integral_comp_mul_left
      (fun r : ℝ => r * (f (meridianPoint r z) 2)) (inv_ne_zero hzPos.ne') (a := 0) (b := h z)
    rw [mul_zero, inv_mul_cancel₀ hzPos.ne'] at hSub
    have hEqInt : (∫ r in (0 : ℝ)..(h z), r * f (meridianPoint ((h z)⁻¹ * r) z) 2) =
        h z * ∫ r in (0 : ℝ)..(h z), ((h z)⁻¹ * r) * f (meridianPoint ((h z)⁻¹ * r) z) 2 := by
      have hFun : (fun r : ℝ => r * f (meridianPoint ((h z)⁻¹ * r) z) 2) =
          fun r : ℝ => h z * (((h z)⁻¹ * r) * f (meridianPoint ((h z)⁻¹ * r) z) 2) := by
        ext r; field_simp [hzPos.ne']
      rw [hFun, intervalIntegral.integral_const_mul]
    rw [hEqInt, hSub, smul_eq_mul, inv_inv]
    field_simp [hzPos.ne']
  unfold radialMean
  rw [hAdd, mul_add, hFirst, hSecond]

private lemma rotation_stretchingVelocity (e φ : ℝ) (x : Cartesian) :
    stretchingVelocity e (rotateCartesian φ x) = rotateCartesian φ (stretchingVelocity e x) := by
  ext i
  fin_cases i <;>
    simp [stretchingVelocity, stretchingGradient_apply, stretchingRate, rotateCartesian] <;> ring

private lemma swirl_stretchingVelocity (e : ℝ) (x : Cartesian) :
    -x 1 * stretchingVelocity e x 0 + x 0 * stretchingVelocity e x 1 = 0 := by
  simp [stretchingVelocity, stretchingGradient_apply, stretchingRate]
  ring

private lemma divergenceOf_stretchingGradient (e : ℝ) :
    divergenceOf (stretchingGradient e) = 0 := by
  unfold divergenceOf
  simp [Fin.sum_univ_three, stretchingGradient_apply, stretchingRate]
  ring

private lemma continuous_wallParam {h : ℝ → ℝ} (hc : Continuous h) :
    Continuous (fun p : ℝ × ℝ => wallParam h p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (hc.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
  · exact (hc.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
  · exact continuous_snd

private lemma continuous_wallNormal {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h) :
    Continuous (fun p : ℝ × ℝ => wallNormal h p.1 p.2) := by
  have hNCont : Continuous (normalFactor h) :=
    (continuous_const.add (hc.continuous_deriv_one.pow 2)).sqrt
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Real.continuous_cos.comp continuous_fst).div (hNCont.comp continuous_snd) fun p =>
      (normalFactor_pos h p.2).ne'
  · exact (Real.continuous_sin.comp continuous_fst).div (hNCont.comp continuous_snd) fun p =>
      (normalFactor_pos h p.2).ne'
  · exact (hc.continuous_deriv_one.comp continuous_snd).neg.div (hNCont.comp continuous_snd) fun p =>
      (normalFactor_pos h p.2).ne'

private lemma continuous_graphCurvature {h : ℝ → ℝ} (hc : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) :
    Continuous (graphCurvature h) := by
  have hc1 : ContDiff ℝ 1 h := hc.of_le (by norm_num)
  have hh' : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hc |>.2.2
  have hNCont : Continuous (normalFactor h) := (continuous_const.add (hc1.continuous_deriv_one.pow 2)).sqrt
  have hh2Cont : Continuous (deriv (deriv h)) := hh'.continuous_deriv_one
  unfold graphCurvature
  exact (continuous_const.div (hc.continuous.mul hNCont) fun z =>
    (mul_pos (hPos z) (normalFactor_pos h z)).ne').sub
    (hh2Cont.div (hNCont.pow 3) fun z => (pow_pos (normalFactor_pos h z) 3).ne')

private lemma integrableOn_tube_of_rampSlab {h : ℝ → ℝ} (hc : Continuous h) {N : ℝ}
    {f : Cartesian → ℝ} (hSlab : IntegrableOn f (rampSlab h (Icc (-N) N)))
    (hZero : ∀ x ∈ graphTube h, N ≤ |x 2| → f x = 0) :
    IntegrableOn f (graphTube h) ∧
      (∫ x in graphTube h, f x) = ∫ x in rampSlab h (Icc (-N) N), f x := by
  have hTubeMeas : MeasurableSet (graphTube h) := (isOpen_graphTube hc).measurableSet
  have hSlabMeas : MeasurableSet (rampSlab h (Icc (-N) N)) :=
    measurableSet_rampSlab hc.measurable measurableSet_Icc
  have hIndEq : (graphTube h).indicator f = (rampSlab h (Icc (-N) N)).indicator f := by
    ext x
    by_cases hxSlab : x ∈ rampSlab h (Icc (-N) N)
    · have hxTube : x ∈ graphTube h := hxSlab.2
      rw [indicator_of_mem hxSlab, indicator_of_mem hxTube]
    · rw [indicator_of_notMem hxSlab]
      by_cases hxTube : x ∈ graphTube h
      · rw [indicator_of_mem hxTube]
        have hxOut : N ≤ |x 2| := by
          have hNotIcc : x 2 ∉ Icc (-N) N := fun hI => hxSlab ⟨hI, hxTube⟩
          rw [mem_Icc, not_and_or, not_le, not_le] at hNotIcc
          rcases hNotIcc with hLt | hGt
          · exact (by linarith : N ≤ -x 2).trans (neg_le_abs (x 2))
          · exact (by linarith : N ≤ x 2).trans (le_abs_self (x 2))
        exact hZero x hxTube hxOut
      · rw [indicator_of_notMem hxTube]
  have hInt : IntegrableOn f (graphTube h) := by
    rw [← integrable_indicator_iff hTubeMeas, hIndEq, integrable_indicator_iff hSlabMeas]
    exact hSlab
  have hEq : (∫ x in graphTube h, f x) = ∫ x in rampSlab h (Icc (-N) N), f x := by
    rw [← integral_indicator hTubeMeas, hIndEq, integral_indicator hSlabMeas]
  exact ⟨hInt, hEq⟩

private lemma cartesianSplit_last_symm_local (p : Transverse × ℝ) :
    ((cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv).symm p =
      sectionPoint p.1 p.2 := by
  change (cartesianSplit (Fin.last 2)).symm p = sectionPoint p.1 p.2
  rw [cartesianSplit_symm_apply]
  ext i
  fin_cases i <;> rfl

private lemma stress_add_one (p₁ p₂ : ℝ) (A₁ A₂ : Cartesian →L[ℝ] Cartesian) :
    stress 1 (p₁ + p₂) (A₁ + A₂) = stress 1 p₁ A₁ + stress 1 p₂ A₂ := by
  ext v i
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    map_add ContinuousLinearMap.adjoint A₁ A₂, PiLp.add_apply, PiLp.smul_apply]
  ring

set_option maxHeartbeats 600000 in
private lemma realized_weakTraction {σ M : ℝ} (L : LinearCylinderInverse σ M)
    (y : Prop01O2DataSpace σ M) (e : ℝ) {h : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 h) (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hSolStress : ∀ x ∈ cylinderClosure,
      stress 1 ((L.linPress y).toCartesian x) ((L.linGrad y).toCartesian x) +
          (y.1 : CylinderSupportedHolder σ M (Cartesian →L[ℝ] Cartesian)).val.toCartesian x =
        stressOfWeakGradient 1 h (L.linGrad y).toCartesian (L.linPress y).toCartesian x)
    (hSolWall : ∀ θ z : ℝ,
      cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH θ z) =
        wallLoad 1 e h θ z)
    (hPressureL2 : MemLp (fun x => (L.linPress y).toCartesian
      ((graphChart one_pos hc1.continuous hPos).symm x))
      2 (volume.restrict (graphTube h))) :
    let Θ := graphChart one_pos hc1.continuous hPos
    let A : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
      stretchingGradient e + ((L.linGrad y).toCartesian (Θ.symm x)).comp
        (inverseDifferential 1 h (Θ.symm x))
    let p : Cartesian → ℝ := fun x => stretchingPressure 1 e + (L.linPress y).toCartesian (Θ.symm x)
    ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
      (∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
        -capillaryWallPairing h φ := by
  intro Θ A p φ hφ
  let A_ref := (L.linGrad y).toCartesian
  let q_ref := (L.linPress y).toCartesian
  let A_lin : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
    (A_ref (Θ.symm x)).comp (inverseDifferential 1 h (Θ.symm x))
  let p_lin : Cartesian → ℝ := fun x => q_ref (Θ.symm x)
  rcases hφ with ⟨hφ1, N₀, hφSupp⟩
  let N : ℝ := max N₀ 0 + 1
  have hNpos : 0 < N := by positivity
  have hN0_le : N₀ ≤ N := by dsimp [N]; linarith [le_max_left N₀ 0]
  have hφSuppN : ∀ x, N ≤ |x 2| → φ x = 0 := fun x hx =>
    hφSupp x (hN0_le.trans hx)
  have hfdZero : ∀ x, N ≤ |x 2| → fderiv ℝ φ x = 0 := fun x hx => by
    have hxGt : max N₀ 0 < |x 2| := by dsimp [N] at hx; linarith
    have hOpen : {y : Cartesian | max N₀ 0 < |y 2|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj 2).continuous)).mem_nhds hxGt
    have hEv : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hOpen] with z hz
      exact hφSupp z ((le_max_left N₀ 0).trans hz.le)
    exact hEv.fderiv_eq.trans (by simp)
  have hStressSplit : ∀ x, stress 1 (p x) (A x) =
      stretchStress 1 e + stress 1 (p_lin x) (A_lin x) := fun x => by
    change stress 1 (stretchingPressure 1 e + p_lin x) (stretchingGradient e + A_lin x) =
      stretchStress 1 e + stress 1 (p_lin x) (A_lin x)
    rw [stress_add_one, stretchStress_eq_stress, stretchingGradient_eq_stretchGradient]
    rfl
  have hFrobSplit : ∀ x, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) =
      frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x) +
        frobeniusPairing (stress 1 (p_lin x) (A_lin x)) (fderiv ℝ φ x) := fun x => by
    rw [hStressSplit x]
    unfold frobeniusPairing
    simp [inner_add_left, Finset.sum_add_distrib]
  have hKCompact : IsCompact (closure (rampSlab h (Icc (-N) N))) :=
    (isBounded_rampSlab hRad (-N) N).isCompact_closure
  have hIntStretch : IntegrableOn (fun x => frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x))
      (graphTube h) := by
    have hCont : Continuous (fun x => frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x)) := by
      unfold frobeniusPairing
      refine continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.inner ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hSlab : IntegrableOn (fun x => frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x))
        (rampSlab h (Icc (-N) N)) :=
      (hCont.continuousOn.integrableOn_compact hKCompact).mono_set subset_closure
    refine (integrableOn_tube_of_rampSlab hc1.continuous hSlab fun x _ hx => ?_).1
    simp [hfdZero x hx, frobeniusPairing]
  have hIntLin : IntegrableOn (fun x => frobeniusPairing (stress 1 (p_lin x) (A_lin x)) (fderiv ℝ φ x))
      (graphTube h) := by
    have hpSlab : MemLp p_lin 2 (volume.restrict (rampSlab h (Icc (-N) N))) :=
      hPressureL2.mono_measure (Measure.restrict_mono (fun _ hx => hx.2) le_rfl)
    have hASlab : MemLp A_lin 2 (volume.restrict (rampSlab h (Icc (-N) N))) :=
      (memLp_preimage_rampSlab L y hc1 hPos hRad hSlope (-N) N).2
    have hStressSlab : MemLp (fun x => stress 1 (p_lin x) (A_lin x)) 2
        (volume.restrict (rampSlab h (Icc (-N) N))) :=
      memLp_stress hASlab hpSlab
    have hFdSlab : MemLp (fderiv ℝ φ) 2 (volume.restrict (rampSlab h (Icc (-N) N))) := by
      have hCont : ContinuousOn (fderiv ℝ φ) (closure (rampSlab h (Icc (-N) N))) :=
        (hφ1.continuous_fderiv (by simp)).continuousOn
      obtain ⟨C, hC⟩ := hKCompact.exists_bound_of_continuousOn hCont
      have : IsFiniteMeasure (volume.restrict (rampSlab h (Icc (-N) N))) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using (isBounded_rampSlab hRad (-N) N).measure_lt_top⟩
      exact MemLp.of_bound (hφ1.continuous_fderiv (by simp)).aestronglyMeasurable C
        (by
          filter_upwards [ae_restrict_mem (measurableSet_rampSlab hc1.continuous.measurable measurableSet_Icc)]
            with x hx
          exact hC x (subset_closure hx))
    have hSlab : IntegrableOn (fun x => frobeniusPairing (stress 1 (p_lin x) (A_lin x)) (fderiv ℝ φ x))
        (rampSlab h (Icc (-N) N)) :=
      integrable_frobeniusPairing hStressSlab hFdSlab
    refine (integrableOn_tube_of_rampSlab hc1.continuous hSlab fun x _ hx => ?_).1
    simp [hfdZero x hx, frobeniusPairing]
  have hLHSSplit : (∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
      (∫ x in graphTube h, frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x)) +
        ∫ x in graphTube h, frobeniusPairing (stress 1 (p_lin x) (A_lin x)) (fderiv ℝ φ x) := by
    simp_rw [hFrobSplit]
    exact integral_add hIntStretch hIntLin
  let ψ : Cartesian → Cartesian := φ ∘ Θ
  have hψTest : IsTubeTest ψ := by
    refine ⟨hφ1.comp (graphChart_contDiff one_pos hc1 hPos), N, fun x hx => ?_⟩
    have hx2 : (Θ x) 2 = x 2 := by simp [Θ, graphChart]
    exact hφSuppN (Θ x) (by simpa [hx2] using hx)
  have hPullWeak := L.weak_tubeTest y ψ hψTest
  have hLinStressEq :
      (∫ x in graphTube h, frobeniusPairing (stress 1 (p_lin x) (A_lin x)) (fderiv ℝ φ x)) =
      ∫ z : ℝ, (2 * Real.pi) * ∫ θ : Real.Angle,
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
          ψ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
    have hTubeImg : Θ '' graphTube unitCylH = graphTube h :=
      graphChart_image_cylinder one_pos hc1.continuous hPos
    have hPB := integral_weakStress_pullback one_pos hc1 hPos
      (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet A_lin (fderiv ℝ φ) p_lin
    dsimp only at hPB
    rw [hTubeImg] at hPB
    rw [hPB, ← hPullWeak]
    apply setIntegral_congr_fun (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet
    intro x hx
    have hxClos : x ∈ cylinderClosure := subset_closure hx
    have hpA : pulledWeakDerivative one_pos hc1.continuous hPos A_lin = A_ref := by
      funext z
      dsimp only [pulledWeakDerivative, A_lin]
      rw [Θ.symm_apply_apply, ContinuousLinearMap.comp_assoc,
        inverse_comp_differential one_ne_zero (hPos _).ne', ContinuousLinearMap.comp_id]
    have hpFd : pulledWeakDerivative one_pos hc1.continuous hPos (fderiv ℝ φ) x = fderiv ℝ ψ x := by
      dsimp only [pulledWeakDerivative, ψ]
      have hFΘ : HasFDerivAt Θ (differential 1 h x) x :=
        hasFDerivAt_graphChart one_pos hc1.continuous hPos (hc1.differentiable one_ne_zero _)
      have hFφ : HasFDerivAt φ (fderiv ℝ φ (Θ x)) (Θ x) :=
        (hφ1.differentiable one_ne_zero _).hasFDerivAt
      exact (hFφ.comp x hFΘ).fderiv.symm
    have hpQ : p_lin ∘ Θ = q_ref := by
      funext z
      simp [p_lin]
    dsimp only
    rw [hpA, hpFd, hpQ, ← hSolStress x hxClos]
  have hAngToIoc : ∀ z : ℝ,
      (2 * Real.pi) * ∫ θ : Real.Angle,
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
          ψ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ := fun z => by
    have hPre := AddCircle.integral_preimage (2 * Real.pi) 0
      (fun θ : Real.Angle =>
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
          ψ (wallPoint unitCylH θ z)⟫_ℝ)
    rw [zero_add] at hPre
    have hCon : (∫ θ in Ioc 0 (2 * Real.pi),
          ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ) =
        ∫ θ in Ioc 0 (2 * Real.pi),
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
              (wallPoint unitCylH (θ : Real.Angle) z),
            ψ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hpt : wallPoint unitCylH (θ : Real.Angle) z = wallParam unitCylH θ z := by
        ext i; fin_cases i <;> simp [wallPoint, rotation_apply, meridianPoint, wallParam, unitCylH,
          Real.Angle.cos_coe, Real.Angle.sin_coe]
      rw [hpt, hSolWall θ z]
    symm
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hCon]
    calc
      (∫ θ in Ioc 0 (2 * Real.pi),
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
              (wallPoint unitCylH (θ : Real.Angle) z),
            ψ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ)
          = ∫ θ : AddCircle (2 * Real.pi),
              ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
                ψ (wallPoint unitCylH θ z)⟫_ℝ := hPre
      _ = (2 * Real.pi) * ∫ θ : Real.Angle,
              ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
                ψ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
            rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
            rfl
  simp_rw [hAngToIoc] at hLinStressEq
  have hLinCompact :
      (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ) =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le (by linarith [hNpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hzAbs : N ≤ |z| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hLt | hGt
      · exact (by linarith : N ≤ -z).trans (neg_le_abs z)
      · exact (by linarith : N ≤ z).trans (le_abs_self z)
    have hZero (θ : ℝ) :
        ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ = 0 := by
      have hpt : (φ ∘ Θ) (wallParam unitCylH θ z) = 0 := by
        apply hφSuppN
        simp [Θ, graphChart, wallParam, hzAbs]
      rw [hpt, inner_zero_right]
    simp_rw [hZero]
    simp
  have hPullWall := integral_wallPairing_pullback one_pos hc1.continuous hPos e (-N) N φ
  have hOneMul :
      (∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam unitCylH θ z)⟫_ℝ) =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 : ℝ) * ⟪wallLoad 1 e h θ z, (φ ∘ Θ) (wallParam (fun _ => 1) θ z)⟫_ℝ := by
    have hCyl : unitCylH = fun _ => (1 : ℝ) := rfl
    simp_rw [hCyl, one_mul]
  rw [hLinCompact, hOneMul, ← hPullWall] at hLinStressEq
  have hStretchTube := integral_stretchStress_tubeTest e hc1 hPos ⟨hφ1, N₀, hφSupp⟩
  have hStretchCompact :
      (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z)) =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    rw [intervalIntegral.integral_of_le (by linarith [hNpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hzAbs : N ≤ |z| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hLt | hGt
      · exact (by linarith : N ≤ -z).trans (neg_le_abs z)
      · exact (by linarith : N ≤ z).trans (le_abs_self z)
    have hZero (θ : ℝ) :
        ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) = 0 := by
      have hpt : φ (wallParam h θ z) = 0 := hφSuppN _ (by simpa [wallParam] using hzAbs)
      rw [hpt, inner_zero_right, zero_mul]
    simp [hZero]
  have hCapCompact :
      capillaryWallPairing h φ =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    unfold capillaryWallPairing
    rw [intervalIntegral.integral_of_le (by linarith [hNpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hzAbs : N ≤ |z| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hLt | hGt
      · exact (by linarith : N ≤ -z).trans (neg_le_abs z)
      · exact (by linarith : N ≤ z).trans (le_abs_self z)
    have hZero (θ : ℝ) :
        graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) = 0 := by
      have hpt : φ (wallParam h θ z) = 0 := hφSuppN _ (by simpa [wallParam] using hzAbs)
      rw [hpt, inner_zero_right, mul_zero, zero_mul]
    simp [hZero]
  have hWNCont := continuous_wallNormal hc1
  have hWPCont := continuous_wallParam hc1.continuous
  have hCurvCont := continuous_graphCurvature hc2 hPos
  have hNCont : Continuous (normalFactor h) :=
    (continuous_const.add (hc1.continuous_deriv_one.pow 2)).sqrt
  have hDensCont : Continuous (fun z => h z * normalFactor h z) := hc1.continuous.mul hNCont
  have hJointStretch : Continuous (fun p : ℝ × ℝ =>
      ⟪stretchStress 1 e (wallNormal h p.2 p.1), φ (wallParam h p.2 p.1)⟫_ℝ *
        (h p.1 * normalFactor h p.1)) :=
    (((stretchStress 1 e).continuous.comp (hWNCont.comp continuous_swap)).inner
      (hφ1.continuous.comp (hWPCont.comp continuous_swap))).mul (hDensCont.comp continuous_fst)
  have hJointLin : Continuous (fun p : ℝ × ℝ =>
      ⟪wallDensity h p.2 p.1 •
          ((-graphCurvature h p.1) • wallNormal h p.2 p.1 -
            stretchStress 1 e (wallNormal h p.2 p.1)),
        φ (wallParam h p.2 p.1)⟫_ℝ) := by
    have hCurvS : Continuous (fun p : ℝ × ℝ =>
        (-graphCurvature h p.1) • wallNormal h p.2 p.1 -
          stretchStress 1 e (wallNormal h p.2 p.1)) :=
      ((hCurvCont.comp continuous_fst).neg.smul (hWNCont.comp continuous_swap)).sub
        ((stretchStress 1 e).continuous.comp (hWNCont.comp continuous_swap))
    have hWallEq : (fun p : ℝ × ℝ =>
        ⟪wallDensity h p.2 p.1 •
            ((-graphCurvature h p.1) • wallNormal h p.2 p.1 -
              stretchStress 1 e (wallNormal h p.2 p.1)),
          φ (wallParam h p.2 p.1)⟫_ℝ) =
        fun p : ℝ × ℝ =>
          ⟪(h p.1 * normalFactor h p.1) •
              ((-graphCurvature h p.1) • wallNormal h p.2 p.1 -
                stretchStress 1 e (wallNormal h p.2 p.1)),
            φ (wallParam h p.2 p.1)⟫_ℝ := by
      funext p
      rw [wallDensity_eq (hPos p.1).le p.2]
    rw [hWallEq]
    exact ((hDensCont.comp continuous_fst).smul hCurvS).inner
      (hφ1.continuous.comp (hWPCont.comp continuous_swap))
  have hOuterStretch : Continuous (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJointStretch 0 (2 * Real.pi)
  have hOuterLin : Continuous (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪wallDensity h θ z •
          ((-graphCurvature h z) • wallNormal h θ z - stretchStress 1 e (wallNormal h θ z)),
        φ (wallParam h θ z)⟫_ℝ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJointLin 0 (2 * Real.pi)
  rw [hLHSSplit, hStretchTube, hStretchCompact, hLinStressEq,
    ← intervalIntegral.integral_add (hOuterStretch.intervalIntegrable (-N) N)
      (hOuterLin.intervalIntegrable (-N) N), hCapCompact, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have hInner1 : IntervalIntegrable (fun θ : ℝ =>
      ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z)) volume 0 (2 * Real.pi) :=
    (hJointStretch.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hInner2 : IntervalIntegrable (fun θ : ℝ =>
      ⟪wallDensity h θ z •
          ((-graphCurvature h z) • wallNormal h θ z - stretchStress 1 e (wallNormal h θ z)),
        φ (wallParam h θ z)⟫_ℝ) volume 0 (2 * Real.pi) :=
    (hJointLin.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_add hInner1 hInner2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [wallDensity_eq (hPos z).le θ, inner_smul_left, inner_sub_left, real_inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

private lemma realized_locallyH1 {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (e : ℝ)
    {h : ℝ → ℝ} (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (u : Cartesian → Cartesian)
    (hu_eq : ∀ x, u x = stretchingVelocity e x +
      L.linVel y ((graphChart one_pos hc1.continuous hPos).symm x))
    (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (hA_eq : ∀ x, A x = stretchingGradient e +
      ((L.linGrad y).toCartesian ((graphChart one_pos hc1.continuous hPos).symm x)).comp
        (inverseDifferential 1 h ((graphChart one_pos hc1.continuous hPos).symm x)))
    (a b : ℝ) :
    MemLp u 2 (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp A 2 (volume.restrict (rampSlab h (Icc a b))) := by
  have hMem := memLp_preimage_rampSlab L y hc1 hPos hRad hSlope a b
  have hMeasSlab : MeasurableSet (rampSlab h (Icc a b)) :=
    measurableSet_rampSlab hc1.continuous.measurable measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (rampSlab h (Icc a b))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (isBounded_rampSlab hRad a b).measure_lt_top⟩
  have hStretchVelLp : MemLp (stretchingVelocity e) 2 (volume.restrict (rampSlab h (Icc a b))) := by
    refine MemLp.of_bound (stretchingGradient e).continuous.aestronglyMeasurable
      (‖stretchingGradient e‖ * (max (|a|) (|b|) + 2)) ?_
    filter_upwards [ae_restrict_mem hMeasSlab] with x hx
    calc
      ‖stretchingGradient e x‖ ≤ ‖stretchingGradient e‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖stretchingGradient e‖ * (max (|a|) (|b|) + 2) := by
        gcongr
        exact norm_le_of_mem_rampSlab hRad hx
  have hStretchGradLp : MemLp (fun _ : Cartesian => stretchingGradient e) 2
      (volume.restrict (rampSlab h (Icc a b))) :=
    memLp_const (stretchingGradient e)
  have hA_aesm : AEStronglyMeasurable A (volume.restrict (rampSlab h (Icc a b))) :=
    (hStretchGradLp.1.add hMem.2.1).congr (ae_of_all _ fun x => (hA_eq x).symm)
  have hNormSum : MemLp (fun x => ‖stretchingGradient e‖ +
      ‖((L.linGrad y).toCartesian ((graphChart one_pos hc1.continuous hPos).symm x)).comp
        (inverseDifferential 1 h ((graphChart one_pos hc1.continuous hPos).symm x))‖)
      2 (volume.restrict (rampSlab h (Icc a b))) :=
    hStretchGradLp.norm.add hMem.2.norm
  refine ⟨(hStretchVelLp.add hMem.1).ae_eq (ae_of_all _ fun x => (hu_eq x).symm), ?_⟩
  refine hNormSum.of_le hA_aesm (ae_of_all _ fun x => ?_)
  have hNx : ‖A x‖ ≤ ‖stretchingGradient e‖ +
      ‖((L.linGrad y).toCartesian ((graphChart one_pos hc1.continuous hPos).symm x)).comp
        (inverseDifferential 1 h ((graphChart one_pos hc1.continuous hPos).symm x))‖ := by
    rw [hA_eq x]
    exact norm_add_le _ _
  refine hNx.trans (le_abs_self _ |>.trans ?_)
  rw [Real.norm_eq_abs]

private lemma realized_weakGradient {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (e : ℝ)
    {h : ℝ → ℝ} (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (u : Cartesian → Cartesian)
    (hu_eq : ∀ x, u x = stretchingVelocity e x +
      L.linVel y ((graphChart one_pos hc1.continuous hPos).symm x)) :
    let Θ := graphChart one_pos hc1.continuous hPos
    let A : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
      stretchingGradient e + ((L.linGrad y).toCartesian (Θ.symm x)).comp
        (inverseDifferential 1 h (Θ.symm x))
    WeakDerivative volume (graphTube h) u A := by
  intro Θ A e₀ φ hφ hφc hφSupp
  let A_ref := (L.linGrad y).toCartesian
  let A_lin : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
    (A_ref (Θ.symm x)).comp (inverseDifferential 1 h (Θ.symm x))
  have hLocallyH1 := fun a b => realized_locallyH1 L y e hc1 hPos hRad hSlope u hu_eq A (fun _ => rfl) a b
  obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball (0 : Cartesian)
  let R : ℝ := max 1 R₀
  let U : Set Cartesian := rampSlab h (Ioo (-R) R)
  have hUopen : IsOpen U := by
    have hTube : IsOpen (graphTube h) := isOpen_graphTube hc1.continuous
    have hAxial : IsOpen {x : Cartesian | x 2 ∈ Ioo (-R) R} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hEq : U = graphTube h ∩ {x : Cartesian | x 2 ∈ Ioo (-R) R} := by
      ext x
      exact and_comm
    rw [hEq]
    exact hTube.inter hAxial
  have hφU : tsupport φ ⊆ U := fun x hx => by
    refine ⟨?_, hφSupp hx⟩
    have hxB : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hR₀ hx)
    have hx2 : |x 2| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 2
    have hR0 : R₀ ≤ R := le_max_right 1 R₀
    exact mem_Ioo.mpr ⟨by linarith [(abs_lt.mp (hx2.trans_lt hxB)).1, hR0],
      by linarith [(abs_lt.mp (hx2.trans_lt hxB)).2, hR0]⟩
  let V : Set Cartesian := Θ.symm '' U
  have hVSub : V ⊆ graphTube unitCylH := fun z ⟨x, hx, hzx⟩ => by
    rw [← hzx, graphChart_symm_mem_tube_iff hc1.continuous hPos]
    exact hx.2
  have hWeakV : WeakDerivative volume V (L.linVel y) A_ref := by
    intro e₁ ψ hψ hψc hψV
    have hFull := L.grad_weakDerivative y e₁ ψ hψ hψc (hψV.trans hVSub)
    have hEqL : (∫ x in graphTube unitCylH, (fderiv ℝ ψ x) e₁ • L.linVel y x) =
        ∫ x in V, (fderiv ℝ ψ x) e₁ • L.linVel y x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxNot : x ∉ tsupport ψ := fun hMem => hx (hVSub (hψV hMem))
        rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxNot : x ∉ tsupport ψ := fun hMem => hx (hψV hMem)
        rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])).symm
    have hEqR : (∫ x in graphTube unitCylH, ψ x • A_ref x e₁) =
        ∫ x in V, ψ x • A_ref x e₁ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxNot : x ∉ tsupport ψ := fun hMem => hx (hVSub (hψV hMem))
        rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxNot : x ∉ tsupport ψ := fun hMem => hx (hψV hMem)
        rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])).symm
    rw [← hEqL, ← hEqR]
    exact hFull
  have hUPre : Θ.symm ⁻¹' V = U := by
    ext x; exact ⟨fun ⟨z, hz, hEq⟩ => Θ.symm.injective hEq ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  have hVopen : IsOpen V := by
    have hVEq : V = Θ ⁻¹' U := by
      ext z
      refine ⟨fun ⟨x, hx, hzx⟩ => ?_, fun hz => ⟨Θ z, hz, Θ.symm_apply_apply z⟩⟩
      change Θ z ∈ U
      rw [← hzx, Θ.apply_symm_apply]
      exact hx
    rw [hVEq]
    exact hUopen.preimage Θ.continuous
  have hVsubSlab : V ⊆ rampSlab unitCylH (Icc (-R) R) := by
    intro z ⟨x, hx, hzx⟩
    rw [← hzx]
    refine ⟨?_, (graphChart_symm_mem_tube_iff hc1.continuous hPos x).mpr hx.2⟩
    have h2 : (Θ.symm x) 2 = x 2 := by simp [Θ, graphChart]
    rw [h2]
    exact ⟨hx.1.1.le, hx.1.2.le⟩
  have hVLp1 : MemLp (L.linVel y) 2 (volume.restrict V) :=
    (L.vel_locallyH1 y (-R) R).1.mono_measure (Measure.restrict_mono hVsubSlab le_rfl)
  have hVLp2 : MemLp A_ref 2 (volume.restrict V) :=
    (L.vel_locallyH1 y (-R) R).2.mono_measure (Measure.restrict_mono hVsubSlab le_rfl)
  have hChart := weakDerivative_chart Θ.symm (graphChart_symm_contDiff one_pos hc1 hPos)
    (graphChart_contDiff one_pos hc1 hPos) hVopen hWeakV hVLp1 hVLp2
  rw [hUPre] at hChart
  have hChartCon : WeakDerivative volume U (fun x => L.linVel y (Θ.symm x)) A_lin := by
    refine weakDerivative_congr hChart (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with x _
    dsimp only [AppA.Lemma02C1ChartWeak.chartDerivative, A_lin, A_ref]
    have hF : fderiv ℝ Θ.symm x = inverseDifferential 1 h (Θ.symm x) := by
      simpa [Θ] using fderiv_graphChart_symm_image one_pos hc1 hPos (Θ.symm x)
    rw [hF]
  have hStretchWeak : WeakDerivative volume U (stretchingVelocity e)
      (fun _ => stretchingGradient e) := by
    have hFd : (fun _ : Cartesian => stretchingGradient e) = fderiv ℝ (stretchingVelocity e) := by
      funext x
      exact (stretchingGradient e).hasFDerivAt.fderiv.symm
    rw [hFd]
    exact weakDerivative_fderiv (stretchingGradient e).contDiff
  have hUsubSlab : U ⊆ rampSlab h (Icc (-R) R) := fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
  have hLocally := hLocallyH1 (-R) R
  have hMem := memLp_preimage_rampSlab L y hc1 hPos hRad hSlope (-R) R
  have hStretchVelU : MemLp (stretchingVelocity e) 2 (volume.restrict U) := by
    have hSub : stretchingVelocity e = u - (fun x => L.linVel y (Θ.symm x)) := by
      funext x
      exact eq_sub_of_add_eq (hu_eq x).symm
    rw [hSub]
    exact (hLocally.1.sub hMem.1).mono_measure (Measure.restrict_mono hUsubSlab le_rfl)
  have hStretchGradU : MemLp (fun _ : Cartesian => stretchingGradient e) 2 (volume.restrict U) := by
    have hSub : (fun _ : Cartesian => stretchingGradient e) = A - A_lin := by
      funext x
      dsimp only [Pi.sub_apply, A, A_lin, A_ref]
      exact (add_sub_cancel_right _ _).symm
    rw [hSub]
    exact (hLocally.2.sub hMem.2).mono_measure (Measure.restrict_mono hUsubSlab le_rfl)
  have hVelU : MemLp (fun x => L.linVel y (Θ.symm x)) 2 (volume.restrict U) :=
    hMem.1.mono_measure (Measure.restrict_mono hUsubSlab le_rfl)
  have hGradU : MemLp A_lin 2 (volume.restrict U) :=
    hMem.2.mono_measure (Measure.restrict_mono hUsubSlab le_rfl)
  have hSumWeak := weakDerivative_add hStretchWeak hChartCon hStretchVelU hVelU hStretchGradU hGradU
  have hId : WeakDerivative volume U u A :=
    weakDerivative_congr hSumWeak (ae_of_all _ fun x => (hu_eq x).symm) (ae_of_all _ fun _ => rfl)
  have hRes := hId e₀ φ hφ hφc hφU
  have hEq1 : (∫ x in graphTube h, fderiv ℝ φ x e₀ • u x) =
      ∫ x in U, fderiv ℝ φ x e₀ • u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxNot : x ∉ tsupport φ := fun hMem => hx (hφSupp hMem)
      rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxNot : x ∉ tsupport φ := fun hMem => hx (hφU hMem)
      rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])).symm
  have hEq2 : (∫ x in graphTube h, φ x • A x e₀) =
      ∫ x in U, φ x • A x e₀ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxNot : x ∉ tsupport φ := fun hMem => hx (hφSupp hMem)
      rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxNot : x ∉ tsupport φ := fun hMem => hx (hφU hMem)
      rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])).symm
  rw [hEq1, hEq2]
  exact hRes

private lemma realized_strainL2 {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (e : ℝ)
    {h : ℝ → ℝ} (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1) :
    let Θ := graphChart one_pos hc1.continuous hPos
    let A : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
      stretchingGradient e + ((L.linGrad y).toCartesian (Θ.symm x)).comp
        (inverseDifferential 1 h (Θ.symm x))
    MemLp (fun x => strain (A x - stretchingGradient e)) 2
      (volume.restrict (graphTube h)) := by
  intro Θ A
  let A_ref := (L.linGrad y).toCartesian
  let A_lin : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
    (A_ref (Θ.symm x)).comp (inverseDifferential 1 h (Θ.symm x))
  have hSub : (fun x => strain (A x - stretchingGradient e)) = fun x => strain (A_lin x) := by
    funext x
    dsimp only [A, A_lin, A_ref]
    rw [add_sub_cancel_left]
  rw [hSub]
  let S₁ : Set Cartesian := rampSlab h (Icc (-(M + 2)) (M + 2))
  let S₂ : Set Cartesian := graphTube h \ S₁
  have hS₁Meas : MeasurableSet S₁ :=
    measurableSet_rampSlab hc1.continuous.measurable measurableSet_Icc
  have hTubeMeas : MeasurableSet (graphTube h) := (isOpen_graphTube hc1.continuous).measurableSet
  have hS₂Meas : MeasurableSet S₂ := hTubeMeas.diff hS₁Meas
  have hMem1 : MemLp (fun x => strain (A_lin x)) 2 (volume.restrict S₁) := by
    have hA1 := (memLp_preimage_rampSlab L y hc1 hPos hRad hSlope (-(M + 2)) (M + 2)).2
    exact strainCLM.comp_memLp' hA1
  have hMemRef : MemLp (fun x => strain (A_ref (Θ.symm x))) 2 (volume.restrict (graphTube h)) := by
    have hPre : Θ.symm ⁻¹' graphTube unitCylH = graphTube h := by
      ext x; exact graphChart_symm_mem_tube_iff hc1.continuous hPos x
    have hJac : ∀ z ∈ graphTube unitCylH, AppA.Lemma01Piola.jacobian Θ z ≤ (11 / 10 : ℝ) ^ 2 :=
      fun z _ => by
        rw [graphChart_jacobian one_pos hc1 hPos z, div_one]
        exact pow_le_pow_left₀ (by linarith [(hRad (z 2)).1]) (hRad (z 2)).2 2
    have hMem := (memLp_comp_chart Θ.symm (graphChart_contDiff one_pos hc1 hPos)
      (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet hJac (L.grad_strainL2 y)).1
    rwa [hPre] at hMem
  have hMem2 : MemLp (fun x => strain (A_lin x)) 2 (volume.restrict S₂) := by
    refine (hMemRef.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).ae_eq ?_
    filter_upwards [ae_restrict_mem hS₂Meas] with x hx
    have hxNotIcc : x 2 ∉ Icc (-(M + 2)) (M + 2) := fun hxI => hx.2 ⟨hxI, hx.1⟩
    have hxGt : M + 1 < |x 2| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxNotIcc
      rcases hxNotIcc with hLt | hGt
      · exact (by linarith : M + 1 < -x 2).trans_le (neg_le_abs (x 2))
      · exact (by linarith : M + 1 < x 2).trans_le (le_abs_self (x 2))
    have hz2 : (Θ.symm x) 2 = x 2 := by simp [Θ, graphChart]
    have hh1 : h ((Θ.symm x) 2) = 1 := by
      rw [hz2]
      exact hFlat (x 2) fun hMem => by linarith [abs_le.mpr hMem]
    have hd0 : deriv h ((Θ.symm x) 2) = 0 := by
      rw [hz2]
      have hEv : h =ᶠ[𝓝 (x 2)] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hxGt] with t ht
        exact hFlat t fun hI => by linarith [abs_le.mpr hI]
      rw [hEv.deriv_eq, deriv_const]
    have hInvId : inverseDifferential 1 h (Θ.symm x) = ContinuousLinearMap.id ℝ Cartesian := by
      ext v i
      fin_cases i
      · simp [inverseDifferential, hh1, hd0]
      · simp [inverseDifferential, hh1, hd0]
      · simp [inverseDifferential]
    simp [A_lin, hInvId, ContinuousLinearMap.comp_id]
  have hUnion : graphTube h = S₁ ∪ S₂ := by
    ext x
    by_cases hx : x ∈ S₁
    · exact ⟨fun _ => Or.inl hx, fun _ => hx.2⟩
    · exact ⟨fun hxG => Or.inr ⟨hxG, hx⟩, fun hOr => hOr.elim (fun h1 => h1.2) (fun h2 => h2.1)⟩
  have hDisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hNormInd1 : MemLp (S₁.indicator (fun x => ‖strain (A_lin x)‖)) 2 volume :=
    (memLp_indicator_iff_restrict hS₁Meas).mpr hMem1.norm
  have hNormInd2 : MemLp (S₂.indicator (fun x => ‖strain (A_lin x)‖)) 2 volume :=
    (memLp_indicator_iff_restrict hS₂Meas).mpr hMem2.norm
  have hNormUnion : S₁.indicator (fun x => ‖strain (A_lin x)‖) +
        S₂.indicator (fun x => ‖strain (A_lin x)‖) =
      (graphTube h).indicator (fun x => ‖strain (A_lin x)‖) := by
    rw [hUnion]
    exact (Set.indicator_union_of_disjoint hDisj (fun x => ‖strain (A_lin x)‖)).symm
  have hNormTube : MemLp (fun x => ‖strain (A_lin x)‖) 2 (volume.restrict (graphTube h)) :=
    (memLp_indicator_iff_restrict hTubeMeas).mp
      ((hNormInd1.add hNormInd2).ae_eq (ae_of_all _ fun x => congrFun hNormUnion x))
  have hAESM : AEStronglyMeasurable (fun x => strain (A_lin x)) (volume.restrict (graphTube h)) := by
    rw [hUnion, aestronglyMeasurable_union_iff]
    exact ⟨hMem1.1, hMem2.1⟩
  exact hNormTube.of_le hAESM (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])

private lemma rotateCartesian_add (φ : ℝ) (x y : Cartesian) :
    rotateCartesian φ (x + y) = rotateCartesian φ x + rotateCartesian φ y := by
  ext i; fin_cases i <;> simp [rotateCartesian] <;> ring

private lemma realized_centralMean {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (e : ℝ)
    {h : ℝ → ℝ} (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (u : Cartesian → Cartesian)
    (hu_eq : ∀ x, u x = stretchingVelocity e x +
      L.linVel y ((graphChart one_pos hc1.continuous hPos).symm x)) :
    ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = 0 ∧ ∀ᵐ z, sectionMean h u z = m z := by
  let Θ := graphChart one_pos hc1.continuous hPos
  let m : ℝ → ℝ := fun z => e * z + sectionAxialMean unitCylH (L.linVel y) z
  have hmEq : ∀ z, sectionAxialMean unitCylH (L.linVel y) z =
      (L.linVel y (meridianPoint 1 z)) 2 - (L.linAxialWallDefect y).onReal z := fun z => by
    linarith [L.axialWallDefect_onReal y z]
  have hmCont : Continuous m := by
    have hVelZ : Continuous (fun z => (L.linVel y (meridianPoint 1 z)) 2) := by
      have hMer : Continuous (fun z : ℝ => meridianPoint 1 z) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi
        intro i; fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
      exact continuousOn_univ.mp
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn
          ((L.vel_continuousOn y).comp hMer.continuousOn fun z _ =>
            meridianPoint_mem_cylinderClosure_local zero_le_one le_rfl))
    have hDefZ : Continuous (L.linAxialWallDefect y).onReal :=
      (L.linAxialWallDefect y).contDiff.continuous
    have hSecCont : Continuous (sectionAxialMean unitCylH (L.linVel y)) := by
      have hEqFun : sectionAxialMean unitCylH (L.linVel y) =
          fun z => (L.linVel y (meridianPoint 1 z)) 2 -
            (L.linAxialWallDefect y).onReal z := funext hmEq
      rw [hEqFun]
      exact hVelZ.sub hDefZ
    exact (continuous_const.mul continuous_id).add hSecCont
  have hm0 : m 0 = 0 := by
    simp [m, L.vel_sectionAxialMean_zero y]
  have hAxisOn : CartesianAxisymmetricOn (rampSlab h univ) u := fun x hx φ => by
    have hxClos : Θ.symm x ∈ cylinderClosure :=
      (graphChart_symm_mem_cylinderClosure_iff hc1.continuous hPos x).mpr (subset_closure hx.2)
    have hRotSymm : Θ.symm (rotateCartesian φ x) = rotateCartesian φ (Θ.symm x) := by
      ext i
      fin_cases i <;> simp [Θ, graphChart, rotateCartesian] <;> ring
    rw [hu_eq, hu_eq, rotation_stretchingVelocity, hRotSymm,
      L.vel_rotation y φ (Θ.symm x) hxClos, rotateCartesian_add]
  have hmAE : ∀ᵐ z, sectionMean h u z = m z := Filter.Eventually.of_forall fun z => by
    have hDisc := sectionAxialMean_eq_disc (mem_univ z) (hPos z) hAxisOn
    dsimp only [sectionMean]
    rw [← hDisc]
    dsimp only [sectionAxialMean, m]
    have hArg : (fun r => u (meridianPoint r z) 2) =
        fun r => (stretchingVelocity e (meridianPoint r z) +
          L.linVel y (meridianPoint ((h z)⁻¹ * r) z)) 2 := by
      ext r
      rw [hu_eq]
      have hSymmMer : Θ.symm (meridianPoint r z) = meridianPoint ((h z)⁻¹ * r) z := by
        ext i; fin_cases i <;> simp [Θ, graphChart, meridianPoint]
      rw [hSymmMer]
    rw [hArg]
    exact radialMean_stretching_add hPos e z (L.vel_continuousOn y)
  exact ⟨m, hmCont, hm0, hmAE⟩

private lemma realized_force_of_capillary {M : ℝ} (hM : 1 ≤ M) (T : ℝ)
    {h : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h) (hc1 : ContDiff ℝ 1 h)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40)
    (hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {p : Cartesian → ℝ} (hCap : IsCapillarySolution 1 T h u A p) :
    ∀ᵐ z, (∫ y in Metric.ball (0 : Transverse) (h z),
        stressColumn p A (sectionPoint y z) 2) +
      2 * Real.pi * (h z / normalFactor h z) = Real.pi * T := by
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨u₀, A₀, p₀, hFixed₀, hUniq, _⟩ :=
    hC3 (M + 1) T h (by linarith) hc2 hRad hSlope hCurv hFlat
  obtain ⟨_, hAEq, hpEq⟩ := hUniq u A p hCap
  let μ := (volume : Measure Transverse).prod (volume : Measure ℝ)
  let cs := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  have hMP := (measurePreserving_cartesianSplit (Fin.last 2)).symm cs
  have hPairAE : (fun x => (A x, p x)) =ᵐ[volume.restrict (graphTube h)] fun x => (A₀ x, p₀ x) :=
    hAEq.prodMk hpEq
  have hTubeAe : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ graphTube h →
      (A x, p x) = (A₀ x, p₀ x) :=
    (ae_restrict_iff' (isOpen_graphTube hc1.continuous).measurableSet).1 hPairAE
  have hOnProd : ∀ᵐ q ∂μ, sectionPoint q.1 q.2 ∈ graphTube h →
      (A (sectionPoint q.1 q.2), p (sectionPoint q.1 q.2)) =
        (A₀ (sectionPoint q.1 q.2), p₀ (sectionPoint q.1 q.2)) := by
    have hComp := hMP.quasiMeasurePreserving.ae hTubeAe
    have hCs : ∀ q : Transverse × ℝ, cs.symm q = sectionPoint q.1 q.2 := cartesianSplit_last_symm_local
    simpa only [hCs] using hComp
  have hSwap : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure Transverse)),
      sectionPoint q.2 q.1 ∈ graphTube h →
      (A (sectionPoint q.2 q.1), p (sectionPoint q.2 q.1)) =
        (A₀ (sectionPoint q.2 q.1), p₀ (sectionPoint q.2 q.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hOnProd
  have hSliceAE : ∀ᵐ z ∂(volume : Measure ℝ),
      ∀ᵐ r ∂(volume.restrict (Metric.ball (0 : Transverse) (h z))),
        (A (sectionPoint r z), p (sectionPoint r z)) =
          (A₀ (sectionPoint r z), p₀ (sectionPoint r z)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with z hz
    refine (ae_restrict_iff' measurableSet_ball).2 (hz.mono fun r hr hrBall => hr ?_)
    change ‖(WithLp.toLp 2 ![sectionPoint r z 0, sectionPoint r z 1] : Transverse)‖ < h ((sectionPoint r z) 2)
    have hT : (WithLp.toLp 2 ![sectionPoint r z 0, sectionPoint r z 1] : Transverse) = r := by
      ext i; fin_cases i <;> rfl
    have hz2 : (sectionPoint r z) 2 = z := rfl
    rw [hT, hz2]
    simpa [Metric.mem_ball, dist_zero_right] using hrBall
  filter_upwards [hSliceAE, hFixed₀.force] with z hz hFz
  have hIntEq : (∫ r in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint r z) 2) =
      ∫ r in Metric.ball (0 : Transverse) (h z), stressColumn p₀ A₀ (sectionPoint r z) 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hz] with r hr
    rcases Prod.mk.inj hr with ⟨hrA, hrp⟩
    simp [stressColumn, hrA, hrp]
  rw [hIntEq]
  exact hFz

private lemma realized_fixedForce_of_data {σ M : ℝ} (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (T : ℝ)
    {h : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h) (hc1 : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40)
    (hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1)
    (hSolDiv : ∀ x ∈ graphTube unitCylH,
      divergenceOf (((L.linGrad y).toCartesian x).comp
        (inverseDifferential 1 h x)) = 0)
    (hSolStress : ∀ x ∈ cylinderClosure,
      stress 1 ((L.linPress y).toCartesian x) ((L.linGrad y).toCartesian x) +
          (y.1 : CylinderSupportedHolder σ M (Cartesian →L[ℝ] Cartesian)).val.toCartesian x =
        stressOfWeakGradient 1 h (L.linGrad y).toCartesian (L.linPress y).toCartesian x)
    (hSolWall : ∀ θ z : ℝ,
      cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH θ z) =
        wallLoad 1 (backgroundStrain 1 T) h θ z)
    (u : Cartesian → Cartesian)
    (hu_eq : ∀ x, u x = stretchingVelocity (backgroundStrain 1 T) x +
      L.linVel y ((graphChart one_pos hc1.continuous hPos).symm x)) :
    let Θ := graphChart one_pos hc1.continuous hPos
    let e := backgroundStrain 1 T
    let A : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
      stretchingGradient e + ((L.linGrad y).toCartesian (Θ.symm x)).comp
        (inverseDifferential 1 h (Θ.symm x))
    let p : Cartesian → ℝ := fun x => stretchingPressure 1 e + (L.linPress y).toCartesian (Θ.symm x)
    IsFixedForceSolution 1 T h u A p ∧ ContinuousOn u (closure (graphTube h)) := by
  intro Θ e A p
  let A_ref := (L.linGrad y).toCartesian
  let q_ref := (L.linPress y).toCartesian
  let A_lin : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
    (A_ref (Θ.symm x)).comp (inverseDifferential 1 h (Θ.symm x))
  let p_lin : Cartesian → ℝ := fun x => q_ref (Θ.symm x)
  have hU_cont : ContinuousOn u (closure (graphTube h)) := by
    have huFun : u = fun x => stretchingVelocity e x + L.linVel y (Θ.symm x) := funext hu_eq
    rw [huFun]
    refine (Continuous.continuousOn (stretchingGradient e).continuous).add ?_
    refine (L.vel_continuousOn y).comp Θ.symm.continuous.continuousOn ?_
    intro x hx
    exact (graphChart_symm_mem_cylinderClosure_iff hc1.continuous hPos x).mpr hx
  have hStraight : ∃ N : ℝ, ∀ z, N ≤ |z| → h z = 1 := ⟨M + 2, fun z hz =>
    hFlat z fun hMem => by
      have hAbs : |z| ≤ M + 1 := abs_le.mpr hMem
      linarith⟩
  have hLocallyH1 := fun a b => realized_locallyH1 L y e hc1 hPos hRad hSlope u hu_eq A (fun _ => rfl) a b
  have hWeakGrad : WeakDerivative volume (graphTube h) u A :=
    realized_weakGradient L y e hc1 hPos hRad hSlope u hu_eq
  have hPressureL2 : MemLp (fun x => p x - stretchingPressure 1 e) 2 (volume.restrict (graphTube h)) := by
    have hSub : (fun x => p x - stretchingPressure 1 e) = q_ref ∘ Θ.symm := by
      funext x
      dsimp only [p, q_ref, Function.comp_apply]
      exact add_sub_cancel_left _ _
    rw [hSub]
    have hPre : Θ.symm ⁻¹' graphTube unitCylH = graphTube h := by
      ext x; exact graphChart_symm_mem_tube_iff hc1.continuous hPos x
    have hJac : ∀ z ∈ graphTube unitCylH, AppA.Lemma01Piola.jacobian Θ z ≤ (11 / 10 : ℝ) ^ 2 :=
      fun z _ => by
        rw [graphChart_jacobian one_pos hc1 hPos z, div_one]
        exact pow_le_pow_left₀ (by linarith [(hRad (z 2)).1]) (hRad (z 2)).2 2
    have hMem := (memLp_comp_chart Θ.symm (graphChart_contDiff one_pos hc1 hPos)
      (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet hJac (L.press_L2 y)).1
    rwa [hPre] at hMem
  have hStrainL2 : MemLp (fun x => strain (A x - stretchingGradient e)) 2
      (volume.restrict (graphTube h)) :=
    realized_strainL2 L y e hc1 hPos hRad hSlope hFlat
  have hDivFree : ∀ᵐ x ∂volume.restrict (graphTube h), divergenceOf (A x) = 0 := by
    filter_upwards [ae_restrict_mem (isOpen_graphTube hc1.continuous).measurableSet] with x hx
    have hAAdd : A x = stretchingGradient e + A_lin x := rfl
    have hDivLin : divergenceOf (A_lin x) = 0 :=
      hSolDiv (Θ.symm x) ((graphChart_symm_mem_tube_iff hc1.continuous hPos x).mpr hx)
    have hDivAdd : divergenceOf (stretchingGradient e + A_lin x) =
        divergenceOf (stretchingGradient e) + divergenceOf (A_lin x) := by
      unfold divergenceOf
      simp [Finset.sum_add_distrib]
    rw [hAAdd, hDivAdd, divergenceOf_stretchingGradient, hDivLin, add_zero]
  have hAxis : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h),
      u (rotateCartesian φ x) = rotateCartesian φ (u x) := fun φ => by
    filter_upwards [ae_restrict_mem (isOpen_graphTube hc1.continuous).measurableSet] with x hx
    have hxClos : Θ.symm x ∈ cylinderClosure :=
      (graphChart_symm_mem_cylinderClosure_iff hc1.continuous hPos x).mpr (subset_closure hx)
    have hRotSymm : Θ.symm (rotateCartesian φ x) = rotateCartesian φ (Θ.symm x) := by
      ext i
      fin_cases i <;> simp [Θ, graphChart, rotateCartesian] <;> ring
    rw [hu_eq, hu_eq, rotation_stretchingVelocity, hRotSymm, L.vel_rotation y φ (Θ.symm x) hxClos,
      rotateCartesian_add]
  have hSwirl : ∀ᵐ x ∂volume.restrict (graphTube h), -x 1 * u x 0 + x 0 * u x 1 = 0 := by
    filter_upwards [ae_restrict_mem (isOpen_graphTube hc1.continuous).measurableSet] with x hx
    have hxClos : Θ.symm x ∈ cylinderClosure :=
      (graphChart_symm_mem_cylinderClosure_iff hc1.continuous hPos x).mpr (subset_closure hx)
    have hSwLin := L.vel_swirlFree y (Θ.symm x) hxClos
    have hS0 : (Θ.symm x) 0 = (h (x 2))⁻¹ * x 0 := by simp [Θ, graphChart]
    have hS1 : (Θ.symm x) 1 = (h (x 2))⁻¹ * x 1 := by simp [Θ, graphChart]
    rw [hS0, hS1] at hSwLin
    have hSwD : -x 1 * L.linVel y (Θ.symm x) 0 + x 0 * L.linVel y (Θ.symm x) 1 = 0 := by
      have hMul := congrArg (fun t => h (x 2) * t) hSwLin
      have hp : h (x 2) ≠ 0 := (hPos (x 2)).ne'
      simp only [mul_zero] at hMul
      calc
        -x 1 * L.linVel y (Θ.symm x) 0 + x 0 * L.linVel y (Θ.symm x) 1
            = h (x 2) * (-((h (x 2))⁻¹ * x 1) * L.linVel y (Θ.symm x) 0 +
                ((h (x 2))⁻¹ * x 0) * L.linVel y (Θ.symm x) 1) := by
              field_simp [hp]
        _ = 0 := hMul
    rw [hu_eq]
    simp only [PiLp.add_apply]
    linarith [swirl_stretchingVelocity e x, hSwD]
  have hWeakTraction : ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
      (∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
        -capillaryWallPairing h φ :=
    realized_weakTraction L y e hc2 hc1 hPos hRad hSlope hSolStress hSolWall (by
      have hpSub : (fun x => (L.linPress y).toCartesian ((graphChart one_pos hc1.continuous hPos).symm x)) =
          fun x => p x - stretchingPressure 1 e := by
        funext x
        dsimp only [p, Θ]
        exact (add_sub_cancel_left _ _).symm
      rw [hpSub]
      exact hPressureL2)
  have hCentralMean : ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = 0 ∧ ∀ᵐ z, sectionMean h u z = m z :=
    realized_centralMean L y e hc1 hPos u hu_eq
  have hCap : IsCapillarySolution 1 T h u A p :=
    { straight := hStraight
      weakGradient := hWeakGrad
      locallyH1 := hLocallyH1
      strainL2 := hStrainL2
      pressureL2 := hPressureL2
      divergenceFree := hDivFree
      axisymmetric := hAxis
      swirlFree := hSwirl
      weakTraction := hWeakTraction
      centralMean := hCentralMean }
  exact ⟨{ toIsCapillarySolution := hCap
           force := realized_force_of_capillary hM T hc2 hc1 hRad hSlope hCurv hFlat hCap },
    hU_cont⟩

private lemma realized_velocity_eq {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) (T : ℝ)
    {w : WindowPerturbation σ M} (hc1 : ContDiff ℝ 1 (windowGraph 1 w))
    (hPos : ∀ z, 0 < windowGraph 1 w z)
    (u d : Cartesian → Cartesian)
    (hu_def : u = fun x => stretchingVelocity (backgroundStrain 1 T) x + d x)
    (hd_eq : ∀ x, d x = L.linVel y ((graphChart one_pos hc1.continuous hPos).symm x))
    (v_onReal : ℝ → ℝ)
    (hv_eq : ∀ z : ℝ, v_onReal z =
      (L.linVel y (meridianPoint 1 z)) 0 -
        deriv w.onReal z * ((L.linVel y (meridianPoint 1 z)) 2 -
          sectionAxialMean unitCylH (L.linVel y) z) -
        (backgroundStrain 1 T / 2) * windowGraph 1 w z) :
    v_onReal = graphVelocityAtFixedForce 1 T w d := by
  let h := windowGraph 1 w
  let Θ := graphChart one_pos hc1.continuous hPos
  let e := backgroundStrain 1 T
  have hu_eq : u = fun x => stretchingVelocity e x + L.linVel y (Θ.symm x) := by
    funext x
    rw [hu_def]
    exact congrArg (stretchingVelocity e x + ·) (hd_eq x)
  ext z
  rw [hv_eq z]
  have heEq : (T - 1) / (3 * (1 : ℝ) ^ 2) = e := rfl
  have hRhs : graphVelocityAtFixedForce 1 T w d z =
      (u (meridianPoint (h z) z)) 0 -
        deriv h z * ((u (meridianPoint (h z) z)) 2 - sectionAxialMean h u z) := by
    dsimp only [graphVelocityAtFixedForce, reducedGraphVelocity]
    rw [heEq]
    dsimp only [h]
    have hStretchEq : ∀ x, stretchGradient e x = stretchingVelocity e x := fun x => by
      ext i
      fin_cases i <;>
        (simp [stretchGradient, axialProjection_apply, axialVector,
          stretchingVelocity, stretchingGradient_apply, stretchingRate]; try ring)
    have hu_str : (fun x => (stretchGradient e) x + d x) = u := by
      funext x
      rw [hStretchEq, hu_def]
    have hu_pt : ∀ x, (stretchGradient e) x + d x = u x := fun x => congrFun hu_str x
    rw [hu_str, hu_pt]
  have hDerivEq : deriv h z = deriv w.onReal z :=
    ((w.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hSymmWall : Θ.symm (meridianPoint (h z) z) = meridianPoint 1 z := by
    ext i
    fin_cases i <;> simp [Θ, graphChart, meridianPoint, h]
    exact inv_mul_cancel₀ (hPos z).ne'
  have huWall0 : u (meridianPoint (h z) z) 0 =
      -(e / 2) * h z + (L.linVel y (meridianPoint 1 z)) 0 := by
    rw [hu_eq, PiLp.add_apply, hSymmWall, stretchingVelocity, stretchingGradient_apply]
    simp [stretchingRate, meridianPoint]
  have huWall2 : u (meridianPoint (h z) z) 2 =
      e * z + (L.linVel y (meridianPoint 1 z)) 2 := by
    rw [hu_eq, PiLp.add_apply, hSymmWall, stretchingVelocity, stretchingGradient_apply]
    simp [stretchingRate, meridianPoint]
  have hSecMean : sectionAxialMean h u z =
      e * z + sectionAxialMean unitCylH (L.linVel y) z := by
    dsimp only [sectionAxialMean]
    have hArg : (fun r => u (meridianPoint r z) 2) =
        fun r => (stretchingVelocity e (meridianPoint r z) +
          L.linVel y (meridianPoint ((h z)⁻¹ * r) z)) 2 := by
      ext r
      rw [hu_eq]
      dsimp only
      have hSymmMer : Θ.symm (meridianPoint r z) = meridianPoint ((h z)⁻¹ * r) z := by
        ext i
        fin_cases i <;> simp [Θ, graphChart, meridianPoint, h]
      rw [hSymmMer]
    rw [hArg]
    exact radialMean_stretching_add hPos e z (L.vel_continuousOn y)
  rw [hRhs, huWall0, huWall2, hSecMean, hDerivEq]
  ring

/-- The disturbance realized by `solOp` produces a regular fixed-force capillary
solution on `graphTube (windowGraph 1 w)`, whose `reducedGraphVelocity` matches
`(unitVelocityOp hσ₀ hσ₁ hM L T w).onReal`. -/
theorem unitDisturbance_realizes_fixedForce {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 1 ≤ M) (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : WindowPerturbation σ M}
    (hwBall : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (hwSmall : ‖w‖ ≤ 1 / 56) :
    let h := windowGraph 1 w
    let u := fun x => stretchingVelocity (backgroundStrain 1 T) x +
      unitDisturbance hσ₀ hσ₁ (by linarith) L T w x
    ∃ (A : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ),
      IsFixedForceSolution 1 T h u A p ∧
      ContinuousOn u (closure (graphTube h)) ∧
      (unitVelocityOp hσ₀ hσ₁ (by linarith) L T w).onReal =
        graphVelocityAtFixedForce 1 T w (unitDisturbance hσ₀ hσ₁ (by linarith) L T w) := by
  intro h u
  obtain ⟨hc2, hRad, hSlope, hCurv, hFlat⟩ := windowGraph_bounds_of_norm_le hwSmall
  have hc1 : ContDiff ℝ 1 h := hc2.of_le (by norm_num)
  have hPos : ∀ z, 0 < h z := fun z => by linarith [(hRad z).1]
  have hCond : Continuous h ∧ ∀ z, 0 < h z := ⟨hc1.continuous, hPos⟩
  let Θ := graphChart one_pos hc1.continuous hPos
  let e := backgroundStrain 1 T
  let y := solOp hσ₀ hσ₁ (by linarith) L e w
  let d : Cartesian → Cartesian := unitDisturbance hσ₀ hσ₁ (by linarith) L T w
  have hd_eq : ∀ x, d x = L.linVel y.toProd (Θ.symm x) := fun x => by
    dsimp only [d, unitDisturbance]
    split_ifs with hC
    · rfl
    · exact absurd hCond hC
  have hu_pt : ∀ x, u x = stretchingVelocity e x + L.linVel y.toProd (Θ.symm x) := fun x =>
    congrArg (stretchingVelocity e x + ·) (hd_eq x)
  obtain ⟨hSolDiv, hSolStress, hSolWall, hSolVel⟩ := solOp_realization_data hσ₀ hσ₁ hM L T hwBall
  obtain ⟨hFixed, hU_cont⟩ := realized_fixedForce_of_data hM L y.toProd T hc2 hc1 hPos hRad hSlope
    hCurv hFlat hSolDiv hSolStress hSolWall u hu_pt
  exact ⟨_, _, hFixed, hU_cont,
    realized_velocity_eq L y.toProd T hc1 hPos u d rfl hd_eq
      (unitVelocityOp hσ₀ hσ₁ (by linarith) L T w).onReal hSolVel⟩

/-- Regular fixed-force realization packaged in terms of `IsRegularFixedForceSolution`
and `reducedGraphVelocity`. -/
theorem unitVelocityOp_realizes_fixedForce {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 1 ≤ M) (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : WindowPerturbation σ M}
    (hwBall : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (hwSmall : ‖w‖ ≤ 1 / 56) :
    let h := windowGraph 1 w
    let u := fun x => stretchingVelocity (backgroundStrain 1 T) x +
      unitDisturbance hσ₀ hσ₁ (by linarith) L T w x
    ∃ (p : Cartesian → ℝ),
      IsRegularFixedForceSolution 1 T h u p ∧
      (unitVelocityOp hσ₀ hσ₁ (by linarith) L T w).onReal = reducedGraphVelocity h u := by
  dsimp only
  obtain ⟨A, p, hFixed, hCont, hVel⟩ :=
    unitDisturbance_realizes_fixedForce hσ₀ hσ₁ hM L T hwBall hwSmall
  refine ⟨p, ⟨A, hFixed, hCont⟩, ?_⟩
  rw [hVel, graphVelocityAtFixedForce]
  exact congrArg (reducedGraphVelocity (windowGraph 1 w)) (funext fun x =>
    congrArg (· + unitDisturbance hσ₀ hσ₁ (by linarith) L T w x)
      (stretchingVelocity_eq_stretchGradient (backgroundStrain 1 T) x).symm)

end

end DropFormation.Manuscript.AppC.Prop01Realization
