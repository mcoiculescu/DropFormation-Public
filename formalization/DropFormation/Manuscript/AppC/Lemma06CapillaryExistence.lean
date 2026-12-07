import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppB.Lemma01ProfileHolder
import DropFormation.Manuscript.AppB.Lemma01SideTractionChart
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01StressAction
import DropFormation.Manuscript.AppB.Lemma01TensorPairing
import DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma02KornScale
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import DropFormation.Manuscript.AppC.Lemma03InvariantPressure
import DropFormation.Manuscript.AppC.Lemma03Statement
import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma06CutoffJets
import DropFormation.Manuscript.AppC.Lemma06DecayRegularity
import DropFormation.Manuscript.AppC.Lemma06DilationTraction
import DropFormation.Manuscript.AppC.WindowSetting
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Regularity, existence, and energy bound for the localized capillary solution

Combines Lemma C.3 (`AppC.Lemma03Statement.statement`) with the `s = 1`
case of Lemma B.1 (`AppB.Lemma01Statement.statement`) on overlapping axial
slabs, followed by radius dilation from `1` to `R = b 0`, to produce a
continuous-up-to-the-wall `IsRegularFixedForceSolution` realizing
`WindowSetting.fixedForceVelocity` together with its `L²` strain bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace DropFormation.Manuscript.AppC.Lemma06CapillaryExistence

open AppA.Lemma01Dilation AppA.Lemma03AffineTransport AppA.Lemma03EndExtension
open AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1 AppA.Lemma05Statement
open AppB.Lemma01MeanSubtraction AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage
open AppB.Lemma01Statement AppB.Lemma01StressAction AppB.Lemma01TensorAverage
open AppB.Lemma01TensorPairing AppB.Lemma01WeakDerivativeAction AppB.Lemma01WeakSymmetry
open AppB.ScreenedPressureSlab
open Lemma02Dilation Lemma02RadiusSlab Lemma02RampCancellation Lemma02Stress
open Lemma02DecayFromSlabs (stressColumn)
open S08.ParameterDilation (strain_smul)
open Lemma03InvariantPressure Lemma06Cutoff Lemma06CutoffJets Lemma06DecayRegularity
open Prop01GraphBoundary Prop01GraphChange S02.Prop01Balance WindowSetting

noncomputable section

private theorem setIntegral_eq_subset_of_compl_eq_zero_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S Ω : Set Cartesian} (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hSΩ : S ⊆ Ω) {f : Cartesian → E} (hZero : ∀ x ∈ Ω, x ∉ S → f x = 0) :
    (∫ x in Ω, f x) = ∫ x in S, f x := by
  rw [← integral_indicator hΩ, ← integral_indicator hS]
  congr 1
  ext x
  by_cases hxS : x ∈ S
  · simp [hxS, hSΩ hxS]
  · by_cases hxΩ : x ∈ Ω
    · simp [hxS, hxΩ, hZero x hxΩ hxS]
    · simp [hxS, hxΩ]

private theorem angleHaar_integral_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Real.Angle → E) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle)) =
      (2 * Real.pi) • ∫ θ : Real.Angle, f θ ∂angleHaar := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  let g : AddCircle (2 * Real.pi) → E := f
  have hPre : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) =
      ∫ b : AddCircle (2 * Real.pi), g b := by
    simpa only [zero_add] using AddCircle.integral_preimage (2 * Real.pi) 0 g
  change (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) = _
  rw [hPre, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rfl

private theorem divergenceOf_smul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    divergenceOf (c • A) = c * divergenceOf A := by
  simp [divergenceOf, Finset.mul_sum]

private theorem quasiMeasurePreserving_mul_left {c : ℝ} (hc : c ≠ 0) :
    Measure.QuasiMeasurePreserving (fun z : ℝ => c * z) volume volume := by
  refine Measure.QuasiMeasurePreserving.mk (continuous_const_mul c).measurable ?_
  have hMap : Measure.map (fun z : ℝ => c * z) volume = ENNReal.ofReal |c⁻¹| • volume := by
    ext s hs
    have hPre : (fun z : ℝ => c * z) ⁻¹' s = c⁻¹ • s := by
      ext x
      change c * x ∈ s ↔ x ∈ c⁻¹ • s
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc), smul_eq_mul, inv_inv]
    rw [Measure.map_apply (continuous_const_mul c).measurable hs, hPre,
      Measure.addHaar_smul, Module.finrank_self, pow_one, Measure.smul_apply, smul_eq_mul]
  rw [hMap]
  exact Measure.smul_absolutelyContinuous

/-! ### Local `ClosedPatchJets` and `HolderBudget` helpers for `s = 1` -/

/-- Zero function has zero `HolderData` on any open set. -/
theorem holderData_zero_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {k : ℕ} {β : ℝ} (_hβ : 0 ≤ β) :
    HolderData U (fun _ : E => (0 : F)) k β 0 := by
  let J : ClosedPatchJets U (fun _ : E => (0 : F)) k :=
    { isOpen := hU
      contDiffOn := contDiffOn_const
      jet := fun _ _ => 0
      agree := fun j _ x _ => by simp [iteratedFDerivWithin_fun_zero]
      continuous := fun _ _ => continuousOn_const }
  refine ⟨J, fun _ => 0, 0, ⟨fun _ _ => le_rfl, le_rfl, ?_, ?_⟩, by simp⟩
  · intro _ _ _ _; simp [J]
  · intro x _ y _ _
    simp only [J, sub_self, norm_zero]
    exact mul_nonneg le_rfl (Real.rpow_nonneg dist_nonneg _)

/-- Zero body force satisfies `ForceBound` with budget `0`. -/
theorem forceBound_zero_fun (Q : Set Cartesian) (β : ℝ) :
    ForceBound Q β (fun _ : Cartesian => (0 : Cartesian)) 0 0 :=
  ⟨le_rfl, aestronglyMeasurable_zero, Eventually.of_forall fun _ => by simp⟩

/-- A `ContDiff ℝ (k + 1)` 1D function has a `ClosedPatchJets` and `HolderBudget` on `Ioo (-1) 1`. -/
theorem exists_holderBudget_Ioo_of_contDiff {k : ℕ} {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) :
    ∃ (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) f k) (K : ℝ), 0 ≤ K ∧ HolderBudget J ν K := by
  let U : Set ℝ := Ioo (-1 : ℝ) 1
  have hClos : closure U = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  let J : ClosedPatchJets U f k :=
    { isOpen := isOpen_Ioo
      contDiffOn := (hf.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j f
      agree := fun j _ x hx => by
        change iteratedFDeriv ℝ j f x = iteratedFDerivWithin ℝ j f (Ioo (-1 : ℝ) 1) x
        exact (iteratedFDerivWithin_of_isOpen j isOpen_Ioo hx).symm
      continuous := fun j hj =>
        (ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k)) hf).continuousOn }
  have hBd (j : ℕ) (hj : j ≤ k + 1) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    have hCont : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
      (ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hj) hf).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hCont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
    exact (norm_norm (iteratedFDeriv ℝ j f x)).symm.trans_le ((hM x hx).trans (le_max_left M 0))
  choose M hM₀ hM using fun j : Fin (k + 2) => hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ k + 1 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ k + 1
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ k + 1) (x : ℝ) (hx : x ∈ closure U) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ M' j := by
    rw [hClos] at hx
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ x hx
  let H : ℝ := max (M' (k + 1)) (2 * M' k)
  have hH₀ : 0 ≤ H := le_max_of_le_left (hM'₀ (k + 1))
  have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) hf
  have hSlope (x : ℝ) (hx : x ∈ closure U) : ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ ≤ M' (k + 1) := by
    have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ) ℝ).symm.norm_map
        (fderiv ℝ (iteratedFDeriv ℝ k f) x)).symm
    rw [hNorm]
    exact hM' (k + 1) le_rfl x hx
  have hInc (x : ℝ) (hx : x ∈ closure U) (y : ℝ) (hy : y ∈ closure U) (_ : x ≠ y) :
      ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ ν := by
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ H * dist x y ^ ν
    by_cases hd : dist x y ≤ 1
    · have hClosConv : Convex ℝ (closure U) := by rw [hClos]; exact convex_Icc (-1) 1
      have hmv := hClosConv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hDiffK z) hSlope hy hx
      have hpow : dist x y ≤ dist x y ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      exact hmv.trans (mul_le_mul (le_max_left _ _) hpow (norm_nonneg _) hH₀)
    · have h1 : 1 ≤ dist x y ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have h2 := (norm_sub_le _ _).trans (add_le_add (hM' k (Nat.le_succ k) x hx)
        (hM' k (Nat.le_succ k) y hy))
      calc
        _ ≤ 2 * M' k := by linarith
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist x y ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  have hBound : J.HolderBound ν M' H :=
    ⟨fun j _ => hM'₀ j, hH₀, fun j hj x hx => hM' j (Nat.le_succ_of_le hj) x hx, hInc⟩
  let K : ℝ := (∑ j ∈ Finset.range (k + 1), M' j) + H
  have hK₀ : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun j _ => hM'₀ j) hH₀
  exact ⟨J, K, hK₀, M', H, hBound, le_rfl⟩

/-! ### Capillary lateral traction on `unitSlab h 1` -/

/-- Outward unit wall normal indexed by `Real.Angle`. -/
def wallNormalAngle (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![θ.cos / normalFactor h z, θ.sin / normalFactor h z, -deriv h z / normalFactor h z]

@[simp] theorem wallNormalAngle_coe (h : ℝ → ℝ) (α z : ℝ) :
    wallNormalAngle h (α : Real.Angle) z = wallNormal h α z := by
  ext i
  fin_cases i <;> simp [wallNormalAngle, wallNormal, Real.Angle.cos_coe, Real.Angle.sin_coe]

/-- Cartesian representative of the capillary traction `-κ n` on the wall `r = h(z)`. -/
def capillaryWallTraction (h : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  (-graphCurvature h (x 2) / normalFactor h (x 2)) •
    WithLp.toLp 2 ![x 0 / h (x 2), x 1 / h (x 2), -deriv h (x 2)]

/-- Polar components `(-κ / N, 0, κ h' / N)` of `capillaryWallTraction h`,
independent of the angle coordinate. -/
def polarCapillaryTraction1D (h : ℝ → ℝ) (z : ℝ) : Cartesian :=
  WithLp.toLp 2
    ![-graphCurvature h z / normalFactor h z, 0,
      graphCurvature h z * deriv h z / normalFactor h z]

theorem capillaryWallTraction_wallPoint {h : ℝ → ℝ} {z : ℝ} (hz : h z ≠ 0) (θ : Real.Angle) :
    capillaryWallTraction h (wallPoint h θ z) =
      (-graphCurvature h z) • wallNormalAngle h θ z := by
  have hN : normalFactor h z ≠ 0 := (normalFactor_pos h z).ne'
  induction θ using Real.Angle.induction_on with
  | _ α =>
    rw [wallPoint_eq, wallNormalAngle_coe, Real.Angle.cos_coe, Real.Angle.sin_coe]
    ext i
    fin_cases i <;>
      simp [capillaryWallTraction, wallNormal, hz] <;>
      ring

theorem polarTraction_capillaryWallTraction {h : ℝ → ℝ} (hh : ∀ z, h z ≠ 0) (w : Transverse) :
    polarTraction h (capillaryWallTraction h) w = polarCapillaryTraction1D h (w 1) := by
  rw [polarTraction, polarPullback, capillaryWallTraction_wallPoint (hh (w 1)),
    wallNormalAngle_coe]
  have hRot : rotation (-((w 0 : ℝ) : Real.Angle)) (wallNormal h (w 0) (w 1)) =
      WithLp.toLp 2 ![1 / normalFactor h (w 1), 0, -deriv h (w 1) / normalFactor h (w 1)] := by
    rw [← Real.Angle.coe_neg, rotation_real]
    ext i
    fin_cases i
    · change Real.cos (-(w 0)) * (Real.cos (w 0) / normalFactor h (w 1)) -
          Real.sin (-(w 0)) * (Real.sin (w 0) / normalFactor h (w 1)) = _
      rw [Real.cos_neg, Real.sin_neg]
      have hId : Real.cos (w 0) ^ 2 + Real.sin (w 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (w 0)
      calc
        Real.cos (w 0) * (Real.cos (w 0) / normalFactor h (w 1)) -
            -Real.sin (w 0) * (Real.sin (w 0) / normalFactor h (w 1)) =
          (Real.cos (w 0) ^ 2 + Real.sin (w 0) ^ 2) / normalFactor h (w 1) := by ring
        _ = 1 / normalFactor h (w 1) := by rw [hId]
    · change Real.sin (-(w 0)) * (Real.cos (w 0) / normalFactor h (w 1)) +
          Real.cos (-(w 0)) * (Real.sin (w 0) / normalFactor h (w 1)) = 0
      rw [Real.cos_neg, Real.sin_neg]
      ring
    · rfl
  rw [map_smul, hRot]
  ext i
  fin_cases i <;> simp [polarCapillaryTraction1D] <;> ring

private theorem contDiff_polarCapillaryTraction1D {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h)
    (hPos : ∀ z, 0 < h z) : ContDiff ℝ 1 (polarCapillaryTraction1D h) := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hDeriv : ContDiff ℝ 2 (deriv h) := (contDiff_succ_iff_deriv (n := 2)).mp hh |>.2.2
  have hDeriv₁ : ContDiff ℝ 1 (deriv h) := hDeriv.of_le (by norm_num)
  have hDeriv₂ : ContDiff ℝ 1 (deriv (deriv h)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hDeriv |>.2.2
  have hNF : ContDiff ℝ 1 (normalFactor h) :=
    (contDiff_const.add (hDeriv₁.pow 2)).sqrt (fun z => by positivity)
  have hCurv : ContDiff ℝ 1 (graphCurvature h) := by
    unfold graphCurvature
    exact (contDiff_const.div (hh₁.mul hNF) fun z =>
      (mul_pos (hPos z) (normalFactor_pos h z)).ne').sub
      (hDeriv₂.div (hNF.pow 3) fun z => pow_ne_zero 3 (normalFactor_pos h z).ne')
  have hC0 : ContDiff ℝ 1 (fun z => -graphCurvature h z / normalFactor h z) :=
    hCurv.neg.div hNF fun z => (normalFactor_pos h z).ne'
  have hC2 : ContDiff ℝ 1 (fun z => graphCurvature h z * deriv h z / normalFactor h z) :=
    (hCurv.mul hDeriv₁).div hNF fun z => (normalFactor_pos h z).ne'
  have hPi : ContDiff ℝ 1 (fun z : ℝ =>
      ![-graphCurvature h z / normalFactor h z, 0,
        graphCurvature h z * deriv h z / normalFactor h z]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hC0
    · exact contDiff_const
    · exact hC2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hPi

/-- `polarTraction h (capillaryWallTraction h)` has `C^{0,ν}` `HolderData` on `lateralParameters`. -/
theorem holderData_polarTraction_capillary {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h)
    (hPos : ∀ z, 0 < h z) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ Bg : ℝ, HolderData lateralParameters (polarTraction h (capillaryWallTraction h)) 0 ν Bg := by
  let g₁ := polarCapillaryTraction1D h
  have hg₁ : ContDiff ℝ 1 g₁ := contDiff_polarCapillaryTraction1D hh hPos
  have hEq : polarTraction h (capillaryWallTraction h) =
      fun w : Transverse => g₁ (w 1) :=
    funext (polarTraction_capillaryWallTraction fun z => (hPos z).ne')
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hOpen : IsOpen lateralParameters :=
    isOpen_lt p₁.continuous.abs continuous_const
  have hg : ContDiff ℝ 1 (fun w : Transverse => g₁ (w 1)) := hg₁.comp p₁.contDiff
  let J : ClosedPatchJets lateralParameters (polarTraction h (capillaryWallTraction h)) 0 :=
    { isOpen := hOpen
      contDiffOn := by
        rw [hEq]
        exact (hg.of_le (by norm_num : ((0 : ℕ) : WithTop ℕ∞) ≤ 1)).contDiffOn
      jet := fun j w => iteratedFDeriv ℝ j (fun u : Transverse => g₁ (u 1)) w
      agree := fun j hj w hw => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        have hEqOn : EqOn (polarTraction h (capillaryWallTraction h))
            (fun u : Transverse => g₁ (u 1)) lateralParameters := fun u _ => congrFun hEq u
        change iteratedFDeriv ℝ 0 (fun u : Transverse => g₁ (u 1)) w =
          iteratedFDerivWithin ℝ 0 (polarTraction h (capillaryWallTraction h)) lateralParameters w
        rw [iteratedFDerivWithin_congr hEqOn hw, iteratedFDerivWithin_of_isOpen 0 hOpen hw]
      continuous := fun j hj => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact (ContDiff.continuous_iteratedFDeriv (by norm_num : ((0 : ℕ) : WithTop ℕ∞) ≤ 1)
          hg).continuousOn }
  have hClosSub : closure lateralParameters ⊆ {w : Transverse | w 1 ∈ Icc (-1 : ℝ) 1} := by
    have hClosed : IsClosed {w : Transverse | w 1 ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage p₁.continuous
    refine hClosed.closure_subset_iff.mpr fun w hw => ?_
    exact abs_le.mp (le_of_lt hw)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg₁.continuous.norm.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg₁.continuous_fderiv one_ne_zero).norm.continuousOn
  let M0 := max M₀ 0
  let M1 := max M₁ 0
  let H := max M1 (2 * M0)
  have hM0_nonneg : 0 ≤ M0 := le_max_right _ _
  have hH_nonneg : 0 ≤ H := le_max_of_le_right (by linarith only [hM0_nonneg])
  have hNormZero (w : Transverse) : ‖J.jet 0 w‖ ≤ ‖g₁ (w 1)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    simp [J, iteratedFDeriv_zero_apply]
  have hDiffNormZero (w w' : Transverse) : ‖J.jet 0 w - J.jet 0 w'‖ ≤ ‖g₁ (w 1) - g₁ (w' 1)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    simp [J, iteratedFDeriv_zero_apply]
  have hJetLe (j : ℕ) (hj : j ≤ 0) (w : Transverse) (hw : w ∈ closure lateralParameters) :
      ‖J.jet j w‖ ≤ M0 := by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hw1 : w 1 ∈ Icc (-1 : ℝ) 1 := hClosSub hw
    refine (hNormZero w).trans ?_
    exact (norm_norm (g₁ (w 1))).symm.trans_le ((hM₀ (w 1) hw1).trans (le_max_left M₀ 0))
  have hInc (w : Transverse) (hw : w ∈ closure lateralParameters)
      (w' : Transverse) (hw' : w' ∈ closure lateralParameters) (_ : w ≠ w') :
      ‖J.jet 0 w - J.jet 0 w'‖ ≤ H * dist w w' ^ ν := by
    have hw1 : w 1 ∈ Icc (-1 : ℝ) 1 := hClosSub hw
    have hw1' : w' 1 ∈ Icc (-1 : ℝ) 1 := hClosSub hw'
    refine (hDiffNormZero w w').trans ?_
    by_cases hd : dist w w' ≤ 1
    · have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hg₁.differentiable one_ne_zero z)
        (fun z hz => (norm_norm (fderiv ℝ g₁ z)).symm.trans_le ((hM₁ z hz).trans (le_max_left M₁ 0)))
        hw1' hw1
      have hCoord : dist (w 1) (w' 1) ≤ dist w w' := by
        change ‖w 1 - w' 1‖ ≤ ‖w - w'‖
        simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (w - w') 1
      have hpow : dist w w' ≤ dist w w' ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := w) (y := w')) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      rw [← dist_eq_norm] at hmv
      exact hmv.trans ((mul_le_mul_of_nonneg_left hCoord (le_max_right M₁ 0)).trans
        (mul_le_mul (le_max_left _ _) hpow (dist_nonneg (x := w) (y := w')) hH_nonneg))
    · have h1 : 1 ≤ dist w w' ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have hb1 : ‖g₁ (w 1)‖ ≤ M0 :=
        (norm_norm (g₁ (w 1))).symm.trans_le ((hM₀ (w 1) hw1).trans (le_max_left M₀ 0))
      have hb2 : ‖g₁ (w' 1)‖ ≤ M0 :=
        (norm_norm (g₁ (w' 1))).symm.trans_le ((hM₀ (w' 1) hw1').trans (le_max_left M₀ 0))
      have h2 := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
      calc
        _ ≤ 2 * M0 := by linarith only [h2]
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist w w' ^ ν := mul_le_mul_of_nonneg_left h1 hH_nonneg
  refine ⟨M0 + H, J, fun _ => M0, H, ⟨fun _ _ => hM0_nonneg, hH_nonneg, hJetLe, hInc⟩, ?_⟩
  simp

/-! ### Axisymmetry of the C.3 capillary pressure via uniqueness -/

private theorem measurePreserving_graphTube_rotation {h : ℝ → ℝ} (hh : Continuous h)
    (θ : Real.Angle) :
    MeasurePreserving (rotation θ) (volume.restrict (graphTube h)) (volume.restrict (graphTube h)) := by
  have hm := (rotation θ).measurePreserving.restrict_preimage (isOpen_graphTube hh).measurableSet
  have he : rotation θ ⁻¹' graphTube h = graphTube h :=
    Set.ext (mem_graphTube_iff_of_axial_isometry h (rotation θ) (rotation_axial θ))
  rwa [he] at hm

private theorem isTubeTest_rotate {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ)
    (θ : Real.Angle) :
    IsTubeTest (fun y : Cartesian => rotation θ (φ (rotation (-θ) y))) := by
  refine ⟨(rotation θ).toContinuousLinearEquiv.contDiff.comp
    (hφ.1.comp (rotation (-θ)).toContinuousLinearEquiv.contDiff), ?_⟩
  obtain ⟨N, hN⟩ := hφ.2
  refine ⟨N, fun y hy => ?_⟩
  have hz : (rotation (-θ) y) 2 = y 2 := rotation_axial (-θ) y
  dsimp only
  rw [hN (rotation (-θ) y) (by simpa only [hz] using hy), map_zero]

private theorem wallParam_rotate {h : ℝ → ℝ} (θ₀ α z : ℝ) :
    rotation (-(θ₀ : Real.Angle)) (wallParam h α z) = wallParam h (α - θ₀) z := by
  rw [← Real.Angle.coe_neg, rotation_real]
  ext i
  fin_cases i
  · change Real.cos (-θ₀) * (h z * Real.cos α) - Real.sin (-θ₀) * (h z * Real.sin α) =
      h z * Real.cos (α - θ₀)
    rw [Real.cos_neg, Real.sin_neg, Real.cos_sub]
    ring
  · change Real.sin (-θ₀) * (h z * Real.cos α) + Real.cos (-θ₀) * (h z * Real.sin α) =
      h z * Real.sin (α - θ₀)
    rw [Real.cos_neg, Real.sin_neg, Real.sin_sub]
    ring
  · rfl

private theorem wallNormal_rotate {h : ℝ → ℝ} (θ₀ α z : ℝ) :
    rotation (-(θ₀ : Real.Angle)) (wallNormal h α z) = wallNormal h (α - θ₀) z := by
  rw [← Real.Angle.coe_neg, rotation_real]
  ext i
  fin_cases i
  · change Real.cos (-θ₀) * (Real.cos α / normalFactor h z) -
        Real.sin (-θ₀) * (Real.sin α / normalFactor h z) =
      Real.cos (α - θ₀) / normalFactor h z
    rw [Real.cos_neg, Real.sin_neg, Real.cos_sub]
    ring
  · change Real.sin (-θ₀) * (Real.cos α / normalFactor h z) +
        Real.cos (-θ₀) * (Real.sin α / normalFactor h z) =
      Real.sin (α - θ₀) / normalFactor h z
    rw [Real.cos_neg, Real.sin_neg, Real.sin_sub]
    ring
  · rfl

private theorem capillaryWallPairing_rotate {h : ℝ → ℝ} (θ₀ : ℝ) (φ : Cartesian → Cartesian) :
    capillaryWallPairing h (fun y => rotation (θ₀ : Real.Angle)
      (φ (rotation (-(θ₀ : Real.Angle)) y))) = capillaryWallPairing h φ := by
  unfold capillaryWallPairing
  congr 1
  ext z
  let f (α : ℝ) : ℝ :=
    graphCurvature h z * ⟪wallNormal h α z, φ (wallParam h α z)⟫_ℝ * (h z * normalFactor h z)
  have hfPer : Function.Periodic f (2 * Real.pi) := fun α => by
    have hp1 : wallNormal h (α + 2 * Real.pi) z = wallNormal h α z := by
      simp [wallNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hp2 : wallParam h (α + 2 * Real.pi) z = wallParam h α z := by
      simp [wallParam, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [f, hp1, hp2]
  have hInner (α : ℝ) :
      graphCurvature h z * ⟪wallNormal h α z, rotation (θ₀ : Real.Angle)
        (φ (rotation (-(θ₀ : Real.Angle)) (wallParam h α z)))⟫_ℝ * (h z * normalFactor h z) =
      f (α - θ₀) := by
    have hSymm : (rotation (θ₀ : Real.Angle)).symm = rotation (-(θ₀ : Real.Angle)) :=
      rotation_symm _
    have hAdj := (rotation (θ₀ : Real.Angle)).inner_map_map
      (rotation (-(θ₀ : Real.Angle)) (wallNormal h α z))
      (φ (rotation (-(θ₀ : Real.Angle)) (wallParam h α z)))
    rw [← hSymm, LinearIsometryEquiv.apply_symm_apply, hSymm, wallNormal_rotate, wallParam_rotate] at hAdj
    rw [wallParam_rotate]
    simp only [f, ← hAdj]
  simp_rw [hInner]
  rw [intervalIntegral.integral_comp_sub_right f θ₀, sub_eq_add_neg 0 θ₀, zero_add,
    sub_eq_add_neg (2 * Real.pi) θ₀, add_comm (2 * Real.pi) (-θ₀),
    hfPer.intervalIntegral_add_eq (-θ₀) 0, zero_add]

private theorem weakDerivative_rotation_graphTube {h : ℝ → ℝ} (hh : Continuous h)
    {u : Cartesian → Cartesian} {A : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    (hWeak : WeakDerivative volume (graphTube h) u A)
    (hLoc : ∀ a b : ℝ, MemLp A 2 (volume.restrict (rampSlab h (Icc a b))))
    (hRot : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h),
      u (rotateCartesian φ x) = rotateCartesian φ (u x))
    (θ : Real.Angle) :
    (fun x => tensorConjugation (rotation θ) (A (rotation θ x))) =ᵐ[volume.restrict (graphTube h)] A := by
  have hUnion : (⋃ n : ℕ, unitSlab h ((n : ℝ) + 1)) = graphTube h := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact hx.2
    · intro hx
      refine mem_iUnion.mpr ⟨⌊|x 2|⌋₊, ?_, hx⟩
      exact Nat.lt_floor_add_one (|x 2|)
  have hPiece (n : ℕ) :
      (fun x => tensorConjugation (rotation θ) (A (rotation θ x)))
        =ᵐ[volume.restrict (unitSlab h ((n : ℝ) + 1))] A := by
    let a : ℝ := (n : ℝ) + 1
    have hOpen : IsOpen (unitSlab h a) :=
      isOpen_unitSlab (fun _ _ => hh.continuousAt)
    have hSub : unitSlab h a ⊆ graphTube h := fun _ hx => hx.2
    have hSubRamp : unitSlab h a ⊆ rampSlab h (Icc (-a) a) := fun x hx =>
      ⟨⟨le_of_lt (abs_lt.mp hx.1).1, le_of_lt (abs_lt.mp hx.1).2⟩, hx.2⟩
    have hWeakN := weakDerivative_restrict hSub hWeak
    have hAN : MemLp A 2 (volume.restrict (unitSlab h a)) :=
      (hLoc (-a) a).mono_measure (Measure.restrict_mono hSubRamp le_rfl)
    have hRotN : ∀ᵐ x ∂volume.restrict (unitSlab h a), u (rotation θ x) = rotation θ (u x) := by
      induction θ using Real.Angle.induction_on with
      | _ α =>
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub (hRot α)] with x hx
        simpa only [rotation_real] using hx
    have hRes := tensorPull_ae_eq_of_ae_equivariant (rotation θ) hOpen
      (rotation_mem_unitSlab θ h a) hWeakN hAN hRotN
    exact hRes
  have hMono : volume.restrict (graphTube h) ≤
      Measure.sum (fun n : ℕ => volume.restrict (unitSlab h ((n : ℝ) + 1))) := by
    rw [← hUnion]
    exact Measure.restrict_iUnion_le
  exact (Measure.ae_sum_iff.mpr hPiece).filter_mono (ae_mono hMono)

/-- In C.3 (`Lemma03Statement.statement`), uniqueness implies `p` is almost-everywhere
axisymmetric on `graphTube h`. -/
theorem capillary_pressure_axisymmetric {T : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {u : Cartesian → Cartesian} {A : Cartesian → (Cartesian →L[ℝ] Cartesian)} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution 1 T h u A p)
    (hUnique : ∀ (u' : Cartesian → Cartesian) (A' : Cartesian → (Cartesian →L[ℝ] Cartesian))
      (p' : Cartesian → ℝ),
      IsCapillarySolution 1 T h u' A' p' →
      u' =ᵐ[volume.restrict (graphTube h)] u ∧
      A' =ᵐ[volume.restrict (graphTube h)] A ∧
      p' =ᵐ[volume.restrict (graphTube h)] p)
    (θ : Real.Angle) :
    (fun x => p (rotation θ x)) =ᵐ[volume.restrict (graphTube h)] p := by
  induction θ using Real.Angle.induction_on with
  | _ θ₀ =>
    let R := rotation (θ₀ : Real.Angle)
    let p' : Cartesian → ℝ := fun x => p (R x)
    have hMP := measurePreserving_graphTube_rotation hh.continuous (θ₀ : Real.Angle)
    have hMPInv := measurePreserving_graphTube_rotation hh.continuous (-(θ₀ : Real.Angle))
    have hSymm : R.symm = rotation (-(θ₀ : Real.Angle)) := rotation_symm _
    have hPullA : (fun y => tensorConjugation R (A y)) =ᵐ[volume.restrict (graphTube h)]
        fun y => A (R.symm y) := by
      have hInv := weakDerivative_rotation_graphTube hh.continuous hSol.weakGradient
        (fun a b => (hSol.locallyH1 a b).2) hSol.axisymmetric (θ₀ : Real.Angle)
      have hComp := hMPInv.quasiMeasurePreserving.ae hInv
      filter_upwards [hComp] with y hy
      change tensorConjugation R (A (R (rotation (-(θ₀ : Real.Angle)) y))) =
        A (rotation (-(θ₀ : Real.Angle)) y) at hy
      rwa [← hSymm, R.apply_symm_apply] at hy
    have hSol' : IsCapillarySolution 1 T h u A p' := by
      refine
        { straight := hSol.straight
          weakGradient := hSol.weakGradient
          locallyH1 := hSol.locallyH1
          strainL2 := hSol.strainL2
          pressureL2 := ?_
          divergenceFree := hSol.divergenceFree
          axisymmetric := hSol.axisymmetric
          swirlFree := hSol.swirlFree
          weakTraction := ?_
          centralMean := hSol.centralMean }
      · exact hSol.pressureL2.comp_measurePreserving hMP
      · intro φ hφ
        let ψ (y : Cartesian) : Cartesian := R (φ (R.symm y))
        have hψ : IsTubeTest ψ := by
          simpa only [ψ, hSymm] using isTubeTest_rotate hφ (θ₀ : Real.Angle)
        have hDeriv (y : Cartesian) :
            fderiv ℝ ψ y = tensorConjugation R.symm (fderiv ℝ φ (R.symm y)) := by
          have h1 : HasFDerivAt (fun z => R (φ (R.symm z)))
              (R.toContinuousLinearMap.comp ((fderiv ℝ φ (R.symm y)).comp
                R.symm.toContinuousLinearMap)) y :=
            R.toContinuousLinearMap.hasFDerivAt.comp y
              ((hφ.1.differentiable (by norm_num) (R.symm y)).hasFDerivAt.comp y
                R.symm.toContinuousLinearMap.hasFDerivAt)
          rw [h1.fderiv]
          ext v
          simp [tensorConjugation_apply]
        have hChange :
            (∫ x in graphTube h, frobeniusPairing (stress 1 (p (R x)) (A x)) (fderiv ℝ φ x)) =
              ∫ y in graphTube h, frobeniusPairing (stress 1 (p y) (A (R.symm y)))
                (fderiv ℝ φ (R.symm y)) := by
          rw [← hMPInv.integral_comp (rotation (-(θ₀ : Real.Angle))).toHomeomorph.measurableEmbedding
            (fun x => frobeniusPairing (stress 1 (p (R x)) (A x)) (fderiv ℝ φ x))]
          apply integral_congr_ae
          filter_upwards with y
          rw [← hSymm, R.apply_symm_apply y]
        have hConjInt :
            (∫ y in graphTube h, frobeniusPairing (stress 1 (p y) (A (R.symm y)))
                (fderiv ℝ φ (R.symm y))) =
              ∫ y in graphTube h, frobeniusPairing (stress 1 (p y) (A y)) (fderiv ℝ ψ y) := by
          apply integral_congr_ae
          filter_upwards [hPullA] with y hy
          have hStress : stress 1 (p y) (A (R.symm y)) =
              tensorConjugation R (stress 1 (p y) (A y)) := by
            rw [tensorConjugation_stress, hy]
          rw [hStress, frobeniusPairing_tensorConjugation_left, hDeriv y]
        rw [hChange, hConjInt, hSol.weakTraction ψ hψ]
        congr 1
        simpa only [ψ, hSymm] using capillaryWallPairing_rotate θ₀ φ
    exact (hUnique u A p' hSol').2.2

/-! ### Local B.1 (`s = 1, β = 1 / 2`) regularity on translated slabs and gluing -/

private noncomputable def translateChart (c : ℝ) : Cartesian ≃ₜ Cartesian :=
  affineChart (ContinuousLinearEquiv.refl ℝ Cartesian) (c • axialUnit)

private theorem translateChart_apply (c : ℝ) (y : Cartesian) :
    translateChart c y = y + c • axialUnit := rfl

private theorem translateChart_symm_apply (c : ℝ) (x : Cartesian) :
    (translateChart c).symm x = x - c • axialUnit := by
  change (ContinuousLinearEquiv.refl ℝ Cartesian).symm (x - c • axialUnit) = x - c • axialUnit
  rfl

private theorem translateChart_measurePreserving (c : ℝ) :
    MeasurePreserving (translateChart c) (volume : Measure Cartesian) (volume : Measure Cartesian) :=
  measurePreserving_affineChart (ContinuousLinearEquiv.refl ℝ Cartesian) (c • axialUnit)
    (MeasurePreserving.id _)

private theorem translateChart_rotation (c : ℝ) (θ : Real.Angle) (y : Cartesian) :
    translateChart c (rotation θ y) = rotation θ (translateChart c y) := by
  induction θ using Real.Angle.induction_on with
  | _ α =>
    simp only [translateChart_apply, axialUnit, rotation_real]
    ext i
    fin_cases i <;> simp [rotateCartesian]

private theorem mem_unitSlab_translate_iff (h : ℝ → ℝ) (c a : ℝ) (y : Cartesian) :
    y ∈ unitSlab (fun z => h (c + z)) a ↔ |y 2| < a ∧ translateChart c y ∈ graphTube h := by
  have h2 : (translateChart c y) 2 = c + y 2 := by
    simp [translateChart_apply, axialUnit]; ring
  have hTr : WithLp.toLp 2 ![(translateChart c y) 0, (translateChart c y) 1] =
      WithLp.toLp 2 ![y 0, y 1] := by
    ext i; fin_cases i <;> simp [translateChart_apply, axialUnit]
  constructor
  · rintro ⟨hy, hr⟩
    refine ⟨hy, ?_⟩
    change ‖WithLp.toLp 2 ![(translateChart c y) 0, (translateChart c y) 1]‖ < h ((translateChart c y) 2)
    rw [h2, hTr]
    exact hr
  · rintro ⟨hy, hr⟩
    refine ⟨hy, ?_⟩
    change ‖WithLp.toLp 2 ![y 0, y 1]‖ < h (c + y 2)
    rw [← h2, ← hTr]
    exact hr

private theorem local_regular_patch_of_capillary (hB1 : AppB.Lemma01Statement.statement)
    {T : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    {u : Cartesian → Cartesian} {A : Cartesian → (Cartesian →L[ℝ] Cartesian)} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution 1 T h u A p)
    (hPAx : ∀ θ : Real.Angle, (fun x => p (rotation θ x)) =ᵐ[volume.restrict (graphTube h)] p)
    (c : ℝ) :
    ∃ w : Cartesian → Cartesian,
      ContinuousOn w (closure (graphTube h ∩ {x : Cartesian | |x 2 - c| < 1 / 2})) ∧
      w =ᵐ[volume.restrict (graphTube h ∩ {x : Cartesian | |x 2 - c| < 1 / 2})] u := by
  let hc : ℝ → ℝ := fun z => h (c + z)
  have hhc : ContDiff ℝ 3 hc := hh.comp (contDiff_const.add contDiff_id)
  have hPos : ∀ z, 0 < hc z := fun z => by linarith only [(hRadius (c + z)).1]
  obtain ⟨Jh, K, _, hBudget⟩ :=
    exists_holderBudget_Ioo_of_contDiff (k := 2) (ν := 1 / 2) (by norm_num) (by norm_num) hhc
  obtain ⟨C_B1, _, hB1K⟩ := hB1 1 (1 / 2) K le_rfl (by norm_num) (by norm_num)
  let τ := translateChart c
  have hMP := translateChart_measurePreserving c
  let S₁ := unitSlab hc 1
  have hS₁Open : IsOpen S₁ := isOpen_unitSlab (fun _ _ => hhc.continuous.continuousAt)
  let V₁ : Set Cartesian := τ '' S₁
  have hV₁Pre : τ ⁻¹' V₁ = S₁ := by
    ext y
    simp only [V₁, mem_preimage, mem_image]
    constructor
    · rintro ⟨y', hy', hyy'⟩; rwa [← τ.injective hyy']
    · intro hy; exact ⟨y, hy, rfl⟩
  have hV₁Sub : V₁ ⊆ graphTube h := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((mem_unitSlab_translate_iff h c 1 y).mp hy).2
  have hV₁SubRamp : V₁ ⊆ rampSlab h (Icc (c - 1) (c + 1)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ((mem_unitSlab_translate_iff h c 1 y).mp hy).2⟩
    have hy2 := abs_lt.mp hy.1
    have h2 : τ y 2 = c + y 2 := by simp [τ, translateChart_apply, axialUnit]; ring
    rw [h2]
    exact ⟨by linarith only [hy2.1], by linarith only [hy2.2]⟩
  have hV₁Eq : V₁ = τ.symm ⁻¹' S₁ := by
    ext x
    simp only [V₁, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [τ.symm_apply_apply] using hy
    · intro hx
      exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
  have hV₁Open : IsOpen V₁ := by
    rw [hV₁Eq]
    exact hS₁Open.preimage τ.symm.continuous
  have hMV₁ : MeasurePreserving τ (volume.restrict S₁) (volume.restrict V₁) := by
    have hm := hMP.restrict_preimage hV₁Open.measurableSet
    rwa [hV₁Pre] at hm
  let uc := u ∘ τ
  let Ac := A ∘ τ
  let pc := p ∘ τ
  let gc := capillaryWallTraction hc
  have hSlabFin : volume (rampSlab h (Icc (c - 1) (c + 1))) < (⊤ : ℝ≥0∞) := by
    have hSub : rampSlab h (Icc (c - 1) (c + 1)) ⊆
        Metric.closedBall (0 : Cartesian) (|c - 1| + |c + 1| + 2) := by
      intro x hx
      have hCoord : ‖x‖ ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      have hTr : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 2 :=
        (le_of_lt hx.2).trans (by linarith only [(hRadius (x 2)).2])
      have hAx : |x 2| ≤ |c - 1| + |c + 1| := by
        rcases le_or_gt 0 (x 2) with h0 | h0
        · rw [abs_of_nonneg h0]; exact hx.1.2.trans (by linarith [abs_nonneg (c - 1), le_abs_self (c + 1)])
        · rw [abs_of_neg h0]; linarith [hx.1.1, neg_abs_le (c - 1), abs_nonneg (c + 1)]
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity), hCoord]
      have hTr2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hTr
      have hAx2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hAx
      rw [sq_abs] at hAx2
      nlinarith only [hTr2, hAx2, abs_nonneg (c - 1), abs_nonneg (c + 1)]
    exact (Metric.isBounded_closedBall.subset hSub).measure_lt_top
  have hWeakS : SlabWeakSolution hc uc Ac pc 0 0 0 gc := by
    refine
      { velocity_memLp := ?_
        gradient_memLp := ?_
        pressure_memLp := ?_
        weakGradient := ?_
        symmetric := ?_
        pressure_axisymmetric := ?_
        divergence := ?_
        momentum := ?_ }
    · exact ((hSol.locallyH1 (c - 1) (c + 1)).1.mono_measure
        (Measure.restrict_mono hV₁SubRamp le_rfl)).comp_measurePreserving hMV₁
    · exact ((hSol.locallyH1 (c - 1) (c + 1)).2.mono_measure
        (Measure.restrict_mono hV₁SubRamp le_rfl)).comp_measurePreserving hMV₁
    · have hPU := hSol.pressureL2.mono_measure
        (Measure.restrict_mono (hV₁SubRamp.trans fun _ hx => hx.2) le_rfl)
      have : IsFiniteMeasure (volume.restrict V₁) :=
        isFiniteMeasure_restrict.mpr ((measure_mono hV₁SubRamp).trans_lt hSlabFin).ne
      have hP : MemLp p 2 (volume.restrict V₁) := by
        have hC := memLp_const (μ := volume.restrict V₁) (p := 2)
          (stretchingPressure 1 (backgroundStrain 1 T))
        exact (hPU.add hC).ae_eq (Eventually.of_forall fun x => by simp)
      exact hP.comp_measurePreserving hMV₁
    · have hWR := weakDerivative_restrict hV₁Sub hSol.weakGradient
      have hPull := weakDerivative_affinePullback (ContinuousLinearEquiv.refl ℝ Cartesian)
        (c • axialUnit) hMP hV₁Open.measurableSet hWR
      rw [show (affineChart (ContinuousLinearEquiv.refl ℝ Cartesian) (c • axialUnit)) ⁻¹' V₁ = S₁ from hV₁Pre] at hPull
      refine weakDerivative_congr hPull EventuallyEq.rfl (Eventually.of_forall fun y => ?_)
      ext v
      simp [Ac, τ, affinePullbackDerivative]
      rfl
    · refine ⟨fun φ => ?_, ?_⟩
      · have hAE := hMV₁.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
          hV₁Sub (hSol.axisymmetric φ))
        filter_upwards [hAE] with y hy
        change u (τ (rotateCartesian φ y)) = rotateCartesian φ (u (τ y))
        have hComm : τ (rotateCartesian φ y) = rotateCartesian φ (τ y) := by
          rw [← rotation_real]; exact translateChart_rotation c (φ : Real.Angle) y
        rw [hComm]
        exact hy
      · have hAE := hMV₁.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
          hV₁Sub hSol.swirlFree)
        filter_upwards [hAE] with y hy
        have h0 : (τ y) 0 = y 0 := by simp [τ, translateChart_apply, axialUnit]
        have h1 : (τ y) 1 = y 1 := by simp [τ, translateChart_apply, axialUnit]
        simpa only [uc, Function.comp_apply, h0, h1] using hy
    · intro θ
      have hAE := hMV₁.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
        hV₁Sub (hPAx θ))
      filter_upwards [hAE] with y hy
      change p (τ (rotation θ y)) = p (τ y)
      rw [translateChart_rotation]
      exact hy
    · have hAE := hMV₁.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
        hV₁Sub hSol.divergenceFree)
      filter_upwards [hAE] with y hy
      exact hy
    · intro v hvCont hvEnd _ _
      obtain ⟨J, _, hJSub, hvZero⟩ := hvEnd
      let φ : Cartesian → Cartesian := fun x => v (τ.symm x)
      have hφ : IsTubeTest φ := by
        refine ⟨hvCont.comp (contDiff_id.sub contDiff_const),
          |c| + 1, fun x hx => ?_⟩
        have hx2 : |(τ.symm x) 2| ≥ 1 := by
          rw [translateChart_symm_apply]
          have h2 : (x - c • axialUnit) 2 = x 2 - c := by simp [axialUnit]
          rw [h2]
          have := abs_sub_abs_le_abs_sub (x 2) c
          linarith only [hx, this]
        exact (hvZero _ fun hm => not_lt_of_ge hx2 (abs_lt.mpr (hJSub hm))).1
      have hChain (x : Cartesian) : fderiv ℝ φ x = fderiv ℝ v (τ.symm x) := by
        have hSymmDeriv : HasFDerivAt (⇑τ.symm) (ContinuousLinearMap.id ℝ Cartesian) x :=
          ((hasFDerivAt_id x).sub_const (c • axialUnit)).congr_of_eventuallyEq
            (Eventually.of_forall fun z => translateChart_symm_apply c z)
        have hd : HasFDerivAt φ ((fderiv ℝ v (τ.symm x)).comp
            (ContinuousLinearMap.id ℝ Cartesian)) x :=
          ((hvCont.differentiable (by norm_num) (τ.symm x)).hasFDerivAt).comp x hSymmDeriv
        rw [hd.fderiv, ContinuousLinearMap.comp_id]
      have hZeroOut (x : Cartesian) (hxG : x ∈ graphTube h) (hx : x ∉ V₁) :
          frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) = 0 := by
        have hNotS₁ : τ.symm x ∉ S₁ := by
          rwa [hV₁Eq, mem_preimage] at hx
        have hAxNot : ¬|τ.symm x 2| < 1 := by
          intro hlt
          apply hNotS₁
          refine ⟨hlt, ?_⟩
          have hT : τ (τ.symm x) = x := τ.apply_symm_apply x
          exact ((mem_unitSlab_translate_iff h c 1 (τ.symm x)).2 ⟨hlt, by rwa [hT]⟩).2
        have hNotJ : (τ.symm x) 2 ∉ J := fun hm => hAxNot (abs_lt.mpr (hJSub hm))
        rw [hChain x, (hvZero _ hNotJ).2, frobeniusPairing]
        simp [zero_apply]
      have hLHS :
          (∫ y in S₁, frobeniusPairing (stress 1 (pc y) (Ac y) + 0) (fderiv ℝ v y)) =
            ∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
        have hEq :
            (∫ y in S₁, frobeniusPairing (stress 1 (pc y) (Ac y) + 0) (fderiv ℝ v y)) =
              ∫ x in V₁, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
          rw [← hMV₁.integral_comp τ.measurableEmbedding
            (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x))]
          apply integral_congr_ae
          filter_upwards with y
          rw [add_zero, hChain (τ y), τ.symm_apply_apply]
          rfl
        rw [hEq]
        exact (setIntegral_eq_subset_of_compl_eq_zero_on hV₁Open.measurableSet
          (isOpen_graphTube hh.continuous).measurableSet hV₁Sub hZeroOut).symm
      have hWall : -capillaryWallPairing h φ =
          (∫ x in S₁, ⟪(0 : Cartesian), v x⟫_ℝ) +
            lateralPairing hc 1 v (fun θ w => gc (wallPoint hc θ w)) := by
        have hZeroF : (∫ x in S₁, ⟪(0 : Cartesian), v x⟫_ℝ) = 0 := by simp
        rw [hZeroF, zero_add]
        have hDeriv1 (w : ℝ) : deriv hc w = deriv h (c + w) := by
          have hD := (hh.differentiable (by norm_num) (c + w)).hasDerivAt.comp w
            ((hasDerivAt_id w).const_add c)
          simpa only [hc, Function.comp_def, mul_one] using hD.deriv
        have hDeriv2 (w : ℝ) : deriv (deriv hc) w = deriv (deriv h) (c + w) := by
          have hD1 : ContDiff ℝ 2 (deriv h) := (contDiff_succ_iff_deriv (n := 2)).mp hh |>.2.2
          have hD := (hD1.differentiable (by norm_num) (c + w)).hasDerivAt.comp w
            ((hasDerivAt_id w).const_add c)
          have heq : deriv hc = fun u => deriv h (c + u) := funext hDeriv1
          rw [heq]
          simpa only [Function.comp_def, mul_one] using hD.deriv
        have hWallShift :
            capillaryWallPairing h φ =
              ∫ w : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                graphCurvature hc w * ⟪wallNormal hc θ w, v (wallParam hc θ w)⟫_ℝ *
                  (hc w * normalFactor hc w) := by
          unfold capillaryWallPairing
          rw [← integral_add_left_eq_self (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
            graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
              (h z * normalFactor h z)) c]
          congr 1
          ext w
          apply intervalIntegral.integral_congr
          intro θ _
          have hCw : c + w = w + c := add_comm c w
          have hN : normalFactor hc w = normalFactor h (w + c) := by
            simp [normalFactor, hDeriv1 w, hCw]
          have hK : graphCurvature hc w = graphCurvature h (w + c) := by
            simp [graphCurvature, hc, hN, hDeriv2 w, hCw]
          have hWn : wallNormal hc θ w = wallNormal h θ (w + c) := by
            simp [wallNormal, hN, hDeriv1 w, hCw]
          have hWp : τ.symm (wallParam h θ (w + c)) = wallParam hc θ w := by
            ext i
            fin_cases i <;> simp [τ, translateChart_symm_apply, axialUnit, wallParam, hc, hCw]
          dsimp only [φ]
          rw [hCw]
          rw [← hK, ← hWn, hWp, show h (w + c) = hc w by simp [hc, hCw], hN]
        rw [hWallShift]
        let F (w : ℝ) : ℝ :=
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            graphCurvature hc w * ⟪wallNormal hc θ w, v (wallParam hc θ w)⟫_ℝ *
              (hc w * normalFactor hc w)
        have hFZero (w : ℝ) (hw : w ∉ Ioo (-1 : ℝ) 1) : F w = 0 := by
          have hwJ : w ∉ J := fun hm => hw (hJSub hm)
          have hv0 (θ : ℝ) : v (wallParam hc θ w) = 0 := (hvZero _ (by simpa [wallParam] using hwJ)).1
          simp [F, hv0]
        have hIntIoo : (∫ w : ℝ, F w) = ∫ w in Ioo (-1 : ℝ) 1, F w := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1
          ext w
          by_cases hw : w ∈ Ioo (-1 : ℝ) 1
          · simp [hw]
          · simp [hw, hFZero w hw]
        rw [hIntIoo, ← integral_neg]
        unfold lateralPairing
        apply setIntegral_congr_fun measurableSet_Ioo
        intro w _
        have hWpCoe (α : ℝ) : wallParam hc α w = wallPoint hc (α : Real.Angle) w := by
          rw [wallPoint_eq, Real.Angle.cos_coe, Real.Angle.sin_coe]
          ext i; fin_cases i <;> rfl
        have hInner (θ : Real.Angle) :
            ⟪v (wallPoint hc θ w), gc (wallPoint hc θ w)⟫_ℝ =
              -graphCurvature hc w * ⟪wallNormalAngle hc θ w, v (wallPoint hc θ w)⟫_ℝ := by
          dsimp only [gc]
          rw [capillaryWallTraction_wallPoint (hPos w).ne', inner_smul_right, real_inner_comm]
        have hFactor :
            -(∫ θ in (0 : ℝ)..(2 * Real.pi),
                graphCurvature hc w * ⟪wallNormal hc θ w, v (wallParam hc θ w)⟫_ℝ *
                  (hc w * normalFactor hc w)) =
              (hc w * normalFactor hc w) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ⟪v (wallPoint hc (θ : Real.Angle) w), gc (wallPoint hc (θ : Real.Angle) w)⟫_ℝ := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro α _
          dsimp only
          rw [hInner (α : Real.Angle), wallNormalAngle_coe, hWpCoe]
          ring
        dsimp only [F]
        rw [hFactor, angleHaar_integral_eq_interval
          (fun θ : Real.Angle => ⟪v (wallPoint hc θ w), gc (wallPoint hc θ w)⟫_ℝ), smul_eq_mul]
        unfold lateralAreaDensity normalFactor
        ring
      have hLHS' :
          (∫ x in unitSlab hc 1, frobeniusPairing (stress 1 (pc x) (Ac x) + (0 : Cartesian → (Cartesian →L[ℝ] Cartesian)) x) (fderiv ℝ v x)) =
            ∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
        simpa only [S₁, Pi.zero_apply] using hLHS
      have hWall' : -capillaryWallPairing h φ =
          (∫ x in unitSlab hc 1, ⟪(0 : Cartesian → Cartesian) x, v x⟫_ℝ) +
            lateralPairing hc 1 v (fun θ w => gc (wallPoint hc θ w)) := by
        simpa only [S₁, Pi.zero_apply] using hWall
      rw [hLHS', hSol.weakTraction φ hφ, hWall']
  obtain ⟨Bg, hBg⟩ :=
    holderData_polarTraction_capillary hhc hPos (ν := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Wr, _, _, _, hWAe, _, hGrad, _, _⟩ := hB1K hc Jh (fun z _ => hRadius (c + z))
    hBudget uc Ac pc 0 0 0 gc 0 0 0 Bg hWeakS (forceBound_zero_fun _ _)
    (holderData_zero_fun hS₁Open (by norm_num)) (holderData_zero_fun hS₁Open (by norm_num)) hBg
  obtain ⟨JW, _, _, _, _⟩ := hGrad
  let S_half := unitSlab hc (1 / 2)
  let P_half := graphTube h ∩ {x : Cartesian | |x 2 - c| < 1 / 2}
  have hS_halfOpen : IsOpen S_half := isOpen_unitSlab (fun _ _ => hhc.continuous.continuousAt)
  have hP_halfPre : τ ⁻¹' P_half = S_half := by
    ext y
    have hy2 : (τ y) 2 - c = y 2 := by simp [τ, translateChart_apply, axialUnit]
    rw [Set.mem_preimage, mem_inter_iff]
    change (τ y ∈ graphTube h ∧ |(τ y) 2 - c| < 1 / 2) ↔ y ∈ S_half
    rw [hy2, and_comm, ← mem_unitSlab_translate_iff]
  have hP_halfEq : P_half = τ.symm ⁻¹' S_half := by
    ext x
    rw [mem_preimage, ← hP_halfPre, mem_preimage, τ.apply_symm_apply]
  have hP_halfOpen : IsOpen P_half :=
    (isOpen_graphTube hh.continuous).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
        continuous_const)
  have hMP_halfInv : MeasurePreserving τ.symm (volume.restrict P_half) (volume.restrict S_half) := by
    have hm := (hMP.symm τ.toMeasurableEquiv).restrict_preimage hS_halfOpen.measurableSet
    have hEqPre : ⇑τ.toMeasurableEquiv.symm ⁻¹' S_half = P_half := hP_halfEq.symm
    rwa [hEqPre] at hm
  let w : Cartesian → Cartesian := fun x => JW.value (τ.symm x)
  have hEvalCont : Continuous (fun T : SpatialJet Cartesian Cartesian 0 => T Fin.elim0) := by
    refine LipschitzWith.continuous (K := 1) fun T₁ T₂ => ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [sub_apply, Fin.prod_univ_zero, mul_one] using
      (T₁ - T₂).le_opNorm Fin.elim0
  have hJCont : ContinuousOn JW.value (closure S_half) :=
    hEvalCont.comp_continuousOn (JW.continuous 0 (Nat.zero_le 1))
  have hWCont : ContinuousOn w (closure P_half) := by
    have hSub : MapsTo τ.symm (closure P_half) (closure S_half) := by
      intro x hx
      have : τ.symm x ∈ τ.symm '' closure P_half := mem_image_of_mem _ hx
      rw [τ.symm.image_closure] at this
      have hImg : τ.symm '' P_half = S_half := by
        ext y; simp [hP_halfEq]
      rwa [hImg] at this
    exact hJCont.comp τ.symm.continuous.continuousOn hSub
  have hWAE : w =ᵐ[volume.restrict P_half] u := by
    have hValEq : JW.value =ᵐ[volume.restrict S_half] uc := by
      have h1 : JW.value =ᵐ[volume.restrict S_half] Wr :=
        (ae_restrict_mem hS_halfOpen.measurableSet).mono fun y hy => JW.value_eq hy
      exact h1.trans hWAe
    have hComp := hMP_halfInv.quasiMeasurePreserving.ae hValEq
    filter_upwards [hComp] with x hx
    change JW.value (τ.symm x) = u (τ (τ.symm x)) at hx
    simpa only [w, τ.apply_symm_apply] using hx
  exact ⟨w, hWCont, hWAE⟩

private theorem sectionMean_ae_eq_of_ae_eq {h : ℝ → ℝ} (hh : Continuous h)
    {u v : Cartesian → Cartesian} (huv : u =ᵐ[volume.restrict (graphTube h)] v) :
    ∀ᵐ z : ℝ, sectionMean h u z = sectionMean h v z := by
  let S := cartesianSplit 2
  have hMP := measurePreserving_cartesianSplit 2
  let W : Set (Transverse × ℝ) := {q | ‖q.1‖ < h q.2}
  have hPre : S.symm ⁻¹' graphTube h = W := by
    ext ⟨y, z⟩
    change ‖WithLp.toLp 2 ![S.symm (y, z) 0, S.symm (y, z) 1]‖ < h (S.symm (y, z) 2) ↔ ‖y‖ < h z
    have h2 : S.symm (y, z) 2 = z := by simp [S]
    have hTr : WithLp.toLp 2 ![S.symm (y, z) 0, S.symm (y, z) 1] = y := by
      ext i; fin_cases i <;> rfl
    rw [h2, hTr]
  have hWOpen : IsOpen W := isOpen_lt continuous_fst.norm (hh.comp continuous_snd)
  have hPre' : S.toHomeomorph.toMeasurableEquiv.symm ⁻¹' graphTube h = W := hPre
  have hMPSymm : MeasurePreserving S.symm (volume.restrict W) (volume.restrict (graphTube h)) := by
    have hm := (hMP.symm S.toHomeomorph.toMeasurableEquiv).restrict_preimage
      (isOpen_graphTube hh).measurableSet
    rwa [hPre'] at hm
  have hAE_W : ∀ᵐ q : Transverse × ℝ ∂volume.restrict W,
      u (S.symm q) = v (S.symm q) := hMPSymm.quasiMeasurePreserving.ae huv
  have hAE_prod : ∀ᵐ q : Transverse × ℝ, q ∈ W → u (S.symm q) = v (S.symm q) :=
    (ae_restrict_iff' hWOpen.measurableSet).mp hAE_W
  have hSwap : ∀ᵐ q : ℝ × Transverse, (q.2, q.1) ∈ W → u (S.symm (q.2, q.1)) = v (S.symm (q.2, q.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAE_prod
  filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with z hz
  have hBall : (fun y : Transverse => u (sectionPoint y z) 2) =ᵐ[volume.restrict (Metric.ball 0 (h z))]
      fun y : Transverse => v (sectionPoint y z) 2 := by
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [hz] with y hy hyb
    have hMem : (y, z) ∈ W := by simpa [W, Metric.mem_ball, dist_zero_right] using hyb
    have hPt : S.symm (y, z) = sectionPoint y z := by
      ext i; fin_cases i <;> rfl
    exact congrArg (fun w : Cartesian => w 2) (by rw [← hPt]; exact hy hMem)
  simp only [sectionMean, integral_congr_ae hBall]

/-- Upgrading a C.3 solution (`ContDiff ℝ 3`) to a representative that is
`ContinuousOn` `closure (graphTube h)`. -/
theorem exists_continuousOn_fixedForceSolution_unit
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ (M T : ℝ) (h : ℝ → ℝ), 1 ≤ M → ContDiff ℝ 3 h →
        (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
        (∀ z, |deriv h z| ≤ 1 / 40) →
        (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
        (∀ z, z ∉ Icc (-M) M → h z = 1) →
        ∃ (u : Cartesian → Cartesian) (A : Cartesian → (Cartesian →L[ℝ] Cartesian))
          (p : Cartesian → ℝ),
          IsFixedForceSolution 1 T h u A p ∧
          ContinuousOn u (closure (graphTube h)) ∧
          (∀ (u' : Cartesian → Cartesian) (A' : Cartesian → (Cartesian →L[ℝ] Cartesian))
            (p' : Cartesian → ℝ),
            IsCapillarySolution 1 T h u' A' p' →
            u' =ᵐ[volume.restrict (graphTube h)] u ∧
            A' =ᵐ[volume.restrict (graphTube h)] A ∧
            p' =ᵐ[volume.restrict (graphTube h)] p) ∧
          ∀ δ : ℝ, (∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) →
            Real.sqrt (∫ x in graphTube h,
                strainDensity (A x - stretchingGradient (backgroundStrain 1 T))) ≤
              C₃ * (1 + M) ^ ((3 : ℝ) / 2) * (1 + |T|) * δ := by
  obtain ⟨C₃, hC₃, hAll⟩ := hC3
  refine ⟨C₃, hC₃, ?_⟩
  intro M T h hM hh hRad hSlope hCurv hFlat
  obtain ⟨u0, A, p, hSol0, hUniq0, hEng⟩ :=
    hAll M T h hM (hh.of_le (by norm_num)) hRad hSlope hCurv hFlat
  have hPAx : ∀ θ : Real.Angle, (fun x => p (rotation θ x)) =ᵐ[volume.restrict (graphTube h)] p :=
    capillary_pressure_axisymmetric (hh.of_le (by norm_num)) hSol0 hUniq0
  choose w hwCont hwAE using fun n : ℤ =>
    local_regular_patch_of_capillary hB1 hh hRad hSol0 hPAx ((n : ℝ) / 2)
  let P (n : ℤ) : Set Cartesian := graphTube h ∩ {x : Cartesian | |x 2 - (n : ℝ) / 2| < 1 / 2}
  let V (n : ℤ) : Set Cartesian := {x : Cartesian | |x 2 - (n : ℝ) / 2| < 1 / 2}
  have hVOpen (n : ℤ) : IsOpen (V n) :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
      continuous_const
  have hPOpen (n : ℤ) : IsOpen (P n) := (isOpen_graphTube hh.continuous).inter (hVOpen n)
  let u : Cartesian → Cartesian := fun x => w (round (2 * x 2)) x
  have hClose (z : ℝ) : |z - (round (2 * z) : ℝ) / 2| ≤ 1 / 4 := by
    have hR := abs_sub_round (2 * z)
    have heq : |z - (round (2 * z) : ℝ) / 2| = |2 * z - round (2 * z)| / 2 := by
      rw [show z - (round (2 * z) : ℝ) / 2 = (2 * z - round (2 * z)) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hR, heq]
  have hOverlap (n m : ℤ) : EqOn (w n) (w m) (closure (P n ∩ P m)) := by
    have hn : w n =ᵐ[volume.restrict (P n ∩ P m)] u0 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hwAE n)
    have hm : w m =ᵐ[volume.restrict (P n ∩ P m)] u0 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hwAE m)
    have hOpen : IsOpen (P n ∩ P m) := (hPOpen n).inter (hPOpen m)
    have hEqOpen := Measure.eqOn_open_of_ae_eq (hn.trans hm.symm) hOpen
      ((hwCont n).mono (inter_subset_left.trans subset_closure))
      ((hwCont m).mono (inter_subset_right.trans subset_closure))
    intro x hx
    have hNe : (𝓝[P n ∩ P m] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hTn : Tendsto (w n) (𝓝[P n ∩ P m] x) (𝓝 (w n x)) :=
      ((hwCont n).continuousWithinAt (closure_mono inter_subset_left hx)).mono_left
        (nhdsWithin_mono x (inter_subset_left.trans subset_closure))
    have hTm : Tendsto (w m) (𝓝[P n ∩ P m] x) (𝓝 (w m x)) :=
      ((hwCont m).continuousWithinAt (closure_mono inter_subset_right hx)).mono_left
        (nhdsWithin_mono x (inter_subset_right.trans subset_closure))
    have hEv : EqOn (w n) (w m) (P n ∩ P m) := hEqOpen
    exact tendsto_nhds_unique (hTn.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hEv)) hTm
  have hUCont : ContinuousOn u (closure (graphTube h)) := by
    intro x hx
    let n := round (2 * x 2)
    have hxV : x ∈ V n := lt_of_le_of_lt (hClose (x 2)) (by norm_num)
    have hEqOn : EqOn u (w n) (closure (graphTube h) ∩ V n) := by
      intro y ⟨hyC, hyV⟩
      let m := round (2 * y 2)
      have hyVm : y ∈ V m := lt_of_le_of_lt (hClose (y 2)) (by norm_num)
      have hyInter : y ∈ closure (graphTube h) ∩ (V n ∩ V m) := ⟨hyC, hyV, hyVm⟩
      have hyClos : y ∈ closure (P n ∩ P m) := by
        have hSub : closure (graphTube h) ∩ (V n ∩ V m) ⊆ closure (graphTube h ∩ (V n ∩ V m)) :=
          ((hVOpen n).inter (hVOpen m)).closure_inter
        have hSetEq : graphTube h ∩ (V n ∩ V m) = P n ∩ P m := by
          ext z
          simp only [P, mem_inter_iff]
          tauto
        rw [← hSetEq]
        exact hSub hyInter
      exact (hOverlap n m hyClos).symm
    have hxP : x ∈ closure (P n) := by
      have hSub : closure (graphTube h) ∩ V n ⊆ closure (P n) := (hVOpen n).closure_inter
      exact hSub ⟨hx, hxV⟩
    have hSub : ContinuousWithinAt u (closure (graphTube h) ∩ V n) x :=
      ((hwCont n x hxP).mono (hVOpen n).closure_inter).congr
        (fun y hy => hEqOn hy) (hEqOn ⟨hx, hxV⟩)
    exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds ((hVOpen n).mem_nhds hxV))).mp hSub
  have hU_ae : u =ᵐ[volume.restrict (graphTube h)] u0 := by
    have hUnion : (⋃ n : ℤ, P n) = graphTube h := by
      ext x
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, hx⟩; exact hx.1
      · intro hx; exact mem_iUnion.mpr ⟨round (2 * x 2), hx, lt_of_le_of_lt (hClose (x 2)) (by norm_num)⟩
    have hPiece (n : ℤ) : u =ᵐ[volume.restrict (P n)] u0 := by
      have hUW : ∀ x ∈ P n, u x = w n x := fun x hx => by
        let m := round (2 * x 2)
        have hxm : x ∈ P m := ⟨hx.1, lt_of_le_of_lt (hClose (x 2)) (by norm_num)⟩
        exact (hOverlap n m (subset_closure ⟨hx, hxm⟩)).symm
      have h1 : u =ᵐ[volume.restrict (P n)] w n :=
        (ae_restrict_mem (hPOpen n).measurableSet).mono hUW
      exact h1.trans (hwAE n)
    have hMono : volume.restrict (graphTube h) ≤
        Measure.sum (fun n : ℤ => volume.restrict (P n)) := by
      rw [← hUnion]
      exact Measure.restrict_iUnion_le
    exact (Measure.ae_sum_iff.mpr hPiece).filter_mono (ae_mono hMono)
  have hSol : IsFixedForceSolution 1 T h u A p := by
    refine
      { straight := hSol0.straight
        weakGradient := weakDerivative_congr hSol0.weakGradient hU_ae.symm EventuallyEq.rfl
        locallyH1 := fun a b => ?_
        strainL2 := hSol0.strainL2
        pressureL2 := hSol0.pressureL2
        divergenceFree := hSol0.divergenceFree
        axisymmetric := fun φ => ?_
        swirlFree := ?_
        weakTraction := hSol0.weakTraction
        centralMean := ?_
        force := hSol0.force }
    · refine ⟨?_, (hSol0.locallyH1 a b).2⟩
      have hSub : rampSlab h (Icc a b) ⊆ graphTube h := fun _ hx => hx.2
      exact (hSol0.locallyH1 a b).1.ae_eq (ae_restrict_of_ae_restrict_of_subset hSub hU_ae.symm)
    · have hMP := measurePreserving_graphTube_rotation hh.continuous (φ : Real.Angle)
      have hU_rot : (fun x => u (rotateCartesian φ x)) =ᵐ[volume.restrict (graphTube h)]
          fun x => u0 (rotateCartesian φ x) := by
        filter_upwards [hMP.quasiMeasurePreserving.ae hU_ae] with x hx
        simpa only [rotation_real] using hx
      filter_upwards [hU_rot, hSol0.axisymmetric φ, hU_ae] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    · filter_upwards [hU_ae, hSol0.swirlFree] with x hx1 hx2
      simpa only [hx1] using hx2
    · obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol0.centralMean
      refine ⟨m, hmCont, hmZero, ?_⟩
      filter_upwards [sectionMean_ae_eq_of_ae_eq hh.continuous hU_ae, hmAE] with z hz1 hz2
      exact hz1.trans hz2
  refine ⟨u, A, p, hSol, hUCont, ?_, hEng⟩
  intro u' A' p' hCap
  obtain ⟨hu', hA', hp'⟩ := hUniq0 u' A' p' hCap
  exact ⟨hu'.trans hU_ae.symm, hA', hp'⟩

/-! ### Scaling `IsCapillarySolution` between radius `1` and `R = b 0` -/

private theorem contDiff_localizedRadius (M : ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) :
    ContDiff ℝ 4 (localizedRadius M b) := by
  unfold localizedRadius
  exact contDiff_const.add ((contDiff_windowCutoff M).mul (hb.sub contDiff_const))

private theorem normalizedHeight_eq_mul {R : ℝ} {bSharp : ℝ → ℝ} (hb0 : bSharp 0 = R) (z : ℝ) :
    normalizedHeight bSharp 0 z = bSharp (R * z) / R := by
  simp [normalizedHeight, hb0]

private theorem scaled_height_derivatives {R : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ}
    (hbSharp : ContDiff ℝ 2 bSharp) (hb0 : bSharp 0 = R) :
    let H := normalizedHeight bSharp 0
    (∀ z, deriv H z = deriv bSharp (R * z)) ∧
    (∀ z, deriv (deriv H) z = R * deriv (deriv bSharp) (R * z)) ∧
    (∀ z, normalFactor H z = normalFactor bSharp (R * z)) ∧
    (∀ z, graphCurvature bSharp (R * z) = R⁻¹ * graphCurvature H z) := by
  intro H
  have hDiff : Differentiable ℝ bSharp := hbSharp.differentiable (by norm_num)
  have hDiff1 : Differentiable ℝ (deriv bSharp) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hbSharp).2.2.differentiable one_ne_zero
  have h1 (z : ℝ) : deriv H z = deriv bSharp (R * z) := by
    have hD := congrFun (deriv_normalizedHeight (hb0 ▸ hR.ne') hDiff) z
    rw [hb0, zero_add] at hD
    exact hD
  have h2 (z : ℝ) : deriv (deriv H) z = R * deriv (deriv bSharp) (R * z) := by
    have hD := second_deriv_normalizedHeight (hb0 ▸ hR.ne') hDiff hDiff1 z
    rw [hb0, zero_add] at hD
    exact hD
  have h3 (z : ℝ) : normalFactor H z = normalFactor bSharp (R * z) := by
    simp [normalFactor, h1 z]
  have h4 (z : ℝ) : graphCurvature bSharp (R * z) = R⁻¹ * graphCurvature H z := by
    have hB : bSharp (R * z) = R * H z := by
      dsimp only [H]
      rw [normalizedHeight_eq_mul hb0, mul_div_cancel₀ _ hR.ne']
    rw [graphCurvature, graphCurvature, hB, h3 z, h2 z]
    field_simp [hR.ne']
  exact ⟨h1, h2, h3, h4⟩

private theorem backgroundStrain_scale {R : ℝ} (hR : R ≠ 0) (T : ℝ) :
    backgroundStrain 1 (T / R) = R * backgroundStrain R T := by
  unfold backgroundStrain
  field_simp [hR]

private theorem stretchingGradient_scale {R : ℝ} (hR : R ≠ 0) (e : ℝ) :
    R⁻¹ • stretchingGradient (R * e) = stretchingGradient e := by
  ext v i
  simp [stretchingGradient_apply, stretchingRate]
  split_ifs <;> field_simp [hR]

private theorem stretchingGradient_scale_inv {R : ℝ} (hR : R ≠ 0) (e : ℝ) :
    R • stretchingGradient e = stretchingGradient (R * e) := by
  rw [← stretchingGradient_scale hR e, smul_smul, mul_inv_cancel₀ hR, one_smul]

private theorem stretchingPressure_scale {R : ℝ} (hR : R ≠ 0) (T : ℝ) :
    R⁻¹ * stretchingPressure 1 (backgroundStrain 1 (T / R)) =
      stretchingPressure R (backgroundStrain R T) := by
  rw [backgroundStrain_scale hR]
  unfold stretchingPressure
  field_simp [hR]

private theorem graphTube_dilation_preimage {R : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ} (hb0 : bSharp 0 = R) :
    let F := dilation (0 : Cartesian) R hR.ne'
    F ⁻¹' graphTube bSharp = graphTube (normalizedHeight bSharp 0) := by
  intro F
  ext y
  have hF0 : (F y) 0 = R * y 0 := by simp [F, dilation_apply]
  have hF1 : (F y) 1 = R * y 1 := by simp [F, dilation_apply]
  have hF2 : (F y) 2 = R * y 2 := by simp [F, dilation_apply]
  rw [Set.mem_preimage]
  change ‖WithLp.toLp 2 ![(F y) 0, (F y) 1]‖ < bSharp ((F y) 2) ↔
    ‖WithLp.toLp 2 ![y 0, y 1]‖ < bSharp (0 + bSharp 0 * y 2) / bSharp 0
  rw [hF0, hF1, hF2]
  have hTr : WithLp.toLp 2 ![R * y 0, R * y 1] = R • WithLp.toLp 2 ![y 0, y 1] := by
    ext i; fin_cases i <;> simp
  rw [hTr, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hb0, zero_add]
  exact (lt_div_iff₀' hR).symm

private theorem graphTube_dilation_inv_preimage {R : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ} (hb0 : bSharp 0 = R) :
    let G := dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne'
    G ⁻¹' graphTube (normalizedHeight bSharp 0) = graphTube bSharp := by
  intro G
  let F := dilation (0 : Cartesian) R hR.ne'
  have hInv : G = F.symm := by
    ext x i; simp [G, F, dilation_symm_apply, dilation_apply]
  rw [hInv, ← graphTube_dilation_preimage hR hb0]
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, F.apply_symm_apply]

private theorem rampSlab_dilation_preimage {R a b' : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ} (hb0 : bSharp 0 = R) :
    let G := dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne'
    G ⁻¹' rampSlab (normalizedHeight bSharp 0) (Icc (a / R) (b' / R)) = rampSlab bSharp (Icc a b') := by
  intro G
  let F := dilation (0 : Cartesian) R hR.ne'
  have hInv : G = F.symm := by
    ext x i; simp [G, F, dilation_symm_apply, dilation_apply]
  ext x
  have h2 : (G x) 2 = R⁻¹ * x 2 := by simp [G, dilation_apply]
  have hTube : G x ∈ graphTube (normalizedHeight bSharp 0) ↔ x ∈ graphTube bSharp := by
    have := graphTube_dilation_inv_preimage hR hb0 (bSharp := bSharp)
    exact Set.ext_iff.mp this x
  have hAx : (G x) 2 ∈ Icc (a / R) (b' / R) ↔ x 2 ∈ Icc a b' := by
    rw [h2, mem_Icc, mem_Icc, inv_mul_eq_div, div_le_div_iff₀ hR hR,
      div_le_div_iff₀ hR hR, mul_le_mul_iff_left₀ hR, mul_le_mul_iff_left₀ hR]
  exact and_congr hAx hTube

private theorem isTubeTest_dilate {R : ℝ} (hR : 0 < R) {φ : Cartesian → Cartesian}
    (hφ : IsTubeTest φ) : IsTubeTest (fun y : Cartesian => φ (R • y)) := by
  refine ⟨hφ.1.comp (contDiff_id.const_smul R), ?_⟩
  obtain ⟨N, hN⟩ := hφ.2
  refine ⟨|N| / R, fun y hy => hN (R • y) ?_⟩
  change N ≤ |(R • y) 2|
  have hmul : |(R • y) 2| = R * |y 2| := by
    change |R * y 2| = R * |y 2|
    rw [abs_mul, abs_of_pos hR]
  rw [hmul]
  exact (le_abs_self N).trans ((div_le_iff₀' hR).mp hy)

private theorem isTubeTest_dilate_inv {R : ℝ} (hR : 0 < R) {ψ : Cartesian → Cartesian}
    (hψ : IsTubeTest ψ) : IsTubeTest (fun x : Cartesian => ψ (R⁻¹ • x)) := by
  simpa only using isTubeTest_dilate (inv_pos.mpr hR) hψ

private theorem capillaryWallPairing_scale {R : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ}
    (hbSharp : ContDiff ℝ 2 bSharp) (hb0 : bSharp 0 = R) (φ : Cartesian → Cartesian) :
    capillaryWallPairing bSharp φ = R * capillaryWallPairing (normalizedHeight bSharp 0) (fun y => φ (R • y)) := by
  let H := normalizedHeight bSharp 0
  obtain ⟨hD1, _, hNF, hCurv⟩ := scaled_height_derivatives hR hbSharp hb0
  unfold capillaryWallPairing
  let g (z' : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    graphCurvature bSharp z' * ⟪wallNormal bSharp θ z', φ (wallParam bSharp θ z')⟫_ℝ * (bSharp z' * normalFactor bSharp z')
  have hChange : (∫ z' : ℝ, g z') = R * ∫ z : ℝ, g (R * z) := by
    have hComp := Measure.integral_comp_mul_left g R
    rw [abs_of_pos (inv_pos.mpr hR), smul_eq_mul] at hComp
    calc
      ∫ z' : ℝ, g z' = R * (R⁻¹ * ∫ z' : ℝ, g z') := by field_simp [hR.ne']
      _ = R * ∫ z : ℝ, g (R * z) := by rw [← hComp]
  rw [hChange]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  apply intervalIntegral.integral_congr
  intro θ _
  have hB : bSharp (R * z) = R * H z := by
    dsimp only [H]
    rw [normalizedHeight_eq_mul hb0, mul_div_cancel₀ _ hR.ne']
  have hWn : wallNormal bSharp θ (R * z) = wallNormal H θ z := by
    dsimp only [H]
    ext i
    fin_cases i <;> simp [wallNormal, hNF z, hD1 z]
  have hWp : wallParam bSharp θ (R * z) = R • wallParam H θ z := by
    dsimp only [H] at hB ⊢
    ext i
    fin_cases i <;> simp [wallParam, hB] <;> ring
  dsimp only [g]
  dsimp only [H] at hCurv hWn hWp hB hNF
  rw [hCurv z, hWn, hWp, hB, ← hNF z]
  field_simp [hR.ne']

private theorem stress_dilate_apply {R p : ℝ} (A : Cartesian →L[ℝ] Cartesian) :
    stress 1 (R⁻¹ * p) (R⁻¹ • A) = R⁻¹ • stress 1 p A :=
  Lemma06DilationTraction.stress_radiusDilation R⁻¹ p A

private theorem frobeniusPairing_const_smul_left (c : ℝ) (S T : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (c • S) T = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

private theorem frobeniusPairing_const_smul_right (c : ℝ) (S T : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing S (c • T) = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, inner_smul_right, Finset.mul_sum]

private theorem integral_ball_scale {r : ℝ} (_hr : 0 < r) {R : ℝ} (hR : 0 < R)
    (f : Transverse → ℝ) :
    (∫ y' in Metric.ball (0 : Transverse) (R * r), f (R⁻¹ • y')) =
      R ^ 2 * ∫ y in Metric.ball (0 : Transverse) r, f y := by
  have hBall : R • Metric.ball (0 : Transverse) r = Metric.ball (0 : Transverse) (R * r) := by
    ext y'
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [inv_mul_eq_div, div_lt_iff₀ hR, mul_comm]
  have hs := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Transverse))
    (fun y' => f (R⁻¹ • y')) (Metric.ball (0 : Transverse) r) hR
  have hFinrank : Module.finrank ℝ Transverse = 2 := by simp [Transverse]
  rw [hBall, hFinrank, smul_eq_mul] at hs
  have hEq : (∫ y in Metric.ball (0 : Transverse) r, f y) =
      (R ^ 2)⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (R * r), f (R⁻¹ • y') := by
    calc
      ∫ y in Metric.ball (0 : Transverse) r, f y
          = ∫ x in Metric.ball (0 : Transverse) r, f (R⁻¹ • R • x) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y _
        dsimp only
        rw [inv_smul_smul₀ hR.ne']
      _ = _ := hs
  rw [hEq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]

private theorem sectionPoint_smul (R : ℝ) (y : Transverse) (z : ℝ) :
    R • sectionPoint y z = sectionPoint (R • y) (R * z) := by
  ext i; fin_cases i <;> simp [sectionPoint]

private theorem capillarySolution_forward {R T : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ}
    (hbSharp : ContDiff ℝ 2 bSharp) (hb0 : bSharp 0 = R) (hBPos : ∀ z, 0 < bSharp z)
    {u₁ : Cartesian → Cartesian} {A₁ : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    {p₁ : Cartesian → ℝ}
    (hSol : IsFixedForceSolution 1 (T / R) (normalizedHeight bSharp 0) u₁ A₁ p₁)
    (hCont : ContinuousOn u₁ (closure (graphTube (normalizedHeight bSharp 0)))) :
    let u := fun x : Cartesian => u₁ (R⁻¹ • x)
    let A := fun x : Cartesian => R⁻¹ • A₁ (R⁻¹ • x)
    let p := fun x : Cartesian => R⁻¹ * p₁ (R⁻¹ • x)
    IsFixedForceSolution R T bSharp u A p ∧ ContinuousOn u (closure (graphTube bSharp)) := by
  let H := normalizedHeight bSharp 0
  let F := dilation (0 : Cartesian) R hR.ne'
  let G := dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne'
  have hInvPos : 0 < R⁻¹ := inv_pos.mpr hR
  have hDom : G ⁻¹' graphTube H = graphTube bSharp := graphTube_dilation_inv_preimage hR hb0
  have hHOpen : IsOpen (graphTube H) :=
    isOpen_graphTube (contDiff_normalizedHeight hbSharp 0).continuous
  have hBOpen : IsOpen (graphTube bSharp) := isOpen_graphTube hbSharp.continuous
  have hMP := (dilation_quasiMeasurePreserving (0 : Cartesian) hInvPos hHOpen.measurableSet)
  rw [show normalizedDomain (0 : Cartesian) R⁻¹ hInvPos.ne' (graphTube H) = graphTube bSharp from hDom] at hMP
  let u := fun x : Cartesian => u₁ (R⁻¹ • x)
  let A := fun x : Cartesian => R⁻¹ • A₁ (R⁻¹ • x)
  let p := fun x : Cartesian => R⁻¹ * p₁ (R⁻¹ • x)
  have hGApp (x : Cartesian) : dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x = R⁻¹ • x :=
    (dilation_apply (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x).trans (add_zero _)
  have hFApp (y : Cartesian) : dilation (0 : Cartesian) R hR.ne' y = R • y :=
    (dilation_apply (0 : Cartesian) R hR.ne' y).trans (add_zero _)
  have hDomF : normalizedDomain (0 : Cartesian) R hR.ne' (graphTube bSharp) = graphTube H :=
    graphTube_dilation_preimage hR hb0
  have hStretchG : R⁻¹ • stretchingGradient (backgroundStrain 1 (T / R)) =
      stretchingGradient (backgroundStrain R T) := by
    rw [backgroundStrain_scale hR.ne', stretchingGradient_scale hR.ne']
  have hStretchP : R⁻¹ * stretchingPressure 1 (backgroundStrain 1 (T / R)) =
      stretchingPressure R (backgroundStrain R T) := stretchingPressure_scale hR.ne' T
  refine ⟨?_, ?_⟩
  · refine
      { straight := ?_
        weakGradient := ?_
        locallyH1 := ?_
        strainL2 := ?_
        pressureL2 := ?_
        divergenceFree := ?_
        axisymmetric := ?_
        swirlFree := ?_
        weakTraction := ?_
        centralMean := ?_
        force := ?_ }
    · obtain ⟨N, hN⟩ := hSol.straight
      refine ⟨R * max N 0, fun z hz => ?_⟩
      have hz' : max N 0 ≤ |R⁻¹ * z| := by
        rw [abs_mul, abs_of_pos hInvPos]
        exact (le_inv_mul_iff₀ hR).mpr (by simpa only [mul_comm] using hz)
      have hH1 : H (R⁻¹ * z) = 1 := hN (R⁻¹ * z) ((le_max_left N 0).trans hz')
      have hBz : bSharp z = R * H (R⁻¹ * z) := by
        rw [show H (R⁻¹ * z) = normalizedHeight bSharp 0 (R⁻¹ * z) from rfl,
          normalizedHeight_eq_mul hb0, mul_inv_cancel_left₀ hR.ne', mul_div_cancel₀ _ hR.ne']
      rw [hBz, hH1, mul_one]
    · have hWD := weakDerivative_dilation (0 : Cartesian) hInvPos hHOpen.measurableSet hSol.weakGradient
      rw [show normalizedDomain (0 : Cartesian) R⁻¹ hInvPos.ne' (graphTube H) = graphTube bSharp from hDom] at hWD
      simpa only [Function.comp_def, hGApp] using hWD
    · intro a b'
      have hSubDom : normalizedDomain (0 : Cartesian) R⁻¹ hInvPos.ne'
          (rampSlab H (Icc (a / R) (b' / R))) = rampSlab bSharp (Icc a b') :=
        rampSlab_dilation_preimage hR hb0
      have hMeas : MeasurableSet (rampSlab H (Icc (a / R) (b' / R))) :=
        measurableSet_rampSlab (contDiff_normalizedHeight hbSharp 0).continuous.measurable
          measurableSet_Icc
      obtain ⟨hu1, hA1⟩ := hSol.locallyH1 (a / R) (b' / R)
      refine ⟨?_, ?_⟩
      · have hM := memLp_comp_dilation (0 : Cartesian) hInvPos hMeas hu1
        rw [hSubDom] at hM
        simpa only [Function.comp_def, hGApp] using hM
      · have hM := memLp_comp_dilation (0 : Cartesian) hInvPos hMeas hA1
        rw [hSubDom] at hM
        have hM0 : MemLp (fun x => A₁ (R⁻¹ • x)) 2 (volume.restrict (rampSlab bSharp (Icc a b'))) := by
          simpa only [Function.comp_def, hGApp] using hM
        exact hM0.const_smul R⁻¹
    · have hM := (memLp_comp_dilation (0 : Cartesian) hInvPos hHOpen.measurableSet hSol.strainL2).const_smul R⁻¹
      rw [show normalizedDomain (0 : Cartesian) R⁻¹ hInvPos.ne' (graphTube H) = graphTube bSharp from hDom] at hM
      refine hM.ae_eq (Eventually.of_forall fun x => ?_)
      change R⁻¹ • strain (A₁ (G x) - stretchingGradient (backgroundStrain 1 (T / R))) =
        strain (R⁻¹ • A₁ (R⁻¹ • x) - stretchingGradient (backgroundStrain R T))
      rw [hGApp x, ← hStretchG, ← strain_smul, smul_sub]
    · have hM := (memLp_comp_dilation (0 : Cartesian) hInvPos hHOpen.measurableSet hSol.pressureL2).const_mul R⁻¹
      rw [show normalizedDomain (0 : Cartesian) R⁻¹ hInvPos.ne' (graphTube H) = graphTube bSharp from hDom] at hM
      refine hM.ae_eq (Eventually.of_forall fun x => ?_)
      change R⁻¹ * (p₁ (G x) - stretchingPressure 1 (backgroundStrain 1 (T / R))) =
        R⁻¹ * p₁ (R⁻¹ • x) - stretchingPressure R (backgroundStrain R T)
      rw [hGApp x, ← hStretchP, mul_sub]
    · filter_upwards [hMP.ae hSol.divergenceFree] with x hx
      rw [show R⁻¹ • A₁ (R⁻¹ • x) = R⁻¹ • A₁ (G x) by rw [hGApp], divergenceOf_smul, hx, mul_zero]
    · intro φ
      filter_upwards [hMP.ae (hSol.axisymmetric φ)] with x hx
      have hRot : R⁻¹ • rotateCartesian φ x = rotateCartesian φ (R⁻¹ • x) := by
        ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      rw [hRot, ← hGApp]
      exact hx
    · filter_upwards [hMP.ae hSol.swirlFree] with x hx
      change -x 1 * (u₁ (R⁻¹ • x)) 0 + x 0 * (u₁ (R⁻¹ • x)) 1 = 0
      have hx' := hx
      change -((dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x) 1) *
          (u₁ (dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x)) 0 +
        (dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x) 0 *
          (u₁ (dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' x)) 1 = 0 at hx'
      rw [hGApp x] at hx'
      have hEq : -x 1 * (u₁ (R⁻¹ • x)) 0 + x 0 * (u₁ (R⁻¹ • x)) 1 =
          R * (-(R⁻¹ * x 1) * (u₁ (R⁻¹ • x)) 0 + (R⁻¹ * x 0) * (u₁ (R⁻¹ • x)) 1) := by
        field_simp [hR.ne']
      rw [hEq, show (-(R⁻¹ * x 1) * (u₁ (R⁻¹ • x)) 0 + (R⁻¹ * x 0) * (u₁ (R⁻¹ • x)) 1) =
        (-(R⁻¹ • x) 1 * (u₁ (R⁻¹ • x)) 0 + (R⁻¹ • x) 0 * (u₁ (R⁻¹ • x)) 1) by rfl, hx', mul_zero]
    · intro φ hφ
      let ψ : Cartesian → Cartesian := fun y => φ (R • y)
      have hψ : IsTubeTest ψ := isTubeTest_dilate hR hφ
      have hDeriv (y : Cartesian) : fderiv ℝ ψ y = R • fderiv ℝ φ (R • y) := by
        have hd : HasFDerivAt ψ ((fderiv ℝ φ (R • y)).comp
            (R • ContinuousLinearMap.id ℝ Cartesian)) y :=
          ((hφ.1.differentiable (by norm_num) (R • y)).hasFDerivAt).comp y
            ((hasFDerivAt_id y).const_smul R)
        rw [hd.fderiv]
        ext v; simp
      have hInt :
          (∫ x in graphTube bSharp, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
            R * ∫ y in graphTube H, frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ ψ y) := by
        have hDil := integral_dilation_on hBOpen.measurableSet 0 hR
          (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x))
        rw [hDomF] at hDil
        simp only [hFApp] at hDil
        have hDil' :
            (∫ x in graphTube bSharp, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
              R ^ 3 * ∫ y in graphTube H,
                frobeniusPairing (stress 1 (p (R • y)) (A (R • y))) (fderiv ℝ φ (R • y)) := by
          rw [hDil]
          field_simp [hR.ne']
        rw [hDil', ← integral_const_mul (R ^ 3), ← integral_const_mul R]
        apply integral_congr_ae
        filter_upwards with y
        have hp : p (R • y) = R⁻¹ * p₁ y := by simp [p, smul_smul, inv_mul_cancel₀ hR.ne']
        have hA : A (R • y) = R⁻¹ • A₁ y := by simp [A, smul_smul, inv_mul_cancel₀ hR.ne']
        have hDf : fderiv ℝ φ (R • y) = R⁻¹ • fderiv ℝ ψ y := by
          rw [hDeriv y, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
        rw [hp, hA, hDf, stress_dilate_apply, frobeniusPairing_const_smul_left,
          frobeniusPairing_const_smul_right]
        field_simp [hR.ne']
      rw [hInt, hSol.weakTraction ψ hψ, capillaryWallPairing_scale hR hbSharp hb0 φ]
      ring
    · obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol.centralMean
      refine ⟨fun z' => m (R⁻¹ * z'), hmCont.comp (continuous_const.mul continuous_id),
        by simpa only [mul_zero] using hmZero, ?_⟩
      have hCompZ : Measure.QuasiMeasurePreserving (fun z' : ℝ => R⁻¹ * z') volume volume :=
        quasiMeasurePreserving_mul_left hInvPos.ne'
      filter_upwards [hCompZ.ae hmAE] with z' hz'
      have hB : bSharp z' = R * H (R⁻¹ * z') := by
        rw [show H (R⁻¹ * z') = normalizedHeight bSharp 0 (R⁻¹ * z') from rfl,
          normalizedHeight_eq_mul hb0, mul_inv_cancel_left₀ hR.ne', mul_div_cancel₀ _ hR.ne']
      have hHPos : 0 < H (R⁻¹ * z') :=
        pos_of_mul_pos_right (hB ▸ hBPos z') hR.le
      have hSec : sectionMean bSharp u z' = sectionMean H u₁ (R⁻¹ * z') := by
        unfold sectionMean
        rw [hB]
        have hEqInt : (∫ y' in Metric.ball (0 : Transverse) (R * H (R⁻¹ * z')), u (sectionPoint y' z') 2) =
            R ^ 2 * ∫ y in Metric.ball (0 : Transverse) (H (R⁻¹ * z')), u₁ (sectionPoint y (R⁻¹ * z')) 2 := by
          have hBall := integral_ball_scale hHPos hR (fun y : Transverse => u₁ (sectionPoint y (R⁻¹ * z')) 2)
          rw [← hBall]
          apply setIntegral_congr_fun measurableSet_ball
          intro y' _
          change u₁ (R⁻¹ • sectionPoint y' z') 2 = u₁ (sectionPoint (R⁻¹ • y') (R⁻¹ * z')) 2
          rw [sectionPoint_smul]
        rw [hEqInt, mul_pow, show Real.pi * (R ^ 2 * H (R⁻¹ * z') ^ 2) =
          R ^ 2 * (Real.pi * H (R⁻¹ * z') ^ 2) by ring,
          mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
      exact hSec.trans hz'
    · have hCompZ : Measure.QuasiMeasurePreserving (fun z' : ℝ => R⁻¹ * z') volume volume :=
        quasiMeasurePreserving_mul_left hInvPos.ne'
      obtain ⟨_, _, hNF, _⟩ := scaled_height_derivatives hR hbSharp hb0
      filter_upwards [hCompZ.ae hSol.force] with z' hz'
      have hB : bSharp z' = R * H (R⁻¹ * z') := by
        rw [show H (R⁻¹ * z') = normalizedHeight bSharp 0 (R⁻¹ * z') from rfl,
          normalizedHeight_eq_mul hb0, mul_inv_cancel_left₀ hR.ne', mul_div_cancel₀ _ hR.ne']
      have hHPos : 0 < H (R⁻¹ * z') :=
        pos_of_mul_pos_right (hB ▸ hBPos z') hR.le
      have hNF' : normalFactor bSharp z' = normalFactor H (R⁻¹ * z') := by
        simpa only [mul_inv_cancel_left₀ hR.ne'] using (hNF (R⁻¹ * z')).symm
      have hStressInt :
          (∫ y' in Metric.ball (0 : Transverse) (bSharp z'), stressColumn p A (sectionPoint y' z') 2) =
            R * ∫ y in Metric.ball (0 : Transverse) (H (R⁻¹ * z')),
              stressColumn p₁ A₁ (sectionPoint y (R⁻¹ * z')) 2 := by
        rw [hB]
        have hCol (y : Transverse) :
            stressColumn p A (sectionPoint y z') 2 =
              R⁻¹ * stressColumn p₁ A₁ (sectionPoint (R⁻¹ • y) (R⁻¹ * z')) 2 := by
          unfold stressColumn
          have hPt : R⁻¹ • sectionPoint y z' = sectionPoint (R⁻¹ • y) (R⁻¹ * z') :=
            sectionPoint_smul R⁻¹ y z'
          change stress 1 (R⁻¹ * p₁ (R⁻¹ • sectionPoint y z'))
            (R⁻¹ • A₁ (R⁻¹ • sectionPoint y z')) (EuclideanSpace.single 2 1) 2 = _
          rw [hPt, stress_dilate_apply, smul_apply, PiLp.smul_apply, smul_eq_mul]
        have hEqInt :
            (∫ y' in Metric.ball (0 : Transverse) (R * H (R⁻¹ * z')),
                stressColumn p A (sectionPoint y' z') 2) =
              R⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (R * H (R⁻¹ * z')),
                stressColumn p₁ A₁ (sectionPoint (R⁻¹ • y') (R⁻¹ * z')) 2 := by
          rw [← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_ball
          intro y' _
          exact hCol y'
        have hPow : R⁻¹ * R ^ 2 = R := by field_simp [hR.ne']
        rw [hEqInt, integral_ball_scale hHPos hR
          (fun y : Transverse => stressColumn p₁ A₁ (sectionPoint y (R⁻¹ * z')) 2),
          ← mul_assoc, hPow]
      rw [hStressInt, hB, hNF']
      have hScaled :
          R * (∫ y in Metric.ball (0 : Transverse) (H (R⁻¹ * z')),
            stressColumn p₁ A₁ (sectionPoint y (R⁻¹ * z')) 2) +
          2 * Real.pi * (R * H (R⁻¹ * z') / normalFactor H (R⁻¹ * z')) =
          R * ((∫ y in Metric.ball (0 : Transverse) (H (R⁻¹ * z')),
            stressColumn p₁ A₁ (sectionPoint y (R⁻¹ * z')) 2) +
            2 * Real.pi * (H (R⁻¹ * z') / normalFactor H (R⁻¹ * z'))) := by ring
      rw [hScaled, hz']
      field_simp [hR.ne']
  · have hMaps : MapsTo (fun x : Cartesian => R⁻¹ • x) (closure (graphTube bSharp)) (closure (graphTube H)) := by
      intro x hx
      dsimp only
      rw [← hGApp x]
      have hImg : G '' graphTube bSharp = graphTube H := by
        rw [← hDom]
        exact G.toEquiv.image_preimage (graphTube H)
      have := mem_image_of_mem G hx
      rw [G.image_closure, hImg] at this
      exact this
    exact hCont.comp (continuous_const_smul R⁻¹).continuousOn hMaps

private theorem capillarySolution_backward {R T : ℝ} (hR : 0 < R) {bSharp : ℝ → ℝ}
    (hbSharp : ContDiff ℝ 2 bSharp) (hb0 : bSharp 0 = R) (hBPos : ∀ z, 0 < bSharp z)
    {u : Cartesian → Cartesian} {A : Cartesian → (Cartesian →L[ℝ] Cartesian)} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R T bSharp u A p) :
    let H := normalizedHeight bSharp 0
    let u₁ := fun y : Cartesian => u (R • y)
    let A₁ := fun y : Cartesian => R • A (R • y)
    let p₁ := fun y : Cartesian => R * p (R • y)
    IsCapillarySolution 1 (T / R) H u₁ A₁ p₁ := by
  let H := normalizedHeight bSharp 0
  let F := dilation (0 : Cartesian) R hR.ne'
  have hDomF : normalizedDomain (0 : Cartesian) R hR.ne' (graphTube bSharp) = graphTube H :=
    graphTube_dilation_preimage hR hb0
  have hFApp (y : Cartesian) : dilation (0 : Cartesian) R hR.ne' y = R • y :=
    (dilation_apply (0 : Cartesian) R hR.ne' y).trans (add_zero _)
  have hBOpen : IsOpen (graphTube bSharp) := isOpen_graphTube hbSharp.continuous
  have hHOpen : IsOpen (graphTube H) := isOpen_graphTube (contDiff_normalizedHeight hbSharp 0).continuous
  have hMPF := dilation_quasiMeasurePreserving (0 : Cartesian) hR hBOpen.measurableSet
  rw [hDomF] at hMPF
  have hStretchG : R • stretchingGradient (backgroundStrain R T) =
      stretchingGradient (backgroundStrain 1 (T / R)) := by
    rw [backgroundStrain_scale hR.ne', stretchingGradient_scale_inv hR.ne']
  have hStretchP : R * stretchingPressure R (backgroundStrain R T) =
      stretchingPressure 1 (backgroundStrain 1 (T / R)) := by
    rw [← stretchingPressure_scale hR.ne' T, mul_inv_cancel_left₀ hR.ne']
  refine
    { straight := ?_
      weakGradient := ?_
      locallyH1 := ?_
      strainL2 := ?_
      pressureL2 := ?_
      divergenceFree := ?_
      axisymmetric := ?_
      swirlFree := ?_
      weakTraction := ?_
      centralMean := ?_ }
  · obtain ⟨N, hN⟩ := hSol.straight
    refine ⟨R⁻¹ * max N 0, fun z hz => ?_⟩
    have hz' : max N 0 ≤ |R * z| := by
      rw [abs_mul, abs_of_pos hR]
      exact (inv_mul_le_iff₀ hR).mp hz
    have hBz : bSharp (R * z) = R := hN (R * z) ((le_max_left N 0).trans hz')
    rw [normalizedHeight_eq_mul hb0, hBz, div_self hR.ne']
  · have hWD := weakDerivative_dilation (0 : Cartesian) hR hBOpen.measurableSet hSol.weakGradient
    rw [hDomF] at hWD
    simpa only [Function.comp_def, hFApp] using hWD
  · intro a b'
    have hSubDom : normalizedDomain (0 : Cartesian) R hR.ne' (rampSlab bSharp (Icc (R * a) (R * b'))) =
        rampSlab H (Icc a b') := by
      have hInv := rampSlab_dilation_preimage hR hb0 (a := R * a) (b' := R * b') (bSharp := bSharp)
      rw [mul_div_cancel_left₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne'] at hInv
      ext y
      rw [← hInv]
      simp [normalizedDomain, dilation_apply, inv_smul_smul₀ hR.ne']
      rfl
    have hMeas : MeasurableSet (rampSlab bSharp (Icc (R * a) (R * b'))) :=
      measurableSet_rampSlab hbSharp.continuous.measurable measurableSet_Icc
    obtain ⟨hu, hA⟩ := hSol.locallyH1 (R * a) (R * b')
    refine ⟨?_, ?_⟩
    · have hM := memLp_comp_dilation (0 : Cartesian) hR hMeas hu
      rw [hSubDom] at hM
      simpa only [Function.comp_def, hFApp] using hM
    · have hM := memLp_comp_dilation (0 : Cartesian) hR hMeas hA
      rw [hSubDom] at hM
      have hM0 : MemLp (fun y => A (R • y)) 2 (volume.restrict (rampSlab H (Icc a b'))) := by
        simpa only [Function.comp_def, hFApp] using hM
      exact hM0.const_smul R
  · have hM := (memLp_comp_dilation (0 : Cartesian) hR hBOpen.measurableSet hSol.strainL2).const_smul R
    rw [hDomF] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change R • strain (A (F y) - stretchingGradient (backgroundStrain R T)) =
      strain (R • A (R • y) - stretchingGradient (backgroundStrain 1 (T / R)))
    rw [hFApp y, ← hStretchG, ← strain_smul, smul_sub]
  · have hM := (memLp_comp_dilation (0 : Cartesian) hR hBOpen.measurableSet hSol.pressureL2).const_mul R
    rw [hDomF] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change R * (p (F y) - stretchingPressure R (backgroundStrain R T)) =
      R * p (R • y) - stretchingPressure 1 (backgroundStrain 1 (T / R))
    rw [hFApp y, ← hStretchP, mul_sub]
  · filter_upwards [hMPF.ae hSol.divergenceFree] with y hy
    rw [show R • A (R • y) = R • A (F y) by rw [hFApp], divergenceOf_smul, hy, mul_zero]
  · intro φ
    filter_upwards [hMPF.ae (hSol.axisymmetric φ)] with y hy
    have hRot : R • rotateCartesian φ y = rotateCartesian φ (R • y) := by
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    rw [hRot, ← hFApp]
    exact hy
  · filter_upwards [hMPF.ae hSol.swirlFree] with y hy
    change -y 1 * (u (R • y)) 0 + y 0 * (u (R • y)) 1 = 0
    have hy' := hy
    change -((dilation (0 : Cartesian) R hR.ne' y) 1) * (u (dilation (0 : Cartesian) R hR.ne' y)) 0 +
      (dilation (0 : Cartesian) R hR.ne' y) 0 * (u (dilation (0 : Cartesian) R hR.ne' y)) 1 = 0 at hy'
    rw [hFApp y] at hy'
    have hEq : -y 1 * (u (R • y)) 0 + y 0 * (u (R • y)) 1 =
        R⁻¹ * (-(R * y 1) * (u (R • y)) 0 + (R * y 0) * (u (R • y)) 1) := by
      field_simp [hR.ne']
    rw [hEq, show (-(R * y 1) * (u (R • y)) 0 + (R * y 0) * (u (R • y)) 1) =
      (-(R • y) 1 * (u (R • y)) 0 + (R • y) 0 * (u (R • y)) 1) by rfl, hy', mul_zero]
  · intro ψ hψ
    let φ : Cartesian → Cartesian := fun x => ψ (R⁻¹ • x)
    have hφ : IsTubeTest φ := isTubeTest_dilate_inv hR hψ
    have hPsi (y : Cartesian) : ψ y = φ (R • y) := by
      simp [φ, smul_smul, inv_mul_cancel₀ hR.ne']
    have hDeriv (y : Cartesian) : fderiv ℝ ψ y = R • fderiv ℝ φ (R • y) := by
      have hd : HasFDerivAt ψ ((fderiv ℝ φ (R • y)).comp
          (R • ContinuousLinearMap.id ℝ Cartesian)) y :=
        (((hφ.1.differentiable (by norm_num) (R • y)).hasFDerivAt).comp y
          ((hasFDerivAt_id y).const_smul R)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => hPsi z)
      rw [hd.fderiv]
      ext v; simp
    have hDil := integral_dilation_on hBOpen.measurableSet 0 hR
      (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x))
    rw [hDomF] at hDil
    have hInt :
        (∫ y in graphTube H, frobeniusPairing (stress 1 (R * p (R • y)) (R • A (R • y)))
            (fderiv ℝ ψ y)) =
          R⁻¹ * ∫ x in graphTube bSharp, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
      have hL :
          (∫ y in graphTube H, frobeniusPairing (stress 1 (R * p (R • y)) (R • A (R • y)))
              (fderiv ℝ ψ y)) =
            R ^ 2 * ∫ y in graphTube H,
              frobeniusPairing (stress 1 (p (F y)) (A (F y))) (fderiv ℝ φ (F y)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [Lemma06DilationTraction.stress_radiusDilation, frobeniusPairing_const_smul_left,
          hDeriv y, frobeniusPairing_const_smul_right, hFApp]
        ring
      rw [hL, hDil]
      field_simp [hR.ne']
    rw [hInt, hSol.weakTraction φ hφ]
    have hWall := capillaryWallPairing_scale hR hbSharp hb0 φ
    have hWallPsi : capillaryWallPairing H (fun y => φ (R • y)) = capillaryWallPairing H ψ := by
      congr 1; funext y; exact (hPsi y).symm
    rw [hWallPsi] at hWall
    rw [hWall]
    field_simp [hR.ne']
    rfl
  · obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol.centralMean
    refine ⟨fun z => m (R * z), hmCont.comp (continuous_const.mul continuous_id),
      by simpa only [mul_zero] using hmZero, ?_⟩
    have hCompZ : Measure.QuasiMeasurePreserving (fun z : ℝ => R * z) volume volume :=
      quasiMeasurePreserving_mul_left hR.ne'
    filter_upwards [hCompZ.ae hmAE] with z hz
    have hB : bSharp (R * z) = R * H z := by
      rw [show H z = normalizedHeight bSharp 0 z from rfl, normalizedHeight_eq_mul hb0,
        mul_div_cancel₀ _ hR.ne']
    have hHPos : 0 < H z := pos_of_mul_pos_right (hB ▸ hBPos (R * z)) hR.le
    have hSec : sectionMean H (fun y => u (R • y)) z = sectionMean bSharp u (R * z) := by
      unfold sectionMean
      rw [hB]
      have hEqInt :
          (∫ y' in Metric.ball (0 : Transverse) (R * H z), u (sectionPoint y' (R * z)) 2) =
            R ^ 2 * ∫ y in Metric.ball (0 : Transverse) (H z), u (R • sectionPoint y z) 2 := by
        have hBall := integral_ball_scale hHPos hR (fun y : Transverse => u (R • sectionPoint y z) 2)
        rw [← hBall]
        apply setIntegral_congr_fun measurableSet_ball
        intro y' _
        dsimp only
        rw [sectionPoint_smul, smul_inv_smul₀ hR.ne']
      rw [hEqInt, mul_pow, show Real.pi * (R ^ 2 * H z ^ 2) = R ^ 2 * (Real.pi * H z ^ 2) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
    exact hSec.trans hz

/-- Existence, continuity up to the wall, fixed-force property, and `L²` strain bound for
`WindowSetting.fixedForceVelocity (b 0) T (localizedRadius M b)` from B.1 and C.3. -/
theorem exists_regularFixedForceSolution_of_inputs
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement) :
    ∃ (C_cap : ℝ) (δ_cap : ℝ), 0 ≤ C_cap ∧ 0 < δ_cap ∧ δ_cap ≤ 1 ∧
      ∀ {M ε T : ℝ} {b : ℝ → ℝ}, 20 < M → 0 < ε → M * ε ≤ δ_cap → ContDiff ℝ 4 b →
        (∀ z : ℝ, |z| ≤ M → b z ∈ Icc (1 / 2 : ℝ) 2) →
        (∀ z : ℝ, |z| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) →
        let bSharp := localizedRadius M b
        let R := b 0
        ∃ (ASharp : Cartesian → (Cartesian →L[ℝ] Cartesian)) (pSharp : Cartesian → ℝ),
          IsFixedForceSolution R T bSharp (fixedForceVelocity R T bSharp) ASharp pSharp ∧
          ContinuousOn (fixedForceVelocity R T bSharp) (closure (graphTube bSharp)) ∧
          Real.sqrt (∫ x in graphTube bSharp,
              strainDensity (ASharp x - stretchingGradient (backgroundStrain R T))) ≤
            C_cap * (1 + |T|) * M ^ ((5 : ℝ) / 2) * ε := by
  obtain ⟨C₃, hC₃, hUnit⟩ := exists_continuousOn_fixedForceSolution_unit hB1 hC3
  obtain ⟨δ_dec, hδ_dec, hDecayReg⟩ := exists_normalizedCutoff_decay_regularity
  obtain ⟨C_jet, hC_jet, hJets⟩ := exists_uniform_localizedRadiusJet_bounds
  let δ_cap : ℝ := min δ_dec (1 / 2)
  let C_cap : ℝ := 2 * C₃ * (3 : ℝ) ^ ((3 : ℝ) / 2) * 2 * (2 * C_jet)
  have hδ_pos : 0 < δ_cap := lt_min hδ_dec (by norm_num)
  have hδ_le : δ_cap ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hC_nonneg : 0 ≤ C_cap := by positivity
  refine ⟨C_cap, δ_cap, hC_nonneg, hδ_pos, hδ_le, ?_⟩
  intro M ε T b hM hε hSmall hb hRad hDeriv
  dsimp only
  let bSharp := localizedRadius M b
  let R := b 0
  have hMpos : 0 < M := by linarith only [hM]
  have hM1 : 1 ≤ M := by linarith only [hM]
  have hRMem : R ∈ Icc (1 / 2 : ℝ) 2 := hRad 0 (by simpa only [abs_zero] using hMpos.le)
  have hRpos : 0 < R := by linarith only [hRMem.1]
  have hε1 : ε ≤ 1 := by
    have : M * ε ≤ 1 := hSmall.trans hδ_le
    nlinarith only [hM, hε, this]
  have hSmallDec : M * ε ≤ δ_dec := hSmall.trans (min_le_left _ _)
  have hbSharp : ContDiff ℝ 4 bSharp := contDiff_localizedRadius M hb
  have hb0 : bSharp 0 = R := localizedRadius_zero M b
  have hBPos : ∀ z, 0 < bSharp z := fun z => by
    linarith only [(localizedRadius_bounds hMpos (fun w hw => hRad w (abs_le.mpr hw)) z).1]
  let H := normalizedHeight bSharp 0
  obtain ⟨_, hH_rad, hH_slope, hH_curv, _, _⟩ :=
    hDecayReg hM hSmallDec hb (fun z hz => hRad z hz) hDeriv
  have hH_diff3 : ContDiff ℝ 3 H :=
    (contDiff_normalizedHeight hbSharp 0).of_le (by norm_num)
  have hH_flat : ∀ y, y ∉ Icc (-(2 * M)) (2 * M) → H y = 1 := by
    intro y hy
    have hyAbs : 2 * M < |y| := by
      by_contra hle
      exact hy (abs_le.mp (not_lt.mp hle))
    have hProd : (3 / 4 : ℝ) * M ≤ |R * y| := by
      rw [abs_mul, abs_of_pos hRpos]
      have h1 : M ≤ R * |y| := by
        calc
          M = (1 / 2 : ℝ) * (2 * M) := by ring
          _ ≤ R * |y| := mul_le_mul hRMem.1 hyAbs.le (by positivity) (by positivity)
      linarith only [hMpos, h1]
    have hEq := localizedRadius_eq_center hMpos b hProd
    rw [show H y = normalizedHeight bSharp 0 y from rfl, normalizedHeight_eq_mul hb0]
    change localizedRadius M b (R * y) / R = 1
    rw [hEq, div_self hRpos.ne']
  obtain ⟨_, hJBound⟩ := hJets hM1 hε.le hε1 hb hDeriv
  let δ := 2 * C_jet * M * ε
  have hδBnd : ∀ y, |H y - 1| ≤ δ ∧ |deriv H y| ≤ δ ∧ |deriv (deriv H) y| ≤ δ := by
    intro y
    have h0 := hJBound 0 (by decide) (R * y)
    have h1 := hJBound 1 (by decide) (R * y)
    have h2 := hJBound 2 (by decide) (R * y)
    simp only [iteratedDeriv_zero] at h0
    rw [iteratedDeriv_one] at h1
    have hIt2 : iteratedDeriv 2 (fun z => bSharp z - R) (R * y) =
        deriv (deriv (fun z => bSharp z - R)) (R * y) := by
      simpa only [iteratedDeriv_one] using
        congrFun (iteratedDeriv_succ (n := 1) (f := fun z => bSharp z - R)) (R * y)
    rw [hIt2] at h2
    obtain ⟨hD1, hD2, _, _⟩ := scaled_height_derivatives hRpos (hbSharp.of_le (by norm_num)) hb0
    have hdSub1 : deriv (fun z => bSharp z - R) = deriv bSharp := by
      ext z; exact deriv_sub_const R
    have hdSub2 : deriv (deriv (fun z => bSharp z - R)) = deriv (deriv bSharp) := by
      rw [hdSub1]
    rw [hdSub1] at h1
    rw [hdSub2] at h2
    have hHy : H y - 1 = (bSharp (R * y) - R) / R := by
      rw [show H y = normalizedHeight bSharp 0 y from rfl, normalizedHeight_eq_mul hb0]
      field_simp [hRpos.ne']
    refine ⟨?_, ?_, ?_⟩
    · rw [hHy, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
      calc
        |bSharp (R * y) - R| ≤ C_jet * M * ε := h0
        _ = (2 * C_jet * M * ε) * (1 / 2) := by ring
        _ ≤ δ * R := mul_le_mul_of_nonneg_left hRMem.1 (by positivity)
    · rw [hD1 y]
      calc
        |deriv bSharp (R * y)| ≤ C_jet * M * ε := h1
        _ ≤ δ := by dsimp only [δ]; linarith only [mul_nonneg (mul_nonneg hC_jet.le hMpos.le) hε.le]
    · rw [hD2 y, abs_mul, abs_of_pos hRpos]
      exact (mul_le_mul hRMem.2 h2 (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [δ]; ring)
  obtain ⟨u₁, A₁, p₁, hSol₁, hCont₁, hUniq₁, hEng₁⟩ :=
    hUnit (2 * M) (T / R) H (by linarith only [hM]) hH_diff3 hH_rad hH_slope hH_curv hH_flat
  obtain ⟨hSolR, hContR⟩ := capillarySolution_forward hRpos (hbSharp.of_le (by norm_num)) hb0
    hBPos hSol₁ hCont₁
  have hEx : ∃ u p, IsRegularFixedForceSolution R T bSharp u p :=
    ⟨fun x => u₁ (R⁻¹ • x), fun x => R⁻¹ * p₁ (R⁻¹ • x),
      fun x => R⁻¹ • A₁ (R⁻¹ • x), hSolR, hContR⟩
  have hFF : ∃ p, IsRegularFixedForceSolution R T bSharp (fixedForceVelocity R T bSharp) p := by
    simpa only [fixedForceVelocity, dite_eq_left hEx] using hEx.choose_spec
  obtain ⟨pSharp, ASharp, hSolSharp, hContSharp⟩ := hFF
  have hBack := capillarySolution_backward hRpos (hbSharp.of_le (by norm_num)) hb0 hBPos hSolSharp
  obtain ⟨_, hA_eq, _⟩ := hUniq₁ _ _ _ hBack
  have hBOpen : IsOpen (graphTube bSharp) := isOpen_graphTube hbSharp.continuous
  have hFDom : normalizedDomain (0 : Cartesian) R hRpos.ne' (graphTube bSharp) = graphTube H :=
    graphTube_dilation_preimage hRpos hb0
  have hDil := integral_dilation_on hBOpen.measurableSet 0 hRpos
    (fun x => strainDensity (ASharp x - stretchingGradient (backgroundStrain R T)))
  rw [hFDom] at hDil
  have hEnergyEq :
      (∫ x in graphTube bSharp,
          strainDensity (ASharp x - stretchingGradient (backgroundStrain R T))) =
        R * ∫ y in graphTube H,
          strainDensity (A₁ y - stretchingGradient (backgroundStrain 1 (T / R))) := by
    have hD1 :
        (∫ x in graphTube bSharp,
            strainDensity (ASharp x - stretchingGradient (backgroundStrain R T))) =
          R ^ 3 * ∫ y in graphTube H,
            strainDensity (ASharp (R • y) - stretchingGradient (backgroundStrain R T)) := by
      simp only [dilation_apply, add_zero] at hDil
      rw [hDil]
      field_simp [hRpos.ne']
    have hD2 :
        (∫ y in graphTube H,
            strainDensity (ASharp (R • y) - stretchingGradient (backgroundStrain R T))) =
          R⁻¹ ^ 2 * ∫ y in graphTube H,
            strainDensity (A₁ y - stretchingGradient (backgroundStrain 1 (T / R))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hA_eq] with y hy
      change R • ASharp (R • y) = A₁ y at hy
      have hSub : ASharp (R • y) - stretchingGradient (backgroundStrain R T) =
          R⁻¹ • (A₁ y - stretchingGradient (backgroundStrain 1 (T / R))) := by
        rw [← hy, smul_sub, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul,
          backgroundStrain_scale hRpos.ne', stretchingGradient_scale hRpos.ne']
      rw [hSub, strainDensity_smul]
    rw [hD1, hD2]
    field_simp [hRpos.ne']
  have hEnergyBound :
      Real.sqrt (∫ x in graphTube bSharp,
          strainDensity (ASharp x - stretchingGradient (backgroundStrain R T))) ≤
        C_cap * (1 + |T|) * M ^ ((5 : ℝ) / 2) * ε := by
    have hOneM : 1 + 2 * M ≤ 3 * M := by linarith only [hM]
    have hPow : (1 + 2 * M) ^ ((3 : ℝ) / 2) ≤ (3 : ℝ) ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hMpos.le]
      exact Real.rpow_le_rpow (by positivity) hOneM (by norm_num)
    have hTR : 1 + |T / R| ≤ 2 * (1 + |T|) := by
      rw [abs_div, abs_of_pos hRpos]
      have hDiv : |T| / R ≤ 2 * |T| := by
        rw [div_le_iff₀ hRpos]
        nlinarith only [hRMem.1, abs_nonneg T]
      linarith only [hDiv]
    have hSqrtR : Real.sqrt R ≤ 2 := by
      have h4 : R ≤ 2 ^ 2 := by linarith only [hRMem.2]
      exact (Real.sqrt_le_sqrt h4).trans_eq (by norm_num)
    have hM52 : M ^ ((3 : ℝ) / 2) * M = M ^ ((5 : ℝ) / 2) := by
      conv_rhs => rw [show ((5 : ℝ) / 2) = (3 : ℝ) / 2 + 1 by norm_num]
      rw [Real.rpow_add hMpos, Real.rpow_one]
    rw [hEnergyEq, Real.sqrt_mul hRpos.le]
    have hE1 := hEng₁ δ hδBnd
    have hRhs :
        2 * (C₃ * (1 + 2 * M) ^ ((3 : ℝ) / 2) * (1 + |T / R|) * δ) ≤
          C_cap * (1 + |T|) * M ^ ((5 : ℝ) / 2) * ε := by
      have hB1 :
          C₃ * (1 + 2 * M) ^ ((3 : ℝ) / 2) * (1 + |T / R|) * δ ≤
            C₃ * ((3 : ℝ) ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2)) * (2 * (1 + |T|)) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hPow hC₃) hTR (by positivity) (by positivity)
      calc
        2 * (C₃ * (1 + 2 * M) ^ ((3 : ℝ) / 2) * (1 + |T / R|) * δ)
            ≤ 2 * (C₃ * ((3 : ℝ) ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2)) * (2 * (1 + |T|)) * δ) :=
          mul_le_mul_of_nonneg_left hB1 (by norm_num)
        _ = C_cap * (1 + |T|) * (M ^ ((3 : ℝ) / 2) * M) * ε := by
          dsimp only [C_cap, δ]
          ring
        _ = C_cap * (1 + |T|) * M ^ ((5 : ℝ) / 2) * ε := by rw [hM52]
    exact (mul_le_mul hSqrtR hE1 (Real.sqrt_nonneg _) (by norm_num)).trans hRhs
  exact ⟨ASharp, pSharp, hSolSharp, hContSharp, hEnergyBound⟩

end

end DropFormation.Manuscript.AppC.Lemma06CapillaryExistence


