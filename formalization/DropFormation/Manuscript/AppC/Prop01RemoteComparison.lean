import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppC.Lemma02
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma02KornScale
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
import DropFormation.Manuscript.AppC.Lemma06DilationTraction
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Lemma06PatchTransfer
import DropFormation.Manuscript.AppC.Lemma06WindowWeak
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01HolderRestriction
import DropFormation.Manuscript.AppC.Prop01RadialTrace
import DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity
import DropFormation.Manuscript.AppC.Prop01Statement
import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.S08.ParameterDilation

/-!
# Remote comparison estimate for the fixed-force graph velocity operator (Prop C.1(c))

For two small window perturbations `f, g : WindowPerturbation σ M` agreeing on
`Icc (a - d) (a + d)`, the corresponding regular fixed-force Stokes solutions
share the same tube geometry and capillary force on the agreement band.
Rescaling to unit cylinder radius, subtracting the solutions gives a homogeneous
equivariant Stokes pair with zero sectional force, so Lemma C.2 (`Lemma02.result`),
Lemma C.3 (`Lemma03.result`), and local B.1 Schauder regularity imply exponential
decay of the boundary velocity difference on `Icc (a - d / 2) (a + d / 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01RemoteComparison

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal InnerProductSpace Pointwise Topology
open AppA.Lemma01Dilation
open AppA.Lemma02SlabSymmetry
open AppA.Lemma03LocalMollify
open AppA.Lemma03PhysicalH1
open AppA.Lemma05Statement
open AppB.Lemma01MeanSubtraction
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01Statement
open AppB.ScreenedPressureSlab
open Lemma02DecayFromSlabs
open Lemma02Dilation
open Lemma02EnergyGeometry
open Lemma02RadiusSlab
open Lemma02RampCancellation
open Lemma02Statement
open Lemma02Stress
open Lemma02TubeDecay
open Lemma06BoundaryHolder
open Lemma06DilationTraction
open Lemma06Kinematics
open Lemma06PatchTransfer
open Lemma06WindowWeak
open Prop01GraphBoundary
open Prop01GraphChange
open Prop01HolderRestriction
open Prop01Perturbation
open Prop01RadialTrace
open Prop01RemoteGraphVelocity
open S02.Prop01Balance
open S08.ParameterDilation
open WindowSetting

noncomputable section

local notation "Tensor" => (Cartesian →L[ℝ] Cartesian)

/-! ## Section 1: Exact scaling of `IsFixedForceSolution` and `reducedGraphVelocity` -/

private theorem dilation_zero_apply {s : ℝ} (hs : s ≠ 0) (y : Cartesian) :
    dilation (0 : Cartesian) s hs y = s • y :=
  (dilation_apply (0 : Cartesian) s hs y).trans (add_zero _)

private theorem dilation_zero_inv_apply {s : ℝ} (hs : s ≠ 0) (x : Cartesian) :
    (dilation (0 : Cartesian) s hs).symm x = s⁻¹ • x := by
  simp [dilation_symm_apply]

private theorem sectionPoint_smul (s : ℝ) (y : Transverse) (z : ℝ) :
    s • sectionPoint y z = sectionPoint (s • y) (s * z) := by
  ext i
  fin_cases i <;> simp [sectionPoint]

private theorem meridianPoint_smul (s r z : ℝ) :
    s • meridianPoint r z = meridianPoint (s * r) (s * z) := by
  ext i
  fin_cases i <;> simp [meridianPoint]

private theorem frobeniusPairing_const_smul_left (c : ℝ) (S T : Tensor) :
    frobeniusPairing (c • S) T = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

private theorem frobeniusPairing_const_smul_right (c : ℝ) (S T : Tensor) :
    frobeniusPairing S (c • T) = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, inner_smul_right, Finset.mul_sum]

private theorem backgroundStrain_div {R₀ T₀ s : ℝ} (hR : R₀ ≠ 0) (hs : s ≠ 0) :
    backgroundStrain (R₀ / s) (T₀ / s) = s * backgroundStrain R₀ T₀ := by
  unfold backgroundStrain
  field_simp [hR, hs]

private theorem stretchingGradient_mul (s e : ℝ) :
    stretchingGradient (s * e) = s • stretchingGradient e := by
  ext v i
  simp [stretchingGradient_apply, stretchingRate]
  split_ifs <;> ring

private theorem stretchingPressure_div {R₀ s : ℝ} (hR : R₀ ≠ 0) (T₀ : ℝ) :
    stretchingPressure (R₀ / s) (backgroundStrain (R₀ / s) (T₀ / s)) =
      s * stretchingPressure R₀ (backgroundStrain R₀ T₀) := by
  by_cases hs : s = 0
  · subst hs; simp [stretchingPressure, backgroundStrain]
  rw [backgroundStrain_div hR hs]
  unfold stretchingPressure
  field_simp [hR, hs]

private theorem scaled_height_derivatives {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    let H : ℝ → ℝ := fun ζ => g (s * ζ) / s
    (∀ ζ, deriv H ζ = deriv g (s * ζ)) ∧
    (∀ ζ, deriv (deriv H) ζ = s * deriv (deriv g) (s * ζ)) ∧
    (∀ ζ, normalFactor H ζ = normalFactor g (s * ζ)) ∧
    (∀ ζ, graphCurvature g (s * ζ) = s⁻¹ * graphCurvature H ζ) := by
  intro H
  have hDiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDiff1 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable one_ne_zero
  have hD1 : ∀ ζ, deriv H ζ = deriv g (s * ζ) := fun ζ => by
    have hMul : HasDerivAt (fun t : ℝ => s * t) s ζ := by
      simpa using (hasDerivAt_id ζ).const_mul s
    have hComp : HasDerivAt (fun t => g (s * t)) (deriv g (s * ζ) * s) ζ :=
      (hDiff (s * ζ)).hasDerivAt.comp ζ hMul
    have hDiv : HasDerivAt H ((deriv g (s * ζ) * s) / s) ζ := hComp.div_const s
    rw [hDiv.deriv, mul_div_cancel_right₀ _ hs.ne']
  have hD2 : ∀ ζ, deriv (deriv H) ζ = s * deriv (deriv g) (s * ζ) := fun ζ => by
    have hEq : deriv H = fun t => deriv g (s * t) := funext hD1
    rw [hEq]
    have hMul : HasDerivAt (fun t : ℝ => s * t) s ζ := by
      simpa using (hasDerivAt_id ζ).const_mul s
    have hComp : HasDerivAt (fun t => deriv g (s * t)) (deriv (deriv g) (s * ζ) * s) ζ :=
      (hDiff1 (s * ζ)).hasDerivAt.comp ζ hMul
    rw [hComp.deriv, mul_comm]
  have hNF : ∀ ζ, normalFactor H ζ = normalFactor g (s * ζ) := fun ζ => by
    simp [normalFactor, hD1 ζ]
  have hCurv : ∀ ζ, graphCurvature g (s * ζ) = s⁻¹ * graphCurvature H ζ := fun ζ => by
    have hG : g (s * ζ) = s * H ζ := (mul_div_cancel₀ _ hs.ne').symm
    rw [graphCurvature, graphCurvature, hG, hNF ζ, hD2 ζ]
    field_simp [hs.ne']
  exact ⟨hD1, hD2, hNF, hCurv⟩

private theorem graphTube_dilation_preimage {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    let F := dilation (0 : Cartesian) s hs.ne'
    let H : ℝ → ℝ := fun ζ => g (s * ζ) / s
    F ⁻¹' graphTube g = graphTube H := by
  intro F H
  ext y
  have hF0 : (F y) 0 = s * y 0 := by simp [F, dilation_apply]
  have hF1 : (F y) 1 = s * y 1 := by simp [F, dilation_apply]
  have hF2 : (F y) 2 = s * y 2 := by simp [F, dilation_apply]
  rw [Set.mem_preimage]
  change ‖WithLp.toLp 2 ![(F y) 0, (F y) 1]‖ < g ((F y) 2) ↔
    ‖WithLp.toLp 2 ![y 0, y 1]‖ < H (y 2)
  rw [hF0, hF1, hF2]
  have hTr : WithLp.toLp 2 ![s * y 0, s * y 1] = s • WithLp.toLp 2 ![y 0, y 1] := by
    ext i; fin_cases i <;> simp
  rw [hTr, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact (lt_div_iff₀' hs).symm

private theorem rampSlab_dilation_preimage_band {s a b : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    let F := dilation (0 : Cartesian) s hs.ne'
    let H : ℝ → ℝ := fun ζ => g (s * ζ) / s
    F ⁻¹' rampSlab g (Icc (s * a) (s * b)) = rampSlab H (Icc a b) := by
  intro F H
  ext y
  have hy2 : (F y) 2 = s * y 2 := by simp [F, dilation_apply]
  have hTube : F y ∈ graphTube g ↔ y ∈ graphTube H :=
    Set.ext_iff.mp (graphTube_dilation_preimage hs g) y
  have hBand : (F y) 2 ∈ Icc (s * a) (s * b) ↔ y 2 ∈ Icc a b := by
    rw [hy2, mem_Icc, mem_Icc, mul_le_mul_iff_right₀ hs, mul_le_mul_iff_right₀ hs]
  exact and_congr hBand hTube

private theorem isTubeTest_dilate {s : ℝ} (hs : 0 < s) {ψ : Cartesian → Cartesian}
    (hψ : IsTubeTest ψ) : IsTubeTest (fun x : Cartesian => ψ (s⁻¹ • x)) := by
  refine ⟨hψ.1.comp (contDiff_id.const_smul s⁻¹), ?_⟩
  obtain ⟨N, hN⟩ := hψ.2
  refine ⟨s * max N 0, fun x hx => hN (s⁻¹ • x) ?_⟩
  change N ≤ |(s⁻¹ • x) 2|
  have hmul : |(s⁻¹ • x) 2| = s⁻¹ * |x 2| := by
    change |s⁻¹ * x 2| = s⁻¹ * |x 2|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
  rw [hmul]
  have hInv : max N 0 ≤ s⁻¹ * |x 2| := (le_inv_mul_iff₀ hs).mpr (by simpa only [mul_comm] using hx)
  exact (le_max_left N 0).trans hInv

private theorem capillaryWallPairing_scale {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (φ : Cartesian → Cartesian) :
    capillaryWallPairing g φ =
      s * capillaryWallPairing (fun ζ => g (s * ζ) / s) (fun y => φ (s • y)) := by
  let H : ℝ → ℝ := fun ζ => g (s * ζ) / s
  change capillaryWallPairing g φ = s * capillaryWallPairing H (fun y => φ (s • y))
  obtain ⟨hD1, _, hNF, hCurv⟩ := scaled_height_derivatives hs hg
  unfold capillaryWallPairing
  let F := fun z' : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    graphCurvature g z' * ⟪wallNormal g θ z', φ (wallParam g θ z')⟫_ℝ * (g z' * normalFactor g z')
  have hChange : (∫ z' : ℝ, F z') = s * ∫ z : ℝ, F (s * z) := by
    have hComp := Measure.integral_comp_mul_left F s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hComp
    calc
      ∫ z' : ℝ, F z' = s * (s⁻¹ * ∫ z' : ℝ, F z') := by field_simp [hs.ne']
      _ = s * ∫ z : ℝ, F (s * z) := by rw [← hComp]
  rw [hChange]
  congr 1
  apply integral_congr_ae
  filter_upwards with ζ
  apply intervalIntegral.integral_congr
  intro θ _
  have hG : g (s * ζ) = s * H ζ := (mul_div_cancel₀ _ hs.ne').symm
  have hWn : wallNormal g θ (s * ζ) = wallNormal H θ ζ := by
    ext i
    fin_cases i
    · change Real.cos θ / normalFactor g (s * ζ) = Real.cos θ / normalFactor H ζ
      dsimp only [H]; rw [← hNF ζ]
    · change Real.sin θ / normalFactor g (s * ζ) = Real.sin θ / normalFactor H ζ
      dsimp only [H]; rw [← hNF ζ]
    · change -deriv g (s * ζ) / normalFactor g (s * ζ) = -deriv H ζ / normalFactor H ζ
      dsimp only [H]; rw [← hNF ζ, ← hD1 ζ]
  have hWp : wallParam g θ (s * ζ) = s • wallParam H θ ζ := by
    ext i
    fin_cases i <;> simp [wallParam, hG] <;> ring
  dsimp only [F]
  rw [hCurv ζ, hWn, hWp, hG, ← hNF ζ]
  dsimp only [H]
  field_simp [hs.ne']

private theorem integral_ball_scale {r : ℝ} (_hr : 0 < r) {s : ℝ} (hs : 0 < s) (f : Transverse → ℝ) :
    (∫ y' in Metric.ball (0 : Transverse) (s * r), f (s⁻¹ • y')) =
      s ^ 2 * ∫ y in Metric.ball (0 : Transverse) r, f y := by
  have hBall : s • Metric.ball (0 : Transverse) r = Metric.ball (0 : Transverse) (s * r) := by
    ext y'
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne', Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    rw [inv_mul_eq_div, div_lt_iff₀ hs, mul_comm]
  have hSm := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Transverse))
    (fun y' => f (s⁻¹ • y')) (Metric.ball (0 : Transverse) r) hs
  have hFinrank : Module.finrank ℝ Transverse = 2 := by simp [Transverse]
  rw [hBall, hFinrank, smul_eq_mul] at hSm
  have hEq : (∫ y in Metric.ball (0 : Transverse) r, f y) =
      (s ^ 2)⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (s * r), f (s⁻¹ • y') := by
    calc
      ∫ y in Metric.ball (0 : Transverse) r, f y =
          ∫ x in Metric.ball (0 : Transverse) r, f (s⁻¹ • s • x) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y _
        dsimp only
        rw [inv_smul_smul₀ hs.ne']
      _ = _ := hSm
  rw [hEq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]

private theorem quasiMeasurePreserving_mul_left_real {c : ℝ} (hc : c ≠ 0) :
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

/-- Scaling an `IsFixedForceSolution` by `s > 0` (`y ↦ s • y`, `ζ = z / s`) maps
parameters `(R₀, T₀)` to `(R₀ / s, T₀ / s)` while preserving fixed-force capillary
structure and boundary continuity. Specializing `s = R` reduces radius `R` to `1`,
and `s = R⁻¹` lifts radius `1` back to `R`. -/
theorem isFixedForceSolution_scale {R₀ T₀ s : ℝ} (hR₀ : 0 < R₀) (hs : 0 < s)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgPos : ∀ z, 0 < g z)
    {u : Cartesian → Cartesian} {A : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R₀ T₀ g u A p) :
    let H : ℝ → ℝ := fun ζ => g (s * ζ) / s
    let u₁ : Cartesian → Cartesian := fun y => u (s • y)
    let A₁ : Cartesian → Tensor := fun y => s • A (s • y)
    let p₁ : Cartesian → ℝ := fun y => s * p (s • y)
    IsFixedForceSolution (R₀ / s) (T₀ / s) H u₁ A₁ p₁ := by
  intro H u₁ A₁ p₁
  let F := dilation (0 : Cartesian) s hs.ne'
  have hFApp : ∀ y, F y = s • y := dilation_zero_apply hs.ne'
  have hHCont : ContDiff ℝ 2 H := (hg.comp (contDiff_id.const_smul s)).div_const s
  have hHPos : ∀ ζ, 0 < H ζ := fun ζ => div_pos (hgPos (s * ζ)) hs
  have hGOpen : IsOpen (graphTube g) := isOpen_graphTube hg.continuous
  have hHOpen : IsOpen (graphTube H) := isOpen_graphTube hHCont.continuous
  have hDomF : normalizedDomain (0 : Cartesian) s hs.ne' (graphTube g) = graphTube H :=
    graphTube_dilation_preimage hs g
  have hMPF := dilation_quasiMeasurePreserving (0 : Cartesian) hs hGOpen.measurableSet
  rw [hDomF] at hMPF
  have hStretchG : s • stretchingGradient (backgroundStrain R₀ T₀) =
      stretchingGradient (backgroundStrain (R₀ / s) (T₀ / s)) := by
    rw [backgroundStrain_div hR₀.ne' hs.ne', stretchingGradient_mul]
  have hStretchP : s * stretchingPressure R₀ (backgroundStrain R₀ T₀) =
      stretchingPressure (R₀ / s) (backgroundStrain (R₀ / s) (T₀ / s)) :=
    (stretchingPressure_div hR₀.ne' T₀).symm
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
      centralMean := ?_
      force := ?_ }
  · obtain ⟨N, hN⟩ := hSol.straight
    refine ⟨s⁻¹ * max N 0, fun ζ hζ => ?_⟩
    have hζ' : max N 0 ≤ |s * ζ| := by
      rw [abs_mul, abs_of_pos hs]
      exact (inv_mul_le_iff₀ hs).mp hζ
    have hgN : g (s * ζ) = R₀ := hN (s * ζ) ((le_max_left N 0).trans hζ')
    simp [H, hgN]
  · have hWD := weakDerivative_dilation (0 : Cartesian) hs hGOpen.measurableSet hSol.weakGradient
    rw [hDomF] at hWD
    have hEqU : u ∘ F = u₁ := funext fun y => congrArg u (hFApp y)
    have hEqA : (fun x => s • A (F x)) = A₁ := funext fun y => by simp only [A₁, hFApp y]
    rwa [hEqU, hEqA] at hWD
  · intro a b
    have hSubDom : normalizedDomain (0 : Cartesian) s hs.ne' (rampSlab g (Icc (s * a) (s * b))) =
        rampSlab H (Icc a b) := rampSlab_dilation_preimage_band hs g
    have hMeas : MeasurableSet (rampSlab g (Icc (s * a) (s * b))) :=
      measurableSet_rampSlab hg.continuous.measurable measurableSet_Icc
    obtain ⟨hu, hA⟩ := hSol.locallyH1 (s * a) (s * b)
    refine ⟨?_, ?_⟩
    · have hM := memLp_comp_dilation (0 : Cartesian) hs hMeas hu
      rw [hSubDom] at hM
      have hEqU : u ∘ F = u₁ := funext fun y => congrArg u (hFApp y)
      rwa [hEqU] at hM
    · have hM := memLp_comp_dilation (0 : Cartesian) hs hMeas hA
      rw [hSubDom] at hM
      have hEqA0 : A ∘ F = fun y => A (s • y) := funext fun y => congrArg A (hFApp y)
      rw [hEqA0] at hM
      exact hM.const_smul s
  · have hM := (memLp_comp_dilation (0 : Cartesian) hs hGOpen.measurableSet hSol.strainL2).const_smul s
    rw [hDomF] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change s • strain (A (F y) - stretchingGradient (backgroundStrain R₀ T₀)) =
      strain (A₁ y - stretchingGradient (backgroundStrain (R₀ / s) (T₀ / s)))
    rw [hFApp y, ← hStretchG, ← strain_smul, smul_sub]
  · have hM := (memLp_comp_dilation (0 : Cartesian) hs hGOpen.measurableSet hSol.pressureL2).const_mul s
    rw [hDomF] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change s * (p (F y) - stretchingPressure R₀ (backgroundStrain R₀ T₀)) =
      p₁ y - stretchingPressure (R₀ / s) (backgroundStrain (R₀ / s) (T₀ / s))
    rw [hFApp y, ← hStretchP, mul_sub]
  · filter_upwards [hMPF.ae hSol.divergenceFree] with y hy
    rw [show A₁ y = s • A (F y) by rw [hFApp], divergenceOf_smul, hy, mul_zero]
  · intro φ
    filter_upwards [hMPF.ae (hSol.axisymmetric φ)] with y hy
    have hRot : s • rotateCartesian φ y = rotateCartesian φ (s • y) := by
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    change u (s • rotateCartesian φ y) = rotateCartesian φ (u (s • y))
    rw [hRot, ← hFApp]
    exact hy
  · filter_upwards [hMPF.ae hSol.swirlFree] with y hy
    change -y 1 * u₁ y 0 + y 0 * u₁ y 1 = 0
    have hy' : -(F y) 1 * u (F y) 0 + (F y) 0 * u (F y) 1 = 0 := hy
    rw [hFApp y] at hy'
    have hEq : -y 1 * u (s • y) 0 + y 0 * u (s • y) 1 =
        s⁻¹ * (-(s * y 1) * u (s • y) 0 + (s * y 0) * u (s • y) 1) := by
      field_simp [hs.ne']
    rw [hEq, show (-(s * y 1) * u (s • y) 0 + (s * y 0) * u (s • y) 1) =
      (-(s • y) 1 * u (s • y) 0 + (s • y) 0 * u (s • y) 1) by rfl, hy', mul_zero]
  · intro ψ hψ
    let φ : Cartesian → Cartesian := fun x => ψ (s⁻¹ • x)
    have hφ : IsTubeTest φ := isTubeTest_dilate hs hψ
    have hPsi (y : Cartesian) : ψ y = φ (s • y) := by
      simp [φ, smul_smul, inv_mul_cancel₀ hs.ne']
    have hDeriv (y : Cartesian) : fderiv ℝ ψ y = s • fderiv ℝ φ (s • y) := by
      have hd : HasFDerivAt ψ ((fderiv ℝ φ (s • y)).comp
          (s • ContinuousLinearMap.id ℝ Cartesian)) y :=
        (((hφ.1.differentiable (by norm_num) (s • y)).hasFDerivAt).comp y
          ((hasFDerivAt_id y).const_smul s)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => hPsi z)
      rw [hd.fderiv]
      ext v; simp
    have hDil := integral_dilation_on hGOpen.measurableSet 0 hs
      (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x))
    rw [hDomF] at hDil
    have hInt :
        (∫ y in graphTube H, frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ ψ y)) =
          s⁻¹ * ∫ x in graphTube g, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
      have hL :
          (∫ y in graphTube H, frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ ψ y)) =
            s ^ 2 * ∫ y in graphTube H,
              frobeniusPairing (stress 1 (p (F y)) (A (F y))) (fderiv ℝ φ (F y)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        dsimp only [p₁, A₁]
        rw [stress_radiusDilation, frobeniusPairing_const_smul_left, hDeriv y,
          frobeniusPairing_const_smul_right, hFApp]
        ring
      rw [hL, hDil]
      field_simp [hs.ne']
    rw [hInt, hSol.weakTraction φ hφ]
    have hWall := capillaryWallPairing_scale hs hg φ
    have hWallPsi : capillaryWallPairing H (fun y => φ (s • y)) = capillaryWallPairing H ψ := by
      congr 1; funext y; exact (hPsi y).symm
    change capillaryWallPairing g φ = s * capillaryWallPairing H (fun y => φ (s • y)) at hWall
    rw [hWallPsi] at hWall
    rw [hWall]
    field_simp [hs.ne']
  · obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol.centralMean
    refine ⟨fun ζ => m (s * ζ), hmCont.comp (continuous_const.mul continuous_id),
      by simpa only [mul_zero] using hmZero, ?_⟩
    have hCompZ := quasiMeasurePreserving_mul_left_real hs.ne'
    filter_upwards [hCompZ.ae hmAE] with ζ hζ
    have hG : g (s * ζ) = s * H ζ := (mul_div_cancel₀ _ hs.ne').symm
    have hSec : sectionMean H u₁ ζ = sectionMean g u (s * ζ) := by
      unfold sectionMean
      rw [hG]
      have hEqInt :
          (∫ y' in Metric.ball (0 : Transverse) (s * H ζ), u (sectionPoint y' (s * ζ)) 2) =
            s ^ 2 * ∫ y in Metric.ball (0 : Transverse) (H ζ), u (s • sectionPoint y ζ) 2 := by
        have hBall := integral_ball_scale (hHPos ζ) hs (fun y : Transverse => u (s • sectionPoint y ζ) 2)
        rw [← hBall]
        apply setIntegral_congr_fun measurableSet_ball
        intro y' _
        dsimp only
        rw [sectionPoint_smul, smul_inv_smul₀ hs.ne']
      rw [hEqInt, mul_pow, show Real.pi * (s ^ 2 * H ζ ^ 2) = s ^ 2 * (Real.pi * H ζ ^ 2) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]
    exact hSec.trans hζ
  · have hCompZ := quasiMeasurePreserving_mul_left_real hs.ne'
    obtain ⟨_, _, hNF, _⟩ := scaled_height_derivatives hs hg
    filter_upwards [hCompZ.ae hSol.force] with ζ hζ
    have hG : g (s * ζ) = s * H ζ := (mul_div_cancel₀ _ hs.ne').symm
    have hStressInt :
        (∫ y in Metric.ball (0 : Transverse) (H ζ), stressColumn p₁ A₁ (sectionPoint y ζ) 2) =
          s⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (s * H ζ),
            stressColumn p A (sectionPoint y' (s * ζ)) 2 := by
      have hBall := integral_ball_scale (hHPos ζ) hs
        (fun y : Transverse => stressColumn p₁ A₁ (sectionPoint y ζ) 2)
      have hCol (y' : Transverse) :
          stressColumn p₁ A₁ (sectionPoint (s⁻¹ • y') ζ) 2 =
            s * stressColumn p A (sectionPoint y' (s * ζ)) 2 := by
        unfold stressColumn
        have hPt : s • sectionPoint (s⁻¹ • y') ζ = sectionPoint y' (s * ζ) := by
          rw [sectionPoint_smul, smul_inv_smul₀ hs.ne']
        change stress 1 (s * p (s • sectionPoint (s⁻¹ • y') ζ))
          (s • A (s • sectionPoint (s⁻¹ • y') ζ)) (EuclideanSpace.single 2 1) 2 = _
        rw [hPt, stress_radiusDilation, smul_apply, PiLp.smul_apply, smul_eq_mul]
      have hEq1 :
          (∫ y' in Metric.ball (0 : Transverse) (s * H ζ),
              stressColumn p₁ A₁ (sectionPoint (s⁻¹ • y') ζ) 2) =
            s * ∫ y' in Metric.ball (0 : Transverse) (s * H ζ),
              stressColumn p A (sectionPoint y' (s * ζ)) 2 := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_ball
        intro y' _
        exact hCol y'
      rw [hEq1] at hBall
      have hDiv : (s ^ 2)⁻¹ * s = s⁻¹ := by field_simp [hs.ne']
      calc
        ∫ y in Metric.ball (0 : Transverse) (H ζ), stressColumn p₁ A₁ (sectionPoint y ζ) 2
          = (s ^ 2)⁻¹ * (s * ∫ y' in Metric.ball (0 : Transverse) (s * H ζ),
              stressColumn p A (sectionPoint y' (s * ζ)) 2) := by
                rw [hBall, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
        _ = s⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (s * H ζ),
              stressColumn p A (sectionPoint y' (s * ζ)) 2 := by rw [← mul_assoc, hDiv]
    rw [hStressInt, ← hG, hNF ζ]
    have hAlg :
        (s⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (g (s * ζ)),
            stressColumn p A (sectionPoint y' (s * ζ)) 2) +
          2 * Real.pi * (H ζ / normalFactor g (s * ζ)) =
        s⁻¹ * ((∫ y' in Metric.ball (0 : Transverse) (g (s * ζ)),
            stressColumn p A (sectionPoint y' (s * ζ)) 2) +
          2 * Real.pi * (g (s * ζ) / normalFactor g (s * ζ))) := by
      rw [hG]
      field_simp [hs.ne']
    change (s⁻¹ * ∫ y' in Metric.ball (0 : Transverse) (g (s * ζ)),
        stressColumn p A (sectionPoint y' (s * ζ)) 2) +
      2 * Real.pi * (H ζ / normalFactor g (s * ζ)) = Real.pi * (T₀ / s)
    rw [hAlg, hζ]
    ring

theorem continuousOn_dilation {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} {u : Cartesian → Cartesian}
    (hCont : ContinuousOn u (closure (graphTube g))) :
    ContinuousOn (fun y => u (s • y)) (closure (graphTube (fun ζ => g (s * ζ) / s))) := by
  let F := dilation (0 : Cartesian) s hs.ne'
  have hFApp : ∀ y, F y = s • y := dilation_zero_apply hs.ne'
  have hPre : F ⁻¹' graphTube g = graphTube (fun ζ => g (s * ζ) / s) :=
    graphTube_dilation_preimage hs g
  have hMaps : MapsTo (fun y : Cartesian => s • y)
      (closure (graphTube (fun ζ => g (s * ζ) / s))) (closure (graphTube g)) := by
    intro y hy
    dsimp only
    rw [← hFApp y]
    rwa [← hPre, ← F.preimage_closure] at hy
  exact hCont.comp (continuous_const_smul s).continuousOn hMaps

theorem reducedGraphVelocity_scale {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hgPos : ∀ z, 0 < g z) (u : Cartesian → Cartesian) (ζ : ℝ) :
    let H : ℝ → ℝ := fun t => g (s * t) / s
    let u₁ : Cartesian → Cartesian := fun y => u (s • y)
    reducedGraphVelocity H u₁ ζ = reducedGraphVelocity g u (s * ζ) := by
  intro H u₁
  have hH : H ζ = g (s * ζ) / s := rfl
  have hG : s * H ζ = g (s * ζ) := mul_div_cancel₀ _ hs.ne'
  have hDeriv : deriv H ζ = deriv g (s * ζ) := by
    have hMul : HasDerivAt (fun t : ℝ => s * t) s ζ := by
      simpa using (hasDerivAt_id ζ).const_mul s
    have hComp : HasDerivAt (fun t => g (s * t)) (deriv g (s * ζ) * s) ζ :=
      (hg (s * ζ)).hasDerivAt.comp ζ hMul
    have hDiv : HasDerivAt H ((deriv g (s * ζ) * s) / s) ζ := hComp.div_const s
    rw [hDiv.deriv, mul_div_cancel_right₀ _ hs.ne']
  have hPt (r : ℝ) : s • meridianPoint r ζ = meridianPoint (s * r) (s * ζ) :=
    meridianPoint_smul s r ζ
  have hWall : u₁ (meridianPoint (H ζ) ζ) = u (meridianPoint (g (s * ζ)) (s * ζ)) := by
    dsimp only [u₁]
    rw [hPt, hG]
  have hMean : sectionAxialMean H u₁ ζ = sectionAxialMean g u (s * ζ) := by
    unfold sectionAxialMean radialMean
    have hHPos : 0 < H ζ := div_pos (hgPos (s * ζ)) hs
    have hScale :
        (∫ r' in (0 : ℝ)..(s * H ζ), r' * (u (meridianPoint r' (s * ζ))) 2) =
          s ^ 2 * ∫ r in (0 : ℝ)..(H ζ), r * (u₁ (meridianPoint r ζ)) 2 := by
      have hComp := intervalIntegral.integral_comp_mul_left
        (fun r' : ℝ => r' * (u (meridianPoint r' (s * ζ))) 2) (a := 0) (b := H ζ) hs.ne'
      rw [mul_zero, smul_eq_mul] at hComp
      have hEqInt :
          (∫ r in (0 : ℝ)..(H ζ), (s * r) * (u (meridianPoint (s * r) (s * ζ))) 2) =
            s * ∫ r in (0 : ℝ)..(H ζ), r * (u₁ (meridianPoint r ζ)) 2 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r _
        dsimp only [u₁]
        rw [hPt]
        ring
      rw [hEqInt] at hComp
      have hMul :
          s ^ 2 * ∫ r in (0 : ℝ)..(H ζ), r * (u₁ (meridianPoint r ζ)) 2 =
            ∫ x in (0 : ℝ)..(s * H ζ), x * (u (meridianPoint x (s * ζ))) 2 := by
        have h0 := congrArg (s * ·) hComp
        dsimp only at h0
        rw [← mul_assoc s s⁻¹, mul_inv_cancel₀ hs.ne', one_mul, ← mul_assoc, ← sq] at h0
        exact h0
      exact hMul.symm
    rw [← hG, hScale]
    have hPow : (s * H ζ) ^ 2 = s ^ 2 * H ζ ^ 2 := by ring
    rw [hPow]
    field_simp [hs.ne', hHPos.ne']
  unfold reducedGraphVelocity
  rw [hWall, hDeriv, hMean]

/-! ## Section 2: Geometry bounds and shifted `ClosedPatchJets` on `Ioo (-1) 1` -/

private theorem windowGraph_normalized_properties {σ M R : ℝ}
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) {w : WindowPerturbation σ M} (hw : ‖w‖ ≤ 1 / 100) :
    let h : ℝ → ℝ := fun ζ => 1 + R⁻¹ * w.onReal (R * ζ)
    ContDiff ℝ 2 h ∧
    (∀ ζ, 9 / 10 ≤ h ζ ∧ h ζ ≤ 11 / 10) ∧
    (∀ ζ, |deriv h ζ| ≤ 1 / 40) ∧
    (∀ ζ, |iteratedDeriv 2 h ζ| ≤ 1 / 50) ∧
    (∀ ζ, |h ζ * deriv (deriv h) ζ| ≤ 1 / 40) ∧
    (∀ ζ ∉ Icc (-(2 * (M + 1))) (2 * (M + 1)), h ζ = 1) := by
  intro h
  have hRpos : 0 < R := by linarith [hR.1]
  have hRinv : R⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
  have hW : ContDiff ℝ 2 w.onReal := w.val.contDiff
  have hC2 : ContDiff ℝ 2 h :=
    contDiff_const.add ((hW.comp (contDiff_id.const_smul R)).const_smul R⁻¹)
  have h0 (ζ : ℝ) : |h ζ - 1| ≤ 1 / 50 := by
    have hSub : h ζ - 1 = R⁻¹ * w.onReal (R * ζ) := by dsimp [h]; ring
    rw [hSub, abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
    have hB := w.val.abs_apply_le (R * ζ)
    change |w.onReal (R * ζ)| ≤ ‖w‖ at hB
    calc
      R⁻¹ * |w.onReal (R * ζ)| ≤ 2 * (1 / 100) :=
        mul_le_mul hRinv (hB.trans hw) (abs_nonneg _) (by norm_num)
      _ = 1 / 50 := by norm_num
  have hBand (ζ : ℝ) : 9 / 10 ≤ h ζ ∧ h ζ ≤ 11 / 10 := by
    have := abs_le.mp (h0 ζ)
    exact ⟨by linarith, by linarith⟩
  have hDeriv1 (ζ : ℝ) : deriv h ζ = deriv w.onReal (R * ζ) := by
    have hMul : HasDerivAt (fun t : ℝ => R * t) R ζ := by
      simpa using (hasDerivAt_id ζ).const_mul R
    have hc : HasDerivAt (fun t => w.onReal (R * t)) (deriv w.onReal (R * ζ) * R) ζ :=
      ((hW.differentiable (by norm_num) (R * ζ)).hasDerivAt).comp ζ hMul
    have hAdd : HasDerivAt h (R⁻¹ * (deriv w.onReal (R * ζ) * R)) ζ := by
      have hEqH : ((fun _ : ℝ => (1 : ℝ)) + fun y => R⁻¹ * w.onReal (R * y)) = h := rfl
      have hAdd0 := (hasDerivAt_const ζ (1 : ℝ)).add (hc.const_mul R⁻¹)
      rwa [hEqH, zero_add] at hAdd0
    rw [hAdd.deriv]
    field_simp [hRpos.ne']
  have hSlope (ζ : ℝ) : |deriv h ζ| ≤ 1 / 40 := by
    rw [hDeriv1 ζ]
    have hB := w.val.abs_iteratedDeriv_le (j := 1) (by decide) (R * ζ)
    rw [iteratedDeriv_one] at hB
    change |deriv w.onReal (R * ζ)| ≤ ‖w‖ at hB
    exact (hB.trans hw).trans (by norm_num)
  have hDeriv2 (ζ : ℝ) : deriv (deriv h) ζ = R * deriv (deriv w.onReal) (R * ζ) := by
    have hEq : deriv h = fun t => deriv w.onReal (R * t) := funext hDeriv1
    rw [hEq]
    have hDiff1 : Differentiable ℝ (deriv w.onReal) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hW).2.2.differentiable one_ne_zero
    have hMul : HasDerivAt (fun t : ℝ => R * t) R ζ := by
      simpa using (hasDerivAt_id ζ).const_mul R
    have hc : HasDerivAt (fun t => deriv w.onReal (R * t))
        (deriv (deriv w.onReal) (R * ζ) * R) ζ :=
      (hDiff1 (R * ζ)).hasDerivAt.comp ζ hMul
    rw [hc.deriv, mul_comm]
  have hIt2 (ζ : ℝ) : |iteratedDeriv 2 h ζ| ≤ 1 / 50 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hDeriv2 ζ, abs_mul, abs_of_pos hRpos]
    have hB := w.val.abs_iteratedDeriv_le (j := 2) le_rfl (R * ζ)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hB
    change |deriv (deriv w.onReal) (R * ζ)| ≤ ‖w‖ at hB
    calc
      R * |deriv (deriv w.onReal) (R * ζ)| ≤ 2 * (1 / 100) :=
        mul_le_mul hR.2 (hB.trans hw) (abs_nonneg _) (by norm_num)
      _ = 1 / 50 := by norm_num
  have hCurv (ζ : ℝ) : |h ζ * deriv (deriv h) ζ| ≤ 1 / 40 := by
    have hIt : deriv (deriv h) ζ = iteratedDeriv 2 h ζ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hIt, abs_mul, abs_of_nonneg (by linarith [(hBand ζ).1])]
    calc
      h ζ * |iteratedDeriv 2 h ζ| ≤ (11 / 10 : ℝ) * (1 / 50) :=
        mul_le_mul (hBand ζ).2 (hIt2 ζ) (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 40 := by norm_num
  have hFlat : ∀ ζ ∉ Icc (-(2 * (M + 1))) (2 * (M + 1)), h ζ = 1 := by
    intro ζ hζ
    have hOut : R * ζ ∉ Icc (-(M + 1)) (M + 1) := by
      intro hIn
      apply hζ
      rw [mem_Icc] at hIn ⊢
      constructor <;> nlinarith [hR.1, hIn.1, hIn.2]
    have hZero : w.onReal (R * ζ) = 0 := w.zero_of_not_mem hOut
    simp [h, hZero]
  exact ⟨hC2, hBand, hSlope, hIt2, hCurv, hFlat⟩

private theorem shifted_holderBudget {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) {w : WindowPerturbation σ M} (hw : ‖w‖ ≤ 1 / 100) (c₀ : ℝ) :
    let h_c : ℝ → ℝ := fun t => 1 + R⁻¹ * w.onReal (R * (c₀ + t))
    ∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h_c 2, HolderBudget Jh σ 20 := by
  intro h_c
  let h : ℝ → ℝ := fun ζ => 1 + R⁻¹ * w.onReal (R * ζ)
  obtain ⟨hC2, hBand, hSlope, hIt2, _, _⟩ := windowGraph_normalized_properties hR hw
  have hRpos : 0 < R := by linarith [hR.1]
  have hc2 : ContDiff ℝ 2 h_c := hC2.comp (contDiff_const.add contDiff_id)
  let Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h_c 2 :=
    { isOpen := isOpen_Ioo
      contDiffOn := hc2.contDiffOn
      jet := fun j => iteratedFDeriv ℝ j h_c
      agree := fun j _ t ht => (iteratedFDerivWithin_of_isOpen j isOpen_Ioo ht).symm
      continuous := fun j hj => (hc2.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  let MJ : ℕ → ℝ := fun j => if j = 0 then 2 else 1
  have hNormFDeriv (j : ℕ) (t : ℝ) :
      ‖iteratedFDeriv ℝ j h_c t‖ = |iteratedDeriv j h_c t| := by
    rw [← Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hItShift (j : ℕ) (hj : j ≤ 2) (t : ℝ) : iteratedDeriv j h_c t = iteratedDeriv j h (c₀ + t) := by
    change iteratedDeriv j (fun t => h (c₀ + t)) t = iteratedDeriv j h (c₀ + t)
    simpa only [one_mul, one_pow, one_smul] using
      (iteratedDeriv_comp_affine_at (f := h) (c₀ := c₀) (R₀ := 1) (j := j) (z := t)
        ((hC2.of_le (by exact_mod_cast hj)).contDiffAt))
  have hJetLe : ∀ j ≤ 2, ∀ t ∈ closure (Ioo (-1 : ℝ) 1), ‖Jh.jet j t‖ ≤ MJ j := by
    intro j hj t _
    change ‖iteratedFDeriv ℝ j h_c t‖ ≤ MJ j
    rw [hNormFDeriv, hItShift j hj]
    have hjCases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjCases with rfl | rfl | rfl
    · simp only [iteratedDeriv_zero, MJ, ↓reduceIte]
      rw [abs_of_nonneg (by linarith [(hBand (c₀ + t)).1])]
      linarith [(hBand (c₀ + t)).2]
    · simp only [iteratedDeriv_one, MJ, Nat.one_ne_zero, ↓reduceIte]
      exact (hSlope (c₀ + t)).trans (by norm_num)
    · simp only [MJ, OfNat.ofNat_ne_zero, ↓reduceIte]
      exact (hIt2 (c₀ + t)).trans (by norm_num)
  have hInc : ∀ t₁ ∈ closure (Ioo (-1 : ℝ) 1), ∀ t₂ ∈ closure (Ioo (-1 : ℝ) 1), t₁ ≠ t₂ →
      ‖Jh.jet 2 t₁ - Jh.jet 2 t₂‖ ≤ 4 * dist t₁ t₂ ^ σ := by
    intro t₁ _ t₂ _ _
    change ‖iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂‖ ≤ 4 * dist t₁ t₂ ^ σ
    let e1 : Fin 2 → ℝ := fun _ => 1
    have hEqNorm :
        ‖iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂‖ =
          |iteratedDeriv 2 h_c t₁ - iteratedDeriv 2 h_c t₂| := by
      have hSub : (iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂) e1 =
          iteratedDeriv 2 h_c t₁ - iteratedDeriv 2 h_c t₂ := by
        simp [e1, iteratedDeriv_eq_iteratedFDeriv]
      refine le_antisymm ?_ ?_
      · have hBd : ‖iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂‖ ≤
            |iteratedDeriv 2 h_c t₁ - iteratedDeriv 2 h_c t₂| := by
          apply ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _)
          intro v
          have hMult : (iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂) v =
              (v 0 * v 1) * ((iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂) e1) := by
            have hv0 : v = fun i => v i • e1 i := by ext i; simp [e1]
            have hMap := ContinuousMultilinearMap.map_smul_univ
              (iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂) (fun i => v i) e1
            simpa only [Fin.prod_univ_two, e1, smul_eq_mul, mul_one] using hMap
          rw [hMult, hSub, Real.norm_eq_abs, abs_mul, abs_mul, Fin.prod_univ_two]
          simp only [Real.norm_eq_abs]
          exact (by ring : |v 0| * |v 1| * |iteratedDeriv 2 h_c t₁ - iteratedDeriv 2 h_c t₂| =
            |iteratedDeriv 2 h_c t₁ - iteratedDeriv 2 h_c t₂| * (|v 0| * |v 1|)).le
        exact hBd
      · rw [← Real.norm_eq_abs, ← hSub]
        have hLe := (iteratedFDeriv ℝ 2 h_c t₁ - iteratedFDeriv ℝ 2 h_c t₂).le_opNorm e1
        simpa [e1, Pi.one_apply, norm_one, Fin.prod_univ_two] using hLe
    rw [hEqNorm, hItShift 2 le_rfl t₁, hItShift 2 le_rfl t₂]
    have hD2 : ∀ ζ, iteratedDeriv 2 h ζ = R * iteratedDeriv 2 w.onReal (R * ζ) := fun ζ => by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hDiffW := w.val.contDiff.differentiable (by norm_num)
      have hDiffW1 : Differentiable ℝ (deriv w.onReal) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp w.val.contDiff).2.2.differentiable one_ne_zero
      have hD1w (z : ℝ) : deriv h z = deriv w.onReal (R * z) := by
        have hMul : HasDerivAt (fun t : ℝ => R * t) R z := by
          simpa using (hasDerivAt_id z).const_mul R
        have hc : HasDerivAt (fun t => w.onReal (R * t)) (deriv w.onReal (R * z) * R) z :=
          ((hDiffW (R * z)).hasDerivAt).comp z hMul
        have hAdd : HasDerivAt h (R⁻¹ * (deriv w.onReal (R * z) * R)) z := by
          have hEqH : ((fun _ : ℝ => (1 : ℝ)) + fun y => R⁻¹ * w.onReal (R * y)) = h := rfl
          have hAdd0 := (hasDerivAt_const z (1 : ℝ)).add (hc.const_mul R⁻¹)
          rwa [hEqH, zero_add] at hAdd0
        rw [hAdd.deriv]; field_simp [hRpos.ne']
      have hEq1 : deriv h = fun z => deriv w.onReal (R * z) := funext hD1w
      rw [hEq1]
      have hMul : HasDerivAt (fun t : ℝ => R * t) R ζ := by
        simpa using (hasDerivAt_id ζ).const_mul R
      have hc2 : HasDerivAt (fun z => deriv w.onReal (R * z))
          (deriv (deriv w.onReal) (R * ζ) * R) ζ :=
        ((hDiffW1 (R * ζ)).hasDerivAt).comp ζ hMul
      rw [hc2.deriv, mul_comm]
    rw [hD2 (c₀ + t₁), hD2 (c₀ + t₂), ← mul_sub, abs_mul, abs_of_pos hRpos]
    have hTop := w.val.abs_topJet_sub_le (R * (c₀ + t₁)) (R * (c₀ + t₂))
    have hDistEq : |R * (c₀ + t₁) - R * (c₀ + t₂)| = R * dist t₁ t₂ := by
      rw [show R * (c₀ + t₁) - R * (c₀ + t₂) = R * (t₁ - t₂) by ring, abs_mul, abs_of_pos hRpos,
        Real.dist_eq]
    rw [hDistEq, Real.mul_rpow hRpos.le dist_nonneg] at hTop
    have hRpow : R ^ σ ≤ 2 :=
      (Real.rpow_le_rpow hRpos.le hR.2 hσ₀).trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ₁)
    calc
      R * |iteratedDeriv 2 w.onReal (R * (c₀ + t₁)) - iteratedDeriv 2 w.onReal (R * (c₀ + t₂))|
        ≤ R * (‖w‖ * (R ^ σ * dist t₁ t₂ ^ σ)) :=
          mul_le_mul_of_nonneg_left hTop hRpos.le
      _ ≤ 2 * ((1 / 100) * (2 * dist t₁ t₂ ^ σ)) := by
          refine mul_le_mul hR.2 (mul_le_mul hw (mul_le_mul_of_nonneg_right hRpow
            (Real.rpow_nonneg dist_nonneg _)) (by positivity) (by norm_num))
            (by positivity) (by norm_num)
      _ ≤ 4 * dist t₁ t₂ ^ σ := by nlinarith [Real.rpow_nonneg (dist_nonneg (x := t₁) (y := t₂)) σ]
  have hBound : Jh.HolderBound σ MJ 4 :=
    ⟨fun j _ => by simp only [MJ]; split_ifs <;> norm_num, by norm_num, hJetLe, hInc⟩
  refine ⟨Jh, MJ, 4, hBound, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, MJ]
  norm_num

/-! ## Section 3: Localized Stokes difference decay (`R = 1`) via Lemma C.2 and Lemma C.3 -/

private theorem strainDensity_sub_le (A B : Tensor) :
    strainDensity (A - B) ≤ 2 * (strainDensity A + strainDensity B) := by
  unfold strainDensity gradientDensity
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hEq : strain (A - B) = strain A - strain B := by
    ext v i; simp [strain]; ring
  rw [hEq, sub_apply]
  have hSq (u w : Cartesian) : ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have hTri := norm_sub_le u w
    have h2 : ‖u - w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    nlinarith [h2, sq_nonneg (‖u‖ - ‖w‖)]
  exact hSq _ _

private theorem weakDerivative_sub_of_memLp {Ω : Set Cartesian}
    {u₁ u₂ : Cartesian → Cartesian} {A₁ A₂ : Cartesian → Tensor}
    (hu₁ : WeakDerivative volume Ω u₁ A₁) (hu₂ : WeakDerivative volume Ω u₂ A₂)
    (hm₁ : MemLp u₁ 2 (volume.restrict Ω)) (hm₂ : MemLp u₂ 2 (volume.restrict Ω))
    (hA₁ : MemLp A₁ 2 (volume.restrict Ω)) (hA₂ : MemLp A₂ 2 (volume.restrict Ω)) :
    WeakDerivative volume Ω (fun x => u₂ x - u₁ x) (fun x => A₂ x - A₁ x) := by
  have hNegU : (fun x => -u₁ x) = (-1 : ℝ) • u₁ := by funext x; simp
  have hNegA : (fun x => -A₁ x) = (-1 : ℝ) • A₁ := by funext x; ext v; simp
  have hW1 : WeakDerivative volume Ω (fun x => -u₁ x) (fun x => -A₁ x) := by
    rw [hNegU, hNegA]
    exact weakDerivative_const_smul hu₁ (-1)
  have hEqU : (fun x => u₂ x - u₁ x) = u₂ + fun x => -u₁ x := by
    funext x; simp [sub_eq_add_neg]
  have hEqA : (fun x => A₂ x - A₁ x) = A₂ + fun x => -A₁ x := by
    funext x; simp [sub_eq_add_neg]
  rw [hEqU, hEqA]
  exact weakDerivative_add hu₂ hW1 hm₂ hm₁.neg hA₂ hA₁.neg

private theorem endSupportedWeakTraction_Icc_of_Ioo {h : ℝ → ℝ} (hh : Continuous h)
    {a b : ℝ} {p : Cartesian → ℝ} {A : Cartesian → Tensor}
    (hWeak : EndSupportedWeakTraction (rampSlab h (Ioo a b)) a b p A) :
    EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A := by
  intro φ B hDeriv hφ hB hSupp
  have hSub : rampSlab h (Ioo a b) ⊆ rampSlab h (Icc a b) :=
    rampSlab_mono h Ioo_subset_Icc_self
  have hMeasIoo : MeasurableSet (rampSlab h (Ioo a b)) :=
    measurableSet_rampSlab hh.measurable measurableSet_Ioo
  have hMeasIcc : MeasurableSet (rampSlab h (Icc a b)) :=
    measurableSet_rampSlab hh.measurable measurableSet_Icc
  have hMu : volume.restrict (rampSlab h (Ioo a b)) ≤ volume.restrict (rampSlab h (Icc a b)) :=
    Measure.restrict_mono hSub le_rfl
  have hTest := hWeak φ B (weakDerivative_mono hSub hMeasIoo hMeasIcc hDeriv)
    (hφ.mono_measure hMu) (hB.mono_measure hMu) hSupp
  have hDiffZero : volume (rampSlab h (Icc a b) \ rampSlab h (Ioo a b)) = 0 := by
    have hSubUnion :
        rampSlab h (Icc a b) \ rampSlab h (Ioo a b) ⊆
          {x : Cartesian | x 2 = a} ∪ {x : Cartesian | x 2 = b} := by
      intro x hx
      have hx1 := hx.1.1
      have hx2 := hx.1.2
      have hNot : ¬(a < x 2 ∧ x 2 < b) := fun hIn => hx.2 ⟨hIn, hx2⟩
      rcases lt_or_eq_of_le hx1.1 with hlt1 | rfl
      · rcases lt_or_eq_of_le hx1.2 with hlt2 | rfl
        · exact False.elim (hNot ⟨hlt1, hlt2⟩)
        · exact Or.inr rfl
      · exact Or.inl rfl
    refine measure_mono_null hSubUnion ?_
    have hNull (c : ℝ) : volume {x : Cartesian | x 2 = c} = 0 := by
      simpa only [ae_iff, not_not] using ae_axial_ne c
    rw [measure_union_null (hNull a) (hNull b)]
  have hAeSet : (rampSlab h (Ioo a b) : Set Cartesian) =ᵐ[volume] rampSlab h (Icc a b) := by
    rw [MeasureTheory.ae_eq_set]
    rw [Set.sdiff_eq_empty.mpr (rampSlab_mono h Ioo_subset_Icc_self), measure_empty, hDiffZero, and_self]
  rwa [Measure.restrict_congr_set hAeSet] at hTest

private theorem eqOn_open_agree_geom {a₀ b₀ z : ℝ} {h₁ h₂ : ℝ → ℝ} (hz : z ∈ Ioo a₀ b₀)
    (hEq : EqOn h₁ h₂ (Icc a₀ b₀)) :
    h₁ z = h₂ z ∧ deriv h₁ z = deriv h₂ z ∧ deriv (deriv h₁) z = deriv (deriv h₂) z ∧
      normalFactor h₁ z = normalFactor h₂ z ∧ graphCurvature h₁ z = graphCurvature h₂ z ∧
      ∀ θ : ℝ, wallNormal h₁ θ z = wallNormal h₂ θ z ∧ wallParam h₁ θ z = wallParam h₂ θ z := by
  have hEv : h₁ =ᶠ[𝓝 z] h₂ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hz) fun t ht => hEq (Ioo_subset_Icc_self ht)
  have h0 : h₁ z = h₂ z := hEv.eq_of_nhds
  have hEvD : deriv h₁ =ᶠ[𝓝 z] deriv h₂ := hEv.deriv
  have h1 : deriv h₁ z = deriv h₂ z := hEvD.eq_of_nhds
  have h2 : deriv (deriv h₁) z = deriv (deriv h₂) z := hEvD.deriv.eq_of_nhds
  have hNF : normalFactor h₁ z = normalFactor h₂ z := by simp [normalFactor, h1]
  have hCurv : graphCurvature h₁ z = graphCurvature h₂ z := by
    simp [graphCurvature, h0, hNF, h2]
  refine ⟨h0, h1, h2, hNF, hCurv, fun θ => ⟨?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [wallNormal, hNF, h1]
  · ext i; fin_cases i <;> simp [wallParam, h0]

private theorem isFiniteMeasure_rampSlab_Icc_bound {h : ℝ → ℝ} (hUp : ∀ z, h z ≤ 11 / 10)
    (a₀ b₀ : ℝ) : IsFiniteMeasure (volume.restrict (rampSlab h (Icc a₀ b₀))) := by
  let B : ℝ := |a₀| + |b₀|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hSub : rampSlab h (Icc a₀ b₀) ⊆ Metric.closedBall (0 : Cartesian) (B + 2) := by
    intro x hx
    let y : Transverse := WithLp.toLp 2 ![x 0, x 1]
    have hY : ‖y‖ ≤ (11 / 10 : ℝ) := hx.2.le.trans (hUp (x 2))
    have hX : |x 2| ≤ B := abs_le.mpr
      ⟨by linarith [neg_abs_le a₀, abs_nonneg b₀, hx.1.1],
       by linarith [le_abs_self b₀, abs_nonneg a₀, hx.1.2]⟩
    have hNormSq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [y, Fin.sum_univ_three, Fin.sum_univ_two]
    have hYSq := (sq_le_sq₀ (norm_nonneg y) (by norm_num)).mpr hY
    have hXSq := (sq_le_sq₀ (abs_nonneg _) hB).mpr hX
    rw [sq_abs] at hXSq
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by positivity), hNormSq]
    nlinarith [hYSq, hXSq, hB]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact ((Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := B + 2)).subset hSub).measure_lt_top

private theorem memLp_pressure_rampSlab_of_capillary {R T : ℝ} {h : ℝ → ℝ}
    (hUp : ∀ z, h z ≤ 11 / 10) {u : Cartesian → Cartesian} {A : Cartesian → Tensor}
    {p : Cartesian → ℝ} (hSol : IsCapillarySolution R T h u A p) (a₀ b₀ : ℝ) :
    MemLp p 2 (volume.restrict (rampSlab h (Icc a₀ b₀))) := by
  let S := rampSlab h (Icc a₀ b₀)
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_rampSlab_Icc_bound hUp a₀ b₀
  have hSub : S ⊆ graphTube h := fun _ hx => hx.2
  have hDiff : MemLp (fun x => p x - stretchingPressure R (backgroundStrain R T)) 2
      (volume.restrict S) :=
    hSol.pressureL2.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hC : MemLp (fun _ : Cartesian => stretchingPressure R (backgroundStrain R T)) 2
      (volume.restrict S) := memLp_const _
  have hEq : p = (fun x => p x - stretchingPressure R (backgroundStrain R T)) +
      (fun _ => stretchingPressure R (backgroundStrain R T)) := by
    funext x; simp
  rw [hEq]
  exact hDiff.add hC

private theorem memLp_stressColumn_rampSlab {h : ℝ → ℝ} (_hUp : ∀ z, h z ≤ 11 / 10)
    {p : Cartesian → ℝ} {A : Cartesian → Tensor} (a₀ b₀ : ℝ)
    (hp : MemLp p 2 (volume.restrict (rampSlab h (Icc a₀ b₀))))
    (hA : MemLp A 2 (volume.restrict (rampSlab h (Icc a₀ b₀)))) :
    MemLp (fun x => stressColumn p A x 2) 2 (volume.restrict (rampSlab h (Icc a₀ b₀))) := by
  let S := rampSlab h (Icc a₀ b₀)
  let e2 : Cartesian := EuclideanSpace.single 2 1
  let proj2 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let ev2 : Tensor →L[ℝ] ℝ :=
    ({ toFun := fun A : Tensor => proj2 (A e2)
       map_add' := fun A B => by simp
       map_smul' := fun c A => by simp } : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
  let strainLM : Tensor →L[ℝ] Tensor :=
    ({ toFun := strain
       map_add' := fun X Y => by ext v i; simp [strain]; ring
       map_smul' := fun c X => by ext v i; simp [strain]; ring } : Tensor →ₗ[ℝ] Tensor).toContinuousLinearMap
  have hA2 : MemLp (fun x => ev2 (strainLM (A x))) 2 (volume.restrict S) :=
    (ev2.comp strainLM).comp_memLp' hA
  have hEq : (fun x => stressColumn p A x 2) = fun x => 2 * ev2 (strainLM (A x)) - p x := by
    funext x
    simp [stressColumn, stress, ev2, proj2, strainLM, e2]
    ring
  rw [hEq]
  exact (hA2.const_mul 2).sub hp

private theorem ae_integrableOn_section_of_memLp_rampSlab {h : ℝ → ℝ} (hh : Measurable h)
    (hUp : ∀ z, h z ≤ 11 / 10) {F : Cartesian → ℝ} {a₀ b₀ : ℝ}
    (hF : MemLp F 2 (volume.restrict (rampSlab h (Icc a₀ b₀)))) :
    ∀ᵐ z ∂volume.restrict (Icc a₀ b₀),
      IntegrableOn (fun y : Transverse => F (sectionPoint y z)) (Metric.ball 0 (h z)) := by
  let S := rampSlab h (Icc a₀ b₀)
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Icc
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_rampSlab_Icc_bound hUp a₀ b₀
  have hIntS : Integrable (S.indicator F) volume :=
    IntegrableOn.integrable_indicator (hF.integrable one_le_two) hS
  have hMP := (AppA.Lemma03AffineTransport.measurePreserving_cartesianSplit (Fin.last 2)).symm
    (AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  have hComp : Integrable (fun q : Transverse × ℝ => S.indicator F (sectionPoint q.1 q.2))
      ((volume : Measure Transverse).prod volume) := by
    have h0 := (hMP.integrable_comp_emb
      ((AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv).symm.measurableEmbedding).mpr
      hIntS
    refine h0.congr (Eventually.of_forall fun q => ?_)
    have hEqPt : (AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv.symm q =
        sectionPoint q.1 q.2 := by
      change (AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).symm q = sectionPoint q.1 q.2
      rw [AppA.Lemma03AffineTransport.cartesianSplit_symm_apply, Fin.insertNth_last']
      ext i; fin_cases i <;> rfl
    dsimp only [Function.comp_apply]
    rw [hEqPt]
  have hSlice : ∀ᵐ z ∂volume,
      Integrable (fun y : Transverse => S.indicator F (sectionPoint y z)) volume :=
    hComp.prod_left_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hSlice] with z hz hIz
  have hInd : (fun y : Transverse => S.indicator F (sectionPoint y z)) =
      (Metric.ball (0 : Transverse) (h z)).indicator (fun y => F (sectionPoint y z)) := by
    funext y
    have hy : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = y := by ext i; fin_cases i <;> rfl
    by_cases hyB : y ∈ Metric.ball (0 : Transverse) (h z)
    · have hMem : sectionPoint y z ∈ S := by
        refine ⟨hz, ?_⟩
        change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h z
        rw [hy]
        simpa [Metric.mem_ball, dist_zero_right] using hyB
      rw [indicator_of_mem hMem, indicator_of_mem hyB]
    · have hNotMem : sectionPoint y z ∉ S := fun hIn => hyB (by
        have hN := hIn.2
        change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h z at hN
        rw [hy] at hN
        simpa [Metric.mem_ball, dist_zero_right] using hN)
      rw [indicator_of_notMem hNotMem, indicator_of_notMem hyB]
  rw [hInd] at hIz
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hIz

private theorem localized_difference_properties {T' : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hBand₁ : ∀ ζ, 9 / 10 ≤ h₁ ζ ∧ h₁ ζ ≤ 11 / 10)
    (hBand₂ : ∀ ζ, 9 / 10 ≤ h₂ ζ ∧ h₂ ζ ≤ 11 / 10)
    {u₁ u₂ : Cartesian → Cartesian} {A₁ A₂ : Cartesian → Tensor} {p₁ p₂ : Cartesian → ℝ}
    (hSol₁ : IsFixedForceSolution 1 T' h₁ u₁ A₁ p₁)
    (hSol₂ : IsFixedForceSolution 1 T' h₂ u₂ A₂ p₂)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (hEq : EqOn h₁ h₂ (Icc a₀ b₀)) :
    let S := rampSlab h₁ (Icc a₀ b₀)
    let S₀ := rampSlab h₁ (Ioo a₀ b₀)
    let w := fun x => u₂ x - u₁ x
    let D := fun x => A₂ x - A₁ x
    let q := fun x => p₂ x - p₁ x
    rampSlab h₂ (Ioo a₀ b₀) = S₀ ∧
    rampSlab h₂ (Icc a₀ b₀) = S ∧
    WeakDerivative volume S w D ∧
    MemLp w 2 (volume.restrict S) ∧
    MemLp D 2 (volume.restrict S) ∧
    MemLp q 2 (volume.restrict S) ∧
    (∀ φ : ℝ, ∀ᵐ x ∂volume.restrict S, w (rotateCartesian φ x) = rotateCartesian φ (w x)) ∧
    (∀ᵐ x ∂volume.restrict S, -x 1 * w x 0 + x 0 * w x 1 = 0) ∧
    (∀ᵐ x ∂volume.restrict S, divergenceOf (D x) = 0) ∧
    (∀ θA : Real.Angle, (fun x => q (rotation θA x)) =ᵐ[volume.restrict S₀] q) ∧
    EndSupportedWeakTraction S a₀ b₀ q D ∧
    (∀ᵐ z ∂volume.restrict (Icc a₀ b₀),
      (∫ y in Metric.ball (0 : Transverse) (h₁ z), stressColumn q D (sectionPoint y z) 2) = 0) := by
  intro S S₀ w D q
  have hSameIoo : rampSlab h₂ (Ioo a₀ b₀) = S₀ := by
    ext x
    exact and_congr_right fun hx => by rw [hEq (Ioo_subset_Icc_self hx)]
  have hSameIcc : rampSlab h₂ (Icc a₀ b₀) = S := by
    ext x
    exact and_congr_right fun hx => by rw [hEq hx]
  have hS_meas : MeasurableSet S := measurableSet_rampSlab hh₁.continuous.measurable measurableSet_Icc
  have hS₀_meas : MeasurableSet S₀ := measurableSet_rampSlab hh₁.continuous.measurable measurableSet_Ioo
  have hS_sub₁ : S ⊆ graphTube h₁ := fun _ hx => hx.2
  have hS_sub₂ : S ⊆ graphTube h₂ := fun _ hx => by rw [← hSameIcc] at hx; exact hx.2
  have hG₁_open : IsOpen (graphTube h₁) := isOpen_graphTube hh₁.continuous
  have hG₂_open : IsOpen (graphTube h₂) := isOpen_graphTube hh₂.continuous
  have hu₁_L2 : MemLp u₁ 2 (volume.restrict S) := (hSol₁.locallyH1 a₀ b₀).1
  have hA₁_L2 : MemLp A₁ 2 (volume.restrict S) := (hSol₁.locallyH1 a₀ b₀).2
  have hu₂_L2 : MemLp u₂ 2 (volume.restrict S) := by rw [← hSameIcc]; exact (hSol₂.locallyH1 a₀ b₀).1
  have hA₂_L2 : MemLp A₂ 2 (volume.restrict S) := by rw [← hSameIcc]; exact (hSol₂.locallyH1 a₀ b₀).2
  have hp₁_L2 : MemLp p₁ 2 (volume.restrict S) :=
    memLp_pressure_rampSlab_of_capillary (fun z => (hBand₁ z).2) hSol₁.toIsCapillarySolution a₀ b₀
  have hp₂_L2 : MemLp p₂ 2 (volume.restrict S) := by
    rw [← hSameIcc]
    exact memLp_pressure_rampSlab_of_capillary (fun z => (hBand₂ z).2) hSol₂.toIsCapillarySolution a₀ b₀
  have hw_L2 : MemLp w 2 (volume.restrict S) := hu₂_L2.sub hu₁_L2
  have hD_L2 : MemLp D 2 (volume.restrict S) := hA₂_L2.sub hA₁_L2
  have hq_L2 : MemLp q 2 (volume.restrict S) := hp₂_L2.sub hp₁_L2
  have hW_deriv : WeakDerivative volume S w D :=
    weakDerivative_sub_of_memLp
      (weakDerivative_mono hS_sub₁ hS_meas hG₁_open.measurableSet hSol₁.weakGradient)
      (weakDerivative_mono hS_sub₂ hS_meas hG₂_open.measurableSet hSol₂.weakGradient)
      hu₁_L2 hu₂_L2 hA₁_L2 hA₂_L2
  have hRes₁ : volume.restrict S ≤ volume.restrict (graphTube h₁) := Measure.restrict_mono hS_sub₁ le_rfl
  have hRes₂ : volume.restrict S ≤ volume.restrict (graphTube h₂) := Measure.restrict_mono hS_sub₂ le_rfl
  have hRotW : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict S, w (rotateCartesian φ x) = rotateCartesian φ (w x) := by
    intro φ
    filter_upwards [(hSol₂.axisymmetric φ).filter_mono (ae_mono hRes₂),
      (hSol₁.axisymmetric φ).filter_mono (ae_mono hRes₁)] with x hx₂ hx₁
    simp only [w, hx₂, hx₁]
    ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  have hSwirlW : ∀ᵐ x ∂volume.restrict S, -x 1 * w x 0 + x 0 * w x 1 = 0 := by
    filter_upwards [hSol₂.swirlFree.filter_mono (ae_mono hRes₂),
      hSol₁.swirlFree.filter_mono (ae_mono hRes₁)] with x hx₂ hx₁
    have hAlg : -x 1 * (u₂ x - u₁ x) 0 + x 0 * (u₂ x - u₁ x) 1 =
        (-x 1 * u₂ x 0 + x 0 * u₂ x 1) - (-x 1 * u₁ x 0 + x 0 * u₁ x 1) := by
      simp [PiLp.sub_apply]; ring
    change -x 1 * (u₂ x - u₁ x) 0 + x 0 * (u₂ x - u₁ x) 1 = 0
    rw [hAlg, hx₂, hx₁, sub_zero]
  have hDivD : ∀ᵐ x ∂volume.restrict S, divergenceOf (D x) = 0 := by
    filter_upwards [hSol₂.divergenceFree.filter_mono (ae_mono hRes₂),
      hSol₁.divergenceFree.filter_mono (ae_mono hRes₁)] with x hx₂ hx₁
    have hSub : divergenceOf (A₂ x - A₁ x) = divergenceOf (A₂ x) - divergenceOf (A₁ x) := by
      simp [divergenceOf]
    change divergenceOf (A₂ x - A₁ x) = 0
    rw [hSub, hx₂, hx₁, sub_zero]
  have hS₀SubS : S₀ ⊆ S := rampSlab_mono h₁ Ioo_subset_Icc_self
  have hS₀Res : volume.restrict S₀ ≤ volume.restrict S := Measure.restrict_mono hS₀SubS le_rfl
  have hFinS : volume S < (⊤ : ENNReal) := by
    have hU := (isFiniteMeasure_rampSlab_Icc_bound (fun z => (hBand₁ z).2) a₀ b₀).measure_univ_lt_top
    rwa [Measure.restrict_apply_univ] at hU
  let _ : IsFiniteMeasure (volume.restrict S₀) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono hS₀SubS) hFinS).ne
  have hWallEq (ψ : Cartesian → Cartesian) {K : Set ℝ} (_hK : IsCompact K) (hKSub : K ⊆ Ioo a₀ b₀)
      (hZero : ∀ x, x 2 ∉ K → ψ x = 0) :
      capillaryWallPairing h₂ ψ = capillaryWallPairing h₁ ψ := by
    unfold capillaryWallPairing
    congr 1; funext z
    by_cases hzK : z ∈ K
    · obtain ⟨hzEq, _, _, hNFEq, hCurvEq, hW⟩ :=
        eqOn_open_agree_geom (hKSub hzK) hEq
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [(hW θ).1, (hW θ).2, hCurvEq, hzEq, hNFEq]
    · apply intervalIntegral.integral_congr
      intro θ _
      have h1 : (wallParam h₂ θ z) 2 = z := rfl
      have h2 : (wallParam h₁ θ z) 2 = z := rfl
      dsimp only
      rw [hZero _ (by rw [h1]; exact hzK), hZero _ (by rw [h2]; exact hzK)]
      simp
  have hTest1 : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a₀ b₀ ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
      (∫ x in S₀, frobeniusPairing (stress 1 (p₁ x) (A₁ x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing h₁ ψ := by
    intro ψ hψ ⟨K, hK, hKSub, hZero⟩
    have hTubeTest : IsTubeTest ψ := by
      refine ⟨hψ, ?_⟩
      by_cases hKE : K = ∅
      · exact ⟨0, fun x _ => hZero x (by simp [hKE])⟩
      obtain ⟨M_K, hMK⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
      exact ⟨M_K + 1, fun x hx => hZero x fun hxK =>
        not_le.mpr (abs_lt.mpr ⟨by linarith [abs_le.mp (show |x 2| ≤ M_K by
          simpa using hMK (x 2) hxK)], by linarith [abs_le.mp (show |x 2| ≤ M_K by
          simpa using hMK (x 2) hxK)]⟩) hx⟩
    have hDerivZero (x : Cartesian) (hx : x 2 ∉ K) : fderiv ℝ ψ x = 0 := by
      have hOpenK : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Kᶜ) :=
        hK.isClosed.isOpen_compl.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous
      have hEv : ψ =ᶠ[𝓝 x] 0 := Eventually.mono (hOpenK.mem_nhds hx) fun y hy => hZero y hy
      rw [hEv.fderiv_eq]; simp
    have hTubeToSlab :
        (∫ x in S₀, frobeniusPairing (stress 1 (p₁ x) (A₁ x)) (fderiv ℝ ψ x)) =
          ∫ x in graphTube h₁, frobeniusPairing (stress 1 (p₁ x) (A₁ x)) (fderiv ℝ ψ x) := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hG₁_open.measurableSet
        (fun _ hx => hx.2) fun x ⟨hxG, hxNot⟩ => ?_
      have hxNotK : x 2 ∉ K := fun hxK => hxNot ⟨hKSub hxK, hxG⟩
      simp [hDerivZero x hxNotK, frobeniusPairing]
    rw [hTubeToSlab, hSol₁.weakTraction ψ hTubeTest]
  have hTest2 : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a₀ b₀ ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
      (∫ x in S₀, frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing h₂ ψ := by
    intro ψ hψ ⟨K, hK, hKSub, hZero⟩
    have hTubeTest : IsTubeTest ψ := by
      refine ⟨hψ, ?_⟩
      by_cases hKE : K = ∅
      · exact ⟨0, fun x _ => hZero x (by simp [hKE])⟩
      obtain ⟨M_K, hMK⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
      exact ⟨M_K + 1, fun x hx => hZero x fun hxK =>
        not_le.mpr (abs_lt.mpr ⟨by linarith [abs_le.mp (show |x 2| ≤ M_K by
          simpa using hMK (x 2) hxK)], by linarith [abs_le.mp (show |x 2| ≤ M_K by
          simpa using hMK (x 2) hxK)]⟩) hx⟩
    have hDerivZero (x : Cartesian) (hx : x 2 ∉ K) : fderiv ℝ ψ x = 0 := by
      have hOpenK : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Kᶜ) :=
        hK.isClosed.isOpen_compl.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous
      have hEv : ψ =ᶠ[𝓝 x] 0 := Eventually.mono (hOpenK.mem_nhds hx) fun y hy => hZero y hy
      rw [hEv.fderiv_eq]; simp
    have hTubeToSlab :
        (∫ x in S₀, frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ ψ x)) =
          ∫ x in graphTube h₂, frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ ψ x) := by
      rw [← hSameIoo]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hG₂_open.measurableSet
        (fun _ hx => hx.2) fun x ⟨hxG, hxNot⟩ => ?_
      have hxNotK : x 2 ∉ K := fun hxK => hxNot ⟨hKSub hxK, hxG⟩
      simp [hDerivZero x hxNotK, frobeniusPairing]
    rw [hTubeToSlab, hSol₂.weakTraction ψ hTubeTest]
  have hIntStressPair (pg : Cartesian → ℝ) (Ag : Cartesian → Tensor)
      (hpg : MemLp pg 2 (volume.restrict S₀)) (hAg : MemLp Ag 2 (volume.restrict S₀))
      (ψ : Cartesian → Cartesian) (hψ : ContDiff ℝ 1 ψ)
      {K : Set ℝ} (hK : IsCompact K) (_hZero : ∀ x, x 2 ∉ K → ψ x = 0) :
      IntegrableOn (fun x => frobeniusPairing (stress 1 (pg x) (Ag x)) (fderiv ℝ ψ x)) S₀ := by
    have hFin : volume (rampSlab h₁ (Icc a₀ b₀)) < ⊤ := by
      have hU := (isFiniteMeasure_rampSlab_Icc_bound (fun z => (hBand₁ z).2) a₀ b₀).measure_univ_lt_top
      rwa [Measure.restrict_apply_univ] at hU
    have hCpt : IsCompact (Icc a₀ b₀ ×ˢ Metric.closedBall (0 : Transverse) 2) :=
      isCompact_Icc.prod (isCompact_closedBall 0 2)
    let pack := fun p : ℝ × Transverse => sectionPoint p.2 p.1
    have hPackCont : Continuous pack := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj 0).continuous.comp continuous_snd
      · exact (EuclideanSpace.proj 1).continuous.comp continuous_snd
      · exact continuous_fst
    obtain ⟨Bψ, hBψ⟩ := (hCpt.image hPackCont).exists_bound_of_continuousOn
      (hψ.continuous_fderiv one_ne_zero).continuousOn
    have hFrobBound : ∀ᵐ x ∂volume.restrict S₀,
        ‖frobeniusPairing (stress 1 (pg x) (Ag x)) (fderiv ℝ ψ x)‖ ≤
          3 * (2 * ‖Ag x‖ + |pg x|) * max Bψ 0 := by
      filter_upwards [ae_restrict_mem hS₀_meas] with x hx
      have hxPack : x ∈ pack '' (Icc a₀ b₀ ×ˢ Metric.closedBall (0 : Transverse) 2) := by
        refine ⟨(x 2, WithLp.toLp 2 ![x 0, x 1]), ⟨Ioo_subset_Icc_self hx.1, ?_⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact hx.2.le.trans ((hBand₁ (x 2)).2.trans (by norm_num))
        · ext i; fin_cases i <;> rfl
      have hDf : ‖fderiv ℝ ψ x‖ ≤ max Bψ 0 := (hBψ x hxPack).trans (le_max_left _ _)
      have hSt : ‖stress 1 (pg x) (Ag x)‖ ≤ 2 * ‖Ag x‖ + |pg x| := by
        have hStr : ‖strain (Ag x)‖ ≤ ‖Ag x‖ := by
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro v
          simp only [strain]
          have h1 := ((Ag x).le_opNorm v)
          have h2 : ‖(Ag x).adjoint v‖ ≤ ‖Ag x‖ * ‖v‖ := by
            by_cases hz : (Ag x).adjoint v = 0
            · simp [hz]; positivity
            have hSq : ‖(Ag x).adjoint v‖ ^ 2 ≤ (‖Ag x‖ * ‖v‖) * ‖(Ag x).adjoint v‖ := by
              rw [sq, ← real_inner_self_eq_norm_mul_norm, ContinuousLinearMap.adjoint_inner_left]
              calc
                ⟪v, Ag x ((Ag x).adjoint v)⟫_ℝ ≤ ‖v‖ * ‖Ag x ((Ag x).adjoint v)‖ :=
                  real_inner_le_norm _ _
                _ ≤ ‖v‖ * (‖Ag x‖ * ‖(Ag x).adjoint v‖) :=
                  mul_le_mul_of_nonneg_left ((Ag x).le_opNorm _) (norm_nonneg _)
                _ = (‖Ag x‖ * ‖v‖) * ‖(Ag x).adjoint v‖ := by ring
            exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hz)
          calc
            ‖((1 / 2 : ℝ) • (Ag x + (Ag x).adjoint)) v‖
              = (1 / 2 : ℝ) * ‖Ag x v + (Ag x).adjoint v‖ := by
                  simp only [smul_apply, add_apply, norm_smul, Real.norm_eq_abs]
                  norm_num
            _ ≤ (1 / 2 : ℝ) * (‖Ag x‖ * ‖v‖ + ‖Ag x‖ * ‖v‖) := by
                  gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
            _ = ‖Ag x‖ * ‖v‖ := by ring
        have hEqS : stress 1 (pg x) (Ag x) = (2 : ℝ) • strain (Ag x) -
            pg x • ContinuousLinearMap.id ℝ Cartesian := by
          ext v i; simp [stress]; ring
        rw [hEqS]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hStr (by norm_num)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      have hFrob : ‖frobeniusPairing (stress 1 (pg x) (Ag x)) (fderiv ℝ ψ x)‖ ≤
          3 * ‖stress 1 (pg x) (Ag x)‖ * ‖fderiv ℝ ψ x‖ := by
        rw [Real.norm_eq_abs]
        unfold frobeniusPairing
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hEach (j : Fin 3) :
            |⟪stress 1 (pg x) (Ag x) (EuclideanSpace.single j 1),
                fderiv ℝ ψ x (EuclideanSpace.single j 1)⟫_ℝ| ≤
              ‖stress 1 (pg x) (Ag x)‖ * ‖fderiv ℝ ψ x‖ := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hE : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by simp
          calc
            _ ≤ (‖stress 1 (pg x) (Ag x)‖ * 1) * (‖fderiv ℝ ψ x‖ * 1) :=
              mul_le_mul ((stress 1 (pg x) (Ag x)).le_opNorm _ |>.trans_eq (by rw [hE]))
                ((fderiv ℝ ψ x).le_opNorm _ |>.trans_eq (by rw [hE]))
                (norm_nonneg _) (by positivity)
            _ = _ := by ring
        calc
          _ ≤ ∑ _j : Fin 3, ‖stress 1 (pg x) (Ag x)‖ * ‖fderiv ℝ ψ x‖ :=
            Finset.sum_le_sum fun j _ => hEach j
          _ = 3 * ‖stress 1 (pg x) (Ag x)‖ * ‖fderiv ℝ ψ x‖ := by simp; ring
      exact hFrob.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSt (by norm_num)) hDf
        (norm_nonneg _) (by positivity))
    have hDom : MemLp (fun x => 3 * (2 * ‖Ag x‖ + |pg x|) * max Bψ 0) 2 (volume.restrict S₀) :=
      (((hAg.norm.const_mul 2).add hpg.norm).const_mul 3).mul_const (max Bψ 0)
    have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (stress 1 (pg x) (Ag x)) (fderiv ℝ ψ x))
        (volume.restrict S₀) := by
      unfold frobeniusPairing
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      have hDfC : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) :=
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j (1 : ℝ))).continuous).comp
          (hψ.continuous_fderiv one_ne_zero)
      have hStM : AEStronglyMeasurable
          (fun x => stress 1 (pg x) (Ag x) (EuclideanSpace.single j (1 : ℝ))) (volume.restrict S₀) := by
        let ej : Cartesian := EuclideanSpace.single j 1
        have hEq : (fun x => stress 1 (pg x) (Ag x) ej) =
            fun x => (2 : ℝ) • strain (Ag x) ej - pg x • ej := by
          funext x; simp [stress, ej]; abel
        rw [hEq]
        let strainLM : Tensor →L[ℝ] Tensor :=
          ({ toFun := strain
             map_add' := fun X Y => by ext v i; simp [strain]; ring
             map_smul' := fun c X => by ext v i; simp [strain]; ring } : Tensor →ₗ[ℝ] Tensor).toContinuousLinearMap
        let evj : Tensor →L[ℝ] Cartesian :=
          (ContinuousLinearMap.apply ℝ Cartesian ej).comp strainLM
        exact ((evj.continuous.comp_aestronglyMeasurable hAg.aestronglyMeasurable).const_smul (2 : ℝ)).sub
          (hpg.aestronglyMeasurable.smul_const ej)
      exact hStM.inner hDfC.aestronglyMeasurable
    exact (hDom.integrable one_le_two).mono' hMeas hFrobBound
  have hSmoothZero :
      ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ →
        (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a₀ b₀ ∧ ∀ x, x 2 ∉ K → ψ x = 0) →
        (∫ x in S₀, frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) = 0 := by
    intro ψ hψ ⟨K, hK, hKSub, hZero⟩
    have h1 := hTest1 ψ hψ ⟨K, hK, hKSub, hZero⟩
    have h2 := hTest2 ψ hψ ⟨K, hK, hKSub, hZero⟩
    have hW := hWallEq ψ hK hKSub hZero
    have hI1 := hIntStressPair p₁ A₁ (hp₁_L2.mono_measure hS₀Res) (hA₁_L2.mono_measure hS₀Res) ψ hψ hK hZero
    have hI2 := hIntStressPair p₂ A₂ (hp₂_L2.mono_measure hS₀Res) (hA₂_L2.mono_measure hS₀Res) ψ hψ hK hZero
    have hSub : (fun x => frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ ψ x)) =
        fun x => frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ ψ x) -
          frobeniusPairing (stress 1 (p₁ x) (A₁ x)) (fderiv ℝ ψ x) := by
      funext x
      have hSt : stress 1 (q x) (D x) = stress 1 (p₂ x) (A₂ x) - stress 1 (p₁ x) (A₁ x) := by
        ext v i; simp [q, D, stress, strain, map_sub]; ring
      rw [hSt]
      simp [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    rw [hSub, integral_sub hI2 hI1, h2, h1, hW, sub_self]
  have hEndIoo : EndSupportedWeakTraction S₀ a₀ b₀ q D :=
    endSupportedWeakTraction_of_smooth_zero (hh₁.of_le (by norm_num))
      (fun z => by linarith [(hBand₁ z).1]) hab
      (hq_L2.mono_measure hS₀Res) (hD_L2.mono_measure hS₀Res) hSmoothZero
  have hEndIcc : EndSupportedWeakTraction S a₀ b₀ q D :=
    endSupportedWeakTraction_Icc_of_Ioo hh₁.continuous hEndIoo
  have hRotP₁ : ∀ θA : Real.Angle,
      (fun x => p₁ (rotation θA x)) =ᵐ[volume.restrict S₀] p₁ := by
    refine ae_rotation_invariant_pressure_of_weakTraction hh₁
      (fun z => by linarith [(hBand₁ z).1]) hab
      (weakDerivative_mono hS₀SubS hS₀_meas hS_meas (weakDerivative_mono hS_sub₁ hS_meas hG₁_open.measurableSet hSol₁.weakGradient))
      (hu₁_L2.mono_measure hS₀Res) (hA₁_L2.mono_measure hS₀Res) (hp₁_L2.mono_measure hS₀Res)
      (fun φ => (hSol₁.axisymmetric φ).filter_mono (ae_mono (Measure.restrict_mono (hS₀SubS.trans hS_sub₁) le_rfl)))
      hTest1
  have hRotP₂ : ∀ θA : Real.Angle,
      (fun x => p₂ (rotation θA x)) =ᵐ[volume.restrict S₀] p₂ := by
    have hS₀₂ : S₀ = rampSlab h₂ (Ioo a₀ b₀) := hSameIoo.symm
    have hWD₂' := hS₀₂ ▸ weakDerivative_mono hS₀SubS hS₀_meas hS_meas
      (weakDerivative_mono hS_sub₂ hS_meas hG₂_open.measurableSet hSol₂.weakGradient)
    have hu₂' := hS₀₂ ▸ hu₂_L2.mono_measure hS₀Res
    have hA₂' := hS₀₂ ▸ hA₂_L2.mono_measure hS₀Res
    have hp₂' := hS₀₂ ▸ hp₂_L2.mono_measure hS₀Res
    have hAxi₂' : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h₂ (Ioo a₀ b₀)),
        u₂ (rotateCartesian φ x) = rotateCartesian φ (u₂ x) := fun φ =>
      hS₀₂ ▸ (hSol₂.axisymmetric φ).filter_mono
        (ae_mono (Measure.restrict_mono (hS₀SubS.trans hS_sub₂) le_rfl))
    have hTest₂' := hS₀₂ ▸ hTest2
    rw [hS₀₂]
    exact ae_rotation_invariant_pressure_of_weakTraction hh₂
      (fun z => by linarith [(hBand₂ z).1]) hab hWD₂' hu₂' hA₂' hp₂' hAxi₂' hTest₂'
  have hRotQ : ∀ θA : Real.Angle, (fun x => q (rotation θA x)) =ᵐ[volume.restrict S₀] q := by
    intro θA
    filter_upwards [hRotP₂ θA, hRotP₁ θA] with x hx₂ hx₁
    simp [q, hx₂, hx₁]
  have hForceDiff : ∀ᵐ z ∂volume.restrict (Icc a₀ b₀),
      (∫ y in Metric.ball (0 : Transverse) (h₁ z), stressColumn q D (sectionPoint y z) 2) = 0 := by
    have hIooAe : ∀ᵐ z ∂volume.restrict (Icc a₀ b₀), z ∈ Ioo a₀ b₀ := by
      have hNull : volume (Icc a₀ b₀ \ Ioo a₀ b₀) = 0 := by
        have hSub : Icc a₀ b₀ \ Ioo a₀ b₀ ⊆ ({a₀, b₀} : Set ℝ) := by
          intro z ⟨hz1, hz2⟩
          rcases lt_or_eq_of_le hz1.1 with h1 | rfl
          · rcases lt_or_eq_of_le hz1.2 with h2 | rfl
            · exact False.elim (hz2 ⟨h1, h2⟩)
            · simp
          · simp
        exact measure_mono_null hSub (by
          rw [show ({a₀, b₀} : Set ℝ) = {a₀} ∪ {b₀} from rfl]
          exact measure_union_null Real.volume_singleton Real.volume_singleton)
      rw [ae_iff, Measure.restrict_apply']
      · simp only [mem_Ioo, not_and, not_lt]
        have hSub : {x | a₀ < x → b₀ ≤ x} ∩ Icc a₀ b₀ ⊆ Icc a₀ b₀ \ Ioo a₀ b₀ := by
          intro x ⟨hx1, hx2⟩
          exact ⟨hx2, fun ⟨ha, hb⟩ => absurd (hx1 ha) (not_le.mpr hb)⟩
        exact measure_mono_null hSub hNull
      · exact measurableSet_Icc
    have hInt1 := ae_integrableOn_section_of_memLp_rampSlab hh₁.continuous.measurable
      (fun z => (hBand₁ z).2) (memLp_stressColumn_rampSlab (fun z => (hBand₁ z).2) a₀ b₀ hp₁_L2 hA₁_L2)
    have hInt2 := ae_integrableOn_section_of_memLp_rampSlab hh₁.continuous.measurable
      (fun z => (hBand₁ z).2) (memLp_stressColumn_rampSlab (fun z => (hBand₁ z).2) a₀ b₀ hp₂_L2 hA₂_L2)
    filter_upwards [hIooAe, ae_restrict_of_ae hSol₁.force, ae_restrict_of_ae hSol₂.force,
      hInt1, hInt2] with z hzIoo hF₁ hF₂ hI₁ hI₂
    obtain ⟨hzEq, _, _, hNFEq, _, _⟩ := eqOn_open_agree_geom hzIoo hEq
    have hSubCol (y : Transverse) :
        stressColumn q D (sectionPoint y z) 2 =
          stressColumn p₂ A₂ (sectionPoint y z) 2 - stressColumn p₁ A₁ (sectionPoint y z) 2 := by
      simp [stressColumn, q, D, stress, strain, map_sub]; ring
    simp_rw [hSubCol]
    have hF2 := hF₂
    rw [← hzEq, ← hNFEq] at hF2
    rw [integral_sub hI₂ hI₁]
    linarith [hF₁, hF2]
  exact ⟨hSameIoo, hSameIcc, hW_deriv, hw_L2, hD_L2, hq_L2, hRotW, hSwirlW, hDivD, hRotQ, hEndIcc, hForceDiff⟩

private theorem integrableOn_strainDensity_of_strainMemLp {Ω : Set Cartesian} {A : Cartesian → Tensor}
    (hA : MemLp (fun x => strain (A x)) 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => strainDensity (A x)) Ω := by
  unfold strainDensity gradientDensity
  refine integrable_finsetSum Finset.univ fun j _ => ?_
  have hM (v : Cartesian) : MemLp (fun x => strain (A x) v) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ Cartesian v).comp_memLp' hA
  have hInt (v : Cartesian) : Integrable (fun x => ‖strain (A x) v‖ ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm (hM v).aestronglyMeasurable).mp (hM v)
  exact hInt _

private theorem integrableOn_strainDensity_of_memLp {Ω : Set Cartesian} {A : Cartesian → Tensor}
    (hA : MemLp A 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => strainDensity (A x)) Ω := by
  let strainLM : Tensor →L[ℝ] Tensor :=
    ({ toFun := strain
       map_add' := fun X Y => by ext v i; simp [strain]; ring
       map_smul' := fun c X => by ext v i; simp [strain]; ring } : Tensor →ₗ[ℝ] Tensor).toContinuousLinearMap
  exact integrableOn_strainDensity_of_strainMemLp (strainLM.comp_memLp' hA)

private theorem strainEnergy_decay_of_eqOn_interval
    {C₃ θ : ℝ} (hC₃ : 0 ≤ C₃) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hL3 : ∀ (M T : ℝ) (h : ℝ → ℝ), 1 ≤ M → ContDiff ℝ 2 h →
      (∀ z : ℝ, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z : ℝ, |deriv h z| ≤ 1 / 40) →
      (∀ z : ℝ, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z ∉ Icc (-M) M, h z = 1) →
      ∃ u A p, IsFixedForceSolution 1 T h u A p ∧
        (∀ u' A' p', IsCapillarySolution 1 T h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p) ∧
        ∀ δ : ℝ, (∀ z : ℝ, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) →
          Real.sqrt (∫ x in graphTube h, strainDensity (A x - stretchingGradient (backgroundStrain 1 T))) ≤
            C₃ * (1 + M) ^ (3 / 2 : ℝ) * (1 + |T|) * δ)
    (hC2 : ∀ (h : ℝ → ℝ) (a b : ℝ), ContDiff ℝ 2 h →
      (∀ z : ℝ, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z : ℝ, |deriv h z| ≤ 1 / 40) →
      (∀ z : ℝ, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      ∀ (w : Cartesian → Cartesian) (p : Cartesian → ℝ) (A : Cartesian → Tensor),
        WeakDerivative volume (tubeSegment h a b) w A →
        MemLp w 2 (volume.restrict (tubeSegment h a b)) →
        MemLp A 2 (volume.restrict (tubeSegment h a b)) →
        MemLp p 2 (volume.restrict (tubeSegment h a b)) →
        (∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (tubeSegment h a b), w (rotateCartesian φ x) = rotateCartesian φ (w x)) →
        (∀ᵐ x ∂volume.restrict (tubeSegment h a b), -x 1 * w x 0 + x 0 * w x 1 = 0) →
        (∀ᵐ x ∂volume.restrict (tubeSegment h a b), divergenceOf (A x) = 0) →
        EndSupportedWeakTraction (tubeSegment h a b) a b p A →
        (∀ᵐ z ∂volume.restrict (Icc a b),
          (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0) →
        ∀ d : ℝ, 1 ≤ d → d ≤ (b - a) / 2 →
          strainEnergy h A a b d ≤ θ ^ ⌊(d - 1) / 3⌋ * strainEnergy h A a b 0)
    {K M T' : ℝ} (hM : 1 ≤ M) (hT' : |T'| ≤ 2 * K)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hBand₁ : ∀ ζ, 9 / 10 ≤ h₁ ζ ∧ h₁ ζ ≤ 11 / 10)
    (hBand₂ : ∀ ζ, 9 / 10 ≤ h₂ ζ ∧ h₂ ζ ≤ 11 / 10)
    (hSlope₁ : ∀ ζ, |deriv h₁ ζ| ≤ 1 / 40)
    (hSlope₂ : ∀ ζ, |deriv h₂ ζ| ≤ 1 / 40)
    (hCurv₁ : ∀ ζ, |h₁ ζ * deriv (deriv h₁) ζ| ≤ 1 / 40)
    (hCurv₂ : ∀ ζ, |h₂ ζ * deriv (deriv h₂) ζ| ≤ 1 / 40)
    (hIt2₁ : ∀ ζ, |deriv (deriv h₁) ζ| ≤ 1 / 40)
    (hIt2₂ : ∀ ζ, |deriv (deriv h₂) ζ| ≤ 1 / 40)
    (hFlat₁ : ∀ ζ ∉ Icc (-(2 * (M + 1))) (2 * (M + 1)), h₁ ζ = 1)
    (hFlat₂ : ∀ ζ ∉ Icc (-(2 * (M + 1))) (2 * (M + 1)), h₂ ζ = 1)
    {u₁ u₂ : Cartesian → Cartesian} {A₁ A₂ : Cartesian → Tensor} {p₁ p₂ : Cartesian → ℝ}
    (hSol₁ : IsFixedForceSolution 1 T' h₁ u₁ A₁ p₁)
    (hSol₂ : IsFixedForceSolution 1 T' h₂ u₂ A₂ p₂)
    {a' d' : ℝ} (hd' : 8 ≤ d') (hEq : EqOn h₁ h₂ (Icc (a' - d') (a' + d'))) :
    (∫ x in rampSlab h₁ (Icc (a' - d' / 2 - 2) (a' + d' / 2 + 2)),
        strainDensity (A₂ x - A₁ x)) ≤
      (4 * (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 + 1) *
        (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋ := by
  let M' : ℝ := 2 * (M + 1)
  have hM' : 1 ≤ M' := by dsimp [M']; linarith
  have hDelta (h : ℝ → ℝ) (hB : ∀ ζ, 9 / 10 ≤ h ζ ∧ h ζ ≤ 11 / 10)
      (hS : ∀ ζ, |deriv h ζ| ≤ 1 / 40) (h2 : ∀ ζ, |deriv (deriv h) ζ| ≤ 1 / 40) (ζ : ℝ) :
      |h ζ - 1| ≤ 1 / 10 ∧ |deriv h ζ| ≤ 1 / 10 ∧ |deriv (deriv h) ζ| ≤ 1 / 10 := by
    have := hB ζ
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      (hS ζ).trans (by norm_num), (h2 ζ).trans (by norm_num)⟩
  obtain ⟨u₃₁, A₃₁, p₃₁, _, hUniq₁, hBd₁⟩ :=
    hL3 M' T' h₁ hM' hh₁ hBand₁ hSlope₁ hCurv₁ hFlat₁
  obtain ⟨u₃₂, A₃₂, p₃₂, _, hUniq₂, hBd₂⟩ :=
    hL3 M' T' h₂ hM' hh₂ hBand₂ hSlope₂ hCurv₂ hFlat₂
  have hA₁Ae := (hUniq₁ u₁ A₁ p₁ hSol₁.toIsCapillarySolution).2.1
  have hA₂Ae := (hUniq₂ u₂ A₂ p₂ hSol₂.toIsCapillarySolution).2.1
  let e' : ℝ := backgroundStrain 1 T'
  have hEqTube1 :
      (∫ x in graphTube h₁, strainDensity (A₁ x - stretchingGradient e')) =
        ∫ x in graphTube h₁, strainDensity (A₃₁ x - stretchingGradient e') := by
    apply integral_congr_ae
    filter_upwards [hA₁Ae] with x hx
    rw [hx]
  have hEqTube2 :
      (∫ x in graphTube h₂, strainDensity (A₂ x - stretchingGradient e')) =
        ∫ x in graphTube h₂, strainDensity (A₃₂ x - stretchingGradient e') := by
    apply integral_congr_ae
    filter_upwards [hA₂Ae] with x hx
    rw [hx]
  have hL3_1 := hBd₁ (1 / 10) (hDelta h₁ hBand₁ hSlope₁ hIt2₁)
  have hL3_2 := hBd₂ (1 / 10) (hDelta h₂ hBand₂ hSlope₂ hIt2₂)
  have hK0 : 0 ≤ K := by linarith [abs_nonneg T', hT']
  have hM13 : (1 + M') ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ) := by
    have hLe : 1 + M' ≤ 3 * (1 + M) := by dsimp [M']; linarith
    calc
      (1 + M') ^ (3 / 2 : ℝ) ≤ (3 * (1 + M)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hLe (by norm_num)
      _ = (3 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
  have hTLe : 1 + |T'| ≤ 2 * (1 + K) := by linarith
  let B_L3 : ℝ := C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ) * (2 * (1 + K)) * (1 / 10)
  have hBL3_nn : 0 ≤ B_L3 := by positivity
  have hSqrt₁ : Real.sqrt (∫ x in graphTube h₁, strainDensity (A₁ x - stretchingGradient e')) ≤ B_L3 := by
    rw [hEqTube1]
    refine hL3_1.trans ?_
    calc
      C₃ * (1 + M') ^ (3 / 2 : ℝ) * (1 + |T'|) * (1 / 10)
        ≤ C₃ * ((3 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ)) * (2 * (1 + K)) * (1 / 10) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hM13 hC₃) hTLe (by positivity) (by positivity))
              (by norm_num)
      _ = B_L3 := by dsimp only [B_L3]; ring
  have hSqrt₂ : Real.sqrt (∫ x in graphTube h₂, strainDensity (A₂ x - stretchingGradient e')) ≤ B_L3 := by
    rw [hEqTube2]
    refine hL3_2.trans ?_
    calc
      C₃ * (1 + M') ^ (3 / 2 : ℝ) * (1 + |T'|) * (1 / 10)
        ≤ C₃ * ((3 : ℝ) ^ (3 / 2 : ℝ) * (1 + M) ^ (3 / 2 : ℝ)) * (2 * (1 + K)) * (1 / 10) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hM13 hC₃) hTLe (by positivity) (by positivity))
              (by norm_num)
      _ = B_L3 := by dsimp only [B_L3]; ring
  have hSq₁ : (∫ x in graphTube h₁, strainDensity (A₁ x - stretchingGradient e')) ≤ B_L3 ^ 2 := by
    have hNn : 0 ≤ ∫ x in graphTube h₁, strainDensity (A₁ x - stretchingGradient e') :=
      setIntegral_nonneg (isOpen_graphTube hh₁.continuous).measurableSet fun x _ => strainDensity_nonneg _
    simpa only [Real.sq_sqrt hNn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt₁ 2
  have hSq₂ : (∫ x in graphTube h₂, strainDensity (A₂ x - stretchingGradient e')) ≤ B_L3 ^ 2 := by
    have hNn : 0 ≤ ∫ x in graphTube h₂, strainDensity (A₂ x - stretchingGradient e') :=
      setIntegral_nonneg (isOpen_graphTube hh₂.continuous).measurableSet fun x _ => strainDensity_nonneg _
    simpa only [Real.sq_sqrt hNn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt₂ 2
  have hab : a' - d' < a' + d' := by linarith
  obtain ⟨_, hSameIcc, hW_deriv, hw_L2, hD_L2, hq_L2, hRotW, hSwirlW, hDivD, _, hEndIcc, hForceDiff⟩ :=
    localized_difference_properties hh₁ hh₂ hBand₁ hBand₂ hSol₁ hSol₂ hab hEq
  let S := rampSlab h₁ (Icc (a' - d') (a' + d'))
  have hDecay := hC2 h₁ (a' - d') (a' + d') hh₁ hBand₁ hSlope₁ hCurv₁
    (fun x => u₂ x - u₁ x) (fun x => p₂ x - p₁ x) (fun x => A₂ x - A₁ x)
    hW_deriv hw_L2 hD_L2 hq_L2 hRotW hSwirlW hDivD hEndIcc hForceDiff
    (d' / 2 - 2) (by linarith) (by linarith)
  have hBandEq : a' - d' + (d' / 2 - 2) = a' - d' / 2 - 2 ∧
      a' + d' - (d' / 2 - 2) = a' + d' / 2 + 2 := ⟨by ring, by ring⟩
  have hEnergy0 : strainEnergy h₁ (fun x => A₂ x - A₁ x) (a' - d') (a' + d') 0 ≤
      4 * B_L3 ^ 2 := by
    change (∫ x in rampSlab h₁ (Icc (a' - d' + 0) (a' + d' - 0)),
        strainDensity (A₂ x - A₁ x)) ≤ 4 * B_L3 ^ 2
    rw [add_zero, sub_zero]
    have hIntDiff : IntegrableOn (fun x => strainDensity (A₂ x - A₁ x)) S :=
      integrableOn_strainDensity_of_memLp hD_L2
    have hInt1 : IntegrableOn (fun x => strainDensity (A₁ x - stretchingGradient e')) S := by
      have hSub : S ⊆ graphTube h₁ := fun _ hx => hx.2
      exact integrableOn_strainDensity_of_strainMemLp (hSol₁.strainL2.mono_measure (Measure.restrict_mono hSub le_rfl))
    have hInt2 : IntegrableOn (fun x => strainDensity (A₂ x - stretchingGradient e')) S := by
      have hSub : S ⊆ graphTube h₂ := fun _ hx => by
        dsimp only [S] at hx
        rw [← hSameIcc] at hx
        exact hx.2
      exact integrableOn_strainDensity_of_strainMemLp (hSol₂.strainL2.mono_measure (Measure.restrict_mono hSub le_rfl))
    have hPt (x : Cartesian) :
        strainDensity (A₂ x - A₁ x) ≤
          2 * (strainDensity (A₂ x - stretchingGradient e') +
            strainDensity (A₁ x - stretchingGradient e')) := by
      have hAlg : A₂ x - A₁ x = (A₂ x - stretchingGradient e') - (A₁ x - stretchingGradient e') := by
        ext v i; simp
      rw [hAlg]
      exact strainDensity_sub_le _ _
    have hSet1 : (∫ x in S, strainDensity (A₁ x - stretchingGradient e')) ≤
        ∫ x in graphTube h₁, strainDensity (A₁ x - stretchingGradient e') :=
      setIntegral_mono_set (integrableOn_strainDensity_of_strainMemLp hSol₁.strainL2)
        (Eventually.of_forall fun _ => strainDensity_nonneg _)
        (LE.le.eventuallyLE fun _ hx => hx.2)
    have hSet2 : (∫ x in S, strainDensity (A₂ x - stretchingGradient e')) ≤
        ∫ x in graphTube h₂, strainDensity (A₂ x - stretchingGradient e') :=
      setIntegral_mono_set (integrableOn_strainDensity_of_strainMemLp hSol₂.strainL2)
        (Eventually.of_forall fun _ => strainDensity_nonneg _)
        (LE.le.eventuallyLE fun _ hx => by
          dsimp only [S] at hx
          rw [← hSameIcc] at hx
          exact hx.2)
    calc
      ∫ x in S, strainDensity (A₂ x - A₁ x)
        ≤ ∫ x in S, 2 * (strainDensity (A₂ x - stretchingGradient e') +
            strainDensity (A₁ x - stretchingGradient e')) :=
          setIntegral_mono_on hIntDiff ((hInt2.add hInt1).const_mul 2)
            (measurableSet_rampSlab hh₁.continuous.measurable measurableSet_Icc) fun x _ => hPt x
      _ = 2 * ((∫ x in S, strainDensity (A₂ x - stretchingGradient e')) +
            (∫ x in S, strainDensity (A₁ x - stretchingGradient e'))) := by
          rw [integral_const_mul, integral_add hInt2 hInt1]
      _ ≤ 2 * (B_L3 ^ 2 + B_L3 ^ 2) := by gcongr; exact hSet2.trans hSq₂; exact hSet1.trans hSq₁
      _ = 4 * B_L3 ^ 2 := by ring
  let C_dec : ℝ := 4 * (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 + 1
  have hExp : B_L3 ^ 2 ≤ (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 *
      (1 + K) ^ 2 * (1 + M) ^ 3 := by
    have hPow3 : ((1 + M) ^ (3 / 2 : ℝ)) ^ 2 = (1 + M) ^ 3 := by
      rw [← Real.rpow_natCast ((1 + M) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_natCast]
    exact le_of_eq <| by
      calc
        B_L3 ^ 2 = (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 *
            (1 + K) ^ 2 * ((1 + M) ^ (3 / 2 : ℝ)) ^ 2 := by dsimp [B_L3]; ring
        _ = (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 *
            (1 + K) ^ 2 * (1 + M) ^ 3 := by rw [hPow3]
  have hDecay' : (∫ x in rampSlab h₁ (Icc (a' - d' / 2 - 2) (a' + d' / 2 + 2)),
      strainDensity (A₂ x - A₁ x)) ≤
      θ ^ ⌊(d' / 2 - 3) / 3⌋ * (4 * B_L3 ^ 2) := by
    unfold strainEnergy at hDecay
    rw [hBandEq.1, hBandEq.2] at hDecay
    have hAlg : d' / 2 - 2 - 1 = d' / 2 - 3 := by ring
    rw [hAlg] at hDecay
    exact hDecay.trans (mul_le_mul_of_nonneg_left hEnergy0 (zpow_nonneg hθ0.le ⌊(d' / 2 - 3) / 3⌋))
  refine hDecay'.trans ?_
  calc
    θ ^ ⌊(d' / 2 - 3) / 3⌋ * (4 * B_L3 ^ 2)
      ≤ θ ^ ⌊(d' / 2 - 3) / 3⌋ *
          (4 * ((C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 * (1 + K) ^ 2 * (1 + M) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num))
            (zpow_nonneg hθ0.le ⌊(d' / 2 - 3) / 3⌋)
    _ ≤ C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋ := by
          have hNn : 0 ≤ (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋ := by positivity
          have hC1 : 4 * (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 ≤ C_dec := by
            dsimp [C_dec]; linarith
          calc
            θ ^ ⌊(d' / 2 - 3) / 3⌋ *
                (4 * ((C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 * (1 + K) ^ 2 * (1 + M) ^ 3))
              = (4 * (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2) *
                  ((1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋) := by ring
            _ ≤ C_dec * ((1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋) :=
                  mul_le_mul_of_nonneg_right hC1 hNn
            _ = C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋ := by ring

/-! ## Section 4: Local `hB1` Schauder patch regularity and `C^{0,σ}` boundary comparison -/

private theorem pointwise_axisymmetric_of_continuous {h : ℝ → ℝ} (hh : Continuous h)
    {u : Cartesian → Cartesian} (huCont : ContinuousOn u (closure (graphTube h)))
    (huRot : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h),
      u (rotateCartesian φ x) = rotateCartesian φ (u x))
    (φ : ℝ) {x : Cartesian} (hx : x ∈ graphTube h) :
    u (rotateCartesian φ x) = rotateCartesian φ (u x) := by
  have hOpen : IsOpen (graphTube h) := isOpen_graphTube hh
  have hRotCont : Continuous (fun y : Cartesian => rotateCartesian φ y) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).sub
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    · exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    · exact (EuclideanSpace.proj 2).continuous
  have hPreRot : (fun y : Cartesian => rotateCartesian φ y) ⁻¹' graphTube h = graphTube h := by
    ext y
    have hNorm : ‖(WithLp.toLp 2 ![(rotateCartesian φ y) 0,
        (rotateCartesian φ y) 1] : Transverse)‖ =
        ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      congr 1
      simp only [rotateCartesian, Real.norm_eq_abs, sq_abs]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hId := Real.sin_sq_add_cos_sq φ
      nlinarith [hId, sq_nonneg (y 0), sq_nonneg (y 1)]
    have hZ : (rotateCartesian φ y) 2 = y 2 := rfl
    change ‖(WithLp.toLp 2 ![(rotateCartesian φ y) 0,
        (rotateCartesian φ y) 1] : Transverse)‖ < h ((rotateCartesian φ y) 2) ↔
      ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h (y 2)
    rw [hNorm, hZ]
  have hImgRot : (fun y : Cartesian => rotateCartesian φ y) '' graphTube h ⊆ graphTube h := by
    rintro _ ⟨y, hy, rfl⟩
    change rotateCartesian φ y ∈ graphTube h
    rw [← hPreRot] at hy
    exact hy
  have hMaps : MapsTo (fun y : Cartesian => rotateCartesian φ y)
      (closure (graphTube h)) (closure (graphTube h)) :=
    closure_minimal (fun y hy => subset_closure (hImgRot (mem_image_of_mem _ hy)))
      (isClosed_closure.preimage hRotCont)
  have hEqCl := eqOn_closure_of_ae_eq_open hOpen
    (huCont.comp hRotCont.continuousOn hMaps)
    (hRotCont.continuousOn.comp huCont (mapsTo_univ _ _))
    (huRot φ)
  exact hEqCl (subset_closure hx)

private theorem continuous_meridian_eq_axis_zero {h : ℝ → ℝ} (hh : Continuous h)
    (hPos : ∀ ζ, 0 < h ζ) {u : Cartesian → Cartesian}
    (huCont : ContinuousOn u (closure (graphTube h)))
    (huRot : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h),
      u (rotateCartesian φ x) = rotateCartesian φ (u x))
    (z : ℝ) : (u (meridianPoint 0 z)) 0 = 0 := by
  have hxMem : meridianPoint 0 z ∈ graphTube h := by
    change ‖(WithLp.toLp 2 ![0, 0] : Transverse)‖ < h z
    rw [show (WithLp.toLp 2 ![0, 0] : Transverse) = 0 by ext i; fin_cases i <;> rfl, norm_zero]
    exact hPos z
  have hEq := pointwise_axisymmetric_of_continuous hh huCont huRot Real.pi hxMem
  have hPtFix : rotateCartesian Real.pi (meridianPoint 0 z) = meridianPoint 0 z := by
    ext i; fin_cases i <;> simp [rotateCartesian, meridianPoint, Real.cos_pi, Real.sin_pi]
  rw [hPtFix] at hEq
  have hCoord0 := congrArg (fun v : Cartesian => v 0) hEq
  simp [rotateCartesian, Real.cos_pi, Real.sin_pi] at hCoord0
  linarith

private theorem hasDerivAt_meridianPoint (r₀ t : ℝ) :
    HasDerivAt (fun r : ℝ => meridianPoint r t) (EuclideanSpace.single 0 1) r₀ := by
  have hEq : (fun r : ℝ => meridianPoint r t) =
      fun r : ℝ => r • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
        t • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) := by
    funext r; ext i; fin_cases i <;> simp [meridianPoint]
  rw [hEq]
  have hD : HasDerivAt
      (fun r : ℝ => r • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
        t • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian))
      ((1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian)) r₀ :=
    ((hasDerivAt_id r₀).smul_const (EuclideanSpace.single 0 (1 : ℝ) : Cartesian)).add_const
      (t • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian))
  rwa [one_smul] at hD

private theorem meridianPoint_mem_unitSlab {h : ℝ → ℝ} {t r : ℝ}
    (ht : |t| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < h t) :
    meridianPoint r t ∈ unitSlab h (1 / 2) := by
  refine ⟨ht, ?_⟩
  change ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ < h t
  have hN : ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ = r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq hr0]
  rwa [hN]

private theorem meridianPoint_mem_closure_unitSlab {h : ℝ → ℝ} (_hh : Continuous h)
    {t r : ℝ} (ht : |t| < 1 / 2) (hPos : 0 < h t) (hr0 : 0 ≤ r) (hr : r ≤ h t) :
    meridianPoint r t ∈ closure (unitSlab h (1 / 2)) := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact subset_closure (meridianPoint_mem_unitSlab ht hr0 hlt)
  · let seq : ℕ → Cartesian := fun n => meridianPoint ((1 - 1 / ((n : ℝ) + 2)) * h t) t
    have hMem : ∀ n : ℕ, seq n ∈ unitSlab h (1 / 2) := fun n => by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hFracPos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hFracLe : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      have hCoef0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
      have hCoef1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
      exact meridianPoint_mem_unitSlab ht (mul_nonneg hCoef0 hPos.le) (mul_lt_of_lt_one_left hPos hCoef1)
    have hLim : Tendsto seq atTop (𝓝 (meridianPoint (h t) t)) := by
      have hDiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        rw [show (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
            (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun n => n + 1) by
          ext n; simp [Nat.cast_add]; ring]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1Sub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
      have hRad : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * h t) atTop (𝓝 (h t)) := by
        simpa only [one_mul] using h1Sub.mul_const (h t)
      have hSeqCont : Continuous (fun s : ℝ => meridianPoint s t) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
      exact (hSeqCont.tendsto (h t)).comp hRad
    exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩

private theorem slabWeakSolution_shift_homogeneous
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hBand : ∀ ζ, 9 / 10 ≤ h ζ ∧ h ζ ≤ 11 / 10)
    {a₀ b₀ : ℝ} {w : Cartesian → Cartesian} {D : Cartesian → Tensor} {q : Cartesian → ℝ}
    (hW_deriv : WeakDerivative volume (rampSlab h (Icc a₀ b₀)) w D)
    (hw_L2 : MemLp w 2 (volume.restrict (rampSlab h (Icc a₀ b₀))))
    (hD_L2 : MemLp D 2 (volume.restrict (rampSlab h (Icc a₀ b₀))))
    (hq_L2 : MemLp q 2 (volume.restrict (rampSlab h (Icc a₀ b₀))))
    (hRotW : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a₀ b₀)),
      w (rotateCartesian φ x) = rotateCartesian φ (w x))
    (hSwirlW : ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a₀ b₀)), -x 1 * w x 0 + x 0 * w x 1 = 0)
    (hDivD : ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a₀ b₀)), divergenceOf (D x) = 0)
    (hRotQ : ∀ θA : Real.Angle,
      (fun x => q (rotation θA x)) =ᵐ[volume.restrict (rampSlab h (Ioo a₀ b₀))] q)
    (hEndIcc : EndSupportedWeakTraction (rampSlab h (Icc a₀ b₀)) a₀ b₀ q D)
    {c₀ : ℝ} (hc₀Sub : Ioo (c₀ - 1) (c₀ + 1) ⊆ Ioo a₀ b₀) :
    let h_c : ℝ → ℝ := fun t => h (c₀ + t)
    SlabWeakSolution h_c
      (fun x => w (axialShift c₀ + x))
      (fun x => D (axialShift c₀ + x))
      (fun x => q (axialShift c₀ + x))
      0 0 0 0 := by
  intro h_c
  let S := rampSlab h (Icc a₀ b₀)
  let S₀ := rampSlab h (Ioo a₀ b₀)
  let U := unitSlab h_c 1
  let W_c := fun x => w (axialShift c₀ + x)
  let G_c := fun x => D (axialShift c₀ + x)
  let p_c := fun x => q (axialShift c₀ + x)
  have hh_c : Continuous h_c := hh.continuous.comp (continuous_const.add continuous_id)
  have hUOpen : IsOpen U := @isOpen_unitSlab h_c 1 fun _ _ => hh_c.continuousAt
  have hSMeas : MeasurableSet S := measurableSet_rampSlab hh.continuous.measurable measurableSet_Icc
  have hS₀Meas : MeasurableSet S₀ := measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo
  have hPreU : (fun x : Cartesian => axialShift c₀ + x) ⁻¹' S₀ ⊇ U := by
    intro x hx
    change |x 2| < 1 ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (c₀ + x 2) at hx
    have hx2 : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
    have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
    have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
    refine ⟨hc₀Sub ?_, ?_⟩
    · rw [hx2]; exact ⟨by linarith [(abs_lt.mp hx.1).1], by linarith [(abs_lt.mp hx.1).2]⟩
    · change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
        h ((axialShift c₀ + x) 2)
      rw [hx0, hx1, hx2]
      exact hx.2
  have hPreUS : (fun x : Cartesian => axialShift c₀ + x) ⁻¹' S ⊇ U :=
    fun x hx => ⟨Ioo_subset_Icc_self (hPreU hx).1, (hPreU hx).2⟩
  let V_c := (fun x : Cartesian => axialShift c₀ + x) '' U
  have hV_eq : V_c = rampSlab h (Ioo (c₀ - 1) (c₀ + 1)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx2 : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
      have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
      have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
      refine ⟨?_, ?_⟩
      · rw [hx2]; exact ⟨by linarith [(abs_lt.mp hx.1).1], by linarith [(abs_lt.mp hx.1).2]⟩
      · change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
          h ((axialShift c₀ + x) 2)
        rw [hx0, hx1, hx2]
        exact hx.2
    · intro hy
      refine ⟨axialShift (-c₀) + y, ?_, ?_⟩
      · have hy2 : (axialShift (-c₀) + y) 2 = y 2 - c₀ := by simp [axialShift]; ring
        have hy0 : (axialShift (-c₀) + y) 0 = y 0 := by simp [axialShift]
        have hy1 : (axialShift (-c₀) + y) 1 = y 1 := by simp [axialShift]
        refine ⟨?_, ?_⟩
        · change |(axialShift (-c₀) + y) 2| < 1
          rw [hy2]; exact abs_lt.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
        · change ‖(WithLp.toLp 2 ![(axialShift (-c₀) + y) 0, (axialShift (-c₀) + y) 1] : Transverse)‖ <
            h (c₀ + (axialShift (-c₀) + y) 2)
          rw [hy0, hy1, hy2, add_sub_cancel]
          exact hy.2
      · ext i; fin_cases i <;> simp [axialShift]
  have hVOpen : IsOpen V_c := by
    rw [hV_eq]; exact isOpen_rampSlab_Ioo hh.continuous _ _
  have hVSubS₀ : V_c ⊆ S₀ := by
    rw [hV_eq]; exact rampSlab_mono h hc₀Sub
  have hVSubS : V_c ⊆ S := hVSubS₀.trans (rampSlab_mono h Ioo_subset_Icc_self)
  have hPreInv : (fun x : Cartesian => axialShift c₀ + x) ⁻¹' V_c = U := by
    ext x
    constructor
    · rintro ⟨y, hy, hEq⟩
      have : y = x := by
        have := congrArg (fun z => -axialShift c₀ + z) hEq
        simpa [add_assoc] using this
      rwa [← this]
    · intro hx; exact ⟨x, hx, rfl⟩
  have hMP : MeasurePreserving (fun x : Cartesian => axialShift c₀ + x)
      (volume.restrict U) (volume.restrict V_c) := by
    have hm := (measurePreserving_add_left (volume : Measure Cartesian) (axialShift c₀)).restrict_preimage
      hVOpen.measurableSet
    rwa [hPreInv] at hm
  have hResS₀ : volume.restrict V_c ≤ volume.restrict S₀ := Measure.restrict_mono hVSubS₀ le_rfl
  have hResS : volume.restrict V_c ≤ volume.restrict S := Measure.restrict_mono hVSubS le_rfl
  refine
    { velocity_memLp := (hw_L2.mono_measure hResS).comp_measurePreserving hMP
      gradient_memLp := (hD_L2.mono_measure hResS).comp_measurePreserving hMP
      pressure_memLp := (hq_L2.mono_measure hResS).comp_measurePreserving hMP
      weakGradient := ?_
      symmetric := ?_
      pressure_axisymmetric := ?_
      divergence := ?_
      momentum := ?_ }
  · intro e ψ hψ hcK hs
    let ψ' : Cartesian → ℝ := fun z => ψ (axialShift (-c₀) + z)
    have hψ' : ContDiff ℝ ∞ ψ' := hψ.comp (contDiff_const.add contDiff_id)
    have hK' : HasCompactSupport ψ' := by
      have hEq : ψ' = ψ ∘ Homeomorph.addLeft (axialShift (-c₀)) := rfl
      rw [hEq]
      exact hcK.comp_homeomorph (Homeomorph.addLeft (axialShift (-c₀)))
    have hs' : tsupport ψ' ⊆ S := by
      have hSuppSub : tsupport ψ' ⊆ (fun z => axialShift (-c₀) + z) ⁻¹' tsupport ψ :=
        closure_minimal (fun z hz => subset_closure (by simpa [Function.mem_support, ψ'] using hz))
          ((isClosed_tsupport ψ).preimage (continuous_const.add continuous_id))
      intro z hz
      have hzU : axialShift (-c₀) + z ∈ U := hs (hSuppSub hz)
      have hShiftBack : axialShift c₀ + (axialShift (-c₀) + z) = z := by
        ext i; fin_cases i <;> simp [axialShift]
      rw [← hShiftBack]
      exact hPreUS hzU
    have hWeakS := hW_deriv e ψ' hψ' hK' hs'
    have hDerivEq (x : Cartesian) : fderiv ℝ ψ' (axialShift c₀ + x) e = fderiv ℝ ψ x e := by
      have hShift : (fun z => axialShift (-c₀) + (axialShift c₀ + z)) = id := by
        funext z; ext i; fin_cases i <;> simp [axialShift]
      have hd : HasFDerivAt (fun z => ψ' (axialShift c₀ + z)) (fderiv ℝ ψ' (axialShift c₀ + x)) x := by
        have hd : HasFDerivAt (fun z => ψ' (axialShift c₀ + z)) (fderiv ℝ ψ' (axialShift c₀ + x)) x := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            ((hψ'.differentiable (by norm_num) (axialShift c₀ + x)).hasFDerivAt).comp x
              ((hasFDerivAt_id x).const_add (axialShift c₀))
        exact hd
      have hd2 : HasFDerivAt (fun z => ψ' (axialShift c₀ + z)) (fderiv ℝ ψ x) x := by
        have hEqF : (fun z => ψ' (axialShift c₀ + z)) = ψ := by
          funext z; dsimp [ψ']; rw [show axialShift (-c₀) + (axialShift c₀ + z) = z from by
            ext i; fin_cases i <;> simp [axialShift]]
        rw [hEqF]
        exact (hψ.differentiable (by norm_num) x).hasFDerivAt
      rw [hd.unique hd2]
    let eShift : Cartesian ≃ₜ Cartesian := Homeomorph.addLeft (axialShift c₀)
    have hEmb : MeasurableEmbedding eShift := eShift.measurableEmbedding
    have hMP0 : MeasurePreserving eShift volume volume :=
      measurePreserving_add_left (volume : Measure Cartesian) (axialShift c₀)
    have hCh1 : (∫ x in U, fderiv ℝ ψ x e • W_c x) = ∫ y in S, fderiv ℝ ψ' y e • w y := by
      have h1 : (∫ x in U, fderiv ℝ ψ x e • W_c x) = ∫ y in V_c, fderiv ℝ ψ' y e • w y := by
        have hEqV := hMP0.setIntegral_preimage_emb hEmb (fun y => fderiv ℝ ψ' y e • w y) V_c
        have hPreE : ⇑eShift ⁻¹' V_c = U := hPreInv
        rw [hPreE] at hEqV
        rw [← hEqV]
        apply setIntegral_congr_fun hUOpen.measurableSet
        intro x _
        change (fderiv ℝ ψ x) e • w (axialShift c₀ + x) =
          (fderiv ℝ ψ' (axialShift c₀ + x)) e • w (axialShift c₀ + x)
        rw [hDerivEq x]
      rw [h1]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSMeas hVSubS fun y ⟨_, hyV⟩ => ?_
      have hyNotT : y ∉ tsupport ψ' := fun hyT => hyV (by
        have hSubSupp : Function.support ψ' ⊆ (fun z => axialShift (-c₀) + z) ⁻¹' tsupport ψ :=
          fun z hz => subset_closure (by simpa only [Function.mem_support, ψ'] using hz)
        have hTSub : tsupport ψ' ⊆ (fun z => axialShift (-c₀) + z) ⁻¹' tsupport ψ :=
          closure_minimal hSubSupp ((isClosed_tsupport ψ).preimage (continuous_const.add continuous_id))
        have hU' : axialShift (-c₀) + y ∈ U := hs (hTSub hyT)
        exact ⟨axialShift (-c₀) + y, hU', by ext i; fin_cases i <;> simp [axialShift]⟩)
      have hEv : ψ' =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNotT
      simp [hEv.fderiv_eq]
    have hCh2 : (∫ x in U, ψ x • (G_c x) e) = ∫ y in S, ψ' y • (D y) e := by
      have h1 : (∫ x in U, ψ x • (G_c x) e) = ∫ y in V_c, ψ' y • (D y) e := by
        have hEqV := hMP0.setIntegral_preimage_emb hEmb (fun y => ψ' y • (D y) e) V_c
        have hPreE : ⇑eShift ⁻¹' V_c = U := hPreInv
        rw [hPreE] at hEqV
        rw [← hEqV]
        apply setIntegral_congr_fun hUOpen.measurableSet
        intro x _
        have hShiftBack : axialShift (-c₀) + (axialShift c₀ + x) = x := by
          ext i; fin_cases i <;> simp [axialShift]
        dsimp only [ψ', G_c, eShift, Homeomorph.coe_addLeft]
        rw [hShiftBack]
      rw [h1]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSMeas hVSubS fun y ⟨_, hyV⟩ => ?_
      have hyNotT : y ∉ tsupport ψ' := fun hyT => hyV (by
        have hSubSupp : Function.support ψ' ⊆ (fun z => axialShift (-c₀) + z) ⁻¹' tsupport ψ :=
          fun z hz => subset_closure (by simpa only [Function.mem_support, ψ'] using hz)
        have hTSub : tsupport ψ' ⊆ (fun z => axialShift (-c₀) + z) ⁻¹' tsupport ψ :=
          closure_minimal hSubSupp ((isClosed_tsupport ψ).preimage (continuous_const.add continuous_id))
        have hU' : axialShift (-c₀) + y ∈ U := hs (hTSub hyT)
        exact ⟨axialShift (-c₀) + y, hU', by ext i; fin_cases i <;> simp [axialShift]⟩)
      simp [image_eq_zero_of_notMem_tsupport hyNotT]
    rw [hCh1, hCh2, hWeakS]
  · refine ⟨fun θ => ?_, ?_⟩
    · filter_upwards [hMP.quasiMeasurePreserving.ae ((hRotW θ).filter_mono (ae_mono hResS))] with x hx
      have hComm : axialShift c₀ + rotateCartesian θ x = rotateCartesian θ (axialShift c₀ + x) := by
        ext i; fin_cases i <;> simp [axialShift, rotateCartesian]
      change w (axialShift c₀ + rotateCartesian θ x) = rotateCartesian θ (w (axialShift c₀ + x))
      rw [hComm]
      exact hx
    · filter_upwards [hMP.quasiMeasurePreserving.ae (hSwirlW.filter_mono (ae_mono hResS))] with x hx
      have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
      have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
      change -x 1 * (w (axialShift c₀ + x)) 0 + x 0 * (w (axialShift c₀ + x)) 1 = 0
      rw [← hx0, ← hx1]
      exact hx
  · intro θA
    filter_upwards [hMP.quasiMeasurePreserving.ae ((hRotQ θA).filter_mono (ae_mono hResS₀))] with x hx
    have hComm : axialShift c₀ + rotation θA x = rotation θA (axialShift c₀ + x) := by
      refine Real.Angle.induction_on θA fun φ => ?_
      ext i; fin_cases i <;> simp [axialShift, rotation_apply]
    change q (axialShift c₀ + rotation θA x) = q (axialShift c₀ + x)
    rw [hComm]
    exact hx
  · filter_upwards [hMP.quasiMeasurePreserving.ae (hDivD.filter_mono (ae_mono hResS))] with x hx
    exact hx
  · intro v hv hcSupp _ _
    obtain ⟨J, hJ, hJSub, hZero⟩ := hcSupp
    let v' : Cartesian → Cartesian := fun y => v (axialShift (-c₀) + y)
    let B' : Cartesian → Tensor := fun y => fderiv ℝ v (axialShift (-c₀) + y)
    have hv' : ContDiff ℝ 1 v' := hv.comp (contDiff_const.add contDiff_id)
    have hW' : WeakDerivative volume S v' B' := by
      have hEqB : B' = fderiv ℝ v' := by
        funext y
        have hd : HasFDerivAt (fun z => v (axialShift (-c₀) + z)) (fderiv ℝ v (axialShift (-c₀) + y)) y := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            ((hv.differentiable one_ne_zero (axialShift (-c₀) + y)).hasFDerivAt).comp y
              ((hasFDerivAt_id y).const_add (axialShift (-c₀)))
        exact hd.fderiv.symm
      rw [hEqB]
      exact AppA.Lemma03WeakClosure.weakDerivative_fderiv hv'
    have hK' : IsCompact ((fun t : ℝ => c₀ + t) '' J) :=
      hJ.image (continuous_const.add continuous_id)
    have hK'Sub : ((fun t : ℝ => c₀ + t) '' J) ⊆ Ioo a₀ b₀ := by
      rintro _ ⟨t, ht, rfl⟩
      exact hc₀Sub (by have h := hJSub ht; exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    have hZero' : ∀ y : Cartesian, y 2 ∉ (fun t : ℝ => c₀ + t) '' J → v' y = 0 ∧ B' y = 0 := by
      intro y hy
      have hNotJ : (axialShift (-c₀) + y) 2 ∉ J := by
        intro hIn
        apply hy
        refine ⟨(axialShift (-c₀) + y) 2, hIn, ?_⟩
        simp [axialShift]
      exact hZero _ hNotJ
    let _ : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_rampSlab_Icc_bound (fun ζ => (hBand ζ).2) a₀ b₀
    have hv'Mem : MemLp v' 2 (volume.restrict S) := by
      have hContV' : Continuous v' := hv'.continuous
      have hBound : ∃ Mv : ℝ, ∀ y ∈ S, ‖v' y‖ ≤ Mv := by
        let Cpt := Icc a₀ b₀ ×ˢ Metric.closedBall (0 : Transverse) 2
        have hCpt : IsCompact Cpt := isCompact_Icc.prod (isCompact_closedBall 0 2)
        let pack := fun p : ℝ × Transverse => sectionPoint p.2 p.1
        have hPack : Continuous pack := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          refine continuous_pi fun i => ?_; fin_cases i
          · exact (EuclideanSpace.proj 0).continuous.comp continuous_snd
          · exact (EuclideanSpace.proj 1).continuous.comp continuous_snd
          · exact continuous_fst
        obtain ⟨Mv, hMv⟩ := (hCpt.image hPack).exists_bound_of_continuousOn hContV'.continuousOn
        refine ⟨Mv, fun y hy => hMv y ⟨(y 2, WithLp.toLp 2 ![y 0, y 1]),
          ⟨hy.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2.le.trans ((hBand (y 2)).2.trans (by norm_num))⟩,
          by ext i; fin_cases i <;> rfl⟩⟩
      obtain ⟨Mv, hMv⟩ := hBound
      exact MemLp.of_bound hContV'.aestronglyMeasurable Mv (ae_restrict_of_forall_mem hSMeas hMv)
    have hB'Mem : MemLp B' 2 (volume.restrict S) := by
      have hContB' : Continuous B' := (hv.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id)
      have hBound : ∃ Mb : ℝ, ∀ y ∈ S, ‖B' y‖ ≤ Mb := by
        let Cpt := Icc a₀ b₀ ×ˢ Metric.closedBall (0 : Transverse) 2
        have hCpt : IsCompact Cpt := isCompact_Icc.prod (isCompact_closedBall 0 2)
        let pack := fun p : ℝ × Transverse => sectionPoint p.2 p.1
        have hPack : Continuous pack := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          refine continuous_pi fun i => ?_; fin_cases i
          · exact (EuclideanSpace.proj 0).continuous.comp continuous_snd
          · exact (EuclideanSpace.proj 1).continuous.comp continuous_snd
          · exact continuous_fst
        obtain ⟨Mb, hMb⟩ := (hCpt.image hPack).exists_bound_of_continuousOn hContB'.continuousOn
        refine ⟨Mb, fun y hy => hMb y ⟨(y 2, WithLp.toLp 2 ![y 0, y 1]),
          ⟨hy.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2.le.trans ((hBand (y 2)).2.trans (by norm_num))⟩,
          by ext i; fin_cases i <;> rfl⟩⟩
      obtain ⟨Mb, hMb⟩ := hBound
      exact MemLp.of_bound hContB'.aestronglyMeasurable Mb (ae_restrict_of_forall_mem hSMeas hMb)
    have hEndApp := hEndIcc v' B' hW' hv'Mem hB'Mem ⟨(fun t : ℝ => c₀ + t) '' J, hK', hK'Sub, hZero'⟩
    have hIntShift :
        (∫ x in U, frobeniusPairing (stress 1 (p_c x) (G_c x) + (0 : Cartesian → Tensor) x) (fderiv ℝ v x)) =
          ∫ y in S, frobeniusPairing (stress 1 (q y) (D y)) (B' y) := by
      let eShift : Cartesian ≃ₜ Cartesian := Homeomorph.addLeft (axialShift c₀)
      have hEmb : MeasurableEmbedding eShift := eShift.measurableEmbedding
      have hMP0 : MeasurePreserving eShift volume volume :=
        measurePreserving_add_left (volume : Measure Cartesian) (axialShift c₀)
      have h1 : (∫ x in U, frobeniusPairing (stress 1 (p_c x) (G_c x) + (0 : Cartesian → Tensor) x)
          (fderiv ℝ v x)) =
          ∫ y in V_c, frobeniusPairing (stress 1 (q y) (D y)) (B' y) := by
        have hEqV := hMP0.setIntegral_preimage_emb hEmb
          (fun y => frobeniusPairing (stress 1 (q y) (D y)) (B' y)) V_c
        have hPreE : ⇑eShift ⁻¹' V_c = U := hPreInv
        rw [hPreE] at hEqV
        rw [← hEqV]
        apply setIntegral_congr_fun hUOpen.measurableSet
        intro x _
        have hShiftBack : axialShift (-c₀) + (axialShift c₀ + x) = x := by
          ext i; fin_cases i <;> simp [axialShift]
        dsimp only [B', p_c, G_c, eShift, Homeomorph.coe_addLeft]
        rw [hShiftBack]
        simp
      rw [h1]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSMeas hVSubS
        fun y ⟨hyS, hyV⟩ => ?_
      have hyNotJ : y 2 ∉ (fun t : ℝ => c₀ + t) '' J := fun hIn => hyV (by
        rcases hIn with ⟨t, ht, htEq⟩
        refine ⟨axialShift (-c₀) + y, ?_, by ext i; fin_cases i <;> simp [axialShift]⟩
        have hy2 : (axialShift (-c₀) + y) 2 = t := by simp [axialShift, ← htEq]
        have hy0 : (axialShift (-c₀) + y) 0 = y 0 := by simp [axialShift]
        have hy1 : (axialShift (-c₀) + y) 1 = y 1 := by simp [axialShift]
        refine ⟨?_, ?_⟩
        · change |(axialShift (-c₀) + y) 2| < 1
          rw [hy2]; exact abs_lt.mpr (hJSub ht)
        · change ‖(WithLp.toLp 2 ![(axialShift (-c₀) + y) 0, (axialShift (-c₀) + y) 1] : Transverse)‖ <
            h (c₀ + (axialShift (-c₀) + y) 2)
          dsimp only at htEq
          rw [hy0, hy1, hy2, htEq]
          exact hyS.2)
      simp [(hZero' y hyNotJ).2, frobeniusPairing]
    simp only [Pi.zero_apply, add_zero] at hIntShift ⊢
    rw [hIntShift, hEndApp]
    have hLatZero : AppB.Lemma01WeakSymmetry.lateralPairing h_c 1 v (fun _ _ => 0) = 0 := by
      simp [AppB.Lemma01WeakSymmetry.lateralPairing]
    have hFZero : (∫ x in U, ⟪(0 : Cartesian), v x⟫_ℝ) = 0 := by simp
    rw [hFZero, hLatZero, add_zero]

private theorem l2Norm_shift_strain_le_sqrt
    {h : ℝ → ℝ} (hh : Continuous h) {c₀ a₁ b₁ : ℝ}
    (hSub : Ioo (c₀ - 1) (c₀ + 1) ⊆ Icc a₁ b₁) {D : Cartesian → Tensor}
    (hIntΩ : IntegrableOn (fun x => strainDensity (D x)) (rampSlab h (Icc a₁ b₁))) :
    let h_c : ℝ → ℝ := fun t => h (c₀ + t)
    l2Norm (unitSlab h_c 1) (fun x => strain (D (axialShift c₀ + x))) ≤
      Real.sqrt (∫ x in rampSlab h (Icc a₁ b₁), strainDensity (D x)) := by
  intro h_c
  let U := unitSlab h_c 1
  let Ω := rampSlab h (Icc a₁ b₁)
  let V := rampSlab h (Ioo (c₀ - 1) (c₀ + 1))
  have hVOpen : IsOpen V := isOpen_rampSlab_Ioo hh _ _
  have hVSubΩ : V ⊆ Ω := rampSlab_mono h hSub
  have hΩMeas : MeasurableSet Ω := measurableSet_rampSlab hh.measurable measurableSet_Icc
  have hPre : (fun x : Cartesian => axialShift c₀ + x) ⁻¹' V = U := by
    ext x
    have hx2 : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
    have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
    have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
    constructor
    · intro hx
      refine ⟨by change |x 2| < 1; rw [abs_lt]; constructor <;> linarith [hx2 ▸ hx.1.1, hx2 ▸ hx.1.2], ?_⟩
      change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (c₀ + x 2)
      rw [← hx0, ← hx1, ← hx2]; exact hx.2
    · intro hx
      refine ⟨by rw [hx2]; constructor <;> linarith [(abs_lt.mp hx.1).1, (abs_lt.mp hx.1).2], ?_⟩
      change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
        h ((axialShift c₀ + x) 2)
      rw [hx0, hx1, hx2]; exact hx.2
  let eShift : Cartesian ≃ₜ Cartesian := Homeomorph.addLeft (axialShift c₀)
  have hEmb : MeasurableEmbedding eShift := eShift.measurableEmbedding
  have hMP0 : MeasurePreserving eShift volume volume :=
    measurePreserving_add_left (volume : Measure Cartesian) (axialShift c₀)
  have hIntV : IntegrableOn (fun x => strainDensity (D x)) V := hIntΩ.mono_set hVSubΩ
  have hIntU : IntegrableOn (fun x => strainDensity (D (axialShift c₀ + x))) U := by
    rw [IntegrableOn, ← hPre]
    exact (hMP0.integrableOn_comp_preimage hEmb).mpr hIntV
  have hLInt : (∫⁻ x in U, ‖strain (D (axialShift c₀ + x))‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (∫ x in Ω, strainDensity (D x)) := by
    have hPt (x : Cartesian) :
        ‖strain (D (axialShift c₀ + x))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (strainDensity (D (axialShift c₀ + x))) := by
      rw [enorm_eq_nnnorm, ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_pow, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (norm_strain_sq_le_strainDensity _)
    calc
      ∫⁻ x in U, ‖strain (D (axialShift c₀ + x))‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in U, ENNReal.ofReal (strainDensity (D (axialShift c₀ + x))) :=
            lintegral_mono hPt
      _ = ENNReal.ofReal (∫ x in U, strainDensity (D (axialShift c₀ + x))) :=
            (ofReal_integral_eq_lintegral_ofReal hIntU
              (Eventually.of_forall fun _ => strainDensity_nonneg _)).symm
      _ = ENNReal.ofReal (∫ x in V, strainDensity (D x)) := by
            rw [← hPre]
            exact congrArg ENNReal.ofReal
              (hMP0.setIntegral_preimage_emb hEmb (fun x => strainDensity (D x)) V)
      _ ≤ ENNReal.ofReal (∫ x in Ω, strainDensity (D x)) :=
            ENNReal.ofReal_le_ofReal (setIntegral_mono_set hIntΩ
              (Eventually.of_forall fun _ => strainDensity_nonneg _) (LE.le.eventuallyLE hVSubΩ))
  have hToReal : (∫⁻ x in U, ‖strain (D (axialShift c₀ + x))‖ₑ ^ (2 : ℝ)).toReal ≤
      ∫ x in Ω, strainDensity (D x) :=
    ENNReal.toReal_le_of_le_ofReal
      (setIntegral_nonneg hΩMeas fun _ _ => strainDensity_nonneg _) hLInt
  rw [l2Norm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hToReal (by norm_num)

private theorem reducedGraphVelocity_bounds_of_patch
    {C_B1 BW MW1 E_sq c₀ : ℝ}
    (_hCB1_nn : 0 ≤ C_B1) (hBW_nn : 0 ≤ BW)
    (hBW_le : BW ≤ C_B1 * Real.sqrt E_sq) (hMW1_le : MW1 ≤ BW)
    {h₁ h_c : ℝ → ℝ} {w W_c : Cartesian → Cartesian}
    {wallCurve : ℝ → Cartesian} {Fm : ℝ → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁)
    (hSlope₁ : ∀ ζ : ℝ, |deriv h₁ ζ| ≤ 1 / 40)
    (hIt2₁ : ∀ ζ : ℝ, |iteratedDeriv 2 h₁ ζ| ≤ 1 / 50)
    (hh_c_eq : ∀ t : ℝ, h_c t = h₁ (c₀ + t))
    (hWc_eq : ∀ x : Cartesian, W_c x = w (axialShift c₀ + x))
    (hWallId : ∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), wallCurve t = W_c (meridianPoint (h_c t) t))
    (hMeanId : ∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), Fm t = sectionAxialMean h_c W_c t)
    (hPatchC1 : ContDiffOn ℝ 1 wallCurve (Ioo (-3 / 8 : ℝ) (3 / 8)))
    (hPatchDeriv : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      ‖iteratedDeriv 1 wallCurve t‖ ≤ patchDerivCoeff 1 3 * MW1)
    (hMeanC1 : ContDiffOn ℝ 1 Fm (Ioo (-3 / 8 : ℝ) (3 / 8)))
    (hMeanDeriv : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      |iteratedDeriv 1 Fm t| ≤ patchDerivCoeff 1 3 * MW1)
    (hW_wall0 : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      |W_c (meridianPoint (h_c t) t) 0| ≤ (11 / 10 : ℝ) * BW)
    (hW_wallSubMean : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      |W_c (meridianPoint (h_c t) t) 2 - sectionAxialMean h_c W_c t| ≤ (11 / 10 : ℝ) * BW) :
    let C_patch : ℝ := (2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3)) * C_B1
    ContDiffOn ℝ 1 (fun z => reducedGraphVelocity h₁ w z) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) ∧
    (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |reducedGraphVelocity h₁ w z| ≤ C_patch * Real.sqrt E_sq) ∧
    (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |deriv (fun s => reducedGraphVelocity h₁ w s) z| ≤ C_patch * Real.sqrt E_sq) := by
  intro C_patch
  let vWall0 : ℝ → ℝ := fun s => (wallCurve (s - c₀)) 0
  let vWall2 : ℝ → ℝ := fun s => (wallCurve (s - c₀)) 2
  let vMean : ℝ → ℝ := fun s => Fm (s - c₀)
  let vLocal : ℝ → ℝ := fun s => vWall0 s - deriv h₁ s * (vWall2 s - vMean s)
  have hLocalEq : EqOn vLocal (fun s => reducedGraphVelocity h₁ w s) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) := by
    intro s hs
    have ht : s - c₀ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hShW : axialShift c₀ + meridianPoint (h₁ s) (s - c₀) = meridianPoint (h₁ s) s := by
      ext i; fin_cases i <;> simp [axialShift, meridianPoint]
    have hHc : h_c (s - c₀) = h₁ s := by rw [hh_c_eq]; ring_nf
    have hW0 : vWall0 s = w (meridianPoint (h₁ s) s) 0 := by
      dsimp only [vWall0]
      rw [hWallId (s - c₀) ht, hHc, hWc_eq, hShW]
    have hW2 : vWall2 s = w (meridianPoint (h₁ s) s) 2 := by
      dsimp only [vWall2]
      rw [hWallId (s - c₀) ht, hHc, hWc_eq, hShW]
    have hM2 : vMean s = sectionAxialMean h₁ w s := by
      dsimp only [vMean]
      rw [hMeanId (s - c₀) ht]
      unfold sectionAxialMean radialMean
      rw [hHc]
      congr 1
      apply intervalIntegral.integral_congr
      intro r _
      have hShR : axialShift c₀ + meridianPoint r (s - c₀) = meridianPoint r s := by
        ext i; fin_cases i <;> simp [axialShift, meridianPoint]
      dsimp only
      rw [hWc_eq, hShR]
    dsimp only [vLocal, reducedGraphVelocity]
    rw [hW0, hW2, hM2]
  have hMapsSubC : MapsTo (fun s : ℝ => s - c₀) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) (Ioo (-3 / 8 : ℝ) (3 / 8)) :=
    fun s hs => ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hSubC : ContDiffOn ℝ 1 (fun s : ℝ => s - c₀) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hC0 : ContDiffOn ℝ 1 vWall0 (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
      (hPatchC1.comp hSubC hMapsSubC)
  have hC2 : ContDiffOn ℝ 1 vWall2 (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
      (hPatchC1.comp hSubC hMapsSubC)
  have hCM : ContDiffOn ℝ 1 vMean (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
    hMeanC1.comp hSubC hMapsSubC
  have hContLocal : ContDiffOn ℝ 1 vLocal (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) := by
    have hCD : ContDiffOn ℝ 1 (deriv h₁) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hh₁).2.2.contDiffOn
    exact hC0.sub (hCD.mul (hC2.sub hCM))
  have hContReduced : ContDiffOn ℝ 1 (fun s => reducedGraphVelocity h₁ w s) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) :=
    hContLocal.congr hLocalEq.symm
  have hValBd : ∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |reducedGraphVelocity h₁ w z| ≤ C_patch * Real.sqrt E_sq := by
    intro z hz
    have ht : z - c₀ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have htIoo : z - c₀ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hLocZ : vLocal z = reducedGraphVelocity h₁ w z :=
      hLocalEq ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    rw [← hLocZ]
    dsimp only [vLocal, vWall0, vWall2, vMean]
    rw [hWallId (z - c₀) htIoo, hMeanId (z - c₀) htIoo]
    have hHc : h_c (z - c₀) = h₁ z := by rw [hh_c_eq]; ring_nf
    have hShW : axialShift c₀ + meridianPoint (h_c (z - c₀)) (z - c₀) = meridianPoint (h₁ z) z := by
      rw [hHc]; ext i; fin_cases i <;> simp [axialShift, meridianPoint]
    have h0 := hW_wall0 (z - c₀) ht
    have h2 := hW_wallSubMean (z - c₀) ht
    have hSl := (hSlope₁ z).trans (by norm_num : (1 / 40 : ℝ) ≤ 1)
    have hP3 : 1 ≤ patchDerivCoeff 1 3 := patchDerivCoeff_pos (by norm_num) 1
    have hC1 : (11 / 10 : ℝ) + 1 * (11 / 10 : ℝ) ≤ 2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3) := by
      linarith only [hP3]
    calc
      |W_c (meridianPoint (h_c (z - c₀)) (z - c₀)) 0 -
          deriv h₁ z * (W_c (meridianPoint (h_c (z - c₀)) (z - c₀)) 2 - sectionAxialMean h_c W_c (z - c₀))|
        ≤ |W_c (meridianPoint (h_c (z - c₀)) (z - c₀)) 0| +
            |deriv h₁ z| * |W_c (meridianPoint (h_c (z - c₀)) (z - c₀)) 2 - sectionAxialMean h_c W_c (z - c₀)| := by
          simpa only [← abs_mul] using abs_sub _ _
      _ ≤ (11 / 10 : ℝ) * BW + 1 * ((11 / 10 : ℝ) * BW) := by gcongr
      _ = (11 / 10 + 1 * (11 / 10)) * BW := by ring
      _ ≤ (2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3)) * BW :=
          mul_le_mul_of_nonneg_right hC1 hBW_nn
      _ ≤ C_patch * Real.sqrt E_sq := by
          dsimp only [C_patch]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBW_le (by linarith only [hP3])
  have hDerivBd : ∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |deriv (fun s => reducedGraphVelocity h₁ w s) z| ≤ C_patch * Real.sqrt E_sq := by
    intro z hz
    have ht : z - c₀ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hzIoo : z ∈ Ioo (c₀ - 3 / 8) (c₀ + 3 / 8) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hEv : (fun s => reducedGraphVelocity h₁ w s) =ᶠ[𝓝 z] vLocal :=
      Eventually.mono (isOpen_Ioo.mem_nhds hzIoo) fun s hs => (hLocalEq hs).symm
    rw [hEv.deriv_eq]
    have htIoo : z - c₀ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hDiffW0 : DifferentiableAt ℝ vWall0 z :=
      (hC0.contDiffAt (isOpen_Ioo.mem_nhds hzIoo)).differentiableAt one_ne_zero
    have hDiffW2 : DifferentiableAt ℝ vWall2 z :=
      (hC2.contDiffAt (isOpen_Ioo.mem_nhds hzIoo)).differentiableAt one_ne_zero
    have hDiffMean : DifferentiableAt ℝ vMean z :=
      (hCM.contDiffAt (isOpen_Ioo.mem_nhds hzIoo)).differentiableAt one_ne_zero
    have hDiffD1 : DifferentiableAt ℝ (deriv h₁) z :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hh₁).2.2.differentiable one_ne_zero z
    have hdProd : HasDerivAt (fun s => deriv h₁ s * (vWall2 s - vMean s))
        (deriv (deriv h₁) z * (vWall2 z - vMean z) +
          deriv h₁ z * (deriv vWall2 z - deriv vMean z)) z :=
      hDiffD1.hasDerivAt.mul (hDiffW2.hasDerivAt.sub hDiffMean.hasDerivAt)
    have hdLoc : deriv vLocal z =
        deriv vWall0 z - (deriv (deriv h₁) z * (vWall2 z - vMean z) +
          deriv h₁ z * (deriv vWall2 z - deriv vMean z)) :=
      (hDiffW0.hasDerivAt.sub hdProd).deriv
    rw [hdLoc]
    have hDerivProj (idx : Fin 3) :
        |deriv (fun s => (wallCurve (s - c₀)) idx) z| ≤ patchDerivCoeff 1 3 * BW := by
      have hfγ : DifferentiableAt ℝ wallCurve (z - c₀) :=
        (hPatchC1.contDiffAt (isOpen_Ioo.mem_nhds htIoo)).differentiableAt one_ne_zero
      have hChain : deriv (fun s => (wallCurve (s - c₀)) idx) z = (deriv wallCurve (z - c₀)) idx := by
        have h1 : HasDerivAt (fun s => wallCurve (s - c₀)) (deriv wallCurve (z - c₀)) z := by
          have hSub : HasDerivAt (fun s => s - c₀) 1 z := (hasDerivAt_id' z).sub_const c₀
          have h1' := hfγ.hasDerivAt.scomp z hSub
          rwa [one_smul] at h1'
        exact ((EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.comp_hasDerivAt z h1).deriv
      rw [hChain]
      have hNormLe : |(deriv wallCurve (z - c₀)) idx| ≤ ‖iteratedDeriv 1 wallCurve (z - c₀)‖ := by
        rw [iteratedDeriv_one, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ idx
      refine hNormLe.trans ?_
      exact (hPatchDeriv (z - c₀) ht).trans (mul_le_mul_of_nonneg_left hMW1_le
        (zero_le_one.trans (patchDerivCoeff_pos (by norm_num : (1 : ℝ) ≤ 3) 1)))
    have hDerivM : |deriv vMean z| ≤ patchDerivCoeff 1 3 * BW := by
      have hFm : DifferentiableAt ℝ Fm (z - c₀) :=
        (hMeanC1.contDiffAt (isOpen_Ioo.mem_nhds htIoo)).differentiableAt one_ne_zero
      have hChain : deriv vMean z = deriv Fm (z - c₀) := by
        have h1 : HasDerivAt (fun s => Fm (s - c₀)) (deriv Fm (z - c₀)) z := by
          have h1' := hFm.hasDerivAt.comp z ((hasDerivAt_id' z).sub_const c₀)
          rwa [mul_one] at h1'
        exact h1.deriv
      rw [hChain, ← iteratedDeriv_one]
      exact (hMeanDeriv (z - c₀) ht).trans (mul_le_mul_of_nonneg_left hMW1_le
        (zero_le_one.trans (patchDerivCoeff_pos (by norm_num : (1 : ℝ) ≤ 3) 1)))
    have hDW0 := hDerivProj 0
    have hDW2 := hDerivProj 2
    have hDiffTerm : |vWall2 z - vMean z| ≤ (11 / 10 : ℝ) * BW := by
      dsimp only [vWall2, vMean]
      rw [hWallId (z - c₀) htIoo, hMeanId (z - c₀) htIoo]
      exact hW_wallSubMean (z - c₀) ht
    have hSl1 : |deriv h₁ z| ≤ 1 := (hSlope₁ z).trans (by norm_num : (1 / 40 : ℝ) ≤ 1)
    have hSl2 : |deriv (deriv h₁) z| ≤ 1 := by
      have := hIt2₁ z
      rw [iteratedDeriv_succ, iteratedDeriv_one] at this
      exact this.trans (by norm_num : (1 / 50 : ℝ) ≤ 1)
    have hP3 : 1 ≤ patchDerivCoeff 1 3 := patchDerivCoeff_pos (by norm_num) 1
    have hA1 :
        |deriv (deriv h₁) z * (vWall2 z - vMean z) + deriv h₁ z * (deriv vWall2 z - deriv vMean z)| ≤
          |deriv (deriv h₁) z| * |vWall2 z - vMean z| + |deriv h₁ z| * (|deriv vWall2 z| + |deriv vMean z|) := by
      refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    have hCoef : 3 * patchDerivCoeff 1 3 + 11 / 10 ≤
        2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3) := by linarith only [hP3]
    calc
      |deriv vWall0 z - (deriv (deriv h₁) z * (vWall2 z - vMean z) +
          deriv h₁ z * (deriv vWall2 z - deriv vMean z))|
        ≤ |deriv vWall0 z| + |deriv (deriv h₁) z * (vWall2 z - vMean z) +
            deriv h₁ z * (deriv vWall2 z - deriv vMean z)| := abs_sub _ _
      _ ≤ |deriv vWall0 z| + (|deriv (deriv h₁) z| * |vWall2 z - vMean z| +
            |deriv h₁ z| * (|deriv vWall2 z| + |deriv vMean z|)) := add_le_add (le_refl _) hA1
      _ ≤ patchDerivCoeff 1 3 * BW + (1 * ((11 / 10 : ℝ) * BW) +
            1 * (patchDerivCoeff 1 3 * BW + patchDerivCoeff 1 3 * BW)) := by
          gcongr
      _ = (3 * patchDerivCoeff 1 3 + 11 / 10) * BW := by ring
      _ ≤ (2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3)) * BW :=
          mul_le_mul_of_nonneg_right hCoef hBW_nn
      _ ≤ C_patch * Real.sqrt E_sq := by
          dsimp only [C_patch]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBW_le (by linarith only [hP3])
  exact And.intro hContReduced (And.intro hValBd hDerivBd)

private theorem patch_boundary_velocity_bounds
    {σ M R T' : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    {C_B1 : ℝ} (hCB1_nn : 0 ≤ C_B1)
    (hB1_spec : ∀ (h : ℝ → ℝ) (Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h 2),
      (∀ z ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) →
      HolderBudget Jh σ 20 →
      ∀ (W : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
        (F : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (q : Cartesian → ℝ)
        (g : Cartesian → Cartesian) (BF BΦ Bq Bg : ℝ),
        SlabWeakSolution h W G p F Φ q g →
        ForceBound (unitSlab h 1) σ F BF 0 →
        HolderData (unitSlab h 1) Φ 0 σ BΦ →
        HolderData (unitSlab h 1) q 0 σ Bq →
        HolderData lateralParameters (polarTraction h g) 0 σ Bg →
        ∃ (Wr : Cartesian → Cartesian) (pr : Cartesian → ℝ) (BW Bp : ℝ),
          Wr =ᵐ[volume.restrict (unitSlab h (1 / 2))] W ∧
          pr =ᵐ[volume.restrict (unitSlab h (1 / 2))] p ∧
          GradientHolderData (unitSlab h (1 / 2)) Wr 1 σ BW ∧
          HolderData (unitSlab h (1 / 2)) pr 0 σ Bp ∧
          BW + Bp ≤ C_B1 * (l2Norm (unitSlab h 1) (fun x => strain (G x)) + BF + BΦ + Bq + Bg))
    {f₀ g₀ : WindowPerturbation σ M}
    (hf₀ : ‖f₀‖ ≤ 1 / 100) (hg₀ : ‖g₀‖ ≤ 1 / 100)
    {u₁ u₂ : Cartesian → Cartesian} {A₁ A₂ : Cartesian → Tensor} {p₁ p₂ : Cartesian → ℝ}
    (hSol₁ : IsFixedForceSolution 1 T' (fun ζ => 1 + R⁻¹ * f₀.onReal (R * ζ)) u₁ A₁ p₁)
    (hSol₂ : IsFixedForceSolution 1 T' (fun ζ => 1 + R⁻¹ * g₀.onReal (R * ζ)) u₂ A₂ p₂)
    (hu₁Cont : ContinuousOn u₁ (closure (graphTube (fun ζ => 1 + R⁻¹ * f₀.onReal (R * ζ)))))
    (hu₂Cont : ContinuousOn u₂ (closure (graphTube (fun ζ => 1 + R⁻¹ * g₀.onReal (R * ζ)))))
    {a' d' E_sq : ℝ} (hd' : 8 ≤ d') (_hE_nn : 0 ≤ E_sq)
    (hEq : EqOn (fun ζ => 1 + R⁻¹ * f₀.onReal (R * ζ))
      (fun ζ => 1 + R⁻¹ * g₀.onReal (R * ζ)) (Icc (a' - d') (a' + d')))
    (hEnergyBd : (∫ x in rampSlab (fun ζ => 1 + R⁻¹ * f₀.onReal (R * ζ))
        (Icc (a' - d' / 2 - 2) (a' + d' / 2 + 2)), strainDensity (A₂ x - A₁ x)) ≤ E_sq)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Icc (a' - d' / 2) (a' + d' / 2)) :
    let h₁ : ℝ → ℝ := fun ζ => 1 + R⁻¹ * f₀.onReal (R * ζ)
    let w : Cartesian → Cartesian := fun x => u₂ x - u₁ x
    let C_patch : ℝ := (2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3)) * C_B1
    ContDiffOn ℝ 1 (fun z => reducedGraphVelocity h₁ w z) (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) ∧
    (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |reducedGraphVelocity h₁ w z| ≤ C_patch * Real.sqrt E_sq) ∧
    (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4),
      |deriv (fun s => reducedGraphVelocity h₁ w s) z| ≤ C_patch * Real.sqrt E_sq) := by
  intro h₁ w C_patch
  let h₂ : ℝ → ℝ := fun ζ => 1 + R⁻¹ * g₀.onReal (R * ζ)
  obtain ⟨hh₁, hBand₁, hSlope₁, hIt2₁, _, _⟩ := windowGraph_normalized_properties hR hf₀
  obtain ⟨hh₂, hBand₂, _, _, _, _⟩ := windowGraph_normalized_properties hR hg₀
  have hPos₁ (ζ : ℝ) : 0 < h₁ ζ := by linarith [(hBand₁ ζ).1]
  have hPos₂ (ζ : ℝ) : 0 < h₂ ζ := by linarith [(hBand₂ ζ).1]
  let a₀ : ℝ := a' - d'
  let b₀ : ℝ := a' + d'
  let a₁ : ℝ := a' - d' / 2 - 2
  let b₁ : ℝ := a' + d' / 2 + 2
  have hab : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
  obtain ⟨hSameIoo, hSameIcc, hW_deriv, hw_L2, hD_L2, hq_L2, hRotW, hSwirlW, hDivD, hRotQ, hEndIcc, _⟩ :=
    localized_difference_properties hh₁ hh₂ hBand₁ hBand₂ hSol₁ hSol₂ hab hEq
  have hc₀Sub1 : Ioo (c₀ - 1) (c₀ + 1) ⊆ Icc a₁ b₁ := fun z hz => by
    have ha := hc₀.1; have hb := hc₀.2
    exact ⟨by dsimp [a₁]; linarith [hz.1], by dsimp [b₁]; linarith [hz.2]⟩
  have hc₀Sub0 : Ioo (c₀ - 1) (c₀ + 1) ⊆ Ioo a₀ b₀ := fun z hz => by
    have ha := hc₀.1; have hb := hc₀.2
    exact ⟨by dsimp [a₀]; linarith [hz.1], by dsimp [b₀]; linarith [hz.2]⟩
  have hSub10 : Icc a₁ b₁ ⊆ Icc a₀ b₀ := fun z hz => by
    exact ⟨by change a' - d' ≤ z; linarith [show a' - d' / 2 - 2 ≤ z from hz.1],
      by change z ≤ a' + d'; linarith [show z ≤ a' + d' / 2 + 2 from hz.2]⟩
  let h_c : ℝ → ℝ := fun t => h₁ (c₀ + t)
  let W_c : Cartesian → Cartesian := fun x => w (axialShift c₀ + x)
  let G_c : Cartesian → Tensor := fun x => (A₂ x - A₁ x) |> fun _ => A₂ (axialShift c₀ + x) - A₁ (axialShift c₀ + x)
  let p_c : Cartesian → ℝ := fun x => p₂ (axialShift c₀ + x) - p₁ (axialShift c₀ + x)
  have hSlabWeak := slabWeakSolution_shift_homogeneous hh₁ hBand₁ hW_deriv hw_L2 hD_L2 hq_L2
    hRotW hSwirlW hDivD hRotQ hEndIcc hc₀Sub0
  obtain ⟨Jh, hBudget⟩ := shifted_holderBudget hσ₀.le hσ₁.le hR hf₀ c₀
  have hBand_c : ∀ t ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h_c t ∧ h_c t ≤ 11 / 10 := fun t _ => hBand₁ (c₀ + t)
  have hh_cCont : Continuous h_c := hh₁.continuous.comp (continuous_const.add continuous_id)
  have hUnit1Open : IsOpen (unitSlab h_c 1) :=
    @isOpen_unitSlab h_c 1 fun _ _ => hh_cCont.continuousAt
  have hUnitHalfOpen : IsOpen (unitSlab h_c (1 / 2)) :=
    @isOpen_unitSlab h_c (1 / 2) fun _ _ => hh_cCont.continuousAt
  obtain ⟨Wr, pr, BW, Bp, hWrAe, _, hGradWr, hPressPr, hSumBd⟩ :=
    hB1_spec h_c Jh hBand_c hBudget W_c G_c p_c 0 0 0 0 0 0 0 0
      hSlabWeak (forceBound_zero hUnit1Open σ 0) (holderData_zero hUnit1Open 0 σ)
      (holderData_zero hUnit1Open 0 σ)
      (by
        have hEqLat : (polarTraction h_c (0 : Cartesian → Cartesian)) = 0 := by
          funext x; simp [polarTraction, AppB.Lemma01PolarAverage.polarPullback]
        have hOpenLat : IsOpen lateralParameters :=
          isOpen_Iio.preimage (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
        rw [hEqLat]
        exact holderData_zero (E := Transverse) (F := Cartesian) hOpenLat 0 σ)
  have hIntΩ₁ : IntegrableOn (fun x => strainDensity (A₂ x - A₁ x)) (rampSlab h₁ (Icc a₁ b₁)) :=
    integrableOn_strainDensity_of_memLp (hD_L2.mono_measure (Measure.restrict_mono (rampSlab_mono h₁ hSub10) le_rfl))
  have hL2St : l2Norm (unitSlab h_c 1) (fun x => strain (G_c x)) ≤ Real.sqrt E_sq :=
    (l2Norm_shift_strain_le_sqrt hh₁.continuous hc₀Sub1 hIntΩ₁).trans (Real.sqrt_le_sqrt hEnergyBd)
  have hBp_nn : 0 ≤ Bp := by
    obtain ⟨Jp, Mp, Hp, hJpBd, hMpBd⟩ := hPressPr
    have h0 := hJpBd.M_nonneg 0 le_rfl
    have hSum : ∑ i ∈ Finset.range 1, Mp i = Mp 0 := by simp
    linarith [hJpBd.H_nonneg, hMpBd, hSum]
  have hBW_le : BW ≤ C_B1 * Real.sqrt E_sq := by
    have h1 := hSumBd
    simp only [add_zero] at h1
    have h2 : BW ≤ C_B1 * l2Norm (unitSlab h_c 1) (fun x => strain (G_c x)) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hL2St hCB1_nn)
  obtain ⟨JW, MW, HW, hJWBd, hMWBd⟩ := hGradWr
  have hBW_nn : 0 ≤ BW := by
    have h1 : 0 ≤ MW 1 := hJWBd.M_nonneg 1 le_rfl
    have hSum : ∑ i ∈ Finset.Ico 1 2, MW i = MW 1 := by simp
    linarith [hJWBd.H_nonneg, hMWBd, hSum]
  have hMW1_le : MW 1 ≤ BW := by
    have hSum : ∑ i ∈ Finset.Ico 1 2, MW i = MW 1 := by simp
    linarith [hJWBd.H_nonneg, hMWBd, hSum]
  have hHW_le : HW ≤ BW := by
    have h1 : 0 ≤ MW 1 := hJWBd.M_nonneg 1 le_rfl
    have hSum : ∑ i ∈ Finset.Ico 1 2, MW i = MW 1 := by simp
    linarith [hMWBd, hSum]
  have hJWCont : ContinuousOn JW.value (closure (unitSlab h_c (1 / 2))) := by
    have hC := (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).continuous.comp_continuousOn
      (JW.continuous 0 (Nat.zero_le 1))
    refine hC.congr fun x _ => ?_
    dsimp only [Function.comp_apply, ClosedPatchJets.value]
    rw [continuousMultilinearCurryFin0_apply]
    exact congrArg (JW.jet 0 x) (Subsingleton.elim _ _)
  have hShiftMaps (h_g : ℝ → ℝ) (hEqHalf : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), h_g (c₀ + t) = h_c t) :
      MapsTo (fun x : Cartesian => axialShift c₀ + x) (closure (unitSlab h_c (1 / 2)))
        (closure (graphTube h_g)) := by
    have hSub : (fun x : Cartesian => axialShift c₀ + x) '' unitSlab h_c (1 / 2) ⊆ graphTube h_g := by
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
      have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
      have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
      have htIoo : x 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
        have hxAbs := abs_lt.mp hx.1
        exact ⟨by linarith [hxAbs.1], by linarith [hxAbs.2]⟩
      change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
        h_g ((axialShift c₀ + x) 2)
      rw [hx0, hx1, hx2, hEqHalf _ htIoo]
      exact hx.2
    exact closure_minimal (fun x hx => subset_closure (hSub (mem_image_of_mem _ hx)))
      (isClosed_closure.preimage (continuous_const.add continuous_id))
  have hMaps1 : MapsTo (fun x : Cartesian => axialShift c₀ + x) (closure (unitSlab h_c (1 / 2)))
      (closure (graphTube h₁)) := hShiftMaps h₁ fun t _ => rfl
  have hMaps2 : MapsTo (fun x : Cartesian => axialShift c₀ + x) (closure (unitSlab h_c (1 / 2)))
      (closure (graphTube h₂)) := hShiftMaps h₂ fun t ht => by
    have htIn : c₀ + t ∈ Icc a₀ b₀ := by
      have ha := hc₀.1; have hb := hc₀.2
      exact ⟨by dsimp [a₀]; linarith [ht.1], by dsimp [b₀]; linarith [ht.2]⟩
    exact (hEq htIn).symm
  have hWcCont : ContinuousOn W_c (closure (unitSlab h_c (1 / 2))) :=
    (hu₂Cont.comp (continuous_const.add continuous_id).continuousOn hMaps2).sub
      (hu₁Cont.comp (continuous_const.add continuous_id).continuousOn hMaps1)
  have hJW_ae_Wr : JW.value =ᵐ[volume.restrict (unitSlab h_c (1 / 2))] Wr := by
    refine Eventually.mono (ae_restrict_mem hUnitHalfOpen.measurableSet) fun x hx => JW.value_eq hx
  have hJW_eq_Wc : EqOn JW.value W_c (closure (unitSlab h_c (1 / 2))) :=
    eqOn_closure_of_ae_eq_open hUnitHalfOpen hJWCont hWcCont (hJW_ae_Wr.trans hWrAe)
  have hHalfSub0 : Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (c₀ - a₀ |> fun _ => -1 / 2) (1 / 2) := Subset.rfl
  have hW_wall0 (t : ℝ) (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
      |W_c (meridianPoint (h_c t) t) 0| ≤ (11 / 10 : ℝ) * BW := by
    have htHalf : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hPosT : 0 < h_c t := hPos₁ (c₀ + t)
    let fR : ℝ → ℝ := fun r => (JW.value (meridianPoint r t)) 0
    let dfR : ℝ → ℝ := fun r =>
      (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t))
        (EuclideanSpace.single 0 1)) 0
    have hMemCl (r : ℝ) (hr : r ∈ Icc 0 (h_c t)) :
        meridianPoint r t ∈ closure (unitSlab h_c (1 / 2)) :=
      meridianPoint_mem_closure_unitSlab hh_cCont htHalf hPosT hr.1 hr.2
    have hContF : ContinuousOn fR (Icc 0 (h_c t)) :=
      (EuclideanSpace.proj 0).continuous.comp_continuousOn
        (hJWCont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn.comp
          (continuousOn_pi.mpr fun i => by
            fin_cases i
            · exact continuousOn_id
            · exact continuousOn_const
            · exact continuousOn_const) (mapsTo_univ _ _)) hMemCl)
    have hContDF : ContinuousOn dfR (Icc 0 (h_c t)) := by
      let ev0 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 0 1)))
      exact ev0.continuous.comp_continuousOn
        ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).continuous.comp_continuousOn
          ((JW.continuous 1 le_rfl).comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn.comp
            (continuousOn_pi.mpr fun i => by
              fin_cases i
              · exact continuousOn_id
              · exact continuousOn_const
              · exact continuousOn_const) (mapsTo_univ _ _)) hMemCl))
    have hDerivR : ∀ r ∈ Ioo 0 (h_c t), HasDerivAt fR (dfR r) r := fun r hr => by
      have hMemU : meridianPoint r t ∈ unitSlab h_c (1 / 2) :=
        meridianPoint_mem_unitSlab htHalf hr.1.le hr.2
      have hDiffWr : DifferentiableAt ℝ Wr (meridianPoint r t) :=
        ((JW.contDiffOn.differentiableOn one_ne_zero) _ hMemU).differentiableAt
          (hUnitHalfOpen.mem_nhds hMemU)
      have hEvVal : JW.value =ᶠ[𝓝 (meridianPoint r t)] Wr :=
        Eventually.mono (hUnitHalfOpen.mem_nhds hMemU) fun z hz => JW.value_eq hz
      have hDerEq : continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)) =
          fderiv ℝ Wr (meridianPoint r t) := by
        rw [JW.agree 1 le_rfl hMemU]
        ext v
        rw [continuousMultilinearCurryFin1_apply,
          iteratedFDerivWithin_one_apply (hUnitHalfOpen.uniqueDiffWithinAt hMemU),
          fderivWithin_of_isOpen hUnitHalfOpen hMemU]
        simp
      have hFD : HasFDerivAt JW.value
          (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)))
          (meridianPoint r t) := by
        rw [hDerEq]
        exact hDiffWr.hasFDerivAt.congr_of_eventuallyEq hEvVal
      have hV : HasDerivAt (JW.value ∘ fun s => meridianPoint s t)
          ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)))
            (EuclideanSpace.single 0 1)) r :=
        hFD.comp_hasDerivAt r (hasDerivAt_meridianPoint r t)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt r hV
    have hZero0 : fR 0 = 0 := by
      have hMem0 : meridianPoint 0 t ∈ closure (unitSlab h_c (1 / 2)) :=
        hMemCl 0 ⟨le_rfl, hPosT.le⟩
      dsimp only [fR]
      rw [hJW_eq_Wc hMem0]
      have hSh : axialShift c₀ + meridianPoint 0 t = meridianPoint 0 (c₀ + t) := by
        ext i; fin_cases i <;> simp [axialShift, meridianPoint]
      change (u₂ (axialShift c₀ + meridianPoint 0 t) - u₁ (axialShift c₀ + meridianPoint 0 t)) 0 = 0
      rw [hSh, PiLp.sub_apply]
      have hU1Zero := continuous_meridian_eq_axis_zero hh₁.continuous hPos₁ hu₁Cont hSol₁.axisymmetric (c₀ + t)
      have hU2Zero := continuous_meridian_eq_axis_zero hh₂.continuous hPos₂ hu₂Cont hSol₂.axisymmetric (c₀ + t)
      rw [hU1Zero, hU2Zero, sub_zero]
    have hWallEq := wall_radial_of_axis_zero hPosT.le hContF hContDF hDerivR hZero0
    have hDFBd (r : ℝ) (hr : r ∈ Icc 0 (h_c t)) : |dfR r| ≤ BW := by
      have hMem := hMemCl r hr
      have hJet1 := hJWBd.jet_le 1 le_rfl (meridianPoint r t) hMem
      have hNorm1 : |dfR r| ≤ ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
          (JW.jet 1 (meridianPoint r t))‖ := by
        have h1 : |dfR r| ≤ ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
            (JW.jet 1 (meridianPoint r t)) (EuclideanSpace.single 0 1)‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le _ 0
        refine h1.trans ?_
        have hLe := (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
          (JW.jet 1 (meridianPoint r t))).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
        simpa using hLe
      have hEqN : ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t))‖ =
          ‖JW.jet 1 (meridianPoint r t)‖ :=
        (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).norm_map _
      rw [hEqN] at hNorm1
      exact hNorm1.trans (hJet1.trans hMW1_le)
    have hIntAbs : |fR (h_c t)| ≤ BW * (h_c t - 0) := by
      rw [hWallEq]
      have hNormInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h_c t) (C := BW)
        fun r hr => by
          rw [Set.uIoc_of_le hPosT.le] at hr
          rw [Real.norm_eq_abs]
          exact hDFBd r ⟨hr.1.le, hr.2⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hPosT.le)] using hNormInt
    have hMemWall : meridianPoint (h_c t) t ∈ closure (unitSlab h_c (1 / 2)) :=
      hMemCl (h_c t) ⟨hPosT.le, le_rfl⟩
    rw [← hJW_eq_Wc hMemWall]
    refine hIntAbs.trans ?_
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBand₁ (c₀ + t)).2 hBW_nn
  have hW_wallSubMean (t : ℝ) (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
      |W_c (meridianPoint (h_c t) t) 2 - sectionAxialMean h_c W_c t| ≤ (11 / 10 : ℝ) * BW := by
    have htHalf : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hPosT : 0 < h_c t := hPos₁ (c₀ + t)
    let f₂ : ℝ → ℝ := fun r => (JW.value (meridianPoint r t)) 2
    let df₂ : ℝ → ℝ := fun r =>
      (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t))
        (EuclideanSpace.single 0 1)) 2
    have hMemCl (r : ℝ) (hr : r ∈ Icc 0 (h_c t)) :
        meridianPoint r t ∈ closure (unitSlab h_c (1 / 2)) :=
      meridianPoint_mem_closure_unitSlab hh_cCont htHalf hPosT hr.1 hr.2
    have hContF : ContinuousOn f₂ (Icc 0 (h_c t)) :=
      (EuclideanSpace.proj 2).continuous.comp_continuousOn
        (hJWCont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn.comp
          (continuousOn_pi.mpr fun i => by
            fin_cases i
            · exact continuousOn_id
            · exact continuousOn_const
            · exact continuousOn_const) (mapsTo_univ _ _)) hMemCl)
    have hContDF : ContinuousOn df₂ (Icc 0 (h_c t)) := by
      let ev2 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 2).comp ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 0 1)))
      exact ev2.continuous.comp_continuousOn
        ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).continuous.comp_continuousOn
          ((JW.continuous 1 le_rfl).comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn.comp
            (continuousOn_pi.mpr fun i => by
              fin_cases i
              · exact continuousOn_id
              · exact continuousOn_const
              · exact continuousOn_const) (mapsTo_univ _ _)) hMemCl))
    have hDerivR : ∀ r ∈ Ioo 0 (h_c t), HasDerivAt f₂ (df₂ r) r := fun r hr => by
      have hMemU : meridianPoint r t ∈ unitSlab h_c (1 / 2) :=
        meridianPoint_mem_unitSlab htHalf hr.1.le hr.2
      have hDiffWr : DifferentiableAt ℝ Wr (meridianPoint r t) :=
        ((JW.contDiffOn.differentiableOn one_ne_zero) _ hMemU).differentiableAt
          (hUnitHalfOpen.mem_nhds hMemU)
      have hEvVal : JW.value =ᶠ[𝓝 (meridianPoint r t)] Wr :=
        Eventually.mono (hUnitHalfOpen.mem_nhds hMemU) fun z hz => JW.value_eq hz
      have hDerEq : continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)) =
          fderiv ℝ Wr (meridianPoint r t) := by
        rw [JW.agree 1 le_rfl hMemU]
        ext v
        rw [continuousMultilinearCurryFin1_apply,
          iteratedFDerivWithin_one_apply (hUnitHalfOpen.uniqueDiffWithinAt hMemU),
          fderivWithin_of_isOpen hUnitHalfOpen hMemU]
        simp
      have hFD : HasFDerivAt JW.value
          (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)))
          (meridianPoint r t) := by
        rw [hDerEq]
        exact hDiffWr.hasFDerivAt.congr_of_eventuallyEq hEvVal
      have hV : HasDerivAt (JW.value ∘ fun s => meridianPoint s t)
          ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t)))
            (EuclideanSpace.single 0 1)) r :=
        hFD.comp_hasDerivAt r (hasDerivAt_meridianPoint r t)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt r hV
    have hSubMean := wall_sub_radialMean hPosT hContF hContDF hDerivR
    have hEqSec : radialMean (h_c t) f₂ = sectionAxialMean h_c W_c t := by
      unfold sectionAxialMean radialMean
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc 0 (h_c t) := by
        rw [uIcc_of_le hPosT.le] at hr; exact hr
      dsimp only [f₂]
      rw [hJW_eq_Wc (hMemCl r hr')]
    have hDFBd (r : ℝ) (hr : r ∈ Icc 0 (h_c t)) : |(r / h_c t) ^ 2 * df₂ r| ≤ BW := by
      have hMem := hMemCl r hr
      have hJet1 := hJWBd.jet_le 1 le_rfl (meridianPoint r t) hMem
      have hNorm1 : |df₂ r| ≤ BW := by
        have h1 : |df₂ r| ≤ ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
            (JW.jet 1 (meridianPoint r t))‖ := by
          have h2 : |df₂ r| ≤ ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
              (JW.jet 1 (meridianPoint r t)) (EuclideanSpace.single 0 1)‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 2
          refine h2.trans ?_
          simpa using (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
            (JW.jet 1 (meridianPoint r t))).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
        have hEqN : ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 (meridianPoint r t))‖ =
            ‖JW.jet 1 (meridianPoint r t)‖ :=
          (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).norm_map _
        rw [hEqN] at h1
        exact h1.trans (hJet1.trans hMW1_le)
      have hFracLe : |(r / h_c t) ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg hr.1 hPosT.le)]
        exact (div_le_one hPosT).mpr hr.2
      rw [abs_mul]
      simpa using mul_le_mul hFracLe hNorm1 (abs_nonneg _) zero_le_one
    have hIntAbs : |f₂ (h_c t) - radialMean (h_c t) f₂| ≤ BW * (h_c t - 0) := by
      rw [hSubMean]
      have hNormInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h_c t) (C := BW)
        fun r hr => by
          rw [Set.uIoc_of_le hPosT.le] at hr
          rw [Real.norm_eq_abs]
          exact hDFBd r ⟨hr.1.le, hr.2⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hPosT.le)] using hNormInt
    rw [hEqSec, show f₂ (h_c t) = W_c (meridianPoint (h_c t) t) 2 from
      by simp [f₂, hJW_eq_Wc (hMemCl (h_c t) ⟨hPosT.le, le_rfl⟩)]] at hIntAbs
    refine hIntAbs.trans ?_
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBand₁ (c₀ + t)).2 hBW_nn
  -- Differentiability & derivative bounds on `Ioo (-3/8) (3/8)` and `Icc (-1/4) (1/4)`
  let γ : ℝ → ℝ → Cartesian := fun r t => meridianPoint (r * h_c t) t
  have hh_c : ContDiff ℝ 2 h_c := hh₁.comp (contDiff_const.add contDiff_id)
  have hDiff_hc : Differentiable ℝ h_c := hh_c.differentiable (by norm_num)
  have hDiff1_hc : Differentiable ℝ (deriv h_c) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hh_c).2.2.differentiable one_ne_zero
  have hGammaDeriv (r t : ℝ) : deriv (γ r) t = !₂[r * deriv h_c t, 0, 1] := by
    have hEqG : γ r = fun s => (r * h_c s) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
        s • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) := by
      funext s; ext i; fin_cases i <;> simp [γ, meridianPoint]
    rw [hEqG]
    have hd1 : HasDerivAt (fun s => (r * h_c s) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian))
        ((r * deriv h_c t) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian)) t :=
      ((hasDerivAt_id t |> fun _ => (hDiff_hc t).hasDerivAt).const_mul r).smul_const _
    have hd2 : HasDerivAt (fun s : ℝ => s • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian))
        (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) t := by
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single 2 (1 : ℝ) : Cartesian)
    have hSum : HasDerivAt (fun s => (r * h_c s) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
        s • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian))
        ((r * deriv h_c t) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
          (EuclideanSpace.single 2 (1 : ℝ) : Cartesian)) t := hd1.add hd2
    rw [hSum.deriv]
    ext i; fin_cases i <;> simp
  have hGammaDerivBd : ∀ j : ℕ, 1 ≤ j → j ≤ 0 + 2 → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      ‖iteratedDeriv j (γ 1) t‖ ≤ 3 := by
    intro j hj1 hj2 t _
    have hjCases : j = 1 ∨ j = 2 := by omega
    have hIt1 : deriv h_c t = deriv h₁ (c₀ + t) := by
      have hd : HasDerivAt h_c (deriv h₁ (c₀ + t) * 1) t :=
        ((hh₁.differentiable (by norm_num) (c₀ + t)).hasDerivAt).comp t ((hasDerivAt_id t).const_add c₀)
      simpa only [mul_one] using hd.deriv
    have hIt2 : deriv (deriv h_c) t = deriv (deriv h₁) (c₀ + t) := by
      have hEqD : deriv h_c = fun s => deriv h₁ (c₀ + s) := funext fun s => by
        have hd : HasDerivAt h_c (deriv h₁ (c₀ + s) * 1) s :=
          ((hh₁.differentiable (by norm_num) (c₀ + s)).hasDerivAt).comp s ((hasDerivAt_id s).const_add c₀)
        simpa only [mul_one] using hd.deriv
      rw [hEqD]
      have hd2 : HasDerivAt (fun s => deriv h₁ (c₀ + s)) (deriv (deriv h₁) (c₀ + t) * 1) t :=
        ((((contDiff_succ_iff_deriv (n := 1)).mp hh₁).2.2.differentiable one_ne_zero
          (c₀ + t)).hasDerivAt).comp t ((hasDerivAt_id t).const_add c₀)
      simpa only [mul_one] using hd2.deriv
    rcases hjCases with rfl | rfl
    · rw [iteratedDeriv_one, hGammaDeriv 1 t, one_mul]
      have hN : ‖(!₂[deriv h_c t, 0, 1] : Cartesian)‖ ≤ |deriv h_c t| + 1 := by
        rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) zero_le_one), EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        simp [Fin.sum_univ_three]
        nlinarith [abs_nonneg (deriv h_c t), sq_abs (deriv h_c t)]
      refine hN.trans ?_
      rw [hIt1]
      linarith [hSlope₁ (c₀ + t)]
    · have hD2G : iteratedDeriv 2 (γ 1) t =
          deriv (deriv h_c) t • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hEqD : deriv (γ 1) = fun s =>
            deriv h_c s • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
              (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) := by
          funext s
          rw [hGammaDeriv 1 s, one_mul]
          ext i; fin_cases i <;> simp
        rw [hEqD]
        have hd : HasDerivAt
            (fun s => deriv h_c s • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
              (EuclideanSpace.single 2 (1 : ℝ) : Cartesian))
            (deriv (deriv h_c) t • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian)) t :=
          ((hDiff1_hc t).hasDerivAt.smul_const
            (EuclideanSpace.single 0 (1 : ℝ) : Cartesian)).add_const
            (EuclideanSpace.single 2 (1 : ℝ) : Cartesian)
        exact hd.deriv
      rw [hD2G, norm_smul, Real.norm_eq_abs]
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      rw [hIt2]
      have h2B := hIt2₁ (c₀ + t)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2B
      exact h2B.trans (by norm_num)
  have hPatchCurve := patchCurve_deriv_bounds (k := 0) JW
    (a₀ := -3 / 8) (b₀ := 3 / 8) (a := -1 / 4) (b := 1 / 4) (by norm_num) (by norm_num)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num) hσ₀.le hσ₁.le hJWBd (γ := γ)
    (fun r hr t ht => meridianPoint_mem_unitSlab (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (mul_nonneg hr.1.le (hPos₁ (c₀ + t)).le) (mul_lt_of_lt_one_left (hPos₁ (c₀ + t)) hr.2))
    (fun t ht => by
      simpa [γ] using meridianPoint_mem_closure_unitSlab hh_cCont
        (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hPos₁ (c₀ + t)) (hPos₁ (c₀ + t)).le le_rfl)
    (by
      have hC : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        refine continuous_pi fun i => ?_; fin_cases i
        · exact continuous_fst.mul (hh_cCont.comp continuous_snd)
        · exact continuous_const
        · exact continuous_snd
      exact hC.continuousOn)
    (fun r _ => by
      have hEqG : γ r = fun s => (r * h_c s) • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
          s • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) := by
        funext s; ext i; fin_cases i <;> simp [γ, meridianPoint]
      rw [hEqG]
      exact (((contDiff_const.mul (hh_c.of_le (by norm_num))).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).contDiffOn)
    (by
      have hEqG : γ 1 = fun s => h_c s • (EuclideanSpace.single 0 (1 : ℝ) : Cartesian) +
          s • (EuclideanSpace.single 2 (1 : ℝ) : Cartesian) := by
        funext s; ext i; fin_cases i <;> simp [γ, meridianPoint]
      rw [hEqG]
      exact ((hh_c.smul contDiff_const).add (contDiff_id.smul contDiff_const)).contDiffOn)
    (by
      have hC : Continuous (fun p : ℝ × ℝ => !₂[p.1 * deriv h_c p.2, 0, 1]) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        refine continuous_pi fun i => ?_; fin_cases i
        · exact continuous_fst.mul (hDiff1_hc.continuous.comp continuous_snd)
        · exact continuous_const
        · exact continuous_const
      refine hC.continuousOn.congr fun p _ => ?_
      exact hGammaDeriv p.1 p.2)
    (Bγ := 3) (by norm_num) hGammaDerivBd
  have hPatchC1 : ContDiffOn ℝ 1 (fun t => JW.value (γ 1 t)) (Ioo (-3 / 8 : ℝ) (3 / 8)) :=
    hPatchCurve.1
  have hhBd : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j ≤ 2, |iteratedDeriv j h_c t| ≤ 2 := fun t _ j hj => by
    have hIt : iteratedDeriv j h_c t = iteratedDeriv j h₁ (c₀ + t) := by
      change iteratedDeriv j (fun s => h₁ (c₀ + s)) t = iteratedDeriv j h₁ (c₀ + t)
      simpa only [one_mul, one_pow, one_smul] using
        (iteratedDeriv_comp_affine_at (f := h₁) (c₀ := c₀) (R₀ := 1) (j := j) (z := t)
          ((hh₁.of_le (by exact_mod_cast hj)).contDiffAt))
    rw [hIt]
    have hjCases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjCases with rfl | rfl | rfl
    · simp only [iteratedDeriv_zero]
      rw [abs_of_nonneg (by linarith [(hBand₁ (c₀ + t)).1])]
      linarith [(hBand₁ (c₀ + t)).2]
    · rw [iteratedDeriv_one]; exact (hSlope₁ (c₀ + t)).trans (by norm_num)
    · exact (hIt2₁ (c₀ + t)).trans (by norm_num)
  have hMeanPatch := sectionMean_patch_bounds (k := 0) JW hσ₀.le hσ₁.le hJWBd
    hh_c.contDiffOn (fun t _ => hPos₁ (c₀ + t)) (M_h := 2) (by norm_num) hhBd
  -- Identify `JW.value (γ 1 t)` with `W_c (meridianPoint (h_c t) t)` and `FMean t` with `sectionAxialMean h_c W_c t`
  have hWallId (t : ℝ) (ht : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8)) :
      JW.value (γ 1 t) = W_c (meridianPoint (h_c t) t) := by
    have hMem : γ 1 t ∈ closure (unitSlab h_c (1 / 2)) := by
      simpa [γ] using meridianPoint_mem_closure_unitSlab hh_cCont
        (abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩) (hPos₁ (c₀ + t)) (hPos₁ (c₀ + t)).le le_rfl
    simpa [γ] using hJW_eq_Wc hMem
  have hMeanId (t : ℝ) (ht : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8)) :
      ((Real.pi)⁻¹ * ∫ v in Metric.ball (0 : Transverse) 1, (JW.value (sectionPoint (h_c t • v) t)) 2) =
        sectionAxialMean h_c W_c t := by
    have htHalf : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hPosT : 0 < h_c t := hPos₁ (c₀ + t)
    have hAxWc : CartesianAxisymmetricOn (rampSlab h_c (Ioo (-3 / 8) (3 / 8))) W_c := by
      intro x hx φ
      have hx' : axialShift c₀ + x ∈ graphTube h₁ := by
        have hx2 : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
        have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
        have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
        change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
          h₁ ((axialShift c₀ + x) 2)
        rw [hx0, hx1, hx2]; exact hx.2
      have hx2 : axialShift c₀ + x ∈ graphTube h₂ := by
        have hx2c : (axialShift c₀ + x) 2 = c₀ + x 2 := by simp [axialShift]
        have hx0 : (axialShift c₀ + x) 0 = x 0 := by simp [axialShift]
        have hx1 : (axialShift c₀ + x) 1 = x 1 := by simp [axialShift]
        have hIn : c₀ + x 2 ∈ Icc a₀ b₀ := by
          have ha := hc₀.1; have hb := hc₀.2; have hxI := hx.1
          exact ⟨by dsimp [a₀]; linarith [hxI.1], by dsimp [b₀]; linarith [hxI.2]⟩
        change ‖(WithLp.toLp 2 ![(axialShift c₀ + x) 0, (axialShift c₀ + x) 1] : Transverse)‖ <
          h₂ ((axialShift c₀ + x) 2)
        rw [hx0, hx1, hx2c]
        have hEqAt := (hEq hIn).symm
        dsimp only at hEqAt
        dsimp only [h₂]
        rw [hEqAt]
        exact hx.2
      have hComm : axialShift c₀ + rotateCartesian φ x = rotateCartesian φ (axialShift c₀ + x) := by
        ext i; fin_cases i <;> simp [axialShift, rotateCartesian]
      change w (axialShift c₀ + rotateCartesian φ x) = rotateCartesian φ (w (axialShift c₀ + x))
      rw [hComm]
      have h1 := pointwise_axisymmetric_of_continuous hh₁.continuous hu₁Cont hSol₁.axisymmetric φ hx'
      have h2 := pointwise_axisymmetric_of_continuous hh₂.continuous hu₂Cont hSol₂.axisymmetric φ hx2
      simp only [w, h1, h2]
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    rw [sectionAxialMean_eq_disc ht hPosT hAxWc]
    have hBallScale := integral_ball_scale (r := 1) one_pos hPosT
      (fun v : Transverse => (W_c (sectionPoint (h_c t • v) t)) 2)
    rw [mul_one] at hBallScale
    have hEqInt : (∫ y in Metric.ball (0 : Transverse) (h_c t), W_c (sectionPoint y t) 2) =
        (h_c t) ^ 2 * ∫ v in Metric.ball (0 : Transverse) 1, (W_c (sectionPoint (h_c t • v) t)) 2 := by
      rw [← hBallScale]
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      dsimp only
      rw [smul_inv_smul₀ hPosT.ne']
    rw [hEqInt]
    have hCoef : (Real.pi * h_c t ^ 2)⁻¹ * h_c t ^ 2 = (Real.pi)⁻¹ := by
      field_simp [Real.pi_ne_zero, hPosT.ne']
    conv_rhs => rw [div_eq_inv_mul, ← mul_assoc, hCoef]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro v hv
    have hvN : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hMemV : sectionPoint (h_c t • v) t ∈ closure (unitSlab h_c (1 / 2)) := by
      refine subset_closure ⟨htHalf, ?_⟩
      have hTr : (WithLp.toLp 2 ![(sectionPoint (h_c t • v) t) 0,
          (sectionPoint (h_c t • v) t) 1] : Transverse) = h_c t • v := by
        ext i; fin_cases i <;> rfl
      change ‖(WithLp.toLp 2 ![(sectionPoint (h_c t • v) t) 0,
          (sectionPoint (h_c t • v) t) 1] : Transverse)‖ < h_c t
      rw [hTr, norm_smul, Real.norm_eq_abs, abs_of_pos hPosT]
      exact mul_lt_of_lt_one_right hPosT hvN
    dsimp only
    rw [hJW_eq_Wc hMemV]
  have hSumIco : (∑ i ∈ Finset.Ico 1 2, MW i) = MW 1 := by simp
  exact reducedGraphVelocity_bounds_of_patch hCB1_nn hBW_nn hBW_le hMW1_le hh₁ hSlope₁ hIt2₁
    (fun _ => rfl) (fun _ => rfl) hWallId hMeanId hPatchC1
    (fun t ht => by
      have hB := hPatchCurve.2.1 1 le_rfl le_rfl t ht
      rwa [hSumIco] at hB)
    hMeanPatch.1
    (fun t ht => by
      have hB := hMeanPatch.2.1 1 le_rfl le_rfl t ht
      rw [hSumIco] at hB
      have hEqP : patchDerivCoeff (0 + 1) (1 + 2) * MW 1 = patchDerivCoeff 1 3 * MW 1 := by
        congr 2; norm_num
      exact hB.trans_eq hEqP)
    hW_wall0 hW_wallSubMean

private theorem restrictLineHolder_norm_le_of_holder
    {a b σ B₀ B₁ : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (φ : LineHolderProfile 1 σ)
    (hVal : ∀ z ∈ Icc a b, |φ.onReal z| ≤ B₀)
    (hHol : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |φ.onReal z₁ - φ.onReal z₂| ≤ B₁ * |z₁ - z₂| ^ σ) :
    ‖restrictLineHolder hab hσ₀ hσ₁ φ‖ ≤ B₀ + B₁ := by
  rw [norm_restrictLineHolder_apply_eq hab hσ₀ hσ₁ φ]
  unfold intervalHolderENorm
  have hSup1 : (⨆ x : Icc a b, ENNReal.ofReal |φ.onReal (x : ℝ)|) ≤ ENNReal.ofReal B₀ :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hVal x.1 x.2)
  have hSup2 : (⨆ x : Icc a b, ⨆ y : Icc a b,
      if (x : ℝ) = (y : ℝ) then 0 else
        ENNReal.ofReal (|φ.onReal (x : ℝ) - φ.onReal (y : ℝ)| / |(x : ℝ) - (y : ℝ)| ^ σ)) ≤
      ENNReal.ofReal B₁ := by
    refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · simp
    · apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) σ)]
      exact hHol x.1 x.2 y.1 y.2
  calc
    (intervalHolderENorm a b σ φ.onReal).toReal
      ≤ (ENNReal.ofReal B₀ + ENNReal.ofReal B₁).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
            (add_le_add hSup1 hSup2)
    _ = B₀ + B₁ := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hB₀, ENNReal.toReal_ofReal hB₁]

/-! ## Section 5: Main remote comparison theorems for `exists_remoteGraphVelocityEstimate_of_comparison` -/

/-- Full `R ∈ [1/2, 2]` remote comparison hypothesis required by
`Prop01RemoteGraphVelocity.exists_remoteGraphVelocityEstimate_of_comparison`. -/
theorem remoteComparison_of_fixedForce
    {K σ c₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 50)
    (hB1 : AppB.Lemma01Statement.statement)
    (V : GraphVelocityFamily σ c₀)
    (hFixed : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
        ∃ p : Cartesian → ℝ,
          IsRegularFixedForceSolution R T (windowGraph R w)
            (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x + V.disturbance M R T w x) p)
    (hVelBound : ∃ C₀ ≥ (0 : ℝ), ∃ p₀ ≥ (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
        ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
          ‖V.velocity M R T w‖ ≤ C₀ * (1 + M) ^ p₀) :
    ∃ C > (0 : ℝ), ∃ p : ℝ, 0 ≤ p ∧ ∃ c > (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ a d : ℝ, ∀ hd : 0 ≤ d,
      ∀ f ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
      ∀ g ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
        EqOn f.onReal g.onReal (Icc (a - d) (a + d)) →
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le
          (V.velocity M R T g - V.velocity M R T f)‖ ≤
        C * (1 + M) ^ p * Real.exp (-c * d) := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hVeloBd⟩ := hVelBound
  obtain ⟨C_B1, hCB1_nn, hB1_spec⟩ := hB1 1 σ 20 le_rfl hσ₀ hσ₁
  obtain ⟨C₃, hC₃, hL3⟩ := AppC.Lemma03.result
  obtain ⟨θ, hθ0, hθ1, hC2⟩ := AppC.Lemma02.result
  let c : ℝ := Real.log (1 / θ) / 24
  have hOneDiv : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
  have hLogPos : 0 < Real.log (1 / θ) := Real.log_pos hOneDiv
  have hcPos : 0 < c := div_pos hLogPos (by norm_num)
  let C_dec : ℝ := 4 * (C₃ * (3 : ℝ) ^ (3 / 2 : ℝ) * 2 * (1 / 10)) ^ 2 + 1
  let C_patch : ℝ := (2 + 2 * (patchDerivCoeff 1 3 + patchDerivCoeff 1 3)) * C_B1
  let C_large : ℝ := 19 * C_patch * Real.sqrt C_dec * (1 + K) * θ⁻¹
  let C_small : ℝ := 6 * C₀ * Real.exp (16 * c)
  let C : ℝ := max (max C_small C_large) 1
  let p : ℝ := max p₀ (3 / 2 : ℝ)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_nn : 0 ≤ p := le_trans hp₀ (le_max_left _ _)
  refine ⟨C, hCpos, p, hp_nn, c, hcPos, ?_⟩
  intro M hM R hR T hT a d hd f hf g hg hEq
  have hRpos : 0 < R := by linarith [hR.1]
  have h1M : 1 ≤ 1 + M := by linarith
  by_cases hdSmall : d < 16
  · have hRadPos : 0 < perturbationRadius c₀ M :=
      mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
    have hV_f := hVeloBd M hM R hR T hT f hf
    have hV_g := hVeloBd M hM R hR T hT g hg
    have hRes := (norm_restrictLineHolder_le (show a - d / 2 ≤ a + d / 2 by linarith)
      hσ₀.le hσ₁.le).trans (le_refl 3)
    have hOp : ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le
        (V.velocity M R T g - V.velocity M R T f)‖ ≤
        3 * (‖V.velocity M R T g‖ + ‖V.velocity M R T f‖) := by
      calc
        _ ≤ ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le‖ *
              ‖V.velocity M R T g - V.velocity M R T f‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 3 * (‖V.velocity M R T g‖ + ‖V.velocity M R T f‖) :=
            mul_le_mul hRes (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
    have hExpBd : 1 ≤ Real.exp (16 * c) * Real.exp (-c * d) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hcPos.le, hdSmall])
    have hPowBd : (1 + M) ^ p₀ ≤ (1 + M) ^ p :=
      Real.rpow_le_rpow_of_exponent_le h1M (le_max_left _ _)
    calc
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le
          (V.velocity M R T g - V.velocity M R T f)‖
        ≤ 3 * (C₀ * (1 + M) ^ p₀ + C₀ * (1 + M) ^ p₀) :=
            hOp.trans (mul_le_mul_of_nonneg_left (add_le_add hV_g hV_f) (by norm_num))
      _ = 6 * C₀ * (1 + M) ^ p₀ * 1 := by ring
      _ ≤ 6 * C₀ * (1 + M) ^ p * (Real.exp (16 * c) * Real.exp (-c * d)) := by
            gcongr
      _ = C_small * (1 + M) ^ p * Real.exp (-c * d) := by dsimp [C_small]; ring
      _ ≤ C * (1 + M) ^ p * Real.exp (-c * d) := by
            gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  · have hd16 : 16 ≤ d := not_lt.mp hdSmall
    have hRadPos : 0 < perturbationRadius c₀ M :=
      mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
    have hRadLe : perturbationRadius c₀ M / 2 ≤ 1 / 100 := by
      have hPowLe : (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h1M (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      calc
        perturbationRadius c₀ M / 2 = (c₀ * (1 + M) ^ (-(3 / 2 : ℝ))) / 2 := rfl
        _ ≤ (c₀ * 1) / 2 := by gcongr
        _ ≤ (1 / 50) / 2 := by linarith [hc₀_le]
        _ = 1 / 100 := by norm_num
    have hfNorm : ‖f‖ ≤ 1 / 100 :=
      (mem_closedBall_zero_iff.mp hf).trans hRadLe
    have hgNorm : ‖g‖ ≤ 1 / 100 :=
      (mem_closedBall_zero_iff.mp hg).trans hRadLe
    have hfLt : ‖f‖ < perturbationRadius c₀ M :=
      (mem_closedBall_zero_iff.mp hf).trans_lt (by linarith)
    have hgLt : ‖g‖ < perturbationRadius c₀ M :=
      (mem_closedBall_zero_iff.mp hg).trans_lt (by linarith)
    obtain ⟨pf_raw, Af_raw, hSolF_raw, huFCont_raw⟩ := hFixed M hM R hR T hT f hf
    obtain ⟨pg_raw, Ag_raw, hSolG_raw, huGCont_raw⟩ := hFixed M hM R hR T hT g hg
    let e : ℝ := (T - R) / (3 * R ^ 2)
    let uf_phys : Cartesian → Cartesian := fun x => stretchGradient e x + V.disturbance M R T f x
    let ug_phys : Cartesian → Cartesian := fun x => stretchGradient e x + V.disturbance M R T g x
    let gf : ℝ → ℝ := windowGraph R f
    let gg : ℝ → ℝ := windowGraph R g
    have hgfC2 : ContDiff ℝ 2 gf := contDiff_const.add f.val.contDiff
    have hggC2 : ContDiff ℝ 2 gg := contDiff_const.add g.val.contDiff
    have hgfPos (z : ℝ) : 0 < gf z := by
      have hB : |f.onReal z| ≤ ‖f‖ := f.val.abs_apply_le z
      have := abs_le.mp (hB.trans hfNorm)
      change 0 < R + f.onReal z
      linarith [hR.1]
    have hggPos (z : ℝ) : 0 < gg z := by
      have hB : |g.onReal z| ≤ ‖g‖ := g.val.abs_apply_le z
      have := abs_le.mp (hB.trans hgNorm)
      change 0 < R + g.onReal z
      linarith [hR.1]
    let h₁ : ℝ → ℝ := fun ζ => gf (R * ζ) / R
    let h₂ : ℝ → ℝ := fun ζ => gg (R * ζ) / R
    have hh₁Eq : h₁ = fun ζ => 1 + R⁻¹ * f.onReal (R * ζ) := by
      funext ζ; dsimp [h₁, gf, windowGraph]; field_simp [hRpos.ne']
    have hh₂Eq : h₂ = fun ζ => 1 + R⁻¹ * g.onReal (R * ζ) := by
      funext ζ; dsimp [h₂, gg, windowGraph]; field_simp [hRpos.ne']
    have hSol₁_raw := isFixedForceSolution_scale hRpos hRpos hgfC2 hgfPos hSolF_raw
    have hSol₂_raw := isFixedForceSolution_scale hRpos hRpos hggC2 hggPos hSolG_raw
    rw [div_self hRpos.ne'] at hSol₁_raw hSol₂_raw
    have hu₁Cont_raw := continuousOn_dilation hRpos huFCont_raw
    have hu₂Cont_raw := continuousOn_dilation hRpos huGCont_raw
    let T' : ℝ := T / R
    have hT'Bd : |T'| ≤ 2 * K := by
      dsimp [T']
      rw [abs_div, abs_of_pos hRpos]
      have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
      rw [div_eq_mul_inv]
      calc
        |T| * R⁻¹ ≤ K * 2 := mul_le_mul hT hRinv (inv_nonneg.mpr hRpos.le) hK
        _ = 2 * K := by ring
    let a' : ℝ := a / R
    let d' : ℝ := d / R
    have hd' : 8 ≤ d' := by
      dsimp [d']; rw [le_div_iff₀ hRpos]; nlinarith [hR.2]
    have hEq' : EqOn h₁ h₂ (Icc (a' - d') (a' + d')) := by
      intro ζ hζ
      have hZ : R * ζ ∈ Icc (a - d) (a + d) := by
        dsimp [a', d'] at hζ
        rw [mem_Icc] at hζ ⊢
        constructor
        · have := (mul_le_mul_iff_right₀ hRpos).mpr hζ.1
          simpa [mul_sub, mul_div_cancel₀ _ hRpos.ne'] using this
        · have := (mul_le_mul_iff_right₀ hRpos).mpr hζ.2
          simpa [mul_add, mul_div_cancel₀ _ hRpos.ne'] using this
      dsimp [h₁, h₂, gf, gg, windowGraph]
      rw [hEq hZ]
    obtain ⟨hh₁, hBand₁, hSlope₁, hIt2₁, hCurv₁, hFlat₁⟩ :=
      windowGraph_normalized_properties hR hfNorm
    obtain ⟨hh₂, hBand₂, hSlope₂, hIt2₂, hCurv₂, hFlat₂⟩ :=
      windowGraph_normalized_properties hR hgNorm
    rw [← hh₁Eq] at hh₁ hBand₁ hSlope₁ hIt2₁ hCurv₁ hFlat₁
    rw [← hh₂Eq] at hh₂ hBand₂ hSlope₂ hIt2₂ hCurv₂ hFlat₂
    have hIt2Deriv1 (ζ : ℝ) : |deriv (deriv h₁) ζ| ≤ 1 / 40 := by
      have := (hIt2₁ ζ).trans (by norm_num : (1 / 50 : ℝ) ≤ 1 / 40)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at this
      exact this
    have hIt2Deriv2 (ζ : ℝ) : |deriv (deriv h₂) ζ| ≤ 1 / 40 := by
      have := (hIt2₂ ζ).trans (by norm_num : (1 / 50 : ℝ) ≤ 1 / 40)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at this
      exact this
    have hEnergyDecay := strainEnergy_decay_of_eqOn_interval hC₃ hθ0 hθ1 hL3 hC2 hM hT'Bd
      hh₁ hh₂ hBand₁ hBand₂ hSlope₁ hSlope₂ hCurv₁ hCurv₂ hIt2Deriv1 hIt2Deriv2
      hFlat₁ hFlat₂ hSol₁_raw hSol₂_raw hd' hEq'
    let E_sq : ℝ := C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋
    have hFloorNonneg : 0 ≤ ⌊(d' / 2 - 3) / 3⌋ :=
      Int.floor_nonneg.mpr (by linarith)
    have hEnn : 0 ≤ E_sq := by positivity
    let u₁ : Cartesian → Cartesian := fun y => uf_phys (R • y)
    let u₂ : Cartesian → Cartesian := fun y => ug_phys (R • y)
    let A₁ : Cartesian → Tensor := fun y => R • Af_raw (R • y)
    let A₂ : Cartesian → Tensor := fun y => R • Ag_raw (R • y)
    let p₁ : Cartesian → ℝ := fun y => R * pf_raw (R • y)
    let p₂ : Cartesian → ℝ := fun y => R * pg_raw (R • y)
    have hSol₁_patch : IsFixedForceSolution 1 T' (fun ζ => 1 + R⁻¹ * f.onReal (R * ζ)) u₁ A₁ p₁ := by
      rw [← hh₁Eq]; exact hSol₁_raw
    have hSol₂_patch : IsFixedForceSolution 1 T' (fun ζ => 1 + R⁻¹ * g.onReal (R * ζ)) u₂ A₂ p₂ := by
      rw [← hh₂Eq]; exact hSol₂_raw
    have hu₁Cont_patch : ContinuousOn u₁ (closure (graphTube (fun ζ => 1 + R⁻¹ * f.onReal (R * ζ)))) := by
      rw [← hh₁Eq]; exact hu₁Cont_raw
    have hu₂Cont_patch : ContinuousOn u₂ (closure (graphTube (fun ζ => 1 + R⁻¹ * g.onReal (R * ζ)))) := by
      rw [← hh₂Eq]; exact hu₂Cont_raw
    have hEq_patch : EqOn (fun ζ => 1 + R⁻¹ * f.onReal (R * ζ))
        (fun ζ => 1 + R⁻¹ * g.onReal (R * ζ)) (Icc (a' - d') (a' + d')) := by
      rw [← hh₁Eq, ← hh₂Eq]; exact hEq'
    have hEnergy_patch : (∫ x in rampSlab (fun ζ => 1 + R⁻¹ * f.onReal (R * ζ))
        (Icc (a' - d' / 2 - 2) (a' + d' / 2 + 2)), strainDensity (A₂ x - A₁ x)) ≤ E_sq := by
      rw [← hh₁Eq]; exact hEnergyDecay
    let w : Cartesian → Cartesian := fun y => u₂ y - u₁ y
    let h₁_alg : ℝ → ℝ := fun ζ => 1 + R⁻¹ * f.onReal (R * ζ)
    let φ : ℝ → ℝ := fun ζ => reducedGraphVelocity h₁_alg w ζ
    have hPatchAt (c₀ : ℝ) (hc₀ : c₀ ∈ Icc (a' - d' / 2) (a' + d' / 2)) :
        ContDiffOn ℝ 1 φ (Ioo (c₀ - 3 / 8) (c₀ + 3 / 8)) ∧
        (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4), |φ z| ≤ C_patch * Real.sqrt E_sq) ∧
        (∀ z ∈ Icc (c₀ - 1 / 4) (c₀ + 1 / 4), |deriv φ z| ≤ C_patch * Real.sqrt E_sq) :=
      patch_boundary_velocity_bounds hσ₀ hσ₁ hR hCB1_nn hB1_spec hfNorm hgNorm
        hSol₁_patch hSol₂_patch hu₁Cont_patch hu₂Cont_patch
        hd' hEnn hEq_patch hEnergy_patch hc₀
    have hVelDiffEq (z : ℝ) (hz : z ∈ Icc (a - d / 2) (a + d / 2)) :
        (V.velocity M R T g - V.velocity M R T f).onReal z = φ (z / R) := by
      have hzIoo : z ∈ Ioo (a - d) (a + d) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hEvG : gg =ᶠ[𝓝 z] gf :=
        Eventually.mono (isOpen_Ioo.mem_nhds hzIoo) fun t ht => by
          simp only [gg, gf, windowGraph, hEq (Ioo_subset_Icc_self ht)]
      have hGz : gg z = gf z := hEvG.eq_of_nhds
      have hDGz : deriv gg z = deriv gf z := hEvG.deriv.eq_of_nhds
      have hSubOn : (V.velocity M R T g - V.velocity M R T f).onReal z =
          (V.velocity M R T g).onReal z - (V.velocity M R T f).onReal z := rfl
      rw [hSubOn, V.velocity_onReal M R T g hgLt,
        V.velocity_onReal M R T f hfLt]
      dsimp only [graphVelocityAtFixedForce, gg, gf]
      change reducedGraphVelocity gg ug_phys z - reducedGraphVelocity gf uf_phys z = φ (z / R)
      have hRedLin :
          reducedGraphVelocity gg ug_phys z - reducedGraphVelocity gf uf_phys z =
            reducedGraphVelocity gf (fun x => ug_phys x - uf_phys x) z := by
        unfold reducedGraphVelocity sectionAxialMean radialMean
        rw [hGz, hDGz]
        have hMerCl (r : ℝ) (hr : r ∈ uIcc 0 (gf z)) (g_fn : ℝ → ℝ) (hg_eq : g_fn z = gf z) :
            meridianPoint r z ∈ closure (graphTube g_fn) := by
          rw [uIcc_of_le (hgfPos z).le] at hr
          rcases lt_or_eq_of_le hr.2 with hlt | rfl
          · refine subset_closure ?_
            change ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ < g_fn z
            have hN : ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ = r := by
              rw [EuclideanSpace.norm_eq]
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using Real.sqrt_sq hr.1
            rw [hN, hg_eq]; exact hlt
          · let seq : ℕ → Cartesian := fun n => meridianPoint ((1 - 1 / ((n : ℝ) + 2)) * gf z) z
            have hMem : ∀ n, seq n ∈ graphTube g_fn := fun n => by
              have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hC0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
                have := one_div_le_one_div_of_le (by norm_num) hn; linarith
              have hC1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
                have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                linarith
              change ‖(WithLp.toLp 2 ![(1 - 1 / ((n : ℝ) + 2)) * gf z, 0] : Transverse)‖ < g_fn z
              have hN : ‖(WithLp.toLp 2 ![(1 - 1 / ((n : ℝ) + 2)) * gf z, 0] : Transverse)‖ =
                  (1 - 1 / ((n : ℝ) + 2)) * gf z := by
                rw [EuclideanSpace.norm_eq]
                simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
                  Real.sqrt_sq (mul_nonneg hC0 (hgfPos z).le)
              rw [hN, hg_eq]
              exact mul_lt_of_lt_one_left (hgfPos z) hC1
            have hLim : Tendsto seq atTop (𝓝 (meridianPoint (gf z) z)) := by
              have hDiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
                rw [show (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
                    (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun n => n + 1) by
                  ext n; simp [Nat.cast_add]; ring]
                exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
              have h1Sub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
                simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
              have hRad : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * gf z) atTop (𝓝 (gf z)) := by
                simpa only [one_mul] using h1Sub.mul_const (gf z)
              have hC : Continuous (fun r : ℝ => meridianPoint r z) := by
                apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
                refine continuous_pi fun i => ?_; fin_cases i
                · exact continuous_id
                · exact continuous_const
                · exact continuous_const
              exact (hC.tendsto _).comp hRad
            exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩
        have hI1 : IntervalIntegrable (fun r => r * (uf_phys (meridianPoint r z)) 2) volume 0 (gf z) := by
          apply ContinuousOn.intervalIntegrable
          exact continuousOn_id.mul ((EuclideanSpace.proj 2).continuous.comp_continuousOn
            (huFCont_raw.comp (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn).comp
              (continuousOn_pi.mpr fun i => by
                fin_cases i <;> first | exact continuousOn_id | exact continuousOn_const)
              (mapsTo_univ _ _))
              fun r hr => hMerCl r hr gf rfl))
        have hI2 : IntervalIntegrable (fun r => r * (ug_phys (meridianPoint r z)) 2) volume 0 (gf z) := by
          apply ContinuousOn.intervalIntegrable
          exact continuousOn_id.mul ((EuclideanSpace.proj 2).continuous.comp_continuousOn
            (huGCont_raw.comp (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousOn).comp
              (continuousOn_pi.mpr fun i => by
                fin_cases i <;> first | exact continuousOn_id | exact continuousOn_const)
              (mapsTo_univ _ _))
              fun r hr => hMerCl r hr gg hGz))
        have hSubMean :
            (2 / gf z ^ 2) * (∫ r in (0 : ℝ)..gf z, r * (ug_phys (meridianPoint r z)) 2) -
              (2 / gf z ^ 2) * (∫ r in (0 : ℝ)..gf z, r * (uf_phys (meridianPoint r z)) 2) =
              (2 / gf z ^ 2) * ∫ r in (0 : ℝ)..gf z,
                r * ((ug_phys (meridianPoint r z)) 2 - (uf_phys (meridianPoint r z)) 2) := by
          have hM := mul_sub (2 / gf z ^ 2)
            (∫ r in (0 : ℝ)..gf z, r * (ug_phys (meridianPoint r z)) 2)
            (∫ r in (0 : ℝ)..gf z, r * (uf_phys (meridianPoint r z)) 2)
          rw [← hM, ← intervalIntegral.integral_sub hI2 hI1]
          congr 1
          apply intervalIntegral.integral_congr
          intro r _
          ring
        have hAlg : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₀ : ℝ,
            (a₁ - d₀ * (b₁ - c₁)) - (a₂ - d₀ * (b₂ - c₂)) =
              (a₁ - a₂) - d₀ * ((b₁ - b₂) - (c₁ - c₂)) := fun _ _ _ _ _ _ _ => by ring
        simp only [PiLp.sub_apply]
        rw [hAlg, hSubMean]
      rw [hRedLin]
      have hScale := reducedGraphVelocity_scale hRpos (hgfC2.differentiable (by norm_num)) hgfPos
        (fun x => ug_phys x - uf_phys x) (z / R)
      have hMulZ : R * (z / R) = z := mul_div_cancel₀ z hRpos.ne'
      rw [hMulZ] at hScale
      rw [← hScale]
      change reducedGraphVelocity h₁ w (z / R) = φ (z / R)
      rw [hh₁Eq]
    have hValBd (z : ℝ) (hz : z ∈ Icc (a - d / 2) (a + d / 2)) :
        |(V.velocity M R T g - V.velocity M R T f).onReal z| ≤ C_patch * Real.sqrt E_sq := by
      rw [hVelDiffEq z hz]
      have hz' : z / R ∈ Icc (a' - d' / 2) (a' + d' / 2) := by
        dsimp [a', d']; rw [mem_Icc] at hz ⊢
        constructor
        · calc a / R - d / R / 2 = (a - d / 2) / R := by ring
            _ ≤ z / R := div_le_div_of_nonneg_right hz.1 hRpos.le
        · calc z / R ≤ (a + d / 2) / R := div_le_div_of_nonneg_right hz.2 hRpos.le
            _ = a / R + d / R / 2 := by ring
      exact (hPatchAt (z / R) hz').2.1 (z / R)
        ⟨sub_le_self _ (by norm_num), le_add_of_nonneg_right (by norm_num)⟩
    have hHolBd (z₁ : ℝ) (hz₁ : z₁ ∈ Icc (a - d / 2) (a + d / 2))
        (z₂ : ℝ) (hz₂ : z₂ ∈ Icc (a - d / 2) (a + d / 2)) :
        |(V.velocity M R T g - V.velocity M R T f).onReal z₁ -
          (V.velocity M R T g - V.velocity M R T f).onReal z₂| ≤
          (16 * C_patch * Real.sqrt E_sq) * |z₁ - z₂| ^ σ := by
      rw [hVelDiffEq z₁ hz₁, hVelDiffEq z₂ hz₂]
      have hz₁' : z₁ / R ∈ Icc (a' - d' / 2) (a' + d' / 2) := by
        dsimp [a', d']; rw [mem_Icc] at hz₁ ⊢
        constructor
        · calc a / R - d / R / 2 = (a - d / 2) / R := by ring
            _ ≤ z₁ / R := div_le_div_of_nonneg_right hz₁.1 hRpos.le
        · calc z₁ / R ≤ (a + d / 2) / R := div_le_div_of_nonneg_right hz₁.2 hRpos.le
            _ = a / R + d / R / 2 := by ring
      have hz₂' : z₂ / R ∈ Icc (a' - d' / 2) (a' + d' / 2) := by
        dsimp [a', d']; rw [mem_Icc] at hz₂ ⊢
        constructor
        · calc a / R - d / R / 2 = (a - d / 2) / R := by ring
            _ ≤ z₂ / R := div_le_div_of_nonneg_right hz₂.1 hRpos.le
        · calc z₂ / R ≤ (a + d / 2) / R := div_le_div_of_nonneg_right hz₂.2 hRpos.le
            _ = a / R + d / R / 2 := by ring
      have hCP_nn : 0 ≤ C_patch := by
        have := patchDerivCoeff_pos (by norm_num : (1 : ℝ) ≤ 3) 1
        dsimp only [C_patch]; positivity
      by_cases hNear : |z₁ - z₂| ≤ 1 / 8
      · have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
        have hDistQ : |z₁ / R - z₂ / R| ≤ 1 / 4 := by
          rw [← sub_div, abs_div, abs_of_pos hRpos, div_eq_mul_inv]
          calc
            |z₁ - z₂| * R⁻¹ ≤ (1 / 8) * 2 :=
              mul_le_mul hNear hRinv (inv_nonneg.mpr hRpos.le) (by norm_num)
            _ = 1 / 4 := by norm_num
        have hP := hPatchAt (z₁ / R) hz₁'
        let J_loc := Icc (z₁ / R - 1 / 4) (z₁ / R + 1 / 4)
        have hSubIoo : J_loc ⊆ Ioo (z₁ / R - 3 / 8) (z₁ / R + 3 / 8) := fun t ht =>
          ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
        have hDiffLoc : DifferentiableOn ℝ φ J_loc :=
          (hP.1.differentiableOn one_ne_zero).mono hSubIoo
        have hDerivLoc : ∀ t ∈ J_loc, ‖derivWithin φ J_loc t‖ ≤ C_patch * Real.sqrt E_sq := by
          intro t ht
          have htIoo : t ∈ Ioo (z₁ / R - 3 / 8) (z₁ / R + 3 / 8) := hSubIoo ht
          have hU : UniqueDiffWithinAt ℝ J_loc t :=
            (uniqueDiffOn_Icc (by linarith only : z₁ / R - 1 / 4 < z₁ / R + 1 / 4)) t ht
          have hEqD : derivWithin φ J_loc t = deriv φ t := by
            have hDA : DifferentiableAt ℝ φ t :=
              (hP.1.contDiffAt (isOpen_Ioo.mem_nhds htIoo)).differentiableAt one_ne_zero
            rw [hDA.hasDerivAt.hasDerivWithinAt.derivWithin hU]
          rw [hEqD, Real.norm_eq_abs]
          exact hP.2.2 t ht
        have hz1Mem : z₁ / R ∈ J_loc := ⟨sub_le_self _ (by norm_num), le_add_of_nonneg_right (by norm_num)⟩
        have hz2Mem : z₂ / R ∈ J_loc := by
          have := abs_le.mp hDistQ
          exact ⟨by linarith only [this.2], by linarith only [this.1]⟩
        have hLip := (convex_Icc (z₁ / R - 1 / 4) (z₁ / R + 1 / 4)).norm_image_sub_le_of_norm_derivWithin_le
          hDiffLoc hDerivLoc hz2Mem hz1Mem
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
        have hAbsQ : |z₁ / R - z₂ / R| ≤ 2 * |z₁ - z₂| := by
          rw [← sub_div, abs_div, abs_of_pos hRpos, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right hRinv (abs_nonneg _)
        have hRpow : |z₁ - z₂| ≤ |z₁ - z₂| ^ σ :=
          Real.self_le_rpow_of_le_one (abs_nonneg _) (hNear.trans (by norm_num)) hσ₁.le
        calc
          |φ (z₁ / R) - φ (z₂ / R)|
            ≤ (C_patch * Real.sqrt E_sq) * |z₁ / R - z₂ / R| := hLip
          _ ≤ (C_patch * Real.sqrt E_sq) * (2 * |z₁ - z₂|) :=
              mul_le_mul_of_nonneg_left hAbsQ (mul_nonneg hCP_nn (Real.sqrt_nonneg _))
          _ ≤ (C_patch * Real.sqrt E_sq) * (2 * |z₁ - z₂| ^ σ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRpow (by norm_num))
                (mul_nonneg hCP_nn (Real.sqrt_nonneg _))
          _ ≤ (16 * C_patch * Real.sqrt E_sq) * |z₁ - z₂| ^ σ := by
              have hNn : 0 ≤ C_patch * Real.sqrt E_sq * |z₁ - z₂| ^ σ :=
                mul_nonneg (mul_nonneg hCP_nn (Real.sqrt_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
              linarith only [hNn]
      · have hFar : (1 / 8 : ℝ) < |z₁ - z₂| := lt_of_not_ge hNear
        have hPowFar : (1 / 8 : ℝ) ≤ |z₁ - z₂| ^ σ := by
          have h1 : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ σ :=
            Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hσ₁.le
          have h2 : (1 / 8 : ℝ) ^ σ ≤ |z₁ - z₂| ^ σ :=
            Real.rpow_le_rpow (by norm_num) hFar.le hσ₀.le
          exact h1.trans h2
        have hV1 := (hPatchAt (z₁ / R) hz₁').2.1 (z₁ / R)
          ⟨sub_le_self _ (by norm_num), le_add_of_nonneg_right (by norm_num)⟩
        have hV2 := (hPatchAt (z₂ / R) hz₂').2.1 (z₂ / R)
          ⟨sub_le_self _ (by norm_num), le_add_of_nonneg_right (by norm_num)⟩
        calc
          |φ (z₁ / R) - φ (z₂ / R)| ≤ |φ (z₁ / R)| + |φ (z₂ / R)| := abs_sub _ _
          _ ≤ C_patch * Real.sqrt E_sq + C_patch * Real.sqrt E_sq := add_le_add hV1 hV2
          _ = (16 * C_patch * Real.sqrt E_sq) * (1 / 8 : ℝ) := by ring
          _ ≤ (16 * C_patch * Real.sqrt E_sq) * |z₁ - z₂| ^ σ :=
              mul_le_mul_of_nonneg_left hPowFar
                (mul_nonneg (mul_nonneg (by norm_num) hCP_nn) (Real.sqrt_nonneg _))
    have hCP_nn : 0 ≤ C_patch := by
      have := patchDerivCoeff_pos (by norm_num : (1 : ℝ) ≤ 3) 1
      dsimp only [C_patch]; positivity
    have hRes := restrictLineHolder_norm_le_of_holder (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
      hσ₀.le hσ₁.le (mul_nonneg hCP_nn (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hCP_nn) (Real.sqrt_nonneg _))
      (V.velocity M R T g - V.velocity M R T f) hValBd hHolBd
    -- Bound `Real.sqrt E_sq` by `Real.sqrt C_dec * (1 + K) * (1 + M)^(3/2) * θ⁻¹ * exp(-c * d)`
    have hFloorBound : d / 12 - 2 ≤ (⌊(d' / 2 - 3) / 3⌋ : ℝ) := by
      have hMul : (d / 2) * R ≤ d := by
        calc
          (d / 2) * R ≤ (d / 2) * 2 := mul_le_mul_of_nonneg_left hR.2 (by linarith only [hd])
          _ = d := by ring
      have hHalf : d / 2 ≤ d' := (le_div_iff₀ hRpos).mpr hMul
      have hLt := Int.sub_one_lt_floor ((d' / 2 - 3) / 3)
      linarith only [hHalf, hLt]
    have hThetaPow : θ ^ ⌊(d' / 2 - 3) / 3⌋ ≤ θ ^ (-2 : ℝ) * Real.exp (-(2 * c) * d) := by
      rw [← Real.rpow_intCast θ ⌊(d' / 2 - 3) / 3⌋]
      have hLe1 : θ ^ (⌊(d' / 2 - 3) / 3⌋ : ℝ) ≤ θ ^ (d / 12 - 2) :=
        Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hFloorBound
      have hEq2 : θ ^ (d / 12 - 2) = θ ^ (-2 : ℝ) * Real.exp (-(2 * c) * d) := by
        have hLogInv : Real.log (1 / θ) = -Real.log θ := by rw [one_div, Real.log_inv]
        have hRpowDiv : θ ^ (d / 12) = Real.exp (Real.log θ * (d / 12)) :=
          Real.rpow_def_of_pos hθ0 (d / 12)
        rw [sub_eq_add_neg, Real.rpow_add hθ0, mul_comm, hRpowDiv]
        rw [show Real.log θ * (d / 12) = -(2 * c) * d by dsimp only [c]; rw [hLogInv]; ring]
      exact hLe1.trans_eq hEq2
    have hCdec_nn : 0 ≤ C_dec := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) zero_le_one
    have h1K_nn : 0 ≤ (1 + K) ^ 2 := sq_nonneg _
    have h1M3_nn : 0 ≤ (1 + M) ^ 3 := pow_nonneg (by linarith only [hM]) 3
    have hTh2_nn : 0 ≤ θ ^ (-2 : ℝ) := Real.rpow_nonneg hθ0.le _
    have hExp_nn : 0 ≤ Real.exp (-(2 * c) * d) := (Real.exp_pos _).le
    have hSqrtE : Real.sqrt E_sq ≤
        Real.sqrt C_dec * (1 + K) * (1 + M) ^ (3 / 2 : ℝ) * θ⁻¹ * Real.exp (-c * d) := by
      have hPre_nn : 0 ≤ C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 :=
        mul_nonneg (mul_nonneg hCdec_nn h1K_nn) h1M3_nn
      have hE_le : E_sq ≤ (C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ (-2 : ℝ)) * Real.exp (-(2 * c) * d) := by
        dsimp only [E_sq]
        calc
          C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ ⌊(d' / 2 - 3) / 3⌋
            ≤ C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * (θ ^ (-2 : ℝ) * Real.exp (-(2 * c) * d)) :=
                mul_le_mul_of_nonneg_left hThetaPow hPre_nn
          _ = (C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ (-2 : ℝ)) * Real.exp (-(2 * c) * d) := by ring
      have hSqrtExp : Real.sqrt (Real.exp (-(2 * c) * d)) = Real.exp (-c * d) := by
        rw [show -(2 * c) * d = (-c * d) + (-c * d) by ring, Real.exp_add, ← sq,
          Real.sqrt_sq (Real.exp_pos _).le]
      have hSqrtM : Real.sqrt ((1 + M) ^ 3) = (1 + M) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + M) 3, ← Real.rpow_mul (by linarith only [hM])]
        norm_num
      have hSqrtTh : Real.sqrt (θ ^ (-2 : ℝ)) = θ⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hθ0.le, Real.rpow_natCast,
          Real.sqrt_inv, Real.sqrt_sq hθ0.le]
      have hSqrtK : Real.sqrt ((1 + K) ^ 2) = 1 + K := Real.sqrt_sq (by linarith only [hK])
      calc
        Real.sqrt E_sq
          ≤ Real.sqrt ((C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ (-2 : ℝ)) * Real.exp (-(2 * c) * d)) :=
              Real.sqrt_le_sqrt hE_le
        _ = Real.sqrt (C_dec * (1 + K) ^ 2 * (1 + M) ^ 3 * θ ^ (-2 : ℝ)) * Real.sqrt (Real.exp (-(2 * c) * d)) :=
              Real.sqrt_mul (mul_nonneg hPre_nn hTh2_nn) _
        _ = Real.sqrt (C_dec * (1 + K) ^ 2 * (1 + M) ^ 3) * Real.sqrt (θ ^ (-2 : ℝ)) *
              Real.sqrt (Real.exp (-(2 * c) * d)) := by
              rw [Real.sqrt_mul hPre_nn _]
        _ = Real.sqrt (C_dec * (1 + K) ^ 2) * Real.sqrt ((1 + M) ^ 3) * Real.sqrt (θ ^ (-2 : ℝ)) *
              Real.sqrt (Real.exp (-(2 * c) * d)) := by
              rw [Real.sqrt_mul (mul_nonneg hCdec_nn h1K_nn) _]
        _ = Real.sqrt C_dec * Real.sqrt ((1 + K) ^ 2) * Real.sqrt ((1 + M) ^ 3) *
              Real.sqrt (θ ^ (-2 : ℝ)) * Real.sqrt (Real.exp (-(2 * c) * d)) := by
              rw [Real.sqrt_mul hCdec_nn _]
        _ = Real.sqrt C_dec * (1 + K) * (1 + M) ^ (3 / 2 : ℝ) * θ⁻¹ * Real.exp (-c * d) := by
              rw [hSqrtK, hSqrtM, hSqrtTh, hSqrtExp]
    have hPowBd : (1 + M) ^ (3 / 2 : ℝ) ≤ (1 + M) ^ p :=
      Real.rpow_le_rpow_of_exponent_le h1M (le_max_right _ _)
    calc
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le
          (V.velocity M R T g - V.velocity M R T f)‖
        ≤ C_patch * Real.sqrt E_sq + 16 * C_patch * Real.sqrt E_sq := hRes
      _ = 17 * C_patch * Real.sqrt E_sq := by ring
      _ ≤ 19 * C_patch * Real.sqrt E_sq := by
          have : 0 ≤ C_patch * Real.sqrt E_sq := mul_nonneg hCP_nn (Real.sqrt_nonneg _)
          linarith
      _ ≤ 19 * C_patch * (Real.sqrt C_dec * (1 + K) * (1 + M) ^ (3 / 2 : ℝ) * θ⁻¹ * Real.exp (-c * d)) := by
          gcongr
      _ = C_large * (1 + M) ^ (3 / 2 : ℝ) * Real.exp (-c * d) := by dsimp [C_large]; ring
      _ ≤ C * (1 + M) ^ p * Real.exp (-c * d) := by
          have hCLarge : C_large ≤ C := (le_max_right _ _).trans (le_max_left _ _)
          gcongr

/-- Unit-radius specialization of `remoteComparison_of_fixedForce` (`R = 1`). -/
theorem remoteComparison_unit_of_fixedForce
    {K σ c₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 50)
    (hB1 : AppB.Lemma01Statement.statement)
    (V : GraphVelocityFamily σ c₀)
    (hFixed : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
        ∃ p : Cartesian → ℝ,
          IsRegularFixedForceSolution R T (windowGraph R w)
            (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x + V.disturbance M R T w x) p)
    (hVelBound : ∃ C₀ ≥ (0 : ℝ), ∃ p₀ ≥ (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
        ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
          ‖V.velocity M R T w‖ ≤ C₀ * (1 + M) ^ p₀) :
    ∃ C > (0 : ℝ), ∃ p : ℝ, 0 ≤ p ∧ ∃ c > (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ T : ℝ, |T| ≤ K →
      ∀ a d : ℝ, ∀ (hd : 0 ≤ d),
      ∀ f ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
      ∀ g ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
        EqOn f.onReal g.onReal (Icc (a - d) (a + d)) →
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ₀.le hσ₁.le
          (V.velocity M 1 T g - V.velocity M 1 T f)‖ ≤
        C * (1 + M) ^ p * Real.exp (-c * d) := by
  obtain ⟨C, hC, p, hp, c, hc, hAll⟩ :=
    remoteComparison_of_fixedForce hK hσ₀ hσ₁ hc₀ hc₀_le hB1 V hFixed hVelBound
  exact ⟨C, hC, p, hp, c, hc, fun M hM T hT a d hd f hf g hg hEq =>
    hAll M hM 1 ⟨by norm_num, by norm_num⟩ T hT a d hd f hf g hg hEq⟩

end

end DropFormation.Manuscript.AppC.Prop01RemoteComparison
