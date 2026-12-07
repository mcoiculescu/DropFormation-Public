import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
import DropFormation.Manuscript.AppC.Lemma06CapillaryExistence
import DropFormation.Manuscript.AppC.Lemma06DilationSections
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Lemma06PatchTransfer
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Higher spatial regularity and translation equivariance of fixed-force flows

For a smooth localized graph profile `b` whose normalized fluctuations satisfy the
C.3 smallness regime, `WindowSetting.fixedForceVelocity` satisfies two properties
needed along the moving window:

1. Shifting the profile axially (`x ↦ b (x + a)`) shifts `reducedGraphVelocity`
   equivariantly (`fixedForceVelocity_translate_reducedGraphVelocity`), via C.3
   uniqueness of `IsCapillarySolution`.
2. Calling B.1 at order `10` on each local cylinder patch upgrades wall values and
   `sectionAxialMean` to `ContDiff ℝ 9` and verifies the radial flux derivative law
   (`fixedForceVelocity_higher_regularity`).
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.S05.WindowFixedForceRegularity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Manifold Topology
open AppA.Lemma01Dilation AppA.Lemma02SlabSymmetry AppA.Lemma03LocalMollify AppA.Lemma05Statement
open AppB.Lemma01MeanSubtraction AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage
open AppB.Lemma01Statement AppB.Lemma01WeakSymmetry AppB.ScreenedPressureSlab
open AppC.Lemma02Dilation AppC.Lemma02RampCancellation AppC.Lemma02Stress
open AppC.Lemma06BoundaryHolder AppC.Lemma06CapillaryExistence AppC.Lemma06Cutoff
open AppC.Lemma06DilationSections AppC.Lemma06DilationTraction AppC.Lemma06Kinematics
open AppC.Lemma06PatchTransfer AppC.Lemma06WindowDivergence
open AppC.Prop01GraphBoundary AppC.Prop01GraphChange AppC.WindowSetting
open S02.Prop01Balance S02.Prop01Shrink S02.Prop01Slab

noncomputable section

private theorem mem_graphTube_iff {g : ℝ → ℝ} (x : Cartesian) :
    x ∈ graphTube g ↔ ‖!₂[x 0, x 1]‖ < g (x 2) := Iff.rfl

private theorem isOpen_graphTube_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    IsOpen (graphTube g) := isOpen_graphTube hg

private theorem strain_smul_linear (r : ℝ) (M : Cartesian →L[ℝ] Cartesian) :
    strain (r • M) = r • strain M := by
  have hAdj : ContinuousLinearMap.adjoint (r • M) = r • ContinuousLinearMap.adjoint M := by
    refine ContinuousLinearMap.ext fun w => ext_inner_right ℝ fun z => ?_
    simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
  ext v i
  simp only [strain, hAdj, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private theorem backgroundStrain_scale' {R : ℝ} (hR : R ≠ 0) (T : ℝ) :
    R * backgroundStrain R T = backgroundStrain 1 (T / R) := by
  unfold backgroundStrain
  field_simp [hR]

private theorem stretchingGradient_scale_inv' {R : ℝ} (_hR : R ≠ 0) (e : ℝ) :
    R • stretchingGradient e = stretchingGradient (R * e) := by
  ext v i
  have hRate (j : Fin 3) : stretchingRate (R * e) j = R * stretchingRate e j := by
    fin_cases j <;> simp [stretchingRate] <;> ring
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, stretchingGradient_apply, hRate]
  ring

private theorem stretchingPressure_scale' {R : ℝ} (hR : R ≠ 0) (T : ℝ) :
    R * stretchingPressure R (backgroundStrain R T) =
      stretchingPressure 1 (backgroundStrain 1 (T / R)) := by
  unfold stretchingPressure backgroundStrain
  field_simp [hR]

private theorem frobeniusPairing_smul_left (c : ℝ) (S T : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (c • S) T = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum]

private theorem frobeniusPairing_smul_right (c : ℝ) (S T : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing S (c • T) = c * frobeniusPairing S T := by
  simp only [frobeniusPairing, smul_apply, inner_smul_right, Finset.mul_sum]

private theorem meridianPoint_mem_closure_graphTube {b : ℝ → ℝ} (hbPos : ∀ z, 0 < b z)
    {r z : ℝ} (hr0 : 0 ≤ r) (hrb : r ≤ b z) :
    meridianPoint r z ∈ closure (graphTube b) := by
  by_cases hLt : r < b z
  · refine subset_closure ?_
    rw [mem_graphTube_iff]
    have hNorm : ‖!₂[r, (0 : ℝ)]‖ = r := by
      have hSq : ‖!₂[r, (0 : ℝ)]‖ ^ 2 = r ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
    simpa [meridianPoint, hNorm] using hLt
  · have hEq : r = b z := le_antisymm hrb (not_lt.mp hLt)
    subst hEq
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => meridianPoint ((1 - 1 / ((n : ℝ) + 2)) * b z) z, fun n => ?_, ?_⟩
    · change ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ < b z
      have h0 : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * b z := by
        have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        exact mul_nonneg h1.le (hbPos z).le
      have hNorm : ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ =
          (1 - 1 / ((n : ℝ) + 2)) * b z := by
        have hSq : ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ ^ 2 =
            ((1 - 1 / ((n : ℝ) + 2)) * b z) ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact (sq_eq_sq₀ (norm_nonneg _) h0).mp hSq
      rw [hNorm]
      nlinarith [hbPos z, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    · have hRec : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply]; push_cast; ring_nf
      have hLim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * b z) atTop (𝓝 ((1 - 0) * b z)) :=
        (tendsto_const_nhds.sub hRec).mul_const (b z)
      rw [sub_zero, one_mul] at hLim
      have hContMer : Continuous (fun ρ => meridianPoint ρ z) := by
        have heq : (fun ρ => meridianPoint ρ z) = fun ρ =>
            ρ • EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) z := by
          funext ρ; ext i; fin_cases i <;> simp [meridianPoint]
        rw [heq]
        exact (continuous_id.smul continuous_const).add continuous_const
      exact hContMer.continuousAt.tendsto.comp hLim

private theorem cartesianAxisymmetricOn_of_ae {b : ℝ → ℝ} (hbC : Continuous b)
    {u : Cartesian → Cartesian}
    (hAxisAe : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube b),
      u (rotateCartesian φ x) = rotateCartesian φ (u x))
    (huContCl : ContinuousOn u (closure (graphTube b))) :
    CartesianAxisymmetricOn (graphTube b) u := by
  intro x hx φ
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC
  have hPre : ∀ θ : Real.Angle, ∀ w : Cartesian, rotation θ w ∈ graphTube b ↔ w ∈ graphTube b := by
    intro θ w
    rw [mem_graphTube_iff, mem_graphTube_iff]
    have hNorm : ‖!₂[(rotation θ w) 0, (rotation θ w) 1]‖ = ‖!₂[w 0, w 1]‖ := by
      have hSq : ‖!₂[(rotation θ w) 0, (rotation θ w) 1]‖ ^ 2 = ‖!₂[w 0, w 1]‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, rotation_apply, PiLp.toLp_apply]
        have hc := Real.Angle.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
    rw [hNorm, rotation_axial]
  have hImg : (rotation (φ : Real.Angle)) '' graphTube b = graphTube b := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩; exact (hPre (φ : Real.Angle) w).mpr hw
    · intro hy; exact ⟨rotation (-(φ : Real.Angle)) y, (hPre (-(φ : Real.Angle)) y).mpr hy,
        by simp [← rotation_add, rotation_zero]⟩
  have hLCont : ContinuousOn (fun y => u (rotateCartesian φ y)) (closure (graphTube b)) := by
    refine huContCl.comp (rotation (φ : Real.Angle)).continuous.continuousOn ?_
    exact fun y hy => (isClosed_closure.preimage (rotation (φ : Real.Angle)).continuous).closure_subset_iff.mpr
      (fun w hw => subset_closure (by rw [← hImg]; exact ⟨w, hw, rfl⟩)) hy
  have hRCont : ContinuousOn (fun y => rotateCartesian φ (u y)) (closure (graphTube b)) :=
    (rotation (φ : Real.Angle)).continuous.continuousOn.comp huContCl (mapsTo_univ _ _)
  exact (eqOn_closure_of_ae_eq_open hTubeOpen hLCont hRCont (hAxisAe φ)) (subset_closure hx)

private theorem sectionAxialMean_eq_sectionMean {b : ℝ → ℝ} {u : Cartesian → Cartesian}
    (hbPos : ∀ z, 0 < b z) (hAxis : CartesianAxisymmetricOn (graphTube b) u) (z : ℝ) :
    sectionAxialMean b u z = sectionMean b u z := by
  have hRamp : rampSlab b (univ : Set ℝ) = graphTube b := by
    ext x; simp [rampSlab, mem_graphTube_iff]
  have hAxisRamp : CartesianAxisymmetricOn (rampSlab b (univ : Set ℝ)) u := by rwa [hRamp]
  rw [sectionAxialMean_eq_disc (mem_univ z) (hbPos z) hAxisRamp, sectionMean]

private theorem continuous_sectionMean_of_continuousOn {b : ℝ → ℝ} (hbCont : Continuous b)
    (hbPos : ∀ z, 0 < b z) {u : Cartesian → Cartesian}
    (huContCl : ContinuousOn u (closure (graphTube b)))
    (hAxis : CartesianAxisymmetricOn (graphTube b) u) :
    Continuous (sectionMean b u) := by
  have hSecMeanEq (z : ℝ) :
      sectionMean b u z = 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint (b z * r) z) 2 := by
    rw [← sectionAxialMean_eq_sectionMean hbPos hAxis z, sectionAxialMean,
      AppC.Prop01RadialTrace.radialMean]
    have hInt : (∫ r in (0 : ℝ)..b z, r * u (meridianPoint r z) 2) =
        b z ^ 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint (b z * r) z) 2 := by
      have hc := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun r => r * u (meridianPoint r z) 2) (b z)
      simp only [smul_eq_mul, mul_zero, mul_one] at hc
      rw [← hc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1; funext r; ring
    rw [hInt]
    field_simp [(hbPos z).ne']
  rw [continuous_iff_continuousAt]
  intro z₀
  let K : ℝ := |z₀| + 1
  let clampZ : ℝ → ℝ := fun z => max (-K) (min K z)
  let clampR : ℝ → ℝ := fun r => max 0 (min 1 r)
  let F : ℝ × ℝ → ℝ := fun p => p.2 * u (meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) 2
  have hFCont : Continuous F := by
    have hClZ : Continuous clampZ := continuous_const.max (continuous_const.min continuous_id)
    have hClR : Continuous clampR := continuous_const.max (continuous_const.min continuous_id)
    have hMer : Continuous (fun p : ℝ × ℝ =>
        meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) := by
      have hEq : (fun p : ℝ × ℝ =>
          meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) = fun p =>
          (b (clampZ p.1) * clampR p.2) • EuclideanSpace.single (0 : Fin 3) 1 +
            (clampZ p.1) • EuclideanSpace.single (2 : Fin 3) 1 := by
        funext p; ext i; fin_cases i <;> simp [meridianPoint]
      rw [hEq]
      exact (((hbCont.comp (hClZ.comp continuous_fst)).mul (hClR.comp continuous_snd)).smul
        continuous_const).add ((hClZ.comp continuous_fst).smul continuous_const)
    have hInCl : ∀ p : ℝ × ℝ,
        meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1) ∈ closure (graphTube b) := fun p => by
      refine meridianPoint_mem_closure_graphTube hbPos ?_ ?_
      · exact mul_nonneg (hbPos _).le (le_max_left _ _)
      · exact mul_le_of_le_one_right (hbPos _).le (max_le (by norm_num) (min_le_left _ _))
    have hU : Continuous (fun p : ℝ × ℝ =>
        u (meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
        (continuousOn_univ.mp (huContCl.comp hMer.continuousOn (fun p _ => hInCl p)))
    exact continuous_snd.mul hU
  have hIntCont : Continuous (fun z : ℝ => 2 * ∫ r in (0 : ℝ)..1, F (z, r)) := by
    refine continuous_const.mul ?_
    have hC1 : Continuous (fun z => ∫ r in Ioc (0 : ℝ) 1, F (z, r)) := by
      have hcc := continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun z r => F (z, r)) hFCont (s := Icc 0 1) isCompact_Icc
      simpa only [integral_Icc_eq_integral_Ioc] using hcc
    simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hC1
  have hEv : sectionMean b u =ᶠ[𝓝 z₀] fun z : ℝ => 2 * ∫ r in (0 : ℝ)..1, F (z, r) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show z₀ ∈ Ioo (-K) K by
      dsimp only [K]; exact ⟨by linarith [neg_abs_le z₀], by linarith [le_abs_self z₀]⟩)] with z hz
    rw [hSecMeanEq z]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    have hcz : clampZ z = z := by
      dsimp only [clampZ]; rw [min_eq_right hz.2.le, max_eq_right hz.1.le]
    have hcr : clampR r = r := by
      dsimp only [clampR]; rw [min_eq_right hr.2, max_eq_right hr.1]
    simp only [F, hcz, hcr]
  exact hIntCont.continuousAt.congr hEv.symm

theorem sectionAxialMean_fixedForce_zero {R T : ℝ} {b : ℝ → ℝ}
    (hbCont : Continuous b) (hbPos : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R T b u A p)
    (huContCl : ContinuousOn u (closure (graphTube b)))
    (hAxis : CartesianAxisymmetricOn (graphTube b) u) :
    sectionAxialMean b u 0 = 0 := by
  rw [sectionAxialMean_eq_sectionMean hbPos hAxis 0]
  obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol.centralMean
  have hCont := continuous_sectionMean_of_continuousOn hbCont hbPos huContCl hAxis
  have hAll : sectionMean b u = m := Measure.eq_of_ae_eq hmAE hCont hmCont
  rw [hAll, hmZero]

private theorem weakDerivative_sub_const {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hCont : ContinuousOn u Ω) (hW : WeakDerivative volume Ω u A) (c : Cartesian) :
    WeakDerivative volume Ω (fun x => u x - c) A := by
  have hFDerivZero : fderiv ℝ (fun _ : Cartesian => c) = fun _ => 0 := by
    funext x; exact fderiv_const_apply c
  have hC : WeakDerivative volume Ω (fun _ : Cartesian => c) (fun _ => 0) := by
    have h := weakDerivative_of_contDiffOn hΩ (contDiffOn_const (c := c))
    simpa only [hFDerivZero] using h
  intro e ψ hψ hψc hψs
  have h1 := hW e ψ hψ hψc hψs
  have h2 := hC e ψ hψ hψc hψs
  simp only [zero_apply, smul_zero, integral_zero, neg_zero] at h2
  have hInt {v : Cartesian → Cartesian} (hv : ContinuousOn v Ω) :
      IntegrableOn (fun y => fderiv ℝ ψ y e • v y) Ω volume := by
    let g : Cartesian → Cartesian := fun y => fderiv ℝ ψ y e • v y
    have hK : IsCompact (tsupport ψ) := hψc
    have hContK : ContinuousOn g (tsupport ψ) := by
      have hFDerivCont : Continuous (fun y => fderiv ℝ ψ y e) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hFDerivCont.continuousOn.smul (hv.mono hψs)
    have hIntK : IntegrableOn g (tsupport ψ) volume := hContK.integrableOn_compact hK
    have hMeasK : MeasurableSet (tsupport ψ) := (isClosed_tsupport (f := ψ)).measurableSet
    have hIntInd : Integrable ((tsupport ψ).indicator g) volume :=
      hIntK.integrable_indicator hMeasK
    have hEq : (tsupport ψ).indicator g = g := by
      funext y
      by_cases hyK : y ∈ tsupport ψ
      · exact indicator_of_mem hyK g
      · simp [g, fderiv_of_notMem_tsupport ℝ hyK, indicator_of_notMem hyK]
    rw [hEq] at hIntInd
    exact hIntInd.integrableOn
  have hSub : (fun y => fderiv ℝ ψ y e • (u y - c)) =
      (fun y => fderiv ℝ ψ y e • u y - fderiv ℝ ψ y e • c) := funext fun y => smul_sub _ _ _
  rw [hSub, integral_sub (hInt hCont) (hInt continuousOn_const), h1, h2, sub_zero]

/-! ### Part 1: Rescaling and axial translation of `IsCapillarySolution` for equivariance -/

private theorem mem_graphTube_shift_iff {b : ℝ → ℝ} (a : ℝ) (y : Cartesian) :
    y ∈ graphTube (fun x => b (x + a)) ↔
      y + EuclideanSpace.single (2 : Fin 3) a ∈ graphTube b := by
  have h2 : (y + EuclideanSpace.single (2 : Fin 3) a) 2 = y 2 + a := by
    simp [PiLp.add_apply]
  have h01 : !₂[(y + EuclideanSpace.single (2 : Fin 3) a) 0,
      (y + EuclideanSpace.single (2 : Fin 3) a) 1] = !₂[y 0, y 1] := by
    ext i; fin_cases i <;> simp [PiLp.add_apply]
  rw [mem_graphTube_iff, mem_graphTube_iff, h2, h01]

private theorem capillaryWallPairing_shift {b : ℝ → ℝ} (a : ℝ)
    {φ : Cartesian → Cartesian} :
    let ψ : Cartesian → Cartesian := fun x => φ (x - EuclideanSpace.single (2 : Fin 3) a)
    capillaryWallPairing b ψ = capillaryWallPairing (fun x => b (x + a)) φ := by
  intro ψ
  let F : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature b z * inner ℝ (wallNormal b θ z) (ψ (wallParam b θ z)) *
      (b z * normalFactor b z)
  have hEq (z : ℝ) : F (z + a) = ∫ θ in (0 : ℝ)..2 * Real.pi,
      graphCurvature (fun x => b (x + a)) z *
        inner ℝ (wallNormal (fun x => b (x + a)) θ z)
          (φ (wallParam (fun x => b (x + a)) θ z)) *
        (b (z + a) * normalFactor (fun x => b (x + a)) z) := by
    have hD1 : deriv (fun x => b (x + a)) z = deriv b (z + a) := by
      simpa using (deriv_comp_add_const b a z)
    have hD2 : deriv (deriv (fun x => b (x + a))) z = deriv (deriv b) (z + a) := by
      have hFun : deriv (fun x => b (x + a)) = fun x => deriv b (x + a) :=
        funext fun x => by simpa using deriv_comp_add_const b a x
      rw [hFun]
      simpa using deriv_comp_add_const (deriv b) a z
    have hNF : normalFactor (fun x => b (x + a)) z = normalFactor b (z + a) := by
      simp only [normalFactor, hD1]
    have hCurv : graphCurvature (fun x => b (x + a)) z = graphCurvature b (z + a) := by
      simp only [graphCurvature, hD2, hNF]
    have hNorm (θ : ℝ) : wallNormal (fun x => b (x + a)) θ z = wallNormal b θ (z + a) := by
      simp only [wallNormal, hD1, hNF]
    have hPt (θ : ℝ) : wallParam b θ (z + a) - EuclideanSpace.single (2 : Fin 3) a =
        wallParam (fun x => b (x + a)) θ z := by
      ext i; fin_cases i <;> simp [wallParam, PiLp.sub_apply]
    dsimp only [F]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [ψ]
    rw [hPt θ, hCurv, hNorm θ, hNF]
  change (∫ z, F z) = _
  rw [← integral_add_right_eq_self F a]
  exact integral_congr_ae (Eventually.of_forall hEq)

private theorem rotateCartesian_sub (φ : ℝ) (x y : Cartesian) :
    rotateCartesian φ (x - y) = rotateCartesian φ x - rotateCartesian φ y := by
  ext i; fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply] <;> ring

private theorem capillarySolution_shift {R T : ℝ} {b : ℝ → ℝ} (hbCont : Continuous b)
    (hbPos : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R T b u A p)
    (huContCl : ContinuousOn u (closure (graphTube b))) (a : ℝ) :
    let g := fun x => b (x + a)
    let m := sectionMean b u a
    let uₐ := fun y : Cartesian => u (y + EuclideanSpace.single (2 : Fin 3) a) - m • axialUnit
    let Aₐ := fun y : Cartesian => A (y + EuclideanSpace.single (2 : Fin 3) a)
    let pₐ := fun y : Cartesian => p (y + EuclideanSpace.single (2 : Fin 3) a)
    IsCapillarySolution R T g uₐ Aₐ pₐ ∧ ContinuousOn uₐ (closure (graphTube g)) := by
  intro g m uₐ Aₐ pₐ
  let c := EuclideanSpace.single (2 : Fin 3) a
  let Φ := dilation c (1 : ℝ) one_ne_zero
  have hΦ : ∀ y, Φ y = y + c := fun y => by simp [Φ, dilation_apply]
  have hgCont : Continuous g := hbCont.comp (continuous_id.add continuous_const)
  have hTubeB : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbCont
  have hTubeG : IsOpen (graphTube g) := isOpen_graphTube_of_continuous hgCont
  have hDom : normalizedDomain c (1 : ℝ) one_ne_zero (graphTube b) = graphTube g := by
    ext y; rw [normalizedDomain, mem_preimage, hΦ y]; exact (mem_graphTube_shift_iff a y).symm
  have hQMP := dilation_quasiMeasurePreserving c zero_lt_one hTubeB.measurableSet
  rw [hDom] at hQMP
  have hAxis : CartesianAxisymmetricOn (graphTube b) u :=
    cartesianAxisymmetricOn_of_ae hbCont hSol.axisymmetric huContCl
  have hMaps : MapsTo (fun y => y + c) (closure (graphTube g)) (closure (graphTube b)) := by
    have hPreImg : (fun y => y + c) '' graphTube g = graphTube b := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩; exact (mem_graphTube_shift_iff a y).mp hy
      · intro hx
        refine ⟨x - c, (mem_graphTube_shift_iff a (x - c)).mpr ?_, by simp⟩
        change x - c + c ∈ graphTube b
        rwa [sub_add_cancel]
    have hCl := image_closure_subset_closure_image (continuous_add_const c) (s := graphTube g)
    change (fun y => y + c) '' closure (graphTube g) ⊆ closure ((fun y => y + c) '' graphTube g) at hCl
    rw [hPreImg] at hCl
    intro y hy
    exact hCl ⟨y, hy, rfl⟩
  have hContShift : ContinuousOn (fun y => u (y + c)) (closure (graphTube g)) :=
    huContCl.comp (continuous_id.add continuous_const).continuousOn hMaps
  have hContUₐ : ContinuousOn uₐ (closure (graphTube g)) := hContShift.sub continuousOn_const
  refine ⟨?_, hContUₐ⟩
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
    refine ⟨max N 0 + |a|, fun z hz => hN (z + a) ?_⟩
    have hTri : |z| - |a| ≤ |z + a| := by
      have := abs_add_le (z + a) (-a)
      simpa using sub_le_iff_le_add.mpr this
    linarith [le_max_left N 0]
  · have hWD := weakDerivative_dilation c zero_lt_one hTubeB.measurableSet hSol.weakGradient
    rw [hDom] at hWD
    have hWShift : WeakDerivative volume (graphTube g) (fun y => u (y + c)) Aₐ := by
      intro e ψ hψ hψc hψs
      have h' := hWD e ψ hψ hψc hψs
      simp only [Function.comp_def, dilation_apply, one_smul] at h'
      exact h'
    exact weakDerivative_sub_const hTubeG (hContShift.mono subset_closure) hWShift (m • axialUnit)
  · intro x₁ x₂
    let Ω₀ := rampSlab b (Icc (x₁ + a) (x₂ + a))
    have hMeasΩ₀ : MeasurableSet Ω₀ := measurableSet_rampSlab hbCont.measurable measurableSet_Icc
    have hDomSlab : normalizedDomain c (1 : ℝ) one_ne_zero Ω₀ = rampSlab g (Icc x₁ x₂) := by
      ext y
      rw [normalizedDomain, mem_preimage, hΦ y]
      have hz : (y + c) 2 = y 2 + a := by simp [c, PiLp.add_apply]
      change ((y + c) 2 ∈ Icc (x₁ + a) (x₂ + a) ∧ y + c ∈ graphTube b) ↔
        (y 2 ∈ Icc x₁ x₂ ∧ y ∈ graphTube g)
      rw [mem_graphTube_shift_iff a y |>.symm, hz]
      exact and_congr
        ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
         fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        Iff.rfl
    obtain ⟨hu, hA⟩ := hSol.locallyH1 (x₁ + a) (x₂ + a)
    have hu' := memLp_comp_dilation c zero_lt_one hMeasΩ₀ hu
    have hA' := memLp_comp_dilation c zero_lt_one hMeasΩ₀ hA
    rw [hDomSlab] at hu' hA'
    have hFinSlab : volume (rampSlab g (Icc x₁ x₂)) < (⊤ : ℝ≥0∞) := by
      obtain ⟨M_g, hMg⟩ := (isCompact_Icc (a := x₁) (b := x₂)).exists_bound_of_continuousOn
        hgCont.continuousOn
      have hSub : rampSlab g (Icc x₁ x₂) ⊆ Metric.closedBall 0 (max M_g 0 + max |x₁| |x₂|) := fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy2 : |y 2| ≤ max |x₁| |x₂| := abs_le.mpr
          ⟨by linarith [hy.1.1, neg_abs_le x₁, le_max_left |x₁| |x₂|],
           by linarith [hy.1.2, le_abs_self x₂, le_max_right |x₁| |x₂|]⟩
        have hyTr : ‖!₂[y 0, y 1]‖ ≤ max M_g 0 := by
          have : g (y 2) ≤ M_g := (Real.le_norm_self (g (y 2))).trans (hMg (y 2) hy.1)
          exact ((mem_graphTube_iff y).mp hy.2).le.trans (this.trans (le_max_left _ _))
        have hSq : ‖y‖ ^ 2 ≤ (max M_g 0 + max |x₁| |x₂|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hTr : y 0 ^ 2 + y 1 ^ 2 = ‖!₂[y 0, y 1]‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
          have h1 : ‖!₂[y 0, y 1]‖ ^ 2 ≤ (max M_g 0) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).mpr hyTr
          have h2 : y 2 ^ 2 ≤ (max |x₁| |x₂|) ^ 2 := by
            rw [← sq_abs (y 2)]
            exact (sq_le_sq₀ (abs_nonneg _) (le_max_left |x₁| |x₂| |>.trans' (abs_nonneg _))).mpr hy2
          have hNonneg1 : 0 ≤ max M_g 0 := le_max_right _ _
          have hNonneg2 : 0 ≤ max |x₁| |x₂| := le_max_of_le_left (abs_nonneg _)
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
      exact (measure_mono hSub).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict (rampSlab g (Icc x₁ x₂))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hFinSlab⟩
    refine ⟨?_, ?_⟩
    · exact (hu'.ae_eq (Eventually.of_forall fun y => by simp [Φ, hΦ, c])).sub (memLp_const (m • axialUnit))
    · exact hA'.ae_eq (Eventually.of_forall fun y => by simp [Aₐ, Φ, hΦ, c])
  · have hM := memLp_comp_dilation c zero_lt_one hTubeB.measurableSet hSol.strainL2
    rw [hDom] at hM
    exact hM.ae_eq (Eventually.of_forall fun y => by simp [Aₐ, Φ, hΦ, c])
  · have hM := memLp_comp_dilation c zero_lt_one hTubeB.measurableSet hSol.pressureL2
    rw [hDom] at hM
    exact hM.ae_eq (Eventually.of_forall fun y => by simp [pₐ, Φ, hΦ, c])
  · filter_upwards [hQMP.ae hSol.divergenceFree] with y hy
    simpa only [Aₐ, Φ, hΦ, c] using hy
  · intro φ
    filter_upwards [hQMP.ae (hSol.axisymmetric φ)] with y hy
    have hRot : Φ (rotateCartesian φ y) = rotateCartesian φ (Φ y) := by
      ext i; fin_cases i <;> simp [Φ, hΦ, c, rotateCartesian]
    have hU : u (rotateCartesian φ y + c) = rotateCartesian φ (u (y + c)) := by
      have hy' : u (rotateCartesian φ (Φ y)) = rotateCartesian φ (u (Φ y)) := hy
      rwa [← hRot, hΦ, hΦ] at hy'
    have hRotAx : rotateCartesian φ (m • axialUnit) = m • axialUnit := by
      ext i; fin_cases i <;> simp [rotateCartesian, axialUnit, PiLp.smul_apply, smul_eq_mul]
    change u (rotateCartesian φ y + c) - m • axialUnit =
      rotateCartesian φ (u (y + c) - m • axialUnit)
    rw [hU, rotateCartesian_sub, hRotAx]
  · filter_upwards [hQMP.ae hSol.swirlFree] with y hy
    have hy' : -((y + c) 1) * (u (y + c)) 0 + (y + c) 0 * (u (y + c)) 1 = 0 := by
      simpa only [Φ, hΦ] using hy
    have h0 : (y + c) 0 = y 0 := by simp [c, PiLp.add_apply]
    have h1 : (y + c) 1 = y 1 := by simp [c, PiLp.add_apply]
    have hu0 : (uₐ y) 0 = (u (y + c)) 0 := by simp [uₐ, c, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
    have hu1 : (uₐ y) 1 = (u (y + c)) 1 := by simp [uₐ, c, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
    rw [hu0, hu1, ← h0, ← h1]
    exact hy'
  · intro φ hφ
    let ψ : Cartesian → Cartesian := fun x => φ (x - c)
    have hψ : IsTubeTest ψ := ⟨hφ.1.comp (contDiff_id.sub contDiff_const), by
      obtain ⟨N, hN⟩ := hφ.2
      refine ⟨N + |a|, fun x hx => hN (x - c) ?_⟩
      have hx2 : (x - c) 2 = x 2 - a := by simp [c, PiLp.sub_apply]
      rw [hx2]
      have hTri : |x 2| - |a| ≤ |x 2 - a| := by
        have := abs_add_le (x 2 - a) a
        simpa using sub_le_iff_le_add.mpr this
      linarith⟩
    have hWeakψ := hSol.weakTraction ψ hψ
    have hWall := capillaryWallPairing_shift a (b := b) (φ := φ)
    have hFDeriv (y : Cartesian) : fderiv ℝ ψ (y + c) = fderiv ℝ φ y := by
      have hd : HasFDerivAt ψ (fderiv ℝ φ y) (y + c) := by
        have hId : HasFDerivAt (fun x : Cartesian => x - c) (ContinuousLinearMap.id ℝ Cartesian) (y + c) :=
          (hasFDerivAt_id (y + c)).sub_const c
        have hComp : HasFDerivAt φ (fderiv ℝ φ y) (y + c - c) := by
          rw [add_sub_cancel_right]
          exact (hφ.1.differentiable (by norm_num) y).hasFDerivAt
        have hd' : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ Cartesian)) (y + c) :=
          hComp.comp (y + c) hId
        simpa only [ContinuousLinearMap.comp_id] using hd'
      exact hd.fderiv
    have hInd : ∫ y in graphTube g, frobeniusPairing (stress 1 (pₐ y) (Aₐ y)) (fderiv ℝ φ y) =
        ∫ x in graphTube b, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x) := by
      have hIndEq : ∫ y in graphTube g, frobeniusPairing (stress 1 (pₐ y) (Aₐ y)) (fderiv ℝ φ y) =
          ∫ y : Cartesian, (graphTube b).indicator
            (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) (y + c) := by
        rw [← integral_indicator hTubeG.measurableSet]
        congr 1
        funext y
        by_cases hy : y ∈ graphTube g
        · have hyb : y + c ∈ graphTube b := (mem_graphTube_shift_iff a y).mp hy
          simp [hy, hyb, pₐ, Aₐ, c, hFDeriv y]
        · have hyb : y + c ∉ graphTube b := fun h => hy ((mem_graphTube_shift_iff a y).mpr h)
          simp [hy, hyb]
      rw [hIndEq, integral_add_right_eq_self _ c, integral_indicator hTubeB.measurableSet]
    rw [hInd, hWeakψ, ← hWall]
  · have hAxisUₐ : CartesianAxisymmetricOn (graphTube g) uₐ := by
      intro y hy φ
      have hyb : y + c ∈ graphTube b := (mem_graphTube_shift_iff a y).mp hy
      have hRot := hAxis (y + c) hyb φ
      have hPt : rotateCartesian φ y + c = rotateCartesian φ (y + c) := by
        ext i; fin_cases i <;> simp [c, rotateCartesian, PiLp.add_apply]
      have hRotAx : rotateCartesian φ (m • axialUnit) = m • axialUnit := by
        ext i; fin_cases i <;> simp [rotateCartesian, axialUnit, PiLp.smul_apply]
      change uₐ (rotateCartesian φ y) = rotateCartesian φ (uₐ y)
      simp only [uₐ, show y + EuclideanSpace.single (2 : Fin 3) a = y + c from rfl,
        show rotateCartesian φ y + EuclideanSpace.single (2 : Fin 3) a = rotateCartesian φ y + c from rfl,
        hPt, hRot, rotateCartesian_sub, hRotAx]
    have hSecShift (z : ℝ) : sectionMean g uₐ z = sectionMean b u (z + a) - m := by
      have hgPos : ∀ w, 0 < g w := fun w => hbPos (w + a)
      rw [← sectionAxialMean_eq_sectionMean hgPos hAxisUₐ z,
        ← sectionAxialMean_eq_sectionMean hbPos hAxis (z + a), sectionAxialMean, sectionAxialMean,
        AppC.Prop01RadialTrace.radialMean, AppC.Prop01RadialTrace.radialMean]
      have hB : g z = b (z + a) := rfl
      rw [hB]
      have hInt : (∫ r in (0 : ℝ)..b (z + a), r * uₐ (meridianPoint r z) 2) =
          (∫ r in (0 : ℝ)..b (z + a), r * u (meridianPoint r (z + a)) 2) -
            m * ∫ r in (0 : ℝ)..b (z + a), r := by
        have hMap (r : ℝ) : r * uₐ (meridianPoint r z) 2 = r * u (meridianPoint r (z + a)) 2 - m * r := by
          have hPt : meridianPoint r z + c = meridianPoint r (z + a) := by
            ext i; fin_cases i <;> simp [meridianPoint, c, PiLp.add_apply]
          simp only [uₐ, show meridianPoint r z + EuclideanSpace.single (2 : Fin 3) a =
            meridianPoint r z + c from rfl, hPt, axialUnit, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
          ring
        have hInt1 : IntervalIntegrable (fun r => r * u (meridianPoint r (z + a)) 2) volume 0 (b (z + a)) := by
          have hCont : ContinuousOn (fun r => r * u (meridianPoint r (z + a)) 2) (Icc 0 (b (z + a))) := by
            have hMaps : MapsTo (fun r => meridianPoint r (z + a)) (Icc 0 (b (z + a))) (closure (graphTube b)) :=
              fun r hr => meridianPoint_mem_closure_graphTube hbPos hr.1 hr.2
            have hMer : Continuous (fun r => meridianPoint r (z + a)) := by
              have hEq : (fun r => meridianPoint r (z + a)) = fun r =>
                  r • EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) (z + a) := by
                funext r; ext i; fin_cases i <;> simp [meridianPoint]
              rw [hEq]; exact (continuous_id.smul continuous_const).add continuous_const
            exact continuous_id.continuousOn.mul ((EuclideanSpace.proj 2).continuous.continuousOn.comp
              (huContCl.comp hMer.continuousOn hMaps) (mapsTo_univ _ _))
          exact (hCont.mono (by rw [uIcc_of_le (hbPos _).le])).intervalIntegrable
        have hInt2 : IntervalIntegrable (fun r => m * r) volume 0 (b (z + a)) :=
          (continuous_const.mul continuous_id).intervalIntegrable _ _
        simp_rw [hMap]
        rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const_mul]
      rw [hInt, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      field_simp [(hbPos _).ne']
    refine ⟨fun z => sectionMean b u (z + a) - m, ?_, by simp [m], Eventually.of_forall hSecShift⟩
    exact (continuous_sectionMean_of_continuousOn hbCont hbPos huContCl hAxis).comp
      (continuous_id.add continuous_const) |>.sub continuous_const

private theorem capillaryWallPairing_rescale {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hgC : ContDiff ℝ 2 g) (φ : Cartesian → Cartesian) :
    let H : ℝ → ℝ := fun y => g (R * y) / R
    let ψ : Cartesian → Cartesian := fun x => φ (R⁻¹ • x)
    capillaryWallPairing g ψ = R * capillaryWallPairing H φ := by
  intro H ψ
  have hh1 (t : ℝ) : deriv H t = deriv g (R * t) := by
    have ha : HasDerivAt (fun s : ℝ => R * s) R t := by
      simpa using (hasDerivAt_id t).const_mul R
    have hd : HasDerivAt (fun s => g (R * s) / R) (deriv g (R * t) * R / R) t :=
      ((hgC.differentiable (by norm_num) (R * t)).hasDerivAt.comp t ha).div_const R
    rw [hd.deriv, mul_div_cancel_right₀ _ hR.ne']
  have hh2 (t : ℝ) : deriv (deriv H) t = R * deriv (deriv g) (R * t) := by
    rw [show deriv H = fun s => deriv g (R * s) from funext hh1]
    have ha : HasDerivAt (fun s : ℝ => R * s) R t := by
      simpa using (hasDerivAt_id t).const_mul R
    have hD1 : DifferentiableAt ℝ (deriv g) (R * t) := by
      rw [← iteratedDeriv_one]
      exact hgC.differentiable_iteratedDeriv 1 (by norm_num) (R * t)
    have hd : HasDerivAt (fun s => deriv g (R * s)) (deriv (deriv g) (R * t) * R) t :=
      (hD1.hasDerivAt.comp t ha)
    rw [hd.deriv, mul_comm]
  have hNF (t : ℝ) : normalFactor g (R * t) = normalFactor H t := by
    simp only [normalFactor, hh1]
  have hB_eq (t : ℝ) : g (R * t) = R * H t := by
    dsimp only [H]; rw [mul_div_cancel₀ _ hR.ne']
  have hCurv (t : ℝ) : graphCurvature g (R * t) = R⁻¹ * graphCurvature H t := by
    simp only [graphCurvature, hB_eq t, hh2 t, hNF t]; field_simp [hR.ne']
  have hNorm (θ t : ℝ) : wallNormal g θ (R * t) = wallNormal H θ t := by
    simp only [wallNormal, hh1, hNF]
  have hPsi (θ t : ℝ) : ψ (wallParam g θ (R * t)) = φ (wallParam H θ t) := by
    have hPt : wallParam g θ (R * t) = R • wallParam H θ t := by
      ext i; fin_cases i <;> simp [wallParam, hB_eq t, PiLp.smul_apply, smul_eq_mul] <;> ring
    simp only [ψ, hPt, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  let F : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature g z * inner ℝ (wallNormal g θ z) (ψ (wallParam g θ z)) * (g z * normalFactor g z)
  let G : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature H t * inner ℝ (wallNormal H θ t) (φ (wallParam H θ t)) * (H t * normalFactor H t)
  have hFG (t : ℝ) : F (R * t) = G t := by
    dsimp only [F, G]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [hCurv t, hNorm θ t, hPsi θ t, hNF t, hB_eq t]
    field_simp [hR.ne']
  change (∫ z, F z) = R * ∫ t, G t
  have hScaleInt : (∫ x : ℝ, F x) = R * ∫ t : ℝ, F (R * t) := by
    have hc := Measure.integral_comp_mul_left F R
    rw [abs_inv, abs_of_pos hR, smul_eq_mul] at hc
    calc
      (∫ x : ℝ, F x) = R * (R⁻¹ * ∫ x : ℝ, F x) := by field_simp [hR.ne']
      _ = R * ∫ t : ℝ, F (R * t) := by rw [← hc]
  rw [hScaleInt]
  exact congrArg (R * ·) (integral_congr_ae (Eventually.of_forall hFG))

private theorem integral_dilate_disk' {R r : ℝ} (hR : 0 < R) (f : Transverse → ℝ) :
    (∫ y in Metric.ball 0 (r / R), f (R • y)) = (R ^ 2)⁻¹ * ∫ y in Metric.ball 0 r, f y := by
  let S := Metric.ball (0 : Transverse) r
  let U := Metric.ball (0 : Transverse) (r / R)
  have hMem (y : Transverse) : R • y ∈ S ↔ y ∈ U := by
    change dist (R • y) 0 < r ↔ dist y 0 < r / R
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      lt_div_iff₀ hR, mul_comm R ‖y‖]
  have hIndicator : U.indicator (fun y => f (R • y)) = fun y => S.indicator f (R • y) := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, indicator_of_mem ((hMem y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun hz => hy ((hMem y).1 hz))]
  change (∫ y in U, f (R • y)) = _
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, hIndicator,
    Measure.integral_comp_smul_of_nonneg volume (S.indicator f) R (hR := hR.le),
    finrank_euclideanSpace_fin, integral_indicator Metric.isOpen_ball.measurableSet, smul_eq_mul]

private theorem capillarySolution_rescale_by_R {R T : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hgC : ContDiff ℝ 2 g) (hgPos : ∀ z, 0 < g z)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsCapillarySolution R T g u A p) :
    let H := fun y : ℝ => g (R * y) / R
    let u₁ := fun y : Cartesian => u (R • y)
    let A₁ := fun y : Cartesian => R • A (R • y)
    let p₁ := fun y : Cartesian => R * p (R • y)
    IsCapillarySolution 1 (T / R) H u₁ A₁ p₁ := by
  intro H u₁ A₁ p₁
  let F := dilation (0 : Cartesian) R hR.ne'
  have hFApp (y : Cartesian) : F y = R • y := (dilation_apply (0 : Cartesian) R hR.ne' y).trans (add_zero _)
  have hHPos : ∀ y, 0 < H y := fun y => div_pos (hgPos _) hR
  have hHCont : ContDiff ℝ 2 H := (hgC.comp (contDiff_const.mul contDiff_id)).div_const R
  have hGOpen : IsOpen (graphTube g) := isOpen_graphTube_of_continuous hgC.continuous
  have hHOpen : IsOpen (graphTube H) := isOpen_graphTube_of_continuous hHCont.continuous
  have hDom : normalizedDomain (0 : Cartesian) R hR.ne' (graphTube g) = graphTube H := by
    ext y
    rw [normalizedDomain, mem_preimage, hFApp y, mem_graphTube_iff, mem_graphTube_iff]
    have h01 : !₂[(R • y) 0, (R • y) 1] = R • !₂[y 0, y 1] := by
      ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
    have h2 : (R • y) 2 = R * y 2 := by simp [PiLp.smul_apply, smul_eq_mul]
    rw [h01, h2, norm_smul, Real.norm_of_nonneg hR.le]
    exact ⟨fun h => (lt_div_iff₀' hR).mpr h, fun h => (lt_div_iff₀' hR).mp h⟩
  have hMPF := dilation_quasiMeasurePreserving (0 : Cartesian) hR hGOpen.measurableSet
  rw [hDom] at hMPF
  have hStretchG : R • stretchingGradient (backgroundStrain R T) =
      stretchingGradient (backgroundStrain 1 (T / R)) := by
    rw [stretchingGradient_scale_inv' hR.ne', backgroundStrain_scale' hR.ne']
  have hStretchP : R * stretchingPressure R (backgroundStrain R T) =
      stretchingPressure 1 (backgroundStrain 1 (T / R)) :=
    stretchingPressure_scale' hR.ne' T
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
      rw [abs_mul, abs_of_pos hR]; exact (inv_mul_le_iff₀ hR).mp hz
    rw [show H z = g (R * z) / R from rfl, hN (R * z) ((le_max_left N 0).trans hz'), div_self hR.ne']
  · have hWD := weakDerivative_dilation (0 : Cartesian) hR hGOpen.measurableSet hSol.weakGradient
    rw [hDom] at hWD
    intro e φ hφ hψc hψs
    have h' := hWD e φ hφ hψc hψs
    simp only [Function.comp_def, dilation_apply, add_zero] at h'
    exact h'
  · intro a b'
    have hSubDom : normalizedDomain (0 : Cartesian) R hR.ne' (rampSlab g (Icc (R * a) (R * b'))) =
        rampSlab H (Icc a b') := by
      rw [normalizedDomain_rampSlab_dilation hR, mul_div_cancel_left₀ _ hR.ne',
        mul_div_cancel_left₀ _ hR.ne']
    have hMeas : MeasurableSet (rampSlab g (Icc (R * a) (R * b'))) :=
      measurableSet_rampSlab hgC.continuous.measurable measurableSet_Icc
    obtain ⟨hu, hA⟩ := hSol.locallyH1 (R * a) (R * b')
    refine ⟨?_, ?_⟩
    · have hM := memLp_comp_dilation (0 : Cartesian) hR hMeas hu
      rw [hSubDom] at hM
      exact hM.ae_eq (Eventually.of_forall fun y => by
        simp only [Function.comp_def, dilation_apply, add_zero, u₁])
    · have hM := memLp_comp_dilation (0 : Cartesian) hR hMeas hA
      rw [hSubDom] at hM
      have hM0 : MemLp (fun y => A (R • y)) 2 (volume.restrict (rampSlab H (Icc a b'))) :=
        hM.ae_eq (Eventually.of_forall fun y => by
          simp only [Function.comp_def, dilation_apply, add_zero])
      exact hM0.const_smul R
  · have hM := (memLp_comp_dilation (0 : Cartesian) hR hGOpen.measurableSet hSol.strainL2).const_smul R
    rw [hDom] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change R • strain (A (F y) - stretchingGradient (backgroundStrain R T)) =
      strain (R • A (R • y) - stretchingGradient (backgroundStrain 1 (T / R)))
    rw [hFApp y, ← hStretchG, ← strain_smul_linear, smul_sub]
  · have hM := (memLp_comp_dilation (0 : Cartesian) hR hGOpen.measurableSet hSol.pressureL2).const_mul R
    rw [hDom] at hM
    refine hM.ae_eq (Eventually.of_forall fun y => ?_)
    change R * (p (F y) - stretchingPressure R (backgroundStrain R T)) =
      R * p (R • y) - stretchingPressure 1 (backgroundStrain 1 (T / R))
    rw [hFApp y, ← hStretchP, mul_sub]
  · filter_upwards [hMPF.ae hSol.divergenceFree] with y hy
    change divergenceOf (R • A (R • y)) = 0
    have hDivSmul : divergenceOf (R • A (R • y)) = R * divergenceOf (A (F y)) := by
      rw [hFApp]
      simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hDivSmul, hy, mul_zero]
  · intro φ
    filter_upwards [hMPF.ae (hSol.axisymmetric φ)] with y hy
    have hRot : R • rotateCartesian φ y = rotateCartesian φ (R • y) := by
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    change u (R • rotateCartesian φ y) = rotateCartesian φ (u (R • y))
    rw [hRot, ← hFApp]; exact hy
  · filter_upwards [hMPF.ae hSol.swirlFree] with y hy
    change -y 1 * (u (R • y)) 0 + y 0 * (u (R • y)) 1 = 0
    have hy' : -((F y) 1) * (u (F y)) 0 + (F y) 0 * (u (F y)) 1 = 0 := hy
    rw [hFApp y] at hy'
    have hEq : -y 1 * (u (R • y)) 0 + y 0 * (u (R • y)) 1 =
        R⁻¹ * (-(R * y 1) * (u (R • y)) 0 + (R * y 0) * (u (R • y)) 1) := by field_simp [hR.ne']
    rw [hEq, show (-(R * y 1) * (u (R • y)) 0 + (R * y 0) * (u (R • y)) 1) =
      (-(R • y) 1 * (u (R • y)) 0 + (R • y) 0 * (u (R • y)) 1) by rfl, hy', mul_zero]
  · intro ψ hψ
    let φ : Cartesian → Cartesian := fun x => ψ (R⁻¹ • x)
    have hφ : IsTubeTest φ := ⟨hψ.1.comp (contDiff_id.const_smul R⁻¹), by
      obtain ⟨N, hN⟩ := hψ.2
      refine ⟨R * N, fun x hx => hN (R⁻¹ • x) ?_⟩
      change N ≤ |R⁻¹ * x 2|
      rw [abs_mul, abs_inv, abs_of_pos hR]
      exact (le_inv_mul_iff₀ hR).mpr hx⟩
    have hPsi (y : Cartesian) : ψ y = φ (R • y) := by
      simp [φ, smul_smul, inv_mul_cancel₀ hR.ne']
    have hDeriv (y : Cartesian) : fderiv ℝ ψ y = R • fderiv ℝ φ (R • y) := by
      have hd : HasFDerivAt ψ ((fderiv ℝ φ (R • y)).comp (R • ContinuousLinearMap.id ℝ Cartesian)) y :=
        (((hφ.1.differentiable (by norm_num) (R • y)).hasFDerivAt).comp y
          ((hasFDerivAt_id y).const_smul R)).congr_of_eventuallyEq (Eventually.of_forall hPsi)
      rw [hd.fderiv]; ext v; simp
    have hDil : ∫ x in graphTube g, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) =
        R ^ 3 * ∫ y in graphTube H, frobeniusPairing (stress 1 (p (F y)) (A (F y))) (fderiv ℝ φ (F y)) := by
      have hInd : ∫ y in graphTube H, frobeniusPairing (stress 1 (p (F y)) (A (F y))) (fderiv ℝ φ (F y)) =
          ∫ y : Cartesian, (graphTube g).indicator
            (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) (F y) := by
        rw [← integral_indicator hHOpen.measurableSet]
        congr 1; funext y
        by_cases hy : y ∈ graphTube H
        · have hyG : F y ∈ graphTube g := by
            change y ∈ F ⁻¹' graphTube g
            change y ∈ normalizedDomain (0 : Cartesian) R hR.ne' (graphTube g)
            rw [hDom]; exact hy
          simp [hy, hyG]
        · have hyG : F y ∉ graphTube g := fun h => by apply hy; rw [← hDom]; exact h
          simp [hy, hyG]
      rw [hInd, integral_comp_dilation (0 : Cartesian) hR, smul_eq_mul, integral_indicator hGOpen.measurableSet]
      field_simp [hR.ne']
    have hInt :
        (∫ y in graphTube H, frobeniusPairing (stress 1 (R * p (R • y)) (R • A (R • y))) (fderiv ℝ ψ y)) =
          R⁻¹ * ∫ x in graphTube g, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
      have hL :
          (∫ y in graphTube H, frobeniusPairing (stress 1 (R * p (R • y)) (R • A (R • y))) (fderiv ℝ ψ y)) =
            R ^ 2 * ∫ y in graphTube H, frobeniusPairing (stress 1 (p (F y)) (A (F y))) (fderiv ℝ φ (F y)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [stress_radiusDilation, frobeniusPairing_smul_left, hDeriv y,
          frobeniusPairing_smul_right, hFApp]
        ring
      rw [hL, hDil]; field_simp [hR.ne']
    rw [hInt, hSol.weakTraction φ hφ, capillaryWallPairing_rescale hR hgC ψ]
    field_simp [hR.ne']
    change -capillaryWallPairing H ψ = -capillaryWallPairing H ψ
    rfl
  · obtain ⟨m, hmCont, hmZero, hmAE⟩ := hSol.centralMean
    refine ⟨fun z => m (R * z), hmCont.comp (continuous_const.mul continuous_id),
      by simpa only [mul_zero] using hmZero, ?_⟩
    have hCompZ : Measure.QuasiMeasurePreserving (fun z : ℝ => R * z) volume volume :=
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR.ne'
    filter_upwards [hCompZ.ae hmAE] with z hz
    have hB : g (R * z) = R * H z := by dsimp only [H]; rw [mul_div_cancel₀ _ hR.ne']
    have hHPosz : 0 < H z := pos_of_mul_pos_right (hB ▸ hgPos (R * z)) hR.le
    have hSec : sectionMean H (fun y => u (R • y)) z = sectionMean g u (R * z) := by
      unfold sectionMean
      rw [hB]
      have hEqInt :
          (∫ y' in Metric.ball (0 : Transverse) (R * H z), u (sectionPoint y' (R * z)) 2) =
            R ^ 2 * ∫ y in Metric.ball (0 : Transverse) (H z), u (R • sectionPoint y z) 2 := by
        have hInd := integral_dilate_disk' hR (r := R * H z) (fun y' : Transverse => u (sectionPoint y' (R * z)) 2)
        rw [mul_div_cancel_left₀ _ hR.ne'] at hInd
        have hPt (y : Transverse) : R • sectionPoint y z = sectionPoint (R • y) (R * z) := by
          ext i; fin_cases i <;> simp [sectionPoint, PiLp.smul_apply, smul_eq_mul]
        simp_rw [← hPt] at hInd
        rw [hInd]; field_simp [hR.ne']
      rw [hEqInt, mul_pow, show Real.pi * (R ^ 2 * H z ^ 2) = R ^ 2 * (Real.pi * H z ^ 2) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
    exact hSec.trans hz

/-- **Translation equivariance of `fixedForceVelocity` / `graphOperator`** on a localized graph
profile `b` satisfying C.3 smallness, for any axial shift `a` admitting a regular fixed-force
solution on `x ↦ b (x + a)`. -/
theorem fixedForceVelocity_translate_reducedGraphVelocity
    {M T a : ℝ} {b : ℝ → ℝ} (hM : 1 ≤ M) (hbC : ContDiff ℝ 4 b)
    (hbBand : ∀ z, (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2)
    (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hH₀ : let H₀ := fun y : ℝ => b (b 0 * y) / b 0
      (∀ y, (9 / 10 : ℝ) ≤ H₀ y ∧ H₀ y ≤ 11 / 10) ∧
      (∀ y, |deriv H₀ y| ≤ 1 / 40) ∧
      (∀ y, |H₀ y * deriv (deriv H₀) y| ≤ 1 / 40))
    {ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {pSharp : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b (fixedForceVelocity (b 0) T b) ASharp pSharp)
    (hCont : ContinuousOn (fixedForceVelocity (b 0) T b) (closure (graphTube b)))
    (hExShift : ∃ u p, IsRegularFixedForceSolution (b 0) T (fun x => b (x + a)) u p) :
    ∀ z : ℝ, graphOperator (b 0) T (fun x => b (x + a)) z =
      reducedGraphVelocity b (fixedForceVelocity (b 0) T b) (z + a) := by
  let R := b 0
  let uSharp := fixedForceVelocity R T b
  let g := fun x => b (x + a)
  let uShift := fixedForceVelocity R T g
  have hRPos : 0 < R := lt_of_lt_of_le (by norm_num) (hbBand 0).1
  have hBPos : ∀ z, 0 < b z := fun z => lt_of_lt_of_le (by norm_num) (hbBand z).1
  have hgPos : ∀ z, 0 < g z := fun z => hBPos (z + a)
  have hgC : ContDiff ℝ 2 g := (hbC.of_le (by norm_num)).comp (contDiff_id.add contDiff_const)
  have hShiftReg : ∃ p, IsRegularFixedForceSolution R T g uShift p := by
    classical
    change ∃ p, IsRegularFixedForceSolution R T g
      (if h : ∃ u p, IsRegularFixedForceSolution R T g u p then h.choose else 0) p
    split_ifs with hEx
    · exact hEx.choose_spec
    · exact absurd hExShift hEx
  obtain ⟨pShift, AShift, hSolShift, hContShift⟩ := hShiftReg
  let H₀ := fun y : ℝ => b (R * y) / R
  let H := fun y : ℝ => g (R * y) / R
  have hH_eq (y : ℝ) : H y = H₀ (y + a / R) := by
    change b (R * y + a) / R = b (R * (y + a / R)) / R
    congr 2; field_simp [hRPos.ne']
  have hH₀_smooth : ContDiff ℝ 2 H₀ :=
    ((hbC.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).div_const R
  have hH_smooth : ContDiff ℝ 2 H := by
    rw [show H = fun y => H₀ (y + a / R) from funext hH_eq]
    exact hH₀_smooth.comp (contDiff_id.add contDiff_const)
  have hH_band (y : ℝ) : (9 / 10 : ℝ) ≤ H y ∧ H y ≤ 11 / 10 := by
    rw [hH_eq]; exact hH₀.1 _
  have hH_deriv (y : ℝ) : |deriv H y| ≤ 1 / 40 := by
    have hD : deriv H y = deriv H₀ (y + a / R) := by
      have : H = fun x => H₀ (x + a / R) := funext hH_eq
      rw [this]; simpa using deriv_comp_add_const H₀ (a / R) y
    rw [hD]; exact hH₀.2.1 _
  have hH_curv (y : ℝ) : |H y * deriv (deriv H) y| ≤ 1 / 40 := by
    have hD1 : deriv H = fun x => deriv H₀ (x + a / R) := funext fun x => by
      have : H = fun z => H₀ (z + a / R) := funext hH_eq
      rw [this]; simpa using deriv_comp_add_const H₀ (a / R) x
    have hD2 : deriv (deriv H) y = deriv (deriv H₀) (y + a / R) := by
      rw [hD1]; simpa using deriv_comp_add_const (deriv H₀) (a / R) y
    rw [hH_eq, hD2]; exact hH₀.2.2 _
  let Ma : ℝ := 2 * M + 2 * |a| + 1
  have hMa : 1 ≤ Ma := by dsimp only [Ma]; linarith [hM, abs_nonneg a]
  have hH_out (y : ℝ) (hy : y ∉ Icc (-Ma) Ma) : H y = 1 := by
    have hOut : R * y + a ∉ Icc (-M) M := by
      intro hm
      apply hy
      have hAbs : |y| ≤ Ma := by
        have h1 : |R * y| ≤ M + |a| := by
          have : |R * y + a| ≤ M := abs_le.mpr hm
          have hSub : |R * y| ≤ |R * y + a| + |a| := by
            simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (R * y + a) (-a)
          linarith
        rw [abs_mul, abs_of_pos hRPos] at h1
        have h2 : |y| ≤ (M + |a|) / R := (le_div_iff₀' hRPos).mpr h1
        have h3 : (M + |a|) / R ≤ 2 * (M + |a|) := by
          rw [div_le_iff₀ hRPos]
          nlinarith [(hbBand 0).1, hM, abs_nonneg a]
        dsimp only [Ma]; linarith
      exact abs_le.mp hAbs
    change b (R * y + a) / R = 1
    rw [hbOut _ hOut, div_self hRPos.ne']
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨uStar, AStar, pStar, _, hUniqStar, _⟩ :=
    hC3 Ma (T / R) H hMa hH_smooth hH_band hH_deriv hH_curv hH_out
  obtain ⟨hCap₁, hContShiftSub⟩ := capillarySolution_shift hbC.continuous hBPos hSol hCont a
  let m := sectionMean b uSharp a
  let uₐ := fun y : Cartesian => uSharp (y + EuclideanSpace.single (2 : Fin 3) a) - m • axialUnit
  have hRescale₁ := capillarySolution_rescale_by_R hRPos hgC hgPos hCap₁
  have hRescale₂ := capillarySolution_rescale_by_R hRPos hgC hgPos hSolShift.toIsCapillarySolution
  obtain ⟨hU1, _, _⟩ := hUniqStar _ _ _ hRescale₁
  obtain ⟨hU2, _, _⟩ := hUniqStar _ _ _ hRescale₂
  have hTubeG : IsOpen (graphTube g) := isOpen_graphTube_of_continuous hgC.continuous
  have hTubeH : IsOpen (graphTube H) := isOpen_graphTube_of_continuous hH_smooth.continuous
  have hQMPInv : Measure.QuasiMeasurePreserving (dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hRPos).ne')
      (volume.restrict (graphTube g)) (volume.restrict (graphTube H)) := by
    have h := dilation_quasiMeasurePreserving (0 : Cartesian) (inv_pos.mpr hRPos) hTubeH.measurableSet
    have hDomInv : normalizedDomain (0 : Cartesian) R⁻¹ (inv_pos.mpr hRPos).ne' (graphTube H) = graphTube g := by
      ext x
      rw [normalizedDomain, mem_preimage, dilation_apply, add_zero, mem_graphTube_iff, mem_graphTube_iff]
      have h01 : !₂[(R⁻¹ • x) 0, (R⁻¹ • x) 1] = R⁻¹ • !₂[x 0, x 1] := by
        ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
      have h2 : (R⁻¹ • x) 2 = R⁻¹ * x 2 := by simp [PiLp.smul_apply, smul_eq_mul]
      rw [h01, h2, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hRPos).le]
      change R⁻¹ * ‖!₂[x 0, x 1]‖ < g (R * (R⁻¹ * x 2)) / R ↔ ‖!₂[x 0, x 1]‖ < g (x 2)
      rw [mul_inv_cancel_left₀ hRPos.ne', div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hRPos)]
    rwa [hDomInv] at h
  have hAeEq : uShift =ᵐ[volume.restrict (graphTube g)] uₐ := by
    have hU12 : (fun y : Cartesian => uShift (R • y)) =ᵐ[volume.restrict (graphTube H)]
        fun y : Cartesian => uₐ (R • y) := hU2.trans hU1.symm
    filter_upwards [hQMPInv.ae hU12] with x hx
    have hx' : dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hRPos).ne' x = R⁻¹ • x :=
      (dilation_apply _ _ _ _).trans (add_zero _)
    rw [hx', smul_inv_smul₀ hRPos.ne'] at hx
    exact hx
  have hEqCl : EqOn uShift uₐ (closure (graphTube g)) :=
    eqOn_closure_of_ae_eq_open hTubeG hContShift hContShiftSub hAeEq
  have hAxisB : CartesianAxisymmetricOn (graphTube b) uSharp :=
    cartesianAxisymmetricOn_of_ae hbC.continuous hSol.axisymmetric hCont
  have hAxisShift : CartesianAxisymmetricOn (graphTube g) uShift :=
    cartesianAxisymmetricOn_of_ae hgC.continuous hSolShift.axisymmetric hContShift
  have hAxisG : CartesianAxisymmetricOn (graphTube g) uₐ :=
    cartesianAxisymmetricOn_of_ae hgC.continuous hCap₁.axisymmetric hContShiftSub
  intro z
  change reducedGraphVelocity g uShift z = reducedGraphVelocity b uSharp (z + a)
  unfold reducedGraphVelocity
  have hzMem : meridianPoint (g z) z ∈ closure (graphTube g) :=
    meridianPoint_mem_closure_graphTube hgPos (hgPos z).le le_rfl
  have hWallEq : uShift (meridianPoint (g z) z) = uₐ (meridianPoint (g z) z) := hEqCl hzMem
  have hMeanEq : sectionMean g uShift z = sectionMean g uₐ z := by
    unfold sectionMean
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hyG : sectionPoint y z ∈ closure (graphTube g) := by
      refine subset_closure ?_
      change ‖!₂[y 0, y 1]‖ < g z
      have hEq : !₂[y 0, y 1] = y := by ext i; fin_cases i <;> rfl
      rw [hEq]
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    dsimp only
    rw [hEqCl hyG]
  have hDerivG : deriv g z = deriv b (z + a) := by simpa using deriv_comp_add_const b a z
  have hMeanShift : sectionMean g uₐ z = sectionMean b uSharp (z + a) - m := by
    rw [← sectionAxialMean_eq_sectionMean hgPos hAxisG z,
      ← sectionAxialMean_eq_sectionMean hBPos hAxisB (z + a), sectionAxialMean, sectionAxialMean,
      AppC.Prop01RadialTrace.radialMean, AppC.Prop01RadialTrace.radialMean]
    have hB : g z = b (z + a) := rfl
    rw [hB]
    have hMap (r : ℝ) : r * uₐ (meridianPoint r z) 2 =
        r * uSharp (meridianPoint r (z + a)) 2 - m * r := by
      have hPt : meridianPoint r z + EuclideanSpace.single (2 : Fin 3) a =
          meridianPoint r (z + a) := by
        ext i; fin_cases i <;> simp [meridianPoint, PiLp.add_apply]
      simp only [uₐ, hPt, axialUnit, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_true, mul_one]
      ring
    have hInt1 : IntervalIntegrable (fun r => r * uSharp (meridianPoint r (z + a)) 2) volume 0 (b (z + a)) := by
      have hContMer : ContinuousOn (fun r => r * uSharp (meridianPoint r (z + a)) 2) (Icc 0 (b (z + a))) := by
        have hMaps : MapsTo (fun r => meridianPoint r (z + a)) (Icc 0 (b (z + a))) (closure (graphTube b)) :=
          fun r hr => meridianPoint_mem_closure_graphTube hBPos hr.1 hr.2
        have hMer : Continuous (fun r => meridianPoint r (z + a)) := by
          have hEq : (fun r => meridianPoint r (z + a)) = fun r =>
              r • EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) (z + a) := by
            funext r; ext i; fin_cases i <;> simp [meridianPoint]
          rw [hEq]; exact (continuous_id.smul continuous_const).add continuous_const
        exact continuous_id.continuousOn.mul ((EuclideanSpace.proj 2).continuous.continuousOn.comp
          (hCont.comp hMer.continuousOn hMaps) (mapsTo_univ _ _))
      exact (hContMer.mono (by rw [uIcc_of_le (hBPos _).le])).intervalIntegrable
    have hInt2 : IntervalIntegrable (fun r => m * r) volume 0 (b (z + a)) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    simp_rw [hMap]
    rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const_mul,
      integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    field_simp [(hBPos _).ne']
  have hPtG : meridianPoint (g z) z + EuclideanSpace.single (2 : Fin 3) a =
      meridianPoint (b (z + a)) (z + a) := by
    ext i; fin_cases i <;> simp [meridianPoint, g, PiLp.add_apply]
  rw [sectionAxialMean_eq_sectionMean hgPos hAxisShift z,
    hWallEq, hMeanEq, hDerivG, hMeanShift,
    ← sectionAxialMean_eq_sectionMean hBPos hAxisB (z + a)]
  simp only [uₐ, hPtG, axialUnit, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide, ite_false, mul_zero, sub_zero,
    ite_true, mul_one]
  ring

/-! ### Part 2: Higher spatial regularity via B.1 at order `10` -/

private theorem contDiff_polarCapillaryTraction1D_order {k : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((k + 3 : ℕ) : WithTop ℕ∞) h) (hPos : ∀ z, 0 < h z) :
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (polarCapillaryTraction1D h) := by
  have hh₁ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h :=
    hh.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 3))
  have hDeriv : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (deriv h) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      contDiffAt_deriv (n := k + 2)
        ((hh.contDiffAt (x := z)).of_le (by exact_mod_cast (by omega : k + 2 + 1 ≤ k + 3)))
  have hDeriv₁ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv h) :=
    hDeriv.of_le (by exact_mod_cast Nat.le_succ (k + 1))
  have hDeriv₂ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv (deriv h)) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      contDiffAt_deriv (n := k + 1)
        ((hDeriv.contDiffAt (x := z)).of_le (by exact_mod_cast (by omega : k + 1 + 1 ≤ k + 2)))
  have hNF : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (normalFactor h) :=
    (contDiff_const.add (hDeriv₁.pow 2)).sqrt (fun z => by positivity)
  have hCurv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (graphCurvature h) := by
    unfold graphCurvature
    exact (contDiff_const.div (hh₁.mul hNF) fun z =>
      (mul_pos (hPos z) (normalFactor_pos h z)).ne').sub
      (hDeriv₂.div (hNF.pow 3) fun z => pow_ne_zero 3 (normalFactor_pos h z).ne')
  have hC0 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z => -graphCurvature h z / normalFactor h z) :=
    hCurv.neg.div hNF fun z => (normalFactor_pos h z).ne'
  have hC2 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z => graphCurvature h z * deriv h z / normalFactor h z) :=
    (hCurv.mul hDeriv₁).div hNF fun z => (normalFactor_pos h z).ne'
  have hPi : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z : ℝ =>
      ![-graphCurvature h z / normalFactor h z, 0,
        graphCurvature h z * deriv h z / normalFactor h z]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hC0
    · exact contDiff_const
    · exact hC2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hPi

private theorem holderData_polarTraction_capillary_order (k : ℕ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((k + 3 : ℕ) : WithTop ℕ∞) h)
    (hPos : ∀ z, 0 < h z) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ Bg : ℝ, HolderData lateralParameters (polarTraction h (capillaryWallTraction h)) k ν Bg := by
  let g₁ := polarCapillaryTraction1D h
  have hg₁ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g₁ :=
    contDiff_polarCapillaryTraction1D_order hh hPos
  have hEq : polarTraction h (capillaryWallTraction h) = fun w : Transverse => g₁ (w 1) :=
    funext (polarTraction_capillaryWallTraction fun z => (hPos z).ne')
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp₁Norm : ‖p₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [p₁, Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hOpen : IsOpen lateralParameters :=
    isOpen_lt p₁.continuous.abs continuous_const
  have hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (g₁ ∘ p₁) := hg₁.comp p₁.contDiff
  let J : ClosedPatchJets lateralParameters (polarTraction h (capillaryWallTraction h)) k :=
    { isOpen := hOpen
      contDiffOn := by
        rw [hEq]
        exact (hg.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j w => iteratedFDeriv ℝ j (g₁ ∘ p₁) w
      agree := fun j hj w hw => by
        have hEqOn : EqOn (polarTraction h (capillaryWallTraction h)) (g₁ ∘ p₁) lateralParameters :=
          fun u _ => congrFun hEq u
        change iteratedFDeriv ℝ j (g₁ ∘ p₁) w =
          iteratedFDerivWithin ℝ j (polarTraction h (capillaryWallTraction h)) lateralParameters w
        rw [iteratedFDerivWithin_congr hEqOn hw, iteratedFDerivWithin_of_isOpen j hOpen hw]
      continuous := fun j hj =>
        (ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k)) hg).continuousOn }
  have hClosSub : closure lateralParameters ⊆ {w : Transverse | w 1 ∈ Icc (-1 : ℝ) 1} := by
    have hClosed : IsClosed {w : Transverse | w 1 ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage p₁.continuous
    refine hClosed.closure_subset_iff.mpr fun w hw => abs_le.mp (le_of_lt hw)
  have hBd (j : ℕ) (hj : j ≤ k + 1) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedFDeriv ℝ j g₁ t‖ ≤ M := by
    have hCont : Continuous (fun t => ‖iteratedFDeriv ℝ j g₁ t‖) :=
      (ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hj) hg₁).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hCont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
    exact (norm_norm (iteratedFDeriv ℝ j g₁ t)).symm.trans_le ((hM t ht).trans (le_max_left M 0))
  choose M hM₀ hM using fun j : Fin (k + 2) => hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ k + 1 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ k + 1
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ k + 1) (w : Transverse) (hw : w ∈ closure lateralParameters) :
      ‖iteratedFDeriv ℝ j (g₁ ∘ p₁) w‖ ≤ M' j := by
    rw [p₁.iteratedFDeriv_comp_right hg₁ w (by exact_mod_cast hj)]
    have hNorm : ‖(iteratedFDeriv ℝ j g₁ (p₁ w)).compContinuousLinearMap (fun _ => p₁)‖ ≤
        ‖iteratedFDeriv ℝ j g₁ (p₁ w)‖ * ∏ _i : Fin j, ‖p₁‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    have hProd : (∏ _i : Fin j, ‖p₁‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hp₁Norm
    have hBound1 : ‖iteratedFDeriv ℝ j g₁ (p₁ w)‖ ≤ M' j := by
      simp only [M', hj, ↓reduceDIte]
      exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ (w 1) (hClosSub hw)
    calc
      _ ≤ ‖iteratedFDeriv ℝ j g₁ (p₁ w)‖ * 1 :=
        hNorm.trans (mul_le_mul_of_nonneg_left hProd (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ j g₁ (p₁ w)‖ := mul_one _
      _ ≤ M' j := hBound1
  let H : ℝ := max (M' (k + 1)) (2 * M' k)
  have hH₀ : 0 ≤ H := le_max_of_le_left (hM'₀ (k + 1))
  have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k (g₁ ∘ p₁)) :=
    ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) hg
  have hSlope (w : Transverse) (hw : w ∈ closure lateralParameters) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k (g₁ ∘ p₁)) w‖ ≤ M' (k + 1) := by
    have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k (g₁ ∘ p₁)) w‖ =
        ‖iteratedFDeriv ℝ (k + 1) (g₁ ∘ p₁) w‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Transverse) Cartesian).symm.norm_map
        (fderiv ℝ (iteratedFDeriv ℝ k (g₁ ∘ p₁)) w)).symm
    rw [hNorm]
    exact hM' (k + 1) le_rfl w hw
  have hInc (w : Transverse) (hw : w ∈ closure lateralParameters)
      (w' : Transverse) (hw' : w' ∈ closure lateralParameters) (_ : w ≠ w') :
      ‖J.jet k w - J.jet k w'‖ ≤ H * dist w w' ^ ν := by
    change ‖iteratedFDeriv ℝ k (g₁ ∘ p₁) w - iteratedFDeriv ℝ k (g₁ ∘ p₁) w'‖ ≤ H * dist w w' ^ ν
    by_cases hd : dist w w' ≤ 1
    · have hClosConv : Convex ℝ (closure lateralParameters) := by
        have hConvexOpen : Convex ℝ lateralParameters := by
          intro x hx y hy a b ha hb hab
          change |(a • x + b • y) 1| < 1
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          calc
            |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
            _ = a * |x 1| + b * |y 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ < a * 1 + b * 1 := by
              by_cases ha0 : a = 0
              · subst ha0
                have hb1 : b = 1 := by linarith
                subst hb1
                have hy' : |y 1| < 1 := hy
                linarith
              · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                have h1 : a * |x 1| < a * 1 := mul_lt_mul_of_pos_left hx haPos
                have h2 : b * |y 1| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
                linarith
            _ = 1 := by linarith
        exact hConvexOpen.closure
      have hmv := hClosConv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hDiffK z) hSlope hw' hw
      have hpow : dist w w' ≤ dist w w' ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := w) (y := w')) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg le_rfl _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      exact hmv.trans (mul_le_mul (le_max_left _ _) hpow (norm_nonneg _) hH₀)
    · have h1 : 1 ≤ dist w w' ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have h2 := (norm_sub_le _ _).trans (add_le_add (hM' k (Nat.le_succ k) w hw)
        (hM' k (Nat.le_succ k) w' hw'))
      calc
        _ ≤ 2 * M' k := by linarith
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist w w' ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  have hBound : J.HolderBound ν M' H :=
    ⟨fun j _ => hM'₀ j, hH₀, fun j hj w hw => hM' j (Nat.le_succ_of_le hj) w hw, hInc⟩
  let Bg : ℝ := (∑ j ∈ Finset.range (k + 1), M' j) + H
  exact ⟨Bg, J, M', H, hBound, le_rfl⟩

private theorem pressure_axisymmetric_of_fixedForce
    {M T : ℝ} (hM : 1 ≤ M) {b : ℝ → ℝ} (hbC : ContDiff ℝ 2 b)
    (hbBand : ∀ z, 1 / 2 ≤ b z ∧ b z ≤ 2) (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hH₀ : let H₀ := fun y : ℝ => b (b 0 * y) / b 0
      (∀ y, (9 / 10 : ℝ) ≤ H₀ y ∧ H₀ y ≤ 11 / 10) ∧
      (∀ y, |deriv H₀ y| ≤ 1 / 40) ∧
      (∀ y, |H₀ y * deriv (deriv H₀) y| ≤ 1 / 40))
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b u A p) (θ : Real.Angle) :
    (fun x => p (rotation θ x)) =ᵐ[volume.restrict (graphTube b)] p := by
  let R := b 0
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (hbBand 0).1
  have hBPos : ∀ z, 0 < b z := fun z => lt_of_lt_of_le (by norm_num) (hbBand z).1
  let H₀ := fun y : ℝ => b (R * y) / R
  have hH₀C : ContDiff ℝ 2 H₀ := (hbC.comp (contDiff_const.mul contDiff_id)).div_const R
  have hMR : 1 ≤ 2 * M + 1 := by linarith
  have hH₀Out (y : ℝ) (hy : y ∉ Icc (-(2 * M + 1)) (2 * M + 1)) : H₀ y = 1 := by
    have hOut : R * y ∉ Icc (-M) M := by
      intro hm; apply hy
      have h1 : |R * y| ≤ M := abs_le.mpr hm
      rw [abs_mul, abs_of_pos hR0] at h1
      have h2 : |y| ≤ M / R := (le_div_iff₀' hR0).mpr h1
      have h3 : M / R ≤ 2 * M := by rw [div_le_iff₀ hR0]; nlinarith [(hbBand 0).1, hM]
      exact abs_le.mp (by linarith)
    change b (R * y) / R = 1
    rw [hbOut _ hOut, div_self hR0.ne']
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨u₀, A₀, p₀, hSol₀, hUnique₀, _⟩ :=
    hC3 (2 * M + 1) (T / R) H₀ hMR hH₀C hH₀.1 hH₀.2.1 hH₀.2.2 hH₀Out
  have hCap₁ := capillarySolution_rescale_by_R hR0 hbC hBPos hSol.toIsCapillarySolution
  obtain ⟨_, _, hPEq⟩ := hUnique₀ _ _ _ hCap₁
  have hP₀Rot : (fun y => p₀ (rotation θ y)) =ᵐ[volume.restrict (graphTube H₀)] p₀ :=
    capillary_pressure_axisymmetric hH₀C hSol₀ hUnique₀ θ
  have hMP_rot : MeasurePreserving (rotation θ) (volume.restrict (graphTube H₀))
      (volume.restrict (graphTube H₀)) := by
    have hRotTube : rotation θ ⁻¹' graphTube H₀ = graphTube H₀ := by
      ext y
      rw [mem_preimage, mem_graphTube_iff, mem_graphTube_iff]
      have hNorm : ‖!₂[(rotation θ y) 0, (rotation θ y) 1]‖ = ‖!₂[y 0, y 1]‖ := by
        have hSq : ‖!₂[(rotation θ y) 0, (rotation θ y) 1]‖ ^ 2 = ‖!₂[y 0, y 1]‖ ^ 2 := by
          simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, rotation_apply, PiLp.toLp_apply]
          have hc := Real.Angle.cos_sq_add_sin_sq θ
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
      rw [hNorm, rotation_axial]
    have hMP := (rotation_measurePreserving θ).restrict_preimage
      (isOpen_graphTube_of_continuous hH₀C.continuous).measurableSet
    rw [hRotTube] at hMP
    exact hMP
  -- Pull `p₁` axisymmetry back to `graphTube b` via `dilation 0 R⁻¹`:
  have hP₁Rot : (fun y => R * p (R • rotation θ y)) =ᵐ[volume.restrict (graphTube H₀)]
      fun y => R * p (R • y) := by
    have hComp : (fun y => p₀ (rotation θ y)) =ᵐ[volume.restrict (graphTube H₀)]
        fun y => R * p (R • rotation θ y) := hMP_rot.quasiMeasurePreserving.ae hPEq.symm
    exact hComp.symm.trans (hP₀Rot.trans hPEq.symm)
  have hTubeB : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC.continuous
  have hTubeH : IsOpen (graphTube H₀) := isOpen_graphTube_of_continuous hH₀C.continuous
  have hQMPInv : Measure.QuasiMeasurePreserving (dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR0).ne')
      (volume.restrict (graphTube b)) (volume.restrict (graphTube H₀)) := by
    have h := dilation_quasiMeasurePreserving (0 : Cartesian) (inv_pos.mpr hR0) hTubeH.measurableSet
    have hDomInv : normalizedDomain (0 : Cartesian) R⁻¹ (inv_pos.mpr hR0).ne' (graphTube H₀) = graphTube b := by
      ext x
      rw [normalizedDomain, mem_preimage, dilation_apply, add_zero, mem_graphTube_iff, mem_graphTube_iff]
      have h01 : !₂[(R⁻¹ • x) 0, (R⁻¹ • x) 1] = R⁻¹ • !₂[x 0, x 1] := by
        ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
      have h2 : (R⁻¹ • x) 2 = R⁻¹ * x 2 := by simp [PiLp.smul_apply, smul_eq_mul]
      rw [h01, h2, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR0).le]
      change R⁻¹ * ‖!₂[x 0, x 1]‖ < b (R * (R⁻¹ * x 2)) / R ↔ ‖!₂[x 0, x 1]‖ < b (x 2)
      rw [mul_inv_cancel_left₀ hR0.ne', div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hR0)]
    rwa [hDomInv] at h
  filter_upwards [hQMPInv.ae hP₁Rot] with x hx
  have hx' : dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR0).ne' x = R⁻¹ • x :=
    (dilation_apply _ _ _ _).trans (add_zero _)
  rw [hx'] at hx
  have hComm : R • rotation θ (R⁻¹ • x) = rotation θ x := by
    ext i; fin_cases i <;> simp [rotation_apply, PiLp.smul_apply, smul_eq_mul]
    all_goals field_simp [hR0.ne']
  rw [hComm, smul_inv_smul₀ hR0.ne'] at hx
  exact mul_left_cancel₀ hR0.ne' hx

private theorem hasDerivAt_sectionAxialMean_fixedForce {b : ℝ → ℝ}
    (hbC : ContDiff ℝ 2 b) (hbPos : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian}
    (huCont : ContDiffOn ℝ 1 u (graphTube b))
    (huContCl : ContinuousOn u (closure (graphTube b)))
    (hAxis : CartesianAxisymmetricOn (graphTube b) u)
    (hDiv : ∀ x ∈ graphTube b, divergenceOf (fderiv ℝ u x) = 0)
    (y : ℝ) :
    HasDerivAt (sectionAxialMean b u) (-(2 * reducedGraphVelocity b u y / b y)) y := by
  have hbCont : Continuous b := hbC.continuous
  let merCoords : ℝ × ℝ → Cartesian := fun p => meridianPoint p.2 p.1
  have hMerC : ContDiff ℝ 1 merCoords := by
    have heq : merCoords = fun p : ℝ × ℝ =>
        p.2 • EuclideanSpace.single (0 : Fin 3) 1 + p.1 • EuclideanSpace.single (2 : Fin 3) 1 := by
      funext p; ext i; fin_cases i <;> simp [merCoords, meridianPoint]
    rw [heq]
    exact (contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbCont
  let U := merCoords ⁻¹' graphTube b
  have hUOpen : IsOpen U := hTubeOpen.preimage hMerC.continuous
  have hInto {z r : ℝ} (hr0 : 0 ≤ r) (hrb : r < b z) : (z, r) ∈ U := by
    change ‖!₂[r, (0 : ℝ)]‖ < b z
    have hNorm : ‖!₂[r, (0 : ℝ)]‖ = r := by
      have hSq : ‖!₂[r, (0 : ℝ)]‖ ^ 2 = r ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
    rwa [hNorm]
  let axial : ℝ × ℝ → ℝ := fun p => u (meridianPoint p.2 p.1) 2
  let radial : ℝ × ℝ → ℝ := fun p => u (meridianPoint p.2 p.1) 0
  have hRadCont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => u (meridianPoint p.2 p.1) i)
      (radialStrip b) := fun i => by
    have hMaps : MapsTo merCoords (radialStrip b) (closure (graphTube b)) := fun p hp =>
      meridianPoint_mem_closure_graphTube hbPos hp.1 hp.2
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.continuousOn.comp
      (huContCl.comp hMerC.continuous.continuousOn hMaps) (mapsTo_univ _ _)
  have hInteriorLocal (z : ℝ) {b' slope' : ℝ → ℝ}
      (hb' : ∀ x, HasDerivAt b' (slope' x) x) (hs' : Continuous slope')
      {q : ℝ × ℝ → ℝ} (hq : ContDiffOn ℝ 1 q U)
      (hb0 : 0 ≤ b' z) (hSub : ({z} : Set ℝ) ×ˢ Icc 0 (b' z) ⊆ U) :
      HasDerivAt (fun x => ∫ r in 0..b' x, r * q (x, r))
        ((∫ r in 0..b' z, r * fderiv ℝ q (z, r) (1, 0)) + b' z * slope' z * q (z, b' z)) z := by
    let K := ({z} : Set ℝ) ×ˢ Icc 0 (b' z)
    have hK : IsClosed K := isClosed_singleton.prod isClosed_Icc
    have hDisjoint : Disjoint Uᶜ K := disjoint_left.2 fun p hp hk => hp (hSub hk)
    obtain ⟨χ, hZero, hOne, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      (𝓘(ℝ, ℝ × ℝ)) hUOpen.isClosed_compl hK hDisjoint (n := 1)
    let qExt (p : ℝ × ℝ) := χ p * q p
    have hχ : ContDiff ℝ 1 (fun p => χ p) := χ.contMDiff.contDiff
    have hExt : ContDiff ℝ 1 qExt := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p ∈ U
      · exact hχ.contDiffAt.mul (hq.contDiffAt (hUOpen.mem_nhds hp))
      have hZero' : ∀ᶠ y in 𝓝 p, χ y = 0 :=
        hZero.filter_mono (nhds_le_nhdsSet (show p ∈ Uᶜ from hp))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hZero'.mono fun y hy => by simp [qExt, hy])
    have hd (p : ℝ × ℝ) : HasFDerivAt qExt (fderiv ℝ qExt p) p :=
      (hExt.differentiable (by simp) p).hasFDerivAt
    have hdd : Continuous (fderiv ℝ qExt) := hExt.continuous_fderiv (by simp)
    have hFormula := DropFormation.Manuscript.S02.Prop01Slab.hasDerivAt_sectionIntegral
      z hb' hs' hd hdd
    obtain ⟨N, ⟨hN, hKN⟩, hχN⟩ := (hasBasis_nhdsSet K).mem_iff.mp hOne
    have hEqAt (p : ℝ × ℝ) (hp : p ∈ K) : qExt =ᶠ[𝓝 p] q :=
      mem_of_superset (hN.mem_nhds (hKN hp)) fun y hy => by
        have hχy : χ y = 1 := hχN hy
        simp [qExt, hχy]
    have hIntegral :
        (∫ r in 0..b' z, r * fderiv ℝ qExt (z, r) (1, 0)) =
          ∫ r in 0..b' z, r * fderiv ℝ q (z, r) (1, 0) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hb0] at hr
      change r * fderiv ℝ qExt (z, r) (1, 0) = r * fderiv ℝ q (z, r) (1, 0)
      rw [(hEqAt (z, r) ⟨rfl, hr⟩).fderiv_eq]
    have hWall : qExt (z, b' z) = q (z, b' z) :=
      (hEqAt (z, b' z) ⟨rfl, hb0, le_rfl⟩).self_of_nhds
    rw [hIntegral, hWall] at hFormula
    let scale (p : ℝ × ℝ) := (p.1, b' p.1 * p.2)
    have hScale : Continuous scale :=
      continuous_fst.prodMk ((continuous_iff_continuousAt.mpr fun x => (hb' x).continuousAt).comp
        continuous_fst |>.mul continuous_snd)
    have hBox : ({z} : Set ℝ) ×ˢ Icc 0 1 ⊆ scale ⁻¹' N := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      change x = z at hx; subst x
      exact hKN ⟨rfl, mul_nonneg hb0 ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hb0⟩
    obtain ⟨A, B, hA, _, hzA, hB, hAB⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hN.preimage hScale) hBox
    refine hFormula.congr_of_eventuallyEq
      (mem_of_superset (hA.mem_nhds (hzA (mem_singleton z))) fun x hx => ?_)
    have hEq (t : ℝ) (ht : t ∈ Icc 0 1) : q (x, b' x * t) = qExt (x, b' x * t) := by
      have hOne' : χ (x, b' x * t) = 1 :=
        hχN (show scale (x, t) ∈ N from hAB (show (x, t) ∈ A ×ˢ B from ⟨hx, hB ht⟩))
      simp [qExt, hOne']
    have hRescale (f : ℝ → ℝ) :
        (∫ r in 0..b' x, r * f r) = b' x * ∫ t in 0..1, (b' x * t) * f (b' x * t) := by
      symm
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) (b' x)
    change (∫ r in 0..b' x, r * q (x, r)) = ∫ r in 0..b' x, r * qExt (x, r)
    rw [hRescale (fun r => q (x, r)), hRescale (fun r => qExt (x, r))]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    change (b' x * t) * q (x, b' x * t) = (b' x * t) * qExt (x, b' x * t)
    rw [hEq t ht]
  have hSub (z : ℝ) : ∀ c ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => ∫ r in (0 : ℝ)..c * b x, r * axial (x, r))
        (-(c * b z * radial (z, c * b z)) + c * b z * (c * deriv b z) * axial (z, c * b z)) z := by
    intro c hc
    let b_c (x : ℝ) := c * b x
    let slope_c (x : ℝ) := c * deriv b x
    have hbc0 : 0 ≤ b_c z := mul_nonneg hc.1.le (hbPos z).le
    have hbcLt : b_c z < b z := by
      simpa only [b_c, one_mul] using mul_lt_mul_of_pos_right hc.2 (hbPos z)
    have hDer (x : ℝ) : HasDerivAt b_c (slope_c x) x :=
      ((hbC.differentiable (by norm_num) x).hasDerivAt).const_mul c
    have hSCont : Continuous slope_c :=
      continuous_const.mul (hbC.continuous_deriv (by norm_num))
    have hqC : ContDiffOn ℝ 1 axial U :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp_contDiffOn
        (huCont.comp hMerC.contDiffOn (mapsTo_preimage _ _))
    have hSubK : ({z} : Set ℝ) ×ˢ Icc 0 (b_c z) ⊆ U := by
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      change x = z at hx; subst x
      exact hInto hr.1 (hr.2.trans_lt hbcLt)
    have hSec := hInteriorLocal z hDer hSCont hqC hbc0 hSubK
    let R_fn (r : ℝ) := r * u (meridianPoint r z) 0
    have hRCont : ContinuousOn R_fn (Icc 0 (b_c z)) := by
      have hC : Continuous (fun r : ℝ => meridianPoint r z) :=
        hMerC.continuous.comp (continuous_const.prodMk continuous_id)
      have hV : ContinuousOn (fun r : ℝ => u (meridianPoint r z)) (Icc 0 (b_c z)) :=
        huCont.continuousOn.comp hC.continuousOn fun r hr => hInto hr.1 (hr.2.trans_lt hbcLt)
      exact continuous_id.continuousOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hV)
    have hContF : ContinuousOn (fderiv ℝ axial) U :=
      hqC.continuousOn_fderiv_of_isOpen hUOpen (by simp)
    have hIntF : IntervalIntegrable (fun r => r * fderiv ℝ axial (z, r) (1, 0)) volume 0 (b_c z) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hbc0]
      exact continuous_id.continuousOn.mul
        ((hContF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun r hr => hInto hr.1 (hr.2.trans_lt hbcLt))).clm_apply continuousOn_const)
    have hRadDeriv (r : ℝ) (hr : r ∈ Ioo 0 (b_c z)) :
        HasDerivAt R_fn (-(r * fderiv ℝ axial (z, r) (1, 0))) r := by
      have hUmem : (z, r) ∈ U := hInto hr.1.le (hr.2.trans hbcLt)
      have hMerMem : meridianPoint r z ∈ graphTube b := hUmem
      have hDq : HasFDerivAt axial (fderiv ℝ axial (z, r)) (z, r) :=
        ((hqC.contDiffAt (hUOpen.mem_nhds hUmem)).differentiableAt (by simp)).hasFDerivAt
      have hInput : HasDerivAt (fun x : ℝ => (x, r)) (1, 0) z :=
        (hasDerivAt_id z).prodMk (hasDerivAt_const z r)
      have hAxEq : deriv (fun x => u (meridianPoint r x) 2) z = fderiv ℝ axial (z, r) (1, 0) := by
        change deriv (axial ∘ fun x : ℝ => (x, r)) z = _
        exact (hDq.comp_hasDerivAt z hInput).deriv
      have hDu : HasFDerivAt u (fderiv ℝ u (meridianPoint r z)) (meridianPoint r z) :=
        ((huCont.contDiffAt (hTubeOpen.mem_nhds hMerMem)).differentiableAt (by simp)).hasFDerivAt
      have hDivRad := hasDerivAt_mul_meridianRadialCartesian hAxis hMerMem hDu
      have hDivAx := hasDerivAt_meridianAxialCartesian hDu
      rw [hDiv _ hMerMem, mul_zero, zero_sub] at hDivRad
      rw [← hDivAx.deriv, hAxEq] at hDivRad
      exact hDivRad
    have hBnd : (∫ r in 0..b_c z, -(r * fderiv ℝ axial (z, r) (1, 0))) = R_fn (b_c z) := by
      simpa only [R_fn, zero_mul, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc0 hRCont hRadDeriv hIntF.neg
    rw [intervalIntegral.integral_neg] at hBnd
    rw [neg_eq_iff_eq_neg.mp hBnd] at hSec
    exact hSec
  have hShrunk := hasDerivAt_sectionIntegral_of_shrunk hbCont (hbC.continuous_deriv (by norm_num))
    hbPos (hRadCont 2) (hRadCont 0) (fun c hc z => hSub z c hc) y
  have hFlux : HasDerivAt (radialFlux b u)
      (-(b y * (u (meridianPoint (b y) y) 0 - deriv b y * u (meridianPoint (b y) y) 2))) y := by
    change HasDerivAt (fun x => ∫ r in (0 : ℝ)..b x, r * axial (x, r)) _ y
    refine hShrunk.congr_deriv ?_
    change -(b y * u (meridianPoint (b y) y) 0) + b y * deriv b y * u (meridianPoint (b y) y) 2 =
      -(b y * (u (meridianPoint (b y) y) 0 - deriv b y * u (meridianPoint (b y) y) 2))
    ring
  exact hasDerivAt_sectionAxialMean_of_radialFlux (hbPos y)
    (hbC.differentiable (by norm_num) y) hFlux

private theorem capillaryWallPairing_scaleTranslate {R₀ z₀ : ℝ} (hR₀ : 0 < R₀) {b : ℝ → ℝ}
    (hbC : ContDiff ℝ 2 b) {v : Cartesian → Cartesian} :
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    let Φ := dilation (EuclideanSpace.single (2 : Fin 3) z₀) R₀ hR₀.ne'
    let ψ : Cartesian → Cartesian := fun x => v (Φ.symm x)
    capillaryWallPairing b ψ = R₀ * capillaryWallPairing h_loc v := by
  intro h_loc Φ ψ
  have hh1 (t : ℝ) : deriv h_loc t = deriv b (z₀ + R₀ * t) := by
    have ha : HasDerivAt (fun s : ℝ => z₀ + R₀ * s) R₀ t := by
      simpa using ((hasDerivAt_id t).const_mul R₀).const_add z₀
    have hd : HasDerivAt (fun s => b (z₀ + R₀ * s) / R₀) (deriv b (z₀ + R₀ * t) * R₀ / R₀) t :=
      ((hbC.differentiable (by norm_num) (z₀ + R₀ * t)).hasDerivAt.comp t ha).div_const R₀
    rw [hd.deriv, mul_div_cancel_right₀ _ hR₀.ne']
  have hh2 (t : ℝ) : deriv (deriv h_loc) t = R₀ * deriv (deriv b) (z₀ + R₀ * t) := by
    rw [show deriv h_loc = fun s => deriv b (z₀ + R₀ * s) from funext hh1]
    have ha : HasDerivAt (fun s : ℝ => z₀ + R₀ * s) R₀ t := by
      simpa using ((hasDerivAt_id t).const_mul R₀).const_add z₀
    have hD1 : DifferentiableAt ℝ (deriv b) (z₀ + R₀ * t) := by
      rw [← iteratedDeriv_one]
      exact hbC.differentiable_iteratedDeriv 1 (by norm_num) (z₀ + R₀ * t)
    have hd : HasDerivAt (fun s => deriv b (z₀ + R₀ * s)) (deriv (deriv b) (z₀ + R₀ * t) * R₀) t := by
      simpa only [Function.comp_def] using hD1.hasDerivAt.comp t ha
    rw [hd.deriv, mul_comm]
  have hNF (t : ℝ) : normalFactor b (z₀ + R₀ * t) = normalFactor h_loc t := by
    simp only [normalFactor, hh1]
  have hB_eq (t : ℝ) : b (z₀ + R₀ * t) = R₀ * h_loc t := by
    dsimp only [h_loc]; rw [mul_div_cancel₀ _ hR₀.ne']
  have hCurv (t : ℝ) : graphCurvature b (z₀ + R₀ * t) = R₀⁻¹ * graphCurvature h_loc t := by
    simp only [graphCurvature, hB_eq t, hh2 t, hNF t]; field_simp [hR₀.ne']
  have hNorm (θ t : ℝ) : wallNormal b θ (z₀ + R₀ * t) = wallNormal h_loc θ t := by
    simp only [wallNormal, hh1, hNF]
  have hPsi (θ t : ℝ) : ψ (wallParam b θ (z₀ + R₀ * t)) = v (wallParam h_loc θ t) := by
    have hPt : Φ.symm (wallParam b θ (z₀ + R₀ * t)) = wallParam h_loc θ t := by
      ext i; fin_cases i <;>
        simp [Φ, dilation_symm_apply, wallParam, hB_eq t, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
      all_goals field_simp [hR₀.ne']
    exact congrArg v hPt
  let F : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature b z * inner ℝ (wallNormal b θ z) (ψ (wallParam b θ z)) * (b z * normalFactor b z)
  let G : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature h_loc t * inner ℝ (wallNormal h_loc θ t) (v (wallParam h_loc θ t)) *
      (h_loc t * normalFactor h_loc t)
  have hFG (t : ℝ) : F (z₀ + R₀ * t) = G t := by
    dsimp only [F, G]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [hCurv t, hNorm θ t, hPsi θ t, hNF t, hB_eq t]
    field_simp [hR₀.ne']
  change (∫ z, F z) = R₀ * ∫ t, G t
  have hShift : (∫ z, F z) = ∫ x, F (x + z₀) := (integral_add_right_eq_self F z₀).symm
  have hScale : (∫ x, F (x + z₀)) = R₀ * ∫ t, F (R₀ * t + z₀) := by
    have hc := Measure.integral_comp_mul_left (fun x => F (x + z₀)) R₀
    rw [abs_inv, abs_of_pos hR₀, smul_eq_mul] at hc
    calc
      (∫ x, F (x + z₀)) = R₀ * (R₀⁻¹ * ∫ x, F (x + z₀)) := by field_simp [hR₀.ne']
      _ = R₀ * ∫ t, F (R₀ * t + z₀) := by rw [← hc]
  rw [hShift, hScale]
  refine congrArg (R₀ * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  simpa only [add_comm z₀] using hFG t

private theorem lateralPairing_eq_neg_capillaryWallPairing_loc {h : ℝ → ℝ}
    (hhPos : ∀ z, 0 < h z) {v : Cartesian → Cartesian} (hvEnd : EndSupportedTest v) :
    lateralPairing h 1 v (fun θ z => capillaryWallTraction h (wallPoint h θ z)) =
      -capillaryWallPairing h v := by
  unfold lateralPairing capillaryWallPairing
  have hAngle (z : ℝ) :
      lateralAreaDensity h z * ∫ θ : Real.Angle,
          ⟪v (wallPoint h θ z), capillaryWallTraction h (wallPoint h θ z)⟫_ℝ ∂angleHaar =
        -∫ θ in (0 : ℝ)..2 * Real.pi,
          graphCurvature h z * ⟪wallNormal h θ z, v (wallParam h θ z)⟫_ℝ *
            (h z * normalFactor h z) := by
    let g : AddCircle (2 * Real.pi) → ℝ := fun θ =>
      ⟪v (wallPoint h θ z), capillaryWallTraction h (wallPoint h θ z)⟫_ℝ
    have h1 : (∫ θ : AddCircle (2 * Real.pi), g θ ∂AddCircle.haarAddCircle) =
        (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), g (θ : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.integral_haarAddCircle, AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g]
    have hAngleEq : (∫ θ : Real.Angle,
          ⟪v (wallPoint h θ z), capillaryWallTraction h (wallPoint h θ z)⟫_ℝ ∂angleHaar) =
        ∫ θ : AddCircle (2 * Real.pi), g θ ∂AddCircle.haarAddCircle := rfl
    rw [hAngleEq, h1, smul_eq_mul, zero_add]
    have hArea : lateralAreaDensity h z = (2 * Real.pi) * (h z * normalFactor h z) := by
      simp only [lateralAreaDensity, normalFactor]; ring
    rw [hArea, mul_assoc (2 * Real.pi), mul_left_comm (h z * normalFactor h z) (2 * Real.pi)⁻¹,
      ← mul_assoc (2 * Real.pi), mul_inv_cancel₀ (by positivity), one_mul,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul (h z * normalFactor h z)]
    apply intervalIntegral.integral_congr
    intro θ _
    have hWP : wallPoint h (θ : Real.Angle) z = wallParam h θ z := by
      rw [wallPoint, meridianPoint, wallParam, rotation_apply]
      ext i; fin_cases i <;>
        simp [Real.Angle.cos_coe, Real.Angle.sin_coe] <;>
        first | rfl | ring
    have hTr : capillaryWallTraction h (wallParam h θ z) = -graphCurvature h z • wallNormal h θ z := by
      ext i; fin_cases i <;>
        simp [capillaryWallTraction, wallParam, wallNormal, PiLp.smul_apply, smul_eq_mul]
      all_goals (field_simp [(hhPos z).ne', (normalFactor_pos h z).ne']; try ring)
    change h z * normalFactor h z * ⟪v (wallPoint h (θ : Real.Angle) z),
      capillaryWallTraction h (wallPoint h (θ : Real.Angle) z)⟫_ℝ = _
    rw [hWP, hTr, inner_smul_right, real_inner_comm]
    ring
  simp_rw [hAngle]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_neg]
  intro z hz
  obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
  have hzJ : z ∉ J := fun hm => hz (hJSub hm)
  have hZeroInt : (∫ θ in (0 : ℝ)..2 * Real.pi,
      graphCurvature h z * ⟪wallNormal h θ z, v (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z)) = 0 := by
    have hEq0 : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        graphCurvature h z * ⟪wallNormal h θ z, v (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) = (0 : ℝ) := fun θ _ => by
      have hzWall : (wallParam h θ z) 2 ∉ J := by simpa [wallParam] using hzJ
      rw [(hJv (wallParam h θ z) hzWall).1, inner_zero_right, mul_zero, zero_mul]
    exact (intervalIntegral.integral_congr hEq0).trans (by simp)
  rw [hZeroInt, neg_zero]

private theorem divergenceOf_fderiv_eq_zero_of_weak {U : Set Cartesian} (hU : IsOpen U)
    [IsFiniteMeasure (volume.restrict U)]
    {W₀ : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hWC : ContDiffOn ℝ 1 W₀ U) (hWeak : WeakDerivative volume U W₀ G)
    (hGLp : MemLp G 2 (volume.restrict U))
    (hDivG : ∀ᵐ y ∂volume.restrict U, divergenceOf (G y) = 0) :
    ∀ y ∈ U, divergenceOf (fderiv ℝ W₀ y) = 0 := by
  intro y hyU
  let d : Cartesian → ℝ := fun x => divergenceOf (fderiv ℝ W₀ x)
  by_contra hNe
  have hContF : ContinuousOn (fderiv ℝ W₀) U := hWC.continuousOn_fderiv_of_isOpen hU (by simp)
  have hContD : ContinuousOn d U :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
        (hContF.clm_apply continuousOn_const)
  have hContAtD : ContinuousAt d y := hContD.continuousAt (hU.mem_nhds hyU)
  have hEvNhd : ∀ᶠ x in 𝓝 y, x ∈ U ∧ |d x - d y| < |d y| / 2 :=
    Filter.inter_mem (hU.mem_nhds hyU)
      (hContAtD.eventually (Metric.ball_mem_nhds (d y) (half_pos (abs_pos.mpr hNe))))
  obtain ⟨r, hr, hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hEvNhd
  have hBallU : Metric.closedBall y r ⊆ U := fun _ hx => (hBall hx).1
  let χ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχC1 : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff (n := ⊤)
  have hχTSupp : tsupport (χ : Cartesian → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact hBallU
  let s : ℝ := if 0 < d y then 1 else -1
  have hPos : ∀ x ∈ Metric.closedBall y r, |d y| / 2 ≤ s * d x := by
    intro x hx
    have hDiff : |d x - d y| < |d y| / 2 := (hBall hx).2
    rcases lt_or_gt_of_ne hNe with hNeg | hPos'
    · have hs : s = -1 := by
        dsimp only [s]; split_ifs with h'; exact absurd h' (not_lt_of_gt hNeg); rfl
      have hAbs : |d y| = -d y := abs_of_neg hNeg
      have hUb : d x - d y < -d y / 2 := (abs_lt.mp hDiff).2.trans_eq (by rw [hAbs])
      rw [hs, hAbs]; linarith
    · have hs : s = 1 := by
        dsimp only [s]; split_ifs with h'; rfl; exact absurd hPos' h'
      have hAbs : |d y| = d y := abs_of_pos hPos'
      have hLb : -(d y / 2) < d x - d y := by linarith [(abs_lt.mp hDiff).1, hAbs]
      rw [hs, hAbs]; linarith
  have hCoord (i : Fin 3) :
      ∫ x in U, χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i) =
        ∫ x in U, χ x * (G x (EuclideanSpace.single i 1) i) := by
    let e := EuclideanSpace.single i (1 : ℝ)
    have hWeak1 := weakDerivative_of_contDiffOn hU hWC e χ hχC1 χ.hasCompactSupport hχTSupp
    have hWeak2 := hWeak e χ hχC1 χ.hasCompactSupport hχTSupp
    have hEqV : ∫ x in U, χ x • fderiv ℝ W₀ x e = ∫ x in U, χ x • G x e := by
      have hNeg := hWeak1.symm.trans hWeak2
      exact neg_injective hNeg
    have hInt1 : Integrable (fun x => χ x • fderiv ℝ W₀ x e) (volume.restrict U) := by
      have hContAll : Continuous (fun x => χ x • fderiv ℝ W₀ x e) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hxU : x ∈ U
        · exact (χ.continuous.continuousAt).smul
            ((hContF.clm_apply continuousOn_const).continuousAt (hU.mem_nhds hxU))
        · have hxNot : x ∉ tsupport (χ : Cartesian → ℝ) := by
            rw [χ.tsupport_eq]
            exact fun hm => hxU (hBallU hm)
          have hZero : (fun z => χ z • fderiv ℝ W₀ z e) =ᶠ[𝓝 x] 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hxNot).mono fun z hz => by simp [hz]
          exact continuousAt_const.congr hZero.symm
      have hComp : HasCompactSupport (fun x => χ x • fderiv ℝ W₀ x e) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) fun x hx => by
          have hxχ : x ∈ Function.support (χ : Cartesian → ℝ) := fun hz => hx (by simp [hz])
          rw [χ.support_eq] at hxχ
          exact Metric.ball_subset_closedBall hxχ
      exact (hContAll.integrable_of_hasCompactSupport hComp).integrableOn
    have hInt2 : Integrable (fun x => χ x • G x e) (volume.restrict U) := by
      have hGe : Integrable (fun x => G x e) (volume.restrict U) :=
        (ContinuousLinearMap.apply ℝ Cartesian e).integrable_comp (hGLp.integrable one_le_two)
      refine hGe.norm.mono' (χ.continuous.aestronglyMeasurable.smul hGe.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have hProj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) hEqV
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integral_comp_comm hInt1,
      ← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integral_comp_comm hInt2] at hProj
    simp only [map_smul, smul_eq_mul] at hProj
    change ∫ x in U, χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i) =
      ∫ x in U, χ x * (G x (EuclideanSpace.single i 1) i) at hProj
    exact hProj
  have hIntProd1 (i : Fin 3) : Integrable (fun x => χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i))
      (volume.restrict U) := by
    have hContAll : Continuous (fun x => χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · exact (χ.continuous.continuousAt).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
            (hContF.clm_apply continuousOn_const)).continuousAt (hU.mem_nhds hxU))
      · have hxNot : x ∉ tsupport (χ : Cartesian → ℝ) := by
          rw [χ.tsupport_eq]
          exact fun hm => hxU (hBallU hm)
        have hZero : (fun z => χ z * (fderiv ℝ W₀ z (EuclideanSpace.single i 1) i)) =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hxNot).mono fun z hz => by simp [hz]
        exact continuousAt_const.congr hZero.symm
    have hComp : HasCompactSupport (fun x => χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) fun x hx => by
        have hxχ : x ∈ Function.support (χ : Cartesian → ℝ) := fun hz => hx (by simp [hz])
        rw [χ.support_eq] at hxχ
        exact Metric.ball_subset_closedBall hxχ
    exact (hContAll.integrable_of_hasCompactSupport hComp).integrableOn
  have hIntProd2 (i : Fin 3) : Integrable (fun x => χ x * (G x (EuclideanSpace.single i 1) i))
      (volume.restrict U) := by
    have hGe : Integrable (fun x => G x (EuclideanSpace.single i 1) i) (volume.restrict U) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integrable_comp
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).integrable_comp
          (hGLp.integrable one_le_two))
    refine hGe.norm.mono' (χ.continuous.aestronglyMeasurable.mul hGe.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  have hSumInt : ∫ x in U, χ x * d x = ∫ x in U, χ x * divergenceOf (G x) := by
    have hS1 : ∫ x in U, χ x * d x =
        ∑ i : Fin 3, ∫ x in U, χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i) := by
      rw [← integral_finsetSum Finset.univ fun i _ => hIntProd1 i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [d, divergenceOf, Finset.mul_sum]
    have hS2 : ∫ x in U, χ x * divergenceOf (G x) =
        ∑ i : Fin 3, ∫ x in U, χ x * (G x (EuclideanSpace.single i 1) i) := by
      rw [← integral_finsetSum Finset.univ fun i _ => hIntProd2 i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [divergenceOf, Finset.mul_sum]
    rw [hS1, hS2]
    exact Finset.sum_congr rfl fun i _ => hCoord i
  have hRHSZero : ∫ x in U, χ x * divergenceOf (G x) = 0 := by
    have hAeZero : (fun x => χ x * divergenceOf (G x)) =ᵐ[volume.restrict U] 0 := by
      filter_upwards [hDivG] with x hx
      simp [hx]
    change ∫ x in U, χ x * divergenceOf (G x) = 0
    rw [integral_congr_ae hAeZero]
    exact integral_zero _ _
  have hIntSignZero : ∫ x in U, χ x * (s * d x) = 0 := by
    have hEq : (fun x => χ x * (s * d x)) = fun x => s * (χ x * d x) := by
      funext x; ring
    rw [hEq, integral_const_mul, hSumInt, hRHSZero, mul_zero]
  have hIntSign : Integrable (fun x => χ x * (s * d x)) (volume.restrict U) := by
    have hEq : (fun x => χ x * (s * d x)) = ∑ i : Fin 3,
        fun x => s * (χ x * (fderiv ℝ W₀ x (EuclideanSpace.single i 1) i)) := by
      funext x; simp only [d, divergenceOf, Finset.sum_apply, Finset.mul_sum, mul_left_comm s]
    rw [hEq]
    exact integrable_finsetSum Finset.univ fun i _ => (hIntProd1 i).const_mul s
  have hBallSubU : Metric.ball y (r / 2) ⊆ U := fun _ hx =>
    hBallU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
  have hLower : (|d y| / 2) * volume.real (Metric.ball y (r / 2)) ≤ ∫ x in U, χ x * (s * d x) := by
    have hOnBall : ∫ x in Metric.ball y (r / 2), χ x * (s * d x) ≤ ∫ x in U, χ x * (s * d x) :=
      setIntegral_mono_set hIntSign (Eventually.of_forall fun x => by
        by_cases hxB : x ∈ Metric.closedBall y r
        · exact mul_nonneg χ.nonneg (le_trans (by positivity) (hPos x hxB))
        · have hxOut : χ x = 0 := χ.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hxB; exact hxB.le)
          simp [hxOut]) hBallSubU.eventuallyLE
    have hConstLe : ∫ x in Metric.ball y (r / 2), (|d y| / 2 : ℝ) ≤
        ∫ x in Metric.ball y (r / 2), χ x * (s * d x) := by
      refine setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
        (IntegrableOn.mono_set hIntSign hBallSubU) measurableSet_ball fun x hx => ?_
      have hxIn : x ∈ Metric.closedBall y (χ.rIn) := by
        simpa only [χ, Metric.mem_closedBall] using (Metric.mem_ball.mp hx).le
      have hxC : x ∈ Metric.closedBall y r :=
        Metric.closedBall_subset_closedBall (by change r / 2 ≤ r; linarith) hxIn
      rw [χ.one_of_mem_closedBall hxIn, one_mul]
      exact hPos x hxC
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hConstLe
    exact hConstLe.trans hOnBall
  have hVolPos : 0 < volume.real (Metric.ball y (r / 2)) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self (half_pos hr)⟩).ne'
      (Metric.isBounded_ball.measure_lt_top.ne)
  have hStrictPos : 0 < (|d y| / 2) * volume.real (Metric.ball y (r / 2)) :=
    mul_pos (half_pos (abs_pos.mpr hNe)) hVolPos
  linarith

private theorem sectionPoint_mem_closure_unitSlab_of_le {h : ℝ → ℝ}
    (hhPos : ∀ z, 0 < h z) {t : ℝ} (ht : |t| < 1 / 2) {w : Transverse} (hw : ‖w‖ ≤ h t) :
    sectionPoint w t ∈ closure (unitSlab h (1 / 2)) := by
  let s : ℕ → ℝ := fun n => (n : ℝ) / ((n : ℝ) + 1)
  have hsLim : Tendsto s atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hMem (n : ℕ) : sectionPoint (s n • w) t ∈ unitSlab h (1 / 2) := by
    have h2 : (sectionPoint (s n • w) t) 2 = t := by simp [sectionPoint]
    have hTr : transversePart (sectionPoint (s n • w) t) = s n • w := by
      ext i; fin_cases i <;> simp [transversePart, sectionPoint]
    have hs0 : 0 ≤ s n := by positivity
    have hs1 : s n < 1 := (div_lt_one (by positivity)).2 (by linarith)
    change |(sectionPoint (s n • w) t) 2| < 1 / 2 ∧ ‖transversePart (sectionPoint (s n • w) t)‖ < h _
    rw [h2, hTr, norm_smul, Real.norm_of_nonneg hs0]
    refine ⟨ht, ?_⟩
    calc
      s n * ‖w‖ ≤ s n * h t := mul_le_mul_of_nonneg_left hw hs0
      _ < 1 * h t := mul_lt_mul_of_pos_right hs1 (hhPos t)
      _ = h t := one_mul _
  have hTend : Tendsto (fun n : ℕ => sectionPoint (s n • w) t) atTop (𝓝 (sectionPoint w t)) := by
    have hPt : Tendsto (fun n : ℕ => s n • w) atTop (𝓝 w) := by
      simpa only [one_smul] using hsLim.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w))
    have hSec : Continuous (fun y : Transverse => sectionPoint y t) := by
      have hSecEq : (fun y : Transverse => sectionPoint y t) =
          fun y => y 0 • EuclideanSpace.single (0 : Fin 3) 1 +
            y 1 • EuclideanSpace.single (1 : Fin 3) 1 +
            EuclideanSpace.single (2 : Fin 3) t := by
        funext y; ext i; fin_cases i <;> simp [sectionPoint]
      rw [hSecEq]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).smul continuous_const).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).smul continuous_const) |>.add continuous_const
    exact (hSec.tendsto w).comp hPt
  exact mem_closure_of_tendsto hTend (Eventually.of_forall hMem)

private theorem iteratedDeriv_smul_const_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → ℝ} {v : F} {t : ℝ} (hf : ContDiff ℝ n f) :
    iteratedDeriv n (fun s => f s • v) t = iteratedDeriv n f t • v := by
  induction n generalizing f t with
  | zero => simp
  | succ n ih =>
    have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
    have hD : deriv (fun s => f s • v) = fun s => deriv f s • v := by
      funext s; exact ((hf1 s).hasDerivAt.smul_const v).deriv
    have hDf : ContDiff ℝ n (deriv f) :=
      contDiff_iff_contDiffAt.mpr fun s =>
        contDiffAt_deriv (n := n) ((hf.contDiffAt (x := s)).of_le (by exact_mod_cast le_rfl))
    rw [iteratedDeriv_succ', hD, ih hDf, iteratedDeriv_succ']

/-- **Higher spatial regularity for `fixedForceVelocity` on a smooth localized graph `b`**
via B.1 at order `s = 10` on each local patch. -/
theorem fixedForceVelocity_higher_regularity
    (hB1 : AppB.Lemma01Statement.statement)
    {M T : ℝ} (hM : 1 ≤ M) {b : ℝ → ℝ} (hbC : ContDiff ℝ 12 b)
    (hbBand : ∀ z, (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2)
    (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hH₀ : let H₀ := fun y : ℝ => b (b 0 * y) / b 0
      (∀ y, (9 / 10 : ℝ) ≤ H₀ y ∧ H₀ y ≤ 11 / 10) ∧
      (∀ y, |deriv H₀ y| ≤ 1 / 40) ∧
      (∀ y, |H₀ y * deriv (deriv H₀) y| ≤ 1 / 40))
    (hbSlope : ∀ z, |deriv b z| ≤ 1 / 40)
    {ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {pSharp : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b (fixedForceVelocity (b 0) T b) ASharp pSharp)
    (hCont : ContinuousOn (fixedForceVelocity (b 0) T b) (closure (graphTube b))) :
    let uSharp := fixedForceVelocity (b 0) T b
    ContDiff ℝ 9 (reducedGraphVelocity b uSharp) ∧
    (∀ e, ContDiff ℝ 9 (correctedGraphVelocity b uSharp e)) ∧
    (∀ e, ContDiff ℝ 9 (frameIntegrand b uSharp e)) ∧
    (∀ e, ContDiff ℝ 9 (framePrimitive b uSharp e)) ∧
    sectionAxialMean b uSharp 0 = 0 ∧
    (∀ y, HasDerivAt (sectionAxialMean b uSharp)
      (-(2 * reducedGraphVelocity b uSharp y / b y)) y) := by
  let uSharp := fixedForceVelocity (b 0) T b
  have hBPos : ∀ z, 0 < b z := fun z => lt_of_lt_of_le (by norm_num) (hbBand z).1
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC.continuous
  have hAxis : CartesianAxisymmetricOn (graphTube b) uSharp :=
    cartesianAxisymmetricOn_of_ae hbC.continuous hSol.axisymmetric hCont
  have hPatch (z₀ : ℝ) :
      let R₀ := b z₀
      let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
      let Φ := dilation (EuclideanSpace.single (2 : Fin 3) z₀) R₀ (hBPos z₀).ne'
      ContDiffOn ℝ 1 (fun y => uSharp (Φ y)) (unitSlab h_loc (1 / 2)) ∧
      (∀ y ∈ unitSlab h_loc (1 / 2), divergenceOf (fderiv ℝ (fun y => uSharp (Φ y)) y) = 0) ∧
      ContDiffAt ℝ 9 (fun z => uSharp (meridianPoint (b z) z)) z₀ ∧
      ContDiffAt ℝ 9 (sectionAxialMean b uSharp) z₀ := by
    let R₀ := b z₀
    have hR₀ : 0 < R₀ := hBPos z₀
    let c := EuclideanSpace.single (2 : Fin 3) z₀
    let Φ := dilation c R₀ hR₀.ne'
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    have hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀ := fun _ => rfl
    have hhC12 : ContDiff ℝ 12 h_loc :=
      (hbC.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
    have hhPos : ∀ t, 0 < h_loc t := fun t => div_pos (hBPos _) hR₀
    have hhBand : ∀ t ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h_loc t ∧ h_loc t ≤ 11 / 10 := by
      intro t ht
      have hAbs : |h_loc t - 1| ≤ 1 / 40 := by
        have hEq : h_loc t - 1 = (b (z₀ + R₀ * t) - R₀) / R₀ := by
          change b (z₀ + R₀ * t) / R₀ - 1 = (b (z₀ + R₀ * t) - R₀) / R₀
          field_simp [hR₀.ne']
        have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w _ => (hbC.differentiable (by decide) w))
          (fun w _ => by simpa only [Real.norm_eq_abs] using hbSlope w)
          convex_univ (mem_univ z₀) (mem_univ (z₀ + R₀ * t))
        rw [Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hR₀] at hMVT
        rw [hEq, abs_div, abs_of_pos hR₀, div_le_iff₀ hR₀]
        have ht1 : |t| ≤ 1 := (abs_lt.mpr ht).le
        calc
          |b (z₀ + R₀ * t) - R₀| ≤ (1 / 40) * (R₀ * |t|) := hMVT
          _ ≤ (1 / 40) * (R₀ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hR₀.le) (by norm_num)
          _ = (1 / 40) * R₀ := by ring
      have hA := abs_le.mp hAbs
      exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
    obtain ⟨Jh, K_h, _, hJhBud⟩ := exists_holderBudget_Ioo_of_contDiff (k := 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (hhC12.of_le (by norm_num))
    obtain ⟨_, _, hEllipticH⟩ := hB1 10 (1 / 2) K_h (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨Bg, hBg⟩ := holderData_polarTraction_capillary_order 9
      (by simpa using hhC12) hhPos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let W : Cartesian → Cartesian := fun y => uSharp (Φ y)
    let G : Cartesian → Cartesian →L[ℝ] Cartesian := fun y => R₀ • ASharp (Φ y)
    let q : Cartesian → ℝ := fun y => R₀ * pSharp (Φ y)
    have hΦ : ∀ y, Φ y = R₀ • y + c := fun y => by rw [dilation_apply, add_comm]
    have hU₁Open : IsOpen (unitSlab h_loc 1) := isOpen_unitSlab fun _ _ => hhC12.continuous.continuousAt
    have hU₀Open : IsOpen (unitSlab h_loc (1 / 2)) :=
      isOpen_unitSlab fun _ _ => hhC12.continuous.continuousAt
    have hDomTube : normalizedDomain c R₀ hR₀.ne' (graphTube b) = graphTube h_loc := by
      ext y
      rw [normalizedDomain, mem_preimage, hΦ y, mem_graphTube_iff, mem_graphTube_iff]
      have hz : (R₀ • y + c) 2 = z₀ + R₀ * y 2 := by
        simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
      have hT : ‖!₂[(R₀ • y + c) 0, (R₀ • y + c) 1]‖ = R₀ * ‖!₂[y 0, y 1]‖ := by
        have hV : !₂[(R₀ • y + c) 0, (R₀ • y + c) 1] = R₀ • (!₂[y 0, y 1] : Transverse) := by
          ext i; fin_cases i <;> simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hV, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀]
      rw [hz, hT, hh (y 2), lt_div_iff₀ hR₀, mul_comm]
    have hUnitSubTube : unitSlab h_loc 1 ⊆ graphTube h_loc := fun _ hy => hy.2
    have hUnitSubSlab : unitSlab h_loc 1 ⊆ rampSlab h_loc (Icc (-1) 1) := fun y hy =>
      ⟨⟨(abs_lt.mp hy.1).1.le, (abs_lt.mp hy.1).2.le⟩, hy.2⟩
    have hRestUnit : volume.restrict (unitSlab h_loc 1) ≤ volume.restrict (graphTube h_loc) :=
      Measure.restrict_mono hUnitSubTube le_rfl
    have hRestSlab : volume.restrict (unitSlab h_loc 1) ≤ volume.restrict (rampSlab h_loc (Icc (-1) 1)) :=
      Measure.restrict_mono hUnitSubSlab le_rfl
    let Ω_phys := rampSlab b (Icc (z₀ + R₀ * (-1)) (z₀ + R₀ * 1))
    have hMeasΩ : MeasurableSet Ω_phys :=
      measurableSet_rampSlab hbC.continuous.measurable measurableSet_Icc
    have hDomSlab : normalizedDomain c R₀ hR₀.ne' Ω_phys = rampSlab h_loc (Icc (-1) 1) := by
      ext y
      rw [normalizedDomain, mem_preimage, hΦ y]
      have hz : (R₀ • y + c) 2 = z₀ + R₀ * y 2 := by
        simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
      have h01 : !₂[(R₀ • y + c) 0, (R₀ • y + c) 1] = R₀ • !₂[y 0, y 1] := by
        ext i; fin_cases i <;> simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ((R₀ • y + c) 2 ∈ Icc (z₀ + R₀ * (-1)) (z₀ + R₀ * 1) ∧
          ‖!₂[(R₀ • y + c) 0, (R₀ • y + c) 1]‖ < b ((R₀ • y + c) 2)) ↔
        (y 2 ∈ Icc (-1) 1 ∧ ‖!₂[y 0, y 1]‖ < h_loc (y 2))
      rw [hz, h01, norm_smul, Real.norm_of_nonneg hR₀.le, hh (y 2), lt_div_iff₀ hR₀, mul_comm _ R₀]
      have hAx : z₀ + R₀ * y 2 ∈ Icc (z₀ + R₀ * (-1)) (z₀ + R₀ * 1) ↔ y 2 ∈ Icc (-1) 1 :=
        ⟨fun h => ⟨le_of_mul_le_mul_left (by linarith [h.1]) hR₀,
          le_of_mul_le_mul_left (by linarith [h.2]) hR₀⟩,
         fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
      rw [hAx]
    obtain ⟨huL, hAL⟩ := hSol.locallyH1 (z₀ + R₀ * (-1)) (z₀ + R₀ * 1)
    have hGMem : MemLp G 2 (volume.restrict (unitSlab h_loc 1)) := by
      have hm := (memLp_comp_dilation c hR₀ hMeasΩ hAL).const_smul R₀
      rw [hDomSlab] at hm
      exact hm.mono_measure hRestSlab
    have hFin : volume (unitSlab h_loc 1) < (⊤ : ℝ≥0∞) := by
      have hSub : unitSlab h_loc 1 ⊆ Metric.closedBall 0 5 := fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : h_loc (y 2) ≤ 4 :=
          (div_le_div_of_nonneg_right (hbBand _).2 hR₀.le).trans (by
            rw [div_le_iff₀ hR₀]; linarith [(hbBand z₀).1])
        have hY01 : ‖!₂[y 0, y 1]‖ ≤ 4 := hy.2.le.trans h1
        have hY2 : |y 2| ≤ 1 := hy.1.le
        have hSq : ‖y‖ ^ 2 ≤ 5 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hTr : y 0 ^ 2 + y 1 ^ 2 = ‖!₂[y 0, y 1]‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
          have h16 : ‖!₂[y 0, y 1]‖ ^ 2 ≤ 4 ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hY01
          have h1' : y 2 ^ 2 ≤ 1 := by rw [← sq_abs (y 2)]; nlinarith [hY2, abs_nonneg (y 2)]
          linarith [hTr, h16, h1']
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hSq
      exact (measure_mono hSub).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict (unitSlab h_loc 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
    have hQMP := dilation_quasiMeasurePreserving c hR₀ hTubeOpen.measurableSet
    rw [hDomTube] at hQMP
    have hWeakG : WeakDerivative volume (unitSlab h_loc 1) W G := by
      have hWD := weakDerivative_dilation c hR₀ hTubeOpen.measurableSet hSol.weakGradient
      rw [hDomTube] at hWD
      exact weakDerivative_mono hUnitSubTube hU₁Open.measurableSet
        (isOpen_graphTube_of_continuous hhC12.continuous).measurableSet hWD
    have hDivZero : ∀ᵐ y ∂volume.restrict (unitSlab h_loc 1), divergenceOf (G y) = 0 := by
      filter_upwards [(hQMP.ae hSol.divergenceFree).filter_mono (ae_mono hRestUnit)] with y hy
      change divergenceOf (R₀ • ASharp (Φ y)) = 0
      have hDivSmul : divergenceOf (R₀ • ASharp (Φ y)) = R₀ * divergenceOf (ASharp (Φ y)) := by
        simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hDivSmul, hy, mul_zero]
    have hWeakSlab : SlabWeakSolution h_loc W G q 0 0 0 (capillaryWallTraction h_loc) := by
      have hWMem : MemLp W 2 (volume.restrict (unitSlab h_loc 1)) := by
        have hm := memLp_comp_dilation c hR₀ hMeasΩ huL
        rw [hDomSlab] at hm
        exact hm.mono_measure hRestSlab
      have hPMem : MemLp q 2 (volume.restrict (unitSlab h_loc 1)) := by
        have hPr0 := (memLp_comp_dilation c hR₀ hTubeOpen.measurableSet hSol.pressureL2).const_mul R₀
        rw [hDomTube] at hPr0
        have hPr := hPr0.mono_measure hRestUnit
        have hSum := hPr.add (memLp_const (R₀ * stretchingPressure (b 0) (backgroundStrain (b 0) T)))
        refine hSum.ae_eq (Eventually.of_forall fun y => ?_)
        simp only [Pi.add_apply, Function.comp_def, q]; ring
      have hRotComm (θ : ℝ) (y : Cartesian) : rotateCartesian θ (Φ y) = Φ (rotateCartesian θ y) := by
        ext i; fin_cases i <;> simp [Φ, hΦ, c, rotateCartesian, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hSymm : SlabSymmetric h_loc 1 W :=
        ⟨fun θ => by
          filter_upwards [(hQMP.ae (hSol.axisymmetric θ)).filter_mono (ae_mono hRestUnit)] with y hy
          change uSharp (Φ (rotateCartesian θ y)) = rotateCartesian θ (uSharp (Φ y))
          rw [← hRotComm]; exact hy,
         by
          filter_upwards [(hQMP.ae hSol.swirlFree).filter_mono (ae_mono hRestUnit)] with y hy
          have h0 : (Φ y) 0 = R₀ * y 0 := by simp [hΦ, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h1 : (Φ y) 1 = R₀ * y 1 := by simp [hΦ, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hy' : -((Φ y) 1) * (uSharp (Φ y)) 0 + (Φ y) 0 * (uSharp (Φ y)) 1 = 0 := hy
          rw [h0, h1] at hy'
          have hEq : -y 1 * W y 0 + y 0 * W y 1 =
              R₀⁻¹ * (-(R₀ * y 1) * uSharp (Φ y) 0 + (R₀ * y 0) * uSharp (Φ y) 1) := by
            field_simp [hR₀.ne']; simp [W]
          rw [hEq, hy', mul_zero]⟩
      have hPAxis : ∀ θ : Real.Angle, (fun y => q (rotation θ y)) =ᵐ[volume.restrict (unitSlab h_loc 1)] q := by
        intro θ
        have hRotAngle (y : Cartesian) : rotation θ (Φ y) = Φ (rotation θ y) := by
          ext i; fin_cases i <;> simp [Φ, hΦ, c, rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        have hP := pressure_axisymmetric_of_fixedForce hM (hbC.of_le (by norm_num)) hbBand hbOut hH₀ hSol θ
        filter_upwards [(hQMP.ae hP).filter_mono (ae_mono hRestUnit)] with y hy
        dsimp only [q]
        rw [← hRotAngle]; exact congrArg (R₀ * ·) hy
      refine ⟨hWMem, hGMem, hPMem, hWeakG, hSymm, hPAxis, hDivZero, fun v hvC hvEnd _ _ => ?_⟩
      have hvTube : IsTubeTest v := ⟨hvC, by
        obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
        exact ⟨1, fun x hx => (hJv x fun hm => absurd (abs_lt.mpr (hJSub hm)) (not_lt.mpr hx)).1⟩⟩
      let ψ : Cartesian → Cartesian := fun x => v (Φ.symm x)
      have hψTube : IsTubeTest ψ := ⟨hvC.comp (contDiff_dilation_symm c R₀ hR₀.ne'), by
        obtain ⟨N₀, hN₀⟩ := hvTube.2
        refine ⟨R₀ * N₀ + |z₀|, fun x hx => hN₀ (Φ.symm x) ?_⟩
        have hx2 : (Φ.symm x) 2 = R₀⁻¹ * (x 2 - z₀) := by
          have hSin2 : c 2 = z₀ := by simp [c]
          simp only [Φ, dilation_symm_apply, PiLp.smul_apply, PiLp.sub_apply, hSin2, smul_eq_mul]
        rw [hx2, abs_mul, abs_inv, abs_of_pos hR₀]
        have hTri : |x 2| - |z₀| ≤ |x 2 - z₀| := by
          have := abs_add_le (x 2 - z₀) z₀
          rw [sub_add_cancel] at this; linarith
        exact (le_inv_mul_iff₀ hR₀).mpr (by linarith)⟩
      have hWeakψ := hSol.weakTraction ψ hψTube
      have hUnitEq : ∫ y in unitSlab h_loc 1, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y) =
          ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y) := by
        have hTubeLocOpen : IsOpen (graphTube h_loc) := isOpen_graphTube_of_continuous hhC12.continuous
        rw [← integral_indicator hU₁Open.measurableSet, ← integral_indicator hTubeLocOpen.measurableSet]
        congr 1; funext y
        by_cases hyU : y ∈ unitSlab h_loc 1
        · simp [hyU, hUnitSubTube hyU]
        · by_cases hyG : y ∈ graphTube h_loc
          · obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
            have hyJ : y 2 ∉ J := fun hm => hyU ⟨abs_lt.mpr (hJSub hm), hyG⟩
            simp [hyU, hyG, frobeniusPairing, (hJv y hyJ).2]
          · simp [hyU, hyG]
      have hFDerivPsi (y : Cartesian) : fderiv ℝ ψ (Φ y) = R₀⁻¹ • fderiv ℝ v y := by
        have hInv : HasFDerivAt Φ.symm (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian) (Φ y) := by
          have hEq : (Φ.symm : Cartesian → Cartesian) = fun x => R₀⁻¹ • (x - c) :=
            funext fun x => dilation_symm_apply c R₀ hR₀.ne' x
          rw [hEq]
          exact ((hasFDerivAt_id (Φ y)).sub_const c).const_smul R₀⁻¹
        have hvDiff : HasFDerivAt v (fderiv ℝ v y) (Φ.symm (Φ y)) := by
          rw [Φ.symm_apply_apply]
          exact (hvC.differentiable (by norm_num) y).hasFDerivAt
        have hComp : HasFDerivAt ψ ((fderiv ℝ v y).comp (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) (Φ y) :=
          hvDiff.comp (Φ y) hInv
        rw [hComp.fderiv]
        ext w i
        simp
      have hDilInt : ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y) =
          R₀⁻¹ * ∫ x in graphTube b, frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x) := by
        have hTubeLocOpen : IsOpen (graphTube h_loc) := isOpen_graphTube_of_continuous hhC12.continuous
        have hInd : ∫ y in graphTube h_loc,
              frobeniusPairing (stress 1 (pSharp (Φ y)) (ASharp (Φ y))) (fderiv ℝ ψ (Φ y)) =
            ∫ y : Cartesian, (graphTube b).indicator
              (fun x => frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (fderiv ℝ ψ x)) (Φ y) := by
          rw [← integral_indicator hTubeLocOpen.measurableSet]
          congr 1; funext y
          by_cases hy : y ∈ graphTube h_loc
          · have hyB : Φ y ∈ graphTube b := by rw [← hDomTube] at hy; exact hy
            simp [hy, hyB]
          · have hyB : Φ y ∉ graphTube b := fun hm => hy (by rw [← hDomTube]; exact hm)
            simp [hy, hyB]
        have hCompDil := integral_comp_dilation c hR₀
          (fun x => (graphTube b).indicator
            (fun z => frobeniusPairing (stress 1 (pSharp z) (ASharp z)) (fderiv ℝ ψ z)) x)
        rw [← hInd, integral_indicator hTubeOpen.measurableSet, smul_eq_mul] at hCompDil
        have hScalePair (y : Cartesian) :
            frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y) =
              R₀ ^ 2 * frobeniusPairing (stress 1 (pSharp (Φ y)) (ASharp (Φ y))) (fderiv ℝ ψ (Φ y)) := by
          have hStr : stress 1 (q y) (G y) = R₀ • stress 1 (pSharp (Φ y)) (ASharp (Φ y)) :=
            stress_radiusDilation R₀ (pSharp (Φ y)) (ASharp (Φ y))
          have hDf : fderiv ℝ v y = R₀ • fderiv ℝ ψ (Φ y) := by
            rw [hFDerivPsi y, smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
          rw [hStr, hDf, frobeniusPairing_smul_left, frobeniusPairing_smul_right]
          ring
        simp_rw [hScalePair]
        rw [integral_const_mul, hCompDil]
        field_simp [hR₀.ne']
      simp only [add_zero, Pi.zero_apply, inner_zero_left, integral_zero, zero_add]
      rw [hUnitEq, hDilInt, hWeakψ, capillaryWallPairing_scaleTranslate hR₀ (hbC.of_le (by norm_num)),
        lateralPairing_eq_neg_capillaryWallPairing_loc hhPos hvEnd]
      field_simp [hR₀.ne']
      rfl
    obtain ⟨Wr, _, _, _, hWrAe, _, ⟨J_W, M_W, H_W, hJB, _⟩, _, _⟩ :=
      hEllipticH h_loc Jh hhBand hJhBud W G q 0 0 0 (capillaryWallTraction h_loc) 0 0 0 Bg hWeakSlab
        (forceBound_zero hU₁Open (1 / 2) 9) (holderData_zero hU₁Open 9 (1 / 2))
        (holderData_zero hU₁Open 9 (1 / 2)) hBg
    have hU₀Sub₁ : unitSlab h_loc (1 / 2) ⊆ unitSlab h_loc 1 := fun _ hy =>
      ⟨lt_trans hy.1 (by norm_num), hy.2⟩
    have hMapsCl : MapsTo Φ (closure (unitSlab h_loc (1 / 2))) (closure (graphTube b)) := by
      have hSubIm : Φ '' unitSlab h_loc (1 / 2) ⊆ graphTube b := by
        rintro x ⟨y, hy, rfl⟩
        change y ∈ Φ ⁻¹' graphTube b
        change y ∈ normalizedDomain c R₀ hR₀.ne' (graphTube b)
        rw [hDomTube]
        exact hUnitSubTube (hU₀Sub₁ hy)
      intro x hx
      have hxIm : Φ x ∈ Φ '' closure (unitSlab h_loc (1 / 2)) := ⟨x, hx, rfl⟩
      rw [Φ.image_closure] at hxIm
      exact closure_mono hSubIm hxIm
    have hWContCl : ContinuousOn W (closure (unitSlab h_loc (1 / 2))) :=
      hCont.comp Φ.continuous.continuousOn hMapsCl
    have hJWCont : ContinuousOn J_W.value (closure (unitSlab h_loc (1 / 2))) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0).continuous.comp_continuousOn
        (J_W.continuous 0 (Nat.zero_le _))
    have hJWAe : J_W.value =ᵐ[volume.restrict (unitSlab h_loc (1 / 2))] W := by
      filter_upwards [ae_restrict_mem hU₀Open.measurableSet, hWrAe] with y hy hWr
      rw [J_W.value_eq hy, hWr]
    have hEqCl : EqOn J_W.value W (closure (unitSlab h_loc (1 / 2))) :=
      eqOn_closure_of_ae_eq_open hU₀Open hJWCont hWContCl hJWAe
    have hWCont10 : ContDiffOn ℝ 10 W (unitSlab h_loc (1 / 2)) :=
      J_W.contDiffOn.congr fun y hy => (hEqCl (subset_closure hy)).symm.trans (J_W.value_eq hy)
    have hWCont1 : ContDiffOn ℝ 1 W (unitSlab h_loc (1 / 2)) := hWCont10.of_le (by norm_num)
    have hFin₀ : volume (unitSlab h_loc (1 / 2)) < (⊤ : ℝ≥0∞) :=
      (measure_mono hU₀Sub₁).trans_lt hFin
    have : IsFiniteMeasure (volume.restrict (unitSlab h_loc (1 / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hFin₀⟩
    have hDivW : ∀ y ∈ unitSlab h_loc (1 / 2), divergenceOf (fderiv ℝ W y) = 0 :=
      divergenceOf_fderiv_eq_zero_of_weak hU₀Open hWCont1
        (weakDerivative_mono hU₀Sub₁ hU₀Open.measurableSet hU₁Open.measurableSet hWeakG)
        (hGMem.mono_measure (Measure.restrict_mono hU₀Sub₁ le_rfl))
        (hDivZero.filter_mono (ae_mono (Measure.restrict_mono hU₀Sub₁ le_rfl)))
    -- Common derivative supremum `M_h` for `h_loc` through order `11` on `Icc (-1) 1`:
    have hMhBd (j : Fin 12) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv j h_loc t| ≤ C := by
      have hContJ : Continuous fun t => |iteratedDeriv (j : ℕ) h_loc t| :=
        Continuous.abs (hhC12.continuous_iteratedDeriv (j : ℕ)
          (by exact_mod_cast (by omega : (j : ℕ) ≤ 12)))
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hContJ.continuousOn
      have hMax : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv (j : ℕ) h_loc t| ≤ max C 0 := fun t ht => by
        have hB : |iteratedDeriv (j : ℕ) h_loc t| ≤ C := by
          simpa only [Real.norm_eq_abs, abs_abs] using hC t ht
        exact hB.trans (le_max_left _ _)
      exact ⟨max C 0, le_max_right _ _, hMax⟩
    choose C_h hCh0 hCh using hMhBd
    let M_h : ℝ := ∑ j : Fin 12, C_h j
    have hMh0 : 0 ≤ M_h := Finset.sum_nonneg fun j _ => hCh0 j
    have hMh (j : ℕ) (hj : j ≤ 11) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        |iteratedDeriv j h_loc t| ≤ M_h :=
      (hCh ⟨j, Nat.lt_succ_iff.mpr hj⟩ t ht).trans
        (Finset.single_le_sum (fun i _ => hCh0 i) (Finset.mem_univ _))
    -- Wall curve regularity at `z₀` via `patchCurve_deriv_bounds` (`k = 9`):
    let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let γ : ℝ → ℝ → Cartesian := fun r t => (r * h_loc t) • e₀ + t • e₂
    have hγEq (r t : ℝ) : γ r t = meridianPoint (r * h_loc t) t := by
      ext i; fin_cases i <;> simp [γ, e₀, e₂, meridianPoint]
    have hγEnd (t : ℝ) (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
        γ 1 t ∈ closure (unitSlab h_loc (1 / 2)) := by
      have hSec : γ 1 t = sectionPoint !₂[1 * h_loc t, 0] t := by
        ext i; fin_cases i <;> simp [γ, e₀, e₂, sectionPoint]
      rw [hSec]
      refine sectionPoint_mem_closure_unitSlab_of_le hhPos
        (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
      have hNorm : ‖!₂[1 * h_loc t, (0 : ℝ)]‖ = h_loc t := by
        have hSq : ‖!₂[1 * h_loc t, (0 : ℝ)]‖ ^ 2 = (h_loc t) ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact (sq_eq_sq₀ (norm_nonneg _) (hhPos t).le).mp hSq
      exact hNorm.le
    have hγSmooth (r : ℝ) : ContDiff ℝ 11 (γ r) :=
      (((contDiff_const.mul (hhC12.of_le (by norm_num))).smul contDiff_const).add
        (contDiff_id.smul contDiff_const))
    have hγDeriv (r t : ℝ) : HasDerivAt (γ r) ((r * deriv h_loc t) • e₀ + e₂) t := by
      have h1 : HasDerivAt (fun s => r * h_loc s) (r * deriv h_loc t) t :=
        ((hhC12.differentiable (by decide) t).hasDerivAt).const_mul r
      have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hAdd : HasDerivAt (fun s : ℝ => (r * h_loc s) • e₀ + s • e₂)
          ((r * deriv h_loc t) • e₀ + (1 : ℝ) • e₂) t :=
        HasDerivAt.add (F := Cartesian) (h1.smul_const e₀) (h2.smul_const e₂)
      simpa only [one_smul] using hAdd
    have he₀Norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have he₂Norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
    have hCurveBd : ∀ j, 1 ≤ j → j ≤ 9 + 2 → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        ‖iteratedDeriv j (γ 1) t‖ ≤ M_h + 1 := by
      intro j hj1 hj2 t ht
      have hFunEq : γ 1 = fun s => h_loc s • e₀ + s • e₂ := by
        funext s; simp [γ]
      have hSm1 : ContDiffAt ℝ j (fun s => h_loc s • e₀) t :=
        ((hhC12.of_le (by exact_mod_cast (by omega : j ≤ 12))).contDiffAt).smul contDiffAt_const
      have hSm2 : ContDiffAt ℝ j (fun s : ℝ => s • e₂) t :=
        contDiffAt_id.smul contDiffAt_const
      have hAdd : iteratedDeriv j (γ 1) t =
          iteratedDeriv j (fun s => h_loc s • e₀) t + iteratedDeriv j (fun s : ℝ => s • e₂) t := by
        rw [hFunEq]
        exact iteratedDeriv_fun_add hSm1 hSm2
      have hTerm1 : iteratedDeriv j (fun s => h_loc s • e₀) t = iteratedDeriv j h_loc t • e₀ :=
        iteratedDeriv_smul_const_vec (hhC12.of_le (by exact_mod_cast (by omega : j ≤ 12)))
      have hTerm2 : ‖iteratedDeriv j (fun s : ℝ => s • e₂) t‖ ≤ 1 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj1)
        have hD1 : deriv (fun s : ℝ => s • e₂) = fun _ => e₂ := by
          funext s
          have hd : HasDerivAt (fun s : ℝ => s • e₂) ((1 : ℝ) • e₂) s :=
            (hasDerivAt_id s).smul_const e₂
          simpa only [one_smul] using hd.deriv
        rw [iteratedDeriv_succ', hD1, iteratedDeriv_const]
        cases k with
        | zero => simp [he₂Norm]
        | succ k' => simp
      rw [hAdd, hTerm1]
      calc
        ‖iteratedDeriv j h_loc t • e₀ + iteratedDeriv j (fun s : ℝ => s • e₂) t‖
          ≤ ‖iteratedDeriv j h_loc t • e₀‖ + ‖iteratedDeriv j (fun s : ℝ => s • e₂) t‖ := norm_add_le _ _
        _ = |iteratedDeriv j h_loc t| * 1 + ‖iteratedDeriv j (fun s : ℝ => s • e₂) t‖ := by
            rw [norm_smul, Real.norm_eq_abs, he₀Norm]
        _ ≤ M_h * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_right (hMh j hj2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩) zero_le_one) hTerm2
        _ = M_h + 1 := by ring
    have hCurveRes := (patchCurve_deriv_bounds (k := 9) J_W
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
      (fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by norm_num)
      (by norm_num) (by norm_num) hJB
      (fun r hr t ht => by
        rw [hγEq]
        change |t| < 1 / 2 ∧ ‖!₂[r * h_loc t, (0 : ℝ)]‖ < h_loc t
        have hNorm : ‖!₂[r * h_loc t, (0 : ℝ)]‖ = r * h_loc t := by
          have hSq : ‖!₂[r * h_loc t, (0 : ℝ)]‖ ^ 2 = (r * h_loc t) ^ 2 := by
            simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.1.le (hhPos t).le)).mp hSq
        rw [hNorm]
        exact ⟨abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by simpa only [one_mul] using mul_lt_mul_of_pos_right hr.2 (hhPos t)⟩)
      hγEnd
      ((continuous_fst.mul (hhC12.continuous.comp continuous_snd)).smul continuous_const |>.add
        (continuous_snd.smul continuous_const)).continuousOn
      (fun r _ => (hγSmooth r).of_le (by norm_num) |>.contDiffOn)
      (hγSmooth 1).contDiffOn
      (by
        have hEqD : (fun p : ℝ × ℝ => deriv (γ p.1) p.2) =
            fun p => (p.1 * deriv h_loc p.2) • e₀ + e₂ := by
          funext p; exact (hγDeriv p.1 p.2).deriv
        rw [hEqD]
        exact ((continuous_fst.mul ((hhC12.continuous_deriv (by decide)).comp continuous_snd)).smul
          continuous_const |>.add continuous_const).continuousOn)
      (by linarith : (1 : ℝ) ≤ M_h + 1)
      hCurveBd).1
    have hWallAt0 : ContDiffAt ℝ 9 (fun z => uSharp (meridianPoint (b z) z)) z₀ := by
      have hEqLoc : ContDiffOn ℝ 10 (fun t => uSharp (meridianPoint (b (z₀ + R₀ * t)) (z₀ + R₀ * t)))
          (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
        refine hCurveRes.congr fun t ht => ?_
        rw [hEqCl (hγEnd t ht)]
        have hPhi : Φ (γ 1 t) = meridianPoint (b (z₀ + R₀ * t)) (z₀ + R₀ * t) := by
          rw [hγEq, one_mul, hΦ]
          have hB_eq : b (z₀ + R₀ * t) = R₀ * h_loc t := by
            dsimp only [h_loc]; field_simp [hR₀.ne']
          ext i; fin_cases i <;>
            simp [c, meridianPoint, hB_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
        dsimp only [W]
        rw [hPhi]
      have hAt0 : ContDiffAt ℝ 10 (fun t => uSharp (meridianPoint (b (z₀ + R₀ * t)) (z₀ + R₀ * t))) 0 :=
        hEqLoc.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2)))
      have hComp := (by simpa only [sub_self, zero_div] using hAt0 :
          ContDiffAt ℝ 10 (fun t => uSharp (meridianPoint (b (z₀ + R₀ * t)) (z₀ + R₀ * t)))
            ((z₀ - z₀) / R₀)).comp z₀ ((contDiffAt_id.sub contDiffAt_const).div_const R₀)
      have hFun : (fun z => uSharp (meridianPoint (b (z₀ + R₀ * ((z - z₀) / R₀)))
          (z₀ + R₀ * ((z - z₀) / R₀)))) = fun z => uSharp (meridianPoint (b z) z) := by
        funext z
        have hz : z₀ + R₀ * ((z - z₀) / R₀) = z := by field_simp [hR₀.ne']; ring
        rw [hz]
      change ContDiffAt ℝ 10 (fun z => uSharp (meridianPoint (b (z₀ + R₀ * ((z - z₀) / R₀)))
        (z₀ + R₀ * ((z - z₀) / R₀)))) z₀ at hComp
      rw [hFun] at hComp
      exact hComp.of_le (by norm_num)
    -- Section axial mean regularity at `z₀` via `sectionMean_patch_bounds` (`k = 9`):
    have hMeanRes := (sectionMean_patch_bounds (k := 9) J_W (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) hJB (hhC12.of_le (by norm_num)).contDiffOn (fun t _ => hhPos t) hMh0
      (fun t ht j hj => hMh j hj t ht)).1
    have hMeanAt0 : ContDiffAt ℝ 9 (sectionAxialMean b uSharp) z₀ := by
      have hEqLoc : ContDiffOn ℝ 10 (fun t => sectionAxialMean b uSharp (z₀ + R₀ * t))
          (Ioo (-3 / 8 : ℝ) (3 / 8)) := by
        refine hMeanRes.congr fun t ht => ?_
        have htHalf : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hIntCon : (∫ w in Metric.ball (0 : Transverse) 1,
              (J_W.value (sectionPoint (h_loc t • w) t)) 2) =
            ∫ w in Metric.ball (0 : Transverse) 1,
              (uSharp (sectionPoint (b (z₀ + R₀ * t) • w) (z₀ + R₀ * t))) 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
          have hwNorm : ‖h_loc t • w‖ ≤ h_loc t := by
            rw [norm_smul, Real.norm_of_nonneg (hhPos t).le]
            exact mul_le_of_le_one_right (hhPos t).le (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le)
          have hMem := sectionPoint_mem_closure_unitSlab_of_le hhPos htHalf hwNorm
          rw [hEqCl hMem]
          have hPt : Φ (sectionPoint (h_loc t • w) t) =
              sectionPoint (b (z₀ + R₀ * t) • w) (z₀ + R₀ * t) := by
            ext i; fin_cases i <;>
              simp [hΦ, c, sectionPoint, hh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
            all_goals field_simp [hR₀.ne']
          change (W (sectionPoint (h_loc t • w) t)) 2 = _
          dsimp only [W]
          rw [hPt]
        have hScaleB := integral_dilate_disk' (hBPos (z₀ + R₀ * t)) (r := b (z₀ + R₀ * t))
          (fun y' : Transverse => uSharp (sectionPoint y' (z₀ + R₀ * t)) 2)
        rw [div_self (hBPos (z₀ + R₀ * t)).ne'] at hScaleB
        dsimp only
        rw [hIntCon, hScaleB, sectionAxialMean_eq_sectionMean hBPos hAxis]
        unfold sectionMean
        field_simp [(hBPos (z₀ + R₀ * t)).ne']
      have hAt0 : ContDiffAt ℝ 10 (fun t => sectionAxialMean b uSharp (z₀ + R₀ * t)) 0 :=
        hEqLoc.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 8) (3 / 8)))
      have hComp := (by simpa only [sub_self, zero_div] using hAt0 :
          ContDiffAt ℝ 10 (fun t => sectionAxialMean b uSharp (z₀ + R₀ * t))
            ((z₀ - z₀) / R₀)).comp z₀ ((contDiffAt_id.sub contDiffAt_const).div_const R₀)
      have hFun : (fun z => sectionAxialMean b uSharp (z₀ + R₀ * ((z - z₀) / R₀))) =
          sectionAxialMean b uSharp := by
        funext z
        have hz : z₀ + R₀ * ((z - z₀) / R₀) = z := by field_simp [hR₀.ne']; ring
        rw [hz]
      change ContDiffAt ℝ 10 (fun z => sectionAxialMean b uSharp (z₀ + R₀ * ((z - z₀) / R₀))) z₀ at hComp
      rw [hFun] at hComp
      exact hComp.of_le (by norm_num)
    exact ⟨hWCont1, hDivW, hWallAt0, hMeanAt0⟩
  have hWallC9 : ContDiff ℝ 9 (fun z => uSharp (meridianPoint (b z) z)) :=
    contDiff_iff_contDiffAt.mpr fun z => (hPatch z).2.2.1
  have hMeanC9 : ContDiff ℝ 9 (sectionAxialMean b uSharp) :=
    contDiff_iff_contDiffAt.mpr fun z => (hPatch z).2.2.2
  have hRedC9 : ContDiff ℝ 9 (reducedGraphVelocity b uSharp) := by
    have hD1 : ContDiff ℝ 9 (deriv b) := by
      have h11 : ContDiff ℝ ((11 : ℕ) : WithTop ℕ∞) (deriv b) :=
        contDiff_iff_contDiffAt.mpr fun z =>
          contDiffAt_deriv (n := 11) ((hbC.of_le (by norm_num)).contDiffAt (x := z))
      exact h11.of_le (by norm_num)
    have hEq : reducedGraphVelocity b uSharp = fun z =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) (uSharp (meridianPoint (b z) z)) -
          deriv b z * ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) (uSharp (meridianPoint (b z) z)) -
            sectionAxialMean b uSharp z) := by
      funext z; rfl
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.comp hWallC9).sub
      (hD1.mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp hWallC9).sub hMeanC9))
  have hCorrC9 (e : ℝ) : ContDiff ℝ 9 (correctedGraphVelocity b uSharp e) := by
    have hEq : correctedGraphVelocity b uSharp e =
        fun z => reducedGraphVelocity b uSharp z + e * b z / 2 := funext fun _ => rfl
    rw [hEq]
    exact hRedC9.add ((contDiff_const.mul (hbC.of_le (by norm_num))).div_const 2)
  have hIntC9 (e : ℝ) : ContDiff ℝ 9 (frameIntegrand b uSharp e) := by
    have hEq : frameIntegrand b uSharp e =
        fun z => 2 * correctedGraphVelocity b uSharp e z / b z := funext fun _ => rfl
    rw [hEq]
    exact (contDiff_const.mul (hCorrC9 e)).div (hbC.of_le (by norm_num)) fun z => (hBPos z).ne'
  have hPrimC9 (e : ℝ) : ContDiff ℝ 9 (framePrimitive b uSharp e) := by
    have hDer : ∀ z : ℝ, HasDerivAt (framePrimitive b uSharp e) (frameIntegrand b uSharp e z) z := by
      intro z
      exact intervalIntegral.integral_hasDerivAt_right
        ((hIntC9 e).continuous.intervalIntegrable 0 z)
        ((hIntC9 e).continuous.stronglyMeasurableAtFilter _ _)
        ((hIntC9 e).continuous.continuousAt)
    have hDiff : Differentiable ℝ (framePrimitive b uSharp e) := fun z => (hDer z).differentiableAt
    have hDerivEq : deriv (framePrimitive b uSharp e) = frameIntegrand b uSharp e :=
      funext fun z => (hDer z).deriv
    have hC10 : ContDiff ℝ ((9 : ℕ∞) + 1) (framePrimitive b uSharp e) :=
      contDiff_succ_iff_deriv.mpr ⟨hDiff, by simp [hDerivEq, hIntC9 e]⟩
    exact hC10.of_le (by norm_num)
  have hUContTube : ContDiffOn ℝ 1 uSharp (graphTube b) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    let z₀ := x 2
    let R₀ := b z₀
    have hR₀ : 0 < R₀ := hBPos z₀
    let c := EuclideanSpace.single (2 : Fin 3) z₀
    let Φ := dilation c R₀ hR₀.ne'
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    have hMemU₀ : Φ.symm x ∈ unitSlab h_loc (1 / 2) := by
      have h2 : (Φ.symm x) 2 = 0 := by
        simp [Φ, dilation_symm_apply, c, z₀, PiLp.smul_apply, PiLp.sub_apply]
      have hTr : ‖transversePart (Φ.symm x)‖ = R₀⁻¹ * ‖!₂[x 0, x 1]‖ := by
        have hV : transversePart (Φ.symm x) = R₀⁻¹ • !₂[x 0, x 1] := by
          ext i; fin_cases i <;>
            simp [transversePart, Φ, dilation_symm_apply, c, PiLp.smul_apply, PiLp.sub_apply]
        rw [hV, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR₀).le]
      have hh0 : h_loc 0 = 1 := by
        dsimp only [h_loc, R₀, z₀]; rw [mul_zero, add_zero, div_self hR₀.ne']
      change |(Φ.symm x) 2| < 1 / 2 ∧ ‖transversePart (Φ.symm x)‖ < h_loc ((Φ.symm x) 2)
      rw [h2, abs_zero, hh0, hTr, ← div_eq_inv_mul, div_lt_one hR₀]
      exact ⟨by norm_num, hx⟩
    have hU₀Open : IsOpen (unitSlab h_loc (1 / 2)) :=
      isOpen_unitSlab fun _ _ =>
        ((hbC.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R₀).continuousAt
    let U := Φ.symm ⁻¹' unitSlab h_loc (1 / 2)
    refine ⟨U, hU₀Open.preimage Φ.symm.continuous, hMemU₀, ?_⟩
    have hComp := (hPatch z₀).1.comp (contDiff_dilation_symm c R₀ hR₀.ne').contDiffOn
      (fun y (hy : y ∈ graphTube b ∩ U) => hy.2)
    exact hComp.congr fun y _ => congrArg uSharp (Homeomorph.apply_symm_apply _ y).symm
  have hDivTube : ∀ x ∈ graphTube b, divergenceOf (fderiv ℝ uSharp x) = 0 := by
    intro x hx
    let z₀ := x 2
    let R₀ := b z₀
    have hR₀ : 0 < R₀ := hBPos z₀
    let c := EuclideanSpace.single (2 : Fin 3) z₀
    let Φ := dilation c R₀ hR₀.ne'
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    have hMemU₀ : Φ.symm x ∈ unitSlab h_loc (1 / 2) := by
      have h2 : (Φ.symm x) 2 = 0 := by
        simp [Φ, dilation_symm_apply, c, z₀, PiLp.smul_apply, PiLp.sub_apply]
      have hTr : ‖transversePart (Φ.symm x)‖ = R₀⁻¹ * ‖!₂[x 0, x 1]‖ := by
        have hV : transversePart (Φ.symm x) = R₀⁻¹ • !₂[x 0, x 1] := by
          ext i; fin_cases i <;>
            simp [transversePart, Φ, dilation_symm_apply, c, PiLp.smul_apply, PiLp.sub_apply]
        rw [hV, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR₀).le]
      have hh0 : h_loc 0 = 1 := by
        dsimp only [h_loc, R₀, z₀]; rw [mul_zero, add_zero, div_self hR₀.ne']
      change |(Φ.symm x) 2| < 1 / 2 ∧ ‖transversePart (Φ.symm x)‖ < h_loc ((Φ.symm x) 2)
      rw [h2, abs_zero, hh0, hTr, ← div_eq_inv_mul, div_lt_one hR₀]
      exact ⟨by norm_num, hx⟩
    have hU₀Open : IsOpen (unitSlab h_loc (1 / 2)) :=
      isOpen_unitSlab fun _ _ =>
        ((hbC.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R₀).continuousAt
    have hDiffW : DifferentiableAt ℝ (fun y => uSharp (Φ y)) (Φ.symm x) :=
      ((hPatch z₀).1.contDiffAt (hU₀Open.mem_nhds hMemU₀)).differentiableAt (by simp)
    have hInv : HasFDerivAt Φ.symm (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian) x := by
      have hEq : (Φ.symm : Cartesian → Cartesian) = fun z => R₀⁻¹ • (z - c) :=
        funext fun z => dilation_symm_apply c R₀ hR₀.ne' z
      rw [hEq]
      exact ((hasFDerivAt_id x).sub_const c).const_smul R₀⁻¹
    have hComp : HasFDerivAt uSharp
        ((fderiv ℝ (fun y => uSharp (Φ y)) (Φ.symm x)).comp (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) x := by
      have h1 := hDiffW.hasFDerivAt.comp x hInv
      simpa only [Function.comp_def, Φ.apply_symm_apply] using h1
    have hEqF : fderiv ℝ uSharp x = R₀⁻¹ • fderiv ℝ (fun y => uSharp (Φ y)) (Φ.symm x) := by
      rw [hComp.fderiv]; ext w i; simp
    have hDivSmul : divergenceOf (R₀⁻¹ • fderiv ℝ (fun y => uSharp (Φ y)) (Φ.symm x)) =
        R₀⁻¹ * divergenceOf (fderiv ℝ (fun y => uSharp (Φ y)) (Φ.symm x)) := by
      simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hEqF, hDivSmul, (hPatch z₀).2.1 (Φ.symm x) hMemU₀, mul_zero]
  exact ⟨hRedC9, hCorrC9, hIntC9, hPrimC9,
    sectionAxialMean_fixedForce_zero hbC.continuous hBPos hSol hCont hAxis,
    hasDerivAt_sectionAxialMean_fixedForce (hbC.of_le (by norm_num)) hBPos
      hUContTube hCont hAxis hDivTube⟩

private theorem stretching_isCapillarySolution_unit {θ : ℝ} :
    let H : ℝ → ℝ := fun _ => 1
    let e := backgroundStrain 1 θ
    IsCapillarySolution 1 θ H (fun x => stretchGradient e x) (fun _ => stretchGradient e)
      (fun _ => stretchingPressure 1 e) := by
  intro H e
  have hHPos : ∀ z, 0 < H z := fun _ => one_pos
  have hTube : IsOpen (graphTube H) := isOpen_graphTube_of_continuous continuous_const
  have hStretchEq : stretchGradient e = stretchingGradient e :=
    (AppC.Lemma03WindowBridge.stretchingGradient_eq_stretchGradient e).symm
  refine
    { straight := ⟨0, fun _ _ => rfl⟩
      weakGradient := fun a φ hφ hψc hψs => ?_
      locallyH1 := fun a b' => ?_
      strainL2 := ?_
      pressureL2 := ?_
      divergenceFree := ?_
      axisymmetric := fun φ => ?_
      swirlFree := ?_
      weakTraction := fun φ hφ => ?_
      centralMean := ?_ }
  · have hW := weakDerivative_of_contDiffOn hTube (stretchGradient e).contDiff.contDiffOn a φ hφ hψc hψs
    simpa only [ContinuousLinearMap.fderiv] using hW
  · let R₀ : ℝ := 1 + max |a| |b'|
    have hSub : rampSlab H (Icc a b') ⊆ Metric.closedBall (0 : Cartesian) R₀ := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hSq : ‖x‖ ^ 2 = ‖!₂[x 0, x 1]‖ ^ 2 + |x 2| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
      have h01 : ‖!₂[x 0, x 1]‖ ≤ 1 := by
        have hxTube : ‖!₂[x 0, x 1]‖ < H (x 2) := hx.2
        exact hxTube.le
      have h2 : |x 2| ≤ max |a| |b'| := by
        have hx2 := hx.1
        rcases abs_cases (x 2) with ⟨hAbs, _⟩ | ⟨hAbs, _⟩
        · rw [hAbs]
          exact (hx2.2.trans (le_abs_self b')).trans (le_max_right |a| |b'|)
        · rw [hAbs]
          have hNeg : -x 2 ≤ -a := neg_le_neg hx2.1
          exact (hNeg.trans (neg_le_abs a)).trans (le_max_left |a| |b'|)
      have hR₀ : 0 ≤ R₀ := by positivity
      have hBnd : ‖x‖ ^ 2 ≤ R₀ ^ 2 := by
        have h1 : ‖!₂[x 0, x 1]‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h01 2
        have h2' : |x 2| ^ 2 ≤ (max |a| |b'|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [norm_nonneg (!₂[x 0, x 1]), abs_nonneg (x 2)]
      nlinarith [norm_nonneg x, hR₀]
    have hFin : IsFiniteMeasure (volume.restrict (rampSlab H (Icc a b'))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (measure_mono hSub).trans_lt measure_closedBall_lt_top⟩
    refine ⟨?_, ?_⟩
    · refine MemLp.mono' (memLp_const (‖stretchGradient e‖ * R₀))
        (stretchGradient e).continuous.aestronglyMeasurable ?_
      rw [ae_restrict_iff' (measurableSet_rampSlab continuous_const.measurable measurableSet_Icc)]
      refine Eventually.of_forall fun x hx => ?_
      have hxBall : ‖x‖ ≤ R₀ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hSub hx
      exact ((stretchGradient e).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left hxBall (norm_nonneg _))
    · exact memLp_const (stretchGradient e)
  · have hZero : strain (0 : Cartesian →L[ℝ] Cartesian) = 0 := by
      ext v i
      simp [strain]
    refine (MemLp.zero (ε := Cartesian →L[ℝ] Cartesian) (p := 2)
      (μ := volume.restrict (graphTube H))).ae_eq (Eventually.of_forall fun _ => ?_)
    change (0 : Cartesian →L[ℝ] Cartesian) = strain (stretchGradient e - stretchingGradient e)
    rw [← hStretchEq, sub_self, hZero]
  · refine (MemLp.zero (ε := ℝ) (p := 2)
      (μ := volume.restrict (graphTube H))).ae_eq (Eventually.of_forall fun _ => ?_)
    change (0 : ℝ) = stretchingPressure 1 e - stretchingPressure 1 (backgroundStrain 1 θ)
    rw [sub_self]
  · refine Eventually.of_forall fun x => ?_
    simp [divergenceOf, stretchGradient, axialProjection_apply, axialVector, Fin.sum_univ_three]
    ring
  · refine Eventually.of_forall fun x => ?_
    ext i; fin_cases i <;>
      simp [stretchGradient, axialProjection_apply, axialVector, rotateCartesian] <;> ring
  · refine Eventually.of_forall fun x => ?_
    simp [stretchGradient, axialProjection_apply, axialVector]
    ring
  · have hEqStress : stress 1 (stretchingPressure 1 e) (stretchGradient e) = stretchStress 1 e := by
      have hP : stretchingPressure 1 e = 1 / 1 - e := by simp [stretchingPressure]
      rw [hP, stretchStress_eq_stress]
    simp_rw [hEqStress]
    rw [AppC.Lemma03WindowBridge.integral_stretchStress_tubeTest e (h := H) contDiff_const hHPos hφ]
    unfold capillaryWallPairing
    simp_rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hDer : deriv H z = 0 := by simp [H]
    have hNF : normalFactor H z = 1 := by simp [normalFactor, hDer]
    have hWall : (stretchStress 1 e) (wallNormal H θ z) = -wallNormal H θ z := by
      have hAx : axialProjection (wallNormal H θ z) = 0 := by
        ext i; fin_cases i <;> simp [wallNormal, axialProjection_apply, axialVector, hDer]
      change (-(1 / 1 : ℝ) • ContinuousLinearMap.id ℝ Cartesian +
        (3 * e) • axialProjection) (wallNormal H θ z) = -wallNormal H θ z
      simp [hAx]
    have hCurv : graphCurvature H z = 1 := by
      simp [graphCurvature, hNF, H]
    rw [hWall, inner_neg_left, hCurv, hNF]
    change -⟪wallNormal H θ z, φ (wallParam H θ z)⟫_ℝ * (1 * 1) =
      -(1 * ⟪wallNormal H θ z, φ (wallParam H θ z)⟫_ℝ * (1 * 1))
    ring
  · refine ⟨fun z => e * z, continuous_const.mul continuous_id, by simp,
      Eventually.of_forall fun z => ?_⟩
    unfold sectionMean
    have hV2 (y : Transverse) : (stretchGradient e (sectionPoint y z)) 2 = e * z := by
      simp [stretchGradient, axialProjection_apply, axialVector, sectionPoint]; ring
    rw [setIntegral_congr_fun measurableSet_ball fun y _ => hV2 y, setIntegral_const, smul_eq_mul,
      measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hHPos z).le, ENNReal.toReal_ofReal Real.pi_pos.le]
    field_simp [Real.pi_ne_zero, (hHPos z).ne']

/-- Evaluating `graphOperator` on a constant cylinder gives the reduced graph
velocity of the linear stretching gradient. -/
theorem graphOperator_const_eq {R T : ℝ} (hR : 0 < R)
    (hEx : ∃ u p, IsRegularFixedForceSolution R T (fun _ => R) u p) (z : ℝ) :
    graphOperator R T (fun _ => R) z =
      reducedGraphVelocity (fun _ => R) (stretchGradient (backgroundStrain R T)) z := by
  let g : ℝ → ℝ := fun _ => R
  let u := fixedForceVelocity R T g
  have hReg : ∃ p, IsRegularFixedForceSolution R T g u p := by
    classical
    change ∃ p, IsRegularFixedForceSolution R T g
      (if h : ∃ u p, IsRegularFixedForceSolution R T g u p then h.choose else 0) p
    split_ifs with h
    · exact h.choose_spec
    · exact absurd hEx h
  obtain ⟨p, A, hSol, hCont⟩ := hReg
  let H : ℝ → ℝ := fun _ => 1
  have hH_eq : (fun y : ℝ => g (R * y) / R) = H := funext fun _ => div_self hR.ne'
  have hRescale := capillarySolution_rescale_by_R hR contDiff_const (fun _ => hR) hSol.toIsCapillarySolution
  rw [hH_eq] at hRescale
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨uStar, AStar, pStar, _, hUniq, _⟩ := hC3 1 (T / R) H le_rfl contDiff_const
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => by simp [H]) (fun _ => by simp [H])
    (fun _ _ => rfl)
  obtain ⟨hU1, _, _⟩ := hUniq _ _ _ hRescale
  obtain ⟨hU2, _, _⟩ := hUniq _ _ _ (stretching_isCapillarySolution_unit (θ := T / R))
  have hAe : (fun y : Cartesian => u (R • y)) =ᵐ[volume.restrict (graphTube H)]
      fun y : Cartesian => stretchGradient (backgroundStrain 1 (T / R)) y :=
    hU1.trans hU2.symm
  have hTubeH : IsOpen (graphTube H) := isOpen_graphTube_of_continuous continuous_const
  have hTubeG : IsOpen (graphTube g) := isOpen_graphTube_of_continuous continuous_const
  have hPre : (fun x : Cartesian => R • x) ⁻¹' closure (graphTube g) = closure (graphTube H) := by
    let hHomeo : Cartesian ≃ₜ Cartesian := Homeomorph.smulOfNeZero (R : ℝ) hR.ne'
    change ⇑hHomeo ⁻¹' closure (graphTube g) = closure (graphTube H)
    rw [hHomeo.preimage_closure]
    congr 1
    ext x
    change R • x ∈ graphTube g ↔ x ∈ graphTube H
    rw [mem_graphTube_iff, mem_graphTube_iff]
    have h01 : !₂[(R • x) 0, (R • x) 1] = R • !₂[x 0, x 1] := by
      ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
    rw [h01, norm_smul, Real.norm_of_nonneg hR.le]
    change R * ‖!₂[x 0, x 1]‖ < R ↔ ‖!₂[x 0, x 1]‖ < 1
    exact mul_lt_iff_lt_one_right hR
  have hCont1 : ContinuousOn (fun y : Cartesian => u (R • y)) (closure (graphTube H)) := by
    refine hCont.comp (continuous_const_smul R).continuousOn ?_
    intro y hy
    rw [← hPre] at hy
    exact hy
  have hEqCl : EqOn (fun y : Cartesian => u (R • y))
      (fun y : Cartesian => stretchGradient (backgroundStrain 1 (T / R)) y) (closure (graphTube H)) :=
    eqOn_closure_of_ae_eq_open hTubeH hCont1
      (stretchGradient (backgroundStrain 1 (T / R))).continuous.continuousOn hAe
  have hU_eq (x : Cartesian) (hx : x ∈ closure (graphTube g)) :
      u x = stretchGradient (backgroundStrain R T) x := by
    have hxH : R⁻¹ • x ∈ closure (graphTube H) := by
      rw [← hPre, mem_preimage, smul_inv_smul₀ hR.ne']
      exact hx
    have hPt := hEqCl hxH
    dsimp only at hPt
    have hBg : backgroundStrain 1 (T / R) = R * backgroundStrain R T :=
      (backgroundStrain_scale' hR.ne' T).symm
    have hSmul : R • R⁻¹ • x = x := smul_inv_smul₀ hR.ne' x
    rw [hSmul, hBg] at hPt
    rw [hPt]
    ext i; fin_cases i <;>
      simp [stretchGradient, axialProjection_apply, axialVector, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hR.ne']
  have hzMem : meridianPoint R z ∈ closure (graphTube g) :=
    meridianPoint_mem_closure_graphTube (fun _ => hR) hR.le le_rfl
  change reducedGraphVelocity g u z = reducedGraphVelocity g (stretchGradient (backgroundStrain R T)) z
  unfold reducedGraphVelocity
  have hDer : deriv g z = 0 := by simp [g]
  rw [hDer, zero_mul, zero_mul, sub_zero, sub_zero, hU_eq (meridianPoint R z) hzMem]

end

end DropFormation.Manuscript.S05.WindowFixedForceRegularity