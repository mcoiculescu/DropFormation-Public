import DropFormation.Manuscript.AppC.Prop01CylinderHolder
import DropFormation.Manuscript.AppC.Prop01LinearizedTraction
import DropFormation.Manuscript.AppC.Prop01RadialTrace
import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance
import DropFormation.Manuscript.AppC.Lemma03KornAssembly
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakSolution
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests
import DropFormation.Manuscript.AppC.Lemma03StressAverage
import DropFormation.Manuscript.AppC.Lemma03WeakUniqueness
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry

/-!
# Linear Stokes inverse on the fixed unit cylinder

Solves the linear O(2)-equivariant Stokes problem on `cylinderTube` for
compactly supported data `(Φ, q, g_r, g_z)` in `Prop01O2DataSpace σ M`,
extends the weak identity to all `WindowSetting.IsTubeTest` functions via
O(2)-averaging, glues local `AppB.Lemma01` interior/wall patches across the
infinite cylinder, and constructs bounded linear operators into `CylinderHolder`
and `LineHolderProfile 1 σ` with the `(1 + M)^(3/2)` bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01LinearInverse

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

open AppA.Lemma02SlabSymmetry (SlabSymmetric)
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppA.Lemma05Statement (ForceBound HolderBudget HolderData l2Norm)
open AppB.Lemma01AverageDerivative (contDiff_one_orthogonalAverage hasFDerivAt_orthogonalAverage)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01PolarAverage (integral_wallOrbitMean_adjoint polarPullback wallOrbitMean wallPoint)
open AppB.Lemma01Pressure (integrable_frobeniusPairing)
open AppB.Lemma01Statement (EndSupportedTest GradientHolderData SlabWeakSolution lateralParameters
  polarTraction)
open AppB.Lemma01TensorAverage (orthogonalTensorAverage tensorConjugation)
open AppB.Lemma01VectorAverage (orthogonalAverage orthogonalAverage_reflection
  orthogonalAverage_rotation)
open AppB.Lemma01WeakSymmetry (lateralAreaDensity lateralPairing)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02RampCancellation (rampSlab)
open Lemma02Stress (frobeniusPairing strainDensity)
open Lemma03DivergenceInvariance (energyVelocity_ae_equivariant)
open Lemma03EnergyGauge (unitSlab_measure_lt_top_of_bounded_height)
open Lemma03Exhaustion (centeredCut)
open Lemma03GlobalKorn (TubeRep memLp_window norm_global_gradient_le window window_volume_bound)
open Lemma03InvariantPressure (invariantDivergence invariantScalars mem_invariantScalars_iff)
open Lemma03KornAssembly (exists_physicalSlabKornEstimates)
open Lemma03KornSymmetry (energyRep_radiusSlab_inputs energyRep_symmetric_on_centeredSlab)
open Lemma03PhysicalEnergyExistence (WallLp)
open Lemma03PhysicalStrainSpace (centeredCut_graphTube tubeConstraints)
open Lemma03PhysicalWallLoad (isFiniteMeasure_wallCutMeasure physicalWallTrace_classical
  radialTraceValue wallCutMeasure wallJetOfRep)
open Lemma03PhysicalWeakSolution (exists_physical_weak_energy_solution)
open Lemma03PhysicalWeakTests (integral_stress_pairing_eq_energy
  physical_weak_identity_on_equivariant_tests wallJetOfWeakTest)
open Lemma03StrainHilbert (Columns columns columns_injective inner_toLp_columns)
open Lemma03StrainRange (EnergyRep VelocityLp strainCoordinates strainSubmodule)
open Lemma03StressAverage (integral_pairing_tensorAverageCLM_eq integral_stress_tensorAverageCLM_eq)
open Lemma03SymmetricDivergenceLift (exists_uniform_invariantDivergenceLift)
open Lemma03TubeAverage (memLp_orthogonalAverage_tube tensorAverageCLM tensorAverageCLM_ae
  weakDerivative_orthogonalAverage_tube)
open Lemma03VariationalInverse (energyDivergence energyDivergence_energyStrain energyStrain)
open Lemma03WallPolar (WallParameter)
open Lemma03WeakUniqueness (memLp_continuous_on_boundedSlab)
open Prop01CylinderHolder
open Prop01GraphBoundary (axialVector normalFactor wallDensity wallParam)
open Prop01GraphChange (graphTube isOpen_graphTube)
open Prop01GraphSurfaceMeasure (graphWallMeasure wallParameters)
open Prop01LinearizedTraction (radialUnit)
open Prop01RadialTrace (radialMean wall_radial_of_axis_zero)
open WindowSetting (IsTubeTest sectionMean)

noncomputable section

local notation "Tensor" => (Cartesian →L[ℝ] Cartesian)

/-! ## Section 1: O(2)-equivariant tensor data and nontriviality -/

section O2TensorSpace

/-- `O(2)`-equivariant supported `C^σ` tensor fields on `cylinderClosure`. -/
def cylinderO2TensorSubmodule (σ M : ℝ) :
    Submodule ℝ (CylinderSupportedHolder σ M Tensor) where
  carrier := {Φ |
    (∀ (φ : ℝ) (x : ↥cylinderClosure),
      tensorConjugation (rotation (φ : Real.Angle))
        (Φ.val ⟨rotateCartesian φ x.1, rotateCartesian_mem_cylinderClosure φ x.2⟩) = Φ.val x) ∧
    (∀ (x : ↥cylinderClosure),
      tensorConjugation reflection
        (Φ.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
          Φ.val x)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  add_mem' {Φ Ψ} hΦ hΨ :=
    ⟨fun φ x => by
        change tensorConjugation (rotation (φ : Real.Angle))
          (Φ.val ⟨rotateCartesian φ x.1, _⟩ + Ψ.val ⟨rotateCartesian φ x.1, _⟩) =
          Φ.val x + Ψ.val x
        rw [map_add, hΦ.1 φ x, hΨ.1 φ x],
     fun x => by
        change tensorConjugation reflection
          (Φ.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩ +
            Ψ.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩) =
          Φ.val x + Ψ.val x
        rw [map_add, hΦ.2 x, hΨ.2 x]⟩
  smul_mem' a Φ hΦ :=
    ⟨fun φ x => by
        change tensorConjugation (rotation (φ : Real.Angle))
          (a • Φ.val ⟨rotateCartesian φ x.1, _⟩) = a • Φ.val x
        rw [map_smul, hΦ.1 φ x],
     fun x => by
        change tensorConjugation reflection
          (a • Φ.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩) = a • Φ.val x
        rw [map_smul, hΦ.2 x]⟩

theorem isClosed_cylinderO2TensorSubmodule (σ M : ℝ) :
    IsClosed (cylinderO2TensorSubmodule σ M : Set (CylinderSupportedHolder σ M Tensor)) := by
  have heq : (cylinderO2TensorSubmodule σ M : Set (CylinderSupportedHolder σ M Tensor)) =
      (⋂ p : ℝ × ↥cylinderClosure,
        {Φ | tensorConjugation (rotation (p.1 : Real.Angle))
          (Φ.val ⟨rotateCartesian p.1 p.2.1, rotateCartesian_mem_cylinderClosure p.1 p.2.2⟩) =
          Φ.val p.2}) ∩
      (⋂ x : ↥cylinderClosure,
        {Φ | tensorConjugation reflection
          (Φ.val ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩) =
          Φ.val x}) := by
    ext Φ
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Prod.forall]
    rfl
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun p => isClosed_eq ?_ ((continuous_eval σ Tensor p.2).comp continuous_subtype_val)
    exact (tensorConjugation (rotation (p.1 : Real.Angle))).continuous.comp
      ((continuous_eval σ Tensor _).comp continuous_subtype_val)
  · refine isClosed_iInter fun x => isClosed_eq ?_ ((continuous_eval σ Tensor x).comp continuous_subtype_val)
    exact (tensorConjugation reflection).continuous.comp
      ((continuous_eval σ Tensor _).comp continuous_subtype_val)

abbrev CylinderO2Tensor (σ M : ℝ) := ↥(cylinderO2TensorSubmodule σ M)

instance (σ M : ℝ) : CompleteSpace (CylinderO2Tensor σ M) :=
  (isClosed_cylinderO2TensorSubmodule σ M).completeSpace_coe

instance (σ M : ℝ) : NormedSpace ℝ (CylinderO2Tensor σ M) :=
  (cylinderO2TensorSubmodule σ M).normedSpace

/-- The O(2)-symmetric Banach data space `(Φ, q, g_r, g_z)` supported in `|z| ≤ M + 1`. -/
abbrev Prop01O2DataSpace (σ M : ℝ) :=
  CylinderO2Tensor σ M ×
  CylinderO2Scalar σ M ×
  LineSupportedHolderProfile 0 σ (M + 1) ×
  ZeroMeanLineSupportedHolder σ M

/-- A compactly supported continuous hat function shows `Prop01O2DataSpace σ M` is nontrivial
whenever `0 ≤ σ ≤ 1` and `0 ≤ M`. -/
theorem nontrivial_prop01O2DataSpace {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) :
    Nontrivial (Prop01O2DataSpace σ M) := by
  let f : ℝ → ℝ := fun z => max (1 - |z|) 0
  have hf_cont : Continuous f :=
    (continuous_const.sub continuous_abs).max continuous_const
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ |x - y| := fun x y => by
    have hmax : |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| := by
      rcases le_total (1 - |x|) 0 with hx | hx <;> rcases le_total (1 - |y|) 0 with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
        have hle : (1 - |x|) - (1 - |y|) ≤ 0 := by linarith
        rw [abs_of_nonpos hle]
        linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
        have hge : 0 ≤ (1 - |x|) - (1 - |y|) := by linarith
        rw [abs_of_nonneg hge]
        linarith
      · simp [max_eq_left hx, max_eq_left hy]
    calc
      |f x - f y| ≤ |(1 - |x|) - (1 - |y|)| := hmax
      _ = |(|y| - |x|)| := by ring_nf
      _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
      _ = |x - y| := abs_sub_comm y x
  have hf_abs : ∀ z : ℝ, |f z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg z]) zero_le_one
  have hf_hold : ∀ x y : ℝ, x ≠ y → |f x - f y| / |x - y| ^ σ ≤ 2 := fun x y hxy => by
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hp : 0 < |x - y| ^ σ := Real.rpow_pos_of_pos hpos σ
    rw [div_le_iff₀ hp]
    by_cases hd : |x - y| ≤ 1
    · have hpow : |x - y| ≤ |x - y| ^ σ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hσ₁
      exact (hf_lip x y).trans (hpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hpos.le σ) one_le_two))
    · have h1 : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (le_of_not_ge hd) hσ₀
      calc
        |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hf_abs x) (hf_abs y)
        _ = 2 := by norm_num
        _ = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * |x - y| ^ σ := by gcongr
  let prof : LineHolderProfile 0 σ :=
    LineHolderProfile.ofBounds (B := fun _ => 1) (H := 2) (contDiff_zero.mpr hf_cont)
      zero_le_two (fun j hj x => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        simpa only [iteratedDeriv_zero] using hf_abs x)
      (fun x y => by
        by_cases hxy : x = y
        · subst hxy
          simp only [sub_self, abs_zero]
          exact mul_nonneg zero_le_two (Real.rpow_nonneg le_rfl σ)
        · have h := (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) σ)).mp
            (hf_hold x y hxy)
          simpa only [iteratedDeriv_zero] using h)
  have hprof_eq : prof.onReal = f := rfl
  let supp : LineSupportedHolderProfile 0 σ (M + 1) :=
    ⟨prof, fun z hz => by
      rw [show prof.onReal z = f z from rfl]
      dsimp only [f]
      rw [max_eq_right]
      have hgt : 1 < |z| := by
        by_contra hle
        push Not at hle
        exact hz ⟨by linarith [abs_le.mp hle], by linarith [abs_le.mp hle]⟩
      linarith⟩
  refine ⟨⟨(0, 0, supp, 0), 0, fun hEq => ?_⟩⟩
  have h0 : supp.onReal 0 = (0 : LineSupportedHolderProfile 0 σ (M + 1)).onReal 0 :=
    congrArg (fun p : Prop01O2DataSpace σ M => p.2.2.1.onReal 0) hEq
  have h1 : f 0 = 0 := by
    change prof.onReal 0 = 0 at h0
    rwa [hprof_eq] at h0
  norm_num [f] at h1

end O2TensorSpace

/-! ## Section 2: Cylinder geometry, axisymmetric wall fields, and `L²` norms -/

section GeometryAndNorms

abbrev unitCylH : ℝ → ℝ := fun _ => 1

theorem unitCylH_contDiff (k : ℕ) : ContDiff ℝ (k : ℕ∞) unitCylH := contDiff_const

theorem unitCylH_radius (z : ℝ) : (9 / 10 : ℝ) ≤ unitCylH z ∧ unitCylH z ≤ 11 / 10 := by
  norm_num [unitCylH]

theorem unitCylH_slope (z : ℝ) : |deriv unitCylH z| ≤ 1 / 40 := by
  norm_num [unitCylH]

theorem unitCylH_curv (z : ℝ) : |unitCylH z * deriv (deriv unitCylH) z| ≤ 1 / 40 := by
  norm_num [unitCylH]

/-- Volume of `unitSlab unitCylH 1` is finite. -/
theorem unitSlab_one_volume_lt_top : volume (unitSlab unitCylH 1) < ⊤ := by
  have hsub : unitSlab unitCylH 1 ⊆ window unitCylH 1 := by
    intro x hx
    exact ⟨Ioo_subset_Icc_self (abs_lt.mp hx.1), hx.2⟩
  exact (measure_mono hsub).trans_lt
    (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
      zero_le_one).1

theorem unitSlab_one_volume_real_le {M : ℝ} (hM : 0 ≤ M) :
    volume.real (window unitCylH (M + 1)) ≤ 4 * (32 * Real.pi / 3) * (2 + M) := by
  have h := (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
    (by linarith : 0 ≤ M + 1)).2
  simpa only [show (1 : ℝ) + (M + 1) = 2 + M by ring] using h

/-- Axisymmetric vector field on `ℝ³` extending `(θ, z) ↦ g_r z • e_r(θ) + g_z z • e_z`. -/
def cylinderWallVector (g_r g_z : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![g_r (x 2) * x 0, g_r (x 2) * x 1, g_z (x 2)]

private theorem continuous_cylinderWallVector {g_r g_z : ℝ → ℝ}
    (hr : Continuous g_r) (hz : Continuous g_z) :
    Continuous (cylinderWallVector g_r g_z) := by
  unfold cylinderWallVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  have hcoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  fin_cases i
  · exact (hr.comp (hcoord 2)).mul (hcoord 0)
  · exact (hr.comp (hcoord 2)).mul (hcoord 1)
  · exact hz.comp (hcoord 2)

theorem cylinderWallVector_wallParam (g_r g_z : ℝ → ℝ) (θ z : ℝ) :
    cylinderWallVector g_r g_z (wallParam unitCylH θ z) =
      g_r z • radialUnit θ + g_z z • axialVector := by
  ext i
  fin_cases i <;>
    simp [cylinderWallVector, wallParam, unitCylH, radialUnit, axialVector]

theorem cylinderWallVector_wallPoint (g_r g_z : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    cylinderWallVector g_r g_z (wallPoint unitCylH θ z) =
      g_r z • WithLp.toLp 2 ![θ.cos, θ.sin, 0] + g_z z • axialVector := by
  have hpt : wallPoint unitCylH θ z = WithLp.toLp 2 ![θ.cos, θ.sin, z] := by
    ext i
    fin_cases i <;> simp [wallPoint, rotation_apply, meridianPoint, unitCylH]
  rw [hpt]
  ext i
  fin_cases i <;> simp [cylinderWallVector, axialVector]

theorem cylinderWallVector_rotation (g_r g_z : ℝ → ℝ) (φ : Real.Angle) (x : Cartesian) :
    cylinderWallVector g_r g_z (rotation φ x) = rotation φ (cylinderWallVector g_r g_z x) := by
  ext i
  fin_cases i <;> simp [cylinderWallVector, rotation_apply] <;> ring

theorem cylinderWallVector_reflection (g_r g_z : ℝ → ℝ) (x : Cartesian) :
    cylinderWallVector g_r g_z (reflection x) = reflection (cylinderWallVector g_r g_z x) := by
  ext i
  fin_cases i <;> simp [cylinderWallVector, reflection_apply]

theorem wallOrbitMean_cylinderWallVector (g_r g_z : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    wallOrbitMean unitCylH (cylinderWallVector g_r g_z) θ z =
      cylinderWallVector g_r g_z (wallPoint unitCylH θ z) := by
  have hrot_cancel (φ : Real.Angle) (v : Cartesian) : rotation (-φ) (rotation φ v) = v := by
    rw [← rotation_symm φ, LinearIsometryEquiv.symm_apply_apply]
  have href_cancel (v : Cartesian) : reflection (reflection v) = v :=
    reflection.left_inv v
  have hterm (φ : Real.Angle) :
      (1 / 2 : ℝ) •
        (rotation (-φ) (cylinderWallVector g_r g_z (rotation φ (wallPoint unitCylH θ z))) +
          reflection (rotation (-φ) (cylinderWallVector g_r g_z
            (rotation φ (reflection (wallPoint unitCylH θ z)))))) =
      cylinderWallVector g_r g_z (wallPoint unitCylH θ z) := by
    rw [cylinderWallVector_rotation, hrot_cancel,
      cylinderWallVector_rotation, cylinderWallVector_reflection, hrot_cancel, href_cancel,
      ← two_smul ℝ, smul_smul]
    norm_num
  unfold wallOrbitMean
  simp_rw [hterm]
  exact (integral_const (cylinderWallVector g_r g_z (wallPoint unitCylH θ z))).trans (by simp)

theorem polarTraction_cylinderWallVector (g_r g_z : ℝ → ℝ) (w : Transverse) :
    polarTraction unitCylH (cylinderWallVector g_r g_z) w =
      WithLp.toLp 2 ![g_r (w 1), 0, g_z (w 1)] := by
  rw [polarTraction, polarPullback]
  have hrot_cancel :
      rotation (-((w 0 : ℝ) : Real.Angle))
        (rotation ((w 0 : ℝ) : Real.Angle)
          (cylinderWallVector g_r g_z (meridianPoint (unitCylH (w 1)) (w 1)))) =
      cylinderWallVector g_r g_z (meridianPoint (unitCylH (w 1)) (w 1)) := by
    rw [← rotation_symm, LinearIsometryEquiv.symm_apply_apply]
  rw [show wallPoint unitCylH ((w 0 : ℝ) : Real.Angle) (w 1) =
    rotation ((w 0 : ℝ) : Real.Angle) (meridianPoint (unitCylH (w 1)) (w 1)) from rfl,
    cylinderWallVector_rotation, hrot_cancel]
  ext i
  fin_cases i <;> simp [cylinderWallVector, meridianPoint, unitCylH]

/-- `MemLp` on `Ω` for a function bounded on `S ⊆ Ω` (`μ S < ⊤`) and vanishing on `Ω \ S`. -/
theorem memLp_of_support_subset {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set X} (hΩMeas : MeasurableSet Ω) (hSMeas : MeasurableSet S) (hSSub : S ⊆ Ω)
    (hSFin : μ S < ⊤) {f : X → E} (hfMeas : AEStronglyMeasurable f (μ.restrict Ω))
    {B : ℝ} (hFBd : ∀ x ∈ Ω, ‖f x‖ ≤ B) (hFZero : ∀ x ∈ Ω, x ∉ S → f x = 0) :
    MemLp f 2 (μ.restrict Ω) := by
  have hSRestr : (μ.restrict Ω).restrict S = μ.restrict S := Measure.restrict_restrict_of_subset hSSub
  have heLpS : eLpNorm f 2 (μ.restrict S) ≤ μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := μ.restrict S) (C := B)
      ((ae_restrict_mem hSMeas).mono fun x hx => hFBd x (hSSub hx))
    refine hb.trans_eq ?_
    rw [Measure.restrict_apply' hSMeas, Set.univ_inter, ENNReal.toReal_ofNat, one_div, mul_comm]
  have hAE : f =ᵐ[μ.restrict Ω] S.indicator f := by
    refine (ae_restrict_mem hΩMeas).mono fun x hx => ?_
    by_cases hxS : x ∈ S
    · exact (indicator_of_mem hxS f).symm
    · rw [indicator_of_notMem hxS, hFZero x hx hxS]
  have heLpInd : eLpNorm (S.indicator f) 2 (μ.restrict Ω) = eLpNorm f 2 (μ.restrict S) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSMeas, hSRestr]
  have heLpF : eLpNorm f 2 (μ.restrict Ω) ≤ μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae hAE, heLpInd]
    exact heLpS
  exact ⟨hfMeas, heLpF.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSFin.ne) ENNReal.ofReal_lt_top)⟩

/-- `L²` norm bound on `Ω` for a function bounded on `S ⊆ Ω` (`μ S < ⊤`) and vanishing on `Ω \ S`. -/
theorem norm_toLp_le_of_support_subset {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set X} (hΩMeas : MeasurableSet Ω) (hSMeas : MeasurableSet S) (hSSub : S ⊆ Ω)
    (hSFin : μ S < ⊤) {f : X → E} (hMem : MemLp f 2 (μ.restrict Ω))
    {B : ℝ} (hB₀ : 0 ≤ B) (hFBd : ∀ x ∈ Ω, ‖f x‖ ≤ B) (hFZero : ∀ x ∈ Ω, x ∉ S → f x = 0) :
    ‖hMem.toLp f‖ ≤ Real.sqrt (μ.real S) * B := by
  have hSRestr : (μ.restrict Ω).restrict S = μ.restrict S := Measure.restrict_restrict_of_subset hSSub
  have heLpS : eLpNorm f 2 (μ.restrict S) ≤ μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := μ.restrict S) (C := B)
      ((ae_restrict_mem hSMeas).mono fun x hx => hFBd x (hSSub hx))
    refine hb.trans_eq ?_
    rw [Measure.restrict_apply' hSMeas, Set.univ_inter, ENNReal.toReal_ofNat, one_div, mul_comm]
  have hAE : f =ᵐ[μ.restrict Ω] S.indicator f := by
    refine (ae_restrict_mem hΩMeas).mono fun x hx => ?_
    by_cases hxS : x ∈ S
    · exact (indicator_of_mem hxS f).symm
    · rw [indicator_of_notMem hxS, hFZero x hx hxS]
  have heLpInd : eLpNorm (S.indicator f) 2 (μ.restrict Ω) = eLpNorm f 2 (μ.restrict S) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSMeas, hSRestr]
  have heLpF : eLpNorm f 2 (μ.restrict Ω) ≤ μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae hAE, heLpInd]
    exact heLpS
  have hFin : μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSFin.ne) ENNReal.ofReal_lt_top
  rw [Lp.norm_toLp]
  calc
    (eLpNorm f 2 (μ.restrict Ω)).toReal
        ≤ (μ S ^ (1 / 2 : ℝ) * ENNReal.ofReal B).toReal := ENNReal.toReal_mono hFin.ne heLpF
    _ = (μ S).toReal ^ (1 / 2 : ℝ) * B := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB₀]
    _ = Real.sqrt (μ.real S) * B := by
          rw [Measure.real_def, Real.sqrt_eq_rpow]

private theorem columnsPhi_memLp {σ M : ℝ} (hM : 0 ≤ M) (Φ : CylinderO2Tensor σ M) :
    MemLp (fun x : Cartesian => columns (Φ.1.1.toCartesian x)) 2 (volume.restrict (graphTube unitCylH)) := by
  let Ω := graphTube unitCylH
  let S := window unitCylH (M + 1)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter hΩ
  have hSFin : volume S < ⊤ :=
    (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
      (by linarith : 0 ≤ M + 1)).1
  have hMeas : AEStronglyMeasurable (fun x : Cartesian => columns (Φ.1.1.toCartesian x))
      (volume.restrict Ω) :=
    columns.continuous.comp_aestronglyMeasurable
      ((Φ.1.1.continuousOn_toCartesian.aestronglyMeasurable isClosed_cylinderClosure.measurableSet).mono_measure
        (Measure.restrict_mono_set volume (fun _ hx => subset_cylinderClosure_of_mem_tube hx)))
  refine memLp_of_support_subset hΩ hS (fun _ hx => hx.2) hSFin hMeas (B := ‖columns‖ * ‖Φ‖) ?_ ?_
  · intro x hx
    refine (columns.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    exact Φ.1.1.norm_apply_le ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
  · intro x hx hxS
    have hz : x 2 ∉ Icc (-(M + 1)) (M + 1) := fun hmem => hxS ⟨hmem, hx⟩
    have hphi : Φ.1.1.toCartesian x = 0 := by
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact Φ.1.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ hz
    simp [hphi]

/-- `L²` realization of `Φ : CylinderO2Tensor σ M` via `columns` on `cylinderTube`. -/
def columnsPhiLp {σ M : ℝ} (hM : 0 ≤ M) (Φ : CylinderO2Tensor σ M) :
    Lp Columns 2 (volume.restrict (graphTube unitCylH)) :=
  (columnsPhi_memLp hM Φ).toLp (fun x => columns (Φ.1.1.toCartesian x))

theorem norm_columnsPhiLp_le {σ M : ℝ} (hM : 0 ≤ M) (Φ : CylinderO2Tensor σ M) :
    ‖columnsPhiLp hM Φ‖ ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) * (‖columns‖ * ‖Φ‖) := by
  let Ω := graphTube unitCylH
  let S := window unitCylH (M + 1)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter hΩ
  have hSFin : volume S < ⊤ :=
    (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
      (by linarith : 0 ≤ M + 1)).1
  have hSpec := norm_toLp_le_of_support_subset hΩ hS (fun _ hx => hx.2) hSFin
    (columnsPhi_memLp hM Φ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun x hx => by
      refine (columns.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact Φ.1.1.norm_apply_le ⟨x, subset_cylinderClosure_of_mem_tube hx⟩)
    (fun x hx hxS => by
      have hz : x 2 ∉ Icc (-(M + 1)) (M + 1) := fun hmem => hxS ⟨hmem, hx⟩
      have hphi : Φ.1.1.toCartesian x = 0 := by
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
        exact Φ.1.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ hz
      simp [hphi])
  refine hSpec.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact Real.sqrt_le_sqrt (unitSlab_one_volume_real_le hM)

private theorem rotation_mem_cylinderTube_iff (θ : Real.Angle) {x : Cartesian} :
    rotation θ x ∈ graphTube unitCylH ↔ x ∈ graphTube unitCylH := by
  have hnorm : ‖(WithLp.toLp 2 ![(rotation θ x) 0, (rotation θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have htrig : θ.cos ^ 2 + θ.sin ^ 2 = 1 := by
      induction θ using Real.Angle.induction_on with
      | _ φ => simp [Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_sq_add_sin_sq]
    have h0 : (rotation θ x) 0 = θ.cos * x 0 - θ.sin * x 1 := by simp [rotation_apply]
    have h1 : (rotation θ x) 1 = θ.sin * x 0 + θ.cos * x 1 := by simp [rotation_apply]
    change ((rotation θ x) 0) ^ 2 + ((rotation θ x) 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    rw [h0, h1]
    calc
      (θ.cos * x 0 - θ.sin * x 1) ^ 2 + (θ.sin * x 0 + θ.cos * x 1) ^ 2
          = (θ.cos ^ 2 + θ.sin ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [htrig, one_mul]
  change ‖(WithLp.toLp 2 ![(rotation θ x) 0, (rotation θ x) 1] : Transverse)‖ < 1 ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1
  rw [hnorm]

private theorem reflection_mem_cylinderTube_iff {x : Cartesian} :
    reflection x ∈ graphTube unitCylH ↔ x ∈ graphTube unitCylH := by
  have hnorm : ‖(WithLp.toLp 2 ![(reflection x) 0, (reflection x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [reflection_apply]
  change ‖(WithLp.toLp 2 ![(reflection x) 0, (reflection x) 1] : Transverse)‖ < 1 ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1
  rw [hnorm]

private theorem qScalar_memLp {σ M : ℝ} (hM : 0 ≤ M) (q : CylinderO2Scalar σ M) :
    MemLp q.1.1.toCartesian 2 (volume.restrict (graphTube unitCylH)) := by
  let Ω := graphTube unitCylH
  let S := window unitCylH (M + 1)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter hΩ
  have hSFin : volume S < ⊤ :=
    (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
      (by linarith : 0 ≤ M + 1)).1
  have hMeas : AEStronglyMeasurable q.1.1.toCartesian (volume.restrict Ω) :=
    (q.1.1.continuousOn_toCartesian.aestronglyMeasurable isClosed_cylinderClosure.measurableSet).mono_measure
      (Measure.restrict_mono_set volume (fun _ hx => subset_cylinderClosure_of_mem_tube hx))
  refine memLp_of_support_subset hΩ hS (fun _ hx => hx.2) hSFin hMeas (B := ‖q‖) ?_ ?_
  · intro x hx
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    exact q.1.1.norm_apply_le ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
  · intro x hx hxS
    have hz : x 2 ∉ Icc (-(M + 1)) (M + 1) := fun hmem => hxS ⟨hmem, hx⟩
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    exact q.1.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ hz

/-- `L²` O(2)-invariant scalar realization of `q : CylinderO2Scalar σ M` on `cylinderTube`. -/
def qScalar {σ M : ℝ} (hM : 0 ≤ M) (q : CylinderO2Scalar σ M) :
    invariantScalars (continuous_const : Continuous unitCylH) :=
  let Ω := graphTube unitCylH
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  let hMem := qScalar_memLp hM q
  let qLp : ScalarLp Ω := hMem.toLp q.1.1.toCartesian
  ⟨qLp, (mem_invariantScalars_iff (continuous_const : Continuous unitCylH) qLp).2 ⟨fun θ => by
    have hpre : (rotation θ) ⁻¹' Ω = Ω := Set.ext fun _ => rotation_mem_cylinderTube_iff θ
    have hmp : MeasurePreserving (rotation θ) (volume.restrict Ω) (volume.restrict Ω) := by
      have h0 := (rotation θ).measurePreserving.restrict_preimage hΩ
      rwa [hpre] at h0
    have hAE₁ : (fun x => qLp (rotation θ x)) =ᵐ[volume.restrict Ω]
        fun x => q.1.1.toCartesian (rotation θ x) :=
      hmp.quasiMeasurePreserving.ae hMem.coeFn_toLp
    have hAE₂ : (fun x => q.1.1.toCartesian (rotation θ x)) =ᵐ[volume.restrict Ω] q.1.1.toCartesian := by
      refine (ae_restrict_mem hΩ).mono fun x hx => ?_
      have hx' : rotation θ x ∈ Ω := (rotation_mem_cylinderTube_iff θ).mpr hx
      dsimp only
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx'),
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      induction θ using Real.Angle.induction_on with
      | _ φ =>
        have hrot_eq : (rotation (φ : Real.Angle)) x = rotateCartesian φ x := rotation_real φ x
        have hrot_mem : rotateCartesian φ x ∈ cylinderClosure :=
          rotateCartesian_mem_cylinderClosure φ (subset_cylinderClosure_of_mem_tube hx)
        have hsub : (⟨(rotation (φ : Real.Angle)) x, subset_cylinderClosure_of_mem_tube hx'⟩ :
            ↥cylinderClosure) = ⟨rotateCartesian φ x, hrot_mem⟩ :=
          Subtype.ext hrot_eq
        rw [hsub]
        exact q.2.1 φ ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
    exact hAE₁.trans (hAE₂.trans hMem.coeFn_toLp.symm), by
    have hpre : reflection ⁻¹' Ω = Ω := Set.ext fun _ => reflection_mem_cylinderTube_iff
    have hmp : MeasurePreserving reflection (volume.restrict Ω) (volume.restrict Ω) := by
      have h0 := reflection.measurePreserving.restrict_preimage hΩ
      rwa [hpre] at h0
    have hAE₁ : (fun x => qLp (reflection x)) =ᵐ[volume.restrict Ω]
        fun x => q.1.1.toCartesian (reflection x) :=
      hmp.quasiMeasurePreserving.ae hMem.coeFn_toLp
    have hAE₂ : (fun x => q.1.1.toCartesian (reflection x)) =ᵐ[volume.restrict Ω] q.1.1.toCartesian := by
      refine (ae_restrict_mem hΩ).mono fun x hx => ?_
      have hx' : reflection x ∈ Ω := reflection_mem_cylinderTube_iff.mpr hx
      dsimp only
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx'),
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      have href_mem : WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ cylinderClosure :=
        reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hx)
      have hsub : (⟨reflection x, subset_cylinderClosure_of_mem_tube hx'⟩ : ↥cylinderClosure) =
          ⟨WithLp.toLp 2 ![x 0, -x 1, x 2], href_mem⟩ :=
        Subtype.ext (reflection_apply x)
      rw [hsub]
      exact q.2.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
    exact hAE₁.trans (hAE₂.trans hMem.coeFn_toLp.symm)⟩⟩

theorem norm_qScalar_le {σ M : ℝ} (hM : 0 ≤ M) (q : CylinderO2Scalar σ M) :
    ‖qScalar hM q‖ ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) * ‖q‖ := by
  let Ω := graphTube unitCylH
  let S := window unitCylH (M + 1)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter hΩ
  have hSFin : volume S < ⊤ :=
    (window_volume_bound (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2)
      (by linarith : 0 ≤ M + 1)).1
  have hSpec := norm_toLp_le_of_support_subset hΩ hS (fun _ hx => hx.2) hSFin
    (qScalar_memLp hM q) (norm_nonneg _)
    (fun x hx => by
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact q.1.1.norm_apply_le ⟨x, subset_cylinderClosure_of_mem_tube hx⟩)
    (fun x hx hxS => by
      have hz : x 2 ∉ Icc (-(M + 1)) (M + 1) := fun hmem => hxS ⟨hmem, hx⟩
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact q.1.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ hz)
  refine hSpec.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Real.sqrt_le_sqrt (unitSlab_one_volume_real_le hM)

theorem wallCutMeasure_unitCylH (J : Set ℝ) :
    wallCutMeasure unitCylH J =
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J) := by
  have hDens : (fun p : WallParameter => ENNReal.ofReal (wallDensity unitCylH p.1 p.2)) = 1 := by
    ext p
    have hd : wallDensity unitCylH p.1 p.2 = 1 := by
      rw [Prop01GraphBoundary.wallDensity_eq (by norm_num : (0 : ℝ) ≤ unitCylH p.2)]
      simp [unitCylH, normalFactor]
    simp [hd]
  rw [wallCutMeasure, graphWallMeasure, hDens, withDensity_one, wallParameters,
    show (Prod.snd ⁻¹' J : Set WallParameter) = (univ : Set ℝ) ×ˢ J from by ext p; simp]
  simpa only [Measure.restrict_univ] using
    (Measure.prod_restrict (s := univ) (t := J)
      (μ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) (ν := (volume : Measure ℝ))).symm

theorem wallCutMeasure_unitCylH_real {M : ℝ} (hM : 0 ≤ M) :
    (wallCutMeasure unitCylH (Icc (-M) M)).real univ = 4 * Real.pi * M := by
  rw [wallCutMeasure_unitCylH, Measure.real_def,
    show (univ : Set WallParameter) = univ ×ˢ univ from by ext p; simp,
    Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Icc, univ_inter, univ_inter,
    Real.volume_Ioc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem wallLpData_memLp {σ M : ℝ} (_hM : 0 ≤ M) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z : ZeroMeanLineSupportedHolder σ M) :
    MemLp (fun p : WallParameter =>
        cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2))
      2 ((graphWallMeasure unitCylH).restrict {p | p.2 ∈ Icc (-(M + 1)) (M + 1)}) := by
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have hfCont : Continuous (fun p : WallParameter =>
      cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2)) := by
    have hwp : Continuous (fun p : WallParameter => wallParam unitCylH p.1 p.2) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const.mul (Real.continuous_cos.comp continuous_fst)
      · exact continuous_const.mul (Real.continuous_sin.comp continuous_fst)
      · exact continuous_snd
    have hwv : Continuous (fun x : Cartesian =>
        WithLp.toLp 2 ![g_r.onReal (x 2) * x 0, g_r.onReal (x 2) * x 1, g_z.val.onReal (x 2)]) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun i => ?_
      have hcoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      fin_cases i
      · exact (g_r.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 0)
      · exact (g_r.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 1)
      · exact g_z.val.val.contDiff.continuous.comp (hcoord 2)
    exact hwv.comp hwp
  have hBd : ∀ p : WallParameter,
      ‖cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2)‖ ≤ ‖g_r‖ + ‖g_z‖ :=
    fun p => by
      have hwr := cylinderWallVector_wallParam g_r.onReal g_z.val.onReal p.1 p.2
      have hnorm_rad : ‖radialUnit p.1‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        change Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
        rw [Real.cos_sq_add_sin_sq]; norm_num
      have hnorm_ax : ‖axialVector‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        simp [axialVector]
      rw [hwr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hnorm_rad, hnorm_ax, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact add_le_add (g_r.val.abs_apply_le p.2) (g_z.val.val.abs_apply_le p.2)
  exact MemLp.of_bound (μ := ν) hfCont.aestronglyMeasurable (‖g_r‖ + ‖g_z‖)
    (Eventually.of_forall hBd)

/-- `WallLp` realization of `(g_r, g_z)` on `wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))`. -/
def wallLpData {σ M : ℝ} (hM : 0 ≤ M) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z : ZeroMeanLineSupportedHolder σ M) : WallLp unitCylH (M + 1) :=
  (wallLpData_memLp hM g_r g_z).toLp _

theorem wallLpData_ae {σ M : ℝ} (hM : 0 ≤ M) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z : ZeroMeanLineSupportedHolder σ M) :
    (wallLpData hM g_r g_z : WallParameter → Cartesian) =ᵐ[wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))]
      fun p => cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2) :=
  (wallLpData_memLp hM g_r g_z).coeFn_toLp

theorem norm_wallLpData_le {σ M : ℝ} (hM : 0 ≤ M) (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z : ZeroMeanLineSupportedHolder σ M) :
    ‖wallLpData hM g_r g_z‖ ≤ Real.sqrt (4 * Real.pi * (M + 1)) * (‖g_r‖ + ‖g_z‖) := by
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have hB : 0 ≤ ‖g_r‖ + ‖g_z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have heLp : eLpNorm (fun p : WallParameter =>
      cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2)) 2 ν ≤
      ν univ ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖g_r‖ + ‖g_z‖) := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := ν) (C := ‖g_r‖ + ‖g_z‖)
      (Eventually.of_forall fun p => by
        change ‖cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2)‖ ≤
          ‖g_r‖ + ‖g_z‖
        have hwr := cylinderWallVector_wallParam g_r.onReal g_z.val.onReal p.1 p.2
        have hnorm_rad : ‖radialUnit p.1‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three]
          change Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
          rw [Real.cos_sq_add_sin_sq]; norm_num
        have hnorm_ax : ‖axialVector‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three]
          simp [axialVector]
        rw [hwr]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, hnorm_rad, hnorm_ax, mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact add_le_add (g_r.val.abs_apply_le p.2) (g_z.val.val.abs_apply_le p.2))
    refine hb.trans_eq ?_
    rw [ENNReal.toReal_ofNat, one_div, mul_comm]
  rw [wallLpData, Lp.norm_toLp]
  have hFin : ν univ ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖g_r‖ + ‖g_z‖) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_lt_top ν univ).ne)
      ENNReal.ofReal_lt_top
  refine (ENNReal.toReal_mono hFin.ne heLp).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB,
    ← Measure.real_def, ← Real.sqrt_eq_rpow, wallCutMeasure_unitCylH_real (by linarith)]

theorem integral_wallLpData_axial_zero {σ M : ℝ} (hM : 0 ≤ M)
    (g_r : LineSupportedHolderProfile 0 σ (M + 1)) (g_z : ZeroMeanLineSupportedHolder σ M) :
    (∫ p : WallParameter, (wallLpData hM g_r g_z p) 2
      ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) = 0 := by
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have h1 : (∫ p : WallParameter, (wallLpData hM g_r g_z p) 2 ∂ν) =
      ∫ p : WallParameter, g_z.val.onReal p.2 ∂ν := by
    refine integral_congr_ae ((wallLpData_ae hM g_r g_z).mono fun p hp => ?_)
    dsimp only
    have hpi : (wallLpData hM g_r g_z p) 2 =
        (cylinderWallVector g_r.onReal g_z.val.onReal (wallParam unitCylH p.1 p.2)) 2 :=
      congrArg (fun v : Cartesian => v 2) hp
    rw [hpi, cylinderWallVector_wallParam]
    simp [radialUnit, axialVector]
  dsimp only [ν] at h1
  rw [h1, wallCutMeasure_unitCylH]
  let μθ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  let μz := (volume : Measure ℝ).restrict (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure μθ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let _ : IsFiniteMeasure μz := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hInt : Integrable (fun p : WallParameter => g_z.val.onReal p.2) (μθ.prod μz) :=
    (MemLp.of_bound (g_z.val.val.contDiff.continuous.comp continuous_snd).aestronglyMeasurable
      ‖g_z‖ (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact g_z.val.val.abs_apply_le p.2)).integrable one_le_two
  rw [MeasureTheory.integral_prod _ hInt]
  have hZeroZ : (∫ z in Icc (-(M + 1)) (M + 1), g_z.val.onReal z) = 0 := by
    have hInd : (Icc (-(M + 1)) (M + 1)).indicator g_z.val.onReal = g_z.val.onReal := by
      ext z
      by_cases hz : z ∈ Icc (-(M + 1)) (M + 1)
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, g_z.val.zero_of_not_mem hz]
    rw [← integral_indicator measurableSet_Icc, hInd]
    exact g_z.property
  simp only [integral_const, smul_eq_mul]
  exact mul_eq_zero_of_right _ hZeroZ

end GeometryAndNorms

/-! ## Section 3: Unique weak energy solution on `cylinderTube` and `IsTubeTest` extension -/

section WeakCylinderSolution

/-- A variational energy solution on `cylinderTube` for O(2)-symmetric data `y ∈ Prop01O2DataSpace σ M`. -/
structure CylinderWeakSolution {σ M : ℝ} (hM : 1 ≤ M) (y : Prop01O2DataSpace σ M) where
  u : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top
  p : invariantScalars (continuous_const : Continuous unitCylH)
  div_eq : divergenceLp (graphTube unitCylH) u.gradient = qScalar (by linarith : 0 ≤ M) y.2.1
  weak_rep : ∀ w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top,
    2 * ⟪strainCoordinates (graphTube unitCylH) u.gradient,
        strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ -
      ⟪(p : ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ =
      ∫ q : WallParameter,
        ⟪wallLpData (by linarith : 0 ≤ M) y.2.2.1 y.2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) -
      ⟪columnsPhiLp (by linarith : 0 ≤ M) y.1,
        columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ

/-- Uniform `(1 + M)^(3/2)` energy estimate for the weak Stokes solve on `cylinderTube`. -/
theorem exists_cylinderWeakSolution_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ M : ℝ} (hM : 1 ≤ M) (y : Prop01O2DataSpace σ M),
      ∃ s : CylinderWeakSolution hM y,
        ‖columns.compLpL 2 (volume.restrict (graphTube unitCylH)) s.u.gradient‖ + ‖s.p‖ ≤
          C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
  obtain ⟨C₀, hC₀, hSolve⟩ := exists_physical_weak_energy_solution
  let Cvol : ℝ := Real.sqrt (4 * (32 * Real.pi / 3))
  let Cwall : ℝ := Real.sqrt (4 * Real.pi)
  let C : ℝ := C₀ * (4 * Cwall + Real.sqrt 2 * Cvol * (‖columns‖ + 1))
  have hC₀_nonneg : 0 ≤ C₀ := hC₀
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro σ M hM y
  have hM0 : 0 ≤ M := by linarith
  have hM1 : 1 ≤ M + 1 := by linarith
  let Φ := y.1
  let q := y.2.1
  let g_r := y.2.2.1
  let g_z := y.2.2.2
  let G := wallLpData hM0 g_r g_z
  let Ψ := columnsPhiLp hM0 Φ
  let d := qScalar hM0 q
  obtain ⟨u, p, hDiv, hEq, hBd⟩ := hSolve (unitCylH_contDiff 2) unitCylH_radius unitCylH_slope
    unitCylH_curv unitSlab_one_volume_lt_top hM1 0 G Ψ d
  have hWeakRep : ∀ w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top,
      2 * ⟪strainCoordinates (graphTube unitCylH) u.gradient,
          strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ -
        ⟪(p : ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ =
        ∫ qp : WallParameter,
          ⟪G qp, radialTraceValue (wallJetOfRep w (M + 1)) qp⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) -
        ⟪Ψ, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ := by
    intro w
    simpa only [inner_zero_left, zero_add] using hEq w
  refine ⟨⟨u, p, hDiv, hWeakRep⟩, ?_⟩
  have h1M_pos : 0 < 1 + M := by linarith
  have h2M : 2 + M ≤ 2 * (1 + M) := by linarith
  have hM1_le : M + 1 ≤ 1 + M := by linarith
  have hG_norm : ‖G‖ ≤ Cwall * Real.sqrt (1 + M) * (2 * ‖y‖) := by
    have h1 := norm_wallLpData_le hM0 g_r g_z
    have hsqrt : Real.sqrt (4 * Real.pi * (M + 1)) ≤ Cwall * Real.sqrt (1 + M) := by
      rw [show 4 * Real.pi * (M + 1) = (4 * Real.pi) * (1 + M) by ring,
        Real.sqrt_mul (by linarith [Real.pi_pos])]
    have hy_gr : ‖g_r‖ ≤ ‖y‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hy_gz : ‖g_z‖ ≤ ‖y‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc
      ‖G‖ ≤ Real.sqrt (4 * Real.pi * (M + 1)) * (‖g_r‖ + ‖g_z‖) := h1
      _ ≤ (Cwall * Real.sqrt (1 + M)) * (2 * ‖y‖) :=
        mul_le_mul hsqrt (by linarith) (add_nonneg (norm_nonneg g_r) (norm_nonneg g_z))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hΨ_norm : ‖Ψ‖ ≤ Real.sqrt 2 * Cvol * ‖columns‖ * Real.sqrt (1 + M) * ‖y‖ := by
    have h1 := norm_columnsPhiLp_le hM0 Φ
    have hsqrt : Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) ≤
        Real.sqrt 2 * Cvol * Real.sqrt (1 + M) := by
      calc
        Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M))
            ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 * (1 + M))) := Real.sqrt_le_sqrt (by gcongr)
        _ = Real.sqrt (2 * ((4 * (32 * Real.pi / 3)) * (1 + M))) := by ring_nf
        _ = Real.sqrt 2 * Real.sqrt ((4 * (32 * Real.pi / 3)) * (1 + M)) :=
            Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (Cvol * Real.sqrt (1 + M)) := by
            rw [Real.sqrt_mul (by positivity)]
        _ = Real.sqrt 2 * Cvol * Real.sqrt (1 + M) := by ring
    have hy_Phi : ‖Φ‖ ≤ ‖y‖ := le_max_left _ _
    calc
      ‖Ψ‖ ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) * (‖columns‖ * ‖Φ‖) := h1
      _ ≤ (Real.sqrt 2 * Cvol * Real.sqrt (1 + M)) * (‖columns‖ * ‖y‖) :=
        mul_le_mul hsqrt (mul_le_mul_of_nonneg_left hy_Phi (norm_nonneg columns))
          (mul_nonneg (norm_nonneg columns) (norm_nonneg Φ)) (by positivity)
      _ = Real.sqrt 2 * Cvol * ‖columns‖ * Real.sqrt (1 + M) * ‖y‖ := by ring
  have hd_norm : ‖d‖ ≤ Real.sqrt 2 * Cvol * Real.sqrt (1 + M) * ‖y‖ := by
    have h1 := norm_qScalar_le hM0 q
    have hsqrt : Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) ≤
        Real.sqrt 2 * Cvol * Real.sqrt (1 + M) := by
      calc
        Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M))
            ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 * (1 + M))) := Real.sqrt_le_sqrt (by gcongr)
        _ = Real.sqrt (2 * ((4 * (32 * Real.pi / 3)) * (1 + M))) := by ring_nf
        _ = Real.sqrt 2 * Real.sqrt ((4 * (32 * Real.pi / 3)) * (1 + M)) :=
            Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (Cvol * Real.sqrt (1 + M)) := by
            rw [Real.sqrt_mul (by positivity)]
        _ = Real.sqrt 2 * Cvol * Real.sqrt (1 + M) := by ring
    have hy_q : ‖q‖ ≤ ‖y‖ := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖d‖ ≤ Real.sqrt (4 * (32 * Real.pi / 3) * (2 + M)) * ‖q‖ := h1
      _ ≤ (Real.sqrt 2 * Cvol * Real.sqrt (1 + M)) * ‖y‖ :=
        mul_le_mul hsqrt hy_q (norm_nonneg q) (by positivity)
      _ = Real.sqrt 2 * Cvol * Real.sqrt (1 + M) * ‖y‖ := by ring
  have hPow : (1 + M) * Real.sqrt (1 + M) = (1 + M) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1M_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hRoot_le : Real.sqrt (1 + M) ≤ (1 + M) ^ (3 / 2 : ℝ) := by
    calc
      Real.sqrt (1 + M) = 1 * Real.sqrt (1 + M) := (one_mul _).symm
      _ ≤ (1 + M) * Real.sqrt (1 + M) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = (1 + M) ^ (3 / 2 : ℝ) := hPow
  have hMain : (1 + (M + 1)) * (‖(0 : VelocityLp (window unitCylH (M + 1)))‖ + ‖G‖) + ‖d‖ + ‖Ψ‖ ≤
      (4 * Cwall + Real.sqrt 2 * Cvol * (‖columns‖ + 1)) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
    rw [norm_zero, zero_add]
    have h2M' : 1 + (M + 1) ≤ 2 * (1 + M) := by linarith
    have hTerm1 : (1 + (M + 1)) * ‖G‖ ≤ 4 * Cwall * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
      calc
        (1 + (M + 1)) * ‖G‖
            ≤ (2 * (1 + M)) * (Cwall * Real.sqrt (1 + M) * (2 * ‖y‖)) :=
              mul_le_mul h2M' hG_norm (norm_nonneg _) (by positivity)
        _ = 4 * Cwall * ((1 + M) * Real.sqrt (1 + M)) * ‖y‖ := by ring
        _ = 4 * Cwall * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by rw [hPow]
    have hTerm2 : ‖d‖ + ‖Ψ‖ ≤ Real.sqrt 2 * Cvol * (‖columns‖ + 1) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
      calc
        ‖d‖ + ‖Ψ‖
            ≤ Real.sqrt 2 * Cvol * Real.sqrt (1 + M) * ‖y‖ +
                Real.sqrt 2 * Cvol * ‖columns‖ * Real.sqrt (1 + M) * ‖y‖ := add_le_add hd_norm hΨ_norm
        _ = Real.sqrt 2 * Cvol * (‖columns‖ + 1) * Real.sqrt (1 + M) * ‖y‖ := by ring
        _ ≤ Real.sqrt 2 * Cvol * (‖columns‖ + 1) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hRoot_le (by positivity)
    linarith
  refine hBd.trans ?_
  calc
    C₀ * ((1 + (M + 1)) * (‖(0 : VelocityLp (window unitCylH (M + 1)))‖ + ‖G‖) + ‖d‖ + ‖Ψ‖)
        ≤ C₀ * ((4 * Cwall + Real.sqrt 2 * Cvol * (‖columns‖ + 1)) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hMain hC₀_nonneg
    _ = C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by dsimp only [C]; ring

set_option maxHeartbeats 800000 in
/-- Uniqueness of `(u.gradient, p)` among variational `CylinderWeakSolution`s for the same data `y`. -/
theorem cylinderWeakSolution_unique {σ M : ℝ} (hM : 1 ≤ M) {y : Prop01O2DataSpace σ M}
    (s₁ s₂ : CylinderWeakSolution hM y) :
    s₁.u.gradient = s₂.u.gradient ∧ s₁.p = s₂.p := by
  let Ω := graphTube unitCylH
  let u₀ : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top :=
    s₁.u.add (s₂.u.smul (-1))
  let p₀ : invariantScalars (continuous_const : Continuous unitCylH) := s₁.p - s₂.p
  have hu₀_grad : u₀.gradient = s₁.u.gradient - s₂.u.gradient := by
    change s₁.u.gradient + (-1 : ℝ) • s₂.u.gradient = s₁.u.gradient - s₂.u.gradient
    rw [neg_one_smul, sub_eq_add_neg]
  have hDiv₀ : divergenceLp Ω u₀.gradient = 0 := by
    rw [hu₀_grad, map_sub, s₁.div_eq, s₂.div_eq, sub_self]
  have hWeak₀ : ∀ w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top,
      2 * ⟪strainCoordinates Ω u₀.gradient, strainCoordinates Ω w.gradient⟫_ℝ -
        ⟪(p₀ : ScalarLp Ω), divergenceLp Ω w.gradient⟫_ℝ = 0 := by
    intro w
    have hp₀_val : (p₀ : ScalarLp Ω) = (s₁.p : ScalarLp Ω) - (s₂.p : ScalarLp Ω) := rfl
    rw [hu₀_grad, hp₀_val, map_sub, inner_sub_left, inner_sub_left]
    have h1 := s₁.weak_rep w
    have h2 := s₂.weak_rep w
    linarith
  have hStrain0 : strainCoordinates Ω u₀.gradient = 0 := by
    have hw := hWeak₀ u₀
    rw [hDiv₀, inner_zero_right, sub_zero, real_inner_self_eq_norm_sq] at hw
    have hnorm : ‖strainCoordinates Ω u₀.gradient‖ = 0 := by nlinarith [norm_nonneg (strainCoordinates Ω u₀.gradient)]
    exact norm_eq_zero.mp hnorm
  obtain ⟨B, hB, hKorn⟩ := exists_physicalSlabKornEstimates
  have hK : _ := hKorn unitCylH (unitCylH_contDiff 2) unitSlab_one_volume_lt_top unitCylH_radius
    unitCylH_slope unitCylH_curv
  have hCol_norm : ‖columns.compLpL 2 (volume.restrict Ω) u₀.gradient‖ = 0 := by
    have hle := norm_global_gradient_le (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) hB hK u₀
    rw [hStrain0, norm_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hCol_zero : columns.compLpL 2 (volume.restrict Ω) u₀.gradient = 0 :=
    norm_eq_zero.mp hCol_norm
  have hGrad_zero : u₀.gradient = 0 := by
    apply Lp.ext
    have h1 := columns.coeFn_compLpL u₀.gradient
    have h2 : (columns.compLpL 2 (volume.restrict Ω) u₀.gradient : Cartesian → Columns) =ᵐ[volume.restrict Ω] 0 := by
      rw [hCol_zero]
      exact Lp.coeFn_zero Columns 2 (volume.restrict Ω)
    have h3 : ((0 : GradientLp Ω) : Cartesian → Tensor) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero Tensor 2 (volume.restrict Ω)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hcx : columns (u₀.gradient x) = 0 := by
      change (columns.compLpL 2 (volume.restrict Ω) u₀.gradient) x = 0 at hx2
      rw [hx1] at hx2
      exact hx2
    rw [hx3]
    exact columns_injective (hcx.trans (map_zero columns).symm)
  have hGrad_eq : s₁.u.gradient = s₂.u.gradient := sub_eq_zero.mp (hu₀_grad ▸ hGrad_zero)
  have hp_zero : p₀ = 0 := by
    have hDivInv : ∀ s : strainSubmodule Ω (tubeConstraints unitCylH continuous_const unitSlab_one_volume_lt_top),
        energyDivergence Ω (tubeConstraints unitCylH continuous_const unitSlab_one_volume_lt_top) s ∈
          invariantScalars (continuous_const : Continuous unitCylH) :=
      Lemma03DivergenceInvariance.energyDivergence_mem_invariantScalars continuous_const
        unitSlab_one_volume_lt_top
    obtain ⟨_, _, hLift⟩ := exists_uniform_invariantDivergenceLift
    obtain ⟨E, hERight, _⟩ := hLift (unitCylH_contDiff 1) unitCylH_radius unitCylH_slope
      unitSlab_one_volume_lt_top hDivInv
    obtain ⟨w, hw_eq⟩ := (E p₀).property
    have hdiv_w : divergenceLp Ω w.gradient = (p₀ : ScalarLp Ω) := by
      have h1 : invariantDivergence continuous_const hDivInv (E p₀) = p₀ := hERight p₀
      have hw' : energyStrain w = E p₀ := Subtype.ext hw_eq
      rw [← hw'] at h1
      have h2 := congrArg Subtype.val h1
      change energyDivergence Ω (tubeConstraints unitCylH continuous_const unitSlab_one_volume_lt_top)
        (energyStrain w) = (p₀ : ScalarLp Ω) at h2
      rwa [energyDivergence_energyStrain] at h2
    have hw0 := hWeak₀ w
    rw [hGrad_zero, map_zero, inner_zero_left, mul_zero, zero_sub, hdiv_w, real_inner_self_eq_norm_sq,
      neg_eq_zero] at hw0
    have hnorm : ‖(p₀ : ScalarLp Ω)‖ = 0 := by nlinarith [norm_nonneg (p₀ : ScalarLp Ω)]
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  exact ⟨hGrad_eq, sub_eq_zero.mp hp_zero⟩

private theorem isTubeTest_memLp_cyl {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    MemLp φ 2 (volume.restrict (graphTube unitCylH)) ∧
      MemLp (fderiv ℝ φ) 2 (volume.restrict (graphTube unitCylH)) := by
  obtain ⟨hφC1, Mφ, hφSupp⟩ := hφ
  let M' := max Mφ 0 + 1
  have hM'_pos : 0 ≤ M' := by dsimp only [M']; positivity
  let J : Set ℝ := Icc (-M') M'
  let P : Set Cartesian := (fun x : Cartesian => x 2) ⁻¹' J
  have hPMeas : MeasurableSet P :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  have hRestr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Cartesian → E) (hfCont : Continuous f)
      (hfZero : ∀ x : Cartesian, x 2 ∉ J → f x = 0) :
      MemLp f 2 (volume.restrict (graphTube unitCylH)) := by
    have hMemSlab : MemLp f 2 (volume.restrict (rampSlab unitCylH J)) :=
      memLp_continuous_on_boundedSlab (continuous_const : Continuous unitCylH).measurable
        hM'_pos (fun z => (unitCylH_radius z).2) hfCont
    have hIndEq : f = P.indicator f := by
      funext x
      by_cases hxP : x ∈ P
      · rw [indicator_of_mem hxP]
      · rw [indicator_of_notMem hxP, hfZero x hxP]
    have hRestrP : (volume.restrict (graphTube unitCylH)).restrict P =
        volume.restrict (rampSlab unitCylH J) := by
      rw [Measure.restrict_restrict hPMeas, show P ∩ graphTube unitCylH = rampSlab unitCylH J from rfl]
    have heLp : eLpNorm (P.indicator f) 2 (volume.restrict (graphTube unitCylH)) =
        eLpNorm f 2 (volume.restrict (rampSlab unitCylH J)) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hPMeas, hRestrP]
    refine ⟨hfCont.aestronglyMeasurable, ?_⟩
    rw [hIndEq, heLp]
    exact hMemSlab.eLpNorm_lt_top
  refine ⟨hRestr φ hφC1.continuous fun x hx => hφSupp x (by
    by_contra hlt
    rw [not_le] at hlt
    exact hx (abs_le.mp (hlt.le.trans (by dsimp only [M']; linarith [le_max_left Mφ 0])))),
    hRestr (fderiv ℝ φ) (hφC1.continuous_fderiv one_ne_zero) fun x hx => by
      have hx_open : x ∈ {y : Cartesian | Mφ < |y 2|} := by
        by_contra hle
        rw [mem_ofPred_eq, not_lt] at hle
        exact hx (abs_le.mp (hle.trans (by dsimp only [M']; linarith [le_max_left Mφ 0])))
      have hOpen : IsOpen {y : Cartesian | Mφ < |y 2|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
      have hEv : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hOpen.mem_nhds hx_open] with y hy
        exact hφSupp y hy.le
      rw [hEv.fderiv_eq]
      simp⟩

private theorem weakDerivative_const_eq_zero_ae_cyl {c : Cartesian}
    {B : Cartesian → Tensor} (hWeak : WeakDerivative volume (graphTube unitCylH) (fun _ => c) B)
    (hLoc : ∀ a b : ℝ, MemLp B 2 (volume.restrict (rampSlab unitCylH (Icc a b)))) :
    B =ᵐ[volume.restrict (graphTube unitCylH)] 0 := by
  have hConstWeak : WeakDerivative volume (graphTube unitCylH) (fun _ => c) 0 :=
    weakDerivative_congr (weakDerivative_fderiv (contDiff_const : ContDiff ℝ 1 fun _ : Cartesian => c))
      EventuallyEq.rfl (Eventually.of_forall fun _ => by simp)
  have hZeroWeak : WeakDerivative volume (graphTube unitCylH) (fun _ => (0 : Cartesian)) B := by
    intro e ψ hψ hc hs
    have h1 := hWeak e ψ hψ hc hs
    have h2 := hConstWeak e ψ hψ hc hs
    have h2' : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • c) = 0 := by
      change (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • c) =
          -∫ y in graphTube unitCylH, ψ y • (0 : Cartesian) at h2
      simpa only [smul_zero, integral_zero, neg_zero] using h2
    simp only [smul_zero, integral_zero]
    exact h2'.symm.trans h1
  have hDirZero (e : Cartesian) : (fun x => B x e) =ᵐ[volume.restrict (graphTube unitCylH)] 0 := by
    have hCut (n : ℕ) :
        (fun x => B x e) =ᵐ[volume.restrict (rampSlab unitCylH (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)))] 0 := by
      let U := rampSlab unitCylH (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      have hUOpen : IsOpen U :=
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_graphTube continuous_const)
      have hUSub : U ⊆ rampSlab unitCylH (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := fun _ hx =>
        ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
      have hMemU : MemLp (fun x => B x e) 2 (volume.restrict U) :=
        ((ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp'
          (hLoc (-((n : ℝ) + 1)) ((n : ℝ) + 1))).mono_measure
          (Measure.restrict_mono_set volume hUSub)
      have hIntLoc : LocallyIntegrableOn (fun x => B x e) U volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (hMemU.locallyIntegrable (by norm_num))
      have hAe : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ U → B x e = 0 := by
        refine hUOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hIntLoc fun ψ hψ hψK hψU => ?_
        have hUSubG : U ⊆ graphTube unitCylH := fun _ hx => hx.2
        have hWeakU := hZeroWeak e ψ (hψ.of_le le_rfl) hψK (hψU.trans hUSubG)
        have hLeftZero : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • (0 : Cartesian)) = 0 := by simp
        rw [hLeftZero, eq_comm, neg_eq_zero] at hWeakU
        have hCompl : ∀ x ∉ graphTube unitCylH, ψ x • B x e = 0 := fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hxt => hx (hUSubG (hψU hxt))), zero_smul]
        rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hCompl] at hWeakU
      exact (ae_restrict_iff' hUOpen.measurableSet).2 hAe
    have hUnion : (⋃ n : ℕ, rampSlab unitCylH (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))) =
        graphTube unitCylH := by
      ext x
      simp only [mem_iUnion, rampSlab, mem_Ioo]
      constructor
      · rintro ⟨_, _, hx⟩; exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt |x 2|
        exact ⟨n, ⟨by linarith [neg_abs_le (x 2)], by linarith [le_abs_self (x 2)]⟩, hx⟩
    rw [← hUnion]
    exact (ae_restrict_iUnion_iff (fun n : ℕ => rampSlab unitCylH (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)))
      (fun x => B x e = 0)).2 hCut
  filter_upwards [hDirZero (EuclideanSpace.single 0 1), hDirZero (EuclideanSpace.single 1 1),
    hDirZero (EuclideanSpace.single 2 1)] with x hx0 hx1 hx2
  ext v
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul, show B x (EuclideanSpace.single 0 1) = 0 from hx0,
    show B x (EuclideanSpace.single 1 1) = 0 from hx1,
    show B x (EuclideanSpace.single 2 1) = 0 from hx2]

set_option maxHeartbeats 800000 in
/-- Any `CylinderWeakSolution` satisfies the full weak momentum identity against ALL
`WindowSetting.IsTubeTest` functions (not merely axisymmetric ones), using O(2)-averaging. -/
theorem cylinderWeakSolution_weak_tubeTest {σ M : ℝ} (hM : 1 ≤ M) {y : Prop01O2DataSpace σ M}
    (s : CylinderWeakSolution hM y) {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    (∫ x in graphTube unitCylH,
      frobeniusPairing (stress 1 ((s.p : ScalarLp (graphTube unitCylH)) x) (s.u.gradient x) +
        (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x) (fderiv ℝ φ x)) =
      ∫ q : WallParameter,
        ⟪wallLpData (by linarith : 0 ≤ M) y.2.2.1 y.2.2.2 q,
          φ (wallParam unitCylH q.1 q.2)⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) := by
  let Ω := graphTube unitCylH
  let μ := volume.restrict Ω
  let ΦSupp : CylinderSupportedHolder σ M Tensor := y.1.1
  let ΦCart : Cartesian → Tensor := ΦSupp.val.toCartesian
  have hM0 : 0 ≤ M := by linarith
  have hM1_nonneg : 0 ≤ M + 1 := by linarith
  have hc : Continuous unitCylH := continuous_const
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ unitCylH z := (unitCylH_radius z).1
  have hUp (z : ℝ) : unitCylH z ≤ 11 / 10 := (unitCylH_radius z).2
  have hCuts (n : ℕ) : volume (unitSlab unitCylH ((n : ℝ) + 1)) < (⊤ : ℝ≥0∞) :=
    unitSlab_measure_lt_top_of_bounded_height (by positivity) (show (0 : ℝ) ≤ 11 / 10 by norm_num) hUp
  obtain ⟨hφMem, hGradφMem⟩ := isTubeTest_memLp_cyl hφ
  let D : GradientLp Ω := hGradφMem.toLp (fderiv ℝ φ)
  let D_avg : GradientLp Ω := tensorAverageCLM hc hCuts D
  have hφC1 : ContDiff ℝ 1 φ := hφ.1
  have hWeakφ : WeakDerivative volume Ω φ D :=
    weakDerivative_congr (weakDerivative_fderiv hφC1) EventuallyEq.rfl hGradφMem.coeFn_toLp.symm
  have hAvgMem : MemLp (orthogonalAverage φ) 2 μ := memLp_orthogonalAverage_tube hc hφMem
  have hAvgWeak : WeakDerivative volume Ω (orthogonalAverage φ) D_avg :=
    weakDerivative_congr (weakDerivative_orthogonalAverage_tube hc hCuts hφMem hWeakφ)
      EventuallyEq.rfl (tensorAverageCLM_ae hc hCuts D).symm
  have hAvgC1 : ContDiff ℝ 1 (orthogonalAverage φ) := contDiff_one_orthogonalAverage hφC1
  have hClassWeak : WeakDerivative volume Ω (orthogonalAverage φ) (fderiv ℝ (orthogonalAverage φ)) :=
    weakDerivative_fderiv hAvgC1
  have hDiffWeak : WeakDerivative volume Ω (fun _ => (0 : Cartesian))
      (fun x => D_avg x - fderiv ℝ (orthogonalAverage φ) x) := by
    intro e ψ hψ hcK hs
    have h1 := hAvgWeak e ψ hψ hcK hs
    have h2 := hClassWeak e ψ hψ hcK hs
    have hEqInt : (∫ x in Ω, ψ x • D_avg x e) =
        ∫ x in Ω, ψ x • fderiv ℝ (orthogonalAverage φ) x e := neg_injective (h1.symm.trans h2)
    obtain ⟨R, hR⟩ := hcK.isBounded.subset_closedBall 0
    let B := Ω ∩ Metric.closedBall (0 : Cartesian) (max R 0)
    have hΩMeas : MeasurableSet Ω := (isOpen_graphTube hc).measurableSet
    have hBMeas : MeasurableSet B := hΩMeas.inter measurableSet_closedBall
    have hSubS : tsupport ψ ⊆ B := fun x hx =>
      ⟨hs hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _))⟩
    have hFinB : volume B < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) Metric.isBounded_closedBall.measure_lt_top
    obtain ⟨C, hC⟩ := hcK.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hPsiBd : ∀ x ∈ Ω, ‖ψ x‖ ≤ max C 0 := fun x _ => by
      by_cases hx : x ∈ tsupport ψ
      · exact (hC x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    have hPsiMem : MemLp ψ 2 μ :=
      memLp_of_support_subset hΩMeas hBMeas inter_subset_left hFinB hψ.continuous.aestronglyMeasurable
        hPsiBd (fun x _ hxB => image_eq_zero_of_notMem_tsupport (fun h => hxB (hSubS h)))
    have hD1Mem : MemLp (fun x => D_avg x e) 2 μ :=
      (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' (Lp.memLp D_avg)
    have hInt1 : Integrable (fun x => ψ x • D_avg x e) μ := by
      have hIntNorm : Integrable (fun x => ‖ψ x‖ * ‖D_avg x e‖) μ :=
        hPsiMem.norm.integrable_mul hD1Mem.norm
      refine Integrable.mono hIntNorm
        (hψ.continuous.aestronglyMeasurable.smul hD1Mem.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have hCont2 : Continuous (fun x => ψ x • fderiv ℝ (orthogonalAverage φ) x e) :=
      hψ.continuous.smul ((hAvgC1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hc2 : HasCompactSupport (fun x => ψ x • fderiv ℝ (orthogonalAverage φ) x e) :=
      HasCompactSupport.of_support_subset_isCompact hcK fun x hx => by
        by_contra hnot
        exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul])
    have hInt2 : Integrable (fun x => ψ x • fderiv ℝ (orthogonalAverage φ) x e) μ :=
      (hCont2.integrable_of_hasCompactSupport hc2).restrict
    simp only [smul_zero, integral_zero]
    rw [← sub_eq_zero, ← integral_sub hInt1 hInt2] at hEqInt
    have hNeg := congrArg Neg.neg hEqInt.symm
    rw [neg_zero] at hNeg
    simpa only [Pi.sub_apply, sub_apply, smul_sub] using hNeg
  have hDiffLoc (a b : ℝ) : MemLp (fun x => D_avg x - fderiv ℝ (orthogonalAverage φ) x) 2
      (volume.restrict (rampSlab unitCylH (Icc a b))) := by
    have hD1 : MemLp D_avg 2 (volume.restrict (rampSlab unitCylH (Icc a b))) :=
      (Lp.memLp D_avg).mono_measure (Measure.restrict_mono_set volume fun _ hx => hx.2)
    have hSub : rampSlab unitCylH (Icc a b) ⊆
        rampSlab unitCylH (Icc (-(max |a| |b| + 1)) (max |a| |b| + 1)) := by
      intro x hx
      exact ⟨⟨by linarith [hx.1.1, neg_le_abs a, le_max_left (|a|) (|b|)],
        by linarith [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩, hx.2⟩
    have hD2 : MemLp (fderiv ℝ (orthogonalAverage φ)) 2
        (volume.restrict (rampSlab unitCylH (Icc a b))) :=
      (memLp_continuous_on_boundedSlab hc.measurable (by positivity : (0 : ℝ) ≤ max |a| |b| + 1)
        hUp (hAvgC1.continuous_fderiv one_ne_zero)).mono_measure (Measure.restrict_mono_set volume hSub)
    exact hD1.sub hD2
  have hD_avg_eq : (D_avg : Cartesian → Tensor) =ᵐ[μ] fderiv ℝ (orthogonalAverage φ) := by
    filter_upwards [weakDerivative_const_eq_zero_ae_cyl hDiffWeak hDiffLoc] with x hx
    exact sub_eq_zero.mp hx
  have hBodyZero : (∫ x in window unitCylH (M + 1),
      (0 : VelocityLp (window unitCylH (M + 1))) x 2) = 0 := by
    have hAE := (Lp.coeFn_zero Cartesian 2 (volume.restrict (window unitCylH (M + 1)))).mono
      fun x hx => congrArg (fun v : Cartesian => v 2) hx
    rw [integral_congr_ae hAE]
    simp
  have hCompatible : (∫ x in window unitCylH (M + 1),
      (0 : VelocityLp (window unitCylH (M + 1))) x 2) +
      (∫ q, (wallLpData hM0 y.2.2.1 y.2.2.2) q 2
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) = 0 := by
    rw [hBodyZero, zero_add]
    exact integral_wallLpData_axial_zero hM0 y.2.2.1 y.2.2.2
  have hEqW (w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top) :
      2 * ⟪strainCoordinates Ω s.u.gradient, strainCoordinates Ω w.gradient⟫_ℝ -
        ⟪(s.p : ScalarLp Ω), divergenceLp Ω w.gradient⟫_ℝ =
        ⟪(0 : VelocityLp (window unitCylH (M + 1))), (memLp_window w (M + 1)).toLp w.velocity⟫_ℝ +
          (∫ q, ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
            ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) -
          ⟪columnsPhiLp hM0 y.1, columns.compLpL 2 μ w.gradient⟫_ℝ := by
    rw [inner_zero_left, zero_add]
    exact s.weak_rep w
  have hId := physical_weak_identity_on_equivariant_tests (unitCylH_contDiff 1) hLo hUp unitCylH_slope
    hM1_nonneg s.u (s.p : ScalarLp Ω) 0 (wallLpData hM0 y.2.2.1 y.2.2.2) (columnsPhiLp hM0 y.1)
    hCompatible hEqW hAvgMem hAvgWeak
    (fun θ => Eventually.of_forall (orthogonalAverage_rotation φ θ))
    (Eventually.of_forall (orthogonalAverage_reflection φ))
  rw [inner_zero_left, zero_add] at hId
  have hPhi_mem : MemLp ΦCart 2 μ := by
    let S := window unitCylH (M + 1)
    have hΩ : MeasurableSet Ω := (isOpen_graphTube hc).measurableSet
    have hS : MeasurableSet S :=
      (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter hΩ
    have hSFin : volume S < ⊤ :=
      (window_volume_bound hLo hUp hM1_nonneg).1
    have hMeas : AEStronglyMeasurable ΦCart μ :=
      (ΦSupp.val.continuousOn_toCartesian.aestronglyMeasurable isClosed_cylinderClosure.measurableSet).mono_measure
        (Measure.restrict_mono_set volume (fun _ hx => subset_cylinderClosure_of_mem_tube hx))
    refine memLp_of_support_subset hΩ hS (fun _ hx => hx.2) hSFin hMeas (B := ‖y.1‖) ?_ ?_
    · intro x hx
      dsimp only [ΦCart]
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact ΦSupp.val.norm_apply_le ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
    · intro x hx hxS
      have hz : x 2 ∉ Icc (-(M + 1)) (M + 1) := fun hmem => hxS ⟨hmem, hx⟩
      dsimp only [ΦCart]
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      exact ΦSupp.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ hz
  have hPhi_rot (θ : Real.Angle) :
      (fun x => tensorConjugation (rotation θ) (ΦCart (rotation θ x))) =ᵐ[μ] ΦCart := by
    refine (ae_restrict_mem (isOpen_graphTube hc).measurableSet).mono fun x hx => ?_
    have hx' : rotation θ x ∈ Ω := (rotation_mem_cylinderTube_iff θ).mpr hx
    dsimp only [ΦCart]
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx'),
      CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    induction θ using Real.Angle.induction_on with
    | _ α =>
      have hrot_mem : rotateCartesian α x ∈ cylinderClosure :=
        rotateCartesian_mem_cylinderClosure α (subset_cylinderClosure_of_mem_tube hx)
      have hsub : (⟨(rotation (α : Real.Angle)) x, subset_cylinderClosure_of_mem_tube hx'⟩ :
          ↥cylinderClosure) = ⟨rotateCartesian α x, hrot_mem⟩ :=
        Subtype.ext (rotation_real α x)
      rw [hsub]
      exact y.1.2.1 α ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
  have hPhi_ref :
      (fun x => tensorConjugation reflection (ΦCart (reflection x))) =ᵐ[μ] ΦCart := by
    refine (ae_restrict_mem (isOpen_graphTube hc).measurableSet).mono fun x hx => ?_
    have hx' : reflection x ∈ Ω := reflection_mem_cylinderTube_iff.mpr hx
    dsimp only [ΦCart]
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx'),
      CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    have href_mem : WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ cylinderClosure :=
      reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hx)
    have hsub : (⟨reflection x, subset_cylinderClosure_of_mem_tube hx'⟩ : ↥cylinderClosure) =
        ⟨WithLp.toLp 2 ![x 0, -x 1, x 2], href_mem⟩ :=
      Subtype.ext (reflection_apply x)
    rw [hsub]
    exact y.1.2.2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩
  have hStressAvg : (∫ x in Ω, frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x))
        (D_avg x)) =
      ∫ x in Ω, frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x)) (D x) :=
    integral_stress_tensorAverageCLM_eq hc unitSlab_one_volume_lt_top hCuts s.u s.p D
  have hPhiAvg : (∫ x in Ω, frobeniusPairing (ΦCart x) (D_avg x)) =
      ∫ x in Ω, frobeniusPairing (ΦCart x) (D x) :=
    integral_pairing_tensorAverageCLM_eq hc hCuts D hPhi_mem hPhi_rot hPhi_ref
  have hColsPhi : ⟪columnsPhiLp hM0 y.1, columns.compLpL 2 μ D_avg⟫_ℝ =
      ∫ x in Ω, frobeniusPairing (ΦCart x) (D_avg x) := by
    have h1 : columnsPhiLp hM0 y.1 = (columns.comp_memLp' hPhi_mem).toLp (fun x => columns (ΦCart x)) := rfl
    have h2 : columns.compLpL 2 μ D_avg = (columns.comp_memLp' (Lp.memLp D_avg)).toLp (fun x => columns (D_avg x)) := by
      apply Lp.ext
      filter_upwards [columns.coeFn_compLpL D_avg, (columns.comp_memLp' (Lp.memLp D_avg)).coeFn_toLp] with x hx1 hx2
      exact hx1.trans hx2.symm
    rw [h1, h2]
    exact inner_toLp_columns (columns.comp_memLp' hPhi_mem) (columns.comp_memLp' (Lp.memLp D_avg))
  have hStressD : MemLp (fun x => stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x)) 2 μ :=
    AppB.Lemma01StressAction.memLp_stress (η := 1) (Lp.memLp s.u.gradient)
      (Lp.memLp (s.p : ScalarLp Ω))
  have hInt1 : Integrable (fun x => frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x))
      (fderiv ℝ φ x)) μ :=
    integrable_frobeniusPairing hStressD hGradφMem
  have hInt2 : Integrable (fun x => frobeniusPairing (ΦCart x) (fderiv ℝ φ x)) μ :=
    integrable_frobeniusPairing hPhi_mem hGradφMem
  have hLHS : (∫ x in Ω, frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x) +
      ΦCart x) (fderiv ℝ φ x)) =
      (2 * ⟪strainCoordinates Ω s.u.gradient, strainCoordinates Ω D_avg⟫_ℝ -
        ⟪(s.p : ScalarLp Ω), divergenceLp Ω D_avg⟫_ℝ) +
        ⟪columnsPhiLp hM0 y.1, columns.compLpL 2 μ D_avg⟫_ℝ := by
    have hAdd (x : Cartesian) :
        frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x) + ΦCart x)
          (fderiv ℝ φ x) =
        frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x)) (fderiv ℝ φ x) +
          frobeniusPairing (ΦCart x) (fderiv ℝ φ x) := by
      simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]
    simp_rw [hAdd]
    rw [integral_add hInt1 hInt2]
    have hS' : (∫ x in Ω, frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x))
        (fderiv ℝ φ x)) =
        ∫ x in Ω, frobeniusPairing (stress 1 ((s.p : ScalarLp Ω) x) (s.u.gradient x)) (D x) :=
      integral_congr_ae (hGradφMem.coeFn_toLp.mono fun x hx => congrArg (frobeniusPairing _) hx.symm)
    have hP' : (∫ x in Ω, frobeniusPairing (ΦCart x) (fderiv ℝ φ x)) =
        ∫ x in Ω, frobeniusPairing (ΦCart x) (D x) :=
      integral_congr_ae (hGradφMem.coeFn_toLp.mono fun x hx => congrArg (frobeniusPairing _) hx.symm)
    rw [hS', ← hStressAvg, hP', ← hPhiAvg,
      integral_stress_pairing_eq_energy Ω (s.p : ScalarLp Ω) s.u.gradient D_avg, ← hColsPhi]
  have hWallTrace : radialTraceValue (wallJetOfWeakTest hAvgMem D_avg (M + 1)) =ᵐ[
      wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))]
      fun q => orthogonalAverage φ (wallParam unitCylH q.1 q.2) := by
    have hMeasW : volume.restrict (Lemma03WallPolar.volumeCut unitCylH (Icc (-(M + 1)) (M + 1))) ≤ μ :=
      Measure.restrict_mono_set volume fun _ hx => hx.2
    have hU : (wallJetOfWeakTest hAvgMem D_avg (M + 1)).1 =ᵐ[
        volume.restrict (Lemma03WallPolar.volumeCut unitCylH (Icc (-(M + 1)) (M + 1)))]
        orthogonalAverage φ := (hAvgMem.mono_measure hMeasW).coeFn_toLp
    have hD : ((wallJetOfWeakTest hAvgMem D_avg (M + 1)).2 : Cartesian → Tensor) =ᵐ[
        volume.restrict (Lemma03WallPolar.volumeCut unitCylH (Icc (-(M + 1)) (M + 1)))]
        fderiv ℝ (orthogonalAverage φ) :=
      (((Lp.memLp D_avg).mono_measure hMeasW).coeFn_toLp).trans (hD_avg_eq.filter_mono (ae_mono hMeasW))
    let _ : IsFiniteMeasure (Lemma03WallPolar.radialBaseMeasure unitCylH (Icc (-(M + 1)) (M + 1))) :=
      Lemma03PhysicalWallLoad.isFiniteMeasure_radialBase hLo hUp (M + 1)
    exact physicalWallTrace_classical (unitCylH_contDiff 1) measurableSet_Icc hLo unitCylH_slope
      hAvgC1 (wallJetOfWeakTest hAvgMem D_avg (M + 1)) hU hD
  have hRHS_avg :
      (∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q,
          radialTraceValue (wallJetOfWeakTest hAvgMem D_avg (M + 1)) q⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
      ∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) := by
    refine integral_congr_ae (hWallTrace.mono fun q hq => ?_)
    dsimp only
    rw [hq]
  have hWallSymm :
      (∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
      ∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) := by
    let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
    let _ : IsFiniteMeasure ν :=
      isFiniteMeasure_wallCutMeasure hLo hUp unitCylH_slope (M + 1)
    have hL : (∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν) =
        ∫ q : WallParameter,
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
            orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν :=
      integral_congr_ae ((wallLpData_ae hM0 y.2.2.1 y.2.2.2).mono fun q hq => by dsimp only; rw [hq])
    have hR : (∫ q : WallParameter,
        ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν) =
        ∫ q : WallParameter,
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
            φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν :=
      integral_congr_ae ((wallLpData_ae hM0 y.2.2.1 y.2.2.2).mono fun q hq => by dsimp only; rw [hq])
    rw [hL, hR]
    dsimp only [ν]
    rw [wallCutMeasure_unitCylH]
    let μθ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
    let μz := (volume : Measure ℝ).restrict (Icc (-(M + 1)) (M + 1))
    let _ : IsFiniteMeasure μθ :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    let _ : IsFiniteMeasure μz := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have hWpCont : Continuous (fun q : WallParameter => wallParam unitCylH q.1 q.2) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const.mul (Real.continuous_cos.comp continuous_fst)
      · exact continuous_const.mul (Real.continuous_sin.comp continuous_fst)
      · exact continuous_snd
    have hGCont : Continuous (fun q : WallParameter =>
        cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2)) := by
      have hwv : Continuous (fun x : Cartesian =>
          WithLp.toLp 2 ![y.2.2.1.onReal (x 2) * x 0, y.2.2.1.onReal (x 2) * x 1,
            y.2.2.2.val.onReal (x 2)]) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        refine continuous_pi fun i => ?_
        have hcoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        fin_cases i
        · exact (y.2.2.1.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 0)
        · exact (y.2.2.1.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 1)
        · exact y.2.2.2.val.val.contDiff.continuous.comp (hcoord 2)
      exact hwv.comp hWpCont
    have hIntAvg : Integrable (fun q : WallParameter =>
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
          orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ) (μθ.prod μz) := by
      have hC : Continuous (fun q : WallParameter =>
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
            orthogonalAverage φ (wallParam unitCylH q.1 q.2)⟫_ℝ) :=
        hGCont.inner (hAvgC1.continuous.comp hWpCont)
      have hK : IsCompact ((Icc 0 (2 * Real.pi)) ×ˢ Icc (-(M + 1)) (M + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hCB⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
      have hMemProd : ∀ᵐ q ∂(μθ.prod μz),
          q ∈ Ioc 0 (2 * Real.pi) ×ˢ Icc (-(M + 1)) (M + 1) := by
        dsimp only [μθ, μz]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
      exact (MemLp.of_bound (μ := μθ.prod μz) hC.aestronglyMeasurable C
        (by
          filter_upwards [hMemProd] with q hq
          exact hCB q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩)).integrable one_le_two
    have hIntPhi : Integrable (fun q : WallParameter =>
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
          φ (wallParam unitCylH q.1 q.2)⟫_ℝ) (μθ.prod μz) := by
      have hC : Continuous (fun q : WallParameter =>
          ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallParam unitCylH q.1 q.2),
            φ (wallParam unitCylH q.1 q.2)⟫_ℝ) :=
        hGCont.inner (hφC1.continuous.comp hWpCont)
      have hK : IsCompact ((Icc 0 (2 * Real.pi)) ×ˢ Icc (-(M + 1)) (M + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hCB⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
      have hMemProd : ∀ᵐ q ∂(μθ.prod μz),
          q ∈ Ioc 0 (2 * Real.pi) ×ˢ Icc (-(M + 1)) (M + 1) := by
        dsimp only [μθ, μz]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
      exact (MemLp.of_bound (μ := μθ.prod μz) hC.aestronglyMeasurable C
        (by
          filter_upwards [hMemProd] with q hq
          exact hCB q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩)).integrable one_le_two
    rw [MeasureTheory.integral_prod_symm _ hIntAvg, MeasureTheory.integral_prod_symm _ hIntPhi]
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    let gCart := cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
    have hFiber (ψ : Cartesian → Cartesian) (hψ : Continuous ψ) :
        (∫ θ in Ioc 0 (2 * Real.pi), ⟪gCart (wallParam unitCylH θ z), ψ (wallParam unitCylH θ z)⟫_ℝ) =
        (2 * Real.pi) * ∫ θ : Real.Angle,
          ⟪gCart (wallPoint unitCylH θ z), ψ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
      have hPre := AddCircle.integral_preimage (2 * Real.pi) 0
        (fun θ : Real.Angle => ⟪gCart (wallPoint unitCylH θ z), ψ (wallPoint unitCylH θ z)⟫_ℝ)
      rw [zero_add] at hPre
      have hCon : (∫ θ in Ioc 0 (2 * Real.pi),
          ⟪gCart (wallParam unitCylH θ z), ψ (wallParam unitCylH θ z)⟫_ℝ) =
          ∫ θ in Ioc 0 (2 * Real.pi),
            ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z), ψ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro θ _
        have hpt : wallPoint unitCylH (θ : Real.Angle) z = wallParam unitCylH θ z := by
          ext i; fin_cases i <;> simp [wallPoint, rotation_apply, meridianPoint, wallParam, unitCylH,
            Real.Angle.cos_coe, Real.Angle.sin_coe]
        dsimp only
        rw [hpt]
      calc
        (∫ θ in Ioc 0 (2 * Real.pi), ⟪gCart (wallParam unitCylH θ z), ψ (wallParam unitCylH θ z)⟫_ℝ)
            = ∫ θ in Ioc 0 (2 * Real.pi),
                ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z), ψ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := hCon
        _ = ∫ θ : AddCircle (2 * Real.pi),
                ⟪gCart (wallPoint unitCylH θ z), ψ (wallPoint unitCylH θ z)⟫_ℝ := hPre
        _ = (2 * Real.pi) * ∫ θ : Real.Angle,
              ⟪gCart (wallPoint unitCylH θ z), ψ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
          rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
          rfl
    rw [hFiber (orthogonalAverage φ) hAvgC1.continuous, hFiber φ hφC1.continuous]
    congr 1
    have hAdj := integral_wallOrbitMean_adjoint
      (h := unitCylH) (v := φ) (g := gCart) (z := z)
      (hφC1.continuous.comp (continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const)))
      ((continuous_cylinderWallVector y.2.2.1.val.contDiff.continuous
        y.2.2.2.val.val.contDiff.continuous).comp
          (continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const)))
    have hComm (u v : Cartesian) : ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := real_inner_comm _ _
    simp_rw [hComm (gCart _)]
    calc
      (∫ θ : Real.Angle, ⟪orthogonalAverage φ (wallPoint unitCylH θ z), gCart (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar)
          = ∫ θ : Real.Angle, ⟪wallOrbitMean unitCylH φ θ z,
              gCart (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [AppB.Lemma01WeakSymmetry.orthogonalAverage_wall_eq hφC1.continuous]
      _ = ∫ θ : Real.Angle, ⟪φ (wallPoint unitCylH θ z), wallOrbitMean unitCylH gCart θ z⟫_ℝ ∂angleHaar :=
            hAdj.symm
      _ = ∫ θ : Real.Angle, ⟪φ (wallPoint unitCylH θ z), gCart (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            dsimp only [gCart]
            rw [wallOrbitMean_cylinderWallVector]
  rw [hLHS]
  linarith [hId, hRHS_avg, hWallSymm]

end WeakCylinderSolution

/-! ## Section 4: Patch gluing via Lemma B.1 and linear cylinder inverse -/

section PatchGluing

open AppB.ScreenedPressureSlab (isOpen_unitSlab unitSlab)
open Lemma02EnergyGeometry (radiusSlab)
open Lemma02RadiusSlab (axialShift radiusSlab_eq_unitSlab_preimage)
open Lemma06Kinematics (normalizeCentralGauge sectionAxialMean sectionAxialMean_eq_disc)
open Prop01RadialTrace (radialMean)
open S02.Prop01Balance (sectionPoint)

private theorem axialShift_apply_zero (c : ℝ) : (axialShift c) 0 = 0 := by
  simp [axialShift]

private theorem axialShift_apply_one (c : ℝ) : (axialShift c) 1 = 0 := by
  simp [axialShift]

private theorem axialShift_apply_two (c : ℝ) : (axialShift c) 2 = c := by
  simp [axialShift]

private theorem axialShift_add_coords (c : ℝ) (x : Cartesian) :
    (axialShift c + x) 0 = x 0 ∧ (axialShift c + x) 1 = x 1 ∧ (axialShift c + x) 2 = c + x 2 := by
  simp [axialShift, PiLp.add_apply]

private theorem axialShift_neg (c : ℝ) : axialShift (-c) = -axialShift c := by
  simp [axialShift, neg_smul]

private theorem axialShift_add_cancel (c : ℝ) (x : Cartesian) :
    axialShift c + (axialShift (-c) + x) = x := by
  rw [← add_assoc, axialShift_neg, add_neg_cancel, zero_add]

private theorem axialShift_sub_cancel (c : ℝ) (x : Cartesian) :
    axialShift (-c) + (axialShift c + x) = x := by
  rw [← add_assoc, axialShift_neg, neg_add_cancel, zero_add]

private theorem rotation_axialShift (θ : Real.Angle) (c : ℝ) :
    rotation θ (axialShift c) = axialShift c := by
  ext i
  fin_cases i
  · simp [rotation_apply, axialShift]
  · simp [rotation_apply, axialShift]
  · exact rotation_axial θ (axialShift c)

private theorem reflection_axialShift (c : ℝ) :
    reflection (axialShift c) = axialShift c := by
  ext i
  fin_cases i <;> simp [reflection_apply, axialShift]

private theorem axialShift_mem_graphTube_iff (c : ℝ) (x : Cartesian) :
    axialShift c + x ∈ graphTube unitCylH ↔ x ∈ graphTube unitCylH := by
  change ‖(WithLp.toLp 2 ![(axialShift c + x) 0, (axialShift c + x) 1] : Transverse)‖ <
      unitCylH ((axialShift c + x) 2) ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2)
  rw [(axialShift_add_coords c x).1, (axialShift_add_coords c x).2.1]

private theorem axialShift_mem_cylinderClosure_iff (c : ℝ) (x : Cartesian) :
    axialShift c + x ∈ cylinderClosure ↔ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff, mem_cylinderClosure_iff,
    (axialShift_add_coords c x).1, (axialShift_add_coords c x).2.1]

private theorem axialShift_wallParam (c θ z : ℝ) :
    axialShift c + wallParam unitCylH θ z = wallParam unitCylH θ (c + z) := by
  ext i
  fin_cases i <;> simp [axialShift, wallParam, unitCylH, PiLp.add_apply]

private theorem axialShift_wallPoint (c : ℝ) (θ : Real.Angle) (z : ℝ) :
    axialShift c + wallPoint unitCylH θ z = wallPoint unitCylH θ (c + z) := by
  ext i
  fin_cases i <;> simp [axialShift, wallPoint, rotation_apply, meridianPoint, unitCylH, PiLp.add_apply]

private theorem isOpen_radiusSlab_unitCylH (c : ℝ) : IsOpen (radiusSlab unitCylH c) := by
  have heq : radiusSlab unitCylH c =
      (fun x : Cartesian => axialShift (-c) + x) ⁻¹' unitSlab unitCylH 1 :=
    radiusSlab_eq_unitSlab_preimage unitCylH c
  rw [heq]
  exact (@isOpen_unitSlab unitCylH 1 fun _ _ => continuous_const.continuousAt).preimage
    (continuous_const.add continuous_id)

private theorem measurePreserving_axialShift_unitSlab (c : ℝ) :
    MeasurePreserving (fun x : Cartesian => axialShift c + x)
      (volume.restrict (unitSlab unitCylH 1)) (volume.restrict (radiusSlab unitCylH c)) := by
  have hm := (measurePreserving_add_left (volume : Measure Cartesian) (axialShift c)).restrict_preimage
    (isOpen_radiusSlab_unitCylH c).measurableSet
  have hPre : (fun x : Cartesian => axialShift c + x) ⁻¹' radiusSlab unitCylH c = unitSlab unitCylH 1 := by
    rw [radiusSlab_eq_unitSlab_preimage]
    ext x
    simp only [mem_preimage, unitCylH, axialShift_sub_cancel]
  rwa [hPre] at hm

private theorem radiusSlab_unitCylH_subset_graphTube (c : ℝ) :
    radiusSlab unitCylH c ⊆ graphTube unitCylH := by
  intro x hx
  rw [radiusSlab_eq_unitSlab_preimage] at hx
  have hx' : axialShift (-c) + x ∈ graphTube unitCylH := hx.2
  rwa [axialShift_mem_graphTube_iff] at hx'

private def unitCylHJets : ClosedPatchJets (Ioo (-1 : ℝ) 1) unitCylH 2 where
  isOpen := isOpen_Ioo
  contDiffOn := contDiffOn_const
  jet j x := iteratedFDeriv ℝ j unitCylH x
  agree j _ _ hx := (iteratedFDerivWithin_of_isOpen j isOpen_Ioo hx).symm
  continuous _ _ := (contDiff_const.continuous_iteratedFDeriv le_top).continuousOn

private theorem holderBudget_unitCylHJets (σ : ℝ) :
    HolderBudget unitCylHJets σ 1 := by
  let M : ℕ → ℝ := fun j => if j = 0 then 1 else 0
  refine ⟨M, 0, ⟨fun j _ => by dsimp only [M]; split_ifs <;> positivity, le_rfl, ?_, ?_⟩, ?_⟩
  · intro j _ x _
    rcases j with _ | j
    · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
      simp [unitCylHJets, iteratedFDeriv_zero_apply, unitCylH, M]
    · have h0 : iteratedFDeriv ℝ (j + 1) unitCylH x = 0 := by
        change iteratedFDeriv ℝ (j + 1) (fun _ : ℝ => (1 : ℝ)) x = 0
        exact congrFun
          (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (F := ℝ) (Nat.succ_ne_zero j) (1 : ℝ)) x
      change ‖iteratedFDeriv ℝ (j + 1) unitCylH x‖ ≤ M (j + 1)
      rw [h0, norm_zero]
      dsimp only [M]
      simp
  · intro x _ y _ _
    have h0x : iteratedFDeriv ℝ 2 unitCylH x = 0 := by
      change iteratedFDeriv ℝ 2 (fun _ : ℝ => (1 : ℝ)) x = 0
      exact congrFun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (F := ℝ) (by decide : (2 : ℕ) ≠ 0) (1 : ℝ)) x
    have h0y : iteratedFDeriv ℝ 2 unitCylH y = 0 := by
      change iteratedFDeriv ℝ 2 (fun _ : ℝ => (1 : ℝ)) y = 0
      exact congrFun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (F := ℝ) (by decide : (2 : ℕ) ≠ 0) (1 : ℝ)) y
    change ‖iteratedFDeriv ℝ 2 unitCylH x - iteratedFDeriv ℝ 2 unitCylH y‖ ≤ 0 * dist x y ^ σ
    rw [h0x, h0y, sub_self, norm_zero, zero_mul]
  · simp [M]

private theorem holderData_zero_of_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hfCont : ContinuousOn f (closure U))
    {σ M₀ H : ℝ} (hM₀ : 0 ≤ M₀) (hH : 0 ≤ H)
    (hSup : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hInc : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖f x - f y‖ ≤ H * dist x y ^ σ) :
    HolderData U f 0 σ (M₀ + H) := by
  let J : ClosedPatchJets U f 0 :=
    { isOpen := hU
      contDiffOn := contDiffOn_zero.mpr (hfCont.mono subset_closure)
      jet := fun j x => Nat.casesOn j ((continuousMultilinearCurryFin0 ℝ E F).symm (f x)) (fun _ => 0)
      agree := fun j hj x _ => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        ext m
        simp [iteratedFDerivWithin_zero_apply]
      continuous := fun j hj => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hfCont }
  refine ⟨J, fun _ => M₀, H, ⟨fun _ _ => hM₀, hH, ?_, ?_⟩, by simp⟩
  · intro j hj x hx
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f x)‖ ≤ M₀
    rw [LinearIsometryEquiv.norm_map]
    exact hSup x hx
  · intro x hx y hy _
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f x) -
        (continuousMultilinearCurryFin0 ℝ E F).symm (f y)‖ ≤ H * dist x y ^ σ
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hInc x hx y hy

private theorem norm_strain_le_three_mul_columns (A : Tensor) :
    ‖strain A‖ ≤ 3 * ‖columns A‖ := by
  have hCol (j : Fin 3) : ‖A (EuclideanSpace.single j 1)‖ ≤ ‖columns A‖ := by
    have hSq : ‖A (EuclideanSpace.single j 1)‖ ^ 2 ≤ ‖columns A‖ ^ 2 := by
      have hInn : ‖columns A‖ ^ 2 = ∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Lemma03StrainHilbert.inner_columns]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_self_eq_norm_sq]
        rfl
      rw [hInn]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (‖A (EuclideanSpace.single i 1)‖))
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (A (EuclideanSpace.single j 1)), norm_nonneg (columns A)]
  have hOp : ‖A‖ ≤ 3 * ‖columns A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound A (mul_nonneg (by norm_num) (norm_nonneg _)) fun v => ?_
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    calc
      ‖A v‖ = ‖∑ j : Fin 3, v j • A (EuclideanSpace.single j 1)‖ := by
        conv_lhs => rw [hv, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => A.map_smul (v j) _
      _ ≤ ∑ j : Fin 3, ‖v j • A (EuclideanSpace.single j 1)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, |v j| * ‖A (EuclideanSpace.single j 1)‖ := by
        refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin 3, ‖v‖ * ‖columns A‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hCol j) (norm_nonneg _) (norm_nonneg _)
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      _ = 3 * ‖columns A‖ * ‖v‖ := by simp; ring
  have hAdj : ‖A.adjoint‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
  have hStrain : ‖strain A‖ ≤ ‖A‖ := by
    change ‖(1 / 2 : ℝ) • (A + A.adjoint)‖ ≤ ‖A‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      (1 / 2 : ℝ) * ‖A + A.adjoint‖ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖A.adjoint‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖A‖ := by rw [hAdj]; ring
  exact hStrain.trans hOp

private theorem continuous_strain : Continuous (strain : Tensor → Tensor) := by
  have heq : (strain : Tensor → Tensor) = fun A : Tensor => (1 / 2 : ℝ) • (A + A.adjoint) := rfl
  rw [heq]
  exact (continuous_const : Continuous (fun _ : Tensor => (1 / 2 : ℝ))).smul
    (continuous_id.add (ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).continuous)

private theorem l2Norm_shift_strain_le {σ M : ℝ} (hM : 1 ≤ M) {y : Prop01O2DataSpace σ M}
    (s : CylinderWeakSolution hM y) (c : ℝ) :
    l2Norm (unitSlab unitCylH 1) (fun x => strain (s.u.gradient (axialShift c + x))) ≤
      3 * ‖columns.compLpL 2 (volume.restrict (graphTube unitCylH)) s.u.gradient‖ := by
  let Ω := graphTube unitCylH
  let mp := measurePreserving_axialShift_unitSlab c
  have hGMem : MemLp s.u.gradient 2 (volume.restrict (radiusSlab unitCylH c)) :=
    (Lp.memLp s.u.gradient).mono_measure
      (Measure.restrict_mono_set volume (radiusSlab_unitCylH_subset_graphTube c))
  have hShiftMem : MemLp (fun x => s.u.gradient (axialShift c + x)) 2
      (volume.restrict (unitSlab unitCylH 1)) :=
    hGMem.comp_measurePreserving mp
  have hComp : (eLpNorm (fun x => strain (s.u.gradient (axialShift c + x))) 2
      (volume.restrict (unitSlab unitCylH 1))).toReal ≤
      3 * (eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω)).toReal := by
    have hE1 : eLpNorm (fun x => strain (s.u.gradient (axialShift c + x))) 2
        (volume.restrict (unitSlab unitCylH 1)) ≤
        ENNReal.ofReal 3 * eLpNorm (fun x => columns (s.u.gradient (axialShift c + x))) 2
          (volume.restrict (unitSlab unitCylH 1)) := by
      have he1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2)
        (μ := volume.restrict (unitSlab unitCylH 1))
        (f := fun x => strain (s.u.gradient (axialShift c + x)))
        (g := fun x => columns (s.u.gradient (axialShift c + x)))
        (c := 3)
        (Eventually.of_forall fun x => norm_strain_le_three_mul_columns _)
      simpa only [ENNReal.ofReal_ofNat] using he1
    have hColEq : eLpNorm (fun x => columns (s.u.gradient (axialShift c + x))) 2
        (volume.restrict (unitSlab unitCylH 1)) =
        eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict (radiusSlab unitCylH c)) :=
      eLpNorm_comp_measurePreserving
        (columns.continuous.comp_aestronglyMeasurable hGMem.aestronglyMeasurable) mp
    have hMono : eLpNorm (fun x => columns (s.u.gradient x)) 2
        (volume.restrict (radiusSlab unitCylH c)) ≤
        eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (radiusSlab_unitCylH_subset_graphTube c))
    have hColMem : MemLp (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω) :=
      columns.comp_memLp' (Lp.memLp s.u.gradient)
    have hProd := hE1.trans (mul_le_mul_of_nonneg_left (hColEq.trans_le hMono) zero_le)
    have hFin : ENNReal.ofReal 3 * eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hColMem.eLpNorm_ne_top
    calc
      (eLpNorm (fun x => strain (s.u.gradient (axialShift c + x))) 2
          (volume.restrict (unitSlab unitCylH 1))).toReal
          ≤ (ENNReal.ofReal 3 * eLpNorm (fun x => columns (s.u.gradient x)) 2
              (volume.restrict Ω)).toReal := ENNReal.toReal_mono hFin hProd
      _ = 3 * (eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  have hNormEq : (eLpNorm (fun x => columns (s.u.gradient x)) 2 (volume.restrict Ω)).toReal =
      ‖columns.compLpL 2 (volume.restrict Ω) s.u.gradient‖ := by
    rw [Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (columns.coeFn_compLpL s.u.gradient)).symm
  exact hComp.trans_eq (by rw [hNormEq])

private theorem closure_unitSlab_subset_cylinderClosure (a : ℝ) :
    closure (unitSlab unitCylH a) ⊆ cylinderClosure :=
  isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
    subset_cylinderClosure_of_mem_tube hx.2

private theorem holderData_shift_phi {σ M : ℝ} (_hσ₀ : 0 ≤ σ) (Φ : CylinderO2Tensor σ M) (c : ℝ) :
    HolderData (unitSlab unitCylH 1) (fun x => Φ.1.1.toCartesian (axialShift c + x)) 0 σ
      (‖Φ‖ + ‖Φ‖) := by
  have hOpen : IsOpen (unitSlab unitCylH 1) :=
    @isOpen_unitSlab unitCylH 1 fun _ _ => continuous_const.continuousAt
  have hCont : ContinuousOn (fun x => Φ.1.1.toCartesian (axialShift c + x))
      (closure (unitSlab unitCylH 1)) := by
    have hMap : ContinuousOn (fun x => axialShift c + x) (closure (unitSlab unitCylH 1)) :=
      (continuous_const.add continuous_id).continuousOn
    refine Φ.1.1.continuousOn_toCartesian.comp hMap fun x hx => ?_
    exact (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
  refine holderData_zero_of_bound hOpen hCont (norm_nonneg Φ) (norm_nonneg Φ) ?_ ?_
  · intro x hx
    have hxC : axialShift c + x ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
    rw [CylinderHolder.toCartesian_apply_mem _ hxC]
    exact Φ.1.1.norm_apply_le ⟨axialShift c + x, hxC⟩
  · intro x hx y hy
    have hxC : axialShift c + x ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
    have hyC : axialShift c + y ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c y).mpr (closure_unitSlab_subset_cylinderClosure 1 hy)
    rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hyC]
    have hDist : dist (axialShift c + x) (axialShift c + y) = dist x y := by
      simp [dist_eq_norm]
    exact (Φ.1.1.norm_sub_le_holder ⟨axialShift c + x, hxC⟩ ⟨axialShift c + y, hyC⟩).trans_eq
      (by rw [hDist]; rfl)

private theorem holderData_shift_q {σ M : ℝ} (q : CylinderO2Scalar σ M) (c : ℝ) :
    HolderData (unitSlab unitCylH 1) (fun x => q.1.1.toCartesian (axialShift c + x)) 0 σ
      (‖q‖ + ‖q‖) := by
  have hOpen : IsOpen (unitSlab unitCylH 1) :=
    @isOpen_unitSlab unitCylH 1 fun _ _ => continuous_const.continuousAt
  have hCont : ContinuousOn (fun x => q.1.1.toCartesian (axialShift c + x))
      (closure (unitSlab unitCylH 1)) := by
    have hMap : ContinuousOn (fun x => axialShift c + x) (closure (unitSlab unitCylH 1)) :=
      (continuous_const.add continuous_id).continuousOn
    refine q.1.1.continuousOn_toCartesian.comp hMap fun x hx => ?_
    exact (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
  refine holderData_zero_of_bound hOpen hCont (norm_nonneg q) (norm_nonneg q) ?_ ?_
  · intro x hx
    have hxC : axialShift c + x ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
    rw [CylinderHolder.toCartesian_apply_mem _ hxC]
    exact q.1.1.norm_apply_le ⟨axialShift c + x, hxC⟩
  · intro x hx y hy
    have hxC : axialShift c + x ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c x).mpr (closure_unitSlab_subset_cylinderClosure 1 hx)
    have hyC : axialShift c + y ∈ cylinderClosure :=
      (axialShift_mem_cylinderClosure_iff c y).mpr (closure_unitSlab_subset_cylinderClosure 1 hy)
    rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hyC]
    have hDist : dist (axialShift c + x) (axialShift c + y) = dist x y := by
      simp [dist_eq_norm]
    exact (q.1.1.norm_sub_le_holder ⟨axialShift c + x, hxC⟩ ⟨axialShift c + y, hyC⟩).trans_eq
      (by rw [hDist]; rfl)

private theorem holderData_shift_polarTraction {σ M : ℝ} (hσ₀ : 0 ≤ σ)
    (g_r : LineSupportedHolderProfile 0 σ (M + 1)) (g_z : ZeroMeanLineSupportedHolder σ M) (c : ℝ) :
    HolderData lateralParameters
      (polarTraction unitCylH fun x =>
        cylinderWallVector g_r.onReal g_z.val.onReal (axialShift c + x))
      0 σ (2 * (‖g_r‖ + ‖g_z‖)) := by
  have hEq : polarTraction unitCylH (fun x =>
      cylinderWallVector g_r.onReal g_z.val.onReal (axialShift c + x)) =
      fun w => WithLp.toLp 2 ![g_r.onReal (c + w 1), 0, g_z.val.onReal (c + w 1)] := by
    ext w i
    change (polarPullback unitCylH (fun x =>
      cylinderWallVector g_r.onReal g_z.val.onReal (axialShift c + x))
      ((w 0 : ℝ) : Real.Angle) (w 1)) i = _
    have hPol : polarPullback unitCylH (fun x =>
        cylinderWallVector g_r.onReal g_z.val.onReal (axialShift c + x))
        ((w 0 : ℝ) : Real.Angle) (w 1) =
        WithLp.toLp 2 ![g_r.onReal (c + w 1), 0, g_z.val.onReal (c + w 1)] := by
      have hcw := cylinderWallVector_wallPoint g_r.onReal g_z.val.onReal
        ((w 0 : ℝ) : Real.Angle) (c + w 1)
      have hSh2 : axialShift c + wallPoint unitCylH ((w 0 : ℝ) : Real.Angle) (w 1) =
          wallPoint unitCylH ((w 0 : ℝ) : Real.Angle) (c + w 1) :=
        axialShift_wallPoint c _ _
      rw [polarPullback, hSh2, hcw]
      ext j
      fin_cases j
      · simp [rotation_apply, axialVector, Real.Angle.cos_coe, Real.Angle.sin_coe]
        calc
          Real.cos (w 0) * (g_r.onReal (c + w 1) * Real.cos (w 0)) +
              Real.sin (w 0) * (g_r.onReal (c + w 1) * Real.sin (w 0))
              = g_r.onReal (c + w 1) * (Real.cos (w 0) ^ 2 + Real.sin (w 0) ^ 2) := by ring
          _ = g_r.onReal (c + w 1) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      · simp [rotation_apply, axialVector, Real.Angle.cos_coe, Real.Angle.sin_coe]
        ring
      · simp [rotation_apply, axialVector]
    rw [hPol]
  rw [hEq]
  have hOpen : IsOpen lateralParameters :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const
  have hCont : Continuous (fun w : Transverse =>
      (WithLp.toLp 2 ![g_r.onReal (c + w 1), 0, g_z.val.onReal (c + w 1)] : Cartesian)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    have harg : Continuous (fun w : Transverse => c + w 1) :=
      continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    fin_cases i
    · exact g_r.val.contDiff.continuous.comp harg
    · exact continuous_const
    · exact g_z.val.val.contDiff.continuous.comp harg
  have hNormVec (a b : ℝ) : ‖(WithLp.toLp 2 ![a, 0, b] : Cartesian)‖ ≤ |a| + |b| := by
    rw [← Real.sqrt_sq (add_nonneg (abs_nonneg a) (abs_nonneg b)),
      EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp [Fin.sum_univ_three]
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  have hB : 0 ≤ ‖g_r‖ + ‖g_z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hOut : 2 * (‖g_r‖ + ‖g_z‖) = (‖g_r‖ + ‖g_z‖) + (‖g_r‖ + ‖g_z‖) := by ring
  rw [hOut]
  refine holderData_zero_of_bound hOpen hCont.continuousOn hB hB ?_ ?_
  · intro w _
    refine (hNormVec _ _).trans ?_
    exact add_le_add (g_r.val.abs_apply_le _) (g_z.val.val.abs_apply_le _)
  · intro w _ w' _
    have hDiff : (WithLp.toLp 2 ![g_r.onReal (c + w 1), 0, g_z.val.onReal (c + w 1)] : Cartesian) -
        WithLp.toLp 2 ![g_r.onReal (c + w' 1), 0, g_z.val.onReal (c + w' 1)] =
        WithLp.toLp 2 ![g_r.onReal (c + w 1) - g_r.onReal (c + w' 1), 0,
          g_z.val.onReal (c + w 1) - g_z.val.onReal (c + w' 1)] := by
      ext i; fin_cases i <;> simp
    rw [hDiff]
    refine (hNormVec _ _).trans ?_
    have hd1 : |c + w 1 - (c + w' 1)| ≤ dist w w' := by
      rw [show c + w 1 - (c + w' 1) = w 1 - w' 1 by ring, dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - w') 1
    have hp : |c + w 1 - (c + w' 1)| ^ σ ≤ dist w w' ^ σ :=
      Real.rpow_le_rpow (abs_nonneg _) hd1 hσ₀
    have h1 : |g_r.onReal (c + w 1) - g_r.onReal (c + w' 1)| ≤ ‖g_r‖ * dist w w' ^ σ := by
      have h0 := g_r.val.abs_topJet_sub_le (c + w 1) (c + w' 1)
      rw [iteratedDeriv_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg g_r))
    have h2 : |g_z.val.onReal (c + w 1) - g_z.val.onReal (c + w' 1)| ≤ ‖g_z‖ * dist w w' ^ σ := by
      have h0 := g_z.val.val.abs_topJet_sub_le (c + w 1) (c + w' 1)
      rw [iteratedDeriv_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg g_z))
    linarith

set_option maxHeartbeats 800000 in
private theorem slabWeakSolution_shift {σ M : ℝ} (hM : 1 ≤ M) {y : Prop01O2DataSpace σ M}
    (s : CylinderWeakSolution hM y) (c : ℝ) :
    SlabWeakSolution unitCylH
      (fun x => s.u.velocity (axialShift c + x))
      (fun x => s.u.gradient (axialShift c + x))
      (fun x => (s.p : ScalarLp (graphTube unitCylH)) (axialShift c + x))
      0
      (fun x => (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian (axialShift c + x))
      (fun x => (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian (axialShift c + x))
      (fun x => cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (axialShift c + x)) := by
  have hM0 : 0 ≤ M := by linarith
  let Ω := graphTube unitCylH
  let mp := measurePreserving_axialShift_unitSlab c
  have hSub : radiusSlab unitCylH c ⊆ Ω := radiusSlab_unitCylH_subset_graphTube c
  have hRes : volume.restrict (radiusSlab unitCylH c) ≤ volume.restrict Ω :=
    Measure.restrict_mono_set volume hSub
  obtain ⟨huMem, hGMem, hWeakR, hRotU, hSwirlU⟩ :=
    energyRep_radiusSlab_inputs (fun z => (unitCylH_radius z).2) s.u c
  have hpMem : MemLp (s.p : ScalarLp Ω) 2 (volume.restrict (radiusSlab unitCylH c)) :=
    (Lp.memLp (s.p : ScalarLp Ω)).mono_measure hRes
  refine
    { velocity_memLp := huMem.comp_measurePreserving mp
      gradient_memLp := hGMem.comp_measurePreserving mp
      pressure_memLp := hpMem.comp_measurePreserving mp
      weakGradient := ?_
      symmetric := ?_
      pressure_axisymmetric := ?_
      divergence := ?_
      momentum := ?_ }
  · intro e ψ hψ hcK hs
    let ψ' : Cartesian → ℝ := fun z => ψ (axialShift (-c) + z)
    have hψ' : ContDiff ℝ ∞ ψ' :=
      hψ.comp (contDiff_const.add contDiff_id)
    have hK' : HasCompactSupport ψ' := by
      have hEq : ψ' = ψ ∘ (Homeomorph.addLeft (axialShift (-c))) := rfl
      rw [hEq]
      exact hcK.comp_homeomorph (Homeomorph.addLeft (axialShift (-c)))
    have hs' : tsupport ψ' ⊆ radiusSlab unitCylH c := by
      have hSuppSub : tsupport ψ' ⊆ (fun z => axialShift (-c) + z) ⁻¹' tsupport ψ := by
        refine closure_minimal (fun z hz => ?_)
          ((isClosed_tsupport ψ).preimage (continuous_const.add continuous_id))
        refine subset_closure ?_
        simpa only [Function.mem_support, ne_eq, ψ'] using hz
      intro z hz
      have hzS : axialShift (-c) + z ∈ unitSlab unitCylH 1 := hs (hSuppSub hz)
      rw [radiusSlab_eq_unitSlab_preimage]
      simpa only [mem_preimage, unitCylH] using hzS
    have hDer' (z : Cartesian) : fderiv ℝ ψ' z = fderiv ℝ ψ (axialShift (-c) + z) := by
      have hTrans : HasFDerivAt (fun w : Cartesian => axialShift (-c) + w)
          (ContinuousLinearMap.id ℝ Cartesian) z :=
        (hasFDerivAt_id z).const_add (axialShift (-c))
      have hOuter : HasFDerivAt ψ (fderiv ℝ ψ (axialShift (-c) + z)) (axialShift (-c) + z) :=
        (hψ.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasFDerivAt
      exact (hOuter.comp z hTrans).fderiv
    have hW := hWeakR e ψ' hψ' hK' hs'
    have hEmb : MeasurableEmbedding (fun x : Cartesian => axialShift c + x) :=
      (Homeomorph.addLeft (axialShift c)).measurableEmbedding
    have hL : (∫ x in unitSlab unitCylH 1,
        fderiv ℝ ψ x e • s.u.velocity (axialShift c + x)) =
        ∫ z in radiusSlab unitCylH c, fderiv ℝ ψ' z e • s.u.velocity z := by
      have hFun : (fun x => fderiv ℝ ψ x e • s.u.velocity (axialShift c + x)) =
          fun x => fderiv ℝ ψ' (axialShift c + x) e • s.u.velocity (axialShift c + x) := by
        ext x; rw [hDer', axialShift_sub_cancel]
      rw [hFun]
      exact mp.integral_comp hEmb (fun z => fderiv ℝ ψ' z e • s.u.velocity z)
    have hR : (∫ x in unitSlab unitCylH 1, ψ x • s.u.gradient (axialShift c + x) e) =
        ∫ z in radiusSlab unitCylH c, ψ' z • s.u.gradient z e := by
      have hFun : (fun x => ψ x • s.u.gradient (axialShift c + x) e) =
          fun x => ψ' (axialShift c + x) • s.u.gradient (axialShift c + x) e := by
        ext x; dsimp only [ψ']; rw [axialShift_sub_cancel]
      rw [hFun]
      exact mp.integral_comp hEmb (fun z => ψ' z • s.u.gradient z e)
    rw [hL, hR, hW]
  · refine ⟨fun θ => ?_, ?_⟩
    · have hP := mp.quasiMeasurePreserving.ae_eq_comp (hRotU θ)
      filter_upwards [hP] with x hx
      dsimp only [Function.comp_apply] at hx
      have hRotAdd : axialShift c + rotateCartesian θ x = rotateCartesian θ (axialShift c + x) := by
        rw [← rotation_real θ (axialShift c + x), ← rotation_real θ x, map_add, rotation_axialShift]
      rw [hRotAdd, hx]
    · have hP := mp.quasiMeasurePreserving.ae_eq_comp hSwirlU
      filter_upwards [hP] with x hx
      dsimp only [Function.comp_apply] at hx
      rwa [← (axialShift_add_coords c x).1, ← (axialShift_add_coords c x).2.1]
  · intro θ
    have hpRot := ((mem_invariantScalars_iff continuous_const s.p.1).mp s.p.2).1 θ
    have hP := mp.quasiMeasurePreserving.ae_eq_comp (hpRot.filter_mono (ae_mono hRes))
    filter_upwards [hP] with x hx
    dsimp only [Function.comp_apply] at hx
    have hRotAdd : axialShift c + rotation θ x = rotation θ (axialShift c + x) := by
      rw [map_add, rotation_axialShift]
    rw [hRotAdd, hx]
  · have hDiv0 : (fun x => divergenceOf (s.u.gradient x)) =ᵐ[volume.restrict Ω]
        (qScalar hM0 y.2.1 : ScalarLp Ω) := by
      have hda := divergenceLp_ae (Ω := Ω) s.u.gradient
      rw [s.div_eq] at hda
      exact hda.symm
    have hDivQ : (fun x => divergenceOf (s.u.gradient x)) =ᵐ[volume.restrict Ω]
        (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian :=
      hDiv0.trans (qScalar_memLp hM0 y.2.1).coeFn_toLp
    have hP := mp.quasiMeasurePreserving.ae_eq_comp (hDivQ.filter_mono (ae_mono hRes))
    filter_upwards [hP] with x hx
    exact hx
  · intro v hvC1 hvEnd _ _
    obtain ⟨J, _, hJSub, hJV⟩ := hvEnd
    let φ : Cartesian → Cartesian := fun z => v (axialShift (-c) + z)
    have hφC1 : ContDiff ℝ 1 φ := hvC1.comp (contDiff_const.add contDiff_id)
    have hφZero (z : Cartesian) (hz : z 2 ∉ Ioo (c - 1) (c + 1)) :
        φ z = 0 ∧ fderiv ℝ φ z = 0 := by
      have hzJ : (axialShift (-c) + z) 2 ∉ J := fun hmem => by
        have hI := hJSub hmem
        rw [(axialShift_add_coords (-c) z).2.2] at hI
        exact hz ⟨by linarith [hI.1], by linarith [hI.2]⟩
      have hAt := hJV (axialShift (-c) + z) hzJ
      have hTrans : HasFDerivAt (fun w : Cartesian => axialShift (-c) + w)
          (ContinuousLinearMap.id ℝ Cartesian) z :=
        (hasFDerivAt_id z).const_add (axialShift (-c))
      have hDer : fderiv ℝ φ z = fderiv ℝ v (axialShift (-c) + z) :=
        ((hvC1.differentiable one_ne_zero _).hasFDerivAt.comp z hTrans).fderiv
      refine ⟨hAt.1, ?_⟩
      rw [hDer, hAt.2]
    have hφTube : IsTubeTest φ := by
      refine ⟨hφC1, |c| + 1, fun z hz => ?_⟩
      refine (hφZero z fun hmem => ?_).1
      rcases abs_cases c with ⟨_, hc0⟩ | ⟨_, hc0⟩ <;>
        rcases abs_cases (z 2) with ⟨_, hz0⟩ | ⟨_, hz0⟩ <;> linarith [hmem.1, hmem.2]
    have hWeak := cylinderWeakSolution_weak_tubeTest hM s hφTube
    have hDerPhi (z : Cartesian) : fderiv ℝ φ z = fderiv ℝ v (axialShift (-c) + z) := by
      have hTrans : HasFDerivAt (fun w : Cartesian => axialShift (-c) + w)
          (ContinuousLinearMap.id ℝ Cartesian) z :=
        (hasFDerivAt_id z).const_add (axialShift (-c))
      exact ((hvC1.differentiable one_ne_zero _).hasFDerivAt.comp z hTrans).fderiv
    have hLHS_rad :
        (∫ x in unitSlab unitCylH 1,
          frobeniusPairing
            (stress 1 ((s.p : ScalarLp Ω) (axialShift c + x)) (s.u.gradient (axialShift c + x)) +
              (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian (axialShift c + x))
            (fderiv ℝ v x)) =
        ∫ z in Ω,
          frobeniusPairing
            (stress 1 ((s.p : ScalarLp Ω) z) (s.u.gradient z) +
              (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian z)
            (fderiv ℝ φ z) := by
      let S : Cartesian → Tensor := fun z =>
        stress 1 ((s.p : ScalarLp Ω) z) (s.u.gradient z) +
          (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian z
      have hSubInt :
          (∫ z in radiusSlab unitCylH c, frobeniusPairing (S z) (fderiv ℝ φ z)) =
          ∫ z in Ω, frobeniusPairing (S z) (fderiv ℝ φ z) := by
        have hOmMeas : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
        have hRMeas : MeasurableSet (radiusSlab unitCylH c) :=
          (isOpen_radiusSlab_unitCylH c).measurableSet
        rw [← integral_indicator hRMeas, ← integral_indicator hOmMeas]
        congr 1
        ext z
        by_cases hzR : z ∈ radiusSlab unitCylH c
        · rw [indicator_of_mem hzR, indicator_of_mem (hSub hzR)]
        · rw [indicator_of_notMem hzR]
          by_cases hzO : z ∈ Ω
          · rw [indicator_of_mem hzO]
            have hzNotI : z 2 ∉ Ioo (c - 1) (c + 1) := by
              intro hI
              apply hzR
              rw [radiusSlab_eq_unitSlab_preimage]
              refine ⟨?_, ?_⟩
              · change |(axialShift (-c) + z) 2| < unitCylH c
                rw [(axialShift_add_coords (-c) z).2.2, unitCylH, abs_lt]
                exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
              · exact (axialShift_mem_graphTube_iff (-c) z).mpr hzO
            have hf0 : fderiv ℝ φ z = 0 := (hφZero z hzNotI).2
            simp [frobeniusPairing, hf0]
          · rw [indicator_of_notMem hzO]
      have hEmb : MeasurableEmbedding (fun x : Cartesian => axialShift c + x) :=
        (Homeomorph.addLeft (axialShift c)).measurableEmbedding
      have hComp : (fun x => frobeniusPairing (S (axialShift c + x)) (fderiv ℝ v x)) =
          fun x => frobeniusPairing (S (axialShift c + x)) (fderiv ℝ φ (axialShift c + x)) := by
        ext x
        rw [hDerPhi, axialShift_sub_cancel]
      change (∫ x in unitSlab unitCylH 1, frobeniusPairing (S (axialShift c + x)) (fderiv ℝ v x)) =
        ∫ z in Ω, frobeniusPairing (S z) (fderiv ℝ φ z)
      rw [hComp, mp.integral_comp hEmb (fun z => frobeniusPairing (S z) (fderiv ℝ φ z)), hSubInt]
    have hRHS_rad :
        (∫ q : WallParameter,
          ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
        (∫ x in unitSlab unitCylH 1, ⟪(0 : Cartesian), v x⟫_ℝ) +
          lateralPairing unitCylH 1 v
            (fun θ z => cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
              (axialShift c + wallPoint unitCylH θ z)) := by
      have hZeroInt : (∫ x in unitSlab unitCylH 1, ⟪(0 : Cartesian), v x⟫_ℝ) = 0 := by
        simp only [inner_zero_left, integral_zero]
      rw [hZeroInt, zero_add]
      let gCart := cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal
      let F : ℝ → ℝ := fun z =>
        (2 * Real.pi) * ∫ θ : Real.Angle,
          ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar
      have hF_supp_M : ∀ z ∉ Icc (-(M + 1)) (M + 1), F z = 0 := fun z hz => by
        have hg0 : ∀ θ : Real.Angle, gCart (wallPoint unitCylH θ z) = 0 := fun θ => by
          dsimp only [gCart]
          rw [cylinderWallVector_wallPoint]
          have h1 : y.2.2.1.onReal z = 0 := y.2.2.1.zero_of_not_mem hz
          have h2 : y.2.2.2.val.onReal z = 0 := y.2.2.2.val.zero_of_not_mem hz
          simp [h1, h2]
        simp only [F, hg0, inner_zero_left, integral_zero, mul_zero]
      have hF_supp_c : ∀ z ∉ Ioo (c - 1) (c + 1), F z = 0 := fun z hz => by
        have hphi0 : ∀ θ : Real.Angle, φ (wallPoint unitCylH θ z) = 0 := fun θ => by
          refine (hφZero (wallPoint unitCylH θ z) ?_).1
          have hax : (wallPoint unitCylH θ z) 2 = z := by
            simp [wallPoint, rotation_apply, meridianPoint]
          rwa [hax]
        simp only [F, hphi0, inner_zero_right, integral_zero, mul_zero]
      have hWpCont : Continuous (fun q : WallParameter => wallParam unitCylH q.1 q.2) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const.mul (Real.continuous_cos.comp continuous_fst)
        · exact continuous_const.mul (Real.continuous_sin.comp continuous_fst)
        · exact continuous_snd
      have hGCont : Continuous (fun q : WallParameter => gCart (wallParam unitCylH q.1 q.2)) := by
        have hwv : Continuous (fun x : Cartesian =>
            WithLp.toLp 2 ![y.2.2.1.onReal (x 2) * x 0, y.2.2.1.onReal (x 2) * x 1,
              y.2.2.2.val.onReal (x 2)]) := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          refine continuous_pi fun i => ?_
          have hcoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
          fin_cases i
          · exact (y.2.2.1.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 0)
          · exact (y.2.2.1.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 1)
          · exact y.2.2.2.val.val.contDiff.continuous.comp (hcoord 2)
        exact hwv.comp hWpCont
      have hLHS_wall :
          (∫ q : WallParameter,
            ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ
            ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
          ∫ z in Icc (-(M + 1)) (M + 1), F z := by
        let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
        let _ : IsFiniteMeasure ν :=
          isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
            (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
        have hAe : (∫ q : WallParameter,
            ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν) =
            ∫ q : WallParameter, ⟪gCart (wallParam unitCylH q.1 q.2),
              φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν :=
          integral_congr_ae ((wallLpData_ae hM0 y.2.2.1 y.2.2.2).mono fun q hq => by
            dsimp only; rw [hq])
        rw [hAe]
        dsimp only [ν]
        rw [wallCutMeasure_unitCylH]
        let μθ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
        let μz := (volume : Measure ℝ).restrict (Icc (-(M + 1)) (M + 1))
        let _ : IsFiniteMeasure μθ :=
          isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        let _ : IsFiniteMeasure μz := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
        have hC : Continuous (fun q : WallParameter =>
            ⟪gCart (wallParam unitCylH q.1 q.2), φ (wallParam unitCylH q.1 q.2)⟫_ℝ) :=
          hGCont.inner (hφC1.continuous.comp hWpCont)
        have hK : IsCompact ((Icc 0 (2 * Real.pi)) ×ˢ Icc (-(M + 1)) (M + 1)) :=
          isCompact_Icc.prod isCompact_Icc
        obtain ⟨C, hCB⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
        have hMemProd : ∀ᵐ q ∂(μθ.prod μz),
            q ∈ Ioc 0 (2 * Real.pi) ×ˢ Icc (-(M + 1)) (M + 1) := by
          dsimp only [μθ, μz]
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
        have hInt : Integrable (fun q : WallParameter =>
            ⟪gCart (wallParam unitCylH q.1 q.2), φ (wallParam unitCylH q.1 q.2)⟫_ℝ) (μθ.prod μz) :=
          (MemLp.of_bound (μ := μθ.prod μz) hC.aestronglyMeasurable C
            (by
              filter_upwards [hMemProd] with q hq
              exact hCB q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩)).integrable one_le_two
        rw [MeasureTheory.integral_prod_symm _ hInt]
        refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
        have hPre := AddCircle.integral_preimage (2 * Real.pi) 0
          (fun θ : Real.Angle => ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ)
        rw [zero_add] at hPre
        have hCon : (∫ θ in Ioc 0 (2 * Real.pi),
            ⟪gCart (wallParam unitCylH θ z), φ (wallParam unitCylH θ z)⟫_ℝ) =
            ∫ θ in Ioc 0 (2 * Real.pi),
              ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z),
                φ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
          have hpt : wallPoint unitCylH (θ : Real.Angle) z = wallParam unitCylH θ z := by
            ext i; fin_cases i <;> simp [wallPoint, rotation_apply, meridianPoint, wallParam, unitCylH,
              Real.Angle.cos_coe, Real.Angle.sin_coe]
          rw [hpt]
        calc
          (∫ θ in Ioc 0 (2 * Real.pi), ⟪gCart (wallParam unitCylH θ z), φ (wallParam unitCylH θ z)⟫_ℝ)
              = ∫ θ in Ioc 0 (2 * Real.pi),
                  ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z),
                    φ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := hCon
          _ = ∫ θ : AddCircle (2 * Real.pi),
                  ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ := hPre
          _ = F z := by
            dsimp only [F]
            rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
            rfl
      have hRHS_lat :
          lateralPairing unitCylH 1 v
            (fun θ z => gCart (axialShift c + wallPoint unitCylH θ z)) =
          ∫ z in Ioo (-1 : ℝ) 1, F (c + z) := by
        unfold AppB.Lemma01WeakSymmetry.lateralPairing
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
        have hDens : lateralAreaDensity unitCylH z = 2 * Real.pi := by
          simp [AppB.Lemma01WeakSymmetry.lateralAreaDensity, unitCylH, deriv_const']
        rw [hDens]
        dsimp only [F]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only [φ]
        rw [← axialShift_wallPoint c θ z, axialShift_sub_cancel, real_inner_comm]
      have hShiftZ : (∫ z in Ioo (-1 : ℝ) 1, F (c + z)) = ∫ z in Ioo (c - 1) (c + 1), F z := by
        have hmp : MeasurePreserving (fun z : ℝ => c + z)
            ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1))
            ((volume : Measure ℝ).restrict (Ioo (c - 1) (c + 1))) := by
          have hm := (measurePreserving_add_left (volume : Measure ℝ) c).restrict_preimage
            (measurableSet_Ioo (a := c - 1) (b := c + 1))
          have hPre : (fun z : ℝ => c + z) ⁻¹' Ioo (c - 1) (c + 1) = Ioo (-1 : ℝ) 1 := by
            ext z; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
              exact ⟨by linarith, by linarith⟩
          rwa [hPre] at hm
        exact hmp.integral_comp (Homeomorph.addLeft c).measurableEmbedding F
      rw [hLHS_wall, hRHS_lat, hShiftZ,
        setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp_M,
        setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp_c]
    exact hLHS_rad.trans (hWeak.trans hRHS_rad)

private theorem mem_closure_unitSlab_half_iff (x : Cartesian) :
    x ∈ closure (unitSlab unitCylH (1 / 2)) ↔ x ∈ cylinderClosure ∧ |x 2| ≤ 1 / 2 := by
  constructor
  · intro hx
    have hSub : unitSlab unitCylH (1 / 2) ⊆ cylinderClosure ∩ {y : Cartesian | |y 2| ≤ 1 / 2} :=
      fun y hy => ⟨subset_cylinderClosure_of_mem_tube hy.2, le_of_lt hy.1⟩
    have hClosed : IsClosed (cylinderClosure ∩ {y : Cartesian | |y 2| ≤ 1 / 2}) :=
      isClosed_cylinderClosure.inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)
    exact closure_minimal hSub hClosed hx
  · rintro ⟨hxC, hx2⟩
    let seq : ℕ → Cartesian := fun k => (1 - 1 / ((k : ℝ) + 2)) • x
    have hMem (k : ℕ) : seq k ∈ unitSlab unitCylH (1 / 2) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hkpos]; linarith
      have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
      have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      refine ⟨?_, ?_⟩
      · change |(seq k) 2| < 1 / 2
        simp only [seq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
        rcases eq_or_lt_of_le (abs_nonneg (x 2)) with h0 | hpos
        · rw [← h0, mul_zero]; norm_num
        · calc
            (1 - 1 / ((k : ℝ) + 2)) * |x 2|
                ≤ (1 - 1 / ((k : ℝ) + 2)) * (1 / 2) := mul_le_mul_of_nonneg_left hx2 hc0.le
            _ < 1 * (1 / 2) := mul_lt_mul_of_pos_right hc1 (by norm_num)
            _ = 1 / 2 := one_mul _
      · change ‖(WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse)‖ < unitCylH ((seq k) 2)
        have ht : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
            (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
          ext i; fin_cases i <;> simp [seq, PiLp.smul_apply, smul_eq_mul]
        rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
        have hxTr := (mem_cylinderClosure_iff x).mp hxC
        calc
          (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
              ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hxTr hc0.le
          _ < 1 * 1 := mul_lt_mul_of_pos_right hc1 zero_lt_one
          _ = 1 := one_mul 1
    have hLim : Tendsto seq atTop (𝓝 x) := by
      have hDiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        rw [show (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k => k + 1) by
          ext k; simp [Nat.cast_add]; ring]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hScalar : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hDiv
      simpa only [sub_zero, one_smul] using hScalar.smul (tendsto_const_nhds (x := x))
    exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩

private noncomputable def patchCenter (n : ℤ) : ℝ := (n : ℝ) / 2

private noncomputable def patchIdx (z : ℝ) : ℤ := round (2 * z)

private theorem abs_sub_patchCenter_le (z : ℝ) :
    |z - patchCenter (patchIdx z)| ≤ 1 / 4 := by
  have h := abs_sub_round (2 * z)
  have heq : 2 * z - (round (2 * z) : ℝ) = 2 * (z - patchCenter (patchIdx z)) := by
    simp only [patchCenter, patchIdx]; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem axialShift_neg_mem_closure_half {c : ℝ} {x : Cartesian}
    (hxC : x ∈ cylinderClosure) (hx2 : |x 2 - c| ≤ 1 / 2) :
    axialShift (-c) + x ∈ closure (unitSlab unitCylH (1 / 2)) := by
  rw [mem_closure_unitSlab_half_iff]
  refine ⟨(axialShift_mem_cylinderClosure_iff (-c) x).mpr hxC, ?_⟩
  rw [(axialShift_add_coords (-c) x).2.2]
  simpa only [neg_add_eq_sub] using hx2

private theorem eqOn_open_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    {U : Set Cartesian} (hU : IsOpen U) {f₁ f₂ g : Cartesian → E}
    (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (h1 : f₁ =ᵐ[volume.restrict U] g) (h2 : f₂ =ᵐ[volume.restrict U] g) :
    EqOn f₁ f₂ U := by
  have hAE : ∀ᵐ y ∂(volume.restrict U), f₁ y = f₂ y := h1.trans h2.symm
  have hZero : volume (U ∩ {y | f₁ y ≠ f₂ y}) = 0 := by
    have hAe2 := (ae_restrict_iff' hU.measurableSet).mp hAE
    exact measure_mono_null (fun y hy => fun h => hy.2 (h hy.1)) hAe2
  intro x hx
  by_contra hne
  let ε : ℝ := dist (f₁ x) (f₂ x) / 3
  have hε : 0 < ε := by positivity [dist_pos.mpr hne]
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.continuousOn_iff.mp hf₁ x hx ε hε
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousOn_iff.mp hf₂ x hx ε hε
  let V : Set Cartesian := U ∩ Metric.ball x (min δ₁ δ₂)
  have hVOpen : IsOpen V := hU.inter Metric.isOpen_ball
  have hVPos : 0 < volume V :=
    hVOpen.measure_pos volume ⟨x, hx, Metric.mem_ball_self (lt_min hδ₁ hδ₂)⟩
  have hVSub : V ⊆ U ∩ {y | f₁ y ≠ f₂ y} := fun y hy => ⟨hy.1, fun heq => by
    have h1y := hB₁ y hy.1 (lt_of_lt_of_le hy.2 (min_le_left _ _))
    have h2y := hB₂ y hy.1 (lt_of_lt_of_le hy.2 (min_le_right _ _))
    have htri := dist_triangle_right (f₁ x) (f₂ x) (f₁ y)
    rw [dist_comm (f₁ x) (f₁ y), dist_comm (f₂ x) (f₁ y)] at htri
    rw [← heq] at h2y
    have hPos : 0 < dist (f₁ x) (f₂ x) := dist_pos.mpr hne
    dsimp only [ε] at h1y h2y
    linarith⟩
  exact hVPos.ne' (measure_mono_null hVSub hZero)

private theorem eqOn_closure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {O : Set Cartesian} {f₁ f₂ : Cartesian → E}
    (hEq : EqOn f₁ f₂ O)
    (hf₁ : ContinuousOn f₁ (closure O)) (hf₂ : ContinuousOn f₂ (closure O)) :
    EqOn f₁ f₂ (closure O) := by
  intro x hx
  obtain ⟨u, huO, huLim⟩ := mem_closure_iff_seq_limit.mp hx
  have hLimWithin : Tendsto u atTop (𝓝[closure O] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨huLim, Eventually.of_forall fun n => subset_closure (huO n)⟩
  have h1 : Tendsto (fun n => f₁ (u n)) atTop (𝓝 (f₁ x)) := (hf₁ x hx).tendsto.comp hLimWithin
  have h2 : Tendsto (fun n => f₂ (u n)) atTop (𝓝 (f₂ x)) := (hf₂ x hx).tendsto.comp hLimWithin
  have h12 : (fun n => f₁ (u n)) = (fun n => f₂ (u n)) := funext fun n => hEq (huO n)
  exact tendsto_nhds_unique (h12 ▸ h1) h2

private theorem mem_closure_overlap_slab {a b : ℝ} (hab : a < b) {x : Cartesian}
    (hxC : x ∈ cylinderClosure) (hx2 : x 2 ∈ Icc a b) :
    x ∈ closure {y ∈ graphTube unitCylH | y 2 ∈ Ioo a b} := by
  let mid : ℝ := (a + b) / 2
  let seq : ℕ → Cartesian := fun k =>
    let ε : ℝ := 1 / ((k : ℝ) + 2)
    (1 - ε) • WithLp.toLp 2 ![x 0, x 1, 0] +
      axialShift ((1 - ε) * x 2 + ε * mid)
  have hMem (k : ℕ) : seq k ∈ {y ∈ graphTube unitCylH | y 2 ∈ Ioo a b} := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hε1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hkpos]; linarith
    have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
    have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith
    have hAx : (seq k) 2 = (1 - 1 / ((k : ℝ) + 2)) * x 2 + (1 / ((k : ℝ) + 2)) * mid := by
      simp [seq, axialShift, PiLp.add_apply, PiLp.smul_apply]
    have hT : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
        (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
      ext i; fin_cases i <;> simp [seq, axialShift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · change ‖(WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse)‖ < unitCylH ((seq k) 2)
      rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
      have hxTr := (mem_cylinderClosure_iff x).mp hxC
      calc
        (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
            ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hxTr hc0.le
        _ < 1 * 1 := mul_lt_mul_of_pos_right hc1 zero_lt_one
        _ = 1 := one_mul 1
    · rw [hAx]
      have hmidA : a < mid := by dsimp only [mid]; linarith
      have hmidB : mid < b := by dsimp only [mid]; linarith
      exact ⟨by nlinarith [hx2.1], by nlinarith [hx2.2]⟩
  have hLim : Tendsto seq atTop (𝓝 x) := by
    have hε : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      rw [show (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
          (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k => k + 1) by
        ext k; simp [Nat.cast_add]; ring]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h1ε : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hε
    have hPart1 : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) • WithLp.toLp 2 ![x 0, x 1, 0])
        atTop (𝓝 (WithLp.toLp 2 ![x 0, x 1, 0])) := by
      simpa only [one_smul] using h1ε.smul (tendsto_const_nhds (x := WithLp.toLp 2 ![x 0, x 1, 0]))
    have hAxLim : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) * x 2 + (1 / ((k : ℝ) + 2)) * mid)
        atTop (𝓝 (x 2)) := by
      simpa only [one_mul, zero_mul, add_zero] using
        (h1ε.mul tendsto_const_nhds).add (hε.mul tendsto_const_nhds)
    have hPart2 : Tendsto (fun k : ℕ => axialShift ((1 - 1 / ((k : ℝ) + 2)) * x 2 +
        (1 / ((k : ℝ) + 2)) * mid)) atTop (𝓝 (axialShift (x 2))) :=
      (continuous_id.smul continuous_const).continuousAt.tendsto.comp hAxLim
    have hX : WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2) = x := by
      ext i; fin_cases i <;> simp [axialShift]
    rw [← hX]
    exact hPart1.add hPart2
  exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩

private theorem wallLpData_add {σ M : ℝ} (hM0 : 0 ≤ M)
    (g_r₁ g_r₂ : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z₁ g_z₂ : ZeroMeanLineSupportedHolder σ M) :
    wallLpData hM0 (g_r₁ + g_r₂) (g_z₁ + g_z₂) =
      wallLpData hM0 g_r₁ g_z₁ + wallLpData hM0 g_r₂ g_z₂ := by
  refine Lp.ext ?_
  have h1 := wallLpData_ae hM0 (g_r₁ + g_r₂) (g_z₁ + g_z₂)
  have h2 := wallLpData_ae hM0 g_r₁ g_z₁
  have h3 := wallLpData_ae hM0 g_r₂ g_z₂
  have hAdd := Lp.coeFn_add (wallLpData hM0 g_r₁ g_z₁) (wallLpData hM0 g_r₂ g_z₂)
  filter_upwards [h1, h2, h3, hAdd] with q hq1 hq2 hq3 hqAdd
  rw [hq1, hqAdd, Pi.add_apply, hq2, hq3]
  rw [cylinderWallVector_wallParam, cylinderWallVector_wallParam, cylinderWallVector_wallParam]
  change (g_r₁.onReal q.2 + g_r₂.onReal q.2) • radialUnit q.1 +
      (g_z₁.val.onReal q.2 + g_z₂.val.onReal q.2) • axialVector =
    (g_r₁.onReal q.2 • radialUnit q.1 + g_z₁.val.onReal q.2 • axialVector) +
      (g_r₂.onReal q.2 • radialUnit q.1 + g_z₂.val.onReal q.2 • axialVector)
  rw [add_smul, add_smul]
  abel

private theorem wallLpData_smul {σ M : ℝ} (hM0 : 0 ≤ M) (a : ℝ)
    (g_r : LineSupportedHolderProfile 0 σ (M + 1))
    (g_z : ZeroMeanLineSupportedHolder σ M) :
    wallLpData hM0 (a • g_r) (a • g_z) = a • wallLpData hM0 g_r g_z := by
  refine Lp.ext ?_
  have h1 := wallLpData_ae hM0 (a • g_r) (a • g_z)
  have h2 := wallLpData_ae hM0 g_r g_z
  have hSm := Lp.coeFn_smul a (wallLpData hM0 g_r g_z)
  filter_upwards [h1, h2, hSm] with q hq1 hq2 hqSm
  rw [hq1, hqSm, Pi.smul_apply, hq2]
  rw [cylinderWallVector_wallParam, cylinderWallVector_wallParam]
  change (a * g_r.onReal q.2) • radialUnit q.1 + (a * g_z.val.onReal q.2) • axialVector =
    a • (g_r.onReal q.2 • radialUnit q.1 + g_z.val.onReal q.2 • axialVector)
  rw [smul_add, smul_smul, smul_smul]

private theorem columnsPhiLp_add {σ M : ℝ} (hM0 : 0 ≤ M) (Φ₁ Φ₂ : CylinderO2Tensor σ M) :
    columnsPhiLp hM0 (Φ₁ + Φ₂) = columnsPhiLp hM0 Φ₁ + columnsPhiLp hM0 Φ₂ := by
  refine Lp.ext ?_
  have h1 := (columnsPhi_memLp hM0 (Φ₁ + Φ₂)).coeFn_toLp
  have h2 := (columnsPhi_memLp hM0 Φ₁).coeFn_toLp
  have h3 := (columnsPhi_memLp hM0 Φ₂).coeFn_toLp
  have hAdd := Lp.coeFn_add (columnsPhiLp hM0 Φ₁) (columnsPhiLp hM0 Φ₂)
  filter_upwards [h1, h2, h3, hAdd, ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet]
    with x hx1 hx2 hx3 hxAdd hxΩ
  rw [hxAdd, Pi.add_apply]
  dsimp only [columnsPhiLp] at hx1 hx2 hx3 ⊢
  rw [hx1, hx2, hx3]
  have hxC := subset_cylinderClosure_of_mem_tube hxΩ
  rw [CylinderHolder.toCartesian_apply_mem _ hxC,
    CylinderHolder.toCartesian_apply_mem _ hxC,
    CylinderHolder.toCartesian_apply_mem _ hxC]
  change columns (Φ₁.1.1 ⟨x, hxC⟩ + Φ₂.1.1 ⟨x, hxC⟩) =
    columns (Φ₁.1.1 ⟨x, hxC⟩) + columns (Φ₂.1.1 ⟨x, hxC⟩)
  rw [map_add]

private theorem columnsPhiLp_smul {σ M : ℝ} (hM0 : 0 ≤ M) (a : ℝ) (Φ : CylinderO2Tensor σ M) :
    columnsPhiLp hM0 (a • Φ) = a • columnsPhiLp hM0 Φ := by
  refine Lp.ext ?_
  have h1 := (columnsPhi_memLp hM0 (a • Φ)).coeFn_toLp
  have h2 := (columnsPhi_memLp hM0 Φ).coeFn_toLp
  have hSm := Lp.coeFn_smul a (columnsPhiLp hM0 Φ)
  filter_upwards [h1, h2, hSm, ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet]
    with x hx1 hx2 hxSm hxΩ
  rw [hxSm, Pi.smul_apply]
  dsimp only [columnsPhiLp] at hx1 hx2 ⊢
  rw [hx1, hx2]
  have hxC := subset_cylinderClosure_of_mem_tube hxΩ
  rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC]
  change columns (a • Φ.1.1 ⟨x, hxC⟩) = a • columns (Φ.1.1 ⟨x, hxC⟩)
  rw [map_smul]

private theorem qScalar_add {σ M : ℝ} (hM0 : 0 ≤ M) (q₁ q₂ : CylinderO2Scalar σ M) :
    qScalar hM0 (q₁ + q₂) = qScalar hM0 q₁ + qScalar hM0 q₂ := by
  apply Subtype.ext
  refine Lp.ext ?_
  have h1 := (qScalar_memLp hM0 (q₁ + q₂)).coeFn_toLp
  have h2 := (qScalar_memLp hM0 q₁).coeFn_toLp
  have h3 := (qScalar_memLp hM0 q₂).coeFn_toLp
  have hAdd := Lp.coeFn_add (qScalar hM0 q₁ : ScalarLp (graphTube unitCylH))
    (qScalar hM0 q₂ : ScalarLp (graphTube unitCylH))
  filter_upwards [h1, h2, h3, hAdd, ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet]
    with x hx1 hx2 hx3 hxAdd hxΩ
  change ((qScalar_memLp hM0 (q₁ + q₂)).toLp (q₁ + q₂).1.1.toCartesian : Cartesian → ℝ) x =
    ((qScalar hM0 q₁ : ScalarLp (graphTube unitCylH)) +
      (qScalar hM0 q₂ : ScalarLp (graphTube unitCylH)) : ScalarLp (graphTube unitCylH)) x
  rw [hx1, hxAdd, Pi.add_apply]
  change (q₁ + q₂).1.1.toCartesian x =
    (((qScalar_memLp hM0 q₁).toLp q₁.1.1.toCartesian : Cartesian → ℝ) x) +
      (((qScalar_memLp hM0 q₂).toLp q₂.1.1.toCartesian : Cartesian → ℝ) x)
  rw [hx2, hx3]
  have hxC := subset_cylinderClosure_of_mem_tube hxΩ
  rw [CylinderHolder.toCartesian_apply_mem _ hxC,
    CylinderHolder.toCartesian_apply_mem _ hxC,
    CylinderHolder.toCartesian_apply_mem _ hxC]
  rfl

private theorem qScalar_smul {σ M : ℝ} (hM0 : 0 ≤ M) (a : ℝ) (q : CylinderO2Scalar σ M) :
    qScalar hM0 (a • q) = a • qScalar hM0 q := by
  apply Subtype.ext
  refine Lp.ext ?_
  have h1 := (qScalar_memLp hM0 (a • q)).coeFn_toLp
  have h2 := (qScalar_memLp hM0 q).coeFn_toLp
  have hSm := Lp.coeFn_smul a (qScalar hM0 q : ScalarLp (graphTube unitCylH))
  filter_upwards [h1, h2, hSm, ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet]
    with x hx1 hx2 hxSm hxΩ
  change ((qScalar_memLp hM0 (a • q)).toLp (a • q).1.1.toCartesian : Cartesian → ℝ) x =
    ((a • (qScalar hM0 q : ScalarLp (graphTube unitCylH)) : ScalarLp (graphTube unitCylH))) x
  rw [hx1, hxSm, Pi.smul_apply]
  change (a • q).1.1.toCartesian x =
    a • ((qScalar_memLp hM0 q).toLp q.1.1.toCartesian : Cartesian → ℝ) x
  rw [hx2]
  have hxC := subset_cylinderClosure_of_mem_tube hxΩ
  rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC]
  rfl

private theorem wallLpData_pairing_add {σ M : ℝ} (hM0 : 0 ≤ M)
    (w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top)
    (y₁ y₂ : Prop01O2DataSpace σ M) :
    (∫ q : WallParameter,
        ⟪wallLpData hM0 (y₁ + y₂).2.2.1 (y₁ + y₂).2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
      (∫ q : WallParameter, ⟪wallLpData hM0 y₁.2.2.1 y₁.2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) +
      ∫ q : WallParameter, ⟪wallLpData hM0 y₂.2.2.1 y₂.2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) := by
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let μ := (graphWallMeasure unitCylH).restrict {p : ℝ × ℝ | p.2 ∈ Icc (-(M + 1)) (M + 1)}
  have hνμ : ν = μ := by
    change wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) =
      (graphWallMeasure unitCylH).restrict {p : ℝ × ℝ | p.2 ∈ Icc (-(M + 1)) (M + 1)}
    rw [wallCutMeasure]
    exact congrArg ((graphWallMeasure unitCylH).restrict) rfl
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  let jw : Lemma03SlabFullLift.SlabJet (Lemma03WallPolar.volumeCut unitCylH (Icc (-(M + 1)) (M + 1))) :=
    wallJetOfRep w (M + 1)
  obtain ⟨T, _, hT⟩ := Lemma03PhysicalWallLoad.exists_physicalWallTrace (unitCylH_contDiff 1)
    (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have hMemR : MemLp (radialTraceValue jw) 2 μ := by
    rw [← hνμ]
    exact (Lp.memLp (T jw)).ae_eq (hT jw)
  let Tr : WallLp unitCylH (M + 1) := hMemR.toLp (radialTraceValue jw)
  have hPair (G : WallLp unitCylH (M + 1)) :
      (∫ q : WallParameter, ⟪G q, radialTraceValue jw q⟫_ℝ ∂ν) = ⟪G, Tr⟫_ℝ := by
    rw [hνμ, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (hMemR.coeFn_toLp.symm.mono fun q hq => by
      dsimp only [Tr]; rw [hq])
  change (∫ q : WallParameter,
      ⟪wallLpData hM0 (y₁ + y₂).2.2.1 (y₁ + y₂).2.2.2 q, radialTraceValue jw q⟫_ℝ ∂ν) =
      (∫ q : WallParameter, ⟪wallLpData hM0 y₁.2.2.1 y₁.2.2.2 q, radialTraceValue jw q⟫_ℝ ∂ν) +
      ∫ q : WallParameter, ⟪wallLpData hM0 y₂.2.2.1 y₂.2.2.2 q, radialTraceValue jw q⟫_ℝ ∂ν
  have hAdd1 : (y₁ + y₂).2.2.1 = y₁.2.2.1 + y₂.2.2.1 := rfl
  have hAdd2 : (y₁ + y₂).2.2.2 = y₁.2.2.2 + y₂.2.2.2 := rfl
  rw [hAdd1, hAdd2, hPair, hPair, hPair, wallLpData_add hM0 y₁.2.2.1 y₂.2.2.1 y₁.2.2.2 y₂.2.2.2,
    inner_add_left]

private theorem wallLpData_pairing_smul {σ M : ℝ} (hM0 : 0 ≤ M) (a : ℝ)
    (w : TubeRep unitCylH continuous_const unitSlab_one_volume_lt_top)
    (y : Prop01O2DataSpace σ M) :
    (∫ q : WallParameter,
        ⟪wallLpData hM0 (a • y).2.2.1 (a • y).2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
        ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
      a * ∫ q : WallParameter, ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q,
          radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) := by
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let μ := (graphWallMeasure unitCylH).restrict {p : ℝ × ℝ | p.2 ∈ Icc (-(M + 1)) (M + 1)}
  have hνμ : ν = μ := by
    change wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1)) =
      (graphWallMeasure unitCylH).restrict {p : ℝ × ℝ | p.2 ∈ Icc (-(M + 1)) (M + 1)}
    rw [wallCutMeasure]
    exact congrArg ((graphWallMeasure unitCylH).restrict) rfl
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  let jw : Lemma03SlabFullLift.SlabJet (Lemma03WallPolar.volumeCut unitCylH (Icc (-(M + 1)) (M + 1))) :=
    wallJetOfRep w (M + 1)
  obtain ⟨T, _, hT⟩ := Lemma03PhysicalWallLoad.exists_physicalWallTrace (unitCylH_contDiff 1)
    (fun z => (unitCylH_radius z).1) (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have hMemR : MemLp (radialTraceValue jw) 2 μ := by
    rw [← hνμ]
    exact (Lp.memLp (T jw)).ae_eq (hT jw)
  let Tr : WallLp unitCylH (M + 1) := hMemR.toLp (radialTraceValue jw)
  have hPair (G : WallLp unitCylH (M + 1)) :
      (∫ q : WallParameter, ⟪G q, radialTraceValue jw q⟫_ℝ ∂ν) = ⟪G, Tr⟫_ℝ := by
    rw [hνμ, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (hMemR.coeFn_toLp.symm.mono fun q hq => by
      dsimp only [Tr]; rw [hq])
  change (∫ q : WallParameter,
      ⟪wallLpData hM0 (a • y).2.2.1 (a • y).2.2.2 q, radialTraceValue jw q⟫_ℝ ∂ν) =
      a * ∫ q : WallParameter, ⟪wallLpData hM0 y.2.2.1 y.2.2.2 q, radialTraceValue jw q⟫_ℝ ∂ν
  have hSm1 : (a • y).2.2.1 = a • y.2.2.1 := rfl
  have hSm2 : (a • y).2.2.2 = a • y.2.2.2 := rfl
  rw [hSm1, hSm2, hPair, hPair, wallLpData_smul hM0 a y.2.2.1 y.2.2.2, real_inner_smul_left]

private def cylinderWeakSolution_add {σ M : ℝ} (hM : 1 ≤ M) {y₁ y₂ : Prop01O2DataSpace σ M}
    (s₁ : CylinderWeakSolution hM y₁) (s₂ : CylinderWeakSolution hM y₂) :
    CylinderWeakSolution hM (y₁ + y₂) where
  u := s₁.u.add s₂.u
  p := s₁.p + s₂.p
  div_eq := by
    have hM0 : 0 ≤ M := by linarith
    change divergenceLp (graphTube unitCylH) (s₁.u.gradient + s₂.u.gradient) = _
    rw [map_add, s₁.div_eq, s₂.div_eq]
    exact (congrArg Subtype.val (qScalar_add hM0 y₁.2.1 y₂.2.1)).symm
  weak_rep w := by
    have hM0 : 0 ≤ M := by linarith
    have hGrad : (s₁.u.add s₂.u).gradient = s₁.u.gradient + s₂.u.gradient := rfl
    have hp : ((s₁.p + s₂.p : invariantScalars (continuous_const : Continuous unitCylH)) :
        ScalarLp (graphTube unitCylH)) = (s₁.p : ScalarLp _) + (s₂.p : ScalarLp _) := rfl
    have hPhi : columnsPhiLp hM0 (y₁ + y₂).1 = columnsPhiLp hM0 y₁.1 + columnsPhiLp hM0 y₂.1 :=
      columnsPhiLp_add hM0 y₁.1 y₂.1
    have hL1 : ⟪strainCoordinates (graphTube unitCylH) (s₁.u.add s₂.u).gradient,
        strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ =
        ⟪strainCoordinates (graphTube unitCylH) s₁.u.gradient,
          strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ +
        ⟪strainCoordinates (graphTube unitCylH) s₂.u.gradient,
          strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ :=
      (congrArg (fun z => ⟪z, strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ)
        ((congrArg (strainCoordinates (graphTube unitCylH)) hGrad).trans
          (ContinuousLinearMap.map_add (strainCoordinates (graphTube unitCylH))
            s₁.u.gradient s₂.u.gradient))).trans
        (inner_add_left (strainCoordinates (graphTube unitCylH) s₁.u.gradient)
          (strainCoordinates (graphTube unitCylH) s₂.u.gradient)
          (strainCoordinates (graphTube unitCylH) w.gradient))
    have hL2 : ⟪((s₁.p + s₂.p : invariantScalars (continuous_const : Continuous unitCylH)) :
          ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ =
        ⟪(s₁.p : ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ +
        ⟪(s₂.p : ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ :=
      (congrArg (fun z => ⟪z, divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ) hp).trans
        (inner_add_left (s₁.p : ScalarLp (graphTube unitCylH))
          (s₂.p : ScalarLp (graphTube unitCylH)) (divergenceLp (graphTube unitCylH) w.gradient))
    have hR2 : ⟪columnsPhiLp hM0 (y₁ + y₂).1,
          columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ =
        ⟪columnsPhiLp hM0 y₁.1, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ +
        ⟪columnsPhiLp hM0 y₂.1, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ :=
      (congrArg (fun z =>
          ⟪z, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ) hPhi).trans
        (inner_add_left (columnsPhiLp hM0 y₁.1) (columnsPhiLp hM0 y₂.1)
          (columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient))
    have hLHS : 2 * ⟪strainCoordinates (graphTube unitCylH) (s₁.u.add s₂.u).gradient,
        strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ -
        ⟪((s₁.p + s₂.p : invariantScalars (continuous_const : Continuous unitCylH)) :
            ScalarLp (graphTube unitCylH)),
          divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ =
        (2 * ⟪strainCoordinates (graphTube unitCylH) s₁.u.gradient,
            strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ -
          ⟪(s₁.p : ScalarLp (graphTube unitCylH)),
            divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ) +
        (2 * ⟪strainCoordinates (graphTube unitCylH) s₂.u.gradient,
            strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ -
          ⟪(s₂.p : ScalarLp (graphTube unitCylH)),
            divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ) := by
      rw [hL1, hL2]; ring
    have hRHS : (∫ q : WallParameter,
          ⟪wallLpData hM0 (y₁ + y₂).2.2.1 (y₁ + y₂).2.2.2 q,
            radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
          ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) -
        ⟪columnsPhiLp hM0 (y₁ + y₂).1,
          columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ =
        ((∫ q : WallParameter, ⟪wallLpData hM0 y₁.2.2.1 y₁.2.2.2 q,
            radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
            ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) -
          ⟪columnsPhiLp hM0 y₁.1,
            columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ) +
        ((∫ q : WallParameter, ⟪wallLpData hM0 y₂.2.2.1 y₂.2.2.2 q,
            radialTraceValue (wallJetOfRep w (M + 1)) q⟫_ℝ
            ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) -
          ⟪columnsPhiLp hM0 y₂.1,
            columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ) := by
      rw [wallLpData_pairing_add hM0 w y₁ y₂, hR2]; ring
    exact hLHS.trans ((congrArg₂ (· + ·) (s₁.weak_rep w) (s₂.weak_rep w)).trans hRHS.symm)

private def cylinderWeakSolution_smul {σ M : ℝ} (hM : 1 ≤ M) (a : ℝ) {y : Prop01O2DataSpace σ M}
    (s : CylinderWeakSolution hM y) :
    CylinderWeakSolution hM (a • y) where
  u := s.u.smul a
  p := a • s.p
  div_eq := by
    have hM0 : 0 ≤ M := by linarith
    change divergenceLp (graphTube unitCylH) (a • s.u.gradient) = _
    rw [map_smul, s.div_eq]
    exact (congrArg Subtype.val (qScalar_smul hM0 a y.2.1)).symm
  weak_rep w := by
    have hM0 : 0 ≤ M := by linarith
    have hGrad : (s.u.smul a).gradient = a • s.u.gradient := rfl
    have hp : ((a • s.p : invariantScalars (continuous_const : Continuous unitCylH)) :
        ScalarLp (graphTube unitCylH)) = a • (s.p : ScalarLp _) := rfl
    have hPhi : columnsPhiLp hM0 (a • y).1 = a • columnsPhiLp hM0 y.1 :=
      columnsPhiLp_smul hM0 a y.1
    have hMul := congrArg (a * ·) (s.weak_rep w)
    rw [mul_sub, mul_sub, ← mul_assoc, mul_comm a 2, mul_assoc] at hMul
    have hL1 : ⟪strainCoordinates (graphTube unitCylH) (s.u.smul a).gradient,
        strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ =
        a * ⟪strainCoordinates (graphTube unitCylH) s.u.gradient,
          strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ :=
      (congrArg (fun z => ⟪z, strainCoordinates (graphTube unitCylH) w.gradient⟫_ℝ)
        ((congrArg (strainCoordinates (graphTube unitCylH)) hGrad).trans
          (ContinuousLinearMap.map_smul (strainCoordinates (graphTube unitCylH)) a s.u.gradient))).trans
        (real_inner_smul_left (strainCoordinates (graphTube unitCylH) s.u.gradient)
          (strainCoordinates (graphTube unitCylH) w.gradient) a)
    have hL2 : ⟪((a • s.p : invariantScalars (continuous_const : Continuous unitCylH)) :
          ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ =
        a * ⟪(s.p : ScalarLp (graphTube unitCylH)), divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ :=
      (congrArg (fun z => ⟪z, divergenceLp (graphTube unitCylH) w.gradient⟫_ℝ) hp).trans
        (real_inner_smul_left (s.p : ScalarLp (graphTube unitCylH))
          (divergenceLp (graphTube unitCylH) w.gradient) a)
    have hR2 : ⟪columnsPhiLp hM0 (a • y).1,
          columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ =
        a * ⟪columnsPhiLp hM0 y.1, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ :=
      (congrArg (fun z =>
          ⟪z, columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient⟫_ℝ) hPhi).trans
        (real_inner_smul_left (columnsPhiLp hM0 y.1)
          (columns.compLpL 2 (volume.restrict (graphTube unitCylH)) w.gradient) a)
    rw [hL1, hL2, wallLpData_pairing_smul hM0 a w y, hR2]
    exact hMul

private theorem meridianPoint_mem_cylinderTube {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    meridianPoint r z ∈ graphTube unitCylH := by
  change ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ < unitCylH z
  have ht : (WithLp.toLp 2 ![r, 0] : Transverse) = r • (WithLp.toLp 2 ![1, 0] : Transverse) := by
    ext i; fin_cases i <;> simp
  have h1 : ‖(WithLp.toLp 2 ![1, 0] : Transverse)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, h1, mul_one, unitCylH]
  exact hr1

private theorem meridianPoint_mem_cylinderClosure {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    meridianPoint r z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have ht : (WithLp.toLp 2 ![meridianPoint r z 0, meridianPoint r z 1] : Transverse) =
      r • (WithLp.toLp 2 ![1, 0] : Transverse) := by
    ext i; fin_cases i <;> simp [meridianPoint]
  have h1 : ‖(WithLp.toLp 2 ![1, 0] : Transverse)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, h1, mul_one]
  exact hr1

private theorem hasDerivAt_meridianPoint_axial (r z : ℝ) :
    HasDerivAt (fun t : ℝ => meridianPoint r t) (EuclideanSpace.single 2 1) z := by
  have heq : (fun t : ℝ => meridianPoint r t) =
      fun t : ℝ => WithLp.toLp 2 ![r, 0, 0] + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext t i; fin_cases i <;> simp [meridianPoint]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z :=
    (hasDerivAt_id z).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  simpa only [one_smul] using h1.const_add (WithLp.toLp 2 ![r, 0, 0])

private theorem hasDerivAt_meridianPoint_radial (r z : ℝ) :
    HasDerivAt (fun t : ℝ => meridianPoint t z) (EuclideanSpace.single 0 1) r := by
  have heq : (fun t : ℝ => meridianPoint t z) =
      fun t : ℝ => WithLp.toLp 2 ![0, 0, z] + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext t i; fin_cases i <;> simp [meridianPoint]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) r :=
    (hasDerivAt_id r).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  simpa only [one_smul] using h1.const_add (WithLp.toLp 2 ![0, 0, z])

private theorem continuous_meridianPoint : Continuous (fun p : ℝ × ℝ => meridianPoint p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> [exact continuous_fst; exact continuous_const; exact continuous_snd]

private theorem meridian_trace_hasDerivAt {u : Cartesian → Cartesian} {A : Cartesian → Tensor}
    (hUCont : ContinuousOn u cylinderClosure) (hACont : ContinuousOn A cylinderClosure)
    (hDiff : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A x) x) (i : Fin 3) (z : ℝ) :
    HasDerivAt (fun t : ℝ => u (meridianPoint 1 t) i)
      (A (meridianPoint 1 z) (EuclideanSpace.single 2 1) i) z := by
  let g : ℝ → ℝ := fun t => A (meridianPoint 1 t) (EuclideanSpace.single 2 1) i
  have hgCont : Continuous g := by
    have hMap : Continuous (fun t : ℝ => meridianPoint 1 t) :=
      continuous_meridianPoint.comp (continuous_const.prodMk continuous_id)
    have hAC : Continuous (fun t : ℝ => A (meridianPoint 1 t)) :=
      hACont.comp_continuous hMap fun t => meridianPoint_mem_cylinderClosure zero_le_one le_rfl
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp hAC)
  have hFund (z₁ : ℝ) :
      u (meridianPoint 1 z₁) i - u (meridianPoint 1 0) i = ∫ t in (0 : ℝ)..z₁, g t := by
    have hSub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
        u (meridianPoint r z₁) i - u (meridianPoint r 0) i =
          ∫ t in (0 : ℝ)..z₁, A (meridianPoint r t) (EuclideanSpace.single 2 1) i := by
      have hDer : ∀ t ∈ uIcc (0 : ℝ) z₁,
          HasDerivAt (fun s : ℝ => u (meridianPoint r s) i)
            (A (meridianPoint r t) (EuclideanSpace.single 2 1) i) t := fun t _ => by
        have hMem := meridianPoint_mem_cylinderTube (z := t) hr0.le hr1
        have hu := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (meridianPoint r t) (hDiff _ hMem)
        convert hu.comp_hasDerivAt t (hasDerivAt_meridianPoint_axial r t) using 1 <;> rfl
      have hInt : IntervalIntegrable (fun t => A (meridianPoint r t) (EuclideanSpace.single 2 1) i)
          volume 0 z₁ := by
        have hMap : Continuous (fun t : ℝ => meridianPoint r t) :=
          continuous_meridianPoint.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ => A (meridianPoint r t)) :=
          hACont.comp_continuous hMap fun t => meridianPoint_mem_cylinderClosure hr0.le hr1.le
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp
            hAC)).intervalIntegrable 0 z₁
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt).symm
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) :=
      isCompact_Icc.prod isCompact_uIcc
    have hAC2 : ContinuousOn (fun p : ℝ × ℝ => A (meridianPoint p.1 p.2) (EuclideanSpace.single 2 1) i)
        (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) := by
      have hC0 : ContinuousOn (fun p : ℝ × ℝ => A (meridianPoint p.1 p.2))
          (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) :=
        hACont.comp continuous_meridianPoint.continuousOn fun p hp =>
          meridianPoint_mem_cylinderClosure hp.1.1 hp.1.2
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn hC0)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hAC2
    have hNhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
    have hLimL : Tendsto (fun r : ℝ => u (meridianPoint r z₁) i - u (meridianPoint r 0) i)
        (𝓝[<] 1) (𝓝 (u (meridianPoint 1 z₁) i - u (meridianPoint 1 0) i)) := by
      have hU_cont (z0 : ℝ) : ContinuousWithinAt (fun r : ℝ => u (meridianPoint r z0) i) (Icc 0 1) 1 := by
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp_continuousWithinAt
          (hUCont.continuousWithinAt (meridianPoint_mem_cylinderClosure (z := z0) zero_le_one le_rfl))
        have h2 : ContinuousWithinAt (fun r : ℝ => meridianPoint r z0) (Icc 0 1) 1 :=
          (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
        exact h1.comp (f := fun r : ℝ => meridianPoint r z0) h2
          (fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)
      exact ((hU_cont z₁).mono_left (nhdsWithin_le_iff.mpr hNhds)).sub
        ((hU_cont 0).mono_left (nhdsWithin_le_iff.mpr hNhds))
    have hLimR : Tendsto (fun r : ℝ => ∫ t in (0 : ℝ)..z₁, A (meridianPoint r t) (EuclideanSpace.single 2 1) i)
        (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..z₁, g t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => max B 0) ?_ ?_ (intervalIntegrable_const) ?_
      · refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr => ?_
        have hMap : Continuous (fun t : ℝ => meridianPoint r t) :=
          continuous_meridianPoint.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ => A (meridianPoint r t)) :=
          hACont.comp_continuous hMap fun t => meridianPoint_mem_cylinderClosure hr.1.le hr.2.le
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp
            hAC)).aestronglyMeasurable
      · refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr =>
          Eventually.of_forall fun t ht => ?_
        exact (hB (r, t) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)
      · refine Eventually.of_forall fun t _ => ?_
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp_continuousWithinAt
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.continuousAt.comp_continuousWithinAt
            (hACont.continuousWithinAt (meridianPoint_mem_cylinderClosure (z := t) zero_le_one le_rfl)))
        have h2 : ContinuousWithinAt (fun r : ℝ => meridianPoint r t) (Icc 0 1) 1 :=
          (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
        exact (h1.comp (f := fun r : ℝ => meridianPoint r t) h2
          (fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)).mono_left
          (nhdsWithin_le_iff.mpr hNhds)
    have hEv : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        u (meridianPoint r z₁) i - u (meridianPoint r 0) i =
          ∫ t in (0 : ℝ)..z₁, A (meridianPoint r t) (EuclideanSpace.single 2 1) i :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr => hSub r hr.1 hr.2
    exact tendsto_nhds_unique (hLimL.congr' hEv) hLimR
  have hEq : (fun z₁ : ℝ => u (meridianPoint 1 z₁) i) =
      fun z₁ : ℝ => u (meridianPoint 1 0) i + ∫ t in (0 : ℝ)..z₁, g t := by
    ext z₁; linarith [hFund z₁]
  rw [hEq]
  exact (intervalIntegral.integral_hasDerivAt_right (hgCont.intervalIntegrable 0 z)
    (hgCont.stronglyMeasurableAtFilter volume (𝓝 z)) hgCont.continuousAt).const_add _

private theorem sectionAxialMean_hasDerivAt {u : Cartesian → Cartesian} {A : Cartesian → Tensor}
    (hUCont : ContinuousOn u cylinderClosure) (hACont : ContinuousOn A cylinderClosure)
    (hDiff : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A x) x) (z : ℝ) :
    HasDerivAt (sectionAxialMean unitCylH u)
      (2 * ∫ r in (0 : ℝ)..1, r * A (meridianPoint r z) (EuclideanSpace.single 2 1) 2) z := by
  let g : ℝ → ℝ → ℝ := fun r t => r * A (meridianPoint r t) (EuclideanSpace.single 2 1) 2
  let dg : ℝ → ℝ := fun t => 2 * ∫ r in (0 : ℝ)..1, g r t
  have hGContOn (a b : ℝ) : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    have hC0 : ContinuousOn (fun p : ℝ × ℝ => A (meridianPoint p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
      hACont.comp continuous_meridianPoint.continuousOn fun p hp =>
        meridianPoint_mem_cylinderClosure hp.1.1 hp.1.2
    have hC1 : ContinuousOn (fun p : ℝ × ℝ =>
        A (meridianPoint p.1 p.2) (EuclideanSpace.single 2 1) 2) (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn hC0)
    exact continuous_fst.continuousOn.mul hC1
  have hContDg : Continuous dg := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - 1) (t₀ + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hGContOn (t₀ - 1) (t₀ + 1))
    refine continuous_const.continuousAt.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max B 0) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun t => ?_
      have hC0 : ContinuousOn (fun r : ℝ => A (meridianPoint r t)) (Icc 0 1) :=
        hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
      have hCt : ContinuousOn (fun r : ℝ => g r t) (Icc 0 1) :=
        continuous_id.continuousOn.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn
              hC0))
      rw [uIoc_of_le zero_le_one]
      exact ((hCt.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc :
        AEStronglyMeasurable _ (volume.restrict (Ioc (0 : ℝ) 1)))
    · refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
        fun t ht => Eventually.of_forall fun r hr => ?_
      have hr' : r ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hr
        exact Ioc_subset_Icc_self hr
      exact (hB (r, t) ⟨hr', Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _)
    · refine Eventually.of_forall fun r hr => ?_
      have hr' : r ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hr
        exact Ioc_subset_Icc_self hr
      have hC0 : Continuous (fun t : ℝ => A (meridianPoint r t)) :=
        hACont.comp_continuous (continuous_meridianPoint.comp (continuous_const.prodMk continuous_id))
          fun _ => meridianPoint_mem_cylinderClosure hr'.1 hr'.2
      have hCr : Continuous (fun t : ℝ => g r t) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp hC0))
      exact hCr.continuousAt
  have hSwap (a b : ℝ) (hab : a ≤ b) :
      (∫ r in (0 : ℝ)..1, ∫ t in a..b, g r t) = ∫ t in a..b, ∫ r in (0 : ℝ)..1, g r t := by
    let μr := (volume : Measure ℝ).restrict (Ioc 0 1)
    let μt := (volume : Measure ℝ).restrict (Ioc a b)
    let _ : IsFiniteMeasure μr := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    let _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hGContOn a b)
    have hMemProd : ∀ᵐ p ∂(μr.prod μt), p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc a b := by
      dsimp only [μr, μt]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hIntProd : Integrable (fun p : ℝ × ℝ => g p.1 p.2) (μr.prod μt) := by
      have hAES : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (μr.prod μt) := by
        rw [show μr.prod μt = (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc a b) by
          dsimp only [μr, μt]; rw [Measure.prod_restrict]]
        exact ((hGContOn a b).mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc)
      exact (MemLp.of_bound hAES B (by
        filter_upwards [hMemProd] with p hp
        exact hB p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)).integrable one_le_two
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hab]
    rw [MeasureTheory.integral_integral_swap hIntProd]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
  have hDiffZ (z₁ : ℝ) :
      sectionAxialMean unitCylH u z₁ - sectionAxialMean unitCylH u 0 = ∫ t in (0 : ℝ)..z₁, dg t := by
    have hSec (t : ℝ) : sectionAxialMean unitCylH u t = 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint r t) 2 := by
      simp [sectionAxialMean, radialMean, unitCylH]
    have hIntU (t : ℝ) : IntervalIntegrable (fun r => r * u (meridianPoint r t) 2) volume 0 1 := by
      have hC0 : ContinuousOn (fun r => u (meridianPoint r t)) (Icc 0 1) :=
        hUCont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
      exact (continuous_id.continuousOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hC0)).intervalIntegrable_of_Icc
        zero_le_one
    have hSub : sectionAxialMean unitCylH u z₁ - sectionAxialMean unitCylH u 0 =
        2 * ∫ r in (0 : ℝ)..1, r * (u (meridianPoint r z₁) 2 - u (meridianPoint r 0) 2) := by
      rw [hSec z₁, hSec 0, ← mul_sub, ← intervalIntegral.integral_sub (hIntU z₁) (hIntU 0)]
      congr 1
      refine intervalIntegral.integral_congr fun r _ => by ring
    have hAE : (fun r => r * (u (meridianPoint r z₁) 2 - u (meridianPoint r 0) 2)) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)]
        fun r => ∫ t in (0 : ℝ)..z₁, g r t := by
      have hIoo : (Ioo (0 : ℝ) 1 : Set ℝ) ∈ ae (volume.restrict (Ioc (0 : ℝ) 1)) := by
        rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioo.compl]
        have hDiffSet : Ioc (0 : ℝ) 1 \ Ioo 0 1 = {1} := by
          ext r; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff]; constructor
          · rintro ⟨⟨h0, h1⟩, hnot⟩
            by_contra hne
            exact hnot ⟨h0, lt_of_le_of_ne h1 hne⟩
          · rintro rfl; exact ⟨⟨zero_lt_one, le_rfl⟩, fun h => h.2.ne rfl⟩
        have hSubDiff : (Ioo (0 : ℝ) 1)ᶜ ∩ Ioc (0 : ℝ) 1 = {1} := by
          rw [inter_comm, ← Set.sdiff_eq]
          exact hDiffSet
        rw [hSubDiff, Real.volume_singleton]
      filter_upwards [hIoo] with r hr
      have hDer : ∀ t ∈ uIcc (0 : ℝ) z₁,
          HasDerivAt (fun s : ℝ => u (meridianPoint r s) 2)
            (A (meridianPoint r t) (EuclideanSpace.single 2 1) 2) t := fun t _ => by
        have hMem := meridianPoint_mem_cylinderTube (z := t) hr.1.le hr.2
        have hu := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (meridianPoint r t)
          (hDiff _ hMem)
        convert hu.comp_hasDerivAt t (hasDerivAt_meridianPoint_axial r t) using 1 <;> rfl
      have hInt : IntervalIntegrable (fun t => A (meridianPoint r t) (EuclideanSpace.single 2 1) 2)
          volume 0 z₁ := by
        have hC0 : Continuous (fun t : ℝ => A (meridianPoint r t)) :=
          hACont.comp_continuous (continuous_meridianPoint.comp (continuous_const.prodMk continuous_id))
            fun _ => meridianPoint_mem_cylinderClosure hr.1.le hr.2.le
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp
            hC0)).intervalIntegrable 0 z₁
      have hFTC := (intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt).symm
      rw [hFTC, ← intervalIntegral.integral_const_mul]
    have hIntEq : (∫ r in (0 : ℝ)..1, r * (u (meridianPoint r z₁) 2 - u (meridianPoint r 0) 2)) =
        ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..z₁, g r t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae hAE
    have hSw : (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..z₁, g r t) =
        ∫ t in (0 : ℝ)..z₁, ∫ r in (0 : ℝ)..1, g r t := by
      rcases le_total 0 z₁ with hle | hge
      · exact hSwap 0 z₁ hle
      · rw [intervalIntegral.integral_symm z₁ 0]
        simp_rw [intervalIntegral.integral_symm z₁ 0]
        rw [intervalIntegral.integral_neg, hSwap z₁ 0 hge]
    rw [hSub, hIntEq, hSw, ← intervalIntegral.integral_const_mul]
  have hEq : sectionAxialMean unitCylH u =
      fun z₁ => sectionAxialMean unitCylH u 0 + ∫ t in (0 : ℝ)..z₁, dg t := by
    ext z₁; linarith [hDiffZ z₁]
  rw [hEq]
  exact (intervalIntegral.integral_hasDerivAt_right (hContDg.intervalIntegrable 0 z)
    (hContDg.stronglyMeasurableAtFilter volume (𝓝 z)) hContDg.continuousAt).const_add _

/-- Bundled linear inverse package on the fixed unit cylinder for `(σ, M)`. -/
structure LinearCylinderInverse (σ M : ℝ) where
  linVel : Prop01O2DataSpace σ M → Cartesian → Cartesian
  linGrad : Prop01O2DataSpace σ M →L[ℝ] CylinderHolder σ Tensor
  linPress : Prop01O2DataSpace σ M →L[ℝ] CylinderHolder σ ℝ
  linWallTrace : Prop01O2DataSpace σ M →L[ℝ] LineHolderProfile 1 σ
  linAxialWallDefect : Prop01O2DataSpace σ M →L[ℝ] LineHolderProfile 1 σ
  C : ℝ
  C_nonneg : 0 ≤ C
  op_bound : ‖linGrad‖ + ‖linPress‖ + ‖linWallTrace‖ + ‖linAxialWallDefect‖ ≤
    C * (1 + M) ^ (3 / 2 : ℝ)
  vel_add : ∀ y₁ y₂ x, x ∈ cylinderClosure → linVel (y₁ + y₂) x = linVel y₁ x + linVel y₂ x
  vel_smul : ∀ (a : ℝ) y x, x ∈ cylinderClosure → linVel (a • y) x = a • linVel y x
  vel_continuousOn : ∀ y, ContinuousOn (linVel y) cylinderClosure
  vel_hasFDerivAt : ∀ y, ∀ x ∈ graphTube unitCylH, HasFDerivAt (linVel y) ((linGrad y).toCartesian x) x
  vel_rotation : ∀ y (φ : ℝ) x, x ∈ cylinderClosure →
    linVel y (rotateCartesian φ x) = rotateCartesian φ (linVel y x)
  vel_reflection : ∀ y x, x ∈ cylinderClosure →
    linVel y (WithLp.toLp 2 ![x 0, -x 1, x 2]) = WithLp.toLp 2 ![linVel y x 0, -linVel y x 1, linVel y x 2]
  vel_swirlFree : ∀ y x, x ∈ cylinderClosure → -x 1 * linVel y x 0 + x 0 * linVel y x 1 = 0
  grad_rotation : ∀ y (φ : ℝ) x, x ∈ cylinderClosure →
    tensorConjugation (rotation (φ : Real.Angle))
      ((linGrad y).toCartesian (rotateCartesian φ x)) = (linGrad y).toCartesian x
  grad_reflection : ∀ y x, x ∈ cylinderClosure →
    tensorConjugation reflection
      ((linGrad y).toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])) = (linGrad y).toCartesian x
  press_rotation : ∀ y (φ : ℝ) x, x ∈ cylinderClosure →
    (linPress y).toCartesian (rotateCartesian φ x) = (linPress y).toCartesian x
  press_reflection : ∀ y x, x ∈ cylinderClosure →
    (linPress y).toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2]) = (linPress y).toCartesian x
  vel_centralMean : ∀ y, sectionMean unitCylH (linVel y) 0 = 0
  vel_sectionAxialMean_zero : ∀ y, sectionAxialMean unitCylH (linVel y) 0 = 0
  vel_locallyH1 : ∀ y (a b : ℝ),
    MemLp (linVel y) 2 (volume.restrict (rampSlab unitCylH (Icc a b))) ∧
    MemLp (linGrad y).toCartesian 2 (volume.restrict (rampSlab unitCylH (Icc a b)))
  grad_weakDerivative : ∀ y, WeakDerivative volume (graphTube unitCylH) (linVel y) (linGrad y).toCartesian
  grad_strainL2 : ∀ y, MemLp (fun x => strain ((linGrad y).toCartesian x)) 2
    (volume.restrict (graphTube unitCylH))
  press_L2 : ∀ y, MemLp (linPress y).toCartesian 2 (volume.restrict (graphTube unitCylH))
  grad_strain_l2_bound : ∀ y,
    (eLpNorm (fun x => columns ((linGrad y).toCartesian x)) 2 (volume.restrict (graphTube unitCylH))).toReal +
    (eLpNorm (linPress y).toCartesian 2 (volume.restrict (graphTube unitCylH))).toReal ≤
      C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
  grad_div : ∀ y, ∀ x ∈ graphTube unitCylH,
    divergenceOf ((linGrad y).toCartesian x) =
      (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian x
  weak_tubeTest : ∀ y φ, IsTubeTest φ →
    (∫ x in graphTube unitCylH,
      frobeniusPairing (stress 1 ((linPress y).toCartesian x) ((linGrad y).toCartesian x) +
        (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x) (fderiv ℝ φ x)) =
      ∫ z : ℝ, (2 * Real.pi) * ∫ θ : Real.Angle,
        ⟪cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (wallPoint unitCylH θ z),
          φ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar
  wallTrace_onReal : ∀ y z, (linWallTrace y).onReal z = (linVel y (meridianPoint 1 z)) 0
  axialWallDefect_onReal : ∀ y z,
    (linAxialWallDefect y).onReal z =
      (linVel y (meridianPoint 1 z)) 2 - sectionAxialMean unitCylH (linVel y) z

private theorem closure_cylinderTube_eq : closure (graphTube unitCylH) = cylinderClosure := by
  apply Subset.antisymm
  · exact isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
      subset_cylinderClosure_of_mem_tube hx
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
            ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left ((mem_cylinderClosure_iff z).mp hz) hc0.le
        _ < 1 := by linarith
    have hLim : Tendsto seq atTop (𝓝 z) := by
      have hDiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        rw [show (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k => k + 1) by
          ext k; simp [Nat.cast_add]; ring]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1ε : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
      have heqSeq : seq = fun k : ℕ =>
          (1 - 1 / ((k : ℝ) + 2)) • WithLp.toLp 2 ![z 0, z 1, 0] + axialShift (z 2) := by
        ext k i; fin_cases i <;> simp [seq, axialShift]
      rw [heqSeq]
      have hZ : WithLp.toLp 2 ![z 0, z 1, 0] + axialShift (z 2) = z := by
        ext i; fin_cases i <;> simp [axialShift]
      convert (h1ε.smul (tendsto_const_nhds (x := WithLp.toLp 2 ![z 0, z 1, 0]))).add
        (tendsto_const_nhds (x := axialShift (z 2))) using 1
      · simp [one_smul, hZ]
    exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩

private theorem eqOn_cylinderClosure_of_ae_eq_tube {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : Cartesian → E} (hf₁ : ContinuousOn f₁ cylinderClosure)
    (hf₂ : ContinuousOn f₂ cylinderClosure)
    (hAE : f₁ =ᵐ[volume.restrict (graphTube unitCylH)] f₂) :
    EqOn f₁ f₂ cylinderClosure := by
  have hOp := isOpen_graphTube (h := unitCylH) continuous_const
  have hClosG : closure (graphTube unitCylH) = cylinderClosure := closure_cylinderTube_eq
  have hOnOpen := eqOn_open_of_ae_eq hOp
    (hf₁.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
    (hf₂.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
    hAE EventuallyEq.rfl
  have hOnClos := eqOn_closure_of_continuousOn hOnOpen
    (hf₁.mono (by rw [hClosG]))
    (hf₂.mono (by rw [hClosG]))
  rwa [hClosG] at hOnClos

private structure GluedSolution {σ M : ℝ} (hM : 1 ≤ M) (y : Prop01O2DataSpace σ M) where
  s : CylinderWeakSolution hM y
  u : Cartesian → Cartesian
  A : CylinderHolder σ Tensor
  p : CylinderHolder σ ℝ
  u_shift_ae : ∃ m : ℝ, (fun x => u x + m • axialUnit) =ᵐ[volume.restrict (graphTube unitCylH)]
    s.u.velocity
  A_ae : A.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)] s.u.gradient
  p_ae : p.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)] (s.p : ScalarLp (graphTube unitCylH))
  u_weak : WeakDerivative volume (graphTube unitCylH) u A.toCartesian
  u_cont : ContinuousOn u cylinderClosure
  u_fderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A.toCartesian x) x
  u_rotation : ∀ (φ : ℝ) x, x ∈ cylinderClosure →
    u (rotateCartesian φ x) = rotateCartesian φ (u x)
  u_reflection : ∀ x, x ∈ cylinderClosure →
    u (WithLp.toLp 2 ![x 0, -x 1, x 2]) = WithLp.toLp 2 ![u x 0, -u x 1, u x 2]
  u_swirlFree : ∀ x, x ∈ cylinderClosure → -x 1 * u x 0 + x 0 * u x 1 = 0
  A_rotation : ∀ (φ : ℝ) x, x ∈ cylinderClosure →
    tensorConjugation (rotation (φ : Real.Angle)) (A.toCartesian (rotateCartesian φ x)) =
      A.toCartesian x
  A_reflection : ∀ x, x ∈ cylinderClosure →
    tensorConjugation reflection (A.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])) =
      A.toCartesian x
  p_rotation : ∀ (φ : ℝ) x, x ∈ cylinderClosure →
    p.toCartesian (rotateCartesian φ x) = p.toCartesian x
  p_reflection : ∀ x, x ∈ cylinderClosure →
    p.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2]) = p.toCartesian x
  u_sectionAxialMean_zero : sectionAxialMean unitCylH u 0 = 0
  u_centralMean : sectionMean unitCylH u 0 = 0

set_option maxHeartbeats 1200000 in
private theorem exists_gluedSolution
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {C_B1 C_E : ℝ} (hB1_nonneg : 0 ≤ C_B1) (hE_nonneg : 0 ≤ C_E)
    (hB1_spec : ∀ (h : ℝ → ℝ) (Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h 2),
      (∀ z ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) →
      HolderBudget Jh σ 1 →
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
    (hE_spec : ∀ {M : ℝ} (hM : 1 ≤ M) (y : Prop01O2DataSpace σ M),
      ∃ s : CylinderWeakSolution hM y,
        ‖columns.compLpL 2 (volume.restrict (graphTube unitCylH)) s.u.gradient‖ + ‖s.p‖ ≤
          C_E * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖)
    {M : ℝ} (hM : 1 ≤ M) (y : Prop01O2DataSpace σ M) :
    ∃ gs : GluedSolution hM y,
      ‖gs.A‖ + ‖gs.p‖ ≤ 18 * (C_B1 * (3 * C_E + 8)) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ ∧
      ‖columns.compLpL 2 (volume.restrict (graphTube unitCylH)) gs.s.u.gradient‖ + ‖gs.s.p‖ ≤
        C_E * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
  have hM0 : 0 ≤ M := by linarith
  have h1M : 1 ≤ (1 + M) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  obtain ⟨s, hsBd⟩ := hE_spec hM y
  let Φ := y.1
  let q := y.2.1
  let g_r := y.2.2.1
  let g_z := y.2.2.2
  have hNormPhi : ‖Φ‖ ≤ ‖y‖ := le_max_left _ _
  have hNormQ : ‖q‖ ≤ ‖y‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hNormGr : ‖g_r‖ ≤ ‖y‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNormGz : ‖g_z‖ ≤ ‖y‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B : ℝ := C_B1 * (3 * C_E + 8) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
  have hB_nonneg : 0 ≤ B := by positivity
  have hPatch (n : ℤ) :
      ∃ (W' : Cartesian → Cartesian) (A' : Cartesian → Tensor) (p' : Cartesian → ℝ),
        (fun x => W' (axialShift (-patchCenter n) + x)) =ᵐ[
          volume.restrict {x ∈ graphTube unitCylH | |x 2 - patchCenter n| < 1 / 2}]
          s.u.velocity ∧
        (fun x => p' (axialShift (-patchCenter n) + x)) =ᵐ[
          volume.restrict {x ∈ graphTube unitCylH | |x 2 - patchCenter n| < 1 / 2}]
          (s.p : ScalarLp (graphTube unitCylH)) ∧
        ContinuousOn W' (closure (unitSlab unitCylH (1 / 2))) ∧
        ContinuousOn A' (closure (unitSlab unitCylH (1 / 2))) ∧
        ContinuousOn p' (closure (unitSlab unitCylH (1 / 2))) ∧
        (∀ x ∈ unitSlab unitCylH (1 / 2), HasFDerivAt W' (A' x) x) ∧
        (∀ x ∈ closure (unitSlab unitCylH (1 / 2)), ‖A' x‖ ≤ B) ∧
        (∀ x ∈ closure (unitSlab unitCylH (1 / 2)),
          ∀ x' ∈ closure (unitSlab unitCylH (1 / 2)), ‖A' x - A' x'‖ ≤ B * dist x x' ^ σ) ∧
        (∀ x ∈ closure (unitSlab unitCylH (1 / 2)), ‖p' x‖ ≤ B) ∧
        (∀ x ∈ closure (unitSlab unitCylH (1 / 2)),
          ∀ x' ∈ closure (unitSlab unitCylH (1 / 2)), ‖p' x - p' x'‖ ≤ B * dist x x' ^ σ) := by
    let c := patchCenter n
    have hForce : ForceBound (unitSlab unitCylH 1) σ (0 : Cartesian → Cartesian) 0 0 :=
      ⟨le_rfl, aestronglyMeasurable_zero, Eventually.of_forall fun _ => by simp⟩
    obtain ⟨Wr, pr, BW, Bp, hWae, hPae, hGradData, hPressData, hSumBd⟩ :=
      hB1_spec unitCylH unitCylHJets
        (fun z _ => ⟨by norm_num [unitCylH], by norm_num [unitCylH]⟩)
        (holderBudget_unitCylHJets σ)
        (fun x => s.u.velocity (axialShift c + x))
        (fun x => s.u.gradient (axialShift c + x))
        (fun x => (s.p : ScalarLp (graphTube unitCylH)) (axialShift c + x))
        0
        (fun x => (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian (axialShift c + x))
        (fun x => (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian (axialShift c + x))
        (fun x => cylinderWallVector y.2.2.1.onReal y.2.2.2.val.onReal (axialShift c + x))
        0 (‖Φ‖ + ‖Φ‖) (‖q‖ + ‖q‖) (2 * (‖g_r‖ + ‖g_z‖))
        (slabWeakSolution_shift hM s c)
        hForce
        (holderData_shift_phi hσ₀.le Φ c)
        (holderData_shift_q q c)
        (holderData_shift_polarTraction hσ₀.le g_r g_z c)
    have hL2St : l2Norm (unitSlab unitCylH 1) (fun x => strain (s.u.gradient (axialShift c + x))) ≤
        3 * C_E * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
      refine (l2Norm_shift_strain_le hM s c).trans ?_
      have hs1 : ‖columns.compLpL 2 (volume.restrict (graphTube unitCylH)) s.u.gradient‖ ≤
          C_E * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hsBd
      linarith
    have hBWpBd : BW + Bp ≤ B := by
      refine hSumBd.trans ?_
      have hArg : l2Norm (unitSlab unitCylH 1) (fun x => strain (s.u.gradient (axialShift c + x))) + 0 +
          (‖Φ‖ + ‖Φ‖) + (‖q‖ + ‖q‖) + 2 * (‖g_r‖ + ‖g_z‖) ≤
          (3 * C_E + 8) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
        have hY : (‖Φ‖ + ‖Φ‖) + (‖q‖ + ‖q‖) + 2 * (‖g_r‖ + ‖g_z‖) ≤ 8 * ‖y‖ := by linarith
        have hY2 : 8 * ‖y‖ ≤ 8 * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
          have := mul_le_mul_of_nonneg_right h1M (norm_nonneg y)
          linarith
        linarith
      calc
        C_B1 * (l2Norm (unitSlab unitCylH 1) (fun x => strain (s.u.gradient (axialShift c + x))) + 0 +
            (‖Φ‖ + ‖Φ‖) + (‖q‖ + ‖q‖) + 2 * (‖g_r‖ + ‖g_z‖))
            ≤ C_B1 * ((3 * C_E + 8) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) :=
              mul_le_mul_of_nonneg_left hArg hB1_nonneg
        _ = B := by dsimp only [B]; ring
    obtain ⟨JW, MW, HW, hJWBd, hMWBd⟩ := hGradData
    obtain ⟨Jp, Mp, Hp, hJpBd, hMpBd⟩ := hPressData
    have hBW_nonneg : 0 ≤ BW := by
      have h1 : 0 ≤ ∑ i ∈ Finset.Ico 1 2, MW i :=
        Finset.sum_nonneg fun i hi =>
          hJWBd.M_nonneg i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)
      linarith [hJWBd.H_nonneg, h1, hMWBd]
    have hBp_nonneg : 0 ≤ Bp := by
      have h0 : 0 ≤ Mp 0 := hJpBd.M_nonneg 0 le_rfl
      have hSum : ∑ i ∈ Finset.range 1, Mp i = Mp 0 := by simp
      linarith [hJpBd.H_nonneg, hMpBd, hSum]
    have hMW1_le : MW 1 ≤ B := by
      have hSum : ∑ i ∈ Finset.Ico 1 2, MW i = MW 1 := by simp
      linarith [hJWBd.H_nonneg, hMWBd, hSum, hBp_nonneg]
    have hHW_le : HW ≤ B := by
      have h1 : 0 ≤ MW 1 := hJWBd.M_nonneg 1 le_rfl
      have hSum : ∑ i ∈ Finset.Ico 1 2, MW i = MW 1 := by simp
      linarith [hMWBd, hSum, hBp_nonneg]
    have hMp0_le : Mp 0 ≤ B := by
      have hSum : ∑ i ∈ Finset.range 1, Mp i = Mp 0 := by simp
      linarith [hJpBd.H_nonneg, hMpBd, hSum, hBW_nonneg]
    have hHp_le : Hp ≤ B := by
      have h0 : 0 ≤ Mp 0 := hJpBd.M_nonneg 0 le_rfl
      have hSum : ∑ i ∈ Finset.range 1, Mp i = Mp 0 := by simp
      linarith [hMpBd, hSum, hBW_nonneg]
    let W' : Cartesian → Cartesian := JW.value
    let A' : Cartesian → Tensor := fun x => continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 x)
    let p' : Cartesian → ℝ := Jp.value
    have hWCont : ContinuousOn W' (closure (unitSlab unitCylH (1 / 2))) := by
      have hC := (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).continuous.comp_continuousOn
        (JW.continuous 0 (Nat.zero_le 1))
      refine hC.congr fun x _ => ?_
      dsimp only [Function.comp_apply, W', ClosedPatchJets.value]
      rw [continuousMultilinearCurryFin0_apply]
      exact congrArg (JW.jet 0 x) (Subsingleton.elim _ _)
    have hACont : ContinuousOn A' (closure (unitSlab unitCylH (1 / 2))) :=
      (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).continuous.comp_continuousOn
        (JW.continuous 1 le_rfl)
    have hpCont : ContinuousOn p' (closure (unitSlab unitCylH (1 / 2))) := by
      have hC := (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).continuous.comp_continuousOn
        (Jp.continuous 0 le_rfl)
      refine hC.congr fun x _ => ?_
      dsimp only [Function.comp_apply, p', ClosedPatchJets.value]
      rw [continuousMultilinearCurryFin0_apply]
      exact congrArg (Jp.jet 0 x) (Subsingleton.elim _ _)
    have hWFderiv : ∀ x ∈ unitSlab unitCylH (1 / 2), HasFDerivAt W' (A' x) x := fun x hx => by
      have hUOpen : IsOpen (unitSlab unitCylH (1 / 2)) :=
        @isOpen_unitSlab unitCylH (1 / 2) fun _ _ => continuous_const.continuousAt
      have hDiffW : DifferentiableAt ℝ Wr x :=
        ((JW.contDiffOn.differentiableOn one_ne_zero) x hx).differentiableAt (hUOpen.mem_nhds hx)
      have hDerEq : A' x = fderiv ℝ Wr x := by
        have hAg := JW.agree 1 le_rfl hx
        change continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 x) = fderiv ℝ Wr x
        rw [hAg]
        ext v
        rw [continuousMultilinearCurryFin1_apply,
          iteratedFDerivWithin_one_apply (hUOpen.uniqueDiffWithinAt hx),
          fderivWithin_of_isOpen hUOpen hx]
        simp
      have hEv : W' =ᶠ[𝓝 x] Wr := by
        filter_upwards [hUOpen.mem_nhds hx] with z hz
        exact JW.value_eq hz
      rw [hDerEq]
      exact hDiffW.hasFDerivAt.congr_of_eventuallyEq hEv
    let P_n : Set Cartesian := {x ∈ graphTube unitCylH | |x 2 - c| < 1 / 2}
    have hPOpen : IsOpen P_n :=
      (isOpen_graphTube continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
          continuous_const)
    have hPreP : (fun z : Cartesian => axialShift (-c) + z) ⁻¹' unitSlab unitCylH (1 / 2) = P_n := by
      ext z
      change (|(axialShift (-c) + z) 2| < 1 / 2 ∧ axialShift (-c) + z ∈ graphTube unitCylH) ↔
        (z ∈ graphTube unitCylH ∧ |z 2 - c| < 1 / 2)
      rw [(axialShift_add_coords (-c) z).2.2, neg_add_eq_sub, axialShift_mem_graphTube_iff, and_comm]
    have hmpP : MeasurePreserving (fun z : Cartesian => axialShift (-c) + z)
        (volume.restrict P_n) (volume.restrict (unitSlab unitCylH (1 / 2))) := by
      have hUOpen : IsOpen (unitSlab unitCylH (1 / 2)) :=
        @isOpen_unitSlab unitCylH (1 / 2) fun _ _ => continuous_const.continuousAt
      have hm := (measurePreserving_add_left (volume : Measure Cartesian) (axialShift (-c))).restrict_preimage
        hUOpen.measurableSet
      rwa [hPreP] at hm
    have hW'ae : (fun x => W' (axialShift (-c) + x)) =ᵐ[volume.restrict P_n] s.u.velocity := by
      have hPull := hmpP.quasiMeasurePreserving.ae_eq_comp hWae
      have hShift : (fun x => Wr (axialShift (-c) + x)) =ᵐ[volume.restrict P_n] s.u.velocity := by
        filter_upwards [hPull] with x hx
        dsimp only [Function.comp_apply] at hx
        simpa only [axialShift_add_cancel] using hx
      have hVal : (fun x => W' (axialShift (-c) + x)) =ᵐ[volume.restrict P_n]
          fun x => Wr (axialShift (-c) + x) := by
        filter_upwards [ae_restrict_mem hPOpen.measurableSet] with x hx
        have hxS : axialShift (-c) + x ∈ unitSlab unitCylH (1 / 2) := by
          rw [← hPreP] at hx; exact hx
        exact JW.value_eq hxS
      exact hVal.trans hShift
    have hp'ae : (fun x => p' (axialShift (-c) + x)) =ᵐ[volume.restrict P_n]
        (s.p : ScalarLp (graphTube unitCylH)) := by
      have hPull := hmpP.quasiMeasurePreserving.ae_eq_comp hPae
      have hShift : (fun x => pr (axialShift (-c) + x)) =ᵐ[volume.restrict P_n]
          (s.p : ScalarLp (graphTube unitCylH)) := by
        filter_upwards [hPull] with x hx
        dsimp only [Function.comp_apply] at hx
        simpa only [axialShift_add_cancel] using hx
      have hVal : (fun x => p' (axialShift (-c) + x)) =ᵐ[volume.restrict P_n]
          fun x => pr (axialShift (-c) + x) := by
        filter_upwards [ae_restrict_mem hPOpen.measurableSet] with x hx
        have hxS : axialShift (-c) + x ∈ unitSlab unitCylH (1 / 2) := by
          rw [← hPreP] at hx; exact hx
        exact Jp.value_eq hxS
      exact hVal.trans hShift
    refine ⟨W', A', p', hW'ae, hp'ae, hWCont, hACont, hpCont, hWFderiv, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 x)‖ ≤ B
      rw [LinearIsometryEquiv.norm_map]
      exact (hJWBd.jet_le 1 le_rfl x hx).trans hMW1_le
    · intro x hx x' hx'
      by_cases hEq : x = x'
      · subst hEq; simp; positivity
      · change ‖continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 x) -
            continuousMultilinearCurryFin1 ℝ Cartesian Cartesian (JW.jet 1 x')‖ ≤ B * dist x x' ^ σ
        rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
        exact (hJWBd.increment_le x hx x' hx' hEq).trans
          (mul_le_mul_of_nonneg_right hHW_le (Real.rpow_nonneg dist_nonneg _))
    · intro x hx
      have h0 : ‖Jp.jet 0 x Fin.elim0‖ = ‖Jp.jet 0 x‖ := by
        rw [show Jp.jet 0 x Fin.elim0 = (continuousMultilinearCurryFin0 ℝ Cartesian ℝ) (Jp.jet 0 x) from by
          rw [continuousMultilinearCurryFin0_apply]
          exact congrArg (Jp.jet 0 x) (Subsingleton.elim _ _), LinearIsometryEquiv.norm_map]
      exact (h0 ▸ (hJpBd.jet_le 0 le_rfl x hx)).trans hMp0_le
    · intro x hx x' hx'
      by_cases hEq : x = x'
      · subst hEq; simp; positivity
      · have h0 : ‖Jp.jet 0 x Fin.elim0 - Jp.jet 0 x' Fin.elim0‖ = ‖Jp.jet 0 x - Jp.jet 0 x'‖ := by
          rw [show Jp.jet 0 x Fin.elim0 - Jp.jet 0 x' Fin.elim0 =
              (continuousMultilinearCurryFin0 ℝ Cartesian ℝ) (Jp.jet 0 x - Jp.jet 0 x') from by
            rw [map_sub, continuousMultilinearCurryFin0_apply, continuousMultilinearCurryFin0_apply]
            exact congrArg₂ (· - ·) (congrArg (Jp.jet 0 x) (Subsingleton.elim _ _))
              (congrArg (Jp.jet 0 x') (Subsingleton.elim _ _)), LinearIsometryEquiv.norm_map]
        exact (h0 ▸ (hJpBd.increment_le x hx x' hx' hEq)).trans
          (mul_le_mul_of_nonneg_right hHp_le (Real.rpow_nonneg dist_nonneg _))
  choose W' A' p' hPatchSpec using hPatch
  have hOverlap {n m : ℤ} (hClose : |patchCenter n - patchCenter m| < 1)
      {x : Cartesian} (hxC : x ∈ cylinderClosure)
      (hxn : |x 2 - patchCenter n| ≤ 1 / 2) (hxm : |x 2 - patchCenter m| ≤ 1 / 2) :
      W' n (axialShift (-patchCenter n) + x) = W' m (axialShift (-patchCenter m) + x) ∧
      A' n (axialShift (-patchCenter n) + x) = A' m (axialShift (-patchCenter m) + x) ∧
      p' n (axialShift (-patchCenter n) + x) = p' m (axialShift (-patchCenter m) + x) := by
    let a : ℝ := max (patchCenter n - 1 / 2) (patchCenter m - 1 / 2)
    let b : ℝ := min (patchCenter n + 1 / 2) (patchCenter m + 1 / 2)
    have hab : a < b := by
      rcases abs_cases (patchCenter n - patchCenter m) with ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    let O : Set Cartesian := {z ∈ graphTube unitCylH | z 2 ∈ Ioo a b}
    have hOOpen : IsOpen O :=
      (isOpen_graphTube continuous_const).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hSubN : O ⊆ {z ∈ graphTube unitCylH | |z 2 - patchCenter n| < 1 / 2} := fun z hz =>
      ⟨hz.1, abs_lt.mpr ⟨by linarith [le_max_left (patchCenter n - 1 / 2) (patchCenter m - 1 / 2), hz.2.1],
        by linarith [min_le_left (patchCenter n + 1 / 2) (patchCenter m + 1 / 2), hz.2.2]⟩⟩
    have hSubM : O ⊆ {z ∈ graphTube unitCylH | |z 2 - patchCenter m| < 1 / 2} := fun z hz =>
      ⟨hz.1, abs_lt.mpr ⟨by linarith [le_max_right (patchCenter n - 1 / 2) (patchCenter m - 1 / 2), hz.2.1],
        by linarith [min_le_right (patchCenter n + 1 / 2) (patchCenter m + 1 / 2), hz.2.2]⟩⟩
    have hContClos (k : ℤ) :
        ContinuousOn (fun z => W' k (axialShift (-patchCenter k) + z))
          {z ∈ cylinderClosure | |z 2 - patchCenter k| ≤ 1 / 2} :=
      (hPatchSpec k).2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    have hContClosA (k : ℤ) :
        ContinuousOn (fun z => A' k (axialShift (-patchCenter k) + z))
          {z ∈ cylinderClosure | |z 2 - patchCenter k| ≤ 1 / 2} :=
      (hPatchSpec k).2.2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    have hContClosP (k : ℤ) :
        ContinuousOn (fun z => p' k (axialShift (-patchCenter k) + z))
          {z ∈ cylinderClosure | |z 2 - patchCenter k| ≤ 1 / 2} :=
      (hPatchSpec k).2.2.2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    have hClosSub (k : ℤ) (hSub : O ⊆ {z ∈ graphTube unitCylH | |z 2 - patchCenter k| < 1 / 2}) :
        closure O ⊆ {z ∈ cylinderClosure | |z 2 - patchCenter k| ≤ 1 / 2} :=
      closure_minimal (fun z hz => ⟨subset_cylinderClosure_of_mem_tube (hSub hz).1, (hSub hz).2.le⟩)
        (isClosed_cylinderClosure.inter (isClosed_le
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
          continuous_const))
    have hWO : EqOn (fun z => W' n (axialShift (-patchCenter n) + z))
        (fun z => W' m (axialShift (-patchCenter m) + z)) O :=
      eqOn_open_of_ae_eq hOOpen
        ((hContClos n).mono (fun z hz => ⟨subset_cylinderClosure_of_mem_tube (hSubN hz).1, (hSubN hz).2.le⟩))
        ((hContClos m).mono (fun z hz => ⟨subset_cylinderClosure_of_mem_tube (hSubM hz).1, (hSubM hz).2.le⟩))
        ((hPatchSpec n).1.filter_mono (ae_mono (Measure.restrict_mono_set volume hSubN)))
        ((hPatchSpec m).1.filter_mono (ae_mono (Measure.restrict_mono_set volume hSubM)))
    have hPO : EqOn (fun z => p' n (axialShift (-patchCenter n) + z))
        (fun z => p' m (axialShift (-patchCenter m) + z)) O :=
      eqOn_open_of_ae_eq hOOpen
        ((hContClosP n).mono (fun z hz => ⟨subset_cylinderClosure_of_mem_tube (hSubN hz).1, (hSubN hz).2.le⟩))
        ((hContClosP m).mono (fun z hz => ⟨subset_cylinderClosure_of_mem_tube (hSubM hz).1, (hSubM hz).2.le⟩))
        ((hPatchSpec n).2.1.filter_mono (ae_mono (Measure.restrict_mono_set volume hSubN)))
        ((hPatchSpec m).2.1.filter_mono (ae_mono (Measure.restrict_mono_set volume hSubM)))
    have hAO : EqOn (fun z => A' n (axialShift (-patchCenter n) + z))
        (fun z => A' m (axialShift (-patchCenter m) + z)) O := by
      intro z hz
      have hDer (k : ℤ) (hk : z ∈ {w ∈ graphTube unitCylH | |w 2 - patchCenter k| < 1 / 2}) :
          HasFDerivAt (fun w => W' k (axialShift (-patchCenter k) + w))
            (A' k (axialShift (-patchCenter k) + z)) z := by
        have hMemU : axialShift (-patchCenter k) + z ∈ unitSlab unitCylH (1 / 2) := by
          refine ⟨?_, (axialShift_mem_graphTube_iff (-patchCenter k) z).mpr hk.1⟩
          change |(axialShift (-patchCenter k) + z) 2| < 1 / 2
          rw [(axialShift_add_coords (-patchCenter k) z).2.2, neg_add_eq_sub]
          exact hk.2
        have hOut := (hPatchSpec k).2.2.2.2.2.1 _ hMemU
        have hIn : HasFDerivAt (fun w : Cartesian => axialShift (-patchCenter k) + w)
            (ContinuousLinearMap.id ℝ Cartesian) z :=
          (hasFDerivAt_id z).const_add (axialShift (-patchCenter k))
        have hComp0 := hOut.comp z hIn
        rwa [ContinuousLinearMap.comp_id] at hComp0
      have hEv : (fun w => W' n (axialShift (-patchCenter n) + w)) =ᶠ[𝓝 z]
          fun w => W' m (axialShift (-patchCenter m) + w) :=
        Filter.eventually_of_mem (hOOpen.mem_nhds hz) hWO
      exact ((hDer n (hSubN hz)).congr_of_eventuallyEq hEv.symm).unique (hDer m (hSubM hz))
    have hxIcc : x 2 ∈ Icc a b :=
      ⟨max_le (by linarith [(abs_le.mp hxn).1]) (by linarith [(abs_le.mp hxm).1]),
       le_min (by linarith [(abs_le.mp hxn).2]) (by linarith [(abs_le.mp hxm).2])⟩
    have hxClosO : x ∈ closure O := mem_closure_overlap_slab hab hxC hxIcc
    refine ⟨?_, ?_, ?_⟩
    · exact eqOn_closure_of_continuousOn hWO ((hContClos n).mono (hClosSub n hSubN))
        ((hContClos m).mono (hClosSub m hSubM)) hxClosO
    · exact eqOn_closure_of_continuousOn hAO ((hContClosA n).mono (hClosSub n hSubN))
        ((hContClosA m).mono (hClosSub m hSubM)) hxClosO
    · exact eqOn_closure_of_continuousOn hPO ((hContClosP n).mono (hClosSub n hSubN))
        ((hContClosP m).mono (hClosSub m hSubM)) hxClosO
  let u_raw : Cartesian → Cartesian := fun x =>
    W' (patchIdx (x 2)) (axialShift (-patchCenter (patchIdx (x 2))) + x)
  let A_raw : Cartesian → Tensor := fun x =>
    A' (patchIdx (x 2)) (axialShift (-patchCenter (patchIdx (x 2))) + x)
  let p_raw : Cartesian → ℝ := fun x =>
    p' (patchIdx (x 2)) (axialShift (-patchCenter (patchIdx (x 2))) + x)
  have hAgree {n : ℤ} {x : Cartesian} (hxC : x ∈ cylinderClosure)
      (hx2 : |x 2 - patchCenter n| ≤ 1 / 2) :
      u_raw x = W' n (axialShift (-patchCenter n) + x) ∧
      A_raw x = A' n (axialShift (-patchCenter n) + x) ∧
      p_raw x = p' n (axialShift (-patchCenter n) + x) := by
    let m := patchIdx (x 2)
    have hxm : |x 2 - patchCenter m| ≤ 1 / 4 := abs_sub_patchCenter_le (x 2)
    have hClose : |patchCenter m - patchCenter n| < 1 := by
      have htri : |patchCenter m - patchCenter n| ≤ |x 2 - patchCenter m| + |x 2 - patchCenter n| := by
        have : patchCenter m - patchCenter n = (x 2 - patchCenter n) - (x 2 - patchCenter m) := by ring
        rw [this]
        linarith [abs_sub (x 2 - patchCenter n) (x 2 - patchCenter m)]
      linarith
    exact hOverlap hClose hxC (hxm.trans (by norm_num)) hx2
  have hUCont : ContinuousOn u_raw cylinderClosure := by
    rw [Metric.continuousOn_iff]
    intro x hxC ε hε
    let n := patchIdx (x 2)
    have hContN : ContinuousOn (fun z => W' n (axialShift (-patchCenter n) + z))
        {z ∈ cylinderClosure | |z 2 - patchCenter n| ≤ 1 / 2} :=
      (hPatchSpec n).2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    obtain ⟨δ, hδ, hBδ⟩ := Metric.continuousOn_iff.mp hContN x
      ⟨hxC, (abs_sub_patchCenter_le (x 2)).trans (by norm_num)⟩ ε hε
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun z hzC hdz => ?_⟩
    have hz2 : |z 2 - patchCenter n| ≤ 1 / 2 := by
      have hcoord : |z 2 - x 2| ≤ dist z x := by
        rw [dist_eq_norm]
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 2
      have hlt : dist z x < 1 / 4 := lt_of_lt_of_le hdz (min_le_right _ _)
      have hxm : |x 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x 2)
      have : z 2 - patchCenter n = (z 2 - x 2) + (x 2 - patchCenter n) := by ring
      rw [this]
      linarith [abs_add_le (z 2 - x 2) (x 2 - patchCenter n)]
    rw [(hAgree hzC hz2).1, (hAgree hxC ((abs_sub_patchCenter_le (x 2)).trans (by norm_num))).1]
    exact hBδ z ⟨hzC, hz2⟩ (lt_of_lt_of_le hdz (min_le_left _ _))
  have hACont : ContinuousOn A_raw cylinderClosure := by
    rw [Metric.continuousOn_iff]
    intro x hxC ε hε
    let n := patchIdx (x 2)
    have hContN : ContinuousOn (fun z => A' n (axialShift (-patchCenter n) + z))
        {z ∈ cylinderClosure | |z 2 - patchCenter n| ≤ 1 / 2} :=
      (hPatchSpec n).2.2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    obtain ⟨δ, hδ, hBδ⟩ := Metric.continuousOn_iff.mp hContN x
      ⟨hxC, (abs_sub_patchCenter_le (x 2)).trans (by norm_num)⟩ ε hε
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun z hzC hdz => ?_⟩
    have hz2 : |z 2 - patchCenter n| ≤ 1 / 2 := by
      have hcoord : |z 2 - x 2| ≤ dist z x := by
        rw [dist_eq_norm]
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 2
      have hlt : dist z x < 1 / 4 := lt_of_lt_of_le hdz (min_le_right _ _)
      have hxm : |x 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x 2)
      have : z 2 - patchCenter n = (z 2 - x 2) + (x 2 - patchCenter n) := by ring
      rw [this]
      linarith [abs_add_le (z 2 - x 2) (x 2 - patchCenter n)]
    rw [(hAgree hzC hz2).2.1, (hAgree hxC ((abs_sub_patchCenter_le (x 2)).trans (by norm_num))).2.1]
    exact hBδ z ⟨hzC, hz2⟩ (lt_of_lt_of_le hdz (min_le_left _ _))
  have hpCont : ContinuousOn p_raw cylinderClosure := by
    rw [Metric.continuousOn_iff]
    intro x hxC ε hε
    let n := patchIdx (x 2)
    have hContN : ContinuousOn (fun z => p' n (axialShift (-patchCenter n) + z))
        {z ∈ cylinderClosure | |z 2 - patchCenter n| ≤ 1 / 2} :=
      (hPatchSpec n).2.2.2.2.1.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => axialShift_neg_mem_closure_half hz.1 hz.2
    obtain ⟨δ, hδ, hBδ⟩ := Metric.continuousOn_iff.mp hContN x
      ⟨hxC, (abs_sub_patchCenter_le (x 2)).trans (by norm_num)⟩ ε hε
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun z hzC hdz => ?_⟩
    have hz2 : |z 2 - patchCenter n| ≤ 1 / 2 := by
      have hcoord : |z 2 - x 2| ≤ dist z x := by
        rw [dist_eq_norm]
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 2
      have hlt : dist z x < 1 / 4 := lt_of_lt_of_le hdz (min_le_right _ _)
      have hxm : |x 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x 2)
      have : z 2 - patchCenter n = (z 2 - x 2) + (x 2 - patchCenter n) := by ring
      rw [this]
      linarith [abs_add_le (z 2 - x 2) (x 2 - patchCenter n)]
    rw [(hAgree hzC hz2).2.2, (hAgree hxC ((abs_sub_patchCenter_le (x 2)).trans (by norm_num))).2.2]
    exact hBδ z ⟨hzC, hz2⟩ (lt_of_lt_of_le hdz (min_le_left _ _))
  have hU_fderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u_raw (A_raw x) x := fun x hxΩ => by
    let n := patchIdx (x 2)
    let V : Set Cartesian := graphTube unitCylH ∩ Metric.ball x (1 / 4)
    have hVOpen : IsOpen V := (isOpen_graphTube continuous_const).inter Metric.isOpen_ball
    have hEv : u_raw =ᶠ[𝓝 x] fun z => W' n (axialShift (-patchCenter n) + z) := by
      filter_upwards [hVOpen.mem_nhds ⟨hxΩ, Metric.mem_ball_self (by norm_num)⟩] with z hz
      have hz2 : |z 2 - patchCenter n| ≤ 1 / 2 := by
        have hcoord : |z 2 - x 2| ≤ dist z x := by
          rw [dist_eq_norm]
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 2
        have hlt : dist z x < 1 / 4 := hz.2
        have hxm : |x 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x 2)
        have : z 2 - patchCenter n = (z 2 - x 2) + (x 2 - patchCenter n) := by ring
        rw [this]
        linarith [abs_add_le (z 2 - x 2) (x 2 - patchCenter n)]
      exact (hAgree (subset_cylinderClosure_of_mem_tube hz.1) hz2).1
    have hMemU : axialShift (-patchCenter n) + x ∈ unitSlab unitCylH (1 / 2) := by
      refine ⟨?_, (axialShift_mem_graphTube_iff (-patchCenter n) x).mpr hxΩ⟩
      change |(axialShift (-patchCenter n) + x) 2| < 1 / 2
      rw [(axialShift_add_coords (-patchCenter n) x).2.2, neg_add_eq_sub]
      exact (abs_sub_patchCenter_le (x 2)).trans_lt (by norm_num)
    have hOut := (hPatchSpec n).2.2.2.2.2.1 _ hMemU
    have hIn : HasFDerivAt (fun z : Cartesian => axialShift (-patchCenter n) + z)
        (ContinuousLinearMap.id ℝ Cartesian) x :=
      (hasFDerivAt_id x).const_add (axialShift (-patchCenter n))
    have hComp : HasFDerivAt (fun z => W' n (axialShift (-patchCenter n) + z))
        (A' n (axialShift (-patchCenter n) + x)) x := by
      have hComp0 := hOut.comp x hIn
      rwa [ContinuousLinearMap.comp_id] at hComp0
    rw [← (hAgree (subset_cylinderClosure_of_mem_tube hxΩ) ((abs_sub_patchCenter_le (x 2)).trans (by norm_num))).2.1]
      at hComp
    exact hComp.congr_of_eventuallyEq hEv
  have hASup (x : ↥cylinderClosure) : ‖A_raw x.1‖ ≤ B := by
    let n := patchIdx (x.1 2)
    exact (hPatchSpec n).2.2.2.2.2.2.1 _
      (axialShift_neg_mem_closure_half x.2 ((abs_sub_patchCenter_le (x.1 2)).trans (by norm_num)))
  have hAInc (x x' : ↥cylinderClosure) : ‖A_raw x.1 - A_raw x'.1‖ ≤ (8 * B) * dist x.1 x'.1 ^ σ := by
    by_cases hClose : dist x.1 x'.1 ≤ 1 / 4
    · let n := patchIdx (x.1 2)
      have hx2 : |x.1 2 - patchCenter n| ≤ 1 / 2 := (abs_sub_patchCenter_le (x.1 2)).trans (by norm_num)
      have hx'2 : |x'.1 2 - patchCenter n| ≤ 1 / 2 := by
        have hcoord : |x'.1 2 - x.1 2| ≤ dist x'.1 x.1 := by
          rw [dist_eq_norm]
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x'.1 - x.1) 2
        rw [dist_comm] at hcoord
        have hxm : |x.1 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x.1 2)
        have : x'.1 2 - patchCenter n = (x'.1 2 - x.1 2) + (x.1 2 - patchCenter n) := by ring
        rw [this]
        linarith [abs_add_le (x'.1 2 - x.1 2) (x.1 2 - patchCenter n)]
      rw [(hAgree x'.2 hx'2).2.1]
      have hIncN := (hPatchSpec n).2.2.2.2.2.2.2.1
        (axialShift (-patchCenter n) + x.1) (axialShift_neg_mem_closure_half x.2 hx2)
        (axialShift (-patchCenter n) + x'.1) (axialShift_neg_mem_closure_half x'.2 hx'2)
      have hDist : dist (axialShift (-patchCenter n) + x.1) (axialShift (-patchCenter n) + x'.1) =
          dist x.1 x'.1 := by simp [dist_eq_norm]
      rw [hDist] at hIncN
      exact hIncN.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
    · have hgt : 1 / 4 < dist x.1 x'.1 := lt_of_not_ge hClose
      have hpow : (1 / 4 : ℝ) ≤ dist x.1 x'.1 ^ σ := by
        have h1 : (1 / 4 : ℝ) ^ σ ≤ dist x.1 x'.1 ^ σ :=
          Real.rpow_le_rpow (by norm_num) hgt.le hσ₀.le
        have h2 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ σ := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hσ₁.le
        exact h2.trans h1
      calc
        ‖A_raw x.1 - A_raw x'.1‖ ≤ ‖A_raw x.1‖ + ‖A_raw x'.1‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hASup x) (hASup x')
        _ = (8 * B) * (1 / 4 : ℝ) := by ring
        _ ≤ (8 * B) * dist x.1 x'.1 ^ σ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpSup (x : ↥cylinderClosure) : ‖p_raw x.1‖ ≤ B := by
    let n := patchIdx (x.1 2)
    exact (hPatchSpec n).2.2.2.2.2.2.2.2.1 _
      (axialShift_neg_mem_closure_half x.2 ((abs_sub_patchCenter_le (x.1 2)).trans (by norm_num)))
  have hpInc (x x' : ↥cylinderClosure) : ‖p_raw x.1 - p_raw x'.1‖ ≤ (8 * B) * dist x.1 x'.1 ^ σ := by
    by_cases hClose : dist x.1 x'.1 ≤ 1 / 4
    · let n := patchIdx (x.1 2)
      have hx2 : |x.1 2 - patchCenter n| ≤ 1 / 2 := (abs_sub_patchCenter_le (x.1 2)).trans (by norm_num)
      have hx'2 : |x'.1 2 - patchCenter n| ≤ 1 / 2 := by
        have hcoord : |x'.1 2 - x.1 2| ≤ dist x'.1 x.1 := by
          rw [dist_eq_norm]
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x'.1 - x.1) 2
        rw [dist_comm] at hcoord
        have hxm : |x.1 2 - patchCenter n| ≤ 1 / 4 := abs_sub_patchCenter_le (x.1 2)
        have : x'.1 2 - patchCenter n = (x'.1 2 - x.1 2) + (x.1 2 - patchCenter n) := by ring
        rw [this]
        linarith [abs_add_le (x'.1 2 - x.1 2) (x.1 2 - patchCenter n)]
      rw [(hAgree x'.2 hx'2).2.2]
      have hIncN := (hPatchSpec n).2.2.2.2.2.2.2.2.2
        (axialShift (-patchCenter n) + x.1) (axialShift_neg_mem_closure_half x.2 hx2)
        (axialShift (-patchCenter n) + x'.1) (axialShift_neg_mem_closure_half x'.2 hx'2)
      have hDist : dist (axialShift (-patchCenter n) + x.1) (axialShift (-patchCenter n) + x'.1) =
          dist x.1 x'.1 := by simp [dist_eq_norm]
      rw [hDist] at hIncN
      exact hIncN.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
    · have hgt : 1 / 4 < dist x.1 x'.1 := lt_of_not_ge hClose
      have hpow : (1 / 4 : ℝ) ≤ dist x.1 x'.1 ^ σ := by
        have h1 : (1 / 4 : ℝ) ^ σ ≤ dist x.1 x'.1 ^ σ :=
          Real.rpow_le_rpow (by norm_num) hgt.le hσ₀.le
        have h2 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ σ := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hσ₁.le
        exact h2.trans h1
      calc
        ‖p_raw x.1 - p_raw x'.1‖ ≤ ‖p_raw x.1‖ + ‖p_raw x'.1‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hpSup x) (hpSup x')
        _ = (8 * B) * (1 / 4 : ℝ) := by ring
        _ ≤ (8 * B) * dist x.1 x'.1 ^ σ := mul_le_mul_of_nonneg_left hpow (by positivity)
  let A_cyl : CylinderHolder σ Tensor :=
    CylinderHolder.ofBounds (hACont.comp_continuous continuous_subtype_val fun x => x.2)
      B (8 * B) hB_nonneg (by positivity) hASup hAInc
  let p_cyl : CylinderHolder σ ℝ :=
    CylinderHolder.ofBounds (hpCont.comp_continuous continuous_subtype_val fun x => x.2)
      B (8 * B) hB_nonneg (by positivity) hpSup hpInc
  have hACyl_norm : ‖A_cyl‖ ≤ 9 * B :=
    (CylinderHolder.norm_ofBounds_le _ B (8 * B) hB_nonneg (by positivity) hASup hAInc).trans_eq (by ring)
  have hpCyl_norm : ‖p_cyl‖ ≤ 9 * B :=
    (CylinderHolder.norm_ofBounds_le _ B (8 * B) hB_nonneg (by positivity) hpSup hpInc).trans_eq (by ring)
  have hUnion : (⋃ n : ℤ, {x ∈ graphTube unitCylH | |x 2 - patchCenter n| < 1 / 2}) =
      graphTube unitCylH := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx; exact ⟨patchIdx (x 2), hx, (abs_sub_patchCenter_le (x 2)).trans_lt (by norm_num)⟩
  have hu_ae : u_raw =ᵐ[volume.restrict (graphTube unitCylH)] s.u.velocity := by
    have hResEq : volume.restrict (graphTube unitCylH) =
        volume.restrict (⋃ n : ℤ, {x ∈ graphTube unitCylH | |x 2 - patchCenter n| < 1 / 2}) :=
      congrArg volume.restrict hUnion.symm
    change ∀ᵐ x ∂volume.restrict (graphTube unitCylH), u_raw x = s.u.velocity x
    rw [hResEq, ae_restrict_iUnion_iff]
    intro n
    have hP := (hPatchSpec n).1
    filter_upwards [hP, ae_restrict_mem ((isOpen_graphTube continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
        continuous_const)).measurableSet] with x hx hxMem
    rw [← hx, (hAgree (subset_cylinderClosure_of_mem_tube hxMem.1) hxMem.2.le).1]
  have hp_ae : p_cyl.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)]
      (s.p : ScalarLp (graphTube unitCylH)) := by
    have hResEq : volume.restrict (graphTube unitCylH) =
        volume.restrict (⋃ n : ℤ, {x ∈ graphTube unitCylH | |x 2 - patchCenter n| < 1 / 2}) :=
      congrArg volume.restrict hUnion.symm
    change ∀ᵐ x ∂volume.restrict (graphTube unitCylH),
      p_cyl.toCartesian x = (s.p : ScalarLp (graphTube unitCylH)) x
    rw [hResEq, ae_restrict_iUnion_iff]
    intro n
    have hP := (hPatchSpec n).2.1
    filter_upwards [hP, ae_restrict_mem ((isOpen_graphTube continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
        continuous_const)).measurableSet] with x hx hxMem
    have hxC := subset_cylinderClosure_of_mem_tube hxMem.1
    rw [CylinderHolder.toCartesian_apply_mem _ hxC]
    change p_raw x = _
    rw [← hx, (hAgree hxC hxMem.2.le).2.2]
  have hACyl_eq (x : Cartesian) (hxC : x ∈ cylinderClosure) : A_cyl.toCartesian x = A_raw x := by
    rw [CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
  have hpCyl_eq (x : Cartesian) (hxC : x ∈ cylinderClosure) : p_cyl.toCartesian x = p_raw x := by
    rw [CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
  let u_reg : Cartesian → Cartesian := normalizeCentralGauge unitCylH u_raw
  have hU_reg_cont : ContinuousOn u_reg cylinderClosure :=
    hUCont.sub continuousOn_const
  have hU_reg_fderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u_reg (A_cyl.toCartesian x) x :=
    fun x hx => by
      have hD := (hU_fderiv x hx).sub_const (sectionAxialMean unitCylH u_raw 0 • axialUnit)
      rwa [hACyl_eq x (subset_cylinderClosure_of_mem_tube hx)]
  have hU_reg_ae : u_reg =ᵐ[volume.restrict (graphTube unitCylH)]
      fun x => s.u.velocity x - sectionAxialMean unitCylH u_raw 0 • axialUnit := by
    filter_upwards [hu_ae] with x hx
    change u_raw x - _ = s.u.velocity x - _
    rw [hx]
  have hGrad_ae : A_cyl.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)] s.u.gradient := by
    have hWeakU : WeakDerivative volume (graphTube unitCylH) u_raw A_raw := by
      intro e ψ hψ hc hs
      by_cases hNon : (tsupport ψ).Nonempty
      · have hcK : IsCompact (tsupport ψ) := hc
        have hContR : Continuous (fun x : Cartesian => x 0 ^ 2 + x 1 ^ 2) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)
        have hContZ : Continuous (fun x : Cartesian => |x 2|) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
        obtain ⟨xr, hxrMem, hxrMax⟩ := hcK.exists_isMaxOn hNon hContR.continuousOn
        obtain ⟨xz, _, hxzMax⟩ := hcK.exists_isMaxOn hNon hContZ.continuousOn
        have hr0 : 0 ≤ xr 0 ^ 2 + xr 1 ^ 2 := by positivity
        have hr1 : xr 0 ^ 2 + xr 1 ^ 2 < 1 := by
          have hmem : xr ∈ graphTube unitCylH := hs hxrMem
          change ‖(WithLp.toLp 2 ![xr 0, xr 1] : Transverse)‖ < unitCylH (xr 2) at hmem
          rw [unitCylH] at hmem
          have hsq : xr 0 ^ 2 + xr 1 ^ 2 =
              ‖(WithLp.toLp 2 ![xr 0, xr 1] : Transverse)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
          nlinarith [norm_nonneg (WithLp.toLp 2 ![xr 0, xr 1] : Transverse)]
        have hz0 : 0 ≤ |xz 2| := abs_nonneg _
        let rIn : ℝ := (xr 0 ^ 2 + xr 1 ^ 2 + 1) / 2
        let rOut : ℝ := (xr 0 ^ 2 + xr 1 ^ 2 + 3) / 4
        have hrIn_pos : 0 < rIn := by dsimp only [rIn]; linarith
        have hrIn_lt : rIn < rOut := by dsimp only [rIn, rOut]; linarith
        have hrOut_lt : rOut < 1 := by dsimp only [rOut]; linarith
        let br : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
        let bz : ContDiffBump (0 : ℝ) := ⟨|xz 2| + 1, |xz 2| + 2, by linarith, by linarith⟩
        let χ : Cartesian → ℝ := fun x => br (x 0 ^ 2 + x 1 ^ 2) * bz (x 2)
        have hχContDiff : ContDiff ℝ ∞ χ :=
          (br.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2))).mul
            (bz.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
        let U_in : Set Cartesian :=
          {x | x 0 ^ 2 + x 1 ^ 2 < rIn ∧ |x 2| < |xz 2| + 1}
        have hU_in_open : IsOpen U_in :=
          (isOpen_lt hContR continuous_const).inter (isOpen_lt hContZ continuous_const)
        have hSupp_Uin : tsupport ψ ⊆ U_in := fun x hx =>
          ⟨lt_of_le_of_lt (hxrMax hx) (by dsimp only [rIn]; linarith),
           lt_of_le_of_lt (hxzMax hx) (by linarith)⟩
        let U_out : Set Cartesian :=
          {x | rOut < x 0 ^ 2 + x 1 ^ 2} ∪ {x | |xz 2| + 2 < |x 2|}
        have hU_out_open : IsOpen U_out :=
          (isOpen_lt continuous_const hContR).union (isOpen_lt continuous_const hContZ)
        have hχ_one : ∀ x ∈ U_in, χ x = 1 := fun x hx => by
          have h1 : br (x 0 ^ 2 + x 1 ^ 2) = 1 := br.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
            exact hx.1.le)
          have h2 : bz (x 2) = 1 := bz.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            exact hx.2.le)
          simp [χ, h1, h2]
        have hχ_zero : ∀ x ∈ U_out, χ x = 0 := fun x hx => by
          rcases hx with hr | hz
          · have hr' : rOut < x 0 ^ 2 + x 1 ^ 2 := hr
            have h1 : br (x 0 ^ 2 + x 1 ^ 2) = 0 := by
              rw [← Function.notMem_support]
              intro hmem
              have hb := br.support_eq ▸ hmem
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
              linarith
            simp [χ, h1]
          · have hz' : |xz 2| + 2 < |x 2| := hz
            have h2 : bz (x 2) = 0 := by
              rw [← Function.notMem_support]
              intro hmem
              have hb := bz.support_eq ▸ hmem
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
              linarith
            simp [χ, h2]
        classical
        let u_cut : Cartesian → Cartesian := fun x =>
          if x ∈ graphTube unitCylH then χ x • u_raw x else 0
        have hu_cut_eq_in : ∀ x ∈ U_in, u_cut x = u_raw x := fun x hx => by
          have hxG : x ∈ graphTube unitCylH := by
            change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2)
            rw [unitCylH, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by positivity)]
            have hsq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
            rw [hsq]; linarith [hx.1, hrIn_lt, hrOut_lt]
          simp [u_cut, hxG, hχ_one x hx]
        have hu_cut_eq_out : ∀ x ∈ U_out, u_cut x = 0 := fun x hx => by
          by_cases hxG : x ∈ graphTube unitCylH
          · simp [u_cut, hxG, hχ_zero x hx]
          · simp [u_cut, hxG]
        have hu_cut_C1 : ContDiff ℝ 1 u_cut := by
          rw [contDiff_iff_contDiffAt]
          intro x
          by_cases hxG : x ∈ graphTube unitCylH
          · have hOp := isOpen_graphTube (h := unitCylH) continuous_const
            have hC1G : ContDiffOn ℝ 1 (fun z => χ z • u_raw z) (graphTube unitCylH) := by
              have huC1 : ContDiffOn ℝ 1 u_raw (graphTube unitCylH) := by
                rw [← Nat.cast_one, show (1 : ℕ) = 0 + 1 from rfl, Nat.cast_succ,
                  contDiffOn_succ_iff_fderivWithin hOp.uniqueDiffOn]
                refine ⟨fun z hz => ((hU_fderiv z hz).differentiableAt).differentiableWithinAt,
                  fun h => absurd h (by simp), ?_⟩
                rw [Nat.cast_zero, contDiffOn_zero]
                refine (hACont.mono (fun _ hz => subset_cylinderClosure_of_mem_tube hz)).congr fun z hz => ?_
                rw [fderivWithin_of_isOpen hOp hz, (hU_fderiv z hz).fderiv]
              exact (hχContDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn.smul huC1
            have hEv : u_cut =ᶠ[𝓝 x] fun z => χ z • u_raw z := by
              filter_upwards [hOp.mem_nhds hxG] with z hz
              simp [u_cut, hz]
            exact (hC1G.contDiffAt (hOp.mem_nhds hxG)).congr_of_eventuallyEq hEv
          · have hxOut : x ∈ U_out := by
              left
              by_contra hle
              rw [mem_ofPred_eq, not_lt] at hle
              apply hxG
              change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2)
              rw [unitCylH, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by positivity)]
              have hsq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
              rw [hsq]; linarith
            have hEv : u_cut =ᶠ[𝓝 x] 0 := by
              filter_upwards [hU_out_open.mem_nhds hxOut] with z hz
              exact hu_cut_eq_out z hz
            exact contDiffAt_const.congr_of_eventuallyEq hEv
        have hWCut := weakDerivative_fderiv (μ := volume) (Ω := graphTube unitCylH) hu_cut_C1 e ψ hψ hc hs
        have hL : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • u_cut y) =
            ∫ y in graphTube unitCylH, fderiv ℝ ψ y e • u_raw y := by
          refine setIntegral_congr_fun (isOpen_graphTube continuous_const).measurableSet fun y _ => ?_
          by_cases hy : y ∈ tsupport ψ
          · rw [hu_cut_eq_in y (hSupp_Uin hy)]
          · have hEv : ψ =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with w hw
              exact image_eq_zero_of_notMem_tsupport hw
            rw [hEv.fderiv_eq]
            simp
        have hR : (∫ y in graphTube unitCylH, ψ y • fderiv ℝ u_cut y e) =
            ∫ y in graphTube unitCylH, ψ y • A_raw y e := by
          refine setIntegral_congr_fun (isOpen_graphTube continuous_const).measurableSet fun y hyG => ?_
          by_cases hy : y ∈ tsupport ψ
          · have hEv : u_cut =ᶠ[𝓝 y] u_raw :=
              Filter.eventually_of_mem (hU_in_open.mem_nhds (hSupp_Uin hy)) hu_cut_eq_in
            rw [hEv.fderiv_eq, (hU_fderiv y hyG).fderiv]
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
        rw [← hL, ← hR]
        exact hWCut
      · rw [not_nonempty_iff_eq_empty] at hNon
        have hψ0 : ψ = 0 := by
          ext x
          by_contra hx
          have hmem : x ∈ tsupport ψ := subset_closure hx
          rw [hNon] at hmem
          exact hmem
        simp [hψ0]
    have hWeakVel : WeakDerivative volume (graphTube unitCylH) s.u.velocity s.u.gradient := by
      have hCutMeas (n : ℕ) : MeasurableSet (centeredCut (graphTube unitCylH) n) := by
        rw [centeredCut_graphTube]
        exact (@isOpen_unitSlab unitCylH ((n : ℝ) + 1) fun _ _ => continuous_const.continuousAt).measurableSet
      intro e ψ hψ hc hs
      by_cases hNon : (tsupport ψ).Nonempty
      · obtain ⟨xz, _, hxzMax⟩ := hc.exists_isMaxOn hNon
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs).continuousOn
        obtain ⟨n, hn⟩ := exists_nat_gt |xz 2|
        have hSubCut : tsupport ψ ⊆ centeredCut (graphTube unitCylH) n := fun z hz => by
          have hzG : z ∈ graphTube unitCylH := hs hz
          have hz2 : |z 2| < (n : ℝ) + 1 := by
            have hxz : |z 2| ≤ |xz 2| := hxzMax hz
            linarith [hn]
          rw [centeredCut_graphTube]
          exact ⟨hz2, hzG⟩
        have hW := s.u.weak n e ψ hψ hc hSubCut
        have hCutSub : centeredCut (graphTube unitCylH) n ⊆ graphTube unitCylH := by
          rw [centeredCut_graphTube]; exact fun _ hx => hx.2
        have hEq1 : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • s.u.velocity y) =
            ∫ y in centeredCut (graphTube unitCylH) n, fderiv ℝ ψ y e • s.u.velocity y := by
          rw [← integral_indicator (isOpen_graphTube continuous_const).measurableSet,
            ← integral_indicator (hCutMeas n)]
          congr 1; ext y
          by_cases hyC : y ∈ centeredCut (graphTube unitCylH) n
          · rw [indicator_of_mem hyC, indicator_of_mem (hCutSub hyC)]
          · rw [indicator_of_notMem hyC]
            by_cases hyG : y ∈ graphTube unitCylH
            · rw [indicator_of_mem hyG]
              have hnot : y ∉ tsupport ψ := fun hm => hyC (hSubCut hm)
              have hEv : ψ =ᶠ[𝓝 y] 0 := by
                filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with w hw
                exact image_eq_zero_of_notMem_tsupport hw
              rw [hEv.fderiv_eq]; simp
            · rw [indicator_of_notMem hyG]
        have hEq2 : (∫ y in graphTube unitCylH, ψ y • s.u.gradient y e) =
            ∫ y in centeredCut (graphTube unitCylH) n, ψ y • s.u.gradient y e := by
          rw [← integral_indicator (isOpen_graphTube continuous_const).measurableSet,
            ← integral_indicator (hCutMeas n)]
          congr 1; ext y
          by_cases hyC : y ∈ centeredCut (graphTube unitCylH) n
          · rw [indicator_of_mem hyC, indicator_of_mem (hCutSub hyC)]
          · rw [indicator_of_notMem hyC]
            by_cases hyG : y ∈ graphTube unitCylH
            · rw [indicator_of_mem hyG, image_eq_zero_of_notMem_tsupport (fun hm => hyC (hSubCut hm)), zero_smul]
            · rw [indicator_of_notMem hyG]
        rw [hEq1, hEq2]
        exact hW
      · rw [not_nonempty_iff_eq_empty] at hNon
        have hψ0 : ψ = 0 := by
          ext x
          by_contra hx
          have hmem : x ∈ tsupport ψ := subset_closure hx
          rw [hNon] at hmem
          exact hmem
        simp [hψ0]
    have hWeakDiff : WeakDerivative volume (graphTube unitCylH) (fun _ => (0 : Cartesian))
        (fun x => A_raw x - s.u.gradient x) := by
      have hCutMeas (n : ℕ) : MeasurableSet (centeredCut (graphTube unitCylH) n) := by
        rw [centeredCut_graphTube]
        exact (@isOpen_unitSlab unitCylH ((n : ℝ) + 1) fun _ _ => continuous_const.continuousAt).measurableSet
      have hSub : WeakDerivative volume (graphTube unitCylH) (fun x => u_raw x - s.u.velocity x)
          (fun x => A_raw x - s.u.gradient x) := by
        intro e ψ hψ hc hs
        have h1 := hWeakU e ψ hψ hc hs
        have h2 := hWeakVel e ψ hψ hc hs
        have hL : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • (u_raw y - s.u.velocity y)) =
            (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • u_raw y) -
              ∫ y in graphTube unitCylH, fderiv ℝ ψ y e • s.u.velocity y := by
          have hI1 : Integrable (fun y => fderiv ℝ ψ y e • u_raw y) (volume.restrict (graphTube unitCylH)) := by
            have hOnSupp : IntegrableOn (fun y => fderiv ℝ ψ y e • u_raw y) (tsupport ψ) volume :=
              ((((hψ.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).clm_apply
                continuous_const).continuousOn).smul
                (hUCont.mono (hs.trans fun _ hx => subset_cylinderClosure_of_mem_tube hx))).integrableOn_compact hc
            have hEqInd : (graphTube unitCylH).indicator (fun y => fderiv ℝ ψ y e • u_raw y) =
                (tsupport ψ).indicator (fun y => fderiv ℝ ψ y e • u_raw y) := by
              ext y
              by_cases hy : y ∈ tsupport ψ
              · rw [indicator_of_mem hy, indicator_of_mem (hs hy)]
              · rw [indicator_of_notMem hy]
                have hEv : ψ =ᶠ[𝓝 y] 0 := by
                  filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with w hw
                  exact image_eq_zero_of_notMem_tsupport hw
                by_cases hyG : y ∈ graphTube unitCylH
                · rw [indicator_of_mem hyG, hEv.fderiv_eq]; simp
                · rw [indicator_of_notMem hyG]
            change IntegrableOn (fun y => fderiv ℝ ψ y e • u_raw y) (graphTube unitCylH) volume
            rw [← integrable_indicator_iff (isOpen_graphTube continuous_const).measurableSet, hEqInd,
              integrable_indicator_iff (isClosed_tsupport ψ).measurableSet]
            exact hOnSupp
          have hI2 : Integrable (fun y => fderiv ℝ ψ y e • s.u.velocity y)
              (volume.restrict (graphTube unitCylH)) := by
            by_cases hNon : (tsupport ψ).Nonempty
            · obtain ⟨xz, _, hxzMax⟩ := hc.exists_isMaxOn hNon
                ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs).continuousOn
              obtain ⟨n, hn⟩ := exists_nat_gt |xz 2|
              have hSubCut : tsupport ψ ⊆ centeredCut (graphTube unitCylH) n := fun z hz => by
                rw [centeredCut_graphTube]
                have hxz : |z 2| ≤ |xz 2| := hxzMax hz
                exact ⟨by linarith [hn], hs hz⟩
              have hCutFin : volume (centeredCut (graphTube unitCylH) n) < ⊤ := by
                rw [centeredCut_graphTube]
                exact unitSlab_measure_lt_top_of_bounded_height
                  (by positivity) (by norm_num) (fun z => (unitCylH_radius z).2)
              let _ : IsFiniteMeasure (volume.restrict (centeredCut (graphTube unitCylH) n)) :=
                isFiniteMeasure_restrict.mpr hCutFin.ne
              obtain ⟨C1, hC1⟩ := hc.exists_bound_of_continuousOn
                ((hψ.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).clm_apply
                  continuous_const).continuousOn
              have hMemD : MemLp (fun y => fderiv ℝ ψ y e) ∞
                  (volume.restrict (centeredCut (graphTube unitCylH) n)) := by
                refine MemLp.of_bound
                  (((hψ.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).clm_apply
                    continuous_const).aestronglyMeasurable) (max C1 0) ?_
                filter_upwards with y
                by_cases hy : y ∈ tsupport ψ
                · exact (hC1 y hy).trans (le_max_left _ _)
                · have hEv : ψ =ᶠ[𝓝 y] 0 := by
                    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with w hw
                    exact image_eq_zero_of_notMem_tsupport hw
                  rw [hEv.fderiv_eq]; simp
              have hIntCut : Integrable (fun y => fderiv ℝ ψ y e • s.u.velocity y)
                  (volume.restrict (centeredCut (graphTube unitCylH) n)) :=
                ((s.u.memVelocity n).smul hMemD).integrable one_le_two
              have hCutSub : centeredCut (graphTube unitCylH) n ⊆ graphTube unitCylH := by
                rw [centeredCut_graphTube]; exact fun _ hx => hx.2
              have hCompl : ∀ y ∈ graphTube unitCylH \ centeredCut (graphTube unitCylH) n,
                  fderiv ℝ ψ y e • s.u.velocity y = 0 := fun y hy => by
                have hnot : y ∉ tsupport ψ := fun hm => hy.2 (hSubCut hm)
                have hEv : ψ =ᶠ[𝓝 y] 0 := by
                  filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with w hw
                  exact image_eq_zero_of_notMem_tsupport hw
                rw [hEv.fderiv_eq]; simp
              have hEqInd : (graphTube unitCylH).indicator (fun y => fderiv ℝ ψ y e • s.u.velocity y) =
                  (centeredCut (graphTube unitCylH) n).indicator (fun y => fderiv ℝ ψ y e • s.u.velocity y) := by
                ext y
                by_cases hyC : y ∈ centeredCut (graphTube unitCylH) n
                · rw [indicator_of_mem hyC, indicator_of_mem (hCutSub hyC)]
                · rw [indicator_of_notMem hyC]
                  by_cases hyG : y ∈ graphTube unitCylH
                  · rw [indicator_of_mem hyG, hCompl y ⟨hyG, hyC⟩]
                  · rw [indicator_of_notMem hyG]
              change IntegrableOn (fun y => fderiv ℝ ψ y e • s.u.velocity y) (graphTube unitCylH) volume
              rw [← integrable_indicator_iff (isOpen_graphTube continuous_const).measurableSet, hEqInd,
                integrable_indicator_iff (hCutMeas n)]
              exact hIntCut
            · rw [not_nonempty_iff_eq_empty] at hNon
              have hψ0 : ψ = 0 := by
                ext x; by_contra hx; have hm : x ∈ tsupport ψ := subset_closure (Function.mem_support.mpr hx); rw [hNon] at hm; exact hm
              simp [hψ0]
          rw [show (fun y => fderiv ℝ ψ y e • (u_raw y - s.u.velocity y)) =
              fun y => fderiv ℝ ψ y e • u_raw y - fderiv ℝ ψ y e • s.u.velocity y from
            funext fun y => smul_sub _ _ _]
          exact integral_sub hI1 hI2
        have hR : (∫ y in graphTube unitCylH, ψ y • (A_raw y - s.u.gradient y) e) =
            (∫ y in graphTube unitCylH, ψ y • A_raw y e) -
              ∫ y in graphTube unitCylH, ψ y • s.u.gradient y e := by
          have hI1 : Integrable (fun y => ψ y • A_raw y e) (volume.restrict (graphTube unitCylH)) := by
            have hOnSupp : IntegrableOn (fun y => ψ y • A_raw y e) (tsupport ψ) volume :=
              (hψ.continuous.continuousOn.smul
                ((ContinuousLinearMap.apply ℝ Cartesian e).continuous.comp_continuousOn
                  (hACont.mono (hs.trans fun _ hx => subset_cylinderClosure_of_mem_tube hx)))).integrableOn_compact
                hc
            have hEqInd : (graphTube unitCylH).indicator (fun y => ψ y • A_raw y e) =
                (tsupport ψ).indicator (fun y => ψ y • A_raw y e) := by
              ext y
              by_cases hy : y ∈ tsupport ψ
              · rw [indicator_of_mem hy, indicator_of_mem (hs hy)]
              · rw [indicator_of_notMem hy]
                by_cases hyG : y ∈ graphTube unitCylH
                · rw [indicator_of_mem hyG, image_eq_zero_of_notMem_tsupport hy, zero_smul]
                · rw [indicator_of_notMem hyG]
            change IntegrableOn (fun y => ψ y • A_raw y e) (graphTube unitCylH) volume
            rw [← integrable_indicator_iff (isOpen_graphTube continuous_const).measurableSet, hEqInd,
              integrable_indicator_iff (isClosed_tsupport ψ).measurableSet]
            exact hOnSupp
          have hI2 : Integrable (fun y => ψ y • s.u.gradient y e) (volume.restrict (graphTube unitCylH)) := by
            by_cases hNon : (tsupport ψ).Nonempty
            · obtain ⟨xz, _, hxzMax⟩ := hc.exists_isMaxOn hNon
                ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs).continuousOn
              obtain ⟨n, hn⟩ := exists_nat_gt |xz 2|
              have hSubCut : tsupport ψ ⊆ centeredCut (graphTube unitCylH) n := fun z hz => by
                rw [centeredCut_graphTube]
                have hxz : |z 2| ≤ |xz 2| := hxzMax hz
                exact ⟨by linarith [hn], hs hz⟩
              have hCutFin : volume (centeredCut (graphTube unitCylH) n) < ⊤ := by
                rw [centeredCut_graphTube]
                exact unitSlab_measure_lt_top_of_bounded_height
                  (by positivity) (by norm_num) (fun z => (unitCylH_radius z).2)
              let _ : IsFiniteMeasure (volume.restrict (centeredCut (graphTube unitCylH) n)) :=
                isFiniteMeasure_restrict.mpr hCutFin.ne
              obtain ⟨C1, hC1⟩ := hc.exists_bound_of_continuousOn hψ.continuous.continuousOn
              have hMemPsi : MemLp ψ ∞ (volume.restrict (centeredCut (graphTube unitCylH) n)) := by
                refine MemLp.of_bound hψ.continuous.aestronglyMeasurable (max C1 0) ?_
                filter_upwards with y
                by_cases hy : y ∈ tsupport ψ
                · exact (hC1 y hy).trans (le_max_left _ _)
                · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
              have hMemG : MemLp (fun y => s.u.gradient y e) 2 (volume.restrict (centeredCut (graphTube unitCylH) n)) :=
                ((ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp'
                  ((Lp.memLp s.u.gradient).mono_measure (Measure.restrict_mono_set volume (by
                    rw [centeredCut_graphTube]; exact fun _ hx => hx.2))))
              have hIntCut : Integrable (fun y => ψ y • s.u.gradient y e)
                  (volume.restrict (centeredCut (graphTube unitCylH) n)) :=
                (hMemG.smul hMemPsi).integrable one_le_two
              have hCutSub : centeredCut (graphTube unitCylH) n ⊆ graphTube unitCylH := by
                rw [centeredCut_graphTube]; exact fun _ hx => hx.2
              have hEqInd : (graphTube unitCylH).indicator (fun y => ψ y • s.u.gradient y e) =
                  (centeredCut (graphTube unitCylH) n).indicator (fun y => ψ y • s.u.gradient y e) := by
                ext y
                by_cases hyC : y ∈ centeredCut (graphTube unitCylH) n
                · rw [indicator_of_mem hyC, indicator_of_mem (hCutSub hyC)]
                · rw [indicator_of_notMem hyC]
                  by_cases hyG : y ∈ graphTube unitCylH
                  · rw [indicator_of_mem hyG, image_eq_zero_of_notMem_tsupport (fun hm => hyC (hSubCut hm)),
                      zero_smul]
                  · rw [indicator_of_notMem hyG]
              change IntegrableOn (fun y => ψ y • s.u.gradient y e) (graphTube unitCylH) volume
              rw [← integrable_indicator_iff (isOpen_graphTube continuous_const).measurableSet, hEqInd,
                integrable_indicator_iff (hCutMeas n)]
              exact hIntCut
            · rw [not_nonempty_iff_eq_empty] at hNon
              have hψ0 : ψ = 0 := by
                ext x; by_contra hx; have hm : x ∈ tsupport ψ := subset_closure (Function.mem_support.mpr hx); rw [hNon] at hm; exact hm
              simp [hψ0]
          rw [show (fun y => ψ y • (A_raw y - s.u.gradient y) e) =
              fun y => ψ y • A_raw y e - ψ y • s.u.gradient y e from
            funext fun y => by simp [smul_sub]]
          exact integral_sub hI1 hI2
        rw [hL, hR, h1, h2]
        abel
      refine weakDerivative_congr hSub ?_ EventuallyEq.rfl
      filter_upwards [hu_ae] with y hy
      rw [hy, sub_self]
    have hLoc : ∀ a b : ℝ, MemLp (fun x => A_raw x - s.u.gradient x) 2
        (volume.restrict (rampSlab unitCylH (Icc a b))) := fun a b => by
      have hFin : volume (rampSlab unitCylH (Icc a b)) < ⊤ := by
        let N := max |a| |b| + 1
        have hSubW : rampSlab unitCylH (Icc a b) ⊆ window unitCylH N := fun z hz =>
          ⟨⟨by dsimp only [N]; linarith [hz.1.1, neg_abs_le a, le_max_left |a| |b|],
            by dsimp only [N]; linarith [hz.1.2, le_abs_self b, le_max_right |a| |b|]⟩, hz.2⟩
        exact lt_of_le_of_lt (measure_mono hSubW)
          (window_volume_bound (fun z => (unitCylH_radius z).1)
            (fun z => (unitCylH_radius z).2) (by positivity)).1
      let _ : IsFiniteMeasure (volume.restrict (rampSlab unitCylH (Icc a b))) :=
        isFiniteMeasure_restrict.mpr hFin.ne
      have hSubG : rampSlab unitCylH (Icc a b) ⊆ graphTube unitCylH := fun _ hx => hx.2
      have hMemA : MemLp A_raw 2 (volume.restrict (rampSlab unitCylH (Icc a b))) := by
        refine MemLp.of_bound ?_ B ?_
        · exact (hACont.mono (fun _ hx => subset_cylinderClosure_of_mem_tube hx)).aestronglyMeasurable
            (isOpen_graphTube continuous_const).measurableSet |>.mono_measure
            (Measure.restrict_mono_set volume hSubG)
        · filter_upwards [ae_restrict_mem ((measurableSet_Icc.preimage
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter
            (isOpen_graphTube continuous_const).measurableSet)] with z hz
          exact hASup ⟨z, subset_cylinderClosure_of_mem_tube hz.2⟩
      exact hMemA.sub ((Lp.memLp s.u.gradient).mono_measure (Measure.restrict_mono_set volume hSubG))
    have hZero := weakDerivative_const_eq_zero_ae_cyl hWeakDiff hLoc
    have hEqRaw : A_raw =ᵐ[volume.restrict (graphTube unitCylH)] s.u.gradient := by
      filter_upwards [hZero] with x hx
      exact sub_eq_zero.mp hx
    filter_upwards [ae_restrict_mem (isOpen_graphTube continuous_const).measurableSet, hEqRaw]
      with x hxΩ hx
    rwa [hACyl_eq x (subset_cylinderClosure_of_mem_tube hxΩ)]
  have hSymm := energyRep_symmetric_on_centeredSlab s.u 0
  have hu_rot_ae (φ : ℝ) :
      (fun x => u_reg (rotateCartesian φ x)) =ᵐ[volume.restrict (graphTube unitCylH)]
        fun x => rotateCartesian φ (u_reg x) := by
    have hRotS : ∀ᵐ x ∂(volume.restrict (graphTube unitCylH)),
        s.u.velocity (rotateCartesian φ x) = rotateCartesian φ (s.u.velocity x) :=
      (energyVelocity_ae_equivariant continuous_const unitSlab_one_volume_lt_top s.u).1 (φ : Real.Angle)
      |>.mono fun x hx => by simpa only [rotation_real] using hx
    have hRotPres : MeasurePreserving (rotation (φ : Real.Angle))
        (volume.restrict (graphTube unitCylH)) (volume.restrict (graphTube unitCylH)) := by
      have hm := (rotation (φ : Real.Angle)).measurePreserving.restrict_preimage
        (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet
      have hpre : rotation (φ : Real.Angle) ⁻¹' graphTube unitCylH = graphTube unitCylH :=
        Set.ext fun _ => rotation_mem_cylinderTube_iff _
      rwa [hpre] at hm
    have hPull0 := hRotPres.quasiMeasurePreserving.ae_eq_comp hu_ae
    have hPull : (fun x => u_raw (rotateCartesian φ x)) =ᵐ[volume.restrict (graphTube unitCylH)]
        fun x => s.u.velocity (rotateCartesian φ x) :=
      hPull0.mono fun x hx => by
        dsimp only [Function.comp_apply] at hx
        simpa only [rotation_real] using hx
    filter_upwards [hu_ae, hPull, hRotS] with x hx hpx hsr
    have hAx : rotateCartesian φ axialUnit = axialUnit := by
      ext i; fin_cases i <;> simp [rotateCartesian, axialUnit, Real.cos, Real.sin]
    change u_raw (rotateCartesian φ x) - sectionAxialMean unitCylH u_raw 0 • axialUnit =
      rotateCartesian φ (u_raw x - sectionAxialMean unitCylH u_raw 0 • axialUnit)
    rw [hpx, hsr, hx]
    simp only [← rotation_real, map_sub, map_smul]
    rw [show (rotation (φ : Real.Angle)) axialUnit = rotateCartesian φ axialUnit from
      rotation_real φ axialUnit, hAx]
  have hu_ref_ae :
      (fun x => u_reg (WithLp.toLp 2 ![x 0, -x 1, x 2])) =ᵐ[volume.restrict (graphTube unitCylH)]
        fun x => WithLp.toLp 2 ![u_reg x 0, -u_reg x 1, u_reg x 2] := by
    have hRefS : ∀ᵐ x ∂(volume.restrict (graphTube unitCylH)),
        s.u.velocity (reflection x) = reflection (s.u.velocity x) :=
      (energyVelocity_ae_equivariant continuous_const unitSlab_one_volume_lt_top s.u).2
    have hRefPres := reflection.measurePreserving.restrict_preimage
      (isOpen_graphTube (h := unitCylH) continuous_const).measurableSet
    have hpre : reflection ⁻¹' graphTube unitCylH = graphTube unitCylH :=
      Set.ext fun _ => reflection_mem_cylinderTube_iff
    rw [hpre] at hRefPres
    have hPull := hRefPres.quasiMeasurePreserving.ae_eq_comp hu_ae
    filter_upwards [hu_ae, hPull, hRefS] with x hx hpx hsr
    dsimp only [Function.comp_apply] at hpx
    have hRefEq (z : Cartesian) : reflection z = WithLp.toLp 2 ![z 0, -z 1, z 2] := by
      ext i; fin_cases i <;> simp [reflection_apply]
    have hAx : reflection axialUnit = axialUnit := by
      ext i; fin_cases i <;> simp [reflection_apply, axialUnit]
    change u_raw (WithLp.toLp 2 ![x 0, -x 1, x 2]) - sectionAxialMean unitCylH u_raw 0 • axialUnit =
      WithLp.toLp 2 ![(u_raw x - sectionAxialMean unitCylH u_raw 0 • axialUnit) 0,
        -(u_raw x - sectionAxialMean unitCylH u_raw 0 • axialUnit) 1,
        (u_raw x - sectionAxialMean unitCylH u_raw 0 • axialUnit) 2]
    rw [← hRefEq x, hpx, hsr, hx, ← hRefEq, map_sub, map_smul, hAx]
  have hOp := isOpen_graphTube (h := unitCylH) continuous_const
  have hClosG : closure (graphTube unitCylH) = cylinderClosure := by
    apply Subset.antisymm
    · exact isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
        subset_cylinderClosure_of_mem_tube hx
    · intro x hx
      let seq : ℕ → Cartesian := fun k =>
        WithLp.toLp 2 ![(1 - 1 / ((k : ℝ) + 2)) * x 0, (1 - 1 / ((k : ℝ) + 2)) * x 1, x 2]
      have hMem (k : ℕ) : seq k ∈ graphTube unitCylH := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hε : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hkpos]; linarith
        have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
        have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
        change ‖(WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse)‖ < unitCylH ((seq k) 2)
        have ht : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
            (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
          ext i; fin_cases i <;> simp [seq]
        rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
        have hxTr := (mem_cylinderClosure_iff x).mp hx
        calc
          (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
              ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hxTr hc0.le
          _ < 1 * 1 := mul_lt_mul_of_pos_right hc1 zero_lt_one
          _ = 1 := one_mul 1
      have hLim : Tendsto seq atTop (𝓝 x) := by
        have hDiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [show (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k => k + 1) by
            ext k; simp [Nat.cast_add]; ring]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h1ε : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
        have heqSeq : seq = fun k : ℕ =>
            (1 - 1 / ((k : ℝ) + 2)) • WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2) := by
          ext k i; fin_cases i <;> simp [seq, axialShift]
        rw [heqSeq]
        have hX : WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2) = x := by
          ext i; fin_cases i <;> simp [axialShift]
        have hLim0 : Tendsto (fun k : ℕ =>
              (1 - 1 / ((k : ℝ) + 2)) • WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2))
            atTop (𝓝 (WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2))) := by
          simpa only [one_smul] using
            (h1ε.smul (tendsto_const_nhds (x := WithLp.toLp 2 ![x 0, x 1, 0]))).add
              (tendsto_const_nhds (x := axialShift (x 2)))
        rwa [hX] at hLim0
      exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩
  have hu_rot (φ : ℝ) : ∀ x ∈ cylinderClosure, u_reg (rotateCartesian φ x) = rotateCartesian φ (u_reg x) := by
    have hOnOpen : EqOn (fun x => u_reg (rotateCartesian φ x)) (fun x => rotateCartesian φ (u_reg x))
        (graphTube unitCylH) := by
      refine eqOn_open_of_ae_eq hOp ?_ ?_ (hu_rot_ae φ) EventuallyEq.rfl
      · exact hU_reg_cont.comp (rotation (φ : Real.Angle)).continuous.continuousOn
          fun x hx => by
            have := rotateCartesian_mem_cylinderClosure φ (subset_cylinderClosure_of_mem_tube hx)
            simpa only [rotation_real] using this
      · exact (rotation (φ : Real.Angle)).continuous.continuousOn.comp
          (hU_reg_cont.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
          fun _ _ => mem_univ _
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (hU_reg_cont.comp (rotation (φ : Real.Angle)).continuous.continuousOn
        fun x hx => by rw [hClosG] at hx; exact rotateCartesian_mem_cylinderClosure φ hx)
      ((rotation (φ : Real.Angle)).continuous.continuousOn.comp
        (hU_reg_cont.mono (by rw [hClosG])) fun _ _ => mem_univ _)
    rwa [hClosG] at hOnClos
  have hu_ref : ∀ x ∈ cylinderClosure,
      u_reg (WithLp.toLp 2 ![x 0, -x 1, x 2]) = WithLp.toLp 2 ![u_reg x 0, -u_reg x 1, u_reg x 2] := by
    have hRefEq (z : Cartesian) : reflection z = WithLp.toLp 2 ![z 0, -z 1, z 2] := by
      ext i; fin_cases i <;> simp [reflection_apply]
    have hRefCont : Continuous (fun x : Cartesian => WithLp.toLp 2 ![x 0, -x 1, x 2]) := by
      simpa only [← funext hRefEq] using reflection.continuous
    have hOnOpen : EqOn (fun x => u_reg (WithLp.toLp 2 ![x 0, -x 1, x 2]))
        (fun x => WithLp.toLp 2 ![u_reg x 0, -u_reg x 1, u_reg x 2]) (graphTube unitCylH) := by
      refine eqOn_open_of_ae_eq hOp ?_ ?_ hu_ref_ae EventuallyEq.rfl
      · exact hU_reg_cont.comp hRefCont.continuousOn
          fun x hx => reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hx)
      · exact hRefCont.continuousOn.comp
          (hU_reg_cont.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
          fun _ _ => mem_univ _
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (hU_reg_cont.comp hRefCont.continuousOn
        fun x hx => by rw [hClosG] at hx; exact reflect_mem_cylinderClosure hx)
      (hRefCont.continuousOn.comp
        (hU_reg_cont.mono (by rw [hClosG])) fun _ _ => mem_univ _)
    rwa [hClosG] at hOnClos
  have hu_swirl : ∀ x ∈ cylinderClosure, -x 1 * u_reg x 0 + x 0 * u_reg x 1 = 0 := by
    intro x hx
    let r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    by_cases hr0 : r = 0
    · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hr0
        rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      simp [hx0, hx1]
    · have hrPos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let z : ℂ := ⟨x 0 / r, x 1 / r⟩
      have hzNormSq : Complex.normSq z = 1 := by
        rw [Complex.normSq_apply]
        change (x 0 / r) * (x 0 / r) + (x 1 / r) * (x 1 / r) = 1
        have hrSq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hrPos.ne']
        nlinarith [hrSq]
      have hzNorm : ‖z‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, hzNormSq, Real.sqrt_one]
      have hzNe : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzNorm; norm_num at hzNorm
      have hCos : Real.cos z.arg = x 0 / r := by
        have h := Complex.cos_arg hzNe
        rwa [hzNorm, div_one] at h
      have hSin : Real.sin z.arg = x 1 / r := by
        have h := Complex.sin_arg
        simpa only [hzNorm, div_one] using h z
      have hr1 : r ≤ 1 := by
        have hTr := (mem_cylinderClosure_iff x).mp hx
        have hEqR : r = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [r, Real.norm_eq_abs, sq_abs]
        rwa [hEqR]
      let m : Cartesian := meridianPoint r (x 2)
      have hmC : m ∈ cylinderClosure := meridianPoint_mem_cylinderClosure hrPos.le hr1
      have hxm : rotateCartesian z.arg m = x := by
        ext i; fin_cases i
        · change Real.cos z.arg * r - Real.sin z.arg * 0 = x 0
          rw [hCos, mul_zero, sub_zero, div_mul_cancel₀ _ hrPos.ne']
        · change Real.sin z.arg * r + Real.cos z.arg * 0 = x 1
          rw [hSin, mul_zero, add_zero, div_mul_cancel₀ _ hrPos.ne']
        · rfl
      have hmRef : WithLp.toLp 2 ![m 0, -m 1, m 2] = m := by
        ext i; fin_cases i <;> simp [m, meridianPoint]
      have hm1 : u_reg m 1 = 0 := by
        have hRef := hu_ref m hmC
        rw [hmRef] at hRef
        have h1 := congrArg (fun v : Cartesian => v 1) hRef
        change u_reg m 1 = -(u_reg m 1) at h1
        linarith
      have hU := hu_rot z.arg m hmC
      rw [hxm] at hU
      have hU0 : u_reg x 0 = Real.cos z.arg * u_reg m 0 := by
        have h0 := congrArg (fun v : Cartesian => v 0) hU
        simpa [rotateCartesian, hm1] using h0
      have hU1 : u_reg x 1 = Real.sin z.arg * u_reg m 0 := by
        have h1 := congrArg (fun v : Cartesian => v 1) hU
        simpa [rotateCartesian, hm1] using h1
      have hx0 : x 0 = r * Real.cos z.arg := by rw [hCos]; field_simp [hrPos.ne']
      have hx1 : x 1 = r * Real.sin z.arg := by rw [hSin]; field_simp [hrPos.ne']
      rw [hx0, hx1, hU0, hU1]
      ring
  have hA_rot (φ : ℝ) : ∀ x ∈ cylinderClosure,
      tensorConjugation (rotation (φ : Real.Angle)) (A_cyl.toCartesian (rotateCartesian φ x)) =
        A_cyl.toCartesian x := by
    have hOnOpen : EqOn
        (fun x => tensorConjugation (rotation (φ : Real.Angle)) (A_cyl.toCartesian (rotateCartesian φ x)))
        A_cyl.toCartesian (graphTube unitCylH) := by
      intro x hx
      have hRotMem : rotateCartesian φ x ∈ graphTube unitCylH := by
        rw [← rotation_real]; exact (rotation_mem_cylinderTube_iff (φ : Real.Angle)).mpr hx
      have hL : HasFDerivAt (fun z => u_reg (rotateCartesian φ z))
          ((A_cyl.toCartesian (rotateCartesian φ x)).comp (rotation (φ : Real.Angle)).toContinuousLinearMap)
          x := by
        have hIn : HasFDerivAt (fun z => rotateCartesian φ z)
            (rotation (φ : Real.Angle)).toContinuousLinearMap x := by
          rw [show (fun z => rotateCartesian φ z) =
              ⇑((rotation (φ : Real.Angle)).toContinuousLinearMap) from
            funext fun z => (rotation_real φ z).symm]
          exact (rotation (φ : Real.Angle)).toContinuousLinearMap.hasFDerivAt
        exact (hU_reg_fderiv _ hRotMem).comp x hIn
      have hR : HasFDerivAt (fun z => rotateCartesian φ (u_reg z))
          ((rotation (φ : Real.Angle)).toContinuousLinearMap.comp (A_cyl.toCartesian x)) x := by
        have hOut : HasFDerivAt (fun w => rotateCartesian φ w)
            (rotation (φ : Real.Angle)).toContinuousLinearMap (u_reg x) := by
          rw [show (fun w => rotateCartesian φ w) =
              ⇑((rotation (φ : Real.Angle)).toContinuousLinearMap) from
            funext fun w => (rotation_real φ w).symm]
          exact (rotation (φ : Real.Angle)).toContinuousLinearMap.hasFDerivAt
        exact hOut.comp x (hU_reg_fderiv x hx)
      have hEv : (fun z => u_reg (rotateCartesian φ z)) =ᶠ[𝓝 x] fun z => rotateCartesian φ (u_reg z) :=
        Filter.eventually_of_mem (hOp.mem_nhds hx) fun z hz =>
          hu_rot φ z (subset_cylinderClosure_of_mem_tube hz)
      have hEqDer := (hL.congr_of_eventuallyEq hEv.symm).unique hR
      ext v
      rw [AppB.Lemma01TensorAverage.tensorConjugation_apply]
      have hv := congrArg (fun L : Tensor => L v) hEqDer
      change (A_cyl.toCartesian (rotateCartesian φ x)) (rotation (φ : Real.Angle) v) =
        rotation (φ : Real.Angle) (A_cyl.toCartesian x v) at hv
      rw [hv, LinearIsometryEquiv.symm_apply_apply]
    have hA_clos : ContinuousOn A_cyl.toCartesian cylinderClosure :=
      A_cyl.continuousOn_toCartesian
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (((AppB.Lemma01TensorAverage.tensorConjugation (rotation (φ : Real.Angle))).continuous.continuousOn.comp
        (hA_clos.comp (rotation (φ : Real.Angle)).continuous.continuousOn fun x hx => by
          rw [hClosG] at hx
          have := rotateCartesian_mem_cylinderClosure φ hx
          simpa only [rotation_real] using this)
        fun _ _ => mem_univ _).congr fun x _ => by dsimp only [Function.comp_apply]; rfl)
      (hA_clos.mono (by rw [hClosG]))
    rw [hClosG] at hOnClos
    exact hOnClos
  have hA_ref : ∀ x ∈ cylinderClosure,
      tensorConjugation reflection (A_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])) =
        A_cyl.toCartesian x := by
    have hRefEq (z : Cartesian) : reflection z = WithLp.toLp 2 ![z 0, -z 1, z 2] := by
      ext i; fin_cases i <;> simp [reflection_apply]
    have hOnOpen : EqOn
        (fun x => tensorConjugation reflection (A_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])))
        A_cyl.toCartesian (graphTube unitCylH) := by
      intro x hx
      have hRefMem : WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ graphTube unitCylH := by
        rw [← hRefEq]; exact reflection_mem_cylinderTube_iff.mpr hx
      have hL : HasFDerivAt (fun z => u_reg (WithLp.toLp 2 ![z 0, -z 1, z 2]))
          ((A_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])).comp reflection.toContinuousLinearMap) x := by
        have hIn : HasFDerivAt (fun z => WithLp.toLp 2 ![z 0, -z 1, z 2])
            reflection.toContinuousLinearMap x := by
          rw [show (fun z => WithLp.toLp 2 ![z 0, -z 1, z 2]) =
              ⇑(reflection.toContinuousLinearMap) from
            funext fun z => (hRefEq z).symm]
          exact reflection.toContinuousLinearMap.hasFDerivAt
        exact (hU_reg_fderiv _ hRefMem).comp x hIn
      have hR : HasFDerivAt (fun z => WithLp.toLp 2 ![u_reg z 0, -u_reg z 1, u_reg z 2])
          (reflection.toContinuousLinearMap.comp (A_cyl.toCartesian x)) x := by
        have hOut : HasFDerivAt (fun w => WithLp.toLp 2 ![w 0, -w 1, w 2])
            reflection.toContinuousLinearMap (u_reg x) := by
          rw [show (fun w => WithLp.toLp 2 ![w 0, -w 1, w 2]) =
              ⇑(reflection.toContinuousLinearMap) from
            funext fun w => (hRefEq w).symm]
          exact reflection.toContinuousLinearMap.hasFDerivAt
        exact hOut.comp x (hU_reg_fderiv x hx)
      have hEv : (fun z => u_reg (WithLp.toLp 2 ![z 0, -z 1, z 2])) =ᶠ[𝓝 x]
          fun z => WithLp.toLp 2 ![u_reg z 0, -u_reg z 1, u_reg z 2] :=
        Filter.eventually_of_mem (hOp.mem_nhds hx) fun z hz =>
          hu_ref z (subset_cylinderClosure_of_mem_tube hz)
      have hEqDer := (hL.congr_of_eventuallyEq hEv.symm).unique hR
      ext v
      rw [AppB.Lemma01TensorAverage.tensorConjugation_apply]
      have hv := congrArg (fun L : Tensor => L v) hEqDer
      change (A_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])) (reflection v) =
        reflection (A_cyl.toCartesian x v) at hv
      rw [hv, LinearIsometryEquiv.symm_apply_apply]
    have hA_clos : ContinuousOn A_cyl.toCartesian cylinderClosure := A_cyl.continuousOn_toCartesian
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (((AppB.Lemma01TensorAverage.tensorConjugation reflection).continuous.continuousOn.comp
        (hA_clos.comp (by simpa only [← funext hRefEq] using reflection.continuous.continuousOn)
          fun x hx => by rw [hClosG] at hx; exact reflect_mem_cylinderClosure hx)
        fun _ _ => mem_univ _).congr fun x _ => by dsimp only [Function.comp_apply]; rfl)
      (hA_clos.mono (by rw [hClosG]))
    rwa [hClosG] at hOnClos
  have hp_rot (φ : ℝ) : ∀ x ∈ cylinderClosure, p_cyl.toCartesian (rotateCartesian φ x) = p_cyl.toCartesian x := by
    have hpRotAE : (fun x => p_cyl.toCartesian (rotateCartesian φ x)) =ᵐ[volume.restrict (graphTube unitCylH)]
        p_cyl.toCartesian := by
      have hS := ((mem_invariantScalars_iff continuous_const s.p.1).mp s.p.2).1 (φ : Real.Angle)
      have hRotPres : MeasurePreserving (rotation (φ : Real.Angle))
          (volume.restrict (graphTube unitCylH)) (volume.restrict (graphTube unitCylH)) := by
        have hm := (rotation (φ : Real.Angle)).measurePreserving.restrict_preimage hOp.measurableSet
        have hpre : rotation (φ : Real.Angle) ⁻¹' graphTube unitCylH = graphTube unitCylH :=
          Set.ext fun _ => rotation_mem_cylinderTube_iff _
        rwa [hpre] at hm
      have hPull := hRotPres.quasiMeasurePreserving.ae_eq_comp hp_ae
      filter_upwards [hp_ae, hPull, hS] with x hx hpx hsx
      dsimp only [Function.comp_apply] at hpx
      rw [← rotation_real φ x, hpx, hsx, hx]
    have hp_clos : ContinuousOn p_cyl.toCartesian cylinderClosure := p_cyl.continuousOn_toCartesian
    have hOnOpen : EqOn (fun x => p_cyl.toCartesian (rotateCartesian φ x)) p_cyl.toCartesian
        (graphTube unitCylH) := by
      refine eqOn_open_of_ae_eq hOp ?_ (hp_clos.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
        hpRotAE EventuallyEq.rfl
      exact hp_clos.comp (rotation (φ : Real.Angle)).continuous.continuousOn fun x hx => by
        have := rotateCartesian_mem_cylinderClosure φ (subset_cylinderClosure_of_mem_tube hx)
        simpa only [rotation_real] using this
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (hp_clos.comp (rotation (φ : Real.Angle)).continuous.continuousOn fun x hx => by
        rw [hClosG] at hx
        have := rotateCartesian_mem_cylinderClosure φ hx
        simpa only [rotation_real] using this)
      (hp_clos.mono (by rw [hClosG]))
    rwa [hClosG] at hOnClos
  have hp_ref : ∀ x ∈ cylinderClosure,
      p_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2]) = p_cyl.toCartesian x := by
    have hRefEq (z : Cartesian) : reflection z = WithLp.toLp 2 ![z 0, -z 1, z 2] := by
      ext i; fin_cases i <;> simp [reflection_apply]
    have hpRefAE : (fun x => p_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2])) =ᵐ[
        volume.restrict (graphTube unitCylH)] p_cyl.toCartesian := by
      have hS := ((mem_invariantScalars_iff continuous_const s.p.1).mp s.p.2).2
      have hRefPres : MeasurePreserving reflection
          (volume.restrict (graphTube unitCylH)) (volume.restrict (graphTube unitCylH)) := by
        have hm := reflection.measurePreserving.restrict_preimage hOp.measurableSet
        have hpre : reflection ⁻¹' graphTube unitCylH = graphTube unitCylH :=
          Set.ext fun _ => reflection_mem_cylinderTube_iff
        rwa [hpre] at hm
      have hPull := hRefPres.quasiMeasurePreserving.ae_eq_comp hp_ae
      filter_upwards [hp_ae, hPull, hS] with x hx hpx hsx
      dsimp only [Function.comp_apply] at hpx
      rw [← hRefEq x, hpx, hsx, hx]
    have hp_clos : ContinuousOn p_cyl.toCartesian cylinderClosure := p_cyl.continuousOn_toCartesian
    have hOnOpen : EqOn (fun x => p_cyl.toCartesian (WithLp.toLp 2 ![x 0, -x 1, x 2]))
        p_cyl.toCartesian (graphTube unitCylH) := by
      refine eqOn_open_of_ae_eq hOp ?_ (hp_clos.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx)
        hpRefAE EventuallyEq.rfl
      exact hp_clos.comp (by simpa only [← funext hRefEq] using reflection.continuous.continuousOn)
        fun x hx => reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hx)
    have hOnClos := eqOn_closure_of_continuousOn hOnOpen
      (hp_clos.comp (by simpa only [← funext hRefEq] using reflection.continuous.continuousOn)
        fun x hx => by rw [hClosG] at hx; exact reflect_mem_cylinderClosure hx)
      (hp_clos.mono (by rw [hClosG]))
    rwa [hClosG] at hOnClos
  have hSecAxZero : sectionAxialMean unitCylH u_reg 0 = 0 := by
    have huInt : IntervalIntegrable (fun r : ℝ => r * u_raw (meridianPoint r 0) 2) volume 0 1 := by
      have hC0 : ContinuousOn (fun r : ℝ => u_raw (meridianPoint r 0)) (Icc 0 1) :=
        hUCont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
      exact (continuous_id.continuousOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hC0)).intervalIntegrable_of_Icc
        zero_le_one
    exact Lemma06Kinematics.normalizeCentralGauge_zero (by norm_num [unitCylH]) huInt
  have hSecDiscZero : sectionMean unitCylH u_reg 0 = 0 := by
    have hAxis : CartesianAxisymmetricOn (rampSlab unitCylH {0}) u_reg := fun x hx φ =>
      hu_rot φ x (subset_cylinderClosure_of_mem_tube hx.2)
    rw [sectionMean, ← sectionAxialMean_eq_disc (mem_singleton (0 : ℝ)) (by norm_num [unitCylH]) hAxis]
    exact hSecAxZero
  have hu_reg_shift_ae : ∃ m : ℝ, (fun x => u_reg x + m • axialUnit) =ᵐ[
      volume.restrict (graphTube unitCylH)] s.u.velocity := by
    refine ⟨sectionAxialMean unitCylH u_raw 0, ?_⟩
    filter_upwards [hu_ae] with x hx
    change (u_raw x - sectionAxialMean unitCylH u_raw 0 • axialUnit) +
      sectionAxialMean unitCylH u_raw 0 • axialUnit = s.u.velocity x
    simpa only [sub_add_cancel] using hx
  have hu_reg_weak : WeakDerivative volume (graphTube unitCylH) u_reg A_cyl.toCartesian := by
    intro e ψ hψ hc hs
    by_cases hNon : (tsupport ψ).Nonempty
    · obtain ⟨xr, hxrMem, hxrMax⟩ := hc.exists_isMaxOn hNon
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)).continuousOn
      obtain ⟨xz, _, hxzMax⟩ := hc.exists_isMaxOn hNon
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs.continuousOn
      have hr1 : xr 0 ^ 2 + xr 1 ^ 2 < 1 := by
        have hmem : xr ∈ graphTube unitCylH := hs hxrMem
        change ‖(WithLp.toLp 2 ![xr 0, xr 1] : Transverse)‖ < unitCylH (xr 2) at hmem
        rw [unitCylH] at hmem
        have hsq : xr 0 ^ 2 + xr 1 ^ 2 =
            ‖(WithLp.toLp 2 ![xr 0, xr 1] : Transverse)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
        nlinarith [norm_nonneg (WithLp.toLp 2 ![xr 0, xr 1] : Transverse)]
      have hr0 : 0 ≤ xr 0 ^ 2 + xr 1 ^ 2 := by positivity
      have hz0 : 0 ≤ |xz 2| := abs_nonneg _
      let rIn : ℝ := (xr 0 ^ 2 + xr 1 ^ 2 + 1) / 2
      let rOut : ℝ := (xr 0 ^ 2 + xr 1 ^ 2 + 3) / 4
      let br : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, by dsimp only [rIn]; linarith, by dsimp only [rIn, rOut]; linarith⟩
      let bz : ContDiffBump (0 : ℝ) := ⟨|xz 2| + 1, |xz 2| + 2, by linarith, by linarith⟩
      let χ : Cartesian → ℝ := fun x => br (x 0 ^ 2 + x 1 ^ 2) * bz (x 2)
      let U_in : Set Cartesian := {x | x 0 ^ 2 + x 1 ^ 2 < rIn ∧ |x 2| < |xz 2| + 1}
      let U_out : Set Cartesian := {x | rOut < x 0 ^ 2 + x 1 ^ 2} ∪ {x | |xz 2| + 2 < |x 2|}
      have hU_in_open : IsOpen U_in :=
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)) continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)
      have hU_out_open : IsOpen U_out :=
        (isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))).union
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs)
      classical
      let u_cut : Cartesian → Cartesian := fun x =>
        if x ∈ graphTube unitCylH then χ x • u_reg x else 0
      have hSupp_Uin : tsupport ψ ⊆ U_in := fun x hx => by
        have hxr : x 0 ^ 2 + x 1 ^ 2 ≤ xr 0 ^ 2 + xr 1 ^ 2 := hxrMax hx
        have hxz : |x 2| ≤ |xz 2| := hxzMax hx
        exact ⟨lt_of_le_of_lt hxr (by dsimp only [rIn]; linarith), lt_of_le_of_lt hxz (by linarith)⟩
      have hu_cut_in : ∀ x ∈ U_in, u_cut x = u_reg x := fun x hx => by
        have hxG : x ∈ graphTube unitCylH := by
          change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2)
          rw [unitCylH, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by positivity)]
          have hsq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
          have hrIn_lt_out : rIn < rOut := by dsimp only [rIn, rOut]; linarith
          have hrOut_lt : rOut < 1 := by dsimp only [rOut]; linarith
          rw [hsq]; linarith [hx.1]
        have h1 : br (x 0 ^ 2 + x 1 ^ 2) = 1 := br.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          exact hx.1.le)
        have h2 : bz (x 2) = 1 := bz.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx.2.le)
        simp [u_cut, hxG, χ, h1, h2]
      have hu_cut_out : ∀ x ∈ U_out, u_cut x = 0 := fun x hx => by
        have hχ0 : χ x = 0 := by
          rcases hx with hr | hz
          · have hr' : rOut < x 0 ^ 2 + x 1 ^ 2 := hr
            have h1 : br (x 0 ^ 2 + x 1 ^ 2) = 0 := by
              rw [← Function.notMem_support]
              intro hm; have hb := br.support_eq ▸ hm
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
              linarith
            simp [χ, h1]
          · have hz' : |xz 2| + 2 < |x 2| := hz
            have h2 : bz (x 2) = 0 := by
              rw [← Function.notMem_support]
              intro hm; have hb := bz.support_eq ▸ hm
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb; linarith
            simp [χ, h2]
        by_cases hxG : x ∈ graphTube unitCylH <;> simp [u_cut, hxG, hχ0]
      have hu_cut_C1 : ContDiff ℝ 1 u_cut := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hxG : x ∈ graphTube unitCylH
        · have huC1 : ContDiffOn ℝ 1 u_reg (graphTube unitCylH) := by
            rw [← Nat.cast_one, show (1 : ℕ) = 0 + 1 from rfl, Nat.cast_succ,
              contDiffOn_succ_iff_fderivWithin hOp.uniqueDiffOn]
            refine ⟨fun z hz => (hU_reg_fderiv z hz).differentiableAt.differentiableWithinAt,
              fun h => absurd h (by simp), ?_⟩
            rw [Nat.cast_zero, contDiffOn_zero]
            refine (A_cyl.continuousOn_toCartesian.mono (fun _ hz => subset_cylinderClosure_of_mem_tube hz)).congr
              fun z hz => ?_
            rw [fderivWithin_of_isOpen hOp hz, (hU_reg_fderiv z hz).fderiv]
          have hχCD : ContDiff ℝ ∞ χ :=
            (br.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2))).mul
              (bz.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
          have hEv : u_cut =ᶠ[𝓝 x] fun z => χ z • u_reg z :=
            Filter.eventually_of_mem (hOp.mem_nhds hxG) fun z hz => by simp [u_cut, hz]
          exact (((hχCD.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn.smul huC1).contDiffAt (hOp.mem_nhds hxG)).congr_of_eventuallyEq
            hEv
        · have hxOut : x ∈ U_out := by
            left; by_contra hle; rw [mem_ofPred_eq, not_lt] at hle; apply hxG
            change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < unitCylH (x 2)
            rw [unitCylH, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by positivity)]
            have hsq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
            have hrOut_lt : rOut < 1 := by dsimp only [rOut]; linarith
            rw [hsq]; linarith
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU_out_open.mem_nhds hxOut) hu_cut_out)
      have hW := weakDerivative_fderiv (μ := volume) (Ω := graphTube unitCylH) hu_cut_C1 e ψ hψ hc hs
      have hL : (∫ y in graphTube unitCylH, fderiv ℝ ψ y e • u_cut y) =
          ∫ y in graphTube unitCylH, fderiv ℝ ψ y e • u_reg y := by
        refine setIntegral_congr_fun hOp.measurableSet fun y _ => ?_
        by_cases hy : y ∈ tsupport ψ
        · rw [hu_cut_in y (hSupp_Uin hy)]
        · have hEv : ψ =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hy) fun _ hw =>
              image_eq_zero_of_notMem_tsupport hw
          rw [hEv.fderiv_eq]; simp
      have hR : (∫ y in graphTube unitCylH, ψ y • fderiv ℝ u_cut y e) =
          ∫ y in graphTube unitCylH, ψ y • A_cyl.toCartesian y e := by
        refine setIntegral_congr_fun hOp.measurableSet fun y hyG => ?_
        by_cases hy : y ∈ tsupport ψ
        · have hEv : u_cut =ᶠ[𝓝 y] u_reg :=
            Filter.eventually_of_mem (hU_in_open.mem_nhds (hSupp_Uin hy)) hu_cut_in
          rw [hEv.fderiv_eq, (hU_reg_fderiv y hyG).fderiv]
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
      rw [← hL, ← hR]; exact hW
    · rw [not_nonempty_iff_eq_empty] at hNon
      have hψ0 : ψ = 0 := by
        ext x; by_contra hx; have hm : x ∈ tsupport ψ := subset_closure (Function.mem_support.mpr hx); rw [hNon] at hm; exact hm
      simp [hψ0]
  refine ⟨⟨s, u_reg, A_cyl, p_cyl, hu_reg_shift_ae, hGrad_ae, hp_ae, hu_reg_weak,
    hU_reg_cont, hU_reg_fderiv, hu_rot, hu_ref, hu_swirl,
    hA_rot, hA_ref, hp_rot, hp_ref, hSecAxZero, hSecDiscZero⟩, ?_, hsBd⟩
  have hSum : ‖A_cyl‖ + ‖p_cyl‖ ≤ 18 * B := by linarith
  calc
    ‖A_cyl‖ + ‖p_cyl‖ ≤ 18 * B := hSum
    _ = 18 * (C_B1 * (3 * C_E + 8)) * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by dsimp only [B]; ring

private theorem gluedSolution_unique_of_diff {σ M : ℝ} (hM : 1 ≤ M)
    {y₁ y₂ : Prop01O2DataSpace σ M} (_gs₁ : GluedSolution hM y₁) (_gs₂ : GluedSolution hM y₂)
    (u_diff : Cartesian → Cartesian) (A_diff : CylinderHolder σ Tensor)
    (hADiff : ∀ x ∈ graphTube unitCylH, A_diff.toCartesian x = 0)
    (hFderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u_diff (A_diff.toCartesian x) x)
    (hUCont : ContinuousOn u_diff cylinderClosure)
    (hSecAx : sectionAxialMean unitCylH u_diff 0 = 0)
    (hRot : ∀ (φ : ℝ) x, x ∈ cylinderClosure → u_diff (rotateCartesian φ x) = rotateCartesian φ (u_diff x)) :
    ∀ x ∈ cylinderClosure, u_diff x = 0 := by
  have hDer0 : ∀ x ∈ graphTube unitCylH, HasFDerivAt u_diff 0 x := fun x hx => by
    have hD := hFderiv x hx; rwa [hADiff x hx] at hD
  have hAxConst (t : ℝ) : u_diff (axialShift t) = u_diff 0 := by
    have hD : ∀ s : ℝ, HasDerivAt (fun r : ℝ => u_diff (axialShift r)) 0 s := fun s => by
      have hm : axialShift s ∈ graphTube unitCylH := by
        change ‖(WithLp.toLp 2 ![(axialShift s) 0, (axialShift s) 1] : Transverse)‖ < unitCylH s
        have h0 : (WithLp.toLp 2 ![(axialShift s) 0, (axialShift s) 1] : Transverse) = 0 := by
          ext i; fin_cases i <;> simp [axialShift]
        rw [h0, norm_zero, unitCylH]
        exact zero_lt_one
      have hIn : HasDerivAt (fun r : ℝ => axialShift r) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) s := by
        convert hasDerivAt_meridianPoint_axial 0 s using 1
        ext t i; fin_cases i <;> simp [meridianPoint, axialShift]
      exact ((hDer0 _ hm).comp_hasDerivAt s hIn).congr_deriv (by simp)
    have hC := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0
    simpa only [axialShift, zero_smul] using hC
  have hTubeConst : ∀ x ∈ graphTube unitCylH, u_diff x = u_diff 0 := fun x hx => by
    let γ : ℝ → Cartesian := fun t =>
      t • WithLp.toLp 2 ![x 0, x 1, 0] + axialShift (x 2)
    have hγMem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ graphTube unitCylH := by
      change ‖(WithLp.toLp 2 ![(γ t) 0, (γ t) 1] : Transverse)‖ < unitCylH ((γ t) 2)
      have htEq : (WithLp.toLp 2 ![(γ t) 0, (γ t) 1] : Transverse) =
          t • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
        ext i; fin_cases i <;> simp [γ, axialShift]
      rw [htEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, unitCylH]
      have hxTr : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 := hx
      calc
        t * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ :=
          mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < 1 * 1 := by linarith
        _ = 1 := one_mul 1
    have hDeriv0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => u_diff (γ s)) 0 t := fun t ht => by
      have hIn0 := ((hasDerivAt_id' t).smul_const (WithLp.toLp 2 ![x 0, x 1, 0])).add_const
        (axialShift (x 2))
      rw [one_smul] at hIn0
      exact ((hDer0 _ (hγMem t ht)).comp_hasDerivAt t hIn0).congr_deriv (by simp)
    have hEq10 : u_diff (γ 1) = u_diff (γ 0) := by
      have hInt : (∫ _ in (0 : ℝ)..1, (0 : Cartesian)) = u_diff (γ 1) - u_diff (γ 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hDeriv0 t (by rwa [uIcc_of_le zero_le_one] at ht))
          intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hInt
      exact sub_eq_zero.mp hInt.symm
    have hγ1 : γ 1 = x := by ext i; fin_cases i <;> simp [γ, axialShift]
    have hγ0 : γ 0 = axialShift (x 2) := by ext i; fin_cases i <;> simp [γ, axialShift]
    rw [hγ1, hγ0] at hEq10
    exact hEq10.trans (hAxConst (x 2))
  have hClosConst : ∀ x ∈ cylinderClosure, u_diff x = u_diff 0 := by
    have hOnC := eqOn_closure_of_continuousOn
      (show EqOn u_diff (fun _ => u_diff 0) (graphTube unitCylH) from hTubeConst)
      (hUCont.mono (by rw [closure_cylinderTube_eq])) continuousOn_const
    rwa [closure_cylinderTube_eq] at hOnC
  have hc0 : (0 : Cartesian) ∈ cylinderClosure := by
    rw [mem_cylinderClosure_iff]
    have h0 : (WithLp.toLp 2 ![(0 : Cartesian) 0, (0 : Cartesian) 1] : Transverse) = 0 := by
      ext i; fin_cases i <;> rfl
    change ‖(WithLp.toLp 2 ![(0 : Cartesian) 0, (0 : Cartesian) 1] : Transverse)‖ ≤ 1
    rw [h0, norm_zero]
    exact zero_le_one
  have h0_2 : u_diff 0 2 = 0 := by
    have hSec : sectionAxialMean unitCylH u_diff 0 = u_diff 0 2 := by
      have hCon : (fun r => r * u_diff (meridianPoint r 0) 2) =ᵐ[volume.restrict (Ioc 0 1)]
          fun r => r * u_diff 0 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [hClosConst _ (meridianPoint_mem_cylinderClosure hr.1.le hr.2)]
      simp only [sectionAxialMean, radialMean, unitCylH, one_pow, div_one]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hCon,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    linarith [hSec, hSecAx]
  have h0_rot := hRot Real.pi 0 hc0
  have hZeroRot : rotateCartesian Real.pi 0 = 0 := by simp [rotateCartesian]
  rw [hZeroRot] at h0_rot
  have h0_0 : u_diff 0 0 = 0 := by
    have h := congrArg (fun v : Cartesian => v 0) h0_rot
    change u_diff 0 0 = Real.cos Real.pi * u_diff 0 0 - Real.sin Real.pi * u_diff 0 1 at h
    rw [Real.cos_pi, Real.sin_pi] at h; linarith
  have h0_1 : u_diff 0 1 = 0 := by
    have h := congrArg (fun v : Cartesian => v 1) h0_rot
    change u_diff 0 1 = Real.sin Real.pi * u_diff 0 0 + Real.cos Real.pi * u_diff 0 1 at h
    rw [Real.cos_pi, Real.sin_pi] at h; linarith
  have hcZero : u_diff 0 = 0 := by ext i; fin_cases i <;> assumption
  intro x hx
  exact (hClosConst x hx).trans hcZero

private theorem wallCutMeasure_pairing_eq_full {σ M : ℝ} (hM0 : 0 ≤ M)
    (g_r : LineSupportedHolderProfile 0 σ (M + 1)) (g_z : ZeroMeanLineSupportedHolder σ M)
    {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    (∫ q : WallParameter,
      ⟪wallLpData hM0 g_r g_z q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ
      ∂wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))) =
      ∫ z : ℝ, (2 * Real.pi) * ∫ θ : Real.Angle,
        ⟪cylinderWallVector g_r.onReal g_z.val.onReal (wallPoint unitCylH θ z),
          φ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar := by
  let gCart := cylinderWallVector g_r.onReal g_z.val.onReal
  let F : ℝ → ℝ := fun z =>
    (2 * Real.pi) * ∫ θ : Real.Angle,
      ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ ∂angleHaar
  have hF_supp : ∀ z ∉ Icc (-(M + 1)) (M + 1), F z = 0 := fun z hz => by
    have hg0 : ∀ θ : Real.Angle, gCart (wallPoint unitCylH θ z) = 0 := fun θ => by
      dsimp only [gCart]; rw [cylinderWallVector_wallPoint]
      simp [g_r.zero_of_not_mem hz, g_z.val.zero_of_not_mem hz]
    simp only [F, hg0, inner_zero_left, integral_zero, mul_zero]
  let ν := wallCutMeasure unitCylH (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_wallCutMeasure (fun z => (unitCylH_radius z).1)
      (fun z => (unitCylH_radius z).2) unitCylH_slope (M + 1)
  have hAe : (∫ q : WallParameter,
      ⟪wallLpData hM0 g_r g_z q, φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν) =
      ∫ q : WallParameter, ⟪gCart (wallParam unitCylH q.1 q.2),
        φ (wallParam unitCylH q.1 q.2)⟫_ℝ ∂ν :=
    integral_congr_ae ((wallLpData_ae hM0 g_r g_z).mono fun q hq => by dsimp only; rw [hq])
  rw [hAe]
  dsimp only [ν]
  rw [wallCutMeasure_unitCylH]
  let μθ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  let μz := (volume : Measure ℝ).restrict (Icc (-(M + 1)) (M + 1))
  let _ : IsFiniteMeasure μθ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let _ : IsFiniteMeasure μz := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hWpCont : Continuous (fun q : WallParameter => wallParam unitCylH q.1 q.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (Real.continuous_cos.comp continuous_fst)
    · exact continuous_const.mul (Real.continuous_sin.comp continuous_fst)
    · exact continuous_snd
  have hGCont : Continuous (fun q : WallParameter => gCart (wallParam unitCylH q.1 q.2)) := by
    have hwv : Continuous (fun x : Cartesian =>
        WithLp.toLp 2 ![g_r.onReal (x 2) * x 0, g_r.onReal (x 2) * x 1, g_z.val.onReal (x 2)]) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      refine continuous_pi fun i => ?_
      have hcoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      fin_cases i
      · exact (g_r.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 0)
      · exact (g_r.val.contDiff.continuous.comp (hcoord 2)).mul (hcoord 1)
      · exact g_z.val.val.contDiff.continuous.comp (hcoord 2)
    exact hwv.comp hWpCont
  have hC : Continuous (fun q : WallParameter =>
      ⟪gCart (wallParam unitCylH q.1 q.2), φ (wallParam unitCylH q.1 q.2)⟫_ℝ) :=
    hGCont.inner (hφ.1.continuous.comp hWpCont)
  have hK : IsCompact ((Icc 0 (2 * Real.pi)) ×ˢ Icc (-(M + 1)) (M + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hCB⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
  have hMemProd : ∀ᵐ q ∂(μθ.prod μz), q ∈ Ioc 0 (2 * Real.pi) ×ˢ Icc (-(M + 1)) (M + 1) := by
    dsimp only [μθ, μz]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
  have hInt : Integrable (fun q : WallParameter =>
      ⟪gCart (wallParam unitCylH q.1 q.2), φ (wallParam unitCylH q.1 q.2)⟫_ℝ) (μθ.prod μz) :=
    (MemLp.of_bound (μ := μθ.prod μz) hC.aestronglyMeasurable C
      (by filter_upwards [hMemProd] with q hq; exact hCB q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩)).integrable
      one_le_two
  rw [MeasureTheory.integral_prod_symm _ hInt]
  have hSet : (∫ z in Icc (-(M + 1)) (M + 1), ∫ θ in Ioc 0 (2 * Real.pi),
      ⟪gCart (wallParam unitCylH θ z), φ (wallParam unitCylH θ z)⟫_ℝ) =
      ∫ z in Icc (-(M + 1)) (M + 1), F z := by
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    have hPre := AddCircle.integral_preimage (2 * Real.pi) 0
      (fun θ : Real.Angle => ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ)
    rw [zero_add] at hPre
    have hCon : (∫ θ in Ioc 0 (2 * Real.pi),
        ⟪gCart (wallParam unitCylH θ z), φ (wallParam unitCylH θ z)⟫_ℝ) =
        ∫ θ in Ioc 0 (2 * Real.pi),
          ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z),
            φ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hpt : wallPoint unitCylH (θ : Real.Angle) z = wallParam unitCylH θ z := by
        ext i; fin_cases i <;> simp [wallPoint, rotation_apply, meridianPoint, wallParam, unitCylH,
          Real.Angle.cos_coe, Real.Angle.sin_coe]
      rw [hpt]
    calc
      (∫ θ in Ioc 0 (2 * Real.pi), ⟪gCart (wallParam unitCylH θ z), φ (wallParam unitCylH θ z)⟫_ℝ)
          = ∫ θ in Ioc 0 (2 * Real.pi),
              ⟪gCart (wallPoint unitCylH (θ : Real.Angle) z),
                φ (wallPoint unitCylH (θ : Real.Angle) z)⟫_ℝ := hCon
      _ = ∫ θ : AddCircle (2 * Real.pi),
              ⟪gCart (wallPoint unitCylH θ z), φ (wallPoint unitCylH θ z)⟫_ℝ := hPre
      _ = F z := by
        dsimp only [F]
        rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
        rfl
  rw [hSet, setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp]

private theorem meridian_radial_ftc {σ : ℝ} {u : Cartesian → Cartesian} {A : CylinderHolder σ Tensor}
    (huCont : ContinuousOn u cylinderClosure)
    (huFderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A.toCartesian x) x)
    (i : Fin 3) (z : ℝ) :
    u (meridianPoint 1 z) i - u (meridianPoint 0 z) i =
      ∫ r in (0 : ℝ)..1, A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) i := by
  have hACont : ContinuousOn A.toCartesian cylinderClosure := A.continuousOn_toCartesian
  have hF_cont : ContinuousOn (fun r : ℝ => u (meridianPoint r z) i) (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (huCont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)
  have hF'_cont : ContinuousOn
      (fun r : ℝ => A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) i) (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 0 1)).continuous.comp_continuousOn
        (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2))
  have hDer : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => u (meridianPoint t z) i)
        (A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) i) r := fun r hr => by
    have hu := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (meridianPoint r z)
      (huFderiv _ (meridianPoint_mem_cylinderTube hr.1.le hr.2))
    convert hu.comp_hasDerivAt r (hasDerivAt_meridianPoint_radial r z) using 1 <;> rfl
  have h0 : Tendsto (fun t : ℝ => u (meridianPoint t z) i) (𝓝[>] 0) (𝓝 (u (meridianPoint 0 z) i)) :=
    (hF_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have h1 : Tendsto (fun t : ℝ => u (meridianPoint t z) i) (𝓝[<] 1) (𝓝 (u (meridianPoint 1 z) i)) :=
    (hF_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hDer
    (hF'_cont.intervalIntegrable_of_Icc zero_le_one) h0 h1).symm

private theorem norm_cylinderHolder_eval_le {σ : ℝ} (A : CylinderHolder σ Tensor)
    {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (v : Cartesian) (hv : ‖v‖ ≤ 1) (i : Fin 3) :
    |A.toCartesian (meridianPoint r z) v i| ≤ ‖A‖ := by
  have hMem := meridianPoint_mem_cylinderClosure (z := z) hr0 hr1
  have hProj : |A.toCartesian (meridianPoint r z) v i| ≤ ‖A.toCartesian (meridianPoint r z) v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A.toCartesian (meridianPoint r z) v) i
  have hOp : ‖A.toCartesian (meridianPoint r z) v‖ ≤ ‖A.toCartesian (meridianPoint r z)‖ * ‖v‖ :=
    (A.toCartesian (meridianPoint r z)).le_opNorm v
  have hNormA : ‖A.toCartesian (meridianPoint r z)‖ ≤ ‖A‖ := by
    rw [CylinderHolder.toCartesian_apply_mem _ hMem]
    exact A.norm_apply_le ⟨meridianPoint r z, hMem⟩
  calc
    |A.toCartesian (meridianPoint r z) v i|
        ≤ ‖A.toCartesian (meridianPoint r z)‖ * ‖v‖ := hProj.trans hOp
    _ ≤ ‖A‖ * 1 := mul_le_mul hNormA hv (norm_nonneg _) (norm_nonneg _)
    _ = ‖A‖ := mul_one _

private theorem norm_cylinderHolder_sub_eval_le {σ : ℝ} (_hσ₀ : 0 ≤ σ) (A : CylinderHolder σ Tensor)
    {r z₁ z₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (v : Cartesian) (hv : ‖v‖ ≤ 1) (i : Fin 3) :
    |A.toCartesian (meridianPoint r z₁) v i - A.toCartesian (meridianPoint r z₂) v i| ≤
      ‖A‖ * |z₁ - z₂| ^ σ := by
  have hMem1 := meridianPoint_mem_cylinderClosure (z := z₁) hr0 hr1
  have hMem2 := meridianPoint_mem_cylinderClosure (z := z₂) hr0 hr1
  have hProj : |A.toCartesian (meridianPoint r z₁) v i - A.toCartesian (meridianPoint r z₂) v i| ≤
      ‖(A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)) v‖ := by
    simpa only [Real.norm_eq_abs, sub_apply, PiLp.sub_apply] using
      PiLp.norm_apply_le ((A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)) v) i
  have hOp : ‖(A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)) v‖ ≤
      ‖A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ v
  have hDist : dist (meridianPoint r z₁) (meridianPoint r z₂) = |z₁ - z₂| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [meridianPoint, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hInc : ‖A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)‖ ≤
      ‖A‖ * |z₁ - z₂| ^ σ := by
    rw [CylinderHolder.toCartesian_apply_mem _ hMem1, CylinderHolder.toCartesian_apply_mem _ hMem2,
      ← hDist]
    exact A.norm_sub_le_holder ⟨meridianPoint r z₁, hMem1⟩ ⟨meridianPoint r z₂, hMem2⟩
  calc
    |A.toCartesian (meridianPoint r z₁) v i - A.toCartesian (meridianPoint r z₂) v i|
        ≤ ‖A.toCartesian (meridianPoint r z₁) - A.toCartesian (meridianPoint r z₂)‖ * ‖v‖ :=
          hProj.trans hOp
    _ ≤ (‖A‖ * |z₁ - z₂| ^ σ) * 1 :=
          mul_le_mul hInc hv (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    _ = ‖A‖ * |z₁ - z₂| ^ σ := mul_one _

private theorem norm_single_le_one (j : Fin 3) : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

private noncomputable def wallTraceProfile {σ : ℝ} (hσ₀ : 0 ≤ σ)
    {u : Cartesian → Cartesian} {A : CylinderHolder σ Tensor}
    (huCont : ContinuousOn u cylinderClosure)
    (huFderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A.toCartesian x) x)
    (huRot : ∀ (φ : ℝ) x, x ∈ cylinderClosure → u (rotateCartesian φ x) = rotateCartesian φ (u x)) :
    { f : LineHolderProfile 1 σ //
      (∀ z, f.onReal z = u (meridianPoint 1 z) 0) ∧ ‖f‖ ≤ 3 * ‖A‖ } := by
  let v : ℝ → ℝ := fun z => u (meridianPoint 1 z) 0
  let dv : ℝ → ℝ := fun z => A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 0
  have hACont : ContinuousOn A.toCartesian cylinderClosure := A.continuousOn_toCartesian
  have hDeriv : ∀ z : ℝ, HasDerivAt v (dv z) z := fun z =>
    meridian_trace_hasDerivAt huCont hACont huFderiv 0 z
  have hContDv : Continuous dv := by
    have hMap : Continuous (fun z : ℝ => meridianPoint 1 z) :=
      continuous_meridianPoint.comp (continuous_const.prodMk continuous_id)
    have hAC : Continuous (fun z : ℝ => A.toCartesian (meridianPoint 1 z)) :=
      hACont.comp_continuous hMap fun z => meridianPoint_mem_cylinderClosure zero_le_one le_rfl
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp hAC)
  have hvCD : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.mpr ⟨fun z => (hDeriv z).differentiableAt,
      by simpa only [show deriv v = dv from funext fun z => (hDeriv z).deriv] using hContDv⟩
  have hAxisZero (z : ℝ) : u (meridianPoint 0 z) 0 = 0 := by
    have hR := huRot Real.pi (meridianPoint 0 z) (meridianPoint_mem_cylinderClosure le_rfl zero_le_one)
    have hId : rotateCartesian Real.pi (meridianPoint 0 z) = meridianPoint 0 z := by
      ext i; fin_cases i <;> simp [rotateCartesian, meridianPoint]
    rw [hId] at hR
    have h0 := congrArg (fun w : Cartesian => w 0) hR
    change u (meridianPoint 0 z) 0 =
      Real.cos Real.pi * u (meridianPoint 0 z) 0 - Real.sin Real.pi * u (meridianPoint 0 z) 1 at h0
    rw [Real.cos_pi, Real.sin_pi] at h0
    linarith
  have hvFormula (z : ℝ) :
      v z = ∫ r in (0 : ℝ)..1, A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 0 := by
    have hftc := meridian_radial_ftc huCont huFderiv 0 z
    rwa [hAxisZero z, sub_zero] at hftc
  let B : ℕ → ℝ := fun _ => ‖A‖
  have hB : ∀ j ≤ 1, ∀ z : ℝ, |iteratedDeriv j v z| ≤ B j := fun j hj z => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero, hvFormula z]
      have hInt : IntervalIntegrable (fun r => A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 0)
          volume 0 1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 0 1)).continuous.comp_continuousOn
            (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
              fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2))).intervalIntegrable_of_Icc zero_le_one
      have hNorm : ‖∫ r in (0 : ℝ)..1, A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 0‖ ≤
          ‖A‖ * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
          rw [uIoc_of_le zero_le_one] at hr
          exact norm_cylinderHolder_eval_le A hr.1.le hr.2 (EuclideanSpace.single 0 1)
            (norm_single_le_one 0) 0)
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hNorm
    · rw [iteratedDeriv_one, (hDeriv z).deriv]
      exact norm_cylinderHolder_eval_le A zero_le_one le_rfl (EuclideanSpace.single 2 1)
        (norm_single_le_one 2) 0
  have hInc : ∀ z₁ z₂ : ℝ, |iteratedDeriv 1 v z₁ - iteratedDeriv 1 v z₂| ≤ ‖A‖ * |z₁ - z₂| ^ σ :=
    fun z₁ z₂ => by
      rw [iteratedDeriv_one, (hDeriv z₁).deriv, (hDeriv z₂).deriv]
      exact norm_cylinderHolder_sub_eval_le hσ₀ A zero_le_one le_rfl (EuclideanSpace.single 2 1)
        (norm_single_le_one 2) 0
  refine ⟨LineHolderProfile.ofBounds hvCD (norm_nonneg A) hB hInc, fun z => ?_, ?_⟩
  · exact congrFun (LineHolderProfile.ofBounds_onReal hvCD (norm_nonneg A) hB hInc) z
  · refine (LineHolderProfile.norm_ofBounds_le hvCD (norm_nonneg A) hB hInc).trans_eq ?_
    simp [B]; ring

private noncomputable def axialWallDefectProfile {σ : ℝ} (hσ₀ : 0 ≤ σ)
    {u : Cartesian → Cartesian} {A : CylinderHolder σ Tensor}
    (huCont : ContinuousOn u cylinderClosure)
    (huFderiv : ∀ x ∈ graphTube unitCylH, HasFDerivAt u (A.toCartesian x) x) :
    { f : LineHolderProfile 1 σ //
      (∀ z, f.onReal z = u (meridianPoint 1 z) 2 - sectionAxialMean unitCylH u z) ∧ ‖f‖ ≤ 5 * ‖A‖ } := by
  let v : ℝ → ℝ := fun z => u (meridianPoint 1 z) 2 - sectionAxialMean unitCylH u z
  let dv : ℝ → ℝ := fun z =>
    A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2 -
      2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2
  have hACont : ContinuousOn A.toCartesian cylinderClosure := A.continuousOn_toCartesian
  have hDeriv1 (z : ℝ) : HasDerivAt (fun t => u (meridianPoint 1 t) 2)
      (A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2) z :=
    meridian_trace_hasDerivAt huCont hACont huFderiv 2 z
  have hDeriv2 (z : ℝ) : HasDerivAt (sectionAxialMean unitCylH u)
      (2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) z :=
    sectionAxialMean_hasDerivAt huCont hACont huFderiv z
  have hDeriv : ∀ z : ℝ, HasDerivAt v (dv z) z := fun z => (hDeriv1 z).sub (hDeriv2 z)
  have hContDv : Continuous dv := by
    have hMap : Continuous (fun z : ℝ => meridianPoint 1 z) :=
      continuous_meridianPoint.comp (continuous_const.prodMk continuous_id)
    have hC1 : Continuous (fun z : ℝ => A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp
          (hACont.comp_continuous hMap fun z => meridianPoint_mem_cylinderClosure zero_le_one le_rfl))
    have hC2 : Continuous (fun z : ℝ =>
        2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      refine continuous_const.continuousAt.mul ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => ‖A‖) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun z => ?_
        have hCr : ContinuousOn (fun r => r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2)
            (Icc 0 1) :=
          continuous_id.continuousOn.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
              ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn
                (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
                  fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)))
        rw [uIoc_of_le zero_le_one]
        exact ((hCr.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc :
          AEStronglyMeasurable _ (volume.restrict (Ioc (0 : ℝ) 1)))
      · refine Eventually.of_forall fun z => Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        calc
          r * |A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2|
              ≤ 1 * ‖A‖ := mul_le_mul hr.2
                (norm_cylinderHolder_eval_le A hr.1.le hr.2 (EuclideanSpace.single 2 1)
                  (norm_single_le_one 2) 2) (abs_nonneg _) zero_le_one
          _ = ‖A‖ := one_mul _
      · refine Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        have hCz : Continuous (fun z => r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) :=
          continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp
              (hACont.comp_continuous (continuous_meridianPoint.comp (continuous_const.prodMk continuous_id))
                fun _ => meridianPoint_mem_cylinderClosure hr.1.le hr.2)))
        exact hCz.continuousAt
    exact hC1.sub hC2
  have hvCD : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.mpr ⟨fun z => (hDeriv z).differentiableAt,
      by simpa only [show deriv v = dv from funext fun z => (hDeriv z).deriv] using hContDv⟩
  have hvFormula (z : ℝ) :
      v z = ∫ r in (0 : ℝ)..1, (r / 1) ^ 2 * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 2 := by
    have hf : ContinuousOn (fun r => u (meridianPoint r z) 2) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
        (huCont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)
    have hdf : ContinuousOn (fun r => A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 2) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 0 1)).continuous.comp_continuousOn
          (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2))
    have hDerR : ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t => u (meridianPoint t z) 2)
          (A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 2) r := fun r hr => by
      have hu := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (meridianPoint r z)
        (huFderiv _ (meridianPoint_mem_cylinderTube hr.1.le hr.2))
      convert hu.comp_hasDerivAt r (hasDerivAt_meridianPoint_radial r z) using 1 <;> rfl
    have hW := Prop01RadialTrace.wall_sub_radialMean zero_lt_one hf hdf hDerR
    simpa only [v, sectionAxialMean, unitCylH] using hW
  let B : ℕ → ℝ := fun j => if j = 0 then ‖A‖ else 2 * ‖A‖
  have hB : ∀ j ≤ 1, ∀ z : ℝ, |iteratedDeriv j v z| ≤ B j := fun j hj z => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero, hvFormula z]
      have hNorm : ‖∫ r in (0 : ℝ)..1,
          (r / 1) ^ 2 * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 2‖ ≤
          ‖A‖ * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
          rw [uIoc_of_le zero_le_one] at hr
          rw [Real.norm_eq_abs, abs_mul, div_one, abs_pow, abs_of_pos hr.1]
          have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
          calc
            r ^ 2 * |A.toCartesian (meridianPoint r z) (EuclideanSpace.single 0 1) 2|
                ≤ 1 * ‖A‖ := mul_le_mul hr2
                  (norm_cylinderHolder_eval_le A hr.1.le hr.2 (EuclideanSpace.single 0 1)
                    (norm_single_le_one 0) 2) (abs_nonneg _) zero_le_one
            _ = ‖A‖ := one_mul _)
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, B, ↓reduceIte] using hNorm
    · rw [iteratedDeriv_one, (hDeriv z).deriv]
      have h1 : |A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2| ≤ ‖A‖ :=
        norm_cylinderHolder_eval_le A zero_le_one le_rfl (EuclideanSpace.single 2 1)
          (norm_single_le_one 2) 2
      have h2 : |∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2| ≤
          (1 / 2 : ℝ) * ‖A‖ := by
        have hBound : ∀ r ∈ Ioc (0 : ℝ) 1,
            ‖r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2‖ ≤ r * ‖A‖ := fun r hr => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
          exact mul_le_mul_of_nonneg_left
            (norm_cylinderHolder_eval_le A hr.1.le hr.2 (EuclideanSpace.single 2 1)
              (norm_single_le_one 2) 2) hr.1.le
        have hI1 : IntervalIntegrable
            (fun r => r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) volume 0 1 :=
          (continuous_id.continuousOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn
              (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
                fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)))).intervalIntegrable_of_Icc
            zero_le_one
        have hI2 : IntervalIntegrable (fun r : ℝ => r * ‖A‖) volume 0 1 :=
          (continuous_id.mul continuous_const).intervalIntegrable 0 1
        have hMono := intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans
          (intervalIntegral.integral_mono_on zero_le_one hI1.norm hI2 fun r hr => by
            rcases eq_or_lt_of_le hr.1 with rfl | hpos
            · simp
            · exact hBound r ⟨hpos, hr.2⟩)
        rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero] at hMono
        simpa only [Real.norm_eq_abs] using hMono.trans_eq (by ring)
      change |A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2 -
          2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2| ≤
        B 1
      dsimp only [B]; simp only [Nat.one_ne_zero, ↓reduceIte]
      calc
        |A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2 -
            2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2|
            ≤ |A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2| +
                |2 * ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2| :=
              abs_sub _ _
        _ = |A.toCartesian (meridianPoint 1 z) (EuclideanSpace.single 2 1) 2| +
              2 * |∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ‖A‖ + 2 * ((1 / 2 : ℝ) * ‖A‖) := by linarith
        _ = 2 * ‖A‖ := by ring
  have hInc : ∀ z₁ z₂ : ℝ, |iteratedDeriv 1 v z₁ - iteratedDeriv 1 v z₂| ≤ (2 * ‖A‖) * |z₁ - z₂| ^ σ :=
    fun z₁ z₂ => by
      rw [iteratedDeriv_one, (hDeriv z₁).deriv, (hDeriv z₂).deriv]
      have h1 : |A.toCartesian (meridianPoint 1 z₁) (EuclideanSpace.single 2 1) 2 -
          A.toCartesian (meridianPoint 1 z₂) (EuclideanSpace.single 2 1) 2| ≤ ‖A‖ * |z₁ - z₂| ^ σ :=
        norm_cylinderHolder_sub_eval_le hσ₀ A zero_le_one le_rfl (EuclideanSpace.single 2 1)
          (norm_single_le_one 2) 2
      have h2 : |∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2 -
          r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2| ≤
          (1 / 2 : ℝ) * (‖A‖ * |z₁ - z₂| ^ σ) := by
        have hI1 (z : ℝ) : IntervalIntegrable
            (fun r => r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) volume 0 1 :=
          (continuous_id.continuousOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn
              (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
                fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)))).intervalIntegrable_of_Icc
            zero_le_one
        have hSubI := hI1 z₁ |>.sub (hI1 z₂)
        have hI2 : IntervalIntegrable (fun r : ℝ => r * (‖A‖ * |z₁ - z₂| ^ σ)) volume 0 1 :=
          (continuous_id.mul continuous_const).intervalIntegrable 0 1
        have hMono := intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans
          (intervalIntegral.integral_mono_on zero_le_one hSubI.norm hI2 fun r hr => by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hr.1]
            exact mul_le_mul_of_nonneg_left
              (norm_cylinderHolder_sub_eval_le hσ₀ A hr.1 hr.2 (EuclideanSpace.single 2 1)
                (norm_single_le_one 2) 2) hr.1)
        rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero] at hMono
        simpa only [Real.norm_eq_abs] using hMono.trans_eq (by ring)
      have hIntSub : (∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2) -
          (∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2) =
          ∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2 -
            r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2 := by
        have hI1 (z : ℝ) : IntervalIntegrable
            (fun r => r * A.toCartesian (meridianPoint r z) (EuclideanSpace.single 2 1) 2) volume 0 1 :=
          (continuous_id.continuousOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn
              (hACont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
                fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2)))).intervalIntegrable_of_Icc
            zero_le_one
        exact (intervalIntegral.integral_sub (hI1 z₁) (hI1 z₂)).symm
      calc
        |dv z₁ - dv z₂|
            = |(A.toCartesian (meridianPoint 1 z₁) (EuclideanSpace.single 2 1) 2 -
                  A.toCartesian (meridianPoint 1 z₂) (EuclideanSpace.single 2 1) 2) -
                2 * ((∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2) -
                  (∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2))| := by
              dsimp only [dv]; ring_nf
        _ ≤ |A.toCartesian (meridianPoint 1 z₁) (EuclideanSpace.single 2 1) 2 -
                A.toCartesian (meridianPoint 1 z₂) (EuclideanSpace.single 2 1) 2| +
              2 * |(∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2) -
                (∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2)| := by
            have := abs_sub (A.toCartesian (meridianPoint 1 z₁) (EuclideanSpace.single 2 1) 2 -
                A.toCartesian (meridianPoint 1 z₂) (EuclideanSpace.single 2 1) 2)
              (2 * ((∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₁) (EuclideanSpace.single 2 1) 2) -
                (∫ r in (0 : ℝ)..1, r * A.toCartesian (meridianPoint r z₂) (EuclideanSpace.single 2 1) 2)))
            rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        _ ≤ ‖A‖ * |z₁ - z₂| ^ σ + 2 * ((1 / 2 : ℝ) * (‖A‖ * |z₁ - z₂| ^ σ)) := by
            rw [hIntSub]; linarith
        _ = (2 * ‖A‖) * |z₁ - z₂| ^ σ := by ring
  refine ⟨LineHolderProfile.ofBounds hvCD (by positivity) hB hInc, fun z => ?_, ?_⟩
  · exact congrFun (LineHolderProfile.ofBounds_onReal hvCD (by positivity) hB hInc) z
  · refine (LineHolderProfile.norm_ofBounds_le hvCD (by positivity) hB hInc).trans_eq ?_
    simp [B, Finset.sum_range_succ]; ring

private theorem lineHolder_eq_of_onReal {k : ℕ} {α : ℝ} {f g : LineHolderProfile k α}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  ext θ
  induction θ using QuotientAddGroup.induction_on with
  | H x => exact congrFun h x

private theorem colNorm_eq_eLpNorm {Ω : Set Cartesian} (T : Lp Tensor 2 (volume.restrict Ω))
    (A : Cartesian → Tensor) (hAE : A =ᵐ[volume.restrict Ω] T) :
    (eLpNorm (fun x => columns (A x)) 2 (volume.restrict Ω)).toReal =
      ‖columns.compLpL 2 (volume.restrict Ω) T‖ := by
  have hColEq : eLpNorm (fun x => columns (A x)) 2 (volume.restrict Ω) =
      eLpNorm (fun x => columns (T x)) 2 (volume.restrict Ω) :=
    eLpNorm_congr_ae (hAE.mono fun x hx => congrArg columns hx)
  rw [hColEq, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (columns.coeFn_compLpL T)).symm

private theorem scalarNorm_eq_eLpNorm {Ω : Set Cartesian} (p : Lp ℝ 2 (volume.restrict Ω))
    (q : Cartesian → ℝ) (hAE : q =ᵐ[volume.restrict Ω] p) :
    (eLpNorm q 2 (volume.restrict Ω)).toReal = ‖p‖ := by
  rw [eLpNorm_congr_ae hAE, Lp.norm_def]

private theorem continuous_divergenceOf : Continuous (divergenceOf : Tensor → ℝ) := by
  unfold divergenceOf
  exact continuous_finsetSum _ fun j _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)).continuous

private theorem linOp_mkContinuous_norm_le {σ M : ℝ} {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Prop01O2DataSpace σ M →ₗ[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ‖f y‖ ≤ C * ‖y‖) : ‖f.mkContinuous C h‖ ≤ C :=
  csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hC, fun y => h y⟩

private theorem glued_grad_add {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (y₁ y₂ : Prop01O2DataSpace σ M) : (gs (y₁ + y₂)).A = (gs y₁).A + (gs y₂).A := by
  have hUniq := cylinderWeakSolution_unique hM (gs (y₁ + y₂)).s
    (cylinderWeakSolution_add hM (gs y₁).s (gs y₂).s)
  have hAE : (gs (y₁ + y₂)).A.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)]
      ((gs y₁).A + (gs y₂).A).toCartesian := by
    have h1 := (gs (y₁ + y₂)).A_ae
    have h2 := (gs y₁).A_ae
    have h3 := (gs y₂).A_ae
    have hAddLp := Lp.coeFn_add (gs y₁).s.u.gradient (gs y₂).s.u.gradient
    have hUg : (gs (y₁ + y₂)).s.u.gradient = (gs y₁).s.u.gradient + (gs y₂).s.u.gradient := hUniq.1
    rw [← hUg] at hAddLp
    filter_upwards [h1, h2, h3, hAddLp] with x hx1 hx2 hx3 hxAdd
    have heq : ((gs y₁).A + (gs y₂).A).toCartesian x = (gs y₁).A.toCartesian x + (gs y₂).A.toCartesian x := by
      by_cases hxC : x ∈ cylinderClosure
      · rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC,
          CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
      · rw [CylinderHolder.toCartesian_apply_notMem _ hxC, CylinderHolder.toCartesian_apply_notMem _ hxC,
          CylinderHolder.toCartesian_apply_notMem _ hxC, add_zero]
    rw [heq, hx1, hxAdd, Pi.add_apply, hx2, hx3]
  have hOnClos := eqOn_cylinderClosure_of_ae_eq_tube (gs (y₁ + y₂)).A.continuousOn_toCartesian
    ((gs y₁).A + (gs y₂).A).continuousOn_toCartesian hAE
  refine CylinderHolder.ext fun x => ?_
  have hAt := hOnClos x.2
  rw [CylinderHolder.toCartesian_apply_mem _ x.2, CylinderHolder.toCartesian_apply_mem _ x.2] at hAt
  exact hAt

private theorem glued_grad_smul {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (a : ℝ) (y : Prop01O2DataSpace σ M) : (gs (a • y)).A = a • (gs y).A := by
  have hUniq := cylinderWeakSolution_unique hM (gs (a • y)).s
    (cylinderWeakSolution_smul hM a (gs y).s)
  have hAE : (gs (a • y)).A.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)]
      (a • (gs y).A).toCartesian := by
    have h1 := (gs (a • y)).A_ae
    have h2 := (gs y).A_ae
    have hSmLp := Lp.coeFn_smul a (gs y).s.u.gradient
    have hUg : (gs (a • y)).s.u.gradient = a • (gs y).s.u.gradient := hUniq.1
    rw [← hUg] at hSmLp
    filter_upwards [h1, h2, hSmLp] with x hx1 hx2 hxSm
    have heq : (a • (gs y).A).toCartesian x = a • (gs y).A.toCartesian x := by
      by_cases hxC : x ∈ cylinderClosure
      · rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
      · rw [CylinderHolder.toCartesian_apply_notMem _ hxC, CylinderHolder.toCartesian_apply_notMem _ hxC]
        ext v; simp
    rw [heq, hx1, hxSm, Pi.smul_apply, hx2]
  have hOnClos := eqOn_cylinderClosure_of_ae_eq_tube (gs (a • y)).A.continuousOn_toCartesian
    (a • (gs y).A).continuousOn_toCartesian hAE
  refine CylinderHolder.ext fun x => ?_
  have hAt := hOnClos x.2
  rw [CylinderHolder.toCartesian_apply_mem _ x.2, CylinderHolder.toCartesian_apply_mem _ x.2] at hAt
  exact hAt

private theorem glued_press_add {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (y₁ y₂ : Prop01O2DataSpace σ M) : (gs (y₁ + y₂)).p = (gs y₁).p + (gs y₂).p := by
  have hUniq := cylinderWeakSolution_unique hM (gs (y₁ + y₂)).s
    (cylinderWeakSolution_add hM (gs y₁).s (gs y₂).s)
  have hAE : (gs (y₁ + y₂)).p.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)]
      ((gs y₁).p + (gs y₂).p).toCartesian := by
    have h1 := (gs (y₁ + y₂)).p_ae
    have h2 := (gs y₁).p_ae
    have h3 := (gs y₂).p_ae
    have hAddLp := Lp.coeFn_add ((gs y₁).s.p : ScalarLp (graphTube unitCylH))
      ((gs y₂).s.p : ScalarLp (graphTube unitCylH))
    have hpSum : ((gs (y₁ + y₂)).s.p : ScalarLp (graphTube unitCylH)) =
        ((gs y₁).s.p : ScalarLp (graphTube unitCylH)) + ((gs y₂).s.p : ScalarLp (graphTube unitCylH)) :=
      congrArg Subtype.val hUniq.2
    rw [← hpSum] at hAddLp
    filter_upwards [h1, h2, h3, hAddLp] with x hx1 hx2 hx3 hxAdd
    have heq : ((gs y₁).p + (gs y₂).p).toCartesian x = (gs y₁).p.toCartesian x + (gs y₂).p.toCartesian x := by
      by_cases hxC : x ∈ cylinderClosure
      · rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC,
          CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
      · rw [CylinderHolder.toCartesian_apply_notMem _ hxC, CylinderHolder.toCartesian_apply_notMem _ hxC,
          CylinderHolder.toCartesian_apply_notMem _ hxC, add_zero]
    rw [heq, hx1, hxAdd, Pi.add_apply, hx2, hx3]
  have hOnClos := eqOn_cylinderClosure_of_ae_eq_tube (gs (y₁ + y₂)).p.continuousOn_toCartesian
    ((gs y₁).p + (gs y₂).p).continuousOn_toCartesian hAE
  refine CylinderHolder.ext fun x => ?_
  have hAt := hOnClos x.2
  rw [CylinderHolder.toCartesian_apply_mem _ x.2, CylinderHolder.toCartesian_apply_mem _ x.2] at hAt
  exact hAt

private theorem glued_press_smul {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (a : ℝ) (y : Prop01O2DataSpace σ M) : (gs (a • y)).p = a • (gs y).p := by
  have hUniq := cylinderWeakSolution_unique hM (gs (a • y)).s
    (cylinderWeakSolution_smul hM a (gs y).s)
  have hAE : (gs (a • y)).p.toCartesian =ᵐ[volume.restrict (graphTube unitCylH)]
      (a • (gs y).p).toCartesian := by
    have h1 := (gs (a • y)).p_ae
    have h2 := (gs y).p_ae
    have hSmLp := Lp.coeFn_smul a ((gs y).s.p : ScalarLp (graphTube unitCylH))
    have hpSm : ((gs (a • y)).s.p : ScalarLp (graphTube unitCylH)) =
        a • ((gs y).s.p : ScalarLp (graphTube unitCylH)) :=
      congrArg Subtype.val hUniq.2
    rw [← hpSm] at hSmLp
    filter_upwards [h1, h2, hSmLp] with x hx1 hx2 hxSm
    have heq : (a • (gs y).p).toCartesian x = a • (gs y).p.toCartesian x := by
      by_cases hxC : x ∈ cylinderClosure
      · rw [CylinderHolder.toCartesian_apply_mem _ hxC, CylinderHolder.toCartesian_apply_mem _ hxC]; rfl
      · rw [CylinderHolder.toCartesian_apply_notMem _ hxC, CylinderHolder.toCartesian_apply_notMem _ hxC]
        simp
    rw [heq, hx1, hxSm, Pi.smul_apply, hx2]
  have hOnClos := eqOn_cylinderClosure_of_ae_eq_tube (gs (a • y)).p.continuousOn_toCartesian
    (a • (gs y).p).continuousOn_toCartesian hAE
  refine CylinderHolder.ext fun x => ?_
  have hAt := hOnClos x.2
  rw [CylinderHolder.toCartesian_apply_mem _ x.2, CylinderHolder.toCartesian_apply_mem _ x.2] at hAt
  exact hAt

private theorem glued_vel_add {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (y₁ y₂ : Prop01O2DataSpace σ M) :
    ∀ x ∈ cylinderClosure, (gs (y₁ + y₂)).u x = (gs y₁).u x + (gs y₂).u x := by
  let u_diff : Cartesian → Cartesian := fun x => (gs (y₁ + y₂)).u x - ((gs y₁).u x + (gs y₂).u x)
  have hZero := gluedSolution_unique_of_diff hM (gs (y₁ + y₂)) (gs y₁) u_diff
    (0 : CylinderHolder σ Tensor)
    (fun x hx => by
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      rfl)
    (fun x hx => by
      have hF := ((gs (y₁ + y₂)).u_fderiv x hx).sub
        (((gs y₁).u_fderiv x hx).add ((gs y₂).u_fderiv x hx))
      have hA0 : (gs (y₁ + y₂)).A.toCartesian x - ((gs y₁).A.toCartesian x + (gs y₂).A.toCartesian x) = 0 := by
        rw [glued_grad_add hM gs y₁ y₂]
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx),
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx),
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
        simp
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      change HasFDerivAt u_diff 0 x
      rwa [hA0] at hF)
    ((gs (y₁ + y₂)).u_cont.sub ((gs y₁).u_cont.add (gs y₂).u_cont))
    (by
      have hInt (y : Prop01O2DataSpace σ M) :
          IntervalIntegrable (fun r => r * (gs y).u (meridianPoint r 0) 2) volume 0 1 := by
        have hC0 : ContinuousOn (fun r => (gs y).u (meridianPoint r 0)) (Icc 0 1) :=
          (gs y).u_cont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
        exact (continuous_id.continuousOn.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hC0)).intervalIntegrable_of_Icc
          zero_le_one
      let uSum : Cartesian → Cartesian := fun x => (gs y₁).u x + (gs y₂).u x
      have hAddInt : IntervalIntegrable (fun r => r * uSum (meridianPoint r 0) 2) volume 0 1 := by
        simpa only [uSum, PiLp.add_apply, mul_add] using (hInt y₁).add (hInt y₂)
      have hS1 := Lemma06Kinematics.sectionAxialMean_sub (b := unitCylH) (z := 0)
        (by simpa only [unitCylH] using hInt (y₁ + y₂))
        (by simpa only [unitCylH] using hAddInt)
      have hS2 : sectionAxialMean unitCylH uSum 0 =
          sectionAxialMean unitCylH (gs y₁).u 0 + sectionAxialMean unitCylH (gs y₂).u 0 := by
        simp only [sectionAxialMean, radialMean, unitCylH, one_pow, div_one]
        rw [← mul_add, ← intervalIntegral.integral_add (hInt y₁) (hInt y₂)]
        congr 1
        refine intervalIntegral.integral_congr fun r _ => by simp [uSum, PiLp.add_apply]; ring
      change sectionAxialMean unitCylH (fun x => (gs (y₁ + y₂)).u x - uSum x) 0 = 0
      rw [hS1, hS2, (gs (y₁ + y₂)).u_sectionAxialMean_zero, (gs y₁).u_sectionAxialMean_zero,
        (gs y₂).u_sectionAxialMean_zero]
      ring)
    (fun φ x hx => by
      dsimp only [u_diff]
      rw [(gs (y₁ + y₂)).u_rotation φ x hx, (gs y₁).u_rotation φ x hx, (gs y₂).u_rotation φ x hx]
      simp only [← rotation_real, map_sub, map_add])
  intro x hx
  exact sub_eq_zero.mp (hZero x hx)

private theorem glued_vel_smul {σ M : ℝ} (hM : 1 ≤ M)
    (gs : (y : Prop01O2DataSpace σ M) → GluedSolution hM y)
    (a : ℝ) (y : Prop01O2DataSpace σ M) :
    ∀ x ∈ cylinderClosure, (gs (a • y)).u x = a • (gs y).u x := by
  let u_diff : Cartesian → Cartesian := fun x => (gs (a • y)).u x - a • (gs y).u x
  have hZero := gluedSolution_unique_of_diff hM (gs (a • y)) (gs y) u_diff
    (0 : CylinderHolder σ Tensor)
    (fun x hx => by
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      rfl)
    (fun x hx => by
      have hF := ((gs (a • y)).u_fderiv x hx).sub (((gs y).u_fderiv x hx).const_smul a)
      have hA0 : (gs (a • y)).A.toCartesian x - a • (gs y).A.toCartesian x = 0 := by
        rw [glued_grad_smul hM gs a y]
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx),
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
        simp
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      change HasFDerivAt u_diff 0 x
      rwa [hA0] at hF)
    ((gs (a • y)).u_cont.sub ((gs y).u_cont.const_smul a))
    (by
      have hInt (y' : Prop01O2DataSpace σ M) :
          IntervalIntegrable (fun r => r * (gs y').u (meridianPoint r 0) 2) volume 0 1 := by
        have hC0 : ContinuousOn (fun r => (gs y').u (meridianPoint r 0)) (Icc 0 1) :=
          (gs y').u_cont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
        exact (continuous_id.continuousOn.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hC0)).intervalIntegrable_of_Icc
          zero_le_one
      let uSm : Cartesian → Cartesian := fun x => a • (gs y).u x
      have hSmInt : IntervalIntegrable (fun r => r * uSm (meridianPoint r 0) 2) volume 0 1 := by
        simpa only [uSm, PiLp.smul_apply, smul_eq_mul, mul_left_comm] using (hInt y).const_mul a
      have hS1 := Lemma06Kinematics.sectionAxialMean_sub (b := unitCylH) (z := 0)
        (by simpa only [unitCylH] using hInt (a • y))
        (by simpa only [unitCylH] using hSmInt)
      have hS2 : sectionAxialMean unitCylH uSm 0 =
          a * sectionAxialMean unitCylH (gs y).u 0 := by
        simp only [sectionAxialMean, radialMean, unitCylH, one_pow, div_one]
        have heq : (fun r => r * uSm (meridianPoint r 0) 2) =
            fun r => a * (r * (gs y).u (meridianPoint r 0) 2) := by
          ext r; simp [uSm, PiLp.smul_apply, smul_eq_mul]; ring
        rw [intervalIntegral.integral_congr (fun r _ => congrFun heq r),
          intervalIntegral.integral_const_mul]
        ring
      change sectionAxialMean unitCylH (fun x => (gs (a • y)).u x - uSm x) 0 = 0
      rw [hS1, hS2, (gs (a • y)).u_sectionAxialMean_zero, (gs y).u_sectionAxialMean_zero]
      ring)
    (fun φ x hx => by
      dsimp only [u_diff]
      rw [(gs (a • y)).u_rotation φ x hx, (gs y).u_rotation φ x hx]
      simp only [← rotation_real, map_sub, map_smul])
  intro x hx
  exact sub_eq_zero.mp (hZero x hx)

/-- Existence of the uniform linear cylinder inverse package `(linGrad, linPress, linWallTrace, linAxialWallDefect)`
from Lemma B.1, with operator norm bounded by `C * (1 + M)^(3/2)` where `C` depends only on `σ`. -/
theorem exists_linearCylinderInverse (hB1 : AppB.Lemma01Statement.statement)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ}, 1 ≤ M → ∃ L : LinearCylinderInverse σ M, L.C = C := by
  obtain ⟨C_B1, hB1_nonneg, hB1_spec⟩ := hB1 1 σ 1 le_rfl hσ₀ hσ₁
  obtain ⟨C_E, hE_nonneg, hE_spec⟩ := exists_cylinderWeakSolution_constant
  let C_op : ℝ := 18 * (C_B1 * (3 * C_E + 8))
  let C : ℝ := max (10 * C_op) C_E
  have hC_op : 0 ≤ C_op := by positivity
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro M hM
  have hM0 : 0 ≤ M := by linarith
  have hGlued := fun y : Prop01O2DataSpace σ M =>
    exists_gluedSolution hσ₀ hσ₁ hB1_nonneg hE_nonneg hB1_spec hE_spec hM y
  choose gs hgsBd hgsL2 using hGlued
  have hGrad_add := glued_grad_add hM gs
  have hGrad_smul := glued_grad_smul hM gs
  have hPress_add := glued_press_add hM gs
  have hPress_smul := glued_press_smul hM gs
  have hVel_add := glued_vel_add hM gs
  have hVel_smul := glued_vel_smul hM gs
  let wt := fun y : Prop01O2DataSpace σ M =>
    wallTraceProfile hσ₀.le (gs y).u_cont (gs y).u_fderiv (gs y).u_rotation
  let awd := fun y : Prop01O2DataSpace σ M =>
    axialWallDefectProfile hσ₀.le (gs y).u_cont (gs y).u_fderiv
  have h1M_nonneg : 0 ≤ (1 + M) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  let linGradCLM : Prop01O2DataSpace σ M →L[ℝ] CylinderHolder σ Tensor :=
    LinearMap.mkContinuous
      { toFun := fun y => (gs y).A
        map_add' := hGrad_add
        map_smul' := hGrad_smul }
      (C_op * (1 + M) ^ (3 / 2 : ℝ))
      (fun y => by
        have h2 := hgsBd y
        change ‖(gs y).A‖ + ‖(gs y).p‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ at h2
        change ‖(gs y).A‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
        linarith [norm_nonneg (gs y).p])
  let linPressCLM : Prop01O2DataSpace σ M →L[ℝ] CylinderHolder σ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y => (gs y).p
        map_add' := hPress_add
        map_smul' := hPress_smul }
      (C_op * (1 + M) ^ (3 / 2 : ℝ))
      (fun y => by
        have h2 := hgsBd y
        change ‖(gs y).A‖ + ‖(gs y).p‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ at h2
        change ‖(gs y).p‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
        linarith [norm_nonneg (gs y).A])
  let linWallCLM : Prop01O2DataSpace σ M →L[ℝ] LineHolderProfile 1 σ :=
    LinearMap.mkContinuous
      { toFun := fun y => (wt y).1
        map_add' := fun y₁ y₂ => lineHolder_eq_of_onReal (by
          ext z
          rw [(wt (y₁ + y₂)).2.1 z, LineHolderProfile.add_onReal, Pi.add_apply,
            (wt y₁).2.1 z, (wt y₂).2.1 z,
            hVel_add y₁ y₂ (meridianPoint 1 z) (meridianPoint_mem_cylinderClosure zero_le_one le_rfl)]
          rfl)
        map_smul' := fun a y => lineHolder_eq_of_onReal (by
          ext z
          rw [(wt (a • y)).2.1 z, RingHom.id_apply, LineHolderProfile.smul_onReal, Pi.smul_apply,
            (wt y).2.1 z,
            hVel_smul a y (meridianPoint 1 z) (meridianPoint_mem_cylinderClosure zero_le_one le_rfl)]
          rfl) }
      (3 * C_op * (1 + M) ^ (3 / 2 : ℝ))
      (fun y => by
        have h1 := (wt y).2.2
        have h2 := hgsBd y
        change ‖(gs y).A‖ + ‖(gs y).p‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ at h2
        change ‖(wt y).1‖ ≤ 3 * C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
        linarith [norm_nonneg (gs y).p])
  let linAxialCLM : Prop01O2DataSpace σ M →L[ℝ] LineHolderProfile 1 σ :=
    LinearMap.mkContinuous
      { toFun := fun y => (awd y).1
        map_add' := fun y₁ y₂ => lineHolder_eq_of_onReal (by
          ext z
          rw [(awd (y₁ + y₂)).2.1 z, LineHolderProfile.add_onReal, Pi.add_apply,
            (awd y₁).2.1 z, (awd y₂).2.1 z,
            hVel_add y₁ y₂ (meridianPoint 1 z) (meridianPoint_mem_cylinderClosure zero_le_one le_rfl)]
          have hInt (y' : Prop01O2DataSpace σ M) :
              IntervalIntegrable (fun r => r * (gs y').u (meridianPoint r z) 2) volume 0 1 := by
            have hC0 : ContinuousOn (fun r => (gs y').u (meridianPoint r z)) (Icc 0 1) :=
              (gs y').u_cont.comp (continuous_meridianPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
                fun r hr => meridianPoint_mem_cylinderClosure hr.1 hr.2
            exact (continuous_id.continuousOn.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hC0)).intervalIntegrable_of_Icc
              zero_le_one
          have hSecAdd : sectionAxialMean unitCylH (gs (y₁ + y₂)).u z =
              sectionAxialMean unitCylH (gs y₁).u z + sectionAxialMean unitCylH (gs y₂).u z := by
            simp only [sectionAxialMean, radialMean, unitCylH, one_pow, div_one]
            rw [← mul_add, ← intervalIntegral.integral_add (hInt y₁) (hInt y₂)]
            congr 1
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [uIcc_of_le zero_le_one] at hr
            rw [hVel_add y₁ y₂ _ (meridianPoint_mem_cylinderClosure hr.1 hr.2)]
            simp [PiLp.add_apply]; ring
          rw [hSecAdd]
          simp [PiLp.add_apply]; ring)
        map_smul' := fun a y => lineHolder_eq_of_onReal (by
          ext z
          rw [(awd (a • y)).2.1 z, RingHom.id_apply, LineHolderProfile.smul_onReal, Pi.smul_apply,
            (awd y).2.1 z,
            hVel_smul a y (meridianPoint 1 z) (meridianPoint_mem_cylinderClosure zero_le_one le_rfl)]
          have hSecSm : sectionAxialMean unitCylH (gs (a • y)).u z =
              a * sectionAxialMean unitCylH (gs y).u z := by
            simp only [sectionAxialMean, radialMean, unitCylH, one_pow, div_one]
            rw [show (∫ r in (0 : ℝ)..1, r * (gs (a • y)).u (meridianPoint r z) 2) =
                ∫ r in (0 : ℝ)..1, a * (r * (gs y).u (meridianPoint r z) 2) from
              intervalIntegral.integral_congr fun r hr => by
                rw [uIcc_of_le zero_le_one] at hr
                rw [hVel_smul a y _ (meridianPoint_mem_cylinderClosure hr.1 hr.2)]
                simp [PiLp.smul_apply, smul_eq_mul]; ring,
              intervalIntegral.integral_const_mul]
            ring
          rw [hSecSm]
          simp [PiLp.smul_apply, smul_eq_mul]; ring) }
      (5 * C_op * (1 + M) ^ (3 / 2 : ℝ))
      (fun y => by
        have h1 := (awd y).2.2
        have h2 := hgsBd y
        change ‖(gs y).A‖ + ‖(gs y).p‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ at h2
        change ‖(awd y).1‖ ≤ 5 * C_op * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖
        linarith [norm_nonneg (gs y).p])
  have hLinGrad (y : Prop01O2DataSpace σ M) : linGradCLM y = (gs y).A := rfl
  have hLinPress (y : Prop01O2DataSpace σ M) : linPressCLM y = (gs y).p := rfl
  refine ⟨{
      linVel := fun y => (gs y).u
      linGrad := linGradCLM
      linPress := linPressCLM
      linWallTrace := linWallCLM
      linAxialWallDefect := linAxialCLM
      C := C
      C_nonneg := hC
      op_bound := by
        have h1 : ‖linGradCLM‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) :=
          linOp_mkContinuous_norm_le _ (by positivity) _
        have h2 : ‖linPressCLM‖ ≤ C_op * (1 + M) ^ (3 / 2 : ℝ) :=
          linOp_mkContinuous_norm_le _ (by positivity) _
        have h3 : ‖linWallCLM‖ ≤ 3 * C_op * (1 + M) ^ (3 / 2 : ℝ) :=
          linOp_mkContinuous_norm_le _ (by positivity) _
        have h4 : ‖linAxialCLM‖ ≤ 5 * C_op * (1 + M) ^ (3 / 2 : ℝ) :=
          linOp_mkContinuous_norm_le _ (by positivity) _
        have hSum : ‖linGradCLM‖ + ‖linPressCLM‖ + ‖linWallCLM‖ + ‖linAxialCLM‖ ≤
            10 * C_op * (1 + M) ^ (3 / 2 : ℝ) := by linarith
        exact hSum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1M_nonneg)
      vel_add := hVel_add
      vel_smul := hVel_smul
      vel_continuousOn := fun y => (gs y).u_cont
      vel_hasFDerivAt := fun y => (gs y).u_fderiv
      vel_rotation := fun y => (gs y).u_rotation
      vel_reflection := fun y => (gs y).u_reflection
      vel_swirlFree := fun y => (gs y).u_swirlFree
      grad_rotation := fun y => (gs y).A_rotation
      grad_reflection := fun y => (gs y).A_reflection
      press_rotation := fun y => (gs y).p_rotation
      press_reflection := fun y => (gs y).p_reflection
      vel_centralMean := fun y => (gs y).u_centralMean
      vel_sectionAxialMean_zero := fun y => (gs y).u_sectionAxialMean_zero
      vel_locallyH1 := fun y a b => by
        let Ω := graphTube unitCylH
        have hSub : rampSlab unitCylH (Icc a b) ⊆ Ω := fun _ hx => hx.2
        have hFin : volume (rampSlab unitCylH (Icc a b)) < ⊤ := by
          let N := max |a| |b| + 1
          have hSubW : rampSlab unitCylH (Icc a b) ⊆ window unitCylH N := fun z hz =>
            ⟨⟨by linarith [hz.1.1, hz.1.2, le_max_left |a| |b|, le_max_right |a| |b|,
                neg_abs_le a, le_abs_self b],
              by linarith [hz.1.1, hz.1.2, le_max_left |a| |b|, le_max_right |a| |b|,
                neg_abs_le a, le_abs_self b]⟩, hz.2⟩
          exact lt_of_le_of_lt (measure_mono hSubW)
            (window_volume_bound (fun z => (unitCylH_radius z).1)
              (fun z => (unitCylH_radius z).2) (by positivity)).1
        let _ : IsFiniteMeasure (volume.restrict (rampSlab unitCylH (Icc a b))) :=
          isFiniteMeasure_restrict.mpr hFin.ne
        have hClosSub : closure (rampSlab unitCylH (Icc a b)) ⊆ cylinderClosure ∩ {x | x 2 ∈ Icc a b} :=
          closure_minimal (fun z hz => ⟨subset_cylinderClosure_of_mem_tube hz.2, hz.1⟩)
            (isClosed_cylinderClosure.inter (isClosed_Icc.preimage
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
        have hK : IsCompact (cylinderClosure ∩ {x : Cartesian | x 2 ∈ Icc a b}) :=
          (isCompact_closedBall (0 : Cartesian) (1 + max |a| |b|)).of_isClosed_subset
            (isClosed_cylinderClosure.inter
              (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
            fun z hz => by
              rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + max |a| |b|),
                EuclideanSpace.norm_eq, Fin.sum_univ_three]
              refine Real.sqrt_le_sqrt ?_
              have htr : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
                have := (mem_cylinderClosure_iff z).mp hz.1
                have hsq : z 0 ^ 2 + z 1 ^ 2 =
                    ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ ^ 2 := by
                  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
                nlinarith [norm_nonneg (WithLp.toLp 2 ![z 0, z 1] : Transverse)]
              have hz2 : |z 2| ≤ max |a| |b| := abs_le.mpr
                ⟨by linarith [hz.2.1, neg_abs_le a, le_max_left |a| |b|],
                 by linarith [hz.2.2, le_abs_self b, le_max_right |a| |b|]⟩
              have hz2sq : z 2 ^ 2 ≤ max |a| |b| ^ 2 := by nlinarith [abs_nonneg (z 2), le_max_left |a| |b|, sq_abs (z 2)]
              simp only [Real.norm_eq_abs, sq_abs]
              nlinarith [abs_nonneg a, le_max_left |a| |b|]
        have hRMeas : MeasurableSet (rampSlab unitCylH (Icc a b)) :=
          (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).inter
            (isOpen_graphTube continuous_const).measurableSet
        have hMemFn {F : Type} [NormedAddCommGroup F] (f : Cartesian → F)
            (hfCont : ContinuousOn f cylinderClosure) :
            MemLp f 2 (volume.restrict (rampSlab unitCylH (Icc a b))) := by
          let K₀ := cylinderClosure ∩ {x : Cartesian | x 2 ∈ Icc a b}
          have hSubK : rampSlab unitCylH (Icc a b) ⊆ K₀ := fun z hz =>
            ⟨subset_cylinderClosure_of_mem_tube hz.2, hz.1⟩
          obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
            (hfCont.mono fun z hz => hz.1)
          refine MemLp.of_bound ((hfCont.mono fun _ hx => subset_cylinderClosure_of_mem_tube hx).aestronglyMeasurable
            (isOpen_graphTube continuous_const).measurableSet |>.mono_measure
              (Measure.restrict_mono_set volume hSub)) (max B 0) ?_
          filter_upwards [ae_restrict_mem hRMeas] with z hz
          exact (hB z (hSubK hz)).trans (le_max_left _ _)
        refine ⟨hMemFn (gs y).u (gs y).u_cont, ?_⟩
        rw [hLinGrad y]
        exact hMemFn (gs y).A.toCartesian (gs y).A.continuousOn_toCartesian
      grad_weakDerivative := fun y => by
        rw [hLinGrad y]
        exact (gs y).u_weak
      grad_strainL2 := fun y => by
        let Ω := graphTube unitCylH
        have hColMem : MemLp (fun x => columns ((gs y).s.u.gradient x)) 2 (volume.restrict Ω) :=
          columns.comp_memLp' (Lp.memLp (gs y).s.u.gradient)
        have hAES : AEStronglyMeasurable (fun x => strain ((gs y).s.u.gradient x))
            (volume.restrict Ω) :=
          continuous_strain.comp_aestronglyMeasurable (Lp.memLp (gs y).s.u.gradient).aestronglyMeasurable
        have hE : eLpNorm (fun x => strain ((gs y).s.u.gradient x)) 2 (volume.restrict Ω) < ⊤ := by
          have he1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (μ := volume.restrict Ω)
            (f := fun x => strain ((gs y).s.u.gradient x))
            (g := fun x => columns ((gs y).s.u.gradient x)) (c := 3)
            (Eventually.of_forall fun x => norm_strain_le_three_mul_columns _)
          refine he1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hColMem.eLpNorm_lt_top)
        have hMem1 : MemLp (fun x => strain ((gs y).s.u.gradient x)) 2 (volume.restrict Ω) :=
          ⟨hAES, hE⟩
        rw [hLinGrad y]
        exact hMem1.ae_eq ((gs y).A_ae.symm.mono fun x hx => by dsimp only; rw [hx])
      press_L2 := fun y => by
        rw [hLinPress y]
        exact (Lp.memLp ((gs y).s.p : ScalarLp (graphTube unitCylH))).ae_eq (gs y).p_ae.symm
      grad_strain_l2_bound := fun y => by
        have hColNorm := colNorm_eq_eLpNorm (gs y).s.u.gradient (gs y).A.toCartesian (gs y).A_ae
        have hPNorm : (eLpNorm (gs y).p.toCartesian 2 (volume.restrict (graphTube unitCylH))).toReal =
            ‖(gs y).s.p‖ :=
          scalarNorm_eq_eLpNorm ((gs y).s.p : ScalarLp (graphTube unitCylH))
            (gs y).p.toCartesian (gs y).p_ae
        rw [hLinGrad y, hLinPress y, hColNorm, hPNorm]
        exact (hgsL2 y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1M_nonneg) (norm_nonneg y))
      grad_div := fun y x hxΩ => by
        rw [hLinGrad y]
        have hDiv0 : (fun z => divergenceOf ((gs y).s.u.gradient z)) =ᵐ[volume.restrict (graphTube unitCylH)]
            (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian := by
          have hda := divergenceLp_ae (Ω := graphTube unitCylH) (gs y).s.u.gradient
          rw [(gs y).s.div_eq] at hda
          exact hda.symm.trans (qScalar_memLp hM0 y.2.1).coeFn_toLp
        have hDivA : (fun z => divergenceOf ((gs y).A.toCartesian z)) =ᵐ[volume.restrict (graphTube unitCylH)]
            (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian :=
          Filter.EventuallyEq.trans ((gs y).A_ae.mono fun z hz => congrArg divergenceOf hz) hDiv0
        have hOp := isOpen_graphTube (h := unitCylH) continuous_const
        have hContDiv : ContinuousOn (fun z => divergenceOf ((gs y).A.toCartesian z))
            (graphTube unitCylH) :=
          continuous_divergenceOf.continuousOn.comp
            ((gs y).A.continuousOn_toCartesian.mono fun _ hz =>
              subset_cylinderClosure_of_mem_tube hz) fun _ _ => mem_univ _
        have hContQ : ContinuousOn (y.2.1 : CylinderSupportedHolder σ M ℝ).val.toCartesian
            (graphTube unitCylH) :=
          y.2.1.1.1.continuousOn_toCartesian.mono fun _ hz => subset_cylinderClosure_of_mem_tube hz
        exact eqOn_open_of_ae_eq hOp hContDiv hContQ hDivA EventuallyEq.rfl hxΩ
      weak_tubeTest := fun y φ hφ => by
        rw [hLinGrad y, hLinPress y]
        have hW := cylinderWeakSolution_weak_tubeTest hM (gs y).s hφ
        have hLHS : (∫ x in graphTube unitCylH,
            frobeniusPairing (stress 1 ((gs y).p.toCartesian x) ((gs y).A.toCartesian x) +
              (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x) (fderiv ℝ φ x)) =
            ∫ x in graphTube unitCylH,
              frobeniusPairing (stress 1 (((gs y).s.p : ScalarLp (graphTube unitCylH)) x)
                ((gs y).s.u.gradient x) +
                (y.1 : CylinderSupportedHolder σ M Tensor).val.toCartesian x) (fderiv ℝ φ x) := by
          refine integral_congr_ae ?_
          filter_upwards [(gs y).p_ae, (gs y).A_ae] with x hpx hAx
          rw [hpx, hAx]
        rw [hLHS, hW, wallCutMeasure_pairing_eq_full hM0 y.2.2.1 y.2.2.2 hφ]
      wallTrace_onReal := fun y z => (wt y).2.1 z
      axialWallDefect_onReal := fun y z => (awd y).2.1 z }, rfl⟩

end PatchGluing

end

end DropFormation.Manuscript.AppC.Prop01LinearInverse
