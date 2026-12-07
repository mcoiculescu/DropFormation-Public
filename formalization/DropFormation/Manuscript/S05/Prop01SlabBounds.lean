import DropFormation.Manuscript.AppB.Lemma01CompactHeight
import DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn
import DropFormation.Manuscript.AppB.Lemma01GraphSlabInverse
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01Pressure
import DropFormation.Manuscript.AppB.Lemma01PressureClosure
import DropFormation.Manuscript.AppB.Lemma01ProfileHolder
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01UniformMeanLift
import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Uniform Korn, trace, and inhomogeneous pressure bounds on `unitSlab h 1`

Proves the three uniform estimates on `unitSlab h 1` for normalized height
profiles satisfying the interior `1 / 20` derivative bounds:
1. `exists_uniform_unitSlab_korn`: axial-mean Korn inequality `\eqref{el:kornlocal}`;
2. `unitSlab_lateral_trace_le`: `C¹` lateral trace bound on `lateralMeasure h 1`;
3. `exists_uniform_unitSlab_pressure`: inhomogeneous pressure estimate `\eqref{el:pressure}`.
-/

namespace DropFormation.Manuscript.S05.Prop01SlabBounds

open Bornology Filter MeasureTheory Set
open AppA.Lemma01MeanZeroInverse AppA.Lemma01PiolaCommute AppA.Lemma01ZeroTraceGraph
  AppA.Lemma02RigidOrthogonality AppA.Lemma02SlabSymmetry AppA.Lemma02WeakH1Closed
  AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify AppA.Lemma03PhysicalGradient
  AppA.Lemma03PhysicalH1
open AppB.Lemma01CompactHeight AppB.Lemma01GeneralSlabKorn AppB.Lemma01GraphSlabInverse
  AppB.Lemma01LateralMeasure AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage
  AppB.Lemma01Pressure AppB.Lemma01PressureClosure AppB.Lemma01Statement
  AppB.Lemma01StressAction AppB.Lemma01UniformMeanLift AppB.Lemma01WeakSymmetry
  AppB.ScreenedPressureSlab
open AppC.Lemma02LpPressure AppC.Lemma02MeanLift AppC.Lemma02Stress
  AppC.Lemma03WallPolar AppC.Prop01GraphBoundary
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Interval Topology

noncomputable section

theorem opNorm_sq_le_gradientDensity (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ^ 2 ≤ gradientDensity A := by
  have hNorm : ‖A‖ ≤ Real.sqrt (gradientDensity A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hv : (∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ)) = v := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    have hSum : A v = ∑ j : Fin 3, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [← hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [hSum]
    calc
      ‖∑ j : Fin 3, v j • A (EuclideanSpace.single j 1)‖
        ≤ ∑ j : Fin 3, |v j| * ‖A (EuclideanSpace.single j 1)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ j : Fin 3, |v j| ^ 2) *
            Real.sqrt (∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2) := by
          have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
            (fun j => |v j|) (fun j => ‖A (EuclideanSpace.single j 1)‖)
          have hSqrt := Real.sqrt_le_sqrt hCS
          rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hSqrt
      _ = ‖v‖ * Real.sqrt (gradientDensity A) := by
          have hV : (∑ j : Fin 3, |v j| ^ 2) = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp only [sq_abs]
          rw [hV, Real.sqrt_sq (norm_nonneg v)]
          rfl
      _ = Real.sqrt (gradientDensity A) * ‖v‖ := mul_comm _ _
  have hG : 0 ≤ gradientDensity A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [Real.sq_sqrt hG] using
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr hNorm

theorem gradientDensity_le_three_opNorm_sq (A : Cartesian →L[ℝ] Cartesian) :
    gradientDensity A ≤ 3 * ‖A‖ ^ 2 := by
  have hTerm (j : Fin 3) : ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hE : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by simp [PiLp.norm_single]
    have hLe := (A.le_opNorm (EuclideanSpace.single j (1 : ℝ))).trans_eq (by rw [hE, mul_one])
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hLe
  calc
    gradientDensity A = ∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2 := rfl
    _ ≤ ∑ _ : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => hTerm j
    _ = 3 * ‖A‖ ^ 2 := by simp

theorem norm_strain_sq_le_strainDensity (A : Cartesian →L[ℝ] Cartesian) :
    ‖strain A‖ ^ 2 ≤ strainDensity A :=
  opNorm_sq_le_gradientDensity (strain A)

theorem strainDensity_le_three_norm_strain_sq (A : Cartesian →L[ℝ] Cartesian) :
    strainDensity A ≤ 3 * ‖strain A‖ ^ 2 :=
  gradientDensity_le_three_opNorm_sq (strain A)

/-- Uniform axial-mean Korn inequality on `unitSlab h 1` (`\eqref{el:kornlocal}`). -/
theorem exists_uniform_unitSlab_korn :
    ∃ B > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 20) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ 1 / 20) →
      ∀ {w : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian},
        WeakDerivative volume (unitSlab h 1) w A →
        MemLp w 2 (volume.restrict (unitSlab h 1)) →
        MemLp A 2 (volume.restrict (unitSlab h 1)) →
        SlabSymmetric h 1 w →
        (∫ x in unitSlab h 1, w x 2) = 0 →
        Real.sqrt (∫ x in unitSlab h 1, ‖w x‖ ^ 2) +
          Real.sqrt (∫ x in unitSlab h 1, gradientDensity (A x)) ≤
            B * Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) := by
  obtain ⟨B₀, hB₀, hKorn⟩ := exists_uniform_meanZeroKorn_for_smoothProfiles (1 / 20) (by norm_num)
  refine ⟨Real.sqrt 3 * (Real.sqrt 3 * B₀), by positivity, ?_⟩
  intro h hh hPos hBounds hSlope hCurv w A hWeak hw hA hwSym hMean
  let Ω := unitSlab h 1
  have hClass : HeightClass (1 / 20) h :=
    heightClass_of_interior_bounds hh hPos hBounds hSlope hCurv
  have hOpen : IsOpen Ω := isOpen_unitSlab fun _ _ => hh.continuous.continuousAt
  let j : VelocityJets Ω := ⟨(hw.toLp w, hA.toLp A),
    weakDerivative_congr hWeak hw.coeFn_toLp.symm hA.coeFn_toLp.symm⟩
  have hjSym : SlabSymmetric h 1 j.val.1 :=
    slabSymmetric_congr hOpen.measurableSet hw.coeFn_toLp.symm hwSym
  have hjMean : (∫ x in Ω, j.val.1 x 2) = 0 :=
    (integral_congr_ae (hw.coeFn_toLp.mono fun _ hx => congrArg (fun v : Cartesian => v 2) hx)).trans
      hMean
  have hEst := hKorn hClass j hjSym hjMean
  have hNorm1 : Real.sqrt (∫ x in Ω, ‖w x‖ ^ 2) = ‖j.val.1‖ := by
    change _ = ‖hw.toLp w‖
    rw [← sq_norm_toLp_eq_integral hw, Real.sqrt_sq (norm_nonneg _)]
  have hNorm2 : Real.sqrt (∫ x in Ω, gradientDensity (A x)) ≤ Real.sqrt 3 * ‖j.val.2‖ := by
    have hG : ∫ x in Ω, gradientDensity (A x) ≤ 3 * ‖j.val.2‖ ^ 2 := by
      change ∫ x in Ω, gradientDensity (A x) ≤ 3 * ‖hA.toLp A‖ ^ 2
      rw [sq_norm_toLp_eq_integral hA, ← integral_const_mul]
      have hA₂ : Integrable (fun x => ‖A x‖ ^ 2) (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hA₂.const_mul 3) (ae_of_all _ fun x => gradientDensity_le_three_opNorm_sq (A x))
    have hSq := Real.sqrt_le_sqrt hG
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hSq
  have hNorm3 : ‖strainProjection Ω j‖ ≤ Real.sqrt (∫ x in Ω, strainDensity (A x)) := by
    have hS : ‖strainProjection Ω j‖ ^ 2 ≤ ∫ x in Ω, strainDensity (A x) := by
      let D := strainProjection Ω j
      have hSmem : MemLp (fun x => strain (A x)) 2 (volume.restrict Ω) :=
        AppB.Lemma01StressAction.memLp_strain hA
      have hEq : D = hSmem.toLp (fun x => strain (A x)) := by
        apply Lp.ext
        have h1 : (D : Cartesian → Cartesian →L[ℝ] Cartesian) =ᵐ[volume.restrict Ω]
            fun x => strain (j.val.2 x) :=
          strainLp_ae Ω j.val.2
        filter_upwards [h1, hA.coeFn_toLp, hSmem.coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]
      change ‖D‖ ^ 2 ≤ _
      rw [hEq, sq_norm_toLp_eq_integral hSmem]
      have hS₂ : Integrable (fun x => ‖strain (A x)‖ ^ 2) (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq_norm hSmem.aestronglyMeasurable).mp hSmem
      have hSD₂ : Integrable (fun x => strainDensity (A x)) (volume.restrict Ω) :=
        (AppB.Lemma01Pressure.integrable_frobeniusPairing hSmem hSmem).congr (ae_of_all _ fun x => by
          simp only [strainDensity, gradientDensity, frobeniusPairing, real_inner_self_eq_norm_sq])
      exact integral_mono hS₂ hSD₂ fun x => norm_strain_sq_le_strainDensity (A x)
    have hSq := Real.sqrt_le_sqrt hS
    rwa [Real.sqrt_sq (norm_nonneg _)] at hSq
  calc
    Real.sqrt (∫ x in Ω, ‖w x‖ ^ 2) + Real.sqrt (∫ x in Ω, gradientDensity (A x))
      ≤ ‖j.val.1‖ + Real.sqrt 3 * ‖j.val.2‖ := add_le_add hNorm1.le hNorm2
    _ ≤ Real.sqrt 3 * (‖j.val.1‖ + ‖j.val.2‖) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [norm_nonneg j.val.1, norm_nonneg j.val.2]
    _ ≤ Real.sqrt 3 * (B₀ * ‖strainProjection Ω j‖) :=
        mul_le_mul_of_nonneg_left hEst (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * (B₀ * Real.sqrt (∫ x in Ω, strainDensity (A x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm3 hB₀.le) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * (Real.sqrt 3 * B₀) * Real.sqrt (∫ x in Ω, strainDensity (A x)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hNon : 0 ≤ Real.sqrt 3 * B₀ * Real.sqrt (∫ x in Ω, strainDensity (A x)) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB₀.le) (Real.sqrt_nonneg _)
        calc
          Real.sqrt 3 * (B₀ * Real.sqrt (∫ x in Ω, strainDensity (A x)))
            = 1 * (Real.sqrt 3 * B₀ * Real.sqrt (∫ x in Ω, strainDensity (A x))) := by ring
          _ ≤ Real.sqrt 3 * (Real.sqrt 3 * B₀ * Real.sqrt (∫ x in Ω, strainDensity (A x))) :=
              mul_le_mul_of_nonneg_right h1 hNon
          _ = Real.sqrt 3 * (Real.sqrt 3 * B₀) * Real.sqrt (∫ x in Ω, strainDensity (A x)) := by ring

private theorem integrableSq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {u : X → E} (hu : MemLp u 2 μ) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

private theorem integral_sq_add_smul_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {u v : X → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (m : ℝ) :
    (∫ x, ‖u x + m • v x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖u x‖ ^ 2 ∂μ) + (2 * m ^ 2) * ∫ x, ‖v x‖ ^ 2 ∂μ := by
  have hu₂ := integrableSq hu
  have hv₂ := integrableSq hv
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu₂.const_mul 2) (hv₂.const_mul (2 * m ^ 2))]
  refine integral_mono (integrableSq (hu.add (hv.const_smul m)))
    ((hu₂.const_mul 2).add (hv₂.const_mul (2 * m ^ 2))) fun x => ?_
  have hNorm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (m • v x)) 2
  rw [norm_smul, Real.norm_eq_abs] at hNorm
  nlinarith only [hNorm, sq_nonneg (‖u x‖ - |m| * ‖v x‖),
    congrArg (fun z : ℝ => z * ‖v x‖ ^ 2) (sq_abs m)]

private theorem norm_frobenius_sq (D : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius D‖ ^ 2 = gradientDensity D := by
  rw [EuclideanSpace.real_norm_sq_eq, gradientDensity]
  change (∑ ij : Fin 3 × Fin 3, cartesianFrobenius D ij ^ 2) =
    ∑ j : Fin 3, ‖D (EuclideanSpace.single j 1)‖ ^ 2
  simp_rw [Fintype.sum_prod_type, cartesianFrobenius_apply, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

private theorem integral_gradientDensity_add_smul_le {μ : Measure Cartesian}
    {A B : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (m : ℝ) :
    (∫ x, gradientDensity (A x + m • B x) ∂μ) ≤
      2 * (∫ x, gradientDensity (A x) ∂μ) + (2 * m ^ 2) * ∫ x, gradientDensity (B x) ∂μ := by
  have hAF : MemLp (cartesianFrobenius ∘ A) 2 μ := memLp_cartesianFrobenius_iff.mpr hA
  have hBF : MemLp (cartesianFrobenius ∘ B) 2 μ := memLp_cartesianFrobenius_iff.mpr hB
  have hEq (x : Cartesian) :
      ‖cartesianFrobenius (A x) + m • cartesianFrobenius (B x)‖ ^ 2 =
        gradientDensity (A x + m • B x) := by
    rw [← norm_frobenius_sq, map_add, map_smul]
  simpa only [Function.comp_apply, hEq, norm_frobenius_sq] using integral_sq_add_smul_le hAF hBF m

private theorem integrableInner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F u : X → Cartesian} (hF : MemLp F 2 μ) (hu : MemLp u 2 μ) :
    Integrable (fun x => ⟪F x, u x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hu.toLp u)).congr ?_
  filter_upwards [hF.coeFn_toLp, hu.coeFn_toLp] with x hFx hux
  rw [hFx, hux]

private theorem integral_inner_add_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F u b : X → Cartesian} (hF : MemLp F 2 μ) (hu : MemLp u 2 μ) (hb : MemLp b 2 μ) (m : ℝ) :
    (∫ x, ⟪F x, u x + m • b x⟫_ℝ ∂μ) =
      (∫ x, ⟪F x, u x⟫_ℝ ∂μ) + m * ∫ x, ⟪F x, b x⟫_ℝ ∂μ := by
  simp_rw [inner_add_right, real_inner_smul_right]
  rw [integral_add (integrableInner hF hu) ((integrableInner hF hb).const_mul m), integral_const_mul]

private theorem integral_frobenius_add_smul {μ : Measure Cartesian}
    {S A B : Cartesian → Cartesian →L[ℝ] Cartesian} (hS : MemLp S 2 μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (m : ℝ) :
    (∫ x, frobeniusPairing (S x) (A x + m • B x) ∂μ) =
      (∫ x, frobeniusPairing (S x) (A x) ∂μ) + m * ∫ x, frobeniusPairing (S x) (B x) ∂μ := by
  have hPoint (x : Cartesian) : frobeniusPairing (S x) (A x + m • B x) =
      frobeniusPairing (S x) (A x) + m * frobeniusPairing (S x) (B x) := by
    simp only [frobeniusPairing, add_apply, smul_apply,
      inner_add_right, real_inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hPoint]
  rw [integral_add (integrable_frobeniusPairing hS hA) ((integrable_frobeniusPairing hS hB).const_mul m),
    integral_const_mul]

private theorem divergence_add_smul (A B : Cartesian →L[ℝ] Cartesian) (m : ℝ) :
    divergenceOf (A + m • B) = divergenceOf A + m * divergenceOf B := by
  simp only [divergenceOf, add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem endSupportedTest_of_compact {h : ℝ → ℝ} {v : Cartesian → Cartesian}
    (hvK : HasCompactSupport v) (hvU : tsupport v ⊆ unitSlab h 1) : EndSupportedTest v := by
  let Z : Cartesian → ℝ := fun x => x 2
  have hZ : Continuous Z := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hK : IsCompact (tsupport v) := hvK
  refine ⟨Z '' tsupport v, hK.image hZ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_lt.mp (hvU hx).1
  · intro x hx
    have hx' : x ∉ tsupport v := fun hx' => hx (mem_image_of_mem Z hx')
    exact ⟨image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx'⟩

private theorem lateralPairing_eq_zero_of_compact {h : ℝ → ℝ} {v : Cartesian → Cartesian}
    {g : Real.Angle → ℝ → Cartesian} (hh : ∀ z, 0 < h z) (hvU : tsupport v ⊆ unitSlab h 1) :
    lateralPairing h 1 v g = 0 := by
  have hZero (θ : Real.Angle) (z : ℝ) : v (wallPoint h θ z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hr := (hvU hx).2
    have hz : wallPoint h θ z 2 = z := rotation_axial θ _
    rw [transverseNorm_wallPoint (hh z).le, hz] at hr
    exact (lt_irrefl _ hr)
  simp only [lateralPairing, hZero, inner_zero_left, integral_zero, mul_zero]

private theorem combine_slabWeakIdentity {h : ℝ → ℝ} {S Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F v : Cartesian → Cartesian} {g : Real.Angle → ℝ → Cartesian}
    (hS : MemLp S 2 (volume.restrict (unitSlab h 1))) (hΦ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hDv : MemLp (fderiv ℝ v) 2 (volume.restrict (unitSlab h 1)))
    (hWeak : SlabWeakIdentity h 1 S Φ F g v) :
    (∫ x in unitSlab h 1, frobeniusPairing (S x + Φ x) (fderiv ℝ v x)) =
      (∫ x in unitSlab h 1, ⟪F x, v x⟫_ℝ) + lateralPairing h 1 v g := by
  have hPoint (x : Cartesian) : frobeniusPairing (S x + Φ x) (fderiv ℝ v x) =
      frobeniusPairing (S x) (fderiv ℝ v x) + frobeniusPairing (Φ x) (fderiv ℝ v x) := by
    simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]
  simp_rw [hPoint]
  rw [integral_add (integrable_frobeniusPairing hS hDv) (integrable_frobeniusPairing hΦ hDv)]
  exact hWeak

private theorem bumpDivergence_coeFn (U : Set Cartesian) {b : Cartesian → Cartesian}
    (hb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) :
    ⇑(divergenceLp U (hb.toLp (fderiv ℝ b))) =ᵐ[volume.restrict U]
      fun x => divergenceOf (fderiv ℝ b x) := by
  filter_upwards [divergenceLp_ae U (hb.toLp (fderiv ℝ b)), hb.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem divergenceLp_norm_le_three (U : Set Cartesian) (D : GradientLp U) :
    ‖divergenceLp U D‖ ≤ 3 * ‖D‖ := by
  rw [divergenceLp, sum_apply]
  calc
    _ ≤ ∑ j : Fin 3, ‖entryLp U j j D‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖D‖ := Finset.sum_le_sum fun j _ => norm_entryLp_le U j j D
    _ = _ := by simp only [Fin.sum_univ_three]; ring

private theorem bump_volumeEnergy_le (U : Set Cartesian) {b : Cartesian → Cartesian}
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) :
    (∫ x in U, gradientDensity (fderiv ℝ b x)) + (∫ x in U, ‖b x‖ ^ 2) ≤
      3 * (‖hb.toLp b‖ + ‖hDb.toLp (fderiv ℝ b)‖) ^ 2 := by
  have hFrob : MemLp (cartesianFrobenius ∘ fderiv ℝ b) 2 (volume.restrict U) :=
    memLp_cartesianFrobenius_iff.mpr hDb
  have hInt := integral_mono (integrableSq hFrob) ((integrableSq hDb).const_mul 3)
    (fun x => cartesianFrobenius_sq_le_three_opNorm_sq (fderiv ℝ b x))
  simp only [Function.comp_apply, norm_frobenius_sq, integral_const_mul] at hInt
  rw [← sq_norm_toLp_eq_integral hDb] at hInt
  rw [← sq_norm_toLp_eq_integral hb]
  nlinarith only [hInt, mul_nonneg (norm_nonneg (hb.toLp b)) (norm_nonneg (hDb.toLp (fderiv ℝ b))),
    sq_nonneg ‖hb.toLp b‖]

private theorem exists_meanZero_pressureTest {U : Set Cartesian} (hU : IsBounded U)
    {p : Cartesian → ℝ} (hp : MemLp p 2 (volume.restrict U))
    (q₁ : ScalarLp U) (hq₁Mean : (∫ x in U, q₁ x) = 1)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : ScalarLp U)) {B₀ M Q : ℝ}
    (hBNorm : ‖B‖ ≤ B₀) (hM : Real.sqrt (((volume : Measure Cartesian).restrict U).real univ) ≤ M)
    (hQ : ‖q₁‖ ≤ Q) :
    let m := ∫ x in U, p x
    ∃ z : zeroTraceGraph U,
      ((fun x => divergenceOf (pressureTestGradient U z x)) =ᵐ[volume.restrict U]
        fun x => p x - m * q₁ x) ∧
      ‖z‖ ≤ (B₀ * (1 + M * Q)) * ‖hp.toLp p‖ ∧ |m| ≤ M * ‖hp.toLp p‖ := by
  let μ := (volume : Measure Cartesian).restrict U
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let p₂ : ScalarLp U := hp.toLp p
  let m := ∫ x in U, p x
  let q : ScalarLp U := p₂ - m • q₁
  have hpInt : Integrable (p₂ : Cartesian → ℝ) μ := (Lp.memLp p₂).integrable (by norm_num)
  have hq₁Int : Integrable (q₁ : Cartesian → ℝ) μ := (Lp.memLp q₁).integrable (by norm_num)
  have hmEq : (∫ x in U, p₂ x) = m := integral_congr_ae hp.coeFn_toLp
  have hqMean : (∫ x in U, q x) = 0 := by
    have hCoe : (q : Cartesian → ℝ) =ᵐ[μ] fun x => p₂ x - m * q₁ x := by
      filter_upwards [Lp.coeFn_sub p₂ (m • q₁), Lp.coeFn_smul m q₁] with x hSub hSmul
      rw [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hCoe, integral_sub hpInt (hq₁Int.const_mul m), integral_const_mul,
      hmEq, hq₁Mean, mul_one, sub_self]
  have hqCoe : (q : Cartesian → ℝ) =ᵐ[μ] fun x => p x - m * q₁ x := by
    filter_upwards [Lp.coeFn_sub p₂ (m • q₁), Lp.coeFn_smul m q₁, hp.coeFn_toLp] with x hSub hSmul hpX
    change p₂ x = p x at hpX
    rw [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, smul_eq_mul, hpX]
  have hConstMem : MemLp (fun _ : Cartesian => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let cLp : ScalarLp U := hConstMem.toLp (fun _ => (1 : ℝ))
  have hcNorm : ‖cLp‖ = Real.sqrt (μ.real univ) := by
    have hSq : ‖cLp‖ ^ 2 = μ.real univ := by
      rw [sq_norm_toLp_eq_integral hConstMem]
      simp [Measure.real_def]
    rw [← hSq, Real.sqrt_sq (norm_nonneg _)]
  have hmBound : |m| ≤ M * ‖p₂‖ := by
    have hInnerM : ⟪cLp, p₂⟫_ℝ = m := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans hmEq
      filter_upwards [hConstMem.coeFn_toLp] with x hx
      rw [hx, real_inner_comm]
      simp
    calc
      |m| = |⟪cLp, p₂⟫_ℝ| := by rw [hInnerM]
      _ ≤ ‖cLp‖ * ‖p₂‖ := abs_real_inner_le_norm cLp p₂
      _ = Real.sqrt (μ.real univ) * ‖p₂‖ := by rw [hcNorm]
      _ ≤ M * ‖p₂‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have hM₀ : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hqNorm : ‖q‖ ≤ (1 + M * Q) * ‖p₂‖ := calc
    ‖q‖ = ‖p₂ - m • q₁‖ := rfl
    _ ≤ ‖p₂‖ + ‖m • q₁‖ := norm_sub_le _ _
    _ = ‖p₂‖ + |m| * ‖q₁‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p₂‖ + (M * ‖p₂‖) * Q :=
        add_le_add le_rfl (mul_le_mul hmBound hQ (norm_nonneg _) (mul_nonneg hM₀ (norm_nonneg _)))
    _ = (1 + M * Q) * ‖p₂‖ := by ring
  let q₀ : meanZeroL2 U hU := ⟨q, (mem_meanZeroL2_iff hU q).mpr hqMean⟩
  let z : zeroTraceGraph U := B q₀
  have hB₀ : 0 ≤ B₀ := (norm_nonneg B).trans hBNorm
  have hzNorm : ‖z‖ ≤ (B₀ * (1 + M * Q)) * ‖p₂‖ := calc
    ‖z‖ ≤ ‖B‖ * ‖q₀‖ := B.le_opNorm q₀
    _ ≤ B₀ * ((1 + M * Q) * ‖p₂‖) := mul_le_mul hBNorm hqNorm (norm_nonneg _) hB₀
    _ = (B₀ * (1 + M * Q)) * ‖p₂‖ := by ring
  refine ⟨z, ?_, hzNorm, hmBound⟩
  have hZ := pressureTestGradient_divergence_ae z
  have hRq : restrictedDivergence U z = q := hB q₀
  rw [hRq] at hZ
  exact hZ.trans hqCoe

private theorem pressureTest_add_bump_energy {Γ : Type*} [MeasurableSpace Γ] {U : Set Cartesian} {σ : Measure Γ}
    (z : zeroTraceGraph U) {b : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hb : MemLp b 2 (volume.restrict U)) (hD : MemLp D 2 (volume.restrict U))
    (trace_b : Γ → Cartesian) (m E : ℝ)
    (hE : (∫ x in U, gradientDensity (D x)) + (∫ x in U, ‖b x‖ ^ 2) +
      (∫ x, ‖trace_b x‖ ^ 2 ∂σ) ≤ E) :
    (∫ x in U, gradientDensity (pressureTestGradient U z x + m • D x)) +
      (∫ x in U, ‖pressureTestVelocity U z x + m • b x‖ ^ 2) +
      (∫ x, ‖m • trace_b x‖ ^ 2 ∂σ) ≤ 2 * ‖z‖ ^ 2 + 2 * m ^ 2 * E := by
  have hGrad := integral_gradientDensity_add_smul_le (Lp.memLp (pressureTestGradient U z)) hD m
  have hVel := integral_sq_add_smul_le (Lp.memLp (pressureTestVelocity U z)) hb m
  have hTraceEq : (∫ x, ‖m • trace_b x‖ ^ 2 ∂σ) = m ^ 2 * ∫ x, ‖trace_b x‖ ^ 2 ∂σ := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  have hTrace₀ : 0 ≤ ∫ x, ‖trace_b x‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hz : (∫ x in U, gradientDensity (pressureTestGradient U z x)) +
      (∫ x in U, ‖pressureTestVelocity U z x‖ ^ 2) ≤ ‖z‖ ^ 2 :=
    pressureTest_volumeEnergy_le U (z : SobolevJet)
  have hVol := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 2 by norm_num)
  have hBump := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * m ^ 2 by positivity)
  have hTracePos := mul_nonneg (sq_nonneg m) hTrace₀
  rw [hTraceEq]
  nlinarith only [hGrad, hVel, hVol, hBump, hTracePos]

private theorem pressureTest_add_bump_identity {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Cartesian}
    {σ : Measure Γ} {S A D : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F v b : Cartesian → Cartesian} {g trace_b : Γ → Cartesian} (m : ℝ)
    (hS : MemLp S 2 μ) (hA : MemLp A 2 μ) (hD : MemLp D 2 μ)
    (hF : MemLp F 2 μ) (hv : MemLp v 2 μ) (hb : MemLp b 2 μ)
    (hZero : (∫ x, frobeniusPairing (S x) (A x) ∂μ) = ∫ x, ⟪F x, v x⟫_ℝ ∂μ)
    (hBump : (∫ x, frobeniusPairing (S x) (D x) ∂μ) =
      (∫ x, ⟪F x, b x⟫_ℝ ∂μ) + ∫ x, ⟪g x, trace_b x⟫_ℝ ∂σ) :
    (∫ x, frobeniusPairing (S x) (A x + m • D x) ∂μ) =
      (∫ x, ⟪F x, v x + m • b x⟫_ℝ ∂μ) + ∫ x, ⟪g x, m • trace_b x⟫_ℝ ∂σ := by
  rw [integral_frobenius_add_smul hS hA hD, integral_inner_add_smul hF hv hb, hZero, hBump]
  simp only [real_inner_smul_right, integral_const_mul]
  ring

private theorem memLp_const_smul_fast {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} {g : X → F} (hg : MemLp g 2 μ) (m : ℝ) :
    MemLp (fun x => m • g x) 2 μ :=
  ⟨hg.aestronglyMeasurable.const_smul m,
    (eLpNorm_const_smul_le (c := m) (f := g) (p := 2) (μ := μ)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)⟩

private theorem memLp_add_const_smul_fast {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} {f g : X → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (m : ℝ) :
    MemLp (fun x => f x + m • g x) 2 μ :=
  let h1 := memLp_const_smul_fast hg m
  ⟨hf.aestronglyMeasurable.add h1.aestronglyMeasurable,
    (eLpNorm_add_le hf.aestronglyMeasurable h1.aestronglyMeasurable (by norm_num)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, h1.eLpNorm_lt_top⟩)⟩

private theorem pressureL2_of_bump_split {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Cartesian} {σ : Measure Γ} {K m : ℝ} (hK₀ : 0 ≤ K)
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F V b : Cartesian → Cartesian} {D Db : Cartesian → Cartesian →L[ℝ] Cartesian}
    {g trace_b : Γ → Cartesian}
    (hp : MemLp p 2 μ) (hAD : MemLp (fun x => strain (A x)) 2 μ)
    (hΦ : MemLp Φ 2 μ) (hF : MemLp F 2 μ) (hg : MemLp g 2 σ)
    (hV : MemLp V 2 μ) (hD : MemLp D 2 μ) (hb : MemLp b 2 μ) (hDb : MemLp Db 2 μ)
    (hTrace : MemLp trace_b 2 σ)
    (hDiv : ∀ᵐ x ∂μ, divergenceOf (D x + m • Db x) = p x)
    (hEnergy : (∫ x, gradientDensity (D x + m • Db x) ∂μ) + (∫ x, ‖V x + m • b x‖ ^ 2 ∂μ) +
      (∫ q, ‖m • trace_b q‖ ^ 2 ∂σ) ≤ K * ∫ x, p x ^ 2 ∂μ)
    (hZeroId : (∫ x, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (D x) ∂μ) = ∫ x, ⟪F x, V x⟫_ℝ ∂μ)
    (hbTest : (∫ x, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (Db x) ∂μ) =
      (∫ x, ⟪F x, b x⟫_ℝ ∂μ) + ∫ q, ⟪g q, trace_b q⟫_ℝ ∂σ) :
    Real.sqrt (∫ x, p x ^ 2 ∂μ) ≤ Real.sqrt (8 * (K + 1)) *
      (Real.sqrt (∫ x, strainDensity (A x) ∂μ) + Real.sqrt (∫ x, gradientDensity (Φ x) ∂μ) +
        Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) + Real.sqrt (∫ q, ‖g q‖ ^ 2 ∂σ)) := by
  have hStress : MemLp (fun x => stress 1 (p x) (A x) + Φ x) 2 μ :=
    memLp_stress_add_of_strain hp hAD hΦ
  have hFullId : (∫ x, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (D x + m • Db x) ∂μ) =
      (∫ x, ⟪F x, V x + m • b x⟫_ℝ ∂μ) + ∫ q, ⟪g q, m • trace_b q⟫_ℝ ∂σ :=
    pressureTest_add_bump_identity m hStress hD hDb hF hV hb hZeroId hbTest
  exact pressureL2_le_of_full_divergence_lift hK₀ hp hAD hΦ
    (memLp_add_const_smul_fast hD hDb m) hF (memLp_add_const_smul_fast hV hb m) hg
    (memLp_const_smul_fast hTrace m) hDiv hEnergy hFullId

private theorem pressureL2_le_of_meanZero_and_bump {Γ : Type*} [MeasurableSpace Γ]
    {U : Set Cartesian} (hU : IsBounded U) {σ : Measure Γ} {B₀ M Q E : ℝ}
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F b : Cartesian → Cartesian} {g trace_b : Γ → Cartesian}
    (hp : MemLp p 2 (volume.restrict U)) (hAD : MemLp (fun x => strain (A x)) 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U)) (hg : MemLp g 2 σ)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : ScalarLp U)) (hBNorm : ‖B‖ ≤ B₀)
    (hM : Real.sqrt (((volume : Measure Cartesian).restrict U).real univ) ≤ M)
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U))
    (hTrace' : MemLp trace_b 2 σ)
    (hBumpMean : (∫ x in U, divergenceOf (fderiv ℝ b x)) = 1)
    (hQBound : ‖divergenceLp U (hDb.toLp (fderiv ℝ b))‖ ≤ Q)
    (hEBound : (∫ x in U, gradientDensity (fderiv ℝ b x)) + (∫ x in U, ‖b x‖ ^ 2) +
      (∫ x, ‖trace_b x‖ ^ 2 ∂σ) ≤ E)
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ u x)) =
        ∫ x in U, ⟪F x, u x⟫_ℝ)
    (hbTest : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ b x)) =
      (∫ x in U, ⟪F x, b x⟫_ℝ) + ∫ x, ⟪g x, trace_b x⟫_ℝ ∂σ) :
    Real.sqrt (∫ x in U, p x ^ 2) ≤
      Real.sqrt (8 * ((2 * (B₀ * (1 + M * Q)) ^ 2 + 2 * M ^ 2 * E) + 1)) *
        (Real.sqrt (∫ x in U, strainDensity (A x)) + Real.sqrt (∫ x in U, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in U, ‖F x‖ ^ 2) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂σ)) := by
  let q₁ := divergenceLp U (hDb.toLp (fderiv ℝ b))
  let m := ∫ x in U, p x
  let p₂ : ScalarLp U := hp.toLp p
  have hq₁Mean : (∫ x in U, q₁ x) = 1 :=
    (integral_congr_ae (bumpDivergence_coeFn U hDb)).trans hBumpMean
  obtain ⟨z, hzDiv, hzNorm, hmBound⟩ :=
    exists_meanZero_pressureTest hU hp q₁ hq₁Mean B hB hBNorm hM hQBound
  let V := pressureTestVelocity U z
  let D := pressureTestGradient U z
  have hDiv : ∀ᵐ x ∂volume.restrict U, divergenceOf (D x + m • fderiv ℝ b x) = p x := by
    filter_upwards [hzDiv, bumpDivergence_coeFn U hDb] with x hx hBumpX
    rw [divergence_add_smul, hx, hBumpX, sub_add_cancel]
  have hpSq : ‖p₂‖ ^ 2 = ∫ x in U, p x ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_toLp_eq_integral hp
  have hzSq : ‖z‖ ^ 2 ≤ (B₀ * (1 + M * Q)) ^ 2 * ‖p₂‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hzNorm 2
  have hmSq : m ^ 2 ≤ M ^ 2 * ‖p₂‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hmBound 2
  let K := 2 * (B₀ * (1 + M * Q)) ^ 2 + 2 * M ^ 2 * E
  have hGrad₀ : 0 ≤ ∫ x in U, gradientDensity (fderiv ℝ b x) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVel₀ : 0 ≤ ∫ x in U, ‖b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hTr₀ : 0 ≤ ∫ q, ‖trace_b q‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hE₀ : 0 ≤ E := (add_nonneg (add_nonneg hGrad₀ hVel₀) hTr₀).trans hEBound
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hScaled : 2 * ‖z‖ ^ 2 + 2 * m ^ 2 * E ≤ K * ∫ x in U, p x ^ 2 := by
    rw [← hpSq, show 2 * m ^ 2 * E = (2 * E) * m ^ 2 by ring]
    calc
      _ ≤ 2 * ((B₀ * (1 + M * Q)) ^ 2 * ‖p₂‖ ^ 2) + (2 * E) * (M ^ 2 * ‖p₂‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hzSq (by norm_num))
          (mul_le_mul_of_nonneg_left hmSq (by positivity))
      _ = K * ‖p₂‖ ^ 2 := by dsimp only [K]; ring
  have hEnergy : (∫ x in U, gradientDensity (D x + m • fderiv ℝ b x)) +
      (∫ x in U, ‖V x + m • b x‖ ^ 2) + (∫ q, ‖m • trace_b q‖ ^ 2 ∂σ) ≤ K * ∫ x in U, p x ^ 2 :=
    (pressureTest_add_bump_energy z hb hDb trace_b m E hEBound).trans hScaled
  have hZeroId : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (D x)) =
      ∫ x in U, ⟪F x, V x⟫_ℝ :=
    pressure_test_identity_zeroTraceGraph hp hAD hΦ hF hTests z
  exact pressureL2_of_bump_split hK₀ hp hAD hΦ hF hg (Lp.memLp V) (Lp.memLp D) hb hDb hTrace'
    hDiv hEnergy hZeroId hbTest

/-- Uniform inhomogeneous pressure bound on `unitSlab h 1` (`\eqref{el:pressure}`). -/
theorem exists_uniform_unitSlab_pressure :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 20) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ 1 / 20) →
      ∀ {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
        {F : Cartesian → Cartesian} {g : Real.Angle → ℝ → Cartesian},
      MemLp p 2 (volume.restrict (unitSlab h 1)) →
      MemLp A 2 (volume.restrict (unitSlab h 1)) →
      MemLp Φ 2 (volume.restrict (unitSlab h 1)) →
      MemLp F 2 (volume.restrict (unitSlab h 1)) →
      MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1) →
      (∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → EndSupportedTest v →
        SlabWeakIdentity h 1 (fun x => stress 1 (p x) (A x)) Φ F g v) →
      Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) ≤ C *
        (Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) +
          Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
          Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1)) := by
  obtain ⟨B₀, hB₀, hInverse⟩ := exists_uniform_meanZeroGraphSlabLift (1 / 20) (by norm_num)
  obtain ⟨H, W, hH₀, hW₀, hMeanLift⟩ := exists_uniform_unitSlab_meanLift (1 / 20) (by norm_num)
  let S₀ := unitSlab (fun _ => (11 / 10 : ℝ)) 1
  let M := Real.sqrt ((volume : Measure Cartesian).real S₀)
  let area := 2 * Real.pi * (11 / 10) * Real.sqrt (1 + (1 / 20 : ℝ) ^ 2)
  let Q := 3 * H
  let E := 3 * H ^ 2 + area * 2 * W ^ 2
  let C := Real.sqrt (8 * ((2 * (B₀ * (1 + M * Q)) ^ 2 + 2 * M ^ 2 * E) + 1))
  have hArea : 0 ≤ area := by dsimp only [area]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h hh hPos hHeight hSlope hCurv p A Φ F g hp hA hΦ hF hg hWeak
  let S := unitSlab h 1
  let μ := (volume : Measure Cartesian).restrict S
  let σ := lateralMeasure h 1
  let G (q : ℝ × Real.Angle) := g q.2 q.1
  let T (x : Cartesian) := stress 1 (p x) (A x)
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hS₀ : IsBounded S₀ := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  have hSub : S ⊆ S₀ := fun _ hx => ⟨hx.1, hx.2.trans_le (hHeight _ (abs_lt.mp hx.1)).2⟩
  have hM : Real.sqrt (μ.real univ) ≤ M := by
    simp only [M, μ, measureReal_def, Measure.restrict_apply_univ]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hS₀.measure_lt_top.ne (measure_mono hSub))
  have hT : MemLp T 2 μ := memLp_stress hA hp
  have hAD : MemLp (fun x => strain (A x)) 2 μ := memLp_strain hA
  have hTests (v : Cartesian → Cartesian) (hv : ContDiff ℝ 1 v) (hvK : HasCompactSupport v)
      (hvU : tsupport v ⊆ S) :
      (∫ x in S, frobeniusPairing (T x + Φ x) (fderiv ℝ v x)) = ∫ x in S, ⟪F x, v x⟫_ℝ := by
    have hDv : MemLp (fderiv ℝ v) 2 μ :=
      (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvK.fderiv ℝ)
    have hLaw := combine_slabWeakIdentity hT hΦ hDv (hWeak v hv (endSupportedTest_of_compact hvK hvU))
    rw [lateralPairing_eq_zero_of_compact hPos hvU, add_zero] at hLaw
    exact hLaw
  obtain ⟨hBounded, B, hRight, hBNorm⟩ := hInverse hh hPos hHeight hSlope hCurv
  obtain ⟨ζ, _, _, _, hbReg, hbEnd, hbWall, hb, hDb, hbNorm, hbMean⟩ :=
    hMeanLift h hh₁ hPos hHeight hSlope
  let b := bumpLift h ζ
  let trace_b (q : ℝ × Real.Angle) := b (wallPoint h q.2 q.1)
  have hAxial : EndSupportedTest b := by
    refine ⟨Icc (-(1 / 8 : ℝ)) (1 / 8), isCompact_Icc, ?_, hbEnd⟩
    intro z hz
    exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hRadius : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 ≤ h z := fun z _ => (hPos z).le
  have hAreaBound : ∀ z ∈ Ioo (-1 : ℝ) 1, lateralAreaDensity h z ≤ area :=
    fun z hz => lateralAreaDensity_le (hPos z).le (hHeight z hz).2 (by norm_num) (hSlope z hz)
  obtain ⟨hTrace, hTraceEnergy⟩ := wallTrace_energy_le_of_bound (by norm_num : (0 : ℝ) ≤ 1)
    hArea hW₀ hh.continuous hRadius hAreaBound hbReg.continuous hbWall
  have hTrace' : MemLp trace_b 2 σ := hTrace
  have hWallI : Integrable (fun q : ℝ × Real.Angle => ⟪trace_b q, G q⟫_ℝ) σ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hTrace'.toLp trace_b) (hg.toLp G)).congr ?_
    filter_upwards [hTrace'.coeFn_toLp, hg.coeFn_toLp] with q hbq hgq
    rw [hbq, hgq]
  have hWall := integral_lateralMeasure_pairing (a := 1) (v := b) (G := g)
    (aemeasurable_lateralAreaDensity hh₁.contDiffOn) hRadius hWallI
  have hbTest : (∫ x in S, frobeniusPairing (T x + Φ x) (fderiv ℝ b x)) =
      (∫ x in S, ⟪F x, b x⟫_ℝ) + ∫ q, ⟪G q, trace_b q⟫_ℝ ∂σ := by
    have hLaw := combine_slabWeakIdentity hT hΦ hDb (hWeak b hbReg hAxial)
    rw [← hWall] at hLaw
    simpa only [real_inner_comm] using hLaw
  have hbMean' : (∫ x in S, divergenceOf (fderiv ℝ b x)) = 1 :=
    (integral_congr_ae (bumpDivergence_coeFn S hDb)).symm.trans hbMean
  have hQBound : ‖divergenceLp S (hDb.toLp (fderiv ℝ b))‖ ≤ Q := by
    have hDNorm : ‖hDb.toLp (fderiv ℝ b)‖ ≤ H :=
      (le_add_of_nonneg_left (norm_nonneg (hb.toLp b))).trans hbNorm
    exact (divergenceLp_norm_le_three S _).trans (mul_le_mul_of_nonneg_left hDNorm (by norm_num))
  have hEBound : (∫ x in S, gradientDensity (fderiv ℝ b x)) + (∫ x in S, ‖b x‖ ^ 2) +
      (∫ q, ‖trace_b q‖ ^ 2 ∂σ) ≤ E := by
    have hVolume := (bump_volumeEnergy_le S hb hDb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hbNorm 2)
        (by norm_num : (0 : ℝ) ≤ 3))
    have hTraceBound : (∫ q, ‖trace_b q‖ ^ 2 ∂σ) ≤ area * 2 * W ^ 2 := by
      simpa only [trace_b, b, σ, mul_one] using hTraceEnergy
    exact add_le_add hVolume hTraceBound
  exact pressureL2_le_of_meanZero_and_bump hBounded hp hAD hΦ hF hg B hRight hBNorm hM
    hb hDb hTrace' hbMean' hQBound hEBound hTests hbTest

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def rayPoint (h : ℝ → ℝ) (θ : Real.Angle) (z s : ℝ) : Cartesian :=
  wallPoint (fun _ => s * h z) θ z

private def radialUnitVec (θ : Real.Angle) : Cartesian :=
  WithLp.toLp 2 ![θ.cos, θ.sin, 0]

private theorem norm_radialUnitVec (θ : Real.Angle) : ‖radialUnitVec θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [radialUnitVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Real.Angle.cos_sq_add_sin_sq]

private theorem rayPoint_eq_affine (h : ℝ → ℝ) (θ : Real.Angle) (z s : ℝ) :
    rayPoint h θ z s = (s * h z) • radialUnitVec θ + WithLp.toLp 2 ![0, 0, z] := by
  rw [rayPoint, wallPoint_eq]
  ext i
  fin_cases i
  · simp [radialUnitVec]
  · simp [radialUnitVec]
  · simp [radialUnitVec]

private theorem rayPoint_one (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    rayPoint h θ z 1 = wallPoint h θ z := by
  simp [rayPoint, wallPoint_eq]

private theorem continuous_rayPoint (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    Continuous (rayPoint h θ z) := by
  have hAff : rayPoint h θ z = fun s => (s * h z) • radialUnitVec θ + WithLp.toLp 2 ![0, 0, z] :=
    funext (rayPoint_eq_affine h θ z)
  rw [hAff]
  exact ((continuous_id.mul continuous_const).smul continuous_const).add continuous_const

private theorem hasDerivAt_rayPoint (h : ℝ → ℝ) (θ : Real.Angle) (z s : ℝ) :
    HasDerivAt (rayPoint h θ z) (h z • radialUnitVec θ) s := by
  have hAff : rayPoint h θ z = fun t => (t * h z) • radialUnitVec θ + WithLp.toLp 2 ![0, 0, z] :=
    funext (rayPoint_eq_affine h θ z)
  rw [hAff]
  have hd : HasDerivAt (fun t : ℝ => t * h z) (1 * h z) s := (hasDerivAt_id s).mul_const (h z)
  rw [one_mul] at hd
  exact (hd.smul_const (radialUnitVec θ)).add_const _

private theorem rayPoint_mem_unitSlab {h : ℝ → ℝ} {θ : Real.Angle} {z s : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hh : 0 < h z) (hs : s ∈ Ico (0 : ℝ) 1) :
    rayPoint h θ z s ∈ unitSlab h 1 := by
  rw [rayPoint, wallPoint_eq]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_two]
    exact abs_lt.mpr hz
  · have hNorm : ‖transversePart (WithLp.toLp 2 ![s * h z * θ.cos, s * h z * θ.sin, z])‖ =
        |s| * h z := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg s) hh.le)).mp
      simp only [transversePart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        (s * h z * θ.cos) ^ 2 + (s * h z * θ.sin) ^ 2 =
            (s * h z) ^ 2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
        _ = (|s| * h z) ^ 2 := by
            rw [Real.Angle.cos_sq_add_sin_sq, mul_one, mul_pow, mul_pow, sq_abs]
    rw [hNorm, abs_of_nonneg hs.1]
    change _ < h z
    nlinarith [hs.2]

private theorem rayPoint_mem_closure {h : ℝ → ℝ} {θ : Real.Angle} {z s : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hh : 0 < h z) (hs : s ∈ Icc (0 : ℝ) 1) :
    rayPoint h θ z s ∈ closure (unitSlab h 1) := by
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · exact subset_closure (rayPoint_mem_unitSlab hz hh ⟨hs.1, hlt⟩)
  · have hLim : Tendsto (fun n : ℕ => rayPoint h θ z (1 - 1 / ((n : ℝ) + 2))) atTop
        (𝓝 (rayPoint h θ z 1)) := by
      have hInv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hInv2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        refine (hInv.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      have hSub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hInv2
      exact (continuous_rayPoint h θ z).continuousAt.tendsto.comp hSub
    refine mem_closure_of_tendsto hLim (Eventually.of_forall fun n => ?_)
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    exact rayPoint_mem_unitSlab hz hh ⟨h0, h1⟩

private theorem radialLift_eq_rayPoint (h : ℝ → ℝ) (q : RadialParameter) :
    radialLift h q = rayPoint h (q.1.1 : Real.Angle) q.1.2 q.2 := by
  rw [radialLift, rayPoint, wallPoint_eq]
  ext i
  fin_cases i
  · change q.2 * h q.1.2 * Real.cos q.1.1 = q.2 * h q.1.2 * (q.1.1 : Real.Angle).cos
    rw [Real.Angle.cos_coe]
  · change q.2 * h q.1.2 * Real.sin q.1.1 = q.2 * h q.1.2 * (q.1.1 : Real.Angle).sin
    rw [Real.Angle.sin_coe]
  · rfl

private theorem volumeCut_eq_unitSlab (h : ℝ → ℝ) :
    volumeCut h (Ioo (-1 : ℝ) 1) = unitSlab h 1 := by
  ext x
  change (x 2 ∈ Ioo (-1 : ℝ) 1 ∧ ‖transversePart x‖ < h (x 2)) ↔
    (|x 2| < 1 ∧ ‖transversePart x‖ < h (x 2))
  rw [abs_lt, mem_Ioo]

private theorem addCircle_integral_angle (f : Real.Angle → ℝ) :
    (2 * Real.pi) * ∫ θ : Real.Angle, f θ ∂angleHaar =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f (θ : Real.Angle) := by
  let g : AddCircle (2 * Real.pi) → ℝ := f
  have h1 : ∫ θ : Real.Angle, f θ ∂angleHaar =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), g (θ : AddCircle (2 * Real.pi)) := by
    change ∫ θ : AddCircle (2 * Real.pi), g θ ∂AddCircle.haarAddCircle = _
    rw [AddCircle.integral_haarAddCircle, AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g]
  rw [h1, smul_eq_mul, zero_add, intervalIntegral.integral_of_le (by positivity)]
  field_simp [Real.pi_ne_zero]
  rfl

private theorem unitSlab_fiber_trace_le {h : ℝ → ℝ} {w : Cartesian → Cartesian} {Cw M : ℝ}
    (hOpen : IsOpen (unitSlab h 1)) (hPos : ∀ z, 0 < h z)
    (hwCont : ContinuousOn w (closure (unitSlab h 1)))
    (hwDiff : ContDiffOn ℝ 1 w (unitSlab h 1))
    (hCw : ∀ x ∈ closure (unitSlab h 1), ‖w x‖ ≤ Cw)
    (hGrad : ∀ x ∈ unitSlab h 1, ‖fderiv ℝ w x‖ ≤ M)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) (θ : Real.Angle) :
    ‖w (wallPoint h θ z)‖ ^ 2 ≤
      (2 + h z) * (∫ s in Ioo (0 : ℝ) 1, s * ‖w (rayPoint h θ z s)‖ ^ 2) +
        h z * (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (rayPoint h θ z s))) := by
  let φ := rayPoint h θ z
  let g : ℝ → ℝ := fun s => s ^ 2 * ‖w (φ s)‖ ^ 2
  let g' : ℝ → ℝ := fun s =>
    2 * s * ‖w (φ s)‖ ^ 2 + s ^ 2 * (2 * ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ)
  have hφCont : Continuous φ := continuous_rayPoint h θ z
  have hgCont : ContinuousOn g (Icc 0 1) := by
    refine (continuous_pow 2).continuousOn.mul ?_
    exact (hwCont.comp hφCont.continuousOn fun s hs => rayPoint_mem_closure hz (hPos z) hs).norm.pow 2
  have hgDeriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have hsMem : φ s ∈ unitSlab h 1 := rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
    have hwF : HasFDerivAt w (fderiv ℝ w (φ s)) (φ s) :=
      ((hwDiff.differentiableOn one_ne_zero).differentiableAt (hOpen.mem_nhds hsMem)).hasFDerivAt
    have hComp : HasDerivAt (fun t => w (φ t)) (fderiv ℝ w (φ s) (h z • radialUnitVec θ)) s :=
      hwF.comp_hasDerivAt s (hasDerivAt_rayPoint h θ z s)
    have hNorm : HasDerivAt (fun t => ‖w (φ t)‖ ^ 2)
        (2 * ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ) s := by
      have hIn := hComp.inner ℝ hComp
      have hFunEq : (fun t => ‖w (φ t)‖ ^ 2) = fun t => ⟪w (φ t), w (φ t)⟫_ℝ :=
        funext fun t => (real_inner_self_eq_norm_sq _).symm
      rw [hFunEq]
      refine hIn.congr_deriv ?_
      rw [real_inner_comm (fderiv ℝ w (φ s) (h z • radialUnitVec θ)) (w (φ s))]
      ring
    have hSq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1) * 1) s :=
      (hasDerivAt_id s).pow 2
    simp only [Nat.reduceSub, pow_one, mul_one] at hSq
    exact (hSq.mul hNorm).congr_deriv (by dsimp only [g'])
  have hCw₀ : 0 ≤ Cw :=
    (norm_nonneg _).trans (hCw _ (rayPoint_mem_closure (θ := θ) hz (hPos z) ⟨le_rfl, zero_le_one⟩))
  have hM₀ : 0 ≤ M := by
    obtain h0 := rayPoint_mem_unitSlab (θ := θ) hz (hPos z) ⟨le_rfl, zero_lt_one⟩
    exact (norm_nonneg _).trans (hGrad _ h0)
  have hFDerivCont : ContinuousOn (fun s => fderiv ℝ w (φ s)) (Ioo 0 1) :=
    (hwDiff.continuousOn_fderiv_of_isOpen hOpen le_rfl).comp hφCont.continuousOn
      fun s hs => rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
  have hwIooCont : ContinuousOn (fun s => w (φ s)) (Ioo 0 1) :=
    hwCont.comp hφCont.continuousOn fun s hs => rayPoint_mem_closure hz (hPos z) (Ioo_subset_Icc_self hs)
  have hg'Cont : ContinuousOn g' (Ioo 0 1) := by
    have h1 : ContinuousOn (fun s => 2 * s * ‖w (φ s)‖ ^ 2) (Ioo 0 1) :=
      (continuousOn_const.mul continuousOn_id).mul (hwIooCont.norm.pow 2)
    have h2 : ContinuousOn (fun s =>
        s ^ 2 * (2 * ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ)) (Ioo 0 1) := by
      refine (continuousOn_id.pow 2).mul (continuousOn_const.mul (hwIooCont.inner ?_))
      exact hFDerivCont.clm_apply continuousOn_const
    exact h1.add h2
  have hg'Bound : ∀ s ∈ Ioo (0 : ℝ) 1, ‖g' s‖ ≤ 2 * Cw ^ 2 + 2 * h z * Cw * M := by
    intro s hs
    have hsMem : φ s ∈ unitSlab h 1 := rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
    have hsCl : φ s ∈ closure (unitSlab h 1) := subset_closure hsMem
    have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2.le
    have hsSq : |s ^ 2| ≤ 1 := by rw [abs_pow, abs_of_pos hs.1]; nlinarith [hs.1, hs.2]
    have hIn : |⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ| ≤ Cw * (h z * M) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hCw _ hsCl) ?_ (norm_nonneg _) hCw₀)
      rw [map_smul, norm_smul, Real.norm_of_nonneg (hPos z).le]
      refine mul_le_mul_of_nonneg_left ?_ (hPos z).le
      exact ((fderiv ℝ w (φ s)).le_opNorm _).trans_eq
        (by rw [norm_radialUnitVec θ, mul_one]) |>.trans (hGrad _ hsMem)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have hT1 : |2 * s * ‖w (φ s)‖ ^ 2| ≤ 2 * Cw ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs.1,
        abs_of_nonneg (sq_nonneg _)]
      have hWsq : ‖w (φ s)‖ ^ 2 ≤ Cw ^ 2 := (sq_le_sq₀ (norm_nonneg _) hCw₀).mpr (hCw _ hsCl)
      nlinarith [hs.1, hs.2, sq_nonneg ‖w (φ s)‖]
    have hT2 : |s ^ 2 * (2 * ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ)| ≤
        2 * h z * Cw * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2In : 2 * |⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ| ≤ 2 * h z * Cw * M := by
        linarith
      exact (mul_le_mul hsSq h2In (by positivity) zero_le_one).trans_eq (one_mul _)
    linarith
  have hg'Int : IntervalIntegrable g' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hMeas : AEStronglyMeasurable g' (volume.restrict (Ioo 0 1)) :=
      hg'Cont.aestronglyMeasurable measurableSet_Ioo
    have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    have hIntIoo : IntegrableOn g' (Ioo 0 1) volume :=
      (MemLp.of_bound hMeas (2 * Cw ^ 2 + 2 * h z * Cw * M)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hg'Bound s hs)).integrable le_rfl
    exact hIntIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hgCont hgDeriv hg'Int
  have hg1 : g 1 = ‖w (wallPoint h θ z)‖ ^ 2 := by
    simp only [g, one_pow, one_mul, φ, rayPoint_one]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg1, hg0, sub_zero] at hFTC
  have hWMeas : AEStronglyMeasurable (fun s => s * ‖w (φ s)‖ ^ 2) (volume.restrict (Ioo 0 1)) :=
    (continuousOn_id.mul (hwIooCont.norm.pow 2)).aestronglyMeasurable measurableSet_Ioo
  have hGMeas : AEStronglyMeasurable (fun s => s * gradientDensity (fderiv ℝ w (φ s)))
      (volume.restrict (Ioo 0 1)) := by
    refine (continuousOn_id.mul ?_).aestronglyMeasurable measurableSet_Ioo
    unfold gradientDensity
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      (hFDerivCont.clm_apply continuousOn_const).norm.pow 2
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hWInt : IntegrableOn (fun s => s * ‖w (φ s)‖ ^ 2) (Ioo 0 1) volume := by
    refine (MemLp.of_bound hWMeas (Cw ^ 2)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)).integrable le_rfl
    have hsMem : φ s ∈ closure (unitSlab h 1) := rayPoint_mem_closure hz (hPos z) (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1, abs_of_nonneg (sq_nonneg _)]
    have hWsq : ‖w (φ s)‖ ^ 2 ≤ Cw ^ 2 := (sq_le_sq₀ (norm_nonneg _) hCw₀).mpr (hCw _ hsMem)
    nlinarith [hs.1, hs.2, sq_nonneg ‖w (φ s)‖]
  have hGInt : IntegrableOn (fun s => s * gradientDensity (fderiv ℝ w (φ s))) (Ioo 0 1) volume := by
    refine (MemLp.of_bound hGMeas (3 * M ^ 2)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)).integrable le_rfl
    have hsMem : φ s ∈ unitSlab h 1 := rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
    have hGD0 : 0 ≤ gradientDensity (fderiv ℝ w (φ s)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGD : gradientDensity (fderiv ℝ w (φ s)) ≤ 3 * M ^ 2 :=
      (gradientDensity_le_three_opNorm_sq _).trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM₀).mpr (hGrad _ hsMem)) (by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1, abs_of_nonneg hGD0]
    nlinarith [hs.1, hs.2]
  have hg'Ioo : IntegrableOn g' (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg'Int).congr_set_ae Ioo_ae_eq_Ioc
  have hPoint : ∀ s ∈ Ioo (0 : ℝ) 1, g' s ≤
      (2 + h z) * (s * ‖w (φ s)‖ ^ 2) + h z * (s * gradientDensity (fderiv ℝ w (φ s))) := by
    intro s hs
    have hsMem : φ s ∈ unitSlab h 1 := rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
    have hInner : ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ ≤
        h z * (‖w (φ s)‖ * ‖fderiv ℝ w (φ s)‖) := by
      have hOp : ‖fderiv ℝ w (φ s) (radialUnitVec θ)‖ ≤ ‖fderiv ℝ w (φ s)‖ :=
        ((fderiv ℝ w (φ s)).le_opNorm _).trans_eq (by rw [norm_radialUnitVec θ, mul_one])
      calc
        ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ
          ≤ ‖w (φ s)‖ * ‖fderiv ℝ w (φ s) (h z • radialUnitVec θ)‖ := real_inner_le_norm _ _
        _ = ‖w (φ s)‖ * (h z * ‖fderiv ℝ w (φ s) (radialUnitVec θ)‖) := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg (hPos z).le]
        _ ≤ ‖w (φ s)‖ * (h z * ‖fderiv ℝ w (φ s)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOp (hPos z).le) (norm_nonneg _)
        _ = h z * (‖w (φ s)‖ * ‖fderiv ℝ w (φ s)‖) := by ring
    have hAM : 2 * (‖w (φ s)‖ * ‖fderiv ℝ w (φ s)‖) ≤
        ‖w (φ s)‖ ^ 2 + ‖fderiv ℝ w (φ s)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w (φ s)‖ - ‖fderiv ℝ w (φ s)‖)]
    have hS2 : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
    have hNonIn : 0 ≤ ‖w (φ s)‖ ^ 2 + ‖fderiv ℝ w (φ s)‖ ^ 2 := by positivity
    have hOpGD : ‖fderiv ℝ w (φ s)‖ ^ 2 ≤ gradientDensity (fderiv ℝ w (φ s)) :=
      opNorm_sq_le_gradientDensity _
    dsimp only [g']
    calc
      2 * s * ‖w (φ s)‖ ^ 2 + s ^ 2 * (2 * ⟪w (φ s), fderiv ℝ w (φ s) (h z • radialUnitVec θ)⟫_ℝ)
        ≤ 2 * s * ‖w (φ s)‖ ^ 2 + s ^ 2 * (h z * (‖w (φ s)‖ ^ 2 + ‖fderiv ℝ w (φ s)‖ ^ 2)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
          nlinarith [hPos z, hInner, hAM]
      _ ≤ 2 * s * ‖w (φ s)‖ ^ 2 + s * (h z * (‖w (φ s)‖ ^ 2 + ‖fderiv ℝ w (φ s)‖ ^ 2)) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hS2 (mul_nonneg (hPos z).le hNonIn))
      _ ≤ 2 * s * ‖w (φ s)‖ ^ 2 + s * (h z * (‖w (φ s)‖ ^ 2 + gradientDensity (fderiv ℝ w (φ s)))) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hOpGD) (hPos z).le) hs.1.le)
      _ = (2 + h z) * (s * ‖w (φ s)‖ ^ 2) + h z * (s * gradientDensity (fderiv ℝ w (φ s))) := by ring
  calc
    ‖w (wallPoint h θ z)‖ ^ 2 = ∫ s in (0 : ℝ)..1, g' s := hFTC.symm
    _ = ∫ s in Ioo (0 : ℝ) 1, g' s := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    _ ≤ ∫ s in Ioo (0 : ℝ) 1,
          ((2 + h z) * (s * ‖w (φ s)‖ ^ 2) + h z * (s * gradientDensity (fderiv ℝ w (φ s)))) :=
        setIntegral_mono_on hg'Ioo (show IntegrableOn (fun s =>
          (2 + h z) * (s * ‖w (φ s)‖ ^ 2) + h z * (s * gradientDensity (fderiv ℝ w (φ s))))
          (Ioo 0 1) volume from (hWInt.const_mul (2 + h z)).add (hGInt.const_mul (h z)))
          measurableSet_Ioo hPoint
    _ = (2 + h z) * (∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2) +
          h z * (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s))) := by
        rw [integral_add (hWInt.const_mul _) (hGInt.const_mul _), integral_const_mul, integral_const_mul]

/-- Uniform `H¹`-to-lateral trace estimate on `unitSlab h 1` for `C¹` fields. -/
theorem unitSlab_lateral_trace_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z)
    (hBounds : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 20)
    {w : Cartesian → Cartesian}
    (hwCont : ContinuousOn w (closure (unitSlab h 1)))
    (hwDiff : ContDiffOn ℝ 1 w (unitSlab h 1))
    (hGrad : ∃ M : ℝ, ∀ x ∈ unitSlab h 1, ‖fderiv ℝ w x‖ ≤ M) :
    ∫ q : ℝ × Real.Angle, ‖w (wallPoint h q.2 q.1)‖ ^ 2 ∂lateralMeasure h 1 ≤
      4 * ∫ x in unitSlab h 1, (‖w x‖ ^ 2 + gradientDensity (fderiv ℝ w x)) := by
  let S := unitSlab h 1
  have hOpen : IsOpen S := isOpen_unitSlab fun _ _ => hh.continuous.continuousAt
  have hBounded : Bornology.IsBounded S :=
    isBounded_unitSlab (by norm_num) fun z hz => (hBounds z hz).2
  have hCompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hBounded.closure
  obtain ⟨Cw₀, hCw₀⟩ := hCompact.exists_bound_of_continuousOn hwCont
  let Cw := max Cw₀ 0
  have hCw : ∀ x ∈ closure S, ‖w x‖ ≤ Cw := fun x hx => (hCw₀ x hx).trans (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := hGrad
  let M := max M₀ 0
  have hGrad' : ∀ x ∈ S, ‖fderiv ℝ w x‖ ≤ M := fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  have hCwnn : 0 ≤ Cw := le_max_right _ _
  let F : Cartesian → ℝ := fun x => ‖w x‖ ^ 2 + gradientDensity (fderiv ℝ w x)
  have hFCont : ContinuousOn F S := by
    have hwS : ContinuousOn w S := hwCont.mono subset_closure
    have hDfS : ContinuousOn (fderiv ℝ w) S := hwDiff.continuousOn_fderiv_of_isOpen hOpen le_rfl
    refine (hwS.norm.pow 2).add ?_
    unfold gradientDensity
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      (hDfS.clm_apply continuousOn_const).norm.pow 2
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hFInt : Integrable F (volume.restrict S) := by
    refine (MemLp.of_bound (hFCont.aestronglyMeasurable hOpen.measurableSet) (Cw ^ 2 + 3 * M ^ 2)
      ((ae_restrict_mem hOpen.measurableSet).mono fun x hx => ?_)).integrable le_rfl
    have hGD0 : 0 ≤ gradientDensity (fderiv ℝ w x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF0 : 0 ≤ F x := add_nonneg (sq_nonneg _) hGD0
    have hWsq : ‖w x‖ ^ 2 ≤ Cw ^ 2 := (sq_le_sq₀ (norm_nonneg _) hCwnn).mpr (hCw x (subset_closure hx))
    have hGD : gradientDensity (fderiv ℝ w x) ≤ 3 * M ^ 2 :=
      (gradientDensity_le_three_opNorm_sq _).trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hMnn).mpr (hGrad' x hx)) (by norm_num))
    rw [Real.norm_of_nonneg hF0]
    exact add_le_add hWsq hGD
  let μBase := radialBaseMeasure h (Ioo (-1 : ℝ) 1)
  let μProd := μBase.prod unitRadialMeasure
  have hMP : MeasurePreserving (radialLift h) μProd (volume.restrict S) := by
    have hMP0 := measurePreserving_radialLift (J := Ioo (-1 : ℝ) 1) (hh.of_le (by norm_num))
      hPos measurableSet_Ioo
    rwa [volumeCut_eq_unitSlab] at hMP0
  have hGInt : Integrable (fun q => F (radialLift h q)) μProd :=
    hMP.integrable_comp_of_integrable hFInt
  have hVolEq : ∫ x in S, F x = ∫ q, F (radialLift h q) ∂μProd := by
    rw [← hMP.map_eq]
    exact integral_map hMP.measurable.aemeasurable
      (by rw [hMP.map_eq]; exact hFInt.aestronglyMeasurable)
  have hBaseFin : IsFiniteMeasure μBase := by
    have hWFin : (wallParameterMeasure (Ioo (-1 : ℝ) 1)) univ < (⊤ : ℝ≥0∞) := by
      unfold wallParameterMeasure
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]
      have hV1 : volume (Ioc (0 : ℝ) (2 * Real.pi)) < (⊤ : ℝ≥0∞) := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hV2 : volume (Ioo (-1 : ℝ) 1) < (⊤ : ℝ≥0∞) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top hV1 hV2
    have hAe : ∀ᵐ p ∂wallParameterMeasure (Ioo (-1 : ℝ) 1), h p.2 ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
      have hZero : (volume.restrict (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
      have hZ : ∀ᵐ p : ℝ × ℝ ∂wallParameterMeasure (Ioo (-1 : ℝ) 1), p.2 ∈ Ioo (-1 : ℝ) 1 := by
        rw [ae_iff, show {p : ℝ × ℝ | ¬ p.2 ∈ Ioo (-1 : ℝ) 1} = univ ×ˢ (Ioo (-1 : ℝ) 1)ᶜ by ext p; simp,
          wallParameterMeasure, Measure.prod_prod, hZero, mul_zero]
      exact hZ.mono fun p hp =>
        (sq_le_sq₀ (hPos _).le (by norm_num)).mpr (hBounds p.2 hp).2
    refine ⟨?_⟩
    change (wallParameterMeasure (Ioo (-1 : ℝ) 1)).withDensity (fun p => ENNReal.ofReal (h p.2 ^ 2)) univ < (⊤ : ℝ≥0∞)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine (lintegral_mono_ae (hAe.mono fun p hp => ENNReal.ofReal_le_ofReal hp)).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWFin
  have hRadFin : IsFiniteMeasure unitRadialMeasure := by
    refine ⟨?_⟩
    change (volume.restrict (Ioc (0 : ℝ) 1)).withDensity ENNReal.ofReal univ < (⊤ : ℝ≥0∞)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hAeIoc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ≤ 1 :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => hs.2
    refine (lintegral_mono_ae (hAeIoc.mono fun s hs => ENNReal.ofReal_le_ofReal hs)).trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    have hV : volume (Ioc (0 : ℝ) 1) < (⊤ : ℝ≥0∞) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
  have hProd : ∫ q, F (radialLift h q) ∂μProd =
      ∫ p, (∫ s, F (radialLift h (p, s)) ∂unitRadialMeasure) ∂μBase :=
    integral_prod (fun q => F (radialLift h q)) hGInt
  have hInner (p : WallParameter) :
      (∫ s, F (radialLift h (p, s)) ∂unitRadialMeasure) =
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s) := by
    unfold unitRadialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀ ENNReal.measurable_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hAe : (fun s => (ENNReal.ofReal s).toReal • F (radialLift h (p, s))) =ᵐ[volume.restrict (Ioc 0 1)]
        fun s => s * F (rayPoint h (p.1 : Real.Angle) p.2 s) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
        dsimp only
        rw [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul, radialLift_eq_rayPoint]
    rw [integral_congr_ae hAe, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hOuter : (∫ p, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s)) ∂μBase) =
      ∫ z in Ioo (-1 : ℝ) 1, (2 * Real.pi * h z ^ 2) *
        ∫ θ : Real.Angle, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar := by
    have hIntBase : Integrable (fun p : WallParameter =>
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s)) μBase := by
      refine hGInt.integral_prod_left.congr (ae_of_all _ fun p => hInner p)
    have hMeasH : Measurable (fun p : WallParameter => ENNReal.ofReal (h p.2 ^ 2)) :=
      ((hh.continuous.comp continuous_snd).pow 2).measurable.ennreal_ofReal
    unfold μBase radialBaseMeasure at hIntBase ⊢
    rw [integral_withDensity_eq_integral_toReal_smul₀ hMeasH.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hDensInt : Integrable (fun p : WallParameter => h p.2 ^ 2 *
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s))
        (wallParameterMeasure (Ioo (-1 : ℝ) 1)) := by
      have hBaseInt := (integrable_withDensity_iff hMeasH
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hIntBase
      exact hBaseInt.congr (ae_of_all _ fun p => by
        simp only [ENNReal.toReal_ofReal (sq_nonneg _), mul_comm])
    have hConBase : (fun p : WallParameter => ENNReal.toReal (ENNReal.ofReal (h p.2 ^ 2)) •
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s)) =
        fun p => h p.2 ^ 2 *
          ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s) := by
      ext p
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rw [hConBase]
    unfold wallParameterMeasure at hDensInt ⊢
    rw [integral_prod_symm _ hDensInt]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    dsimp only
    rw [integral_const_mul,
      ← addCircle_integral_angle (fun θ : Real.Angle => ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s))]
    ring
  have hVolFormula : ∫ x in S, F x =
      ∫ z in Ioo (-1 : ℝ) 1, (2 * Real.pi * h z ^ 2) *
        ∫ θ : Real.Angle, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar := by
    rw [hVolEq, hProd]
    have hEq : (fun p : WallParameter => ∫ s, F (radialLift h (p, s)) ∂unitRadialMeasure) =
        fun p => ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s) :=
      funext hInner
    rw [hEq]
    exact hOuter
  have hRHSInt : Integrable (fun z => (2 * Real.pi * h z ^ 2) *
      ∫ θ : Real.Angle, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hIntBase : Integrable (fun p : WallParameter =>
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s)) μBase :=
      hGInt.integral_prod_left.congr (ae_of_all _ fun p => hInner p)
    have hMeasH : Measurable (fun p : WallParameter => ENNReal.ofReal (h p.2 ^ 2)) :=
      ((hh.continuous.comp continuous_snd).pow 2).measurable.ennreal_ofReal
    have hDensInt : Integrable (fun p : WallParameter => h p.2 ^ 2 *
        ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h (p.1 : Real.Angle) p.2 s))
        (wallParameterMeasure (Ioo (-1 : ℝ) 1)) := by
      have hBaseInt := (integrable_withDensity_iff hMeasH
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hIntBase
      exact hBaseInt.congr (ae_of_all _ fun p => by
        simp only [ENNReal.toReal_ofReal (sq_nonneg _), mul_comm])
    have hSwap := hDensInt.swap.integral_prod_left
    refine hSwap.congr (ae_of_all _ fun z => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [integral_const_mul,
      ← addCircle_integral_angle (fun θ : Real.Angle => ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s))]
    ring
  let areaBound := 2 * Real.pi * (11 / 10 : ℝ) * Real.sqrt (1 + (1 / 20 : ℝ) ^ 2)
  have hDensLe : ∀ z ∈ Ioo (-1 : ℝ) 1, lateralAreaDensity h z ≤ areaBound :=
    fun z hz => lateralAreaDensity_le (hPos z).le (hBounds z hz).2 (by norm_num) (hSlope z hz)
  have hLatFin : IsFiniteMeasure (lateralMeasure h 1) := by
    have hL := lateralMeasure_univ_le hDensLe
    exact ⟨hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  have hLHSMeas : AEStronglyMeasurable (fun q : ℝ × Real.Angle => ‖w (wallPoint h q.2 q.1)‖ ^ 2)
      (lateralMeasure h 1) := by
    have hContOpen : ContinuousOn (fun q : ℝ × Real.Angle => ‖w (wallPoint h q.2 q.1)‖ ^ 2)
        (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
      have hWall : Continuous (fun q : ℝ × Real.Angle => wallPoint h q.2 q.1) :=
        continuous_wallPoint hh.continuous
      refine ((hwCont.comp hWall.continuousOn fun q hq => ?_).norm.pow 2)
      simpa only [← rayPoint_one h q.2 q.1] using
        rayPoint_mem_closure (θ := q.2) hq.1 (hPos q.1) ⟨zero_le_one, le_rfl⟩
    have hOpenSet : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Real.Angle)) :=
      isOpen_Ioo.prod isOpen_univ
    have hInd : AEStronglyMeasurable ((Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Real.Angle)).indicator
        fun q : ℝ × Real.Angle => ‖w (wallPoint h q.2 q.1)‖ ^ 2) (lateralMeasure h 1) :=
      (aestronglyMeasurable_indicator_iff hOpenSet.measurableSet).mpr
        (hContOpen.aestronglyMeasurable hOpenSet.measurableSet)
    exact hInd.congr (lateralMeasure_ae_mem_axial (h := h) (a := 1) |>.mono fun q hq =>
      indicator_of_mem (show q ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Real.Angle) from ⟨hq, mem_univ _⟩) _)
  have hLHSBound : ∀ᵐ q ∂lateralMeasure h 1, ‖(‖w (wallPoint h q.2 q.1)‖ ^ 2)‖ ≤ Cw ^ 2 := by
    filter_upwards [lateralMeasure_ae_mem_axial (h := h) (a := 1)] with q hq
    have hMem : wallPoint h q.2 q.1 ∈ closure S := by
      simpa only [← rayPoint_one h q.2 q.1] using
        rayPoint_mem_closure (θ := q.2) hq (hPos q.1) ⟨zero_le_one, le_rfl⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hCwnn).mpr (hCw _ hMem)
  have hLHSInt : Integrable (fun q : ℝ × Real.Angle => ‖w (wallPoint h q.2 q.1)‖ ^ 2)
      (lateralMeasure h 1) :=
    (MemLp.of_bound hLHSMeas (Cw ^ 2) hLHSBound).integrable le_rfl
  have hLHSEq : (∫ q : ℝ × Real.Angle, ‖w (wallPoint h q.2 q.1)‖ ^ 2 ∂lateralMeasure h 1) =
      ∫ z in Ioo (-1 : ℝ) 1, lateralAreaDensity h z *
        ∫ θ : Real.Angle, ‖w (wallPoint h θ z)‖ ^ 2 ∂angleHaar := by
    let _ : SFinite (lateralAxialMeasure h 1) := by unfold lateralAxialMeasure; infer_instance
    rw [lateralMeasure, integral_prod _ hLHSInt]
    unfold lateralAxialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_lateralAreaDensity (a := 1) (hh.of_le (by norm_num)).contDiffOn).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    have hNon : 0 ≤ lateralAreaDensity h z := by
      unfold lateralAreaDensity
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hPos z).le)
        (Real.sqrt_nonneg _)
    rw [ENNReal.toReal_ofReal hNon, smul_eq_mul]
  have hLHSAxInt : Integrable (fun z => lateralAreaDensity h z *
      ∫ θ : Real.Angle, ‖w (wallPoint h θ z)‖ ^ 2 ∂angleHaar) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hDerivCont : Continuous (deriv h) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) h by
        simpa only [one_add_one_eq_two] using hh)).2.2.continuous
    have hLatMeas : Measurable (fun z => ENNReal.ofReal (lateralAreaDensity h z)) := by
      unfold lateralAreaDensity
      exact (((continuous_const.mul hh.continuous).mul
        (Real.continuous_sqrt.comp (continuous_const.add (hDerivCont.pow 2))))).measurable.ennreal_ofReal
    have hAx := (integrable_withDensity_iff hLatMeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hLHSInt.integral_prod_left
    exact hAx.congr ((ae_restrict_mem measurableSet_Ioo).mono fun z _ => by
      have hNon : 0 ≤ lateralAreaDensity h z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hPos z).le)
          (Real.sqrt_nonneg _)
      dsimp only
      rw [ENNReal.toReal_ofReal hNon, mul_comm])
  have hPointZ : ∀ z ∈ Ioo (-1 : ℝ) 1,
      lateralAreaDensity h z * ∫ θ : Real.Angle, ‖w (wallPoint h θ z)‖ ^ 2 ∂angleHaar ≤
        4 * ((2 * Real.pi * h z ^ 2) *
          ∫ θ : Real.Angle, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar) := by
    intro z hz
    have hLatRoot : Real.sqrt (1 + deriv h z ^ 2) ≤ 21 / 20 := by
      have hSq : 1 + deriv h z ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
        have hDs := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hSlope z hz)
        rw [sq_abs] at hDs
        linarith
      exact (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (by norm_num))
    have hHLow : (9 / 10 : ℝ) ≤ h z := (hBounds z hz).1
    have hHHigh : h z ≤ 11 / 10 := (hBounds z hz).2
    have hC1 : Real.sqrt (1 + deriv h z ^ 2) * (2 + h z) ≤ 4 * h z := by
      have h21 : Real.sqrt (1 + deriv h z ^ 2) * (2 + h z) ≤ (21 / 20) * (2 + 11 / 10) :=
        mul_le_mul hLatRoot (by linarith) (by positivity) (by norm_num)
      linarith
    have hC2 : Real.sqrt (1 + deriv h z ^ 2) * h z ≤ 4 * h z := by
      have h21 : Real.sqrt (1 + deriv h z ^ 2) * h z ≤ (21 / 20) * h z :=
        mul_le_mul_of_nonneg_right hLatRoot (hPos z).le
      linarith
    have hThetaBound : ∀ θ : Real.Angle,
        lateralAreaDensity h z * ‖w (wallPoint h θ z)‖ ^ 2 ≤
          4 * (2 * Real.pi * h z ^ 2) * ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s) := by
      intro θ
      have hFib := unitSlab_fiber_trace_le hOpen hPos hwCont hwDiff hCw hGrad' hz θ
      let φ := rayPoint h θ z
      have hInt1 : IntegrableOn (fun s => s * ‖w (φ s)‖ ^ 2) (Ioo 0 1) volume := by
        have hCont : ContinuousOn (fun s => w (φ s)) (Ioo 0 1) :=
          hwCont.comp (continuous_rayPoint h θ z).continuousOn
            fun s hs => rayPoint_mem_closure hz (hPos z) (Ioo_subset_Icc_self hs)
        have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
          isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
        refine (MemLp.of_bound
          ((continuousOn_id.mul (hCont.norm.pow 2)).aestronglyMeasurable measurableSet_Ioo)
          (Cw ^ 2) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)).integrable le_rfl
        dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1, abs_of_nonneg (sq_nonneg _)]
        have hWsq : ‖w (φ s)‖ ^ 2 ≤ Cw ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hCwnn).mpr (hCw _ (rayPoint_mem_closure hz (hPos z) (Ioo_subset_Icc_self hs)))
        nlinarith [hs.1, hs.2, sq_nonneg ‖w (φ s)‖]
      have hInt2 : IntegrableOn (fun s => s * gradientDensity (fderiv ℝ w (φ s))) (Ioo 0 1) volume := by
        have hDf : ContinuousOn (fun s => fderiv ℝ w (φ s)) (Ioo 0 1) :=
          (hwDiff.continuousOn_fderiv_of_isOpen hOpen le_rfl).comp (continuous_rayPoint h θ z).continuousOn
            fun s hs => rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩
        have hM : AEStronglyMeasurable (fun s => s * gradientDensity (fderiv ℝ w (φ s)))
            (volume.restrict (Ioo 0 1)) := by
          refine (continuousOn_id.mul ?_).aestronglyMeasurable measurableSet_Ioo
          unfold gradientDensity
          exact continuousOn_finsetSum Finset.univ fun j _ =>
            (hDf.clm_apply continuousOn_const).norm.pow 2
        have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
          isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
        refine (MemLp.of_bound hM (3 * M ^ 2)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)).integrable le_rfl
        have hGD0 : 0 ≤ gradientDensity (fderiv ℝ w (φ s)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hGD : gradientDensity (fderiv ℝ w (φ s)) ≤ 3 * M ^ 2 :=
          (gradientDensity_le_three_opNorm_sq _).trans
            (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hMnn).mpr
              (hGrad' _ (rayPoint_mem_unitSlab hz (hPos z) ⟨hs.1.le, hs.2⟩))) (by norm_num))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1, abs_of_nonneg hGD0]
        nlinarith [hs.1, hs.2]
      have hSumInt : ∫ s in Ioo (0 : ℝ) 1, s * F (φ s) =
          (∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2) +
            (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s))) := by
        simp_rw [F, mul_add]
        exact integral_add hInt1 hInt2
      have hI1nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg hs.1.le (sq_nonneg _)
      have hI2nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s)) :=
        setIntegral_nonneg measurableSet_Ioo fun s hs =>
          mul_nonneg hs.1.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hDens : 0 ≤ lateralAreaDensity h z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hPos z).le)
          (Real.sqrt_nonneg _)
      calc
        lateralAreaDensity h z * ‖w (wallPoint h θ z)‖ ^ 2
          ≤ lateralAreaDensity h z *
              ((2 + h z) * (∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2) +
                h z * (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s)))) :=
            mul_le_mul_of_nonneg_left hFib hDens
        _ = (2 * Real.pi * h z) * (Real.sqrt (1 + deriv h z ^ 2) * (2 + h z)) *
              (∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2) +
            (2 * Real.pi * h z) * (Real.sqrt (1 + deriv h z ^ 2) * h z) *
              (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s))) := by
            unfold lateralAreaDensity; ring
        _ ≤ (2 * Real.pi * h z) * (4 * h z) * (∫ s in Ioo (0 : ℝ) 1, s * ‖w (φ s)‖ ^ 2) +
            (2 * Real.pi * h z) * (4 * h z) *
              (∫ s in Ioo (0 : ℝ) 1, s * gradientDensity (fderiv ℝ w (φ s))) :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hC1 (by positivity)) hI1nn)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hC2 (by positivity)) hI2nn)
        _ = 4 * (2 * Real.pi * h z ^ 2) * ∫ s in Ioo (0 : ℝ) 1, s * F (φ s) := by
            rw [hSumInt]; ring
    have hWallCont : Continuous (fun θ : Real.Angle => ‖w (wallPoint h θ z)‖ ^ 2) := by
      have hWallZ : Continuous (fun θ : Real.Angle => wallPoint h θ z) :=
        (continuous_wallPoint hh.continuous).comp (continuous_const.prodMk continuous_id)
      refine (hwCont.comp_continuous hWallZ fun θ => ?_).norm.pow 2
      simpa only [← rayPoint_one h θ z] using rayPoint_mem_closure hz (hPos z) ⟨zero_le_one, le_rfl⟩
    have hLIntθ : Integrable (fun θ : Real.Angle => lateralAreaDensity h z * ‖w (wallPoint h θ z)‖ ^ 2)
        angleHaar :=
      ((hWallCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    have hRIntθ : Integrable (fun θ : Real.Angle =>
        4 * (2 * Real.pi * h z ^ 2) * ∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) angleHaar := by
      let μθs : Measure (Real.Angle × ℝ) := angleHaar.prod (volume.restrict (Ioo (0 : ℝ) 1))
      have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
      have hRayJoint : Continuous (fun q : Real.Angle × ℝ => rayPoint h q.1 z q.2) := by
        have hEq : (fun q : Real.Angle × ℝ => rayPoint h q.1 z q.2) =
            fun q => (q.2 * h z) • radialUnitVec q.1 + WithLp.toLp 2 ![0, 0, z] :=
          funext fun q => rayPoint_eq_affine h q.1 z q.2
        rw [hEq]
        have hUnitCont : Continuous radialUnitVec := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          apply continuous_pi
          intro i
          fin_cases i
          · exact Real.Angle.continuous_cos
          · exact Real.Angle.continuous_sin
          · exact continuous_const
        exact ((continuous_snd.mul continuous_const).smul (hUnitCont.comp continuous_fst)).add
          continuous_const
      have hOpenProd : IsOpen ((univ : Set Real.Angle) ×ˢ Ioo (0 : ℝ) 1) :=
        isOpen_univ.prod isOpen_Ioo
      have hJointCont : ContinuousOn (fun q : Real.Angle × ℝ => q.2 * F (rayPoint h q.1 z q.2))
          ((univ : Set Real.Angle) ×ˢ Ioo (0 : ℝ) 1) := by
        refine continuousOn_snd.mul (hFCont.comp hRayJoint.continuousOn fun q hq => ?_)
        exact rayPoint_mem_unitSlab hz (hPos z) ⟨hq.2.1.le, hq.2.2⟩
      have hJointInd : AEStronglyMeasurable (((univ : Set Real.Angle) ×ˢ Ioo (0 : ℝ) 1).indicator
          fun q : Real.Angle × ℝ => q.2 * F (rayPoint h q.1 z q.2)) μθs :=
        (aestronglyMeasurable_indicator_iff hOpenProd.measurableSet).mpr
          (hJointCont.aestronglyMeasurable hOpenProd.measurableSet)
      have hZeroIoo : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
      have hProdAe : ∀ᵐ q : Real.Angle × ℝ ∂μθs, q.2 ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_iff, show {q : Real.Angle × ℝ | ¬ q.2 ∈ Ioo (0 : ℝ) 1} = univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ by ext q; simp]
        dsimp only [μθs]
        rw [Measure.prod_prod, hZeroIoo, mul_zero]
      have hJointMeas : AEStronglyMeasurable (fun q : Real.Angle × ℝ => q.2 * F (rayPoint h q.1 z q.2))
          μθs :=
        hJointInd.congr (hProdAe.mono fun q hs =>
          indicator_of_mem (show q ∈ (univ : Set Real.Angle) ×ˢ Ioo (0 : ℝ) 1 from ⟨mem_univ _, hs⟩) _)
      have hJointBound : ∀ᵐ q ∂μθs, ‖q.2 * F (rayPoint h q.1 z q.2)‖ ≤ Cw ^ 2 + 3 * M ^ 2 := by
        refine hProdAe.mono fun q hs => ?_
        have hMemS := rayPoint_mem_unitSlab (θ := q.1) hz (hPos z) ⟨hs.1.le, hs.2⟩
        have hWsq : ‖w (rayPoint h q.1 z q.2)‖ ^ 2 ≤ Cw ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hCwnn).mpr (hCw _ (subset_closure hMemS))
        have hGD : gradientDensity (fderiv ℝ w (rayPoint h q.1 z q.2)) ≤ 3 * M ^ 2 :=
          (gradientDensity_le_three_opNorm_sq _).trans (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) hMnn).mpr (hGrad' _ hMemS)) (by norm_num))
        have hFbd : F (rayPoint h q.1 z q.2) ≤ Cw ^ 2 + 3 * M ^ 2 := add_le_add hWsq hGD
        have hF0 : 0 ≤ F (rayPoint h q.1 z q.2) :=
          add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg hs.1.le hF0)]
        nlinarith [hs.1, hs.2]
      have hJointInt : Integrable (fun q : Real.Angle × ℝ => q.2 * F (rayPoint h q.1 z q.2)) μθs :=
        (MemLp.of_bound hJointMeas (Cw ^ 2 + 3 * M ^ 2) hJointBound).integrable le_rfl
      exact hJointInt.integral_prod_left.const_mul _
    calc
      lateralAreaDensity h z * ∫ θ : Real.Angle, ‖w (wallPoint h θ z)‖ ^ 2 ∂angleHaar
        = ∫ θ : Real.Angle, lateralAreaDensity h z * ‖w (wallPoint h θ z)‖ ^ 2 ∂angleHaar := by
          rw [integral_const_mul]
      _ ≤ ∫ θ : Real.Angle, 4 * (2 * Real.pi * h z ^ 2) *
            (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar :=
          integral_mono hLIntθ hRIntθ hThetaBound
      _ = 4 * ((2 * Real.pi * h z ^ 2) *
            ∫ θ : Real.Angle, (∫ s in Ioo (0 : ℝ) 1, s * F (rayPoint h θ z s)) ∂angleHaar) := by
          simp_rw [mul_assoc, integral_const_mul]
  rw [hLHSEq, hVolFormula, ← integral_const_mul]
  exact setIntegral_mono_on hLHSAxInt (hRHSInt.const_mul 4) measurableSet_Ioo hPointZ

end

end DropFormation.Manuscript.S05.Prop01SlabBounds