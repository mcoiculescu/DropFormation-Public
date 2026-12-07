import DropFormation.Manuscript.AppB.Lemma01FullPressure
import DropFormation.Manuscript.AppB.Lemma01GraphSlabInverse
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01UniformMeanLift

/-!
# The uniform pressure bound on the physical unit slab

The compact test fields have zero lateral trace. The smooth mean bump
vanishes near the ends and uses its actual lateral trace in the weak law.
The normal graph inverse and the lateral area estimate supply the
uniform constants for the full pressure test.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PhysicalPressure

open Bornology Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify AppC.Lemma02MeanLift AppC.Lemma02Stress
open Lemma01FullPressure Lemma01GraphSlabInverse Lemma01LateralMeasure
open Lemma01AverageDerivative Lemma01OrthogonalAction Lemma01PolarAverage Lemma01Pressure Lemma01StressAction
open Lemma01UniformMeanLift Lemma01WeakSymmetry ScreenedPressureSlab
open Lemma01TensorAverage Lemma01VectorAverage
open scoped InnerProductSpace Topology

noncomputable section

/-- The field and its first derivative vanish outside a compact axial interval strictly inside the slab. -/
def AxiallySupportedTest (v : Cartesian → Cartesian) : Prop :=
  ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo (-1 : ℝ) 1 ∧
    ∀ x : Cartesian, x 2 ∉ J → v x = 0 ∧ fderiv ℝ v x = 0

/-- Averaging an admissible test preserves its compact axial support. -/
theorem axiallySupportedTest_orthogonalAverage {v : Cartesian → Cartesian}
    (hv : AxiallySupportedTest v) : AxiallySupportedTest (orthogonalAverage v) := by
  obtain ⟨J, hJ, hSub, hZero⟩ := hv
  have hVan (x : Cartesian) (hx : x 2 ∉ J) : orthogonalAverage v x = 0 :=
    orthogonalAverage_zero_of_axial_set (fun y hy => (hZero y hy).1) hx
  have hOpen : IsOpen ((fun x : Cartesian => x 2) ⁻¹' Jᶜ) :=
    hJ.isClosed.isOpen_compl.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  refine ⟨J, hJ, hSub, fun x hx => ⟨hVan x hx, ?_⟩⟩
  have hNear : orthogonalAverage v =ᶠ[𝓝 x] fun _ => (0 : Cartesian) :=
    eventually_of_mem (hOpen.mem_nhds hx) fun y hy => hVan y hy
  rw [hNear.fderiv_eq]
  simp

/-- The symmetric weak traction law supplies all the smooth end-supported tests after averaging. -/
theorem weakIdentity_for_all_axiallySupportedTests {h : ℝ → ℝ}
    {u F g : Cartesian → Cartesian} {D Φ : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hOpen : IsOpen (unitSlab h 1)) (hBound : IsBounded (unitSlab h 1))
    (hu : WeakDerivative volume (unitSlab h 1) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h 1))) (hp : MemLp p 2 (volume.restrict (unitSlab h 1)))
    (hRot : CartesianAxisymmetricOn (unitSlab h 1) u)
    (hSwirl : ∀ x ∈ unitSlab h 1, -x 1 * u x 0 + x 0 * u x 1 = 0)
    (hpRot : ∀ θ, ∀ᵐ x ∂volume.restrict (unitSlab h 1), p (rotation θ x) = p x)
    (hpRef : ∀ᵐ x ∂volume.restrict (unitSlab h 1), p (reflection x) = p x)
    (hΦ : ContinuousOn Φ (unitSlab h 1)) (hΦ₂ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)))
    (hg : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun θ => g (wallPoint h θ z)))
    (hSymmetric : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      CartesianAxisymmetricOn (unitSlab h 1) v →
      (∀ x ∈ unitSlab h 1, -x 1 * v x 0 + x 0 * v x 1 = 0) →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (D x)) Φ F (fun θ z => g (wallPoint h θ z)) v) :
    ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (D x)) (orthogonalTensorAverage Φ)
        (orthogonalAverage F) (wallOrbitMean h g) v := by
  intro v hv hEnd
  apply weakIdentity_of_axisymmetric_stokes hOpen hBound hu hD hp hRot hSwirl hpRot hpRef hv hΦ hΦ₂ hF₂ hg
  exact hSymmetric (orthogonalAverage v) (contDiff_one_orthogonalAverage hv)
    (axiallySupportedTest_orthogonalAverage hEnd) (orthogonalAverage_axisymmetric v _)
    (fun x _ => orthogonalAverage_swirlFree v x)

private theorem axiallySupportedTest_of_compact {h : ℝ → ℝ} {v : Cartesian → Cartesian}
    (hvK : HasCompactSupport v) (hvU : tsupport v ⊆ unitSlab h 1) : AxiallySupportedTest v := by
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

set_option maxHeartbeats 1200000 in
/-- The pressure estimate has one constant for the family of unit graph slabs. -/
theorem exists_uniform_physical_pressure (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ K) →
      ∀ {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
        {F : Cartesian → Cartesian} {g : Real.Angle → ℝ → Cartesian},
      MemLp p 2 (volume.restrict (unitSlab h 1)) →
      MemLp A 2 (volume.restrict (unitSlab h 1)) →
      MemLp Φ 2 (volume.restrict (unitSlab h 1)) →
      MemLp F 2 (volume.restrict (unitSlab h 1)) →
      MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1) →
      (∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
        SlabWeakIdentity h 1 (fun x => stress 1 (p x) (A x)) Φ F g v) →
      Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) ≤ C *
        (Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) +
          Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
          Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1)) := by
  obtain ⟨B₀, hB₀, hInverse⟩ := exists_uniform_meanZeroGraphSlabLift K hK
  obtain ⟨H, W, hH₀, hW₀, hMeanLift⟩ := exists_uniform_unitSlab_meanLift K hK
  let S₀ := unitSlab (fun _ => (11 / 10 : ℝ)) 1
  let M := Real.sqrt ((volume : Measure Cartesian).real S₀)
  let area := 2 * Real.pi * (11 / 10) * Real.sqrt (1 + K ^ 2)
  let Q := 3 * H
  let E := 3 * H ^ 2 + area * 2 * W ^ 2
  let C := Real.sqrt (8 * ((2 * (B₀ * (1 + M * Q)) ^ 2 + 2 * M ^ 2 * E) + 1))
  have hArea : 0 ≤ area := by dsimp only [area]; positivity
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h hh hPos hHeight hSlope hCurv p A Φ F g hp hA hΦ hF hg hWeak
  let S := unitSlab h 1
  let σ := lateralMeasure h 1
  let G (q : ℝ × Real.Angle) := g q.2 q.1
  let T (x : Cartesian) := stress 1 (p x) (A x)
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hS₀ : IsBounded S₀ := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  have hSub : S ⊆ S₀ := fun _ hx => ⟨hx.1, hx.2.trans_le (hHeight _ (abs_lt.mp hx.1)).2⟩
  have hM : Real.sqrt (((volume : Measure Cartesian).restrict S).real univ) ≤ M := by
    simp only [M, measureReal_def, Measure.restrict_apply_univ]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hS₀.measure_lt_top.ne (measure_mono hSub))
  have hT : MemLp T 2 (volume.restrict S) := memLp_stress hA hp
  have hAD : MemLp (fun x => strain (A x)) 2 (volume.restrict S) := memLp_strain hA
  have hTests (v : Cartesian → Cartesian) (hv : ContDiff ℝ 1 v) (hvK : HasCompactSupport v)
      (hvU : tsupport v ⊆ S) :
      (∫ x in S, frobeniusPairing (T x + Φ x) (fderiv ℝ v x)) = ∫ x in S, ⟪F x, v x⟫_ℝ := by
    have hDv : MemLp (fderiv ℝ v) 2 (volume.restrict S) :=
      (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvK.fderiv ℝ)
    have hLaw := combine_slabWeakIdentity hT hΦ hDv (hWeak v hv (axiallySupportedTest_of_compact hvK hvU))
    rw [lateralPairing_eq_zero_of_compact hPos hvU, add_zero] at hLaw
    exact hLaw
  obtain ⟨hBounded, B, hRight, hB⟩ := hInverse hh hPos hHeight hSlope hCurv
  obtain ⟨ζ, _, _, _, hbReg, hbEnd, hbWall, hb, hDb, hbNorm, hbMean⟩ :=
    hMeanLift h hh₁ hPos hHeight hSlope
  let b := bumpLift h ζ
  let trace_b (q : ℝ × Real.Angle) := b (wallPoint h q.2 q.1)
  have hAxial : AxiallySupportedTest b := by
    refine ⟨Icc (-(1 / 8 : ℝ)) (1 / 8), isCompact_Icc, ?_, hbEnd⟩
    intro z hz
    exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hRadius : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 ≤ h z := fun z _ => (hPos z).le
  have hAreaBound : ∀ z ∈ Ioo (-1 : ℝ) 1, lateralAreaDensity h z ≤ area :=
    fun z hz => lateralAreaDensity_le (hPos z).le (hHeight z hz).2 hK (hSlope z hz)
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
  exact pressureL2_le_of_meanZero_and_bump hBounded hp hAD hΦ hF hg B hRight hB hM
    hb hDb hTrace' hbMean' hQBound hEBound hTests hbTest

end

end DropFormation.Manuscript.AppB.Lemma01PhysicalPressure
