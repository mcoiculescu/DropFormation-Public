import DropFormation.Manuscript.AppB.Lemma01ClosedSlabPressure
import DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn
import DropFormation.Manuscript.AppB.Lemma01MeanSubtractionH1
import DropFormation.Manuscript.AppC.Lemma02KornGradient
import DropFormation.Manuscript.AppC.Lemma03StrainHilbert

/-!
# Volume remainders in the normalized slab estimate

Subtracting the physical axial mean puts the weak velocity in the
mean-zero Korn space. The pressure test acts on the same weak derivative
and includes the original added stress and lateral traction.
-/

namespace DropFormation.Manuscript.AppB.Lemma01Remainders

open Bornology Filter MeasureTheory Set
open AppA.Lemma02SlabSymmetry AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open AppA.Lemma03PhysicalGradient AppC.Lemma02LpPressure AppC.Lemma02RadiusSlab
open AppC.Lemma02Stress AppC.Lemma03StrainHilbert
open Lemma01ClosedSlabPressure Lemma01GeneralSlabKorn Lemma01LateralMeasure Lemma01MeanSubtraction
open Lemma01PhysicalPressure Lemma01ProfileHolder Lemma01StressAction Lemma01WeakSymmetry ScreenedPressureSlab
open scoped ENNReal

noncomputable section

private theorem norm_toLp_eq_sqrt {E : Type*} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f : Cartesian → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← sq_norm_toLp_eq_integral hf, Real.sqrt_sq (norm_nonneg _)]

private theorem strainLp_norm_le_sqrt_energy {U : Set Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 (volume.restrict U)) :
    ‖strainLp U (hA.toLp A)‖ ≤ Real.sqrt (∫ x in U, strainDensity (A x)) := by
  let S := strainLp U (hA.toLp A)
  have hS : S =ᵐ[volume.restrict U] fun x => strain (A x) := by
    filter_upwards [strainLp_ae U (hA.toLp A), hA.coeFn_toLp] with x hx ha
    rw [hx, ha]
  have hSq : ‖S‖ ^ 2 = ∫ x in U, ‖strain (A x)‖ ^ 2 := by
    rw [← Lp.toLp_coeFn S (Lp.memLp S), sq_norm_toLp_eq_integral]
    exact integral_congr_ae (hS.mono fun x hx => congrArg (fun D : Cartesian →L[ℝ] Cartesian => ‖D‖ ^ 2) hx)
  have hPoint : (∫ x in U, ‖strain (A x)‖ ^ 2) ≤ ∫ x in U, strainDensity (A x) :=
    (integral_cartesianFrobenius_sq_bounds (memLp_strain hA)).1.trans_eq
      (integral_congr_ae (Eventually.of_forall fun x => norm_columns_strain_sq (A x)))
  change ‖S‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg S), hSq]
  exact Real.sqrt_le_sqrt hPoint

private theorem gradient_energy_sqrt_le {U : Set Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 (volume.restrict U)) :
    Real.sqrt (∫ x in U, gradientDensity (A x)) ≤ 2 * ‖hA.toLp A‖ := by
  have h0 : 0 ≤ ∫ x in U, gradientDensity (A x) :=
    integral_nonneg fun x => by unfold gradientDensity; positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt h0, mul_pow]
  nlinarith only [(integral_gradientDensity_le_three_sq_norm hA).2, sq_nonneg ‖hA.toLp A‖]

set_option maxHeartbeats 1200000 in
/-- The strain controls the mean-subtracted velocity and gradient, and the four data energies control pressure. -/
theorem exists_uniform_closed_slab_remainders (K : ℝ) (hK : 0 ≤ K) :
    ∃ CK > 0, ∃ CP > 0, ∀ {h : ℝ → ℝ} {k : ℕ} {β H : ℝ} {M : ℕ → ℝ}
      (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k), 2 ≤ k →
      J.HolderBound β M H → J.holderNorm β ≤ K →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      ∀ {W F : Cartesian → Cartesian} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
        {p : Cartesian → ℝ} {g : Real.Angle → ℝ → Cartesian},
      WeakDerivative volume (unitSlab h 1) W A → SlabSymmetric h 1 W →
      MemLp W 2 (volume.restrict (unitSlab h 1)) →
      MemLp A 2 (volume.restrict (unitSlab h 1)) →
      MemLp p 2 (volume.restrict (unitSlab h 1)) →
      MemLp Φ 2 (volume.restrict (unitSlab h 1)) →
      MemLp F 2 (volume.restrict (unitSlab h 1)) →
      MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1) →
      (∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
        SlabWeakIdentity h 1 (fun x => stress 1 (p x) (A x)) Φ F g v) →
      (Real.sqrt (∫ x in unitSlab h 1, ‖subtractSlabAxialMean h 1 W x‖ ^ 2) +
        Real.sqrt (∫ x in unitSlab h 1, gradientDensity (A x)) ≤
        CK * Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x))) ∧
      (Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) ≤ CP *
        (Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) +
          Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
          Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1))) := by
  obtain ⟨B, hB, hKorn⟩ := exists_uniform_meanZeroKorn_for_closedProfiles K hK
  obtain ⟨CP, hCP, hPressure⟩ := exists_uniform_closed_slab_pressure K hK
  refine ⟨2 * B, mul_pos (by norm_num) hB, CP, hCP, ?_⟩
  intro h k β H M J hk hJ hNorm hHeight W F A Φ p g hWeak hSym hW hA hp hΦ hF hg hStress
  let U := unitSlab h 1
  let V := subtractSlabAxialMean h 1 W
  obtain ⟨hPos, hFinite⟩ := unitSlab_volume_pos_lt_top (h := h) (a := 1)
    (by norm_num) (by norm_num) (fun z hz => (hHeight z hz).1) (fun z hz => (hHeight z hz).2)
  obtain ⟨hV, hVWeak⟩ := weakDerivative_subtractSlabAxialMean hFinite hW hA hWeak
  have hVSym : SlabSymmetric h 1 V := slabSymmetric_subtractSlabAxialMean hSym
  have hMean : (∫ x in U, V x 2) = 0 := integral_axialComponent_subtractSlabAxialMean hPos hFinite hW
  have hKornV := hKorn J hk hJ hNorm hHeight (W := V) (D := A) hVWeak hVSym hMean hV hA
  have hStrain := strainLp_norm_le_sqrt_energy hA
  have hGrad := gradient_energy_sqrt_le hA
  constructor
  · rw [← norm_toLp_eq_sqrt hV]
    calc
      _ ≤ 2 * (‖hV.toLp V‖ + ‖hA.toLp A‖) := by linarith only [hGrad, norm_nonneg (hV.toLp V)]
      _ ≤ 2 * (B * ‖strainLp U (hA.toLp A)‖) := mul_le_mul_of_nonneg_left hKornV (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hStrain (by positivity)
  · exact hPressure J hk hJ hNorm hHeight (p := p) (A := A) (Φ := Φ) (F := F) (g := g) hp hA hΦ hF hg hStress

private theorem sqrt_integral_sq_norm_le_of_bound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : MemLp f 2 μ) (hBound : ∀ᵐ x ∂μ, ‖f x‖ ≤ L) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ Real.sqrt (μ.real univ) * L := by
  have hInt := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h := integral_mono_ae hInt (integrable_const (L ^ 2))
    (hBound.mono fun x hx => pow_le_pow_left₀ (norm_nonneg (f x)) hx 2)
  rw [integral_const, smul_eq_mul] at h
  have hSqrt := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hL] at hSqrt

set_option maxHeartbeats 1200000 in
/-- Uniformly bounded data give the volume and physical lateral L² remainders. -/
theorem exists_uniform_dataL2_of_ae_bounds (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {h : ℝ → ℝ} {k : ℕ} {β H : ℝ} {M : ℕ → ℝ}
      (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k), 2 ≤ k → J.HolderBound β M H → J.holderNorm β ≤ K →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      ∀ {F : Cartesian → Cartesian} {Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
        {g : Real.Angle → ℝ → Cartesian} {F₀ Φ₀ g₀ : ℝ},
      0 ≤ F₀ → 0 ≤ Φ₀ → 0 ≤ g₀ →
      AEStronglyMeasurable F (volume.restrict (unitSlab h 1)) →
      AEStronglyMeasurable Φ (volume.restrict (unitSlab h 1)) →
      AEStronglyMeasurable (fun q : ℝ × Real.Angle => g q.2 q.1) (lateralMeasure h 1) →
      (∀ᵐ x ∂volume.restrict (unitSlab h 1), ‖F x‖ ≤ F₀) →
      (∀ᵐ x ∂volume.restrict (unitSlab h 1), ‖Φ x‖ ≤ Φ₀) →
      (∀ᵐ q : ℝ × Real.Angle ∂lateralMeasure h 1, ‖g q.2 q.1‖ ≤ g₀) →
      MemLp F 2 (volume.restrict (unitSlab h 1)) ∧
      MemLp Φ 2 (volume.restrict (unitSlab h 1)) ∧
      MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1) ∧
      Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
        Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
        Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1) ≤ C * (F₀ + Φ₀ + g₀) := by
  let S₀ := unitSlab (fun _ => (11 / 10 : ℝ)) 1
  let V := Real.sqrt ((volume : Measure Cartesian).real S₀)
  let area := 2 * Real.pi * (11 / 10) * Real.sqrt (1 + K ^ 2)
  let T := Real.sqrt (2 * area)
  let C := 1 + 2 * V + T
  have hV₀ : 0 ≤ V := Real.sqrt_nonneg _
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hArea₀ : 0 ≤ area := by dsimp only [area]; positivity
  refine ⟨C, by dsimp only [C]; linarith only [hV₀, hT₀], ?_⟩
  intro h k β H M J hk hJ hNorm hHeight F Φ g F₀ Φ₀ g₀ hF₀ hΦ₀ hg₀ hFm hΦm hgm hFb hΦb hgb
  let U := unitSlab h 1
  let μ := volume.restrict U
  let σ := lateralMeasure h 1
  let G (q : ℝ × Real.Angle) := g q.2 q.1
  have hS₀ : IsBounded S₀ := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  have hSub : U ⊆ S₀ := fun _ hx => ⟨hx.1, hx.2.trans_le (hHeight _ (abs_lt.mp hx.1)).2⟩
  have hFin : volume U < ∞ := (measure_mono hSub).trans_lt hS₀.measure_lt_top
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFin.ne
  have hMu : Real.sqrt (μ.real univ) ≤ V := by
    apply Real.sqrt_le_sqrt
    simpa only [μ, measureReal_def, Measure.restrict_apply_univ] using
      (measureReal_mono hSub hS₀.measure_lt_top.ne : (volume : Measure Cartesian).real U ≤ volume.real S₀)
  have hArea : ∀ z ∈ Ioo (-1 : ℝ) 1, lateralAreaDensity h z ≤ area := by
    intro z hz
    have hHt := hHeight z hz
    have hSlope := (axial_derivatives_le_of_holderNorm hk hJ hNorm hz).1
    exact lateralAreaDensity_le ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans hHt.1) hHt.2 hK hSlope
  have hσBound : σ univ ≤ ENNReal.ofReal area * ENNReal.ofReal 2 := by
    simpa only [σ, mul_one] using lateralMeasure_univ_le hArea
  have hσFin : ENNReal.ofReal area * ENNReal.ofReal 2 < ∞ := by finiteness
  let _ : IsFiniteMeasure σ := ⟨hσBound.trans_lt hσFin⟩
  have hSigma : Real.sqrt (σ.real univ) ≤ T := by
    apply Real.sqrt_le_sqrt
    have h := ENNReal.toReal_mono hσFin.ne hσBound
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hArea₀,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), mul_comm] using h
  have hF : MemLp F 2 μ := MemLp.of_bound hFm F₀ hFb
  have hΦ : MemLp Φ 2 μ := MemLp.of_bound hΦm Φ₀ hΦb
  have hg : MemLp G 2 σ := MemLp.of_bound hgm g₀ hgb
  have hΦCol : MemLp (fun x => columns (Φ x)) 2 μ := memLp_cartesianFrobenius_iff.mpr hΦ
  have hΦBound : ∀ᵐ x ∂μ, ‖columns (Φ x)‖ ≤ 2 * Φ₀ := by
    filter_upwards [hΦb] with x hx
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hΦ₀)).mp
    have hOp := cartesianFrobenius_sq_le_three_opNorm_sq (Φ x)
    have hOp' : ‖columns (Φ x)‖ ^ 2 ≤ 3 * ‖Φ x‖ ^ 2 := hOp
    nlinarith only [hOp', pow_le_pow_left₀ (norm_nonneg (Φ x)) hx 2, sq_nonneg Φ₀]
  have hForce := (sqrt_integral_sq_norm_le_of_bound hF₀ hF hFb).trans (mul_le_mul_of_nonneg_right hMu hF₀)
  have hFlux := (sqrt_integral_sq_norm_le_of_bound (mul_nonneg (by norm_num) hΦ₀) hΦCol hΦBound).trans
    (mul_le_mul_of_nonneg_right hMu (mul_nonneg (by norm_num) hΦ₀))
  rw [show (∫ x, ‖columns (Φ x)‖ ^ 2 ∂μ) = ∫ x, gradientDensity (Φ x) ∂μ from
    integral_congr_ae (Eventually.of_forall fun x => norm_columns_sq (Φ x))] at hFlux
  have hWall := (sqrt_integral_sq_norm_le_of_bound hg₀ hg hgb).trans (mul_le_mul_of_nonneg_right hSigma hg₀)
  refine ⟨hF, hΦ, hg, ?_⟩
  have hCF : V ≤ C := by dsimp only [C]; linarith only [hV₀, hT₀]
  have hCΦ : 2 * V ≤ C := by dsimp only [C]; linarith only [hT₀]
  have hCg : T ≤ C := by dsimp only [C]; linarith only [hV₀]
  calc
    _ ≤ V * F₀ + V * (2 * Φ₀) + T * g₀ := add_le_add (add_le_add hForce hFlux) hWall
    _ = V * F₀ + (2 * V) * Φ₀ + T * g₀ := by ring
    _ ≤ C * F₀ + C * Φ₀ + C * g₀ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hCF hF₀) (mul_le_mul_of_nonneg_right hCΦ hΦ₀))
      (mul_le_mul_of_nonneg_right hCg hg₀)
    _ = _ := by ring

end

end DropFormation.Manuscript.AppB.Lemma01Remainders
