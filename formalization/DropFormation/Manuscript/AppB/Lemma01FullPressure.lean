import DropFormation.Manuscript.AppB.Lemma01Pressure
import DropFormation.Manuscript.AppB.Lemma01PressureClosure
import DropFormation.Manuscript.AppC.Lemma02PressureNorm

/-!
# Pressure from a mean-zero divergence inverse and a mean correction

Subtract the pressure integral times the divergence of the smooth bump.
Lift that mean-zero datum in the zero-trace graph and add the bump back.
The two exact weak identities give the test for the full pressure.
-/

namespace DropFormation.Manuscript.AppB.Lemma01FullPressure

open Bornology Filter MeasureTheory Set
open AppA.Lemma01MeanZeroDensity AppA.Lemma01MeanZeroInverse AppA.Lemma01PiolaCommute
open AppA.Lemma01ZeroTraceGraph AppA.Lemma02ZeroTrace AppA.Lemma03PhysicalGradient
open AppC.Lemma02Stress Lemma01Pressure Lemma01PressureClosure
open scoped InnerProductSpace

noncomputable section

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

private theorem gradientDensity_zero_le (D : Cartesian →L[ℝ] Cartesian) : 0 ≤ gradientDensity D :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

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

/-- The scalar class used for the bump has its actual divergence as a representative. -/
theorem bumpDivergence_coeFn (U : Set Cartesian) {b : Cartesian → Cartesian}
    (hb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) :
    ⇑(divergenceLp U (hb.toLp (fderiv ℝ b))) =ᵐ[volume.restrict U]
      fun x => divergenceOf (fderiv ℝ b x) := by
  filter_upwards [divergenceLp_ae U (hb.toLp (fderiv ℝ b)), hb.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- The divergence bound uses the three diagonal entries of the operator gradient. -/
theorem divergenceLp_norm_le_three (U : Set Cartesian) (D : GradientLp U) :
    ‖divergenceLp U D‖ ≤ 3 * ‖D‖ := by
  rw [divergenceLp, sum_apply]
  calc
    _ ≤ ∑ j : Fin 3, ‖entryLp U j j D‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖D‖ := Finset.sum_le_sum fun j _ => norm_entryLp_le U j j D
    _ = _ := by simp only [Fin.sum_univ_three]; ring

/-- The bump's volume energy is controlled by its velocity and operator gradient norms. -/
theorem bump_volumeEnergy_le (U : Set Cartesian) {b : Cartesian → Cartesian}
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) :
    (∫ x in U, gradientDensity (fderiv ℝ b x)) + (∫ x in U, ‖b x‖ ^ 2) ≤
      3 * (‖hb.toLp b‖ + ‖hDb.toLp (fderiv ℝ b)‖) ^ 2 := by
  have hFrob : MemLp (cartesianFrobenius ∘ fderiv ℝ b) 2 (volume.restrict U) :=
    memLp_cartesianFrobenius_iff.mpr hDb
  have hInt := integral_mono (integrableSq hFrob) ((integrableSq hDb).const_mul 3)
    (fun x => cartesianFrobenius_sq_le_three_opNorm_sq (fderiv ℝ b x))
  simp only [Function.comp_apply, norm_frobenius_sq, integral_const_mul] at hInt
  rw [← AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hDb] at hInt
  rw [← AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hb]
  nlinarith only [hInt, mul_nonneg (norm_nonneg (hb.toLp b)) (norm_nonneg (hDb.toLp (fderiv ℝ b))),
    sq_nonneg ‖hb.toLp b‖]

set_option maxHeartbeats 1500000 in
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
  let L := l2IntegralCLM μ
  have hLp : L p₂ = m := integral_congr_ae hp.coeFn_toLp
  have hLq₁ : L q₁ = 1 := hq₁Mean
  have hqMean : (∫ x in U, q x) = 0 := by
    change L q = 0
    dsimp only [q]
    rw [map_sub, map_smul, hLp, hLq₁, smul_eq_mul, mul_one, sub_self]
  have hqCoe : ⇑q =ᵐ[μ] fun x => p x - m * q₁ x := by
    filter_upwards [Lp.coeFn_sub p₂ (m • q₁), Lp.coeFn_smul m q₁, hp.coeFn_toLp] with x hx hx' hpX
    change p₂ x = p x at hpX
    rw [hx, Pi.sub_apply, hx', Pi.smul_apply, smul_eq_mul, hpX]
  have hM₀ : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hm : |m| ≤ M * ‖p₂‖ := by
    have hNorm : ‖p₂‖ = lpNorm p 2 μ := by
      change ‖hp.toLp p‖ = _
      rw [Lp.norm_toLp, toReal_eLpNorm hp.aestronglyMeasurable]
    calc
      _ ≤ Real.sqrt (μ.real univ) * lpNorm p 2 μ := abs_integral_le_sqrt_measure_mul_lpNorm hp
      _ ≤ _ := by rw [← hNorm]; exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have hqNorm : ‖q‖ ≤ (1 + M * Q) * ‖p₂‖ := by
    calc
      _ ≤ ‖p₂‖ + ‖m • q₁‖ := norm_sub_le _ _
      _ = ‖p₂‖ + |m| * ‖q₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p₂‖ + (M * ‖p₂‖) * Q :=
        add_le_add le_rfl (mul_le_mul hm hQ (norm_nonneg _) (mul_nonneg hM₀ (norm_nonneg _)))
      _ = _ := by ring
  let q₀ : meanZeroL2 U hU := ⟨q, (mem_meanZeroL2_iff hU q).mpr hqMean⟩
  let z : zeroTraceGraph U := B q₀
  have hB₀ : 0 ≤ B₀ := (norm_nonneg B).trans hBNorm
  have hzNorm : ‖z‖ ≤ (B₀ * (1 + M * Q)) * ‖p₂‖ := by
    calc
      _ ≤ ‖B‖ * ‖q₀‖ := B.le_opNorm q₀
      _ ≤ B₀ * ((1 + M * Q) * ‖p₂‖) := mul_le_mul hBNorm hqNorm (norm_nonneg _) hB₀
      _ = _ := by ring
  refine ⟨z, ?_, hzNorm, hm⟩
  have hZ := pressureTestGradient_divergence_ae z
  have hzDiv : restrictedDivergence U z = q := hB q₀
  rw [hzDiv] at hZ
  exact hZ.trans hqCoe

private theorem pressureTest_add_bump_divergence {U : Set Cartesian}
    {p : Cartesian → ℝ} (z : zeroTraceGraph U) {b : Cartesian → Cartesian}
    (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) (m : ℝ)
    (hZ : (fun x => divergenceOf (pressureTestGradient U z x)) =ᵐ[volume.restrict U]
      fun x => p x - m * divergenceLp U (hDb.toLp (fderiv ℝ b)) x) :
    ∀ᵐ x ∂volume.restrict U, divergenceOf (pressureTestGradient U z x + m • fderiv ℝ b x) = p x := by
  filter_upwards [hZ, bumpDivergence_coeFn U hDb] with x hx hBumpX
  rw [divergence_add_smul, hx, hBumpX, sub_add_cancel]

set_option maxHeartbeats 800000 in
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

private theorem scaled_bump_bound_eq {U : Set Cartesian} {p : Cartesian → ℝ}
    (hp : MemLp p 2 (volume.restrict U)) {z : zeroTraceGraph U} {B₀ M Q E C K m : ℝ}
    (hC : C = B₀ * (1 + M * Q)) (hK : K = 2 * C ^ 2 + 2 * M ^ 2 * E)
    (hE₀ : 0 ≤ E) (hzNorm : ‖z‖ ≤ C * ‖hp.toLp p‖) (hm : |m| ≤ M * ‖hp.toLp p‖) :
    2 * ‖z‖ ^ 2 + 2 * m ^ 2 * E ≤ K * ∫ x in U, p x ^ 2 := by
  have hC' : C = B₀ * (1 + M * Q) := hC
  have hpSq : ‖hp.toLp p‖ ^ 2 = ∫ x in U, p x ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hp
  have hzSq : ‖z‖ ^ 2 ≤ C ^ 2 * ‖hp.toLp p‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hzNorm 2
  have hmSq : m ^ 2 ≤ M ^ 2 * ‖hp.toLp p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [← hpSq, show 2 * m ^ 2 * E = (2 * E) * m ^ 2 by ring]
  calc
    _ ≤ 2 * (C ^ 2 * ‖hp.toLp p‖ ^ 2) + (2 * E) * (M ^ 2 * ‖hp.toLp p‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hzSq (by norm_num))
        (mul_le_mul_of_nonneg_left hmSq (by positivity))
    _ = _ := by rw [hK]; ring

private theorem memLp_velocity_add {U : Set Cartesian} (z : zeroTraceGraph U)
    {b : Cartesian → Cartesian} (hb : MemLp b 2 (volume.restrict U)) (m : ℝ) :
    MemLp (fun x => pressureTestVelocity U z x + m • b x) 2 (volume.restrict U) :=
  (Lp.memLp (pressureTestVelocity U z)).add (hb.const_smul m)

private theorem memLp_gradient_add {U : Set Cartesian} (z : zeroTraceGraph U)
    {b : Cartesian → Cartesian} (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U)) (m : ℝ) :
    MemLp (fun x => pressureTestGradient U z x + m • fderiv ℝ b x) 2 (volume.restrict U) :=
  (Lp.memLp (pressureTestGradient U z)).add (hDb.const_smul m)

private theorem weak_add_bump {Γ : Type*} [MeasurableSpace Γ]
    {U : Set Cartesian} {σ : Measure Γ} (m : ℝ)
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F b : Cartesian → Cartesian} {g trace_b : Γ → Cartesian}
    (hp : MemLp p 2 (volume.restrict U)) (hA : MemLp (fun x => strain (A x)) 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U))
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ u x)) =
        ∫ x in U, ⟪F x, u x⟫_ℝ)
    (hBump : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ b x)) =
      (∫ x in U, ⟪F x, b x⟫_ℝ) + ∫ x, ⟪g x, trace_b x⟫_ℝ ∂σ)
    (z : zeroTraceGraph U) :
    (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x)
      (pressureTestGradient U z x + m • fderiv ℝ b x)) =
      (∫ x in U, ⟪F x, pressureTestVelocity U z x + m • b x⟫_ℝ) +
        ∫ x, ⟪g x, m • trace_b x⟫_ℝ ∂σ := by
  have hS : MemLp (fun x => stress 1 (p x) (A x) + Φ x) 2 (volume.restrict U) :=
    memLp_stress_add_of_strain (A := A) hp hA hΦ
  have hZeroTest : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x)
      (pressureTestGradient U z x)) = ∫ x in U, ⟪F x, pressureTestVelocity U z x⟫_ℝ :=
    stress_force_identity_zeroTraceGraph (S := fun x => stress 1 (p x) (A x) + Φ x) hS hF hTests z
  exact pressureTest_add_bump_identity m hS (Lp.memLp _) hDb hF (Lp.memLp _) hb hZeroTest hBump

private theorem pressureL2_le_of_meanZero_and_bump_core {Γ : Type*} [MeasurableSpace Γ]
    {U : Set Cartesian} {σ : Measure Γ} {B₀ M Q E C K m : ℝ}
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F b : Cartesian → Cartesian} {g trace_b : Γ → Cartesian}
    (hp : MemLp p 2 (volume.restrict U)) (hA : MemLp (fun x => strain (A x)) 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U)) (hg : MemLp g 2 σ)
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U))
    (hTrace : MemLp trace_b 2 σ)
    (hE : (∫ x in U, gradientDensity (fderiv ℝ b x)) + (∫ x in U, ‖b x‖ ^ 2) +
      (∫ x, ‖trace_b x‖ ^ 2 ∂σ) ≤ E)
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ u x)) =
        ∫ x in U, ⟪F x, u x⟫_ℝ)
    (hBump : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ b x)) =
      (∫ x in U, ⟪F x, b x⟫_ℝ) + ∫ x, ⟪g x, trace_b x⟫_ℝ ∂σ)
    (hC : C = B₀ * (1 + M * Q)) (hK : K = 2 * C ^ 2 + 2 * M ^ 2 * E)
    (z : zeroTraceGraph U)
    (hzDiv : (fun x => divergenceOf (pressureTestGradient U z x)) =ᵐ[volume.restrict U]
      fun x => p x - m * divergenceLp U (hDb.toLp (fderiv ℝ b)) x)
    (hzNorm : ‖z‖ ≤ C * ‖hp.toLp p‖) (hm : |m| ≤ M * ‖hp.toLp p‖) :
    Real.sqrt (∫ x in U, p x ^ 2) ≤
      Real.sqrt (8 * (K + 1)) *
        (Real.sqrt (∫ x in U, strainDensity (A x)) + Real.sqrt (∫ x in U, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in U, ‖F x‖ ^ 2) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂σ)) := by
  have hGrad₀ : 0 ≤ ∫ x in U, gradientDensity (fderiv ℝ b x) :=
    integral_nonneg fun x => gradientDensity_zero_le (fderiv ℝ b x)
  have hVel₀ : 0 ≤ ∫ x in U, ‖b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hTrace₀ : 0 ≤ ∫ x, ‖trace_b x‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hE₀ : 0 ≤ E := (add_nonneg (add_nonneg hGrad₀ hVel₀) hTrace₀).trans hE
  have hK₀ : 0 ≤ K := by rw [hK]; positivity
  have hScaled : 2 * ‖z‖ ^ 2 + 2 * m ^ 2 * E ≤ K * ∫ x in U, p x ^ 2 :=
    scaled_bump_bound_eq hp hC hK hE₀ hzNorm hm
  have hEnergy : (∫ x in U, gradientDensity (pressureTestGradient U z x + m • fderiv ℝ b x)) +
      (∫ x in U, ‖pressureTestVelocity U z x + m • b x‖ ^ 2) +
      (∫ x, ‖m • trace_b x‖ ^ 2 ∂σ) ≤ K * ∫ x in U, p x ^ 2 :=
    (pressureTest_add_bump_energy z hb hDb trace_b m E hE).trans hScaled
  exact pressureL2_le_of_full_divergence_lift (μ := volume.restrict U) (σ := σ) (A := A)
    (B := fun x => pressureTestGradient U z x + m • fderiv ℝ b x)
    (v := fun x => pressureTestVelocity U z x + m • b x)
    (trace_v := fun x => m • trace_b x) hK₀ hp hA hΦ
    (memLp_gradient_add z hDb m) hF (memLp_velocity_add z hb m) hg (hTrace.const_smul m)
    (pressureTest_add_bump_divergence z hDb m hzDiv) hEnergy
    (weak_add_bump m hp hA hΦ hF hb hDb hTests hBump z)

/-- The mean-zero inverse and the smooth bump supply the full nonhomogeneous pressure estimate. -/
theorem pressureL2_le_of_meanZero_and_bump {Γ : Type*} [MeasurableSpace Γ]
    {U : Set Cartesian} (hU : IsBounded U) {σ : Measure Γ} {B₀ M Q E : ℝ}
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F b : Cartesian → Cartesian} {g trace_b : Γ → Cartesian}
    (hp : MemLp p 2 (volume.restrict U)) (hA : MemLp (fun x => strain (A x)) 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U)) (hg : MemLp g 2 σ)
    (B : meanZeroL2 U hU →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : Lp ℝ 2 (volume.restrict U))) (hBNorm : ‖B‖ ≤ B₀)
    (hM : Real.sqrt (((volume : Measure Cartesian).restrict U).real univ) ≤ M)
    (hb : MemLp b 2 (volume.restrict U)) (hDb : MemLp (fderiv ℝ b) 2 (volume.restrict U))
    (hTrace : MemLp trace_b 2 σ)
    (hBumpMean : (∫ x in U, divergenceOf (fderiv ℝ b x)) = 1)
    (hQ : ‖divergenceLp U (hDb.toLp (fderiv ℝ b))‖ ≤ Q)
    (hE : (∫ x in U, gradientDensity (fderiv ℝ b x)) + (∫ x in U, ‖b x‖ ^ 2) +
      (∫ x, ‖trace_b x‖ ^ 2 ∂σ) ≤ E)
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ u x)) =
        ∫ x in U, ⟪F x, u x⟫_ℝ)
    (hBump : (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ b x)) =
      (∫ x in U, ⟪F x, b x⟫_ℝ) + ∫ x, ⟪g x, trace_b x⟫_ℝ ∂σ) :
    Real.sqrt (∫ x in U, p x ^ 2) ≤
      Real.sqrt (8 * ((2 * (B₀ * (1 + M * Q)) ^ 2 + 2 * M ^ 2 * E) + 1)) *
        (Real.sqrt (∫ x in U, strainDensity (A x)) + Real.sqrt (∫ x in U, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in U, ‖F x‖ ^ 2) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂σ)) := by
  have hq₁Mean : (∫ x in U, divergenceLp U (hDb.toLp (fderiv ℝ b)) x) = 1 :=
    (integral_congr_ae (bumpDivergence_coeFn U hDb)).trans hBumpMean
  obtain ⟨z, hzDiv, hzNorm, hm⟩ := exists_meanZero_pressureTest hU hp
    (divergenceLp U (hDb.toLp (fderiv ℝ b))) hq₁Mean B hB hBNorm hM hQ
  exact pressureL2_le_of_meanZero_and_bump_core hp hA hΦ hF hg hb hDb hTrace hE hTests hBump
    rfl rfl z hzDiv hzNorm hm

end

end DropFormation.Manuscript.AppB.Lemma01FullPressure
