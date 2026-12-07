import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# The full local pressure estimate with an added stress

Test the weak traction law by the full divergence lift of the pressure.
The test's volume H¹ and lateral L² bounds absorb the pressure-dependent
part of Young's inequality. The added stress remains in the data term.
-/

namespace DropFormation.Manuscript.AppB.Lemma01Pressure

open Filter MeasureTheory AppC.Lemma02Stress
open scoped InnerProductSpace

noncomputable section

private theorem integrable_sq_norm_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → Cartesian} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private theorem integrable_inner_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → Cartesian} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem memLp_column {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : X → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 μ) (j : Fin 3) :
    MemLp (fun x => A x (EuclideanSpace.single j 1)) 2 μ := by
  let e : Cartesian := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hMeas : AEMeasurable (fun x => A x e) μ :=
    (hA.aestronglyMeasurable.apply_continuousLinearMap e).aemeasurable
  refine hA.of_le_enorm hMeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact enorm_le_iff_norm_le.mpr (by simpa only [he, mul_one] using (A x).le_opNorm e)

private theorem integrable_gradientDensity {μ : Measure Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 μ) :
    Integrable (fun x => gradientDensity (A x)) μ := by
  unfold gradientDensity
  exact integrable_finsetSum Finset.univ fun j _ => integrable_sq_norm_of_memLp (memLp_column hA j)

/-- Two square-integrable Cartesian tensor fields have an integrable Frobenius pairing. -/
theorem integrable_frobeniusPairing {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A B : X → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun x => frobeniusPairing (A x) (B x)) μ := by
  unfold frobeniusPairing
  exact integrable_finsetSum Finset.univ fun j _ =>
    integrable_inner_of_memLp (memLp_column hA j) (memLp_column hB j)

private theorem gradientDensity_nonneg (A : Cartesian →L[ℝ] Cartesian) : 0 ≤ gradientDensity A := by
  unfold gradientDensity
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobeniusPairing_add_left (A Φ B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (A + Φ) B = frobeniusPairing A B + frobeniusPairing Φ B := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

private theorem neg_inner_le_quadratic {d : ℝ} (hd : 0 < d) (X Y : Cartesian) :
    -⟪X, Y⟫_ℝ ≤ d * ‖X‖ ^ 2 + d⁻¹ * ‖Y‖ ^ 2 := by
  refine le_of_mul_le_mul_right ?_ hd
  have hCoeff : (d * ‖X‖ ^ 2 + d⁻¹ * ‖Y‖ ^ 2) * d = d ^ 2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
    field_simp [hd.ne']
  rw [hCoeff]
  have hInner : -⟪X, Y⟫_ℝ ≤ ‖X‖ * ‖Y‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-X) Y
  nlinarith only [mul_le_mul_of_nonneg_right hInner hd.le, sq_nonneg (d * ‖X‖ - ‖Y‖),
    mul_nonneg (mul_nonneg hd.le (norm_nonneg X)) (norm_nonneg Y)]

private theorem integral_le_of_quadratic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g f k : X → ℝ} (d : ℝ) (hg : Integrable g μ) (hf : Integrable f μ) (hk : Integrable k μ)
    (hle : ∀ x, g x ≤ d * f x + d⁻¹ * k x) :
    (∫ x, g x ∂μ) ≤ d * (∫ x, f x ∂μ) + d⁻¹ * ∫ x, k x ∂μ := by
  calc
    _ ≤ ∫ x, d * f x + d⁻¹ * k x ∂μ := integral_mono hg ((hf.const_mul d).add (hk.const_mul d⁻¹)) hle
    _ = _ := by
      rw [integral_add (hf.const_mul d) (hk.const_mul d⁻¹), integral_const_mul, integral_const_mul]

private theorem sqrt_sum_four_le_sum_sqrt {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ a + b + c + d)]
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg d),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg d),
    mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg d)]

/-- The pressure norm is bounded by strain, body force, additional stress, and wall traction. -/
theorem pressureL2_le_of_full_divergence_lift {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Cartesian} {σ : Measure Γ} {K : ℝ} {p : Cartesian → ℝ}
    {A Φ B : Cartesian → Cartesian →L[ℝ] Cartesian} {F v : Cartesian → Cartesian}
    {g trace_v : Γ → Cartesian} (hK : 0 ≤ K)
    (hp : MemLp p 2 μ) (hA : MemLp (fun x => strain (A x)) 2 μ) (hΦ : MemLp Φ 2 μ)
    (hB : MemLp B 2 μ) (hF : MemLp F 2 μ) (hv : MemLp v 2 μ)
    (hg : MemLp g 2 σ) (hvTrace : MemLp trace_v 2 σ)
    (hDiv : ∀ᵐ x ∂μ, divergenceOf (B x) = p x)
    (hLiftNorm : (∫ x, gradientDensity (B x) ∂μ) + (∫ x, ‖v x‖ ^ 2 ∂μ) +
      (∫ x, ‖trace_v x‖ ^ 2 ∂σ) ≤ K * ∫ x, p x ^ 2 ∂μ)
    (hWeak : (∫ x, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (B x) ∂μ) =
      (∫ x, ⟪F x, v x⟫_ℝ ∂μ) + (∫ x, ⟪g x, trace_v x⟫_ℝ ∂σ)) :
    Real.sqrt (∫ x, p x ^ 2 ∂μ) ≤ Real.sqrt (8 * (K + 1)) *
      (Real.sqrt (∫ x, strainDensity (A x) ∂μ) + Real.sqrt (∫ x, gradientDensity (Φ x) ∂μ) +
        Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂σ)) := by
  let d := 4 * (K + 1)
  have hd : 0 < d := by dsimp only [d]; linarith only [hK]
  have hpI := hp.integrable_sq
  have hAI : Integrable (fun x => strainDensity (A x)) μ := integrable_gradientDensity hA
  have hΦI := integrable_gradientDensity hΦ
  have hBI := integrable_gradientDensity hB
  have hFI := integrable_sq_norm_of_memLp hF
  have hvI := integrable_sq_norm_of_memLp hv
  have hgI := integrable_sq_norm_of_memLp hg
  have hvTraceI := integrable_sq_norm_of_memLp hvTrace
  have hAB := integrable_frobeniusPairing hA hB
  have hΦB := integrable_frobeniusPairing hΦ hB
  have hFv := integrable_inner_of_memLp hF hv
  have hgt := integrable_inner_of_memLp hg hvTrace
  have hPair : (fun x => frobeniusPairing (stress 1 (p x) (A x) + Φ x) (B x)) =ᵐ[μ]
      fun x => (2 * frobeniusPairing (strain (A x)) (B x) - p x ^ 2) +
        frobeniusPairing (Φ x) (B x) := by
    filter_upwards [hDiv] with x hx
    rw [frobeniusPairing_add_left, stress_pairing, hx, pow_two]
  have hStress : Integrable (fun x => 2 * frobeniusPairing (strain (A x)) (B x) - p x ^ 2) μ :=
    (hAB.const_mul 2).sub hpI
  rw [integral_congr_ae hPair, integral_add hStress hΦB, integral_sub (hAB.const_mul 2) hpI,
    integral_const_mul] at hWeak
  have hAY := integral_le_of_quadratic d (hAB.const_mul 2) hAI hBI
    (fun x => two_frobeniusPairing_le_quadratic hd (strain (A x)) (B x))
  have hΦY := integral_le_of_quadratic d hΦB hΦI hBI (fun x => by
    have hYoung := two_frobeniusPairing_le_quadratic hd (Φ x) (B x)
    have hPos := add_nonneg (mul_nonneg hd.le (gradientDensity_nonneg (Φ x)))
      (mul_nonneg (inv_nonneg.mpr hd.le) (gradientDensity_nonneg (B x)))
    linarith only [hYoung, hPos])
  have hFY := integral_le_of_quadratic d hFv.neg hFI hvI
    (fun x => neg_inner_le_quadratic hd (F x) (v x))
  have hgY := integral_le_of_quadratic d hgt.neg hgI hvTraceI
    (fun x => neg_inner_le_quadratic hd (g x) (trace_v x))
  rw [integral_const_mul] at hAY
  simp only [Pi.neg_apply, integral_neg] at hFY hgY
  have hA₀ : 0 ≤ ∫ x, strainDensity (A x) ∂μ := integral_nonneg fun _ => strainDensity_nonneg _
  have hΦ₀ : 0 ≤ ∫ x, gradientDensity (Φ x) ∂μ := integral_nonneg fun _ => gradientDensity_nonneg _
  have hF₀ : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hg₀ : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hv₀ : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have htrace₀ : 0 ≤ ∫ x, ‖trace_v x‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hp₀ : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hLiftBound : 2 * (∫ x, gradientDensity (B x) ∂μ) + (∫ x, ‖v x‖ ^ 2 ∂μ) +
      (∫ x, ‖trace_v x‖ ^ 2 ∂σ) ≤ (2 * K) * ∫ x, p x ^ 2 ∂μ := by
    linarith only [hLiftNorm, hv₀, htrace₀]
  have hSmall : d⁻¹ * (2 * K) ≤ 1 / 2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hd).mpr
    dsimp only [d]
    linarith only [hK]
  have hAbsorb := mul_le_mul_of_nonneg_left hLiftBound (inv_nonneg.mpr hd.le)
  have hHalf := mul_le_mul_of_nonneg_right hSmall hp₀
  have hEnergy : (∫ x, p x ^ 2 ∂μ) ≤ (2 * d) *
      ((∫ x, strainDensity (A x) ∂μ) + (∫ x, gradientDensity (Φ x) ∂μ) +
        (∫ x, ‖F x‖ ^ 2 ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂σ)) := by
    nlinarith only [hWeak, hAY, hΦY, hFY, hgY, hAbsorb, hHalf]
  have hNorm := Real.sqrt_le_sqrt hEnergy
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * d)] at hNorm
  have hTotal := mul_le_mul_of_nonneg_left (sqrt_sum_four_le_sum_sqrt hA₀ hΦ₀ hF₀ hg₀)
    (Real.sqrt_nonneg (2 * d))
  have hCoef : 2 * d = 8 * (K + 1) := by dsimp only [d]; ring
  simpa only [hCoef] using hNorm.trans hTotal

end

end DropFormation.Manuscript.AppB.Lemma01Pressure
