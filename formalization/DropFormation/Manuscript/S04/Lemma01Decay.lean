import DropFormation.Definitions.PinchOff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential decay of the scalar response

The coordinate definition controls the forcing factor near the label origin.
A weighted height moment then gives exponential decay of the response.
Dominated convergence transfers the strict unweighted gain to a positive
exponential weight.
-/

namespace DropFormation
namespace Similarity

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The constant ratio of tension to neck height at the selected exponent. -/
noncomputable def qOfDelta (δ : ℝ) : ℝ :=
  (2 * δ - 1) / (2 * (δ - 1))

/-- The dilation rate \(\gamma_0\) in the signed label. -/
noncomputable def responseRate (δ : ℝ) : ℝ :=
  δ * (qOfDelta δ - 1)

/-- The factor \(b\) multiplying the tension perturbation. -/
noncomputable def responseModulation (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  (δ - 1) * (profile δ hδ y - 1) / (profile δ hδ y + (2 * δ - 1))

/-- The density \(\Lambda\psi'(\Lambda)\,d\Lambda\) after changing to the positive height branch. -/
noncomputable def signedResponseDensity (δ x : ℝ) : ℝ :=
  (4 * qOfDelta δ - 3 * x) * heightCoordinate δ x * x ^ (-5 : ℝ)

/-- The height-variable form of the response kernel of §4. The factor two counts the
two signed branches. -/
noncomputable def heightResponse (δ : ℝ) (hδ : 2 < δ) (v : ℝ) : ℝ :=
  2 / (∫ y : ℝ, momentIntegrand δ hδ 4 y) *
    ∫ x in Ioi (1 : ℝ), signedResponseDensity δ x *
      responseModulation δ hδ (Real.exp (-responseRate δ * v) * heightCoordinate δ x)

theorem responseRate_pos {δ : ℝ} (hδ : 2 < δ) : 0 < responseRate δ := by
  unfold responseRate qOfDelta
  have hden : 0 < 2 * (δ - 1) := by linarith
  exact mul_pos (by linarith) (sub_pos.mpr <| (lt_div_iff₀ hden).mpr (by linarith))

theorem continuous_responseModulation (δ : ℝ) (hδ : 2 < δ) :
    Continuous (responseModulation δ hδ) := by
  unfold responseModulation
  exact (continuous_const.mul ((continuous_profile δ hδ).sub continuous_const)).div
    ((continuous_profile δ hδ).add continuous_const) fun y => by
      have := one_le_profile δ hδ y
      linarith

theorem responseModulation_nonneg (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    0 ≤ responseModulation δ hδ y := by
  have := one_le_profile δ hδ y
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The factor \(b\) is bounded at infinity and vanishes quadratically at the origin. -/
theorem responseModulation_le_abs_rpow (δ : ℝ) (hδ : 2 < δ) (y : ℝ) {r : ℝ}
    (hr : 0 < r) (hr₂ : r ≤ 2) : responseModulation δ hδ y ≤ (δ - 1) * |y| ^ r := by
  let f := profile δ hδ y
  let c := 2 * δ - 1
  have hf : 1 ≤ f := one_le_profile δ hδ y
  have hc : 0 < c := by dsimp [c]; linarith
  have hfc : 1 ≤ f + c := by linarith
  have hfc₀ := zero_lt_one.trans_le hfc
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hblarge : responseModulation δ hδ y ≤ δ - 1 := by
    change (δ - 1) * (f - 1) / (f + c) ≤ δ - 1
    exact (div_le_iff₀ hfc₀).mpr (mul_le_mul_of_nonneg_left (by linarith) hδ₁)
  have hK : 1 ≤ (f + c) ^ (c / 2) := Real.one_le_rpow hfc (by positivity)
  have hcoord : Real.sqrt (f - 1) * (f + c) ^ (c / 2) = |y| :=
    heightCoordinate_profile δ hδ y
  have hcoord_sq := congrArg (fun x : ℝ => x ^ 2) hcoord
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hf)] at hcoord_sq
  have hsmall : f - 1 ≤ |y| ^ 2 := by
    rw [← hcoord_sq]
    have h := one_le_pow₀ hK (n := 2)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hf)
  by_cases hy : |y| ≤ 1
  · have hpow : |y| ^ (2 : ℝ) ≤ |y| ^ r :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg y) hy hr.le hr₂
    rw [Real.rpow_two] at hpow
    calc
      responseModulation δ hδ y ≤ (δ - 1) * (f - 1) :=
        div_le_self (mul_nonneg hδ₁ (sub_nonneg.mpr hf)) hfc
      _ ≤ (δ - 1) * |y| ^ r := mul_le_mul_of_nonneg_left (hsmall.trans hpow) hδ₁
  · calc
      responseModulation δ hδ y ≤ δ - 1 := hblarge
      _ ≤ (δ - 1) * |y| ^ r := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (le_of_not_ge hy) hr.le) hδ₁

/-- The weighted response gain on the positive half-line in scalar time. -/
noncomputable def weightedResponseGain (k : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (μ * v) * |k v|

theorem exists_weightedResponseGain_lt_one {k : ℝ → ℝ} (hk : Measurable k)
    {C rate : ℝ} (hC : 0 ≤ C) (hrate : 0 < rate)
    (hdecay : ∀ v : ℝ, 0 < v → |k v| ≤ C * Real.exp (-rate * v))
    (hgain : weightedResponseGain k 0 < 1) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 100 ∧ weightedResponseGain k μ < 1 := by
  let m : ℝ := min (1 / 100) (rate / 2)
  let μ : ℕ → ℝ := fun n => m * (1 / ((n : ℝ) + 1))
  let measure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := fun n v => Real.exp (μ n * v) * |k v|
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hpos (n : ℕ) : 0 < μ n := by dsimp only [μ]; positivity
  have hle (n : ℕ) : μ n ≤ m := by
    dsimp only [μ]
    apply mul_le_of_le_one_right hm.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hμlim : Tendsto μ atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul m
  have hresult : Tendsto (fun n => ∫ v, F n v ∂measure) atTop
      (𝓝 (∫ v, |k v| ∂measure)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => C * Real.exp (-(rate / 2) * v))
    · intro n
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        (continuous_abs.measurable.comp hk)).aestronglyMeasurable
    · exact (integrableOn_exp_mul_Ioi (a := -(rate / 2)) (by linarith) 0).const_mul C
    · intro n
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
        measurableSet_Ioi] with v hv
      have hv₀ : 0 < v := hv
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
      calc
        Real.exp (μ n * v) * |k v| ≤ Real.exp (μ n * v) * (C * Real.exp (-rate * v)) :=
          mul_le_mul_of_nonneg_left (hdecay v hv₀) (Real.exp_nonneg _)
        _ = C * Real.exp (μ n * v + -rate * v) := by rw [Real.exp_add, mul_left_comm]
        _ ≤ C * Real.exp (-(rate / 2) * v) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          have hn : μ n ≤ rate / 2 := (hle n).trans (min_le_right _ _)
          nlinarith [mul_le_mul_of_nonneg_right hn hv₀.le]
    · refine Eventually.of_forall fun v => ?_
      have hμv := (Real.continuous_exp.continuousAt.tendsto.comp (hμlim.mul_const v)).mul_const |k v|
      simpa only [zero_mul, Real.exp_zero, one_mul, F, Function.comp_apply] using hμv
  have hlimlt : (∫ v, |k v| ∂measure) < 1 := by
    simpa only [weightedResponseGain, zero_mul, Real.exp_zero, one_mul] using hgain
  obtain ⟨n, hn⟩ := (hresult.eventually (gt_mem_nhds hlimlt)).exists
  exact ⟨μ n, hpos n, (hle n).trans (min_le_left _ _), hn⟩

/-- The height density for the \(r\)-weighted absolute moment of the kernel. -/
noncomputable def weightedHeightDensity (δ r x : ℝ) : ℝ :=
  |signedResponseDensity δ x| * heightCoordinate δ x ^ r

private noncomputable def coordinateGrowthConstant (δ : ℝ) : ℝ :=
  (1 + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)

private theorem heightCoordinate_le_const_mul_rpow {δ x : ℝ} (hδ : 2 < δ) (hx : 1 ≤ x) :
    heightCoordinate δ x ≤ coordinateGrowthConstant δ * x ^ δ := by
  let c : ℝ := 2 * δ - 1
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hs : Real.sqrt (x - 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have hpow :
      (x + c) ^ (c / 2) ≤ (x * (1 + c)) ^ (c / 2) :=
    Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hc]) (by positivity)
  change Real.sqrt (x - 1) * (x + c) ^ (c / 2) ≤ (1 + c) ^ (c / 2) * x ^ δ
  calc
    _ ≤ Real.sqrt x * (x * (1 + c)) ^ (c / 2) :=
      mul_le_mul hs hpow (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
    _ = (1 + c) ^ (c / 2) * x ^ δ := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hx₀.le (by positivity : 0 ≤ 1 + c)]
      calc
        x ^ (1 / 2 : ℝ) * (x ^ (c / 2) * (1 + c) ^ (c / 2)) =
          (1 + c) ^ (c / 2) * (x ^ (1 / 2 : ℝ) * x ^ (c / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hx₀, show (1 / 2 : ℝ) + c / 2 = δ by dsimp [c]; ring]

private theorem continuousOn_signedResponseDensity {δ : ℝ} (hδ : 2 < δ) :
    ContinuousOn (signedResponseDensity δ) (Ioi (1 : ℝ)) := by
  have hp : ContinuousOn (fun x : ℝ => x ^ (-5 : ℝ)) (Ioi (1 : ℝ)) :=
    continuous_id.continuousOn.rpow_const fun x hx =>
      Or.inl (zero_lt_one.trans (show 1 < x from hx)).ne'
  exact (((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).mul
    (continuous_heightCoordinate hδ).continuousOn).mul hp

theorem integrableOn_weightedHeightDensity {δ r : ℝ} (hδ : 2 < δ) (hr : 0 < r)
    (hrν : r < 3 / δ - 1) :
    IntegrableOn (weightedHeightDensity δ r) (Ioi (1 : ℝ)) := by
  let C := (|4 * qOfDelta δ| + 3) * coordinateGrowthConstant δ ^ (1 + r)
  have hδ₀ : 0 < δ := by linarith
  have hexp : δ * (1 + r) - 4 < -1 := by
    have hmul : (r + 1) * δ < 3 := (lt_div_iff₀ hδ₀).mp (by linarith)
    nlinarith
  have hg := (integrableOn_Ioi_rpow_of_lt hexp (by norm_num : (0 : ℝ) < 1)).const_mul C
  have hcont : ContinuousOn (weightedHeightDensity δ r) (Ioi (1 : ℝ)) :=
    (continuousOn_signedResponseDensity hδ).abs.mul
      ((Real.continuous_rpow_const hr.le).comp (continuous_heightCoordinate hδ)).continuousOn
  refine hg.mono (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans (show 1 < x from hx)
  have hx₁ : 1 ≤ x := (show 1 < x from hx).le
  have hZ := heightCoordinate_nonneg hδ hx₁
  have hZr := Real.rpow_nonneg hZ r
  have hGrowth : 0 ≤ coordinateGrowthConstant δ := Real.rpow_nonneg (by linarith) _
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.rpow_nonneg hGrowth _)
  have hCx : 0 ≤ C * x ^ (δ * (1 + r) - 4) := mul_nonneg hC (Real.rpow_nonneg hx₀.le _)
  simp only [Real.norm_eq_abs]
  unfold weightedHeightDensity
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hZr), abs_of_nonneg hCx]
  have hlin : |4 * qOfDelta δ - 3 * x| ≤ (|4 * qOfDelta δ| + 3) * x := by
    calc
      |4 * qOfDelta δ - 3 * x| ≤ |4 * qOfDelta δ| + |3 * x| := abs_sub _ _
      _ ≤ (|4 * qOfDelta δ| + 3) * x := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 3 * x), add_mul]
        linarith [le_mul_of_one_le_right (abs_nonneg (4 * qOfDelta δ)) hx₁]
  have hb : heightCoordinate δ x ^ (1 + r) ≤
      (coordinateGrowthConstant δ * x ^ δ) ^ (1 + r) :=
    Real.rpow_le_rpow hZ (heightCoordinate_le_const_mul_rpow hδ hx₁) (by linarith)
  unfold signedResponseDensity
  rw [abs_mul, abs_mul, abs_of_nonneg hZ, abs_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  calc
    _ = |4 * qOfDelta δ - 3 * x| * heightCoordinate δ x ^ (1 + r) * x ^ (-5 : ℝ) := by
      rw [Real.rpow_one_add' hZ (by linarith)]
      ring
    _ ≤ ((|4 * qOfDelta δ| + 3) * x) *
        ((coordinateGrowthConstant δ * x ^ δ) ^ (1 + r)) * x ^ (-5 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hlin hb (Real.rpow_nonneg hZ _) (by positivity))
        (Real.rpow_nonneg hx₀.le _)
    _ = C * x ^ (δ * (1 + r) - 4) := by
      rw [Real.mul_rpow hGrowth (Real.rpow_nonneg hx₀.le _),
        ← Real.rpow_mul hx₀.le]
      calc
        _ = C * ((x ^ (δ * (1 + r))) * (x ^ (-5 : ℝ) * x)) := by dsimp [C]; ring
        _ = _ := by
          rw [← Real.rpow_add_one hx₀.ne', ← Real.rpow_add hx₀,
            show δ * (1 + r) + (-5 + 1) = δ * (1 + r) - 4 by ring]

private theorem measurable_signedResponseDensity {δ : ℝ} (hδ : 2 < δ) :
    Measurable (signedResponseDensity δ) := by
  have hp : (fun x : ℝ => x ^ (-5 : ℝ)) = fun x => (x ^ (5 : ℕ))⁻¹ := by
    funext x
    norm_num
  unfold signedResponseDensity
  have hpoly : Continuous (fun x : ℝ => (4 * qOfDelta δ - 3 * x) * heightCoordinate δ x) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul (continuous_heightCoordinate hδ)
  rw [show (fun x : ℝ => (4 * qOfDelta δ - 3 * x) * heightCoordinate δ x * x ^ (-5 : ℝ)) =
    (fun x : ℝ => (4 * qOfDelta δ - 3 * x) * heightCoordinate δ x * (x ^ (5 : ℕ))⁻¹) by
      funext x
      rw [congrFun hp x]]
  exact hpoly.measurable.mul ((continuous_id.pow 5).measurable.inv)

private theorem stronglyMeasurable_heightResponseIntegrand {δ : ℝ} (hδ : 2 < δ) :
    StronglyMeasurable (fun z : ℝ × ℝ => signedResponseDensity δ z.2 *
      responseModulation δ hδ (Real.exp (-responseRate δ * z.1) * heightCoordinate δ z.2)) := by
  have hComp : Continuous (fun z : ℝ × ℝ => responseModulation δ hδ
      (Real.exp (-responseRate δ * z.1) * heightCoordinate δ z.2)) :=
    (continuous_responseModulation δ hδ).comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        ((continuous_heightCoordinate hδ).comp continuous_snd))
  exact (((measurable_signedResponseDensity hδ).comp measurable_snd).mul
    hComp.measurable).stronglyMeasurable

theorem measurable_heightResponse {δ : ℝ} (hδ : 2 < δ) : Measurable (heightResponse δ hδ) :=
  measurable_const.mul ((stronglyMeasurable_heightResponseIntegrand hδ).integral_prod_right'
    (ν := volume.restrict (Ioi (1 : ℝ)))).measurable

theorem norm_heightResponseIntegrand_le {δ r : ℝ} (hδ : 2 < δ)
    (hr : 0 < r) (hr₂ : r ≤ 2) (v x : ℝ) (hx : 1 ≤ x) :
    ‖signedResponseDensity δ x * responseModulation δ hδ
        (Real.exp (-responseRate δ * v) * heightCoordinate δ x)‖ ≤
      ((δ - 1) * Real.exp (-(r * responseRate δ) * v)) * weightedHeightDensity δ r x := by
  have hZ := heightCoordinate_nonneg hδ hx
  let y := Real.exp (-responseRate δ * v) * heightCoordinate δ x
  have hy : 0 ≤ y := mul_nonneg (Real.exp_nonneg _) hZ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (responseModulation_nonneg δ hδ _)]
  calc
    _ ≤ |signedResponseDensity δ x| * ((δ - 1) * |y| ^ r) :=
      mul_le_mul_of_nonneg_left (responseModulation_le_abs_rpow δ hδ y hr hr₂) (abs_nonneg _)
    _ = _ := by
      rw [abs_of_nonneg hy]
      dsimp only [y, weightedHeightDensity]
      rw [Real.mul_rpow (Real.exp_nonneg _) hZ, ← Real.exp_mul]
      rw [show -responseRate δ * v * r = -(r * responseRate δ) * v by ring]
      ring

theorem integrable_heightResponseIntegrand_prod {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    Integrable (fun z : ℝ × ℝ => signedResponseDensity δ z.2 *
      responseModulation δ hδ (Real.exp (-responseRate δ * z.1) * heightCoordinate δ z.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  let r : ℝ := (3 / δ - 1) / 2
  have hδ₀ : 0 < δ := by linarith
  have hν : 0 < 3 / δ - 1 :=
    sub_pos.mpr ((lt_div_iff₀ hδ₀).mpr (by linarith))
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrν : r < 3 / δ - 1 := by dsimp only [r]; linarith
  have hr₂ : r ≤ 2 := by
    have hh : 3 / δ < 3 := (div_lt_iff₀ hδ₀).mpr (by linarith)
    linarith
  have hB := (integrableOn_exp_mul_Ioi (a := -(r * responseRate δ))
    (neg_neg_of_pos (mul_pos hr (responseRate_pos hδ))) 0).const_mul (δ - 1)
  have hW := integrableOn_weightedHeightDensity hδ hr hrν
  have hProd := hB.mul_prod hW
  refine Integrable.mono hProd (stronglyMeasurable_heightResponseIntegrand hδ).aestronglyMeasurable ?_
  have hx : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), x ∈ Ioi (1 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hPair : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ))),
      z.2 ∈ Ioi (1 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      (Eventually.of_forall fun _ => hx)
  filter_upwards [hPair] with z hz
  exact (norm_heightResponseIntegrand_le hδ hr hr₂ z.1 z.2 (show 1 < z.2 from hz).le).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)

theorem heightResponse_exponential_bound {δ r : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    (hr : 0 < r) (hrν : r < 3 / δ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
      |heightResponse δ hδ v| ≤ C * Real.exp (-(r * responseRate δ) * v) := by
  let j : ℝ := ∫ y : ℝ, momentIntegrand δ hδ 4 y
  let w := weightedHeightDensity δ r
  let A : ℝ := ∫ x in Ioi (1 : ℝ), w x
  have hj : 0 < j := integral_inv_profile_pow_pos δ hδ 4 (by norm_num; linarith)
  have hIntW : IntegrableOn w (Ioi (1 : ℝ)) :=
    integrableOn_weightedHeightDensity hδ hr hrν
  have hA : 0 ≤ A := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (heightCoordinate_nonneg hδ (show 1 < x from hx).le) _)
  have hr₂ : r ≤ 2 := by
    have hh : 3 / δ < 3 := (div_lt_iff₀ (by linarith : 0 < δ)).mpr (by linarith)
    linarith
  have hprefactor : 0 ≤ 2 / j := div_nonneg (by norm_num) hj.le
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  refine ⟨(2 / j) * (δ - 1) * A, mul_nonneg (mul_nonneg hprefactor hδ₁) hA, ?_⟩
  intro v
  let B : ℝ := (δ - 1) * Real.exp (-(r * responseRate δ) * v)
  let f := fun x : ℝ => signedResponseDensity δ x * responseModulation δ hδ
    (Real.exp (-responseRate δ * v) * heightCoordinate δ x)
  have hDom (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) : ‖f x‖ ≤ B * w x :=
    norm_heightResponseIntegrand_le hδ hr hr₂ v x (show 1 < x from hx).le
  have hDomInt : IntegrableOn (fun x => B * w x) (Ioi (1 : ℝ)) := hIntW.const_mul B
  have hContF : ContinuousOn f (Ioi (1 : ℝ)) :=
    (continuousOn_signedResponseDensity hδ).mul
      (((continuous_responseModulation δ hδ).comp
        (continuous_const.mul (continuous_heightCoordinate hδ))).continuousOn)
  have hIntF : IntegrableOn f (Ioi (1 : ℝ)) := by
    refine Integrable.mono hDomInt (hContF.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hDom x hx).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have hbound : |∫ x in Ioi (1 : ℝ), f x| ≤ B * A := by
    have hnorm : |∫ x in Ioi (1 : ℝ), f x| ≤ ∫ x in Ioi (1 : ℝ), ‖f x‖ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (1 : ℝ))) f)
    have hinside := setIntegral_mono_on hIntF.norm hDomInt measurableSet_Ioi hDom
    rw [integral_const_mul] at hinside
    exact hnorm.trans hinside
  change |(2 / j) * ∫ x in Ioi (1 : ℝ), f x| ≤ _
  rw [abs_mul, abs_of_nonneg hprefactor]
  calc
    _ ≤ (2 / j) * (B * A) := mul_le_mul_of_nonneg_left hbound hprefactor
    _ = _ := by dsimp only [B]; ring

/-- The weighted estimate follows from the unweighted estimate once the kernel
decay in Lemma 4.1 has supplied an integrable majorant. -/
theorem exists_weighted_heightResponseGain_lt_one {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    (hgain : weightedResponseGain (heightResponse δ hδ) 0 < 1) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 100 ∧ weightedResponseGain (heightResponse δ hδ) μ < 1 := by
  let r : ℝ := (3 / δ - 1) / 2
  have hν : 0 < 3 / δ - 1 :=
    sub_pos.mpr ((lt_div_iff₀ (by linarith : 0 < δ)).mpr (by linarith))
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨C, hC₀, hC⟩ := heightResponse_exponential_bound hδ hδ' hr (by dsimp [r]; linarith)
  exact exists_weightedResponseGain_lt_one (measurable_heightResponse hδ) hC₀
    (mul_pos hr (responseRate_pos hδ)) (fun v _ => hC v) hgain

end Similarity
end DropFormation
