import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S04.Lemma01Decay
import DropFormation.Manuscript.S04.Prop02MovingEndpoint
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 4.2, the finite-time linear response

The modulation response and its derivative vanish quadratically after multiplication
by the signed coordinate. The characteristic change of variables gives the weighted
bounds for the linear response and its spatial derivative.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02Volterra

open Similarity

theorem responseModulation_analyticAt (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    AnalyticAt ℝ (responseModulation δ hδ) u := by
  have hf := analyticAt_profile δ hδ u
  have hden : profile δ hδ u + (2 * δ - 1) ≠ 0 := by
    linarith [one_le_profile δ hδ u]
  unfold responseModulation
  exact (analyticAt_const.mul (hf.sub analyticAt_const)).div (hf.add analyticAt_const) hden

private theorem responseModulation_even (δ : ℝ) (hδ : 2 < δ) :
    Function.Even (responseModulation δ hδ) := by
  intro u
  simp only [responseModulation, profile_even δ hδ u]

private theorem responseModulation_zero (δ : ℝ) (hδ : 2 < δ) :
    responseModulation δ hδ 0 = 0 := by
  simp [responseModulation, profile_zero]

theorem mul_deriv_responseModulation (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    u * deriv (responseModulation δ hδ) u =
      2 * responseModulation δ hδ u / profile δ hδ u := by
  let b := responseModulation δ hδ
  let f := profile δ hδ
  let c := 2 * δ - 1
  have hδ₀ : 0 < δ := by linarith
  have hF : 0 < f u := zero_lt_one.trans_le (one_le_profile δ hδ u)
  have hC : 0 < f u + c := by dsimp [c]; linarith [one_le_profile δ hδ u]
  have hf := (analyticAt_profile δ hδ u).differentiableAt.hasDerivAt
  have hb := ((hf.sub_const 1).const_mul (δ - 1)).div (hf.add_const c) hC.ne'
  have hb' : deriv b u = ((δ - 1) * (c + 1) / (f u + c) ^ 2) * deriv f u := by
    rw [show deriv b u = _ from hb.deriv]
    change ((δ - 1) * deriv f u * (f u + c) - (δ - 1) * (f u - 1) * deriv f u) /
      (f u + c) ^ 2 = _
    ring
  have hP := profile_deriv_mul_label δ hδ u
  change u * deriv f u = (f u - 1) * (f u + c) / (δ * f u) at hP
  change u * deriv b u = 2 * ((δ - 1) * (f u - 1) / (f u + c)) / f u
  let C := (δ - 1) * (c + 1) / (f u + c) ^ 2
  change deriv b u = C * deriv f u at hb'
  rw [hb', show u * (C * deriv f u) = C * (u * deriv f u) by ring, hP]
  unfold C
  field_simp [hδ₀.ne', hF.ne', hC.ne']
  unfold c
  ring

theorem responseModulation_le_cap (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    responseModulation δ hδ u ≤ (δ - 1) * min 1 (u ^ 2) := by
  have hcoef : 0 ≤ δ - 1 := by linarith
  have hf := one_le_profile δ hδ u
  have hd : 0 < profile δ hδ u + (2 * δ - 1) := by linarith
  have h1 : responseModulation δ hδ u ≤ δ - 1 := by
    apply (div_le_iff₀ hd).mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hcoef
  have h2 := responseModulation_le_abs_rpow δ hδ u (r := 2) (by norm_num) le_rfl
  rw [Real.rpow_two, sq_abs] at h2
  rw [mul_min_of_nonneg _ _ hcoef, mul_one]
  exact le_min h1 h2

theorem responseModulation_and_deriv_bound (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    |responseModulation δ hδ u| + |u * deriv (responseModulation δ hδ) u| ≤
      (3 * (δ - 1)) * min 1 (u ^ 2) := by
  have hb := responseModulation_nonneg δ hδ u
  have hf := one_le_profile δ hδ u
  have hq : 0 ≤ 2 * responseModulation δ hδ u / profile δ hδ u := by positivity
  rw [mul_deriv_responseModulation, abs_of_nonneg hb, abs_of_nonneg hq]
  have hD := div_le_self (show 0 ≤ 2 * responseModulation δ hδ u by positivity) hf
  linarith [responseModulation_le_cap δ hδ u]

private theorem abs_deriv_responseModulation_le (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    |deriv (responseModulation δ hδ) u| ≤ 2 * (δ - 1) := by
  let b := responseModulation δ hδ
  have hδ' : 0 ≤ 2 * (δ - 1) := by linarith
  by_cases hu : u = 0
  · subst u
    have hEven : (fun t => b (-t)) = b := funext (responseModulation_even δ hδ)
    have h := deriv_comp_neg b 0
    rw [hEven, neg_zero] at h
    have h0 : deriv b 0 = 0 := by linarith only [h]
    change |deriv b 0| ≤ 2 * (δ - 1)
    rwa [h0, abs_zero]
  · have hb := responseModulation_nonneg δ hδ u
    have hf := one_le_profile δ hδ u
    have hcap : min 1 (u ^ 2) ≤ |u| := by
      rw [← sq_abs u]
      by_cases ha : |u| ≤ 1
      · exact (min_le_right _ _).trans (by nlinarith [abs_nonneg u])
      · exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge ha))
    have h : |u| * |deriv b u| ≤ |u| * (2 * (δ - 1)) := by
      rw [← abs_mul, mul_deriv_responseModulation, abs_of_nonneg (by positivity)]
      calc
        _ ≤ 2 * b u := div_le_self (by positivity) hf
        _ ≤ (2 * (δ - 1)) * min 1 (u ^ 2) := by linarith [responseModulation_le_cap δ hδ u]
        _ ≤ (2 * (δ - 1)) * |u| := mul_le_mul_of_nonneg_left hcap hδ'
        _ = _ := mul_comm _ _
    exact (mul_le_mul_iff_of_pos_left (abs_pos.mpr hu)).mp h

/-- The response (B(\sigma,\Lambda)) along the unperturbed dilation. -/
def chartLinearResponse (δ : ℝ) (hδ : 2 < δ) (p : ℝ → ℝ) (σ y : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..σ, p r *
    responseModulation δ hδ (Real.exp (-responseRate δ * (σ - r)) * y)

theorem hasDerivAt_chartLinearResponse {δ σ : ℝ} (hδ : 2 < δ) (hσ : 0 ≤ σ)
    {p : ℝ → ℝ} (hp : Continuous p) (y : ℝ) :
    HasDerivAt (chartLinearResponse δ hδ p σ)
      (∫ r in (0 : ℝ)..σ, p r * (deriv (responseModulation δ hδ)
        (Real.exp (-responseRate δ * (σ - r)) * y) * Real.exp (-responseRate δ * (σ - r)))) y := by
  let γ := responseRate δ
  let b := responseModulation δ hδ
  let E (r : ℝ) := Real.exp (-γ * (σ - r))
  let F (x r : ℝ) := p r * b (E r * x)
  let F' (x r : ℝ) := p r * (deriv b (E r * x) * E r)
  have hE : Continuous E := by unfold E; fun_prop
  have hF (x : ℝ) : Continuous (F x) :=
    hp.mul ((continuous_responseModulation δ hδ).comp (hE.mul continuous_const))
  have hDb : Continuous (deriv b) :=
    continuous_iff_continuousAt.mpr (fun u => (responseModulation_analyticAt δ hδ u).deriv.continuousAt)
  have hF' (x : ℝ) : Continuous (F' x) := hp.mul ((hDb.comp (hE.mul continuous_const)).mul hE)
  have hbound : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) σ → ∀ x ∈ (univ : Set ℝ),
      ‖F' x r‖ ≤ |p r| * (2 * (δ - 1)) := by
    apply ae_of_all
    intro r hr x _
    rw [uIoc_of_le hσ] at hr
    have hγ : 0 ≤ γ := (responseRate_pos hδ).le
    have hEr : E r ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hγ) (sub_nonneg.mpr hr.2))
    have hE₀ : 0 ≤ E r := Real.exp_nonneg _
    simp only [F', Real.norm_eq_abs, abs_mul, abs_of_nonneg hE₀]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (abs_deriv_responseModulation_le δ hδ (E r * x)) hE₀).trans
      ((mul_le_mul_of_nonneg_left hEr (by linarith)).trans_eq (mul_one _))
  have hDiff : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) σ → ∀ x ∈ (univ : Set ℝ),
      HasDerivAt (fun x => F x r) (F' x r) x := by
    apply ae_of_all
    intro r _ x _
    have hInner : HasDerivAt (fun t => E r * t) (E r) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (E r)
    exact (((responseModulation_analyticAt δ hδ (E r * x)).differentiableAt.hasDerivAt).comp x
      hInner).const_mul (p r)
  have hDom : IntervalIntegrable (fun r => |p r| * (2 * (δ - 1))) volume 0 σ :=
    (hp.abs.mul continuous_const).intervalIntegrable 0 σ
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable))
    ((hF y).intervalIntegrable 0 σ) (hF' y).aestronglyMeasurable hbound hDom hDiff).2

private def capWeight (θ u : ℝ) : ℝ := min 1 (u ^ 2) * u ^ (-1 - θ)

private theorem capWeight_nonneg {θ u : ℝ} (hu : 0 ≤ u) : 0 ≤ capWeight θ u :=
  mul_nonneg (le_min zero_le_one (sq_nonneg u)) (Real.rpow_nonneg hu _)

private theorem capWeight_integral {θ : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2) :
    IntegrableOn (capWeight θ) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), capWeight θ u) = (2 - θ)⁻¹ + θ⁻¹ := by
  have hLow (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : capWeight θ u = u ^ (1 - θ) := by
    have hu₁ : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    unfold capWeight
    rw [min_eq_right hu₁, ← Real.rpow_two, ← Real.rpow_add hu.1]
    congr 1
    ring
  have hHigh (u : ℝ) (hu : u ∈ Ioi (1 : ℝ)) : capWeight θ u = u ^ (-1 - θ) := by
    have hu₁ : 1 ≤ u ^ 2 := by nlinarith [show 1 < u from hu]
    simp only [capWeight, min_eq_left hu₁, one_mul]
  have hLowPow : IntervalIntegrable (fun u : ℝ => u ^ (1 - θ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hLowIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hLowPow
  have hHighPow := integrableOn_Ioi_rpow_of_lt (a := -1 - θ) (by linarith) zero_lt_one
  have hLowInt := hLowIoc.congr_fun (fun u hu => (hLow u hu).symm) measurableSet_Ioc
  have hHighInt := hHighPow.congr_fun (fun u hu => (hHigh u hu).symm) measurableSet_Ioi
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext u
    constructor
    · rintro (h | h)
      · exact h.1
      · exact zero_lt_one.trans (show 1 < u from h)
    · intro h
      by_cases hu : u ≤ 1
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (lt_of_not_ge hu)
  have hDisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  constructor
  · rw [← hUnion]
    exact hLowInt.union hHighInt
  · rw [← hUnion, setIntegral_union hDisj measurableSet_Ioi hLowInt hHighInt]
    have h₁ : (∫ u in Ioc (0 : ℝ) 1, capWeight θ u) = (2 - θ)⁻¹ := by
      rw [setIntegral_congr_fun measurableSet_Ioc hLow, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]
      have hpow : 1 - θ + 1 = 2 - θ := by ring
      rw [hpow, Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
    have h₂ : (∫ u in Ioi (1 : ℝ), capWeight θ u) = θ⁻¹ := by
      rw [setIntegral_congr_fun measurableSet_Ioi hHigh, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      rw [Real.one_rpow, show -1 - θ + 1 = -θ by ring, div_neg, neg_div, neg_neg, one_div]
    rw [h₁, h₂]

private theorem weighted_cap_integral_le {γ θ σ a : ℝ} (hγ : 0 < γ) (hθ : 0 < θ)
    (hθ₂ : θ < 2) (hσ : 0 ≤ σ) (ha : 0 < a) :
    (∫ r in (0 : ℝ)..σ, Real.exp (-(γ * θ) * r) *
      min 1 ((Real.exp (-γ * (σ - r)) * a) ^ 2)) ≤
      (Real.exp (-(γ * θ) * σ) * a ^ θ / γ) * ((2 - θ)⁻¹ + θ⁻¹) := by
  let u (r : ℝ) := Real.exp (-γ * (σ - r)) * a
  let F := capWeight θ
  let C := Real.exp (-(γ * θ) * σ) * a ^ θ / γ
  have hu (r : ℝ) : 0 < u r := mul_pos (Real.exp_pos _) ha
  have hDu (r : ℝ) : HasDerivAt u (γ * u r) r := by
    have hArg : HasDerivAt (fun t : ℝ => -γ * (σ - t)) γ r := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, neg_mul, mul_neg, neg_neg, mul_one] using
        ((hasDerivAt_const r σ).sub (hasDerivAt_id r)).const_mul (-γ)
    simpa only [u, ← mul_assoc, mul_comm (Real.exp _) γ] using hArg.exp.mul_const a
  have hCont : Continuous u := by unfold u; fun_prop
  have hContF : ContinuousOn F (Ioi (0 : ℝ)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact ((continuousAt_const.min (continuousAt_id.pow 2)).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))))
  have hSubst : (∫ r in (0 : ℝ)..σ, (F ∘ u) r * (γ * u r)) = ∫ v in u 0..u σ, F v :=
    intervalIntegral.integral_comp_mul_deriv' (fun r _ => hDu r)
      (continuous_const.mul hCont).continuousOn
      (hContF.mono (by rintro _ ⟨r, _, rfl⟩; exact hu r))
  have hEq (r : ℝ) : Real.exp (-(γ * θ) * r) * min 1 (u r ^ 2) = C * ((F ∘ u) r * (γ * u r)) := by
    have hShift : (u r) ^ (-1 - θ) * u r = (u r) ^ (-θ) := by
      rw [← Real.rpow_add_one (hu r).ne']
      congr 1
      ring
    have hScale : (u r) ^ (-θ) = Real.exp ((γ * θ) * (σ - r)) * a ^ (-θ) := by
      unfold u
      rw [Real.mul_rpow (Real.exp_nonneg _) ha.le, ← Real.exp_mul]
      congr 2
      ring
    have hP : a ^ θ * a ^ (-θ) = 1 := by
      rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    have hExp : Real.exp (-(γ * θ) * σ) * Real.exp ((γ * θ) * (σ - r)) =
        Real.exp (-(γ * θ) * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.exp (-(γ * θ) * σ) * Real.exp ((γ * θ) * (σ - r))) *
          (a ^ θ * a ^ (-θ)) * min 1 (u r ^ 2) := by rw [hExp, hP, mul_one]
      _ = C * ((F ∘ u) r * (γ * u r)) := by
        simp only [C, F, Function.comp_apply, capWeight]
        rw [show min 1 (u r ^ 2) * (u r) ^ (-1 - θ) * (γ * u r) =
          γ * min 1 (u r ^ 2) * ((u r) ^ (-1 - θ) * u r) by ring, hShift, hScale]
        field_simp [hγ.ne']
  have huσ : u σ = a := by simp [u]
  have hu0_le : u 0 ≤ u σ := by
    rw [huσ]
    unfold u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (sub_nonneg.mpr hσ))) ha.le
  have hC : 0 ≤ C := by positivity
  obtain ⟨hInt, hEval⟩ := capWeight_integral hθ hθ₂
  calc
    _ = C * ∫ r in (0 : ℝ)..σ, (F ∘ u) r * (γ * u r) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ => hEq r
    _ = C * ∫ v in u 0..u σ, F v := by rw [hSubst]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [intervalIntegral.integral_of_le hu0_le, ← hEval]
      change (∫ v in Ioc (u 0) (u σ), capWeight θ v) ≤ ∫ v in Ioi (0 : ℝ), capWeight θ v
      apply setIntegral_mono_set hInt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact capWeight_nonneg (le_of_lt hv)
      · exact Eventually.of_forall fun v hv => (hu 0).trans hv.1

private theorem interval_abs_le_of_continuous {F G : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hF : Continuous F) (hG : Continuous G) (h : ∀ r ∈ Icc (0 : ℝ) σ, |F r| ≤ G r) :
    |∫ r in (0 : ℝ)..σ, F r| ≤ ∫ r in (0 : ℝ)..σ, G r := by
  exact (intervalIntegral.abs_integral_le_integral_abs hσ).trans
    (intervalIntegral.integral_mono_on hσ (hF.abs.intervalIntegrable 0 σ)
      (hG.intervalIntegrable 0 σ) h)

/-- Weighted bounds for the linear response and its logarithmic spatial derivative. -/
theorem chartLinearResponse_and_deriv_le {δ θ σ η : ℝ} (hδ : 2 < δ)
    (hθ : 0 < θ) (hθ₂ : θ < 2) (hσ : 0 ≤ σ) (hη : 0 ≤ η) {p : ℝ → ℝ}
    (hp : Continuous p) (hpη : ∀ r ∈ Icc (0 : ℝ) σ, |p r| ≤ η * Real.exp (-(responseRate δ * θ) * r))
    (y : ℝ) :
    |chartLinearResponse δ hδ p σ y| + |y * deriv (chartLinearResponse δ hδ p σ) y| ≤
      ((3 * (δ - 1)) * η * (((2 - θ)⁻¹ + θ⁻¹) / responseRate δ)) *
        (Real.exp (-(responseRate δ * θ) * σ) * |y| ^ θ) := by
  let γ := responseRate δ
  let b := responseModulation δ hδ
  let E (r : ℝ) := Real.exp (-γ * (σ - r))
  let K (r : ℝ) := Real.exp (-(γ * θ) * r) * min 1 ((E r * |y|) ^ 2)
  let F (r : ℝ) := p r * b (E r * y)
  let F' (r : ℝ) := p r * ((E r * y) * deriv b (E r * y))
  have hγ : 0 < γ := responseRate_pos hδ
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hCoef : 0 ≤ (2 - θ)⁻¹ + θ⁻¹ := add_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr hθ.le)
  have hD := (hasDerivAt_chartLinearResponse hδ hσ hp y).deriv
  have hF'Eq : y * deriv (chartLinearResponse δ hδ p σ) y = ∫ r in (0 : ℝ)..σ, F' r := by
    rw [hD, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp only [F', b, E, γ]
    ring
  change |∫ r in (0 : ℝ)..σ, F r| + |y * deriv (chartLinearResponse δ hδ p σ) y| ≤ _
  rw [hF'Eq]
  by_cases hy : y = 0
  · subst y
    have hzero : (∫ r in (0 : ℝ)..σ, p r * b (E r * (0 : ℝ))) = 0 := by
      simp only [b, mul_zero, responseModulation_zero, intervalIntegral.integral_zero]
    have hzero' : (∫ r in (0 : ℝ)..σ, p r * ((E r * (0 : ℝ)) * deriv b (E r * (0 : ℝ)))) = 0 := by simp
    change |∫ r in (0 : ℝ)..σ, p r * b (E r * (0 : ℝ))| +
      |∫ r in (0 : ℝ)..σ, p r * ((E r * (0 : ℝ)) * deriv b (E r * (0 : ℝ)))| ≤ _
    rw [hzero, hzero', abs_zero, add_zero]
    positivity
  · have hE : Continuous E := by unfold E; fun_prop
    have hU : Continuous (fun r => E r * y) := hE.mul continuous_const
    have hK : Continuous K := by unfold K; fun_prop
    have hF : Continuous F := hp.mul ((continuous_responseModulation δ hδ).comp hU)
    have hDb : Continuous (deriv b) := continuous_iff_continuousAt.mpr
      (fun u => (responseModulation_analyticAt δ hδ u).deriv.continuousAt)
    have hF' : Continuous F' := hp.mul (hU.mul (hDb.comp hU))
    have hSq (r : ℝ) : (E r * y) ^ 2 = (E r * |y|) ^ 2 := by
      conv_lhs => rw [← sq_abs (E r * y), abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hB (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : |F r| ≤ (η * (δ - 1)) * K r := by
      rw [show F r = p r * b (E r * y) from rfl, abs_mul,
        abs_of_nonneg (responseModulation_nonneg δ hδ (E r * y))]
      calc
        _ ≤ (η * Real.exp (-(γ * θ) * r)) * ((δ - 1) * min 1 ((E r * y) ^ 2)) :=
          mul_le_mul (hpη r hr) (responseModulation_le_cap δ hδ (E r * y))
            (responseModulation_nonneg δ hδ _) (by positivity)
        _ = _ := by rw [hSq]; unfold K; ring
    have hD' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : |F' r| ≤ (η * (2 * (δ - 1))) * K r := by
      rw [show F' r = p r * ((E r * y) * deriv b (E r * y)) from rfl, abs_mul,
        mul_deriv_responseModulation]
      have hB₀ := responseModulation_nonneg δ hδ (E r * y)
      have hF₁ := one_le_profile δ hδ (E r * y)
      have hQuo : 0 ≤ 2 * b (E r * y) / profile δ hδ (E r * y) := by positivity
      change |p r| * |2 * b (E r * y) / profile δ hδ (E r * y)| ≤ _
      rw [abs_of_nonneg hQuo]
      calc
        _ ≤ (η * Real.exp (-(γ * θ) * r)) * ((2 * (δ - 1)) * min 1 ((E r * y) ^ 2)) := by
          apply mul_le_mul (hpη r hr) _ hQuo (by positivity)
          exact (div_le_self (by positivity : 0 ≤ 2 * b (E r * y)) hF₁).trans (by
            linarith [responseModulation_le_cap δ hδ (E r * y)])
        _ = _ := by rw [hSq]; unfold K; ring
    have hBInt := interval_abs_le_of_continuous hσ hF (hK.const_mul _) hB
    have hDInt := interval_abs_le_of_continuous hσ hF' (hK.const_mul _) hD'
    simp only [intervalIntegral.integral_const_mul] at hBInt hDInt
    have hInt : (∫ r in (0 : ℝ)..σ, K r) ≤
        (Real.exp (-(γ * θ) * σ) * |y| ^ θ / γ) * ((2 - θ)⁻¹ + θ⁻¹) :=
      weighted_cap_integral_le hγ hθ hθ₂ hσ (abs_pos.mpr hy)
    calc
      _ ≤ (η * (δ - 1)) * (∫ r in (0 : ℝ)..σ, K r) +
        (η * (2 * (δ - 1))) * (∫ r in (0 : ℝ)..σ, K r) := add_le_add hBInt hDInt
      _ = (3 * (δ - 1) * η) * ∫ r in (0 : ℝ)..σ, K r := by ring
      _ ≤ (3 * (δ - 1) * η) * ((Real.exp (-(γ * θ) * σ) * |y| ^ θ / γ) *
          ((2 - θ)⁻¹ + θ⁻¹)) := mul_le_mul_of_nonneg_left hInt (by positivity)
      _ = _ := by change _ = ((3 * (δ - 1)) * η * (((2 - θ)⁻¹ + θ⁻¹) / γ)) * _; ring

/-- Along an unperturbed characteristic, (B) satisfies
\((\partial_\sigma+\gamma_0\Lambda\partial_\Lambda)B=p b\). -/
theorem hasDerivAt_chartLinearResponse_unperturbedTrajectory {δ σ : ℝ} (hδ : 2 < δ)
    {p : ℝ → ℝ} (hp : Continuous p) (y : ℝ) :
    HasDerivAt (fun t => chartLinearResponse δ hδ p t (Real.exp (responseRate δ * (t - σ)) * y))
      (p σ * responseModulation δ hδ y) σ := by
  let γ := responseRate δ
  let b := responseModulation δ hδ
  let g (r : ℝ) := p r * b (Real.exp (-γ * (σ - r)) * y)
  have hgIn : Continuous (fun r => Real.exp (-γ * (σ - r)) * y) := by fun_prop
  have hg : Continuous g := hp.mul ((continuous_responseModulation δ hδ).comp hgIn)
  have hEq (t : ℝ) : chartLinearResponse δ hδ p t (Real.exp (γ * (t - σ)) * y) =
      ∫ r in (0 : ℝ)..t, g r := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    change p r * b (Real.exp (-γ * (t - r)) * (Real.exp (γ * (t - σ)) * y)) = g r
    rw [← mul_assoc, ← Real.exp_add, show -γ * (t - r) + γ * (t - σ) = -γ * (σ - r) by ring]
  rw [show (fun t => chartLinearResponse δ hδ p t (Real.exp (γ * (t - σ)) * y)) =
    (fun t => ∫ r in (0 : ℝ)..t, g r) from funext hEq]
  have hG := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 σ)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simpa only [g, sub_self, mul_zero, Real.exp_zero, one_mul, b] using hG

/-- The finite convolution with the signed response kernel is controlled by its
weighted gain and the weighted amplitude on the integration interval. -/
theorem weighted_kernel_convolution_le {k p : ℝ → ℝ} {μ σ η : ℝ}
    (hk : Measurable k) (hp : Continuous p) (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (hki : IntegrableOn (fun v => Real.exp (μ * v) * |k v|) (Ioi (0 : ℝ)))
    (hpη : ∀ r ∈ Icc (0 : ℝ) σ, |p r| ≤ η * Real.exp (-μ * r)) :
    Real.exp (μ * σ) * |∫ r in (0 : ℝ)..σ, k (σ - r) * p r| ≤
      η * weightedResponseGain k μ := by
  let f (v : ℝ) := k v * p (σ - v)
  let g (v : ℝ) := Real.exp (μ * v) * |k v|
  let c := η * Real.exp (-μ * σ)
  have hc : 0 ≤ c := by positivity
  have hd : Ioc (0 : ℝ) σ ⊆ Ioi 0 := fun _ h => h.1
  have hgInt : IntegrableOn (fun v => c * g v) (Ioc (0 : ℝ) σ) := (hki.mono_set hd).const_mul _
  have hflp : (∫ r in (0 : ℝ)..σ, k (σ - r) * p r) = ∫ v in (0 : ℝ)..σ, f v := by
    simpa only [f, sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left f σ
      (a := 0) (b := σ)
  have hbound : ∀ᵐ v ∂volume.restrict (Ioc (0 : ℝ) σ), |f v| ≤ c * g v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hr : σ - v ∈ Icc (0 : ℝ) σ :=
      ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1.le⟩
    unfold f c g
    rw [abs_mul]
    calc
      _ ≤ |k v| * (η * Real.exp (-μ * (σ - v))) :=
        mul_le_mul_of_nonneg_left (hpη _ hr) (abs_nonneg _)
      _ = _ := by
        rw [show -μ * (σ - v) = -μ * σ + μ * v by ring, Real.exp_add]
        ring
  have hfMeas : Measurable f := hk.mul (hp.measurable.comp (measurable_const.sub measurable_id))
  have hfInt : IntegrableOn f (Ioc (0 : ℝ) σ) :=
    hgInt.mono' hfMeas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hbound)
  have hfinite : |∫ v in (0 : ℝ)..σ, f v| ≤ c * ∫ v in Ioc (0 : ℝ) σ, g v := by
    rw [intervalIntegral.integral_of_le hσ, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hfInt.abs hgInt hbound)
  have hset : (∫ v in Ioc (0 : ℝ) σ, g v) ≤ weightedResponseGain k μ := by
    apply setIntegral_mono_set hki
    · exact Eventually.of_forall fun v => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    · exact Eventually.of_forall hd
  rw [hflp]
  calc
    _ ≤ Real.exp (μ * σ) * (c * weightedResponseGain k μ) :=
      mul_le_mul_of_nonneg_left (hfinite.trans (mul_le_mul_of_nonneg_left hset hc)) (Real.exp_nonneg _)
    _ = _ := by
      unfold c
      rw [show Real.exp (μ * σ) * (η * Real.exp (-μ * σ) * weightedResponseGain k μ) =
        η * (Real.exp (μ * σ) * Real.exp (-μ * σ)) * weightedResponseGain k μ by ring,
        ← Real.exp_add, show μ * σ + -μ * σ = 0 by ring, Real.exp_zero, mul_one]

/-- Differentiation of (B) along a differentiable signed label path.
The fixed time interval carries the spatial derivative and the moving endpoint
contributes the current forcing. -/
theorem hasDerivAt_chartLinearResponse_along {δ σ Λ' : ℝ} (hδ : 2 < δ) (hσ : 0 ≤ σ)
    {p Λ : ℝ → ℝ} (hp : Continuous p) (hΛ : Continuous Λ) (hΛ' : HasDerivAt Λ Λ' σ) :
    HasDerivAt (fun t => chartLinearResponse δ hδ p t (Λ t))
      (p σ * responseModulation δ hδ (Λ σ) +
        (Λ' - responseRate δ * Λ σ) * deriv (chartLinearResponse δ hδ p σ) (Λ σ)) σ := by
  let γ := responseRate δ
  let b := responseModulation δ hδ
  let B := chartLinearResponse δ hδ p
  let X (t : ℝ) := Real.exp (-γ * (t - σ)) * Λ t
  let G (z : ℝ × ℝ) := p z.2 * b (Real.exp (-γ * (z.1 - z.2)) * Λ z.1)
  have hScale : Continuous (fun z : ℝ × ℝ => Real.exp (-γ * (z.1 - z.2)) * Λ z.1) := by
    fun_prop
  have hG : Continuous G := (hp.comp continuous_snd).mul ((continuous_responseModulation δ hδ).comp hScale)
  have hXσ : X σ = Λ σ := by simp [X]
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-γ * (t - σ))) (-γ) σ := by
    have hArg : HasDerivAt (fun t : ℝ => -γ * (t - σ)) (-γ) σ := by
      simpa only [Pi.sub_apply, id_eq, sub_zero, mul_one] using
        ((hasDerivAt_id σ).sub (hasDerivAt_const σ σ)).const_mul (-γ)
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hArg.exp
  have hXD : HasDerivAt X (Λ' - γ * Λ σ) σ := by
    refine (hE.mul hΛ').congr_deriv ?_
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
    ring
  have hDσ : HasDerivAt (B σ) (deriv (B σ) (Λ σ)) (X σ) := by
    rw [hXσ]
    exact (hasDerivAt_chartLinearResponse hδ hσ hp (Λ σ)).differentiableAt.hasDerivAt
  have hFixed := hDσ.comp σ hXD
  have hMove := Prop02MovingEndpoint.hasDerivAt_moving_endpoint_of_continuous hG σ
  have hSplit (t : ℝ) : B t (Λ t) = B σ (X t) + ∫ r in σ..t, G (t, r) := by
    have hGt : Continuous (fun r : ℝ => G (t, r)) := hG.comp (continuous_const.prodMk continuous_id)
    change (∫ r in (0 : ℝ)..t, G (t, r)) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hGt.intervalIntegrable 0 σ) (hGt.intervalIntegrable σ t)]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    change p r * b (Real.exp (-γ * (t - r)) * Λ t) =
      p r * b (Real.exp (-γ * (σ - r)) * (Real.exp (-γ * (t - σ)) * Λ t))
    rw [← mul_assoc, ← Real.exp_add, show -γ * (σ - r) + -γ * (t - σ) = -γ * (t - r) by ring]
  change HasDerivAt (fun t => B t (Λ t))
    (p σ * b (Λ σ) + (Λ' - γ * Λ σ) * deriv (B σ) (Λ σ)) σ
  rw [show (fun t => B t (Λ t)) = (fun t => B σ (X t) + ∫ r in σ..t, G (t, r)) from funext hSplit]
  refine (hFixed.add hMove).congr_deriv ?_
  simp only [G, sub_self, mul_zero, Real.exp_zero, one_mul]
  ring

theorem hasDerivAt_chartLinearResponse_along_transport {δ σ : ℝ} (hδ : 2 < δ) (hσ : 0 ≤ σ)
    {p Λ : ℝ → ℝ} (hp : Continuous p) (hΛ : Continuous Λ)
    (hΛ' : HasDerivAt Λ (responseRate δ * Λ σ +
      p σ * Λ σ * (1 + responseModulation δ hδ (Λ σ))) σ) :
    HasDerivAt (fun t => chartLinearResponse δ hδ p t (Λ t))
      (p σ * responseModulation δ hδ (Λ σ) +
        p σ * Λ σ * (1 + responseModulation δ hδ (Λ σ)) *
          deriv (chartLinearResponse δ hδ p σ) (Λ σ)) σ := by
  refine (hasDerivAt_chartLinearResponse_along hδ hσ hp hΛ hΛ').congr_deriv ?_
  ring

/-- The response integral has zero initial data. -/
@[simp] theorem chartLinearResponse_zero_time (δ : ℝ) (hδ : 2 < δ) (p : ℝ → ℝ) (y : ℝ) :
    chartLinearResponse δ hδ p 0 y = 0 := by
  simp [chartLinearResponse]

/-- The weighted response bound in terms of the time exponent and its ratio to the dilation rate. -/
theorem chartLinearResponse_and_deriv_le_time_rate {δ μ σ η : ℝ} (hδ : 2 < δ)
    (hμ : 0 < μ) (hϑ : μ / responseRate δ < 2) (hσ : 0 ≤ σ) (hη : 0 ≤ η) {p : ℝ → ℝ}
    (hp : Continuous p) (hpη : ∀ r ∈ Icc (0 : ℝ) σ, |p r| ≤ η * Real.exp (-μ * r))
    (y : ℝ) :
    let ϑ := μ / responseRate δ
    |chartLinearResponse δ hδ p σ y| + |y * deriv (chartLinearResponse δ hδ p σ) y| ≤
      ((3 * (δ - 1)) * η * (((2 - ϑ)⁻¹ + ϑ⁻¹) / responseRate δ)) *
        (Real.exp (-μ * σ) * |y| ^ ϑ) := by
  have hγ : 0 < responseRate δ := responseRate_pos hδ
  have hRate : responseRate δ * (μ / responseRate δ) = μ := by field_simp [hγ.ne']
  simpa only [hRate] using chartLinearResponse_and_deriv_le hδ (div_pos hμ hγ) hϑ hσ hη hp
    (fun r hr => by rw [hRate]; exact hpη r hr) y

end DropFormation.Manuscript.S04.Prop02Volterra
