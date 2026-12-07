import DropFormation.Manuscript.AppF.Prop01ProfileBounds
import DropFormation.Manuscript.S04.Prop02Selected

/-!
# Scalar smallness for the initial model in Proposition F.1

The nonlinear scale and the neck endpoint give explicit upper bounds for
the scalar budgets in (sim:edge) and (sim:small-data). The upper bounds
vanish with the initial height, uniformly in the slenderness parameter.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter Set Similarity
open scoped Topology
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)

/-- The model value of the nondimensional scale \(m^3/l_0\). -/
def modelNeckVelocity (δ S m : ℝ) : ℝ := m ^ 3 / (S * m ^ δ)

/-- The window exponent \(\theta_W\) used in the scalar forcing. -/
def modelWindowExponent (δ : ℝ) : ℝ := (5 - 2 * δ) / δ

theorem modelNeckVelocity_eq {δ S m : ℝ} (hm : 0 < m) :
    modelNeckVelocity δ S m = S⁻¹ * m ^ (3 - δ) := by
  rw [modelNeckVelocity, Real.rpow_sub hm, Real.rpow_ofNat, div_mul_eq_div_div]
  ring

theorem mul_modelNeckVelocity_eq {δ S m : ℝ} (hS : 0 < S) (hm : 0 < m) :
    S * modelNeckVelocity δ S m = m ^ (3 - δ) := by
  rw [modelNeckVelocity_eq hm, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]

theorem modelNeckVelocity_le {δ S m ε CLambda : ℝ} (hm : 0 < m)
    (hInv : S⁻¹ ≤ CLambda * ε) :
    modelNeckVelocity δ S m ≤ CLambda * ε * m ^ (3 - δ) := by
  rw [modelNeckVelocity_eq hm]
  exact mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hm.le _)

private theorem exists_radius_of_small_at_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hf0 : f 0 = 0) {d : ℝ} (hd : 0 < d) :
    ∃ r > 0, ∀ {m : ℝ}, 0 < m → m < r → f m < d := by
  have hn : {t | f t < d} ∈ 𝓝 (0 : ℝ) :=
    hf.tendsto.eventually_lt_const (show f 0 < d by simpa only [hf0] using hd)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, ?_⟩
  intro m hm hmr
  apply hsub
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm] using hmr

/-- At fixed positive exterior height, the model endpoint is comparable
to \(m^{-\delta}\) as the initial minimum \(m\) tends to zero. -/
theorem exists_modelEndpoint_power_bounds {δ c₀ : ℝ} (hδ : 2 < δ) (hc₀ : 0 < c₀) :
    ∃ b B r : ℝ, 0 < b ∧ 0 < B ∧ 0 < r ∧ ∀ {m : ℝ}, 0 < m → m < r →
      b * m ^ (-δ) ≤ heightCoordinate δ (c₀ / m) ∧
        heightCoordinate δ (c₀ / m) ≤ B * m ^ (-δ) := by
  obtain ⟨c, C, hc, hC, hComparable⟩ := profile_rpow_comparable δ hδ
  have hδ₀ : 0 < δ := by linarith
  have hPow : 0 < c₀ ^ δ := Real.rpow_pos_of_pos hc₀ _
  obtain ⟨r₀, hr₀, hSmall⟩ := exists_radius_of_small_at_zero
    (Real.continuousAt_rpow_const 0 δ (Or.inr hδ₀.le)) (Real.zero_rpow hδ₀.ne')
    (show 0 < c₀ ^ δ / (2 * C) by positivity)
  refine ⟨c₀ ^ δ / (2 * C), c₀ ^ δ / c, min c₀ r₀,
    by positivity, by positivity, lt_min hc₀ hr₀, ?_⟩
  intro m hm hmr
  let L := heightCoordinate δ (c₀ / m)
  have hmc : m ≤ c₀ := hmr.le.trans (min_le_left _ _)
  have hx : 1 ≤ c₀ / m := (le_div_iff₀ hm).mpr (by simpa only [one_mul] using hmc)
  have hL : 0 ≤ L := heightCoordinate_nonneg hδ hx
  have hf : c₀ / m = profile δ hδ L :=
    eq_profile_of_heightCoordinate_eq hδ hx (abs_of_nonneg hL).symm
  have hComp := hComparable L
  rw [← hf, abs_of_nonneg hL] at hComp
  have hMassPow : 0 < m ^ δ := Real.rpow_pos_of_pos hm _
  have hBig : 2 * C < (c₀ / m) ^ δ := by
    rw [Real.div_rpow hc₀.le hm.le, lt_div_iff₀ hMassPow, mul_comm (2 * C)]
    exact (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp
      (hSmall hm (hmr.trans_le (min_le_right _ _)))
  constructor
  · calc
      c₀ ^ δ / (2 * C) * m ^ (-δ) = (c₀ / m) ^ δ / (2 * C) := by
        rw [Real.div_rpow hc₀.le hm.le, Real.rpow_neg hm.le]
        ring
      _ ≤ L := by
        apply (div_le_iff₀ (show 0 < 2 * C by positivity)).mpr
        linarith only [hComp.2, hBig]
  · calc
      L ≤ (c₀ / m) ^ δ / c := by
        apply (le_div_iff₀ hc).mpr
        linarith only [hComp.1, hc]
      _ = c₀ ^ δ / c * m ^ (-δ) := by
        rw [Real.div_rpow hc₀.le hm.le, Real.rpow_neg hm.le]
        ring

private theorem square_rpow_eq {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    (m ^ a) ^ 2 = m ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hm, mul_comm a (2 : ℝ)]

/-- The square of the model speed multiplied by the endpoint weight is
bounded by a fixed constant times \(\varepsilon^2m\). -/
theorem modelNeckVelocity_sq_endpoint_le
    {δ S m ε CLambda B L : ℝ} (hδ : 2 < δ) (hδU : δ < 5 / 2)
    (hm : 0 < m) (hS : 0 < S) (hB : 0 < B) (hL : 0 ≤ L)
    (hInv : S⁻¹ ≤ CLambda * ε) (hUpper : L ≤ B * m ^ (-δ)) :
    modelNeckVelocity δ S m ^ 2 * L ^ modelWindowExponent δ ≤
      CLambda ^ 2 * ε ^ 2 * B ^ modelWindowExponent δ * m := by
  let θ := modelWindowExponent δ
  let ω := 3 - δ
  let v := modelNeckVelocity δ S m
  change v ^ 2 * L ^ θ ≤ CLambda ^ 2 * ε ^ 2 * B ^ θ * m
  have hδ₀ : 0 < δ := by linarith
  have hθ : 0 ≤ θ := div_nonneg (by linarith) hδ₀.le
  have hv : 0 ≤ v := by
    rw [show v = S⁻¹ * m ^ ω from modelNeckVelocity_eq hm]
    positivity
  have hVel : v ≤ CLambda * ε * m ^ ω := modelNeckVelocity_le hm hInv
  have hExp : 2 * ω + (-δ) * θ = 1 := by
    dsimp [ω, θ, modelWindowExponent]
    field_simp [hδ₀.ne']
    ring
  calc
    v ^ 2 * L ^ θ ≤ (CLambda * ε * m ^ ω) ^ 2 * (B * m ^ (-δ)) ^ θ :=
      mul_le_mul (pow_le_pow_left₀ hv hVel _) (Real.rpow_le_rpow hL hUpper hθ)
        (Real.rpow_nonneg hL _) (sq_nonneg _)
    _ = CLambda ^ 2 * ε ^ 2 * B ^ θ * (m ^ (2 * ω) * m ^ ((-δ) * θ)) := by
      simp only [mul_pow, square_rpow_eq hm.le,
        Real.mul_rpow hB.le (Real.rpow_nonneg hm.le (-δ)), ← Real.rpow_mul hm.le (-δ) θ]
      ring
    _ = _ := by rw [← Real.rpow_add hm, hExp, Real.rpow_one]

/-- The model speed multiplied by the tail weight is of order
\(\varepsilon\), with constant independent of the initial height. -/
theorem modelNeckVelocity_endpointTail_le
    {δ S m ε CLambda B L : ℝ} (hδ : 2 < δ) (hδU : δ < 3)
    (hm : 0 < m) (hS : 0 < S) (hB : 0 < B) (hL : 0 ≤ L)
    (hInv : S⁻¹ ≤ CLambda * ε) (hUpper : L ≤ B * m ^ (-δ)) :
    modelNeckVelocity δ S m * L ^ (3 / δ - 1) ≤ CLambda * B ^ (3 / δ - 1) * ε := by
  let ν := 3 / δ - 1
  let ω := 3 - δ
  let v := modelNeckVelocity δ S m
  change v * L ^ ν ≤ CLambda * B ^ ν * ε
  have hδ₀ : 0 < δ := by linarith
  have hν : 0 ≤ ν := sub_nonneg.mpr ((le_div_iff₀ hδ₀).mpr (by linarith))
  have hv : 0 ≤ v := by
    rw [show v = S⁻¹ * m ^ ω from modelNeckVelocity_eq hm]
    positivity
  have hVel : v ≤ CLambda * ε * m ^ ω := modelNeckVelocity_le hm hInv
  have hExp : ω + (-δ) * ν = 0 := by
    dsimp [ω, ν]
    field_simp [hδ₀.ne']
    ring
  calc
    v * L ^ ν ≤ (CLambda * ε * m ^ ω) * (B * m ^ (-δ)) ^ ν :=
      mul_le_mul hVel (Real.rpow_le_rpow hL hUpper hν)
        (Real.rpow_nonneg hL _) (hv.trans hVel)
    _ = CLambda * B ^ ν * ε * (m ^ ω * m ^ ((-δ) * ν)) := by
      rw [Real.mul_rpow hB.le (Real.rpow_nonneg hm.le (-δ)), ← Real.rpow_mul hm.le (-δ) ν]
      ring
    _ = _ := by rw [← Real.rpow_add hm, hExp, Real.rpow_zero, mul_one]

/-- The inverse-square normalization also gives the period bound used
in choosing the force coefficient independently of the height. -/
theorem model_period_mul_slenderness_sq_le {S ε cLambda : ℝ}
    (hS : 0 < S) (hε : 0 < ε) (hc : 0 < cLambda) (hInv : cLambda * ε ≤ S⁻¹) :
    S * ε ^ 2 ≤ cLambda⁻¹ * ε := by
  have h := mul_le_mul_of_nonneg_right hInv (mul_nonneg hS.le hε.le)
  have hRight : S⁻¹ * (S * ε) = ε := by
    rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]
  rw [hRight] at h
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hc).mpr
  calc
    S * ε ^ 2 * cLambda = cLambda * ε * (S * ε) := by ring
    _ ≤ ε := h

/-- Both scalar budgets are strictly below their thresholds at small initial
height, uniformly over \(0<\varepsilon\le 1\). The initial slope term is
zero for the model. -/
theorem model_scalar_budgets_small
    {δ τ a₁ A₁ κ γ a c₀ CF CLambda dStar : ℝ}
    (hδ : 2 < δ) (hδU : δ < 5 / 2) (hτ : τ < 3 / δ - 1)
    (ha₁ : 0 < a₁) (hA₁ : a₁ ≤ A₁) (hκ : 0 < κ)
    (hDecay : modelWindowExponent δ * γ < κ)
    (hc₀ : 0 < c₀) (hCF : 0 ≤ CF) (hCLambda : 0 < CLambda) (hdStar : 0 < dStar) :
    ∃ mStar > 0, ∀ {m S ε : ℝ}, 0 < m → m < mStar → 0 < S →
      0 < ε → ε ≤ 1 → S⁻¹ ≤ CLambda * ε →
      let v := modelNeckVelocity δ S m
      let L := heightCoordinate δ (c₀ / m)
      S04.Prop02Edges.endpointForcingBudget a₁ A₁ (CF * v ^ 2) (CF * v ^ 2)
          κ (modelWindowExponent δ) γ a L < 1 ∧
        CF * v ^ 2 < κ / 2 ∧
        CF * v ^ 2 + CF * ε * v + S * m ^ 3 / ((S * m ^ δ) * c₀ ^ 3) +
          L ^ (τ - (3 / δ - 1)) < dStar := by
  obtain ⟨b, B, rE, hb, hB, hrE, hEndpoint⟩ := exists_modelEndpoint_power_bounds hδ hc₀
  let θ := modelWindowExponent δ
  let ω := 3 - δ
  let ν := 3 / δ - 1
  let β := δ * (ν - τ)
  have hδ₀ : 0 < δ := by linarith
  have hω : 0 < ω := by dsimp [ω]; linarith
  have hβ : 0 < β := mul_pos hδ₀ (sub_pos.mpr hτ)
  have h2ω : 0 < 2 * ω := by positivity
  have hDen : 0 < κ - θ * γ := sub_pos.mpr hDecay
  let R := (2 : ℝ) ^ (θ / 2) * Real.exp (a + 1) ^ θ
  let M (t : ℝ) := CF * (CLambda ^ 2 * t ^ (2 * ω))
  let A (t : ℝ) := a₁⁻¹ * (M t * (1 + A₁) / κ +
      R * (CF * (CLambda ^ 2 * B ^ θ * t)) / (κ - θ * γ))
  let D (t : ℝ) := M t + (CF * CLambda) * t ^ ω + t ^ ω / c₀ ^ 3 +
    b ^ (τ - ν) * t ^ β
  have hPowTwo : Continuous (fun t : ℝ => t ^ (2 * ω)) := Real.continuous_rpow_const h2ω.le
  have hPowOne : Continuous (fun t : ℝ => t ^ ω) := Real.continuous_rpow_const hω.le
  have hPowBeta : Continuous (fun t : ℝ => t ^ β) := Real.continuous_rpow_const hβ.le
  have hMc : Continuous M := continuous_const.mul (continuous_const.mul hPowTwo)
  have hM0 : M 0 = 0 := by simp [M, Real.zero_rpow h2ω.ne']
  have hAc : Continuous A :=
    continuous_const.mul (((hMc.mul continuous_const).div_const _).add
      ((continuous_const.mul (continuous_const.mul
        (continuous_const.mul continuous_id))).div_const _))
  have hA0 : A 0 = 0 := by simp [A, hM0]
  have hDc : Continuous D := ((hMc.add (continuous_const.mul hPowOne)).add
    (hPowOne.div_const _)).add (continuous_const.mul hPowBeta)
  have hD0 : D 0 = 0 := by simp [D, hM0, Real.zero_rpow hω.ne', Real.zero_rpow hβ.ne']
  obtain ⟨rM, hrM, hMsmall⟩ :=
    exists_radius_of_small_at_zero hMc.continuousAt hM0 (show 0 < κ / 2 by positivity)
  obtain ⟨rA, hrA, hAsmall⟩ :=
    exists_radius_of_small_at_zero hAc.continuousAt hA0 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨rD, hrD, hDsmall⟩ := exists_radius_of_small_at_zero hDc.continuousAt hD0 hdStar
  refine ⟨min rE (min rM (min rA rD)), lt_min hrE (lt_min hrM (lt_min hrA hrD)), ?_⟩
  intro m S ε hm hmStar hS hε hε₁ hInv
  let v := modelNeckVelocity δ S m
  let L := heightCoordinate δ (c₀ / m)
  change S04.Prop02Edges.endpointForcingBudget a₁ A₁ (CF * v ^ 2) (CF * v ^ 2) κ θ γ a L < 1 ∧
    CF * v ^ 2 < κ / 2 ∧
    CF * v ^ 2 + CF * ε * v + S * m ^ 3 / ((S * m ^ δ) * c₀ ^ 3) + L ^ (τ - ν) < dStar
  have hmE : m < rE := hmStar.trans_le (min_le_left _ _)
  have hmTail : m < min rM (min rA rD) := hmStar.trans_le (min_le_right _ _)
  have hmM : m < rM := hmTail.trans_le (min_le_left _ _)
  have hmAD : m < min rA rD := hmTail.trans_le (min_le_right _ _)
  have hmA : m < rA := hmAD.trans_le (min_le_left _ _)
  have hmD : m < rD := hmAD.trans_le (min_le_right _ _)
  obtain ⟨hLower, hUpper⟩ := hEndpoint hm hmE
  have hLowerPos : 0 < b * m ^ (-δ) := mul_pos hb (Real.rpow_pos_of_pos hm _)
  have hL : 0 < L := hLowerPos.trans_le hLower
  have hv : 0 ≤ v := by
    rw [show v = S⁻¹ * m ^ ω from modelNeckVelocity_eq hm]
    positivity
  have hSpeed : v ≤ CLambda * m ^ ω :=
    (modelNeckVelocity_le hm hInv).trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hCLambda.le)
      (Real.rpow_nonneg hm.le _))
  have hModulation : CF * v ^ 2 ≤ M m := by
    calc
      _ ≤ CF * (CLambda * m ^ ω) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hSpeed _) hCF
      _ = _ := by simp only [M, mul_pow, square_rpow_eq hm.le]
  have hεSq : ε ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le hε₁ 2
  have hVelocityWindow : v ^ 2 * L ^ θ ≤ CLambda ^ 2 * B ^ θ * m := by
    calc
      _ ≤ CLambda ^ 2 * ε ^ 2 * B ^ θ * m :=
        modelNeckVelocity_sq_endpoint_le hδ hδU hm hS hB hL.le hInv hUpper
      _ ≤ CLambda ^ 2 * 1 * B ^ θ * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hεSq (sq_nonneg _)) (Real.rpow_nonneg hB.le _)) hm.le
      _ = _ := by rw [mul_one]
  have hR : 0 ≤ R :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Real.exp_nonneg _) _)
  have hWindow :
      (2 : ℝ) ^ (θ / 2) * (CF * v ^ 2) * (Real.exp (a + 1) * L) ^ θ ≤
        R * (CF * (CLambda ^ 2 * B ^ θ * m)) := by
    rw [Real.mul_rpow (Real.exp_nonneg _) hL.le]
    calc
      _ = R * (CF * (v ^ 2 * L ^ θ)) := by dsimp [R]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hVelocityWindow hCF) hR
  have hEdge : S04.Prop02Edges.endpointForcingBudget a₁ A₁ (CF * v ^ 2)
      (CF * v ^ 2) κ θ γ a L ≤ A m := by
    unfold S04.Prop02Edges.endpointForcingBudget A
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hModulation (by linarith)) hκ.le)
        (div_le_div_of_nonneg_right hWindow hDen.le))
      (inv_nonneg.mpr ha₁.le)
  have hIntegral : CF * ε * v ≤ (CF * CLambda) * m ^ ω := by
    have hεv : ε * v ≤ v := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hε₁ hv
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hεv.trans hSpeed) hCF
  have hVolume : S * m ^ 3 / ((S * m ^ δ) * c₀ ^ 3) = m ^ ω / c₀ ^ 3 := by
    calc
      _ = S * v / c₀ ^ 3 := by
        unfold v modelNeckVelocity
        rw [div_mul_eq_div_div]
        ring
      _ = _ := by rw [show S * v = m ^ ω from mul_modelNeckVelocity_eq hS hm]
  have hTail : L ^ (τ - ν) ≤ b ^ (τ - ν) * m ^ β := by
    calc
      _ ≤ (b * m ^ (-δ)) ^ (τ - ν) :=
        Real.rpow_le_rpow_of_nonpos hLowerPos hLower (sub_nonpos.mpr hτ.le)
      _ = _ := by
        rw [Real.mul_rpow hb.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le]
        rw [show (-δ) * (τ - ν) = β by dsimp [β]; ring]
  have hData : CF * v ^ 2 + CF * ε * v + S * m ^ 3 / ((S * m ^ δ) * c₀ ^ 3) +
        L ^ (τ - ν) ≤ D m := by
    unfold D
    rw [hVolume]
    exact add_le_add (add_le_add (add_le_add hModulation hIntegral) le_rfl) hTail
  exact ⟨hEdge.trans_lt (hAsmall hm hmA), hModulation.trans_lt (hMsmall hm hmM),
    hData.trans_lt (hDsmall hm hmD)⟩

/-- The initial signed interval with identity slope has only the defect value zero. -/
theorem initialSlopeDefectSet_eq_singleton_of_identity (C : S04.Prop02.Chart) (μ : ℝ)
    (hL : 0 < C.Lh)
    (hSlope : ∀ y ∈ Icc (-C.Lh) C.Lh, C.slope 0 y = 1) :
    C.initialSlopeDefectSet μ = ({0} : Set ℝ) := by
  ext d
  constructor
  · rintro ⟨y, hy, _, rfl⟩
    simp [hSlope y hy]
  · intro hd
    have hd₀ : d = 0 := Set.mem_singleton_iff.mp hd
    subst d
    have hMem : C.Lh ∈ Icc (-C.Lh) C.Lh := ⟨by linarith, le_rfl⟩
    exact ⟨C.Lh, hMem, hL.ne', by simp [hSlope C.Lh hMem]⟩

/-- Identity slope on the initial signed interval makes its slope defect vanish. -/
theorem initialSlopeDefect_eq_zero_of_identity (C : S04.Prop02.Chart) (μ : ℝ)
    (hL : 0 < C.Lh)
    (hSlope : ∀ y ∈ Icc (-C.Lh) C.Lh, C.slope 0 y = 1) :
    C.initialSlopeDefect μ = 0 := by
  rw [S04.Prop02.Chart.initialSlopeDefect,
    initialSlopeDefectSet_eq_singleton_of_identity C μ hL hSlope, csSup_singleton]

/-- The exact initial model satisfies the scalar inequalities of Proposition
4.2, expressed in terms of its normalized chart data. -/
theorem modelChart_budgets_small
    {μ c₀ CF CLambda dStar : ℝ} (P : S04.Prop02.Parameters μ)
    (hθ : P.θ = modelWindowExponent deltaZero)
    (hc₀ : 0 < c₀) (hCF : 0 ≤ CF) (hCLambda : 0 < CLambda) (hdStar : 0 < dStar) :
    ∃ mStar > 0, ∀ (C : S04.Prop02.Chart) {ε : ℝ},
      0 < C.m 0 → C.m 0 < mStar → 0 < C.period →
      0 < ε → ε ≤ 1 → C.period⁻¹ ≤ CLambda * ε →
      C.l 0 = C.period * (C.m 0) ^ deltaZero → C.c₀ = c₀ →
      0 < C.Lh → C.Lh = heightCoordinate deltaZero (c₀ / C.m 0) → C.Lb = C.Lh →
      (∀ y ∈ Icc (-C.Lh) C.Lh, C.slope 0 y = 1) →
      C.εM = CF * ((C.m 0) ^ 3 / C.l 0) ^ 2 →
      C.εW = CF * ((C.m 0) ^ 3 / C.l 0) ^ 2 →
      C.εI = CF * ε * ((C.m 0) ^ 3 / C.l 0) →
      C.endpointBudget P < 1 ∧ C.εM < P.κ / 2 ∧ C.smallness μ < dStar := by
  have hδU : deltaZero < 5 / 2 := by linarith only [deltaZero_bounds.2]
  have hδ₀ : 0 < deltaZero := zero_lt_two.trans two_lt_deltaZero
  have hτ : μ / responseRate deltaZero < 3 / deltaZero - 1 := P.theta_low.trans P.theta_high
  have hDecay : modelWindowExponent deltaZero * responseRate deltaZero < P.κ := by
    rw [← hθ]
    exact P.forcing_decay
  have hκ : 0 < P.κ := (mul_nonneg
    (div_nonneg (by linarith) hδ₀.le : 0 ≤ modelWindowExponent deltaZero)
    (responseRate_pos two_lt_deltaZero).le).trans_lt hDecay
  obtain ⟨mStar, hmStar, hSmall⟩ := model_scalar_budgets_small
    (a := 3 * deltaZero / 20) two_lt_deltaZero hδU hτ P.a₁_pos P.slopes_order
    hκ hDecay hc₀ hCF hCLambda hdStar
  refine ⟨mStar, hmStar, ?_⟩
  intro C ε hm hSmallM hS hε hε₁ hInv hScale hc hL hLh hLb hSlope hεM hεW hεI
  obtain ⟨hEdge, hM, hD⟩ := hSmall hm hSmallM hS hε hε₁ hInv
  have hV : modelNeckVelocity deltaZero C.period (C.m 0) = (C.m 0) ^ 3 / C.l 0 := by
    rw [modelNeckVelocity, hScale]
  refine ⟨?_, ?_, ?_⟩
  · unfold S04.Prop02.Chart.endpointBudget
    rw [hθ, hεM, hεW, hLb, hLh, ← hV]
    exact hEdge
  · rw [hεM, ← hV]
    exact hM
  · unfold S04.Prop02.Chart.smallness
    rw [initialSlopeDefect_eq_zero_of_identity C μ hL hSlope, zero_add,
      hεW, hεI, ← hV, hScale, hc, hLh]
    exact hD

/-- The scalar forcing exponents and relaxed slopes of the initial model. -/
def modelScalarParameters (μ : ℝ) (hμ : μ ≤ 1 / 100) : S04.Prop02.Parameters μ := by
  let δ := deltaZero
  let χ := qOfDelta δ - 1
  let γ := responseRate δ
  let ω := 3 - δ
  let θ := (5 - 2 * δ) / δ
  have hδtwo : 2 < δ := two_lt_deltaZero
  have hδupper : δ < 9 / 4 := by
    change deltaZero < 9 / 4
    linarith only [deltaZero_bounds.2]
  have hδ : 0 < δ := by linarith only [hδtwo]
  have hχ : (1 : ℝ) / 4 < χ := by
    change (1 : ℝ) / 4 < (2 * δ - 1) / (2 * (δ - 1)) - 1
    apply (lt_sub_iff_add_lt).2
    apply (lt_div_iff₀ (show 0 < 2 * (δ - 1) by linarith only [hδtwo])).2
    linarith only [hδupper]
  have hγ : 0 < γ := responseRate_pos hδtwo
  have hγeq : γ = δ * χ := rfl
  have hθγ : θ * γ = (5 - 2 * δ) * χ := by
    change (5 - 2 * δ) / δ * (δ * χ) = (5 - 2 * δ) * χ
    rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
  refine
    { a₁ := 1 / 4
      A₁ := 4
      α := 1 / 2
      θ := θ
      κ := 2 * (ω * χ)
      κI := ω * χ
      a₁_pos := by norm_num
      slopes_order := by norm_num
      alpha_low := ?_
      alpha_high := by norm_num
      theta_low := ?_
      theta_high := ?_
      forcing_decay := ?_
      integral_decay := ?_ }
  · change μ / γ < 1 / 2
    apply (div_lt_iff₀ hγ).2
    rw [hγeq]
    linarith only [mul_lt_mul_of_pos_left hχ hδ, hδtwo, hμ]
  · change μ / γ < θ
    apply (div_lt_iff₀ hγ).2
    rw [hθγ]
    have hθNumer : (1 : ℝ) / 2 < 5 - 2 * δ := by linarith only [hδupper]
    have hProd := mul_lt_mul_of_pos_left hχ (show 0 < 5 - 2 * δ by linarith only [hθNumer])
    linarith only [hProd, hθNumer, hμ]
  · change (5 - 2 * δ) / δ < 3 / δ - 1
    calc
      (5 - 2 * δ) / δ < (3 - δ) / δ :=
        (div_lt_div_iff_of_pos_right hδ).2 (by linarith only [hδtwo])
      _ = 3 / δ - 1 := by rw [sub_div, div_self hδ.ne']
  · change θ * γ < 2 * (ω * χ)
    rw [hθγ]
    dsimp only [ω]
    linarith only [hχ]
  · have hω : (3 : ℝ) / 4 < ω := by
      dsimp only [ω]
      linarith only [hδupper]
    have hProd := mul_lt_mul_of_pos_left hχ (show 0 < ω by linarith only [hω])
    linarith only [hProd, hω, hμ]

abbrev modelSelectedScalarParameters :
    S04.Prop02.Parameters S04.Prop02Selected.weight :=
  modelScalarParameters _ S04.Prop02Selected.weight_spec.2.1

@[simp] theorem modelScalarParameters_theta (μ : ℝ) (hμ : μ ≤ 1 / 100) :
    (modelScalarParameters μ hμ).θ = modelWindowExponent deltaZero := rfl

end DropFormation.Manuscript.AppF
