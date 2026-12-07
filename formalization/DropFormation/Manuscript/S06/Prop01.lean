import DropFormation.Manuscript.S06.Prop01CoreForcing
import DropFormation.Manuscript.S06.Prop01Exterior
import DropFormation.Manuscript.S06.Prop01ClosedJetExtension

/-!
# Proposition 6.1

The exact Stokes correction controls both modulation jets, the full
signed forcing, and the error in the period tension constraint.
-/

namespace DropFormation.Manuscript.S06.Prop01

open Set Similarity Prop01HolderCalculus
open DropFormation.Manuscript.S04
open DropFormation.Manuscript.S04.Prop02ForcingCoordinates
  (chartForcingInput chartSignedForcing signedForcing signedForcing_eq_quotient forcingFactor)
open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds two_lt_deltaZero)
open Prop01Tension (labelBracket neckTensionConstant)
open Prop01ClosureJets (normalizedClosure)
open scoped Topology

noncomputable section

/-- The neck parameter at the indicated time. -/
def neckParameter (C : Prop02.Chart) (σ : ℝ) : ℝ := C.m σ ^ 3 / C.l σ

/-- The largest absolute signed label of the closed neck. -/
def signedRadius (C : Prop02.Chart) (σ : ℝ) : ℝ := max |C.left σ| |C.right σ|

def localCore (A : ℝ) : Set ℝ := Icc (-A⁻¹) A⁻¹

def position (C : Prop02.Chart) (σ ζ : ℝ) : ℝ := C.centre σ + C.l σ * ζ

/-- The height in the normalized linear volume coordinate. -/
def normalizedPositionProfile (C : Prop02.Chart) (σ ζ : ℝ) : ℝ :=
  C.H σ (position C σ ζ) / C.m σ

/-- The second-order closure in linear normalized volume coordinates. -/
def positionSecondOrderClosure (C : Prop02.Chart) (σ ζ : ℝ) : ℝ :=
  let X := normalizedPositionProfile C σ
  Prop01Local.secondOrderClosure (C.m σ * X ζ) (C.m σ / C.l σ * iteratedDeriv 1 X ζ)
    (C.m σ / C.l σ ^ 2 * iteratedDeriv 2 X ζ) (C.T σ)

private theorem deriv_affine_position (F : ℝ → ℝ) (c l x : ℝ) :
    deriv (fun z => F (c + l * z)) x = l * deriv F (c + l * x) := by
  let G (z : ℝ) := F (c + z)
  change deriv (fun z => G (l * z)) x = l * deriv F (c + l * x)
  rw [deriv_comp_mul_left, smul_eq_mul]
  exact congrArg (l * ·) (deriv_comp_const_add F c (l * x))

/-- The scaled closure is exactly the closure in the physical volume coordinate. -/
theorem positionSecondOrderClosure_eq_physical {C : Prop02.Chart} {σ ζ : ℝ}
    (hm : C.m σ ≠ 0) (hl : C.l σ ≠ 0) :
    positionSecondOrderClosure C σ ζ =
      Prop01Local.secondOrderClosure (C.H σ (position C σ ζ))
        (deriv (C.H σ) (position C σ ζ)) (iteratedDeriv 2 (C.H σ) (position C σ ζ)) (C.T σ) := by
  let X := normalizedPositionProfile C σ
  let m := C.m σ
  let l := C.l σ
  let H := C.H σ
  let p := position C σ
  have h0 : m * X ζ = H (p ζ) := by
    change m * (H (p ζ) / m) = H (p ζ)
    rw [mul_comm, div_mul_cancel₀ _ hm]
  have h1 : deriv X = fun x => l * deriv H (p x) / m := by
    funext x
    change deriv (fun x => H (C.centre σ + l * x) / m) x = l * deriv H (C.centre σ + l * x) / m
    rw [deriv_div_const, deriv_affine_position]
  have h2 : iteratedDeriv 2 X ζ = l * (l * iteratedDeriv 2 H (p ζ)) / m := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_div_const, deriv_const_mul_field]
    change l * deriv (fun x => deriv H (C.centre σ + l * x)) ζ / m = _
    rw [deriv_affine_position, iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  have hm' : m ≠ 0 := hm
  have hl' : l ≠ 0 := hl
  have hPhysical₁ : m / l * iteratedDeriv 1 X ζ = deriv H (p ζ) := by
    rw [iteratedDeriv_one, h1]
    calc
      _ = (l / l) * (m / m) * deriv H (p ζ) := by ring
      _ = _ := by rw [div_self hl', div_self hm', one_mul, one_mul]
  have hPhysical₂ : m / l ^ 2 * iteratedDeriv 2 X ζ = iteratedDeriv 2 H (p ζ) := by
    rw [h2, show l * (l * iteratedDeriv 2 H (p ζ)) = l ^ 2 * iteratedDeriv 2 H (p ζ) by ring]
    calc
      _ = (l ^ 2 / l ^ 2) * (m / m) * iteratedDeriv 2 H (p ζ) := by ring
      _ = _ := by rw [div_self (pow_ne_zero 2 hl'), div_self hm', one_mul, one_mul]
  change Prop01Local.secondOrderClosure (m * X ζ) (m / l * iteratedDeriv 1 X ζ)
    (m / l ^ 2 * iteratedDeriv 2 X ζ) (C.T σ) = _
  rw [h0, hPhysical₁, hPhysical₂]

/-- The residual divided by the local height. -/
def closureResidual (C : Prop02.Chart) (σ ζ : ℝ) : ℝ :=
  (C.E σ (position C σ ζ) - positionSecondOrderClosure C σ ζ) / C.H σ (position C σ ζ)

def modulationProduct (C : Prop02.Chart) (σ y : ℝ) : ℝ :=
  chartSignedForcing C σ y * C.slope σ y

/-- The off-neck contribution in the upper bound for the period error. -/
def exteriorBudget (C : Prop02.Chart) (σ : ℝ) : ℝ :=
  C.period * (C.c₀ ^ 4)⁻¹ * (sSup ((fun s => |C.E σ s|) '' C.exterior) + |C.E σ (C.centre σ)|)

/-- The physical geometry and forcing at the time of the estimate. -/
structure FixedHypotheses (C : Prop02.Chart) (σ B a A : ℝ) : Prop where
  mass_pos : 0 < C.m σ
  scale_pos : 0 < C.l σ
  period_pos : 0 < C.period
  exterior_height_pos : 0 < C.c₀
  core_in_domain : Icc (-1 : ℝ) 1 ⊆ C.domain σ
  centre_value : C.S σ 0 = 0
  centre_slope : C.slope σ 0 = 1
  chart_derivative : ∀ y ∈ C.domain σ, HasDerivAt (C.S σ) (C.slope σ y) y
  chart_slope : ∀ y ∈ C.domain σ, a ≤ C.slope σ y ∧ C.slope σ y ≤ A
  chart_range : C.coordinate σ '' C.domain σ = C.neck
  neck_in_period : C.neck ⊆ C.periodSet
  chart_height : ∀ y ∈ C.domain σ,
    normalizedPositionProfile C σ (C.S σ y) = profile deltaZero two_lt_deltaZero y
  min_tension : C.T σ / C.m σ ∈ Icc 1 2
  height_continuous : ContinuousOn (C.H σ) C.periodSet
  error_continuous : ContinuousOn (C.E σ) C.periodSet
  height_pos : ∀ s ∈ C.periodSet, 0 < C.H σ s
  exterior_height : ∀ s ∈ C.exterior, C.c₀ ≤ C.H σ s
  relative_forcing : ∀ y ∈ C.domain σ, |C.E σ (C.coordinate σ y) / C.H σ (C.coordinate σ y)| ≤
    B * neckParameter C σ ^ 2 * profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero))
  modulation_value : C.M₀ σ = modulationProduct C σ 0
  modulation_slope : C.M₁ σ = deriv (modulationProduct C σ) 0
  modulation_remainder : ∀ y ∈ C.domain σ,
    C.W σ y = modulationProduct C σ y - C.M₀ σ - C.M₁ σ * C.S σ y


/-- The closed core in the normalized linear volume coordinate. -/
def positionCore (C : Prop02.Chart) (σ A : ℝ) : Set ℝ := C.S σ '' localCore A

/-- The second-order closure written in the intrinsic jets of the closed core. -/
def coreSecondOrderClosure (C : Prop02.Chart) (σ A ζ : ℝ) : ℝ :=
  let X := normalizedPositionProfile C σ
  let K := positionCore C σ A
  Prop01Local.secondOrderClosure (C.m σ * X ζ) (C.m σ / C.l σ * iteratedDerivWithin 1 X K ζ)
    (C.m σ / C.l σ ^ 2 * iteratedDerivWithin 2 X K ζ) (C.T σ)

/-- The residual divided by height on the closed core, using one-sided endpoint jets. -/
def coreResidual (C : Prop02.Chart) (σ A ζ : ℝ) : ℝ :=
  (C.E σ (position C σ ζ) - coreSecondOrderClosure C σ A ζ) / C.H σ (position C σ ζ)

/-- The fixed-time hypotheses with the intrinsic local norms of Proposition 6.1. -/
structure Hypotheses (C : Prop02.Chart) (σ B α a A : ℝ) : Prop extends FixedHypotheses C σ B a A where
  height_local_smooth : ContDiffOn ℝ 4 (normalizedPositionProfile C σ) (positionCore C σ A)
  height_local_pointwise : ∀ j : ℕ, j ≤ 4 → ∀ x ∈ positionCore C σ A,
    |iteratedDerivWithin j (normalizedPositionProfile C σ) (positionCore C σ A) x| ≤ B
  height_local_increment : ∀ x ∈ positionCore C σ A, ∀ y ∈ positionCore C σ A,
    |iteratedDerivWithin 4 (normalizedPositionProfile C σ) (positionCore C σ A) y -
      iteratedDerivWithin 4 (normalizedPositionProfile C σ) (positionCore C σ A) x| ≤ B * |y - x| ^ α
  residual_derivative : ∀ j : ℕ, j ≤ 2 → ∀ x ∈ positionCore C σ A,
    HasDerivWithinAt (iteratedDerivWithin j (coreResidual C σ A) (positionCore C σ A))
      (iteratedDerivWithin (j + 1) (coreResidual C σ A) (positionCore C σ A) x) (positionCore C σ A) x
  residual_pointwise : ∀ j : ℕ, j ≤ 3 → ∀ x ∈ positionCore C σ A,
    |iteratedDerivWithin j (coreResidual C σ A) (positionCore C σ A) x| ≤ B *
      min 1 (neckParameter C σ) ^ min 4 (4 + α - (j : ℝ))

/-- Ambient extensions of the jets are used only in the local calculation. -/
private structure CoreExtension (C : Prop02.Chart) (σ B α A : ℝ) where
  X : ℝ → ℝ
  r : ℝ → ℝ
  r₃ : ℝ → ℝ
  height_eq : EqOn X (normalizedPositionProfile C σ) (positionCore C σ A)
  error_eq : ∀ x ∈ positionCore C σ A,
    normalizedClosure X r (neckParameter C σ) (C.T σ / C.m σ) x = C.E σ (position C σ x) / C.m σ
  height_smooth : ∀ x ∈ positionCore C σ A, ContDiffAt ℝ 4 X x
  height_pointwise : ∀ j : ℕ, j ≤ 4 → ∀ x ∈ positionCore C σ A, |iteratedDeriv j X x| ≤ B
  height_increment : ∀ x ∈ positionCore C σ A, ∀ y ∈ positionCore C σ A,
    |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B * |y - x| ^ α
  residual_smooth : ∀ x ∈ positionCore C σ A, ContDiffAt ℝ 2 r x
  residual_third_derivative : ∀ x ∈ positionCore C σ A,
    HasDerivWithinAt (iteratedDeriv 2 r) (r₃ x) (positionCore C σ A) x
  residual_pointwise : ∀ j : ℕ, j ≤ 2 → ∀ x ∈ positionCore C σ A,
    |iteratedDeriv j r x| ≤ B * min 1 (neckParameter C σ) ^ min 4 (4 + α - (j : ℝ))
  residual_third_pointwise : ∀ x ∈ positionCore C σ A,
    |r₃ x| ≤ B * min 1 (neckParameter C σ) ^ min 4 (4 + α - 3)


/-- Within-interval and ambient closure derivatives agree for an ambient regular profile. -/
theorem coreResidual_eq_ambient {C : Prop02.Chart} {σ A x : ℝ}
    (hK : UniqueDiffOn ℝ (positionCore C σ A)) (hx : x ∈ positionCore C σ A)
    (hX : ContDiffAt ℝ 2 (normalizedPositionProfile C σ) x) :
    coreResidual C σ A x = closureResidual C σ x := by
  have hX₁ : ContDiffAt ℝ 1 (normalizedPositionProfile C σ) x := hX.of_le (by norm_num)
  simp only [coreResidual, coreSecondOrderClosure, closureResidual, positionSecondOrderClosure,
    iteratedDerivWithin_eq_iteratedDeriv hK hX₁ hx, iteratedDerivWithin_eq_iteratedDeriv hK hX hx]

/-- The intrinsic residual jet recovers its ambient derivative when the ambient jet exists. -/
theorem coreResidual_jet_eq_ambient {C : Prop02.Chart} {σ A x : ℝ} {j : ℕ}
    (hK : UniqueDiffOn ℝ (positionCore C σ A)) (hx : x ∈ positionCore C σ A)
    (hX : ∀ y ∈ positionCore C σ A, ContDiffAt ℝ 2 (normalizedPositionProfile C σ) y)
    (hR : ContDiffAt ℝ j (closureResidual C σ) x) :
    iteratedDerivWithin j (coreResidual C σ A) (positionCore C σ A) x =
      iteratedDeriv j (closureResidual C σ) x := by
  have he : EqOn (coreResidual C σ A) (closureResidual C σ) (positionCore C σ A) :=
    fun y hy => coreResidual_eq_ambient hK hy (hX y hy)
  exact ((iteratedDerivWithin_congr he) hx).trans (iteratedDerivWithin_eq_iteratedDeriv hK hR hx)

private theorem normalized_core_position_error {C : Prop02.Chart} {σ A ζ : ℝ} {X r : ℝ → ℝ}
    (hm : C.m σ ≠ 0) (hl : C.l σ ≠ 0) (hh : C.H σ (position C σ ζ) ≠ 0)
    (hX : X ζ = normalizedPositionProfile C σ ζ)
    (hX₁ : iteratedDeriv 1 X ζ = iteratedDerivWithin 1 (normalizedPositionProfile C σ) (positionCore C σ A) ζ)
    (hX₂ : iteratedDeriv 2 X ζ = iteratedDerivWithin 2 (normalizedPositionProfile C σ) (positionCore C σ A) ζ)
    (hr : r ζ = coreResidual C σ A ζ) :
    normalizedClosure X r (neckParameter C σ) (C.T σ / C.m σ) ζ = C.E σ (position C σ ζ) / C.m σ := by
  rw [neckParameter, Prop01ClosureJets.normalizedClosure_eq_physical hm hl, hX, hX₁, hX₂, hr]
  change (coreSecondOrderClosure C σ A ζ + (C.m σ * normalizedPositionProfile C σ ζ) *
    coreResidual C σ A ζ) / C.m σ = C.E σ (position C σ ζ) / C.m σ
  have hHeight : C.m σ * normalizedPositionProfile C σ ζ = C.H σ (position C σ ζ) := by
    rw [normalizedPositionProfile, mul_comm, div_mul_cancel₀ _ hm]
  rw [hHeight, coreResidual, mul_comm (C.H σ (position C σ ζ)), div_mul_cancel₀ _ hh]
  congr 1
  ring

private theorem core_radius_bounds {A : ℝ} (hA : 1 ≤ A) : 0 < A⁻¹ ∧ A⁻¹ ≤ 1 ∧ A * A⁻¹ ≤ 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le hA), inv_le_one_of_one_le₀ hA,
    le_of_eq (mul_inv_cancel₀ (zero_lt_one.trans_le hA).ne')⟩

private theorem forceInput_diff_le {C : Prop02.Chart} {σ B a A y : ℝ}
    (hB : 0 ≤ B) (h : FixedHypotheses C σ B a A) (hy : y ∈ C.domain σ) :
    |chartForcingInput C σ y - chartForcingInput C σ 0| ≤
      2 * B * neckParameter C σ ^ 2 * profile deltaZero two_lt_deltaZero y ^ (1 + 2 * (3 - deltaZero)) := by
  let f := profile deltaZero two_lt_deltaZero
  let ε := neckParameter C σ
  let c := B * ε ^ 2
  let q := 1 + 2 * (3 - deltaZero)
  have hδ : deltaZero < 3 := deltaZero_bounds.2.trans (by norm_num)
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hc : 0 ≤ c := mul_nonneg hB (sq_nonneg ε)
  have h0 : (0 : ℝ) ∈ C.domain σ := h.core_in_domain ⟨by norm_num, zero_le_one⟩
  have hP (z : ℝ) (hz : z ∈ C.domain σ) : |chartForcingInput C σ z| ≤ c * f z ^ q := by
    have hf : 0 < f z := zero_lt_one.trans_le (one_le_profile _ _ _)
    have hNorm : C.H σ (C.coordinate σ z) / C.m σ = f z := h.chart_height z hz
    have hH : C.H σ (C.coordinate σ z) = C.m σ * f z := by
      rw [mul_comm]
      exact (div_eq_iff h.mass_pos.ne').1 hNorm
    have hPos : C.H σ (C.coordinate σ z) ≠ 0 := by
      rw [hH]
      exact mul_ne_zero h.mass_pos.ne' hf.ne'
    have hDiv : chartForcingInput C σ z = (C.E σ (C.coordinate σ z) / C.H σ (C.coordinate σ z)) * f z := by
      rw [← hNorm, chartForcingInput]
      field_simp [hPos, h.mass_pos.ne']
    rw [hDiv, abs_mul, abs_of_pos hf]
    calc
      _ ≤ (c * f z ^ (2 * (3 - deltaZero))) * f z :=
        mul_le_mul_of_nonneg_right (h.relative_forcing z hz) hf.le
      _ = _ := by
        rw [show q = 2 * (3 - deltaZero) + 1 by dsimp only [q]; ring,
          Real.rpow_add_one hf.ne', mul_assoc]
  have hBase : |chartForcingInput C σ 0| ≤ c := by
    simpa only [f, profile_zero, Real.one_rpow, mul_one] using hP 0 h0
  have hF := Real.one_le_rpow (one_le_profile deltaZero two_lt_deltaZero y) hq
  calc
    _ ≤ |chartForcingInput C σ y| + |chartForcingInput C σ 0| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (chartForcingInput C σ y) (-chartForcingInput C σ 0)
    _ ≤ c * f y ^ q + c := add_le_add (hP y hy) hBase
    _ ≤ c * f y ^ q + c * f y ^ q :=
      add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hF hc)
    _ = _ := by dsimp only [c, q, f, ε]; ring

/-- The estimates from any ambient extensions agreeing with the traces on the closed core. -/
private theorem result_of_core_extension {B α a A : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α < 1) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ ΨM ΨW ΨI : ℝ, 0 ≤ ΨM ∧ 0 ≤ ΨW ∧ 0 ≤ ΨI ∧
      ∀ (C : Prop02.Chart) (σ : ℝ), FixedHypotheses C σ B a A → CoreExtension C σ B α A →
        |C.M₀ σ| + |C.M₁ σ| ≤ ΨM * neckParameter C σ ^ 2 ∧
        (∀ y ∈ C.domain σ, |C.W σ y| ≤ ΨW * neckParameter C σ ^ 2 * |y| * min |y| 1 ^ α *
          labelBracket y ^ ((5 - 2 * deltaZero) / deltaZero)) ∧
        |C.forceMoment σ| / C.l σ ≤ ΨI * neckParameter C σ ^ 2 *
          labelBracket (signedRadius C σ) ^ ((3 - deltaZero) / deltaZero) +
          neckParameter C σ * exteriorBudget C σ := by
  let δ := deltaZero
  have hδ : 2 < δ := two_lt_deltaZero
  have hδ₃ : δ < 3 := deltaZero_bounds.2.trans (by norm_num)
  have hδ₂ : δ ≤ 5 / 2 := deltaZero_bounds.2.le.trans (by norm_num)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let d := A⁻¹
  obtain ⟨hd, hd₁, hAd⟩ := core_radius_bounds hA
  obtain ⟨Bf, hBf, hClosure⟩ := Prop01ClosureJets.exists_normalized_closure_jets_bound_of_thirdSlope hB hα hα₁
  obtain ⟨Bs, hBs, hInverse⟩ := Prop01QuadraticChart.exists_inverse_holder_of_profile hδ hα hα₁.le hA₀ hB
  obtain ⟨Q, hQ, hLocal⟩ := Prop01CoreForcing.exists_local_forcing_product_bound hδ hα hα₁.le hA₀ hBf hBs
  let J := 2 * Q
  let W₀ := Q + Q * Bs
  let Wq := 2 * B / Prop01Exterior.derivativeSeparation δ hδ d * (2 : ℝ) ^ (5 - 2 * δ)
  let W₁ := (A * Wq + (d⁻¹ + A) * J) / min d 1 ^ α
  let ΨI := neckTensionConstant δ B A
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hDen := Prop01Exterior.derivativeSeparation_pos hδ hd
  have hWq : 0 ≤ Wq := by dsimp only [Wq]; positivity
  have hW₁ : 0 ≤ W₁ := by dsimp only [W₁]; positivity
  have hδPow : 0 < 3 / δ - 1 := by
    exact sub_pos.mpr ((lt_div_iff₀ (by linarith : 0 < δ)).2 (by simpa only [one_mul] using hδ₃))
  have hΨI : 0 ≤ ΨI := by dsimp only [ΨI, neckTensionConstant, Prop01Tension.coordinatePowerConstant]; positivity
  refine ⟨J, W₀ + W₁, ΨI, hJ, add_nonneg hW₀ hW₁, hΨI, ?_⟩
  intro C σ h hExt
  let ε := neckParameter C σ
  let I := localCore A
  let K := C.S σ '' I
  let X := hExt.X
  let r := hExt.r
  let F := normalizedClosure X r ε (C.T σ / C.m σ)
  let U := chartForcingInput C σ
  let M := modulationProduct C σ
  let S := C.S σ
  let S₁ := C.slope σ
  have hε : 0 ≤ ε := div_nonneg (pow_nonneg h.mass_pos.le _) h.scale_pos.le
  have hI : Convex ℝ I := convex_Icc _ _
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hd.le⟩
  have hI1 : I ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hd₁
  have hIdom : I ⊆ C.domain σ := hI1.trans h.core_in_domain
  have hS (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt S (S₁ y) I y :=
    (h.chart_derivative y (hIdom hy)).hasDerivWithinAt
  have hSlope (y : ℝ) (hy : y ∈ I) : a ≤ S₁ y ∧ S₁ y ≤ A := h.chart_slope y (hIdom hy)
  have hSpos (y : ℝ) (hy : y ∈ I) : 0 < S₁ y := ha.trans_le (hSlope y hy).1
  have hNonneg (y : ℝ) (hy : y ∈ I) : 0 ≤ S₁ y ∧ S₁ y ≤ A := ⟨(hSpos y hy).le, (hSlope y hy).2⟩
  have hMap : MapsTo S I K := fun y hy => mem_image_of_mem S hy
  have hK : Convex ℝ K := by
    change Convex ℝ (S '' Icc (-d) d)
    rw [Prop01QuadraticChart.image_core_eq_Icc hd hS hSpos]
    exact convex_Icc _ _
  have hKbox : K ⊆ Icc (-1 : ℝ) 1 :=
    Prop01QuadraticChart.image_core_subset_unit hd hA₀ hAd h.centre_value hS hNonneg
  have hFullHeight (y : ℝ) (hy : y ∈ C.domain σ) :
      C.H σ (C.coordinate σ y) = C.m σ * profile δ hδ y := by
    have hh : C.H σ (C.coordinate σ y) / C.m σ = profile δ hδ y := h.chart_height y hy
    rw [mul_comm]
    exact (div_eq_iff h.mass_pos.ne').1 hh
  have hCoordinatePeriod (y : ℝ) (hy : y ∈ C.domain σ) : C.coordinate σ y ∈ C.periodSet := by
    apply h.neck_in_period
    rw [← h.chart_range]
    exact mem_image_of_mem (C.coordinate σ) hy
  have hXreg (x : ℝ) (hx : x ∈ K) : ContDiffAt ℝ 4 X x := hExt.height_smooth x hx
  let V : Set ℝ := {x | ContDiffAt ℝ 4 X x}
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 4 X x from hx).eventually (by norm_num)
  have hKV : K ⊆ V := fun x hx => hXreg x hx
  have hX : ContDiffOn ℝ 4 X V := fun x hx => (show ContDiffAt ℝ 4 X x from hx).contDiffWithinAt
  have hXinc (x : ℝ) (hx : x ∈ K) (y : ℝ) (hy : y ∈ K) :
      |iteratedDeriv 4 X x - iteratedDeriv 4 X y| ≤ B * |x - y| ^ α :=
    hExt.height_increment y hy x hx
  obtain ⟨S₂, hBS₁, hBS₂, hS₂⟩ := hInverse hd hAd ha h.centre_value hS hSlope
    (fun y hy => (hExt.height_eq (hMap hy)).trans (h.chart_height y (hIdom hy)))
    hV hKV hX hExt.height_pointwise hXinc
  have hF := hClosure hK hKbox hε h.min_tension hXreg hExt.residual_smooth hExt.residual_third_derivative
    hExt.height_pointwise hExt.height_increment hExt.residual_pointwise hExt.residual_third_pointwise
  let F₁ := iteratedDeriv 1 F
  let F₂ := iteratedDeriv 2 F
  have hF₀d (x : ℝ) (hx : x ∈ K) : HasDerivWithinAt F (F₁ x) K x := by
    simpa only [F₁, iteratedDeriv_zero] using
      (Prop01ClosureJets.hasDerivAt_jet (j := 0) (hF.smooth x hx) (by norm_num)).hasDerivWithinAt (s := K)
  have hF₁d (x : ℝ) (hx : x ∈ K) : HasDerivWithinAt F₁ (F₂ x) K x :=
    (Prop01ClosureJets.hasDerivAt_jet (j := 1) (hF.smooth x hx) le_rfl).hasDerivWithinAt
  have hBF (j : ℕ) (hj : j ≤ 2) : HolderBound K α (Bf * ε ^ 2) (Bf * ε ^ 2) (iteratedDeriv j F) :=
    ⟨hF.nonneg, hF.nonneg, hF.pointwise j hj, hF.increment j hj⟩
  obtain ⟨M₁, hBM, hBM₁, hDM⟩ := hLocal hd hd₁ (sq_nonneg ε) hMap hS hNonneg hS₂ hBS₁ hBS₂
    hF₀d hF₁d (hBF 1 (by norm_num)) (hBF 2 le_rfl)
  have hFEq (y : ℝ) (hy : y ∈ I) : (F ∘ S) y = U y := hExt.error_eq (S y) (hMap hy)
  have hDSlope (y : ℝ) (hy : y ∈ I) : dslope (F ∘ S) 0 y = dslope U 0 y := by
    by_cases hy₀ : y = 0
    · subst y
      simp only [dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Icc_mem_nhds (by linarith : -d < 0) hd] with z hz
      exact hFEq z hz
    · simp only [dslope_of_ne _ hy₀, slope_def_field, sub_zero, hFEq y hy, hFEq 0 h0]
  have hMEq (y : ℝ) (hy : y ∈ I) : signedForcing δ hδ (F ∘ S) y * S₁ y = M y := by
    simp only [signedForcing, hDSlope y hy, M, modulationProduct, chartSignedForcing, δ, U, S₁]
  have hBM' : HolderBound I α (Q * ε ^ 2) (Q * ε ^ 2) M := hBM.congr hMEq
  have hDM' (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt M (M₁ y) I y :=
    (hDM y hy).congr_of_mem (fun z hz => (hMEq z hz).symm) hy
  have hJet0 : |C.M₀ σ| ≤ Q * ε ^ 2 := by rw [h.modulation_value]; exact hBM'.abs_le 0 h0
  have hJet1Id : C.M₁ σ = M₁ 0 := by
    rw [h.modulation_slope]
    exact ((hDM' 0 h0).hasDerivAt (Icc_mem_nhds (by linarith : -d < 0) hd)).deriv
  have hJet1 : |C.M₁ σ| ≤ Q * ε ^ 2 := by rw [hJet1Id]; exact hBM₁.abs_le 0 h0
  have hMod : |C.M₀ σ| + |C.M₁ σ| ≤ J * ε ^ 2 := by
    simpa only [J, two_mul, add_mul] using add_le_add hJet0 hJet1
  refine ⟨hMod, ?_, ?_⟩
  · intro y hy
    let b := labelBracket y ^ ((5 - 2 * δ) / δ)
    have hb : 1 ≤ b := by
      apply Real.one_le_rpow
      · change 1 ≤ Real.sqrt (1 + y ^ 2)
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
      · exact div_nonneg (by linarith) (by linarith)
    by_cases hyI : y ∈ I
    · have hSub : uIcc 0 y ⊆ I := uIcc_subset_Icc h0 hyI
      have hPur := Prop01Local.modulation_remainder_le (x := y) (f := M) (f' := M₁)
        hα.le (mul_nonneg hQ (sq_nonneg ε)) hBs h.centre_value
        (show S₁ 0 ≠ 0 by simpa only [S₁, h.centre_slope] using (one_ne_zero : (1 : ℝ) ≠ 0))
        (fun z hz => (hDM' z (hSub hz)).mono hSub) (fun z hz => (hS z (hSub hz)).mono hSub)
        (fun z hz => by simpa only [sub_zero] using hBM₁.abs_sub_le 0 h0 z (hSub hz))
        (fun z hz => by simpa only [sub_zero] using hBS₁.abs_sub_le 0 h0 z (hSub hz))
      have hA1 : S₁ 0 = 1 := h.centre_slope
      have hM0Id : C.M₀ σ = M 0 := h.modulation_value
      have hWId : C.W σ y = M y - C.M₀ σ - C.M₁ σ * S y := h.modulation_remainder y hy
      rw [hA1, div_one, ← hJet1Id, ← hM0Id, ← hWId] at hPur
      have hLocalW : |C.W σ y| ≤ W₀ * ε ^ 2 * |y| ^ (1 + α) := by
        refine hPur.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
        calc
          _ ≤ Q * ε ^ 2 + Q * ε ^ 2 * Bs :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hJet1 hBs)
          _ = _ := by dsimp only [W₀]; ring
      have hSmall : |y| ≤ 1 := (abs_le.mpr hyI).trans hd₁
      rw [min_eq_left hSmall]
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hα.le, Real.rpow_one] at hLocalW
      have hCoeff : W₀ * ε ^ 2 ≤ (W₀ + W₁) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW₁) (sq_nonneg ε)
      refine hLocalW.trans ?_
      calc
        _ ≤ (W₀ + W₁) * ε ^ 2 * (|y| * |y| ^ α) :=
          mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
        _ ≤ _ := by
          rw [← mul_assoc]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (by positivity :
            0 ≤ (W₀ + W₁) * ε ^ 2 * |y| * |y| ^ α)
    · have hLarge : d ≤ |y| := by
        by_contra! hlt
        exact hyI (abs_le.mp hlt.le)
      have hy₀ : y ≠ 0 := fun he => by rw [he, abs_zero] at hLarge; exact hd.not_ge hLarge
      have h0D : (0 : ℝ) ∈ C.domain σ := hIdom h0
      have hSeg : uIcc 0 y ⊆ C.domain σ := uIcc_subset_Icc h0D hy
      have hW := Prop01Exterior.exterior_modulated_forcing_le hδ hδ₂ hd hLarge hB hA₀.le hJ hα.le
        (U := U) (S := S) (S' := S₁) (forceInput_diff_le hB h hy) h.centre_value
        (fun z hz => (h.chart_derivative z (hSeg hz)).hasDerivWithinAt)
        (fun z hz => ⟨ha.le.trans (h.chart_slope z (hSeg hz)).1, (h.chart_slope z (hSeg hz)).2⟩) hMod
      rw [← signedForcing_eq_quotient hδ U hy₀] at hW
      change |M y - C.M₀ σ - C.M₁ σ * S y| ≤ W₁ * ε ^ 2 * |y| * min |y| 1 ^ α * b at hW
      rw [h.modulation_remainder y hy]
      exact hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW₀)
          (sq_nonneg ε)) (abs_nonneg _)) (Real.rpow_nonneg (le_min (abs_nonneg _) zero_le_one) _))
          (zero_le_one.trans hb))
  · let L := signedRadius C σ
    have hL : 0 ≤ L := (abs_nonneg _).trans (le_max_left _ _)
    have hBox : C.domain σ ⊆ Icc (-L) L := by
      intro y hy
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hy.1),
        hy.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hP : C.coordinate σ '' C.domain σ ⊆ C.periodSet := h.chart_range.symm ▸ h.neck_in_period
    have ht := Prop01Tension.periodTensionError_div_length_le hδ hδ₃ h.mass_pos h.scale_pos hB hA₀.le hL
      h.period_pos.le h.exterior_height_pos (show MeasurableSet (C.domain σ) from measurableSet_Icc)
      (convex_Icc _ _) (hIdom h0) hBox hP
      (fun y hy => by
        change HasDerivWithinAt (fun z => C.centre σ + C.l σ * C.S σ z)
          (C.l σ * C.slope σ y) (C.domain σ) y
        exact (((h.chart_derivative y hy).const_mul (C.l σ)).const_add (C.centre σ)).hasDerivWithinAt)
      (fun y hy => ⟨ha.le.trans (h.chart_slope y hy).1, (h.chart_slope y hy).2⟩) hFullHeight h.relative_forcing
      h.height_continuous h.error_continuous h.height_pos
      (fun s hs => h.exterior_height s (by simpa only [Prop02.Chart.exterior, Prop02.Chart.periodSet, h.chart_range]
        using hs))
    have hZ0 : C.coordinate σ 0 = C.centre σ := by
      simp only [Prop02.Chart.coordinate, h.centre_value, mul_zero, add_zero]
    simpa only [Prop01Tension.periodTensionError, Prop01Tension.tensionDensity, div_eq_mul_inv,
      hZ0, h.chart_range, exteriorBudget, Prop02.Chart.exterior, Prop02.Chart.periodSet,
      Prop02.Chart.forceMoment, ε, neckParameter, δ, L, ΨI] using ht

private noncomputable def coreExtension {C : Prop02.Chart} {σ B α a A : ℝ}
    (ha : 0 < a) (hA : 1 ≤ A) (h : Hypotheses C σ B α a A) : CoreExtension C σ B α A := by
  classical
  let d := A⁻¹
  let S := C.S σ
  let I := localCore A
  let K := positionCore C σ A
  obtain ⟨hd, hd₁, _⟩ := core_radius_bounds hA
  have hidom : I ⊆ C.domain σ := (Icc_subset_Icc (by linarith) hd₁).trans h.core_in_domain
  have hS (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt S (C.slope σ y) I y :=
    (h.chart_derivative y (hidom hy)).hasDerivWithinAt
  have hPos (y : ℝ) (hy : y ∈ I) : 0 < C.slope σ y := ha.trans_le (h.chart_slope y (hidom hy)).1
  have hMono : StrictMonoOn S I :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-d) d)
      (fun y hy => (hS y hy).continuousWithinAt)
      (fun y hy => (hS y (interior_subset hy)).mono interior_subset)
      (fun y hy => hPos y (interior_subset hy))
  have hlt : -d < d := by linarith
  have hInterval : K = Icc (S (-d)) (S d) := Prop01QuadraticChart.image_core_eq_Icc hd hS hPos
  have hab : S (-d) < S d := hMono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  let X := normalizedPositionProfile C σ
  let R := coreResidual C σ A
  have hExtendX : ∃ F : ℝ → ℝ, ContDiff ℝ 4 F ∧ EqOn F X K ∧
      ∀ j : ℕ, j ≤ 4 → EqOn (iteratedDeriv j F) (iteratedDerivWithin j X K) K := by
    rw [hInterval]
    apply Prop01ClosedJetExtension.exists_contDiff_extension_Icc hab
    rw [← hInterval]
    exact h.height_local_smooth
  have hUnique : UniqueDiffOn ℝ K := by
    rw [hInterval]
    exact uniqueDiffOn_Icc hab
  have hRcore : ContDiffOn ℝ 2 R K :=
    (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2) hUnique).2
      ⟨fun j hj x hx => (h.residual_derivative j hj x hx).continuousWithinAt,
        fun j hj x hx => (h.residual_derivative j hj.le x hx).differentiableWithinAt⟩
  have hExtendR : ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ EqOn F R K ∧
      ∀ j : ℕ, j ≤ 2 → EqOn (iteratedDeriv j F) (iteratedDerivWithin j R K) K := by
    rw [hInterval]
    apply Prop01ClosedJetExtension.exists_contDiff_extension_Icc hab
    rw [← hInterval]
    exact hRcore
  let Xext := hExtendX.choose
  let Rext := hExtendR.choose
  have hXext := hExtendX.choose_spec
  have hRext := hExtendR.choose_spec
  refine ⟨Xext, Rext, iteratedDerivWithin 3 R K, hXext.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hPhys : position C σ x ∈ C.periodSet := by
      obtain ⟨y, hy, rfl⟩ := hx
      apply h.neck_in_period
      rw [← h.chart_range]
      exact mem_image_of_mem (C.coordinate σ) (hidom hy)
    exact normalized_core_position_error h.mass_pos.ne' h.scale_pos.ne' (h.height_pos _ hPhys).ne'
      (hXext.2.1 hx) (hXext.2.2 1 (by decide) hx) (hXext.2.2 2 (by decide) hx) (hRext.2.1 hx)
  · intro x _
    exact hXext.1.contDiffAt
  · intro j hj x hx
    rw [hXext.2.2 j hj hx]
    exact h.height_local_pointwise j hj x hx
  · intro x hx y hy
    rw [hXext.2.2 4 le_rfl hx, hXext.2.2 4 le_rfl hy]
    exact h.height_local_increment x hx y hy
  · intro x _
    exact hRext.1.contDiffAt
  · intro x hx
    exact (h.residual_derivative 2 le_rfl x hx).congr_of_mem (fun z hz => hRext.2.2 2 le_rfl hz) hx
  · intro j hj x hx
    rw [hRext.2.2 j hj hx]
    exact h.residual_pointwise j (hj.trans (by decide)) x hx
  · intro x hx
    simpa only [Nat.cast_ofNat] using h.residual_pointwise 3 le_rfl x hx

/-- Proposition 6.1 with the intrinsic local norms on the closed core. -/
theorem result {B α a A : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α < 1) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ ΨM ΨW ΨI : ℝ, 0 ≤ ΨM ∧ 0 ≤ ΨW ∧ 0 ≤ ΨI ∧
      ∀ (C : Prop02.Chart) (σ : ℝ), Hypotheses C σ B α a A →
        |C.M₀ σ| + |C.M₁ σ| ≤ ΨM * neckParameter C σ ^ 2 ∧
        (∀ y ∈ C.domain σ, |C.W σ y| ≤ ΨW * neckParameter C σ ^ 2 * |y| * min |y| 1 ^ α *
          labelBracket y ^ ((5 - 2 * deltaZero) / deltaZero)) ∧
        |C.forceMoment σ| / C.l σ ≤ ΨI * neckParameter C σ ^ 2 *
          labelBracket (signedRadius C σ) ^ ((3 - deltaZero) / deltaZero) +
          neckParameter C σ * exteriorBudget C σ := by
  obtain ⟨ΨM, ΨW, ΨI, hΨM, hΨW, hΨI, hBound⟩ := result_of_core_extension hB hα hα₁ ha hA
  exact ⟨ΨM, ΨW, ΨI, hΨM, hΨW, hΨI, fun C σ h =>
    hBound C σ h.toFixedHypotheses (coreExtension ha hA h)⟩

end

end DropFormation.Manuscript.S06.Prop01
