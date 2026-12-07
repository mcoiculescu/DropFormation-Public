import DropFormation.Manuscript.AppF.Prop01ModelBudgets
import DropFormation.Manuscript.S06.Prop01

/-!
# Initial forcing budgets from Proposition 6.1

The endpoint and scale ratio control the interior moment. The period and
height bound control the exterior moment. The three conclusions of
Proposition 6.1 then share a single forcing coefficient.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set Filter
open scoped Topology
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open DropFormation.Manuscript.S04.Prop02 (Chart)
open DropFormation.Manuscript.S06.Prop01 (Hypotheses neckParameter signedRadius exteriorBudget)
open DropFormation.Manuscript.S06.Prop01Tension (labelBracket)

/-- The initial signed tail is controlled uniformly by the scale ratio
and the power bound on the endpoint. -/
theorem initial_forcing_tail_le {C : Chart} {ε B CLambda : ℝ} (hm : 0 < C.m 0)
    (hl : 0 < C.l 0) (hB : 0 < B) (hL : 1 ≤ signedRadius C 0)
    (hScale : (C.m 0) ^ deltaZero / C.l 0 ≤ CLambda * ε)
    (hEnd : signedRadius C 0 ≤ B * (C.m 0) ^ (-deltaZero)) :
    neckParameter C 0 * labelBracket (signedRadius C 0) ^ ((3 - deltaZero) / deltaZero) ≤
      CLambda * (2 * B) ^ ((3 - deltaZero) / deltaZero) * ε := by
  let m := C.m 0
  let l := C.l 0
  let R := signedRadius C 0
  let S := l / m ^ deltaZero
  have hmδ : 0 < m ^ deltaZero := Real.rpow_pos_of_pos hm _
  have hS : 0 < S := div_pos hl hmδ
  have hInv : S⁻¹ ≤ CLambda * ε := by simpa only [S, inv_div] using hScale
  have hVelocity : modelNeckVelocity deltaZero S m = neckParameter C 0 := by
    unfold modelNeckVelocity neckParameter
    rw [show S * m ^ deltaZero = l from div_mul_cancel₀ _ hmδ.ne']
  have hBracket : labelBracket R ≤ 2 * R := by
    have hR : 0 ≤ R := zero_le_one.trans hL
    have hSq : 0 ≤ R ^ (2 : ℕ) - 1 := by nlinarith [sq_nonneg (R - 1)]
    unfold labelBracket
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  have hUpper : labelBracket R ≤ (2 * B) * m ^ (-deltaZero) := by
    calc
      _ ≤ 2 * R := hBracket
      _ ≤ 2 * (B * m ^ (-deltaZero)) := mul_le_mul_of_nonneg_left hEnd (by norm_num)
      _ = _ := by ring
  have hδ₃ : deltaZero < 3 := by linarith only [deltaZero_bounds.2]
  have hδ : deltaZero ≠ 0 := (zero_lt_two.trans two_lt_deltaZero).ne'
  have hExp : 3 / deltaZero - 1 = (3 - deltaZero) / deltaZero := by field_simp [hδ]
  have h := modelNeckVelocity_endpointTail_le
    two_lt_deltaZero hδ₃ hm hS (show 0 < 2 * B by positivity)
    (Real.sqrt_nonneg _) hInv hUpper
  change modelNeckVelocity deltaZero S m * labelBracket R ^ (3 / deltaZero - 1) ≤ _ at h
  rw [hVelocity, hExp] at h
  exact h

/-- The exterior force budget is linear in the slenderness parameter
when the relative error is quadratic and the period has its initial bound. -/
theorem initial_exterior_forcing_budget_le {C : Chart} {B Hout ε CP : ℝ}
    (hS : 0 < C.period) (hc₀ : 0 < C.c₀) (hB : 0 ≤ B) (hHout : 0 ≤ Hout)
    (hPeriod : C.period * ε ^ (2 : ℕ) ≤ CP * ε)
    (hCentre : C.centre 0 ∈ C.periodSet)
    (hPos : ∀ x ∈ C.periodSet, 0 < C.H 0 x)
    (hCap : ∀ x ∈ C.periodSet, C.H 0 x ≤ Hout)
    (hError : ∀ x ∈ C.periodSet, |C.E 0 x / C.H 0 x| ≤ B * ε ^ (2 : ℕ)) :
    exteriorBudget C 0 ≤ (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * Hout * CP) * ε := by
  let J := B * ε ^ (2 : ℕ) * Hout
  have hJ₀ : 0 ≤ J := by dsimp only [J]; positivity
  have hJ (x : ℝ) (hx : x ∈ C.periodSet) : |C.E 0 x| ≤ J := by
    have h := (div_le_iff₀ (hPos x hx)).mp (by
      simpa only [abs_div, abs_of_pos (hPos x hx)] using hError x hx)
    exact h.trans (mul_le_mul_of_nonneg_left (hCap x hx) (by positivity))
  have hSup : sSup ((fun x => |C.E 0 x|) '' C.exterior) ≤ J := by
    by_cases hne : ((fun x => |C.E 0 x|) '' C.exterior).Nonempty
    · apply csSup_le hne
      rintro _ ⟨x, hx, rfl⟩
      exact hJ x hx.1
    · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hJ₀
  unfold exteriorBudget
  calc
    _ ≤ C.period * (C.c₀ ^ (4 : ℕ))⁻¹ * (J + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hSup (hJ _ hCentre)) (by positivity)
    _ = (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * Hout) * (C.period * ε ^ (2 : ℕ)) := by
      dsimp only [J]
      ring
    _ ≤ (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * Hout) * (CP * ε) :=
      mul_le_mul_of_nonneg_left hPeriod (by positivity)
    _ = _ := by ring

/-- One fixed coefficient gives the three inequalities of (boot:data-budgets)
from the actual estimates in Proposition 6.1. -/
theorem exists_initial_forcing_coefficient {B Ctail Cexterior : ℝ}
    (hB : 0 ≤ B) (hCtail : 0 ≤ Ctail) (hCexterior : 0 ≤ Cexterior) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ (C : Chart) {ε : ℝ}, 0 < ε →
      Hypotheses C 0 B (1 / 2) (1 / 4) 4 →
      neckParameter C 0 * labelBracket (signedRadius C 0) ^ ((3 - deltaZero) / deltaZero) ≤ Ctail * ε →
      exteriorBudget C 0 ≤ Cexterior * ε →
      |C.M₀ 0| + |C.M₁ 0| ≤ CF * neckParameter C 0 ^ (2 : ℕ) ∧
      (∀ y ∈ C.domain 0, |C.W 0 y| ≤ CF * neckParameter C 0 ^ (2 : ℕ) * |y| *
        min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ modelWindowExponent deltaZero) ∧
      |C.forceMoment 0| / C.l 0 ≤ CF * ε * neckParameter C 0 := by
  obtain ⟨ΨM, ΨW, ΨI, hM, hW, hI, hForce⟩ := S06.Prop01.result hB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) ≤ 4)
  let CF := 1 + ΨM + ΨW + (ΨI * Ctail + Cexterior)
  have hfM : ΨM ≤ CF := by dsimp only [CF]; linarith [mul_nonneg hI hCtail]
  have hfW : ΨW ≤ CF := by dsimp only [CF]; linarith [mul_nonneg hI hCtail]
  have hfI : ΨI * Ctail + Cexterior ≤ CF := by dsimp only [CF]; linarith
  refine ⟨CF, by dsimp only [CF]; positivity, ?_⟩
  intro C ε hε H hTail hExterior
  let v := neckParameter C 0
  have hv : 0 ≤ v := (div_pos (pow_pos H.mass_pos 3) H.scale_pos).le
  obtain ⟨hMod, hWindow, hInt⟩ := hForce C 0 H
  refine ⟨hMod.trans (mul_le_mul_of_nonneg_right hfM (sq_nonneg _)), ?_, ?_⟩
  · intro y hy
    have hCore : 0 ≤ (min |y| 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (le_min (abs_nonneg _) zero_le_one) _
    have hWeight : 0 ≤ (labelBracket y) ^ modelWindowExponent deltaZero :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    exact (hWindow y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfW (sq_nonneg _)) (abs_nonneg _)) hCore) hWeight)
  · have hTail' := mul_le_mul_of_nonneg_left hTail (mul_nonneg hI hv)
    have hExterior' := mul_le_mul_of_nonneg_left hExterior hv
    calc
      _ ≤ ΨI * v ^ (2 : ℕ) * labelBracket (signedRadius C 0) ^ ((3 - deltaZero) / deltaZero) +
          v * exteriorBudget C 0 := hInt
      _ = (ΨI * v) * (v * labelBracket (signedRadius C 0) ^ ((3 - deltaZero) / deltaZero)) +
          v * exteriorBudget C 0 := by ring
      _ ≤ (ΨI * v) * (Ctail * ε) + v * (Cexterior * ε) := add_le_add hTail' hExterior'
      _ = (ΨI * Ctail + Cexterior) * (ε * v) := by ring
      _ ≤ CF * (ε * v) := mul_le_mul_of_nonneg_right hfI (mul_nonneg hε.le hv)
      _ = _ := by ring

/-- The fixed forcing coefficient applies when the physical Stokes
estimates are supplied. The remaining bounds use the initial geometry
and the global height and volume-period caps. -/
def UniformInitialForcingCoefficient
    (B c Hout CPeriod CLambda BEnd CF : ℝ) : Prop :=
  ∀ (C : Chart) {ε : ℝ}, 0 < ε → Hypotheses C 0 B (1 / 2) (1 / 4) 4 →
    C.c₀ = c → (1 ≤ signedRadius C 0) →
    (C.m 0) ^ deltaZero / C.l 0 ≤ CLambda * ε →
    signedRadius C 0 ≤ BEnd * (C.m 0) ^ (-deltaZero) →
    C.period * ε ^ (2 : ℕ) ≤ CPeriod * ε → C.centre 0 ∈ C.periodSet →
    (∀ x ∈ C.periodSet, C.H 0 x ≤ Hout) →
    (∀ x ∈ C.periodSet, |C.E 0 x / C.H 0 x| ≤ B * ε ^ (2 : ℕ)) →
    |C.M₀ 0| + |C.M₁ 0| ≤ CF * neckParameter C 0 ^ (2 : ℕ) ∧
    (∀ y ∈ C.domain 0, |C.W 0 y| ≤ CF * neckParameter C 0 ^ (2 : ℕ) * |y| *
      min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ modelWindowExponent deltaZero) ∧
    |C.forceMoment 0| / C.l 0 ≤ CF * ε * neckParameter C 0

/-- Enlarging the time-zero coefficient preserves all three estimates.
This permits the eventual time-prefix coefficient to be fixed as well
before the initial height is chosen. -/
theorem UniformInitialForcingCoefficient.mono {B c Hout CPeriod CLambda BEnd CF CF' : ℝ}
    (h : UniformInitialForcingCoefficient B c Hout CPeriod CLambda BEnd CF) (hle : CF ≤ CF') :
    UniformInitialForcingCoefficient B c Hout CPeriod CLambda BEnd CF' := by
  intro C ε hε hPhys hc hLarge hScale hEnd hPeriod hCentre hHeight hError
  obtain ⟨hm, hw, hi⟩ := h C hε hPhys hc hLarge hScale hEnd hPeriod hCentre hHeight hError
  have hV : 0 ≤ neckParameter C 0 := (div_pos (pow_pos hPhys.mass_pos 3) hPhys.scale_pos).le
  have hV₂ := mul_le_mul_of_nonneg_right hle (sq_nonneg (neckParameter C 0))
  refine ⟨hm.trans hV₂, ?_, hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle hε.le) hV)⟩
  intro y hy
  exact (hw y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hV₂ (abs_nonneg y))
    (Real.rpow_nonneg (le_min (abs_nonneg y) zero_le_one) _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

theorem exists_uniform_initial_forcing_coefficient {B c Hout CPeriod CLambda BEnd : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (hOut : 0 ≤ Hout) (hPeriod : 0 ≤ CPeriod)
    (hCLambda : 0 < CLambda) (hEnd : 0 < BEnd) :
    ∃ CF > 0, UniformInitialForcingCoefficient B c Hout CPeriod CLambda BEnd CF := by
  let CT := CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)
  let CE := 2 * (c ^ (4 : ℕ))⁻¹ * B * Hout * CPeriod
  have hCT : 0 ≤ CT := mul_nonneg hCLambda.le (Real.rpow_nonneg (by positivity) _)
  have hCE : 0 ≤ CE := by dsimp only [CE]; positivity
  obtain ⟨CF, hCF, hForce⟩ := exists_initial_forcing_coefficient hB hCT hCE
  refine ⟨CF, hCF, ?_⟩
  intro C ε hε hPhys hcEq hLarge hScale hRadius hVolume hCentre hCap hError
  have hTail : neckParameter C 0 * labelBracket (signedRadius C 0) ^ ((3 - deltaZero) / deltaZero) ≤ CT * ε :=
    initial_forcing_tail_le hPhys.mass_pos hPhys.scale_pos hEnd hLarge hScale hRadius
  have hExt := initial_exterior_forcing_budget_le hPhys.period_pos (hcEq.symm ▸ hc) hB hOut
    hVolume hCentre hPhys.height_pos hCap hError
  have hExt' : exteriorBudget C 0 ≤ CE * ε := by simpa only [CE, hcEq] using hExt
  exact hForce C hε hPhys hTail hExt'

/-- The strict scalar inequalities at the initial neck. The three
forcing budgets use the common coefficient and (v=m^3/l). -/
def InitialScalarBounds {μ : ℝ} (P : S04.Prop02.Parameters μ)
    (c₀ CF ε S m l L d₀ dStar : ℝ) : Prop :=
  let v := m ^ (3 : ℕ) / l
  S04.Prop02Edges.endpointForcingBudget P.a₁ P.A₁ (CF * v ^ (2 : ℕ)) (CF * v ^ (2 : ℕ))
      P.κ P.θ (Similarity.responseRate deltaZero) (3 * deltaZero / 20) L < 1 ∧
    CF * v ^ (2 : ℕ) < P.κ / 2 ∧
    d₀ + CF * v ^ (2 : ℕ) + CF * ε * v + S * m ^ (3 : ℕ) / (l * c₀ ^ (3 : ℕ)) +
      L ^ (μ / Similarity.responseRate deltaZero - (3 / deltaZero - 1)) < dStar

theorem initialScalarBounds_iff_chart_budgets {μ CF ε dStar : ℝ} (P : S04.Prop02.Parameters μ)
    (C : Chart) (hL : C.Lb = C.Lh)
    (hM : C.εM = CF * neckParameter C 0 ^ (2 : ℕ))
    (hW : C.εW = CF * neckParameter C 0 ^ (2 : ℕ)) (hI : C.εI = CF * ε * neckParameter C 0) :
    InitialScalarBounds P C.c₀ CF ε C.period (C.m 0) (C.l 0) C.Lh (C.initialSlopeDefect μ) dStar ↔
      C.endpointBudget P < 1 ∧ C.εM < P.κ / 2 ∧ C.smallness μ < dStar := by
  simp only [InitialScalarBounds, Chart.endpointBudget, Chart.smallness, hL, hM, hW, hI, neckParameter]

/-- The model's three strict scalar margins hold uniformly as its
height tends to zero, once its strict scale upper bound is fixed. -/
theorem exists_model_initial_scalar_bounds {μ c₀ CF CLambda dStar : ℝ}
    (hμ : μ ≤ 1 / 100) (hc₀ : 0 < c₀) (hCF : 0 ≤ CF) (hCLambda : 0 < CLambda) (hdStar : 0 < dStar) :
    ∃ mStar > 0, ∀ {S m ε : ℝ}, 0 < m → m < mStar → 0 < S → 0 < ε → ε ≤ 1 →
      S⁻¹ ≤ CLambda * ε → InitialScalarBounds (modelScalarParameters μ hμ) c₀ CF ε S m
        (S * m ^ deltaZero) (Similarity.heightCoordinate deltaZero (c₀ / m)) 0 dStar := by
  let P := modelScalarParameters μ hμ
  have hδ : 0 < deltaZero := zero_lt_two.trans two_lt_deltaZero
  have hδU : deltaZero < 5 / 2 := by linarith only [deltaZero_bounds.2]
  have hθ : 0 ≤ P.θ := by
    change 0 ≤ (5 - 2 * deltaZero) / deltaZero
    exact div_nonneg (by linarith only [hδU]) hδ.le
  have hκ := (mul_nonneg hθ (Similarity.responseRate_pos two_lt_deltaZero).le).trans_lt P.forcing_decay
  obtain ⟨mStar, hmStar, hSmall⟩ := model_scalar_budgets_small (a := 3 * deltaZero / 20)
    two_lt_deltaZero hδU (P.theta_low.trans P.theta_high) P.a₁_pos P.slopes_order
    hκ P.forcing_decay hc₀ hCF hCLambda hdStar
  refine ⟨mStar, hmStar, ?_⟩
  intro S m ε hm hm₁ hS hε hε₁ hInv
  have h := hSmall hm hm₁ hS hε hε₁ hInv
  change InitialScalarBounds P c₀ CF ε S m (S * m ^ deltaZero) _ 0 dStar
  unfold InitialScalarBounds
  have hθEq : P.θ = modelWindowExponent deltaZero := rfl
  rw [hθEq]
  dsimp only
  simp only [zero_add]
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The strict inequalities persist under continuous changes of the
initial field's measured height, scale, period, endpoints and defect. -/
theorem eventually_initial_scalar_bounds {A : Type*} [TopologicalSpace A] {a₀ : A}
    {μ c₀ CF ε dStar : ℝ} (P : S04.Prop02.Parameters μ) (hc₀ : 0 < c₀)
    {m l S L d₀ : A → ℝ} (hMass : ContinuousAt m a₀) (hScale : ContinuousAt l a₀)
    (hScale₀ : 0 < l a₀) (hPeriod : ContinuousAt S a₀) (hL : ContinuousAt L a₀) (hL₀ : 0 < L a₀)
    (hDefect : ContinuousAt d₀ a₀)
    (hModel : InitialScalarBounds P c₀ CF ε (S a₀) (m a₀) (l a₀) (L a₀) (d₀ a₀) dStar) :
    ∀ᶠ a in 𝓝 a₀, InitialScalarBounds P c₀ CF ε (S a) (m a) (l a) (L a) (d₀ a) dStar := by
  let v (a : A) := m a ^ (3 : ℕ) / l a
  let em (a : A) := CF * v a ^ (2 : ℕ)
  have hv : ContinuousAt v a₀ := (hMass.pow 3).div hScale hScale₀.ne'
  have hM : ContinuousAt em a₀ := continuousAt_const.mul (hv.pow 2)
  have hI : ContinuousAt (fun a => CF * ε * v a) a₀ := continuousAt_const.mul hv
  have hEdge : ContinuousAt (fun a => S04.Prop02Edges.endpointForcingBudget P.a₁ P.A₁
      (em a) (em a) P.κ P.θ (Similarity.responseRate deltaZero) (3 * deltaZero / 20) (L a)) a₀ := by
    unfold S04.Prop02Edges.endpointForcingBudget
    let k := Real.exp (3 * deltaZero / 20 + 1)
    have hp : 0 < k * L a₀ := mul_pos (Real.exp_pos _) hL₀
    have hWeight : ContinuousAt (fun a => (k * L a) ^ P.θ) a₀ :=
      (continuousAt_const.mul hL).rpow_const (Or.inl hp.ne')
    exact continuousAt_const.mul ((hM.mul_const _).div_const _ |>.add
      ((continuousAt_const.mul hM).mul hWeight |>.div_const _))
  have hD : ContinuousAt (fun a => d₀ a + em a + CF * ε * v a + S a * m a ^ (3 : ℕ) /
      (l a * c₀ ^ (3 : ℕ)) + L a ^ (μ / Similarity.responseRate deltaZero - (3 / deltaZero - 1))) a₀ := by
    have hVol := (hPeriod.mul (hMass.pow 3)).div (hScale.mul_const (c₀ ^ (3 : ℕ)))
      (mul_ne_zero hScale₀.ne' (pow_ne_zero _ hc₀.ne'))
    exact ((((hDefect.add hM).add hI).add hVol).add (hL.rpow_const (Or.inl hL₀.ne')))
  filter_upwards [hEdge.tendsto.eventually_lt_const hModel.1, hM.tendsto.eventually_lt_const hModel.2.1,
    hD.tendsto.eventually_lt_const hModel.2.2] with a ha hMa hDa
  exact ⟨ha, hMa, hDa⟩

end DropFormation.Manuscript.AppF
