import DropFormation.Manuscript.S06.Prop01
import DropFormation.Manuscript.S08.BootstrapNeckDecay

/-!
# Decaying forcing budgets in Proposition 8.1

The square of the neck parameter controls both modulation and signed
forcing. The growing endpoint weight removes one of the two exponential
factors in the interior moment. The exterior contributes at the same
rate using the slenderness bound on its budget.
-/

open MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapForcingBudgets

open S03.Prop01 (deltaZero)
open S04.Prop02 (Chart)
open S06.Prop01 (Hypotheses exteriorBudget neckParameter signedRadius)
open S06.Prop01Tension (labelBracket)
open BootstrapNeckDecay (gammaC)

/-- The inverse-square length identity and a height cap give the
upper bound on the volume-label period. -/
theorem period_le_of_inverse_square_integral {C : Chart} {σ L₁ Hout ε : ℝ}
    (hS : 0 ≤ C.period) (hCont : ContinuousOn (C.H σ) C.periodSet)
    (hPos : ∀ s ∈ C.periodSet, 0 < C.H σ s)
    (hCap : ∀ s ∈ C.periodSet, C.H σ s ≤ Hout)
    (hLength : L₁ / ε = ∫ s in C.periodStart..C.periodStart + C.period,
      (C.H σ s ^ (2 : ℕ))⁻¹) :
    C.period ≤ L₁ * Hout ^ (2 : ℕ) / ε := by
  have hEnd : C.periodStart ≤ C.periodStart + C.period := le_add_of_nonneg_right hS
  have hStart : C.periodStart ∈ C.periodSet := ⟨le_rfl, hEnd⟩
  have hOut : 0 < Hout := (hPos _ hStart).trans_le (hCap _ hStart)
  have hInv : ContinuousOn (fun s : ℝ => (C.H σ s ^ (2 : ℕ))⁻¹) C.periodSet :=
    (hCont.pow 2).inv₀ fun s hs => (pow_pos (hPos s hs) 2).ne'
  have hInt : IntervalIntegrable (fun s : ℝ => (C.H σ s ^ (2 : ℕ))⁻¹) volume
      C.periodStart (C.periodStart + C.period) :=
    hInv.intervalIntegrable_of_Icc hEnd
  have hLower := intervalIntegral.integral_mono_on (μ := volume) hEnd
    (intervalIntegrable_const (c := (Hout ^ (2 : ℕ))⁻¹)) hInt
    (fun s hs => inv_anti₀ (pow_pos (hPos s hs) 2)
      (pow_le_pow_left₀ (hPos s hs).le (hCap s hs) 2))
  rw [← hLength, intervalIntegral.integral_const,
    show C.periodStart + C.period - C.periodStart = C.period by ring, smul_eq_mul] at hLower
  have hDiv : C.period / (Hout ^ (2 : ℕ)) ≤ L₁ / ε := by
    simpa only [div_eq_mul_inv] using hLower
  calc
    _ ≤ L₁ / ε * Hout ^ (2 : ℕ) := (div_le_iff₀ (pow_pos hOut 2)).mp hDiv
    _ = _ := by ring

/-- The quadratic relative error and the volume-label period bound give
the linear exterior forcing budget at the current logarithmic time. -/
theorem exterior_forcing_budget_le {C : Chart} {σ B Hout ε L₁ : ℝ}
    (hS : 0 < C.period) (hc₀ : 0 < C.c₀) (hB : 0 ≤ B) (hε : 0 < ε)
    (hPeriod : C.period ≤ L₁ * Hout ^ (2 : ℕ) / ε)
    (hCentre : C.centre σ ∈ C.periodSet)
    (hPos : ∀ s ∈ C.periodSet, 0 < C.H σ s)
    (hCap : ∀ s ∈ C.periodSet, C.H σ s ≤ Hout)
    (hError : ∀ s ∈ C.periodSet, |C.E σ s / C.H σ s| ≤ B * ε ^ (2 : ℕ)) :
    exteriorBudget C σ ≤ (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * L₁ * Hout ^ (3 : ℕ)) * ε := by
  let J := B * ε ^ (2 : ℕ) * Hout
  have hOut : 0 ≤ Hout := (hPos _ hCentre).le.trans (hCap _ hCentre)
  have hJ₀ : 0 ≤ J := by dsimp only [J]; positivity
  have hJ (s : ℝ) (hs : s ∈ C.periodSet) : |C.E σ s| ≤ J := by
    have h := (div_le_iff₀ (hPos s hs)).mp (by
      simpa only [abs_div, abs_of_pos (hPos s hs)] using hError s hs)
    exact h.trans (mul_le_mul_of_nonneg_left (hCap s hs) (by positivity))
  have hSup : sSup ((fun s => |C.E σ s|) '' C.exterior) ≤ J := by
    by_cases hne : ((fun s => |C.E σ s|) '' C.exterior).Nonempty
    · apply csSup_le hne
      rintro _ ⟨s, hs, rfl⟩
      exact hJ s hs.1
    · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hJ₀
  have hScaledPeriod : C.period * ε ^ (2 : ℕ) ≤ (L₁ * Hout ^ (2 : ℕ)) * ε := by
    calc
      _ ≤ (L₁ * Hout ^ (2 : ℕ) / ε) * ε ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hPeriod (sq_nonneg ε)
      _ = _ := by rw [pow_two ε, ← mul_assoc, div_mul_cancel₀ _ hε.ne']
  unfold exteriorBudget
  calc
    _ ≤ C.period * (C.c₀ ^ (4 : ℕ))⁻¹ * (J + J) :=
      mul_le_mul_of_nonneg_left (add_le_add hSup (hJ _ hCentre)) (by positivity)
    _ = (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * Hout) * (C.period * ε ^ (2 : ℕ)) := by
      dsimp only [J]
      ring
    _ ≤ (2 * (C.c₀ ^ (4 : ℕ))⁻¹ * B * Hout) * ((L₁ * Hout ^ (2 : ℕ)) * ε) :=
      mul_le_mul_of_nonneg_left hScaledPeriod (by positivity)
    _ = _ := by ring

/-- One forcing coefficient, fixed before the initial height and time,
gives the three decaying budgets of Proposition 8.1 from Proposition 6.1. -/
theorem exists_decaying_forcing_coefficient {B Ctail Cexterior : ℝ}
    (hB : 0 ≤ B) (hCtail : 0 ≤ Ctail) (hCexterior : 0 ≤ Cexterior) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ (C : Chart) (σ ε : ℝ), 0 ≤ ε →
      Hypotheses C σ B (1 / 2) (1 / 4) 4 →
      0 ≤ neckParameter C 0 →
      neckParameter C σ ≤ Real.exp (4 / 5) * neckParameter C 0 * Real.exp (-gammaC * σ) →
      neckParameter C 0 * labelBracket (signedRadius C σ) ^ ((3 - deltaZero) / deltaZero) ≤
        Ctail * ε * Real.exp (gammaC * σ) →
      exteriorBudget C σ ≤ Cexterior * ε →
      (|C.M₀ σ| + |C.M₁ σ| ≤ CF * neckParameter C 0 ^ (2 : ℕ) *
        Real.exp (-(2 * gammaC) * σ)) ∧
      (∀ y ∈ C.domain σ, |C.W σ y| ≤ CF * neckParameter C 0 ^ (2 : ℕ) *
        Real.exp (-(2 * gammaC) * σ) * |y| * min |y| 1 ^ (1 / 2 : ℝ) *
          labelBracket y ^ ((5 - 2 * deltaZero) / deltaZero)) ∧
      |C.forceMoment σ| / C.l σ ≤ CF * ε * neckParameter C 0 * Real.exp (-gammaC * σ) := by
  obtain ⟨ΨM, ΨW, ΨI, hΨM, hΨW, hΨI, hForcing⟩ := S06.Prop01.result hB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) ≤ 4)
  let eStar := Real.exp (4 / 5)
  let CF := 1 + ΨM * eStar ^ 2 + ΨW * eStar ^ 2 +
    (ΨI * eStar ^ 2 * Ctail + eStar * Cexterior)
  have heStar : 0 < eStar := Real.exp_pos _
  have hM : ΨM * eStar ^ 2 ≤ CF := by
    dsimp only [CF]
    linarith only [mul_nonneg hΨW (sq_nonneg eStar),
      mul_nonneg (mul_nonneg hΨI (sq_nonneg eStar)) hCtail, mul_nonneg heStar.le hCexterior]
  have hW : ΨW * eStar ^ 2 ≤ CF := by
    dsimp only [CF]
    linarith only [mul_nonneg hΨM (sq_nonneg eStar),
      mul_nonneg (mul_nonneg hΨI (sq_nonneg eStar)) hCtail, mul_nonneg heStar.le hCexterior]
  have hI : ΨI * eStar ^ 2 * Ctail + eStar * Cexterior ≤ CF := by
    dsimp only [CF]
    linarith only [mul_nonneg hΨM (sq_nonneg eStar), mul_nonneg hΨW (sq_nonneg eStar)]
  refine ⟨CF, by dsimp only [CF]; positivity, ?_⟩
  intro C σ ε hε H hv hDecay hTail hOutside
  let v := neckParameter C 0
  let q := neckParameter C σ
  let b := labelBracket (signedRadius C σ) ^ ((3 - deltaZero) / deltaZero)
  let e := Real.exp (-gammaC * σ)
  let eInv := Real.exp (gammaC * σ)
  have hq : 0 ≤ q := (div_pos (pow_pos H.mass_pos 3) H.scale_pos).le
  have hb : 0 ≤ b := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have he : 0 < e := Real.exp_pos _
  have hDecay' : q ≤ eStar * v * e := hDecay
  have hTail' : v * b ≤ Ctail * ε * eInv := hTail
  have hsq : q ^ (2 : ℕ) ≤ (eStar * v * e) ^ 2 := pow_le_pow_left₀ hq hDecay' 2
  have heSq : e ^ (2 : ℕ) = Real.exp (-(2 * gammaC) * σ) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have heCancel : e * eInv = 1 := by
    dsimp only [e, eInv]
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have heSqCancel : e ^ (2 : ℕ) * eInv = e := by
    rw [pow_two, mul_assoc, heCancel, mul_one]
  have hQuadratic {Ψ : ℝ} (hΨ : 0 ≤ Ψ) (hCoeff : Ψ * eStar ^ 2 ≤ CF) :
      Ψ * q ^ (2 : ℕ) ≤ CF * v ^ (2 : ℕ) * Real.exp (-(2 * gammaC) * σ) := by
    calc
      _ ≤ Ψ * (eStar * v * e) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hsq hΨ
      _ = (Ψ * eStar ^ 2) * (v ^ 2 * e ^ 2) := by ring
      _ ≤ CF * (v ^ 2 * e ^ 2) := mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ = _ := by rw [heSq, mul_assoc]
  obtain ⟨hModulation, hWindow, hMoment⟩ := hForcing C σ H
  refine ⟨hModulation.trans (hQuadratic hΨM hM), ?_, ?_⟩
  · intro y hy
    have hCore : 0 ≤ (min |y| 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (le_min (abs_nonneg _) zero_le_one) _
    have hWeight : 0 ≤ (labelBracket y) ^ ((5 - 2 * deltaZero) / deltaZero) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    exact (hWindow y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hQuadratic hΨW hW) (abs_nonneg _)) hCore) hWeight)
  · have hExt : q * exteriorBudget C σ ≤ (eStar * v * e) * (Cexterior * ε) :=
      (mul_le_mul_of_nonneg_left hOutside hq).trans
        (mul_le_mul_of_nonneg_right hDecay' (mul_nonneg hCexterior hε))
    have hInterior : ΨI * q ^ (2 : ℕ) * b ≤ ΨI * (eStar * v * e) ^ (2 : ℕ) * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hΨI) hb
    calc
      _ ≤ ΨI * q ^ (2 : ℕ) * b + q * exteriorBudget C σ := hMoment
      _ ≤ ΨI * (eStar * v * e) ^ (2 : ℕ) * b + (eStar * v * e) * (Cexterior * ε) :=
        add_le_add hInterior hExt
      _ = (ΨI * eStar ^ 2 * v * e ^ 2) * (v * b) + eStar * Cexterior * (ε * v * e) := by ring
      _ ≤ (ΨI * eStar ^ 2 * v * e ^ 2) * (Ctail * ε * eInv) + eStar * Cexterior * (ε * v * e) :=
        add_le_add (mul_le_mul_of_nonneg_left hTail' (by positivity)) le_rfl
      _ = (ΨI * eStar ^ 2 * Ctail) * (ε * v * (e ^ 2 * eInv)) +
          eStar * Cexterior * (ε * v * e) := by ring
      _ = (ΨI * eStar ^ 2 * Ctail + eStar * Cexterior) * (ε * v * e) := by
        rw [heSqCancel]
        ring
      _ ≤ CF * (ε * v * e) := mul_le_mul_of_nonneg_right hI (mul_nonneg (mul_nonneg hε hv) he.le)
      _ = CF * ε * v * e := by ring

end DropFormation.Manuscript.S08.BootstrapForcingBudgets

end
