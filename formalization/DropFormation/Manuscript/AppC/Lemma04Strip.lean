import DropFormation.Manuscript.AppC.Lemma04LargeFrequency
import DropFormation.Manuscript.AppC.Lemma04StripGeometry
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Holomorphic cylinder symbols in Lemma C.4

The grouped Bessel series remove the zero-frequency singularities. Positivity
on the real axis, compactness, and the sector tail give a common strip.
-/

set_option autoImplicit false

open Asymptotics Set Filter
open scoped NNReal

namespace DropFormation.Manuscript.AppC.Lemma04Strip

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel
open DropFormation.Manuscript.AppC.Lemma04LargeFrequency

noncomputable section

private def besselCoeff (m n : ℕ) : ℂ :=
  1 / ((n.factorial : ℂ) * ((n + m).factorial : ℂ))

private theorem radius_besselCoeff (m : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ (besselCoeff m)).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (Real.summable_pow_div_factorial (r : ℝ))
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hfac : (1 : ℝ) ≤ ((n + m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + m)
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  simp only [besselCoeff, norm_div, norm_one, norm_mul, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hn (by nlinarith)

private def besselEven (m : ℕ) (z : ℂ) : ℂ :=
  FormalMultilinearSeries.ofScalarsSum (besselCoeff m) ((z / 2) ^ 2)

private theorem besselEven_eq_tsum (m : ℕ) (z : ℂ) :
    besselEven m z =
      ∑' n : ℕ, ((z / 2) ^ 2) ^ n / ((n.factorial : ℂ) * ((n + m).factorial : ℂ)) := by
  unfold besselEven
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro n
  simp [besselCoeff, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem besselEven_analyticAt (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (besselEven m) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ 2) z :=
    (analyticAt_id.div_const (c := 2)).pow 2
  apply AnalyticAt.comp _ h
  apply (FormalMultilinearSeries.ofScalars ℂ (besselCoeff m)).analyticOnNhd
  simp [radius_besselCoeff]

private theorem besselEven_neg (m : ℕ) (z : ℂ) : besselEven m (-z) = besselEven m z := by
  simp [besselEven, neg_div]

private theorem complexI0_eq_besselEven (z : ℂ) : complexI0 z = besselEven 0 z := by
  simp [complexI0, complexI0Term, besselEven_eq_tsum, pow_two]

private theorem complexI1_eq_besselEven (z : ℂ) : complexI1 z = z / 2 * besselEven 1 z := by
  rw [besselEven_eq_tsum, ← tsum_mul_left]
  simp [complexI1, complexI1Term, mul_div_assoc]

private theorem complexI1_analyticAt (z : ℂ) : AnalyticAt ℂ complexI1 z := by
  rw [show complexI1 = (fun w : ℂ => w / 2 * besselEven 1 w) from
    funext complexI1_eq_besselEven]
  exact (analyticAt_id.div_const (c := 2)).mul (besselEven_analyticAt 1 z)

private theorem besselEven_zero (m : ℕ) : besselEven m 0 = 1 / (m.factorial : ℂ) := by
  simp [besselEven, FormalMultilinearSeries.ofScalarsSum_zero, besselCoeff, smul_eq_mul]

/-- The entire continuation of the Bessel denominator divided by the squared frequency. -/
def normalizedDenominator (z : ℂ) : ℂ :=
  besselEven 0 z ^ 2 - complexI1 z ^ 2 - (besselEven 1 z / 2) ^ 2

theorem normalizedDenominator_analyticAt (z : ℂ) : AnalyticAt ℂ normalizedDenominator z := by
  exact (((besselEven_analyticAt 0 z).pow 2).sub ((complexI1_analyticAt z).pow 2)).sub
    (((besselEven_analyticAt 1 z).div_const (c := 2)).pow 2)

theorem normalizedDenominator_mul_sq (z : ℂ) : z ^ 2 * normalizedDenominator z =
    complexDenominator z := by
  change z ^ 2 * (besselEven 0 z ^ 2 - complexI1 z ^ 2 - (besselEven 1 z / 2) ^ 2) =
    z ^ 2 * (complexI0 z ^ 2 - complexI1 z ^ 2) - complexI1 z ^ 2
  rw [complexI0_eq_besselEven, complexI1_eq_besselEven]
  ring

theorem normalizedDenominator_neg (z : ℂ) : normalizedDenominator (-z) = normalizedDenominator z := by
  simp [normalizedDenominator, complexI1_eq_besselEven, besselEven_neg, neg_div]

theorem normalizedDenominator_zero : normalizedDenominator 0 = 3 / 4 := by
  norm_num [normalizedDenominator, complexI1_eq_besselEven, besselEven_zero]

private theorem complexDenominator_at_real (y : ℝ) : complexDenominator (y : ℂ) =
    (cylinderDenominator y (besselI0 y) (besselI1 y) : ℂ) := by
  change (y : ℂ) ^ 2 * (complexI0 (y : ℂ) ^ 2 - complexI1 (y : ℂ) ^ 2) -
    complexI1 (y : ℂ) ^ 2 = _
  push_cast [cylinderDenominator]
  rw [complexI0_ofReal, complexI1_ofReal]

theorem normalizedDenominator_ofReal_ne_zero (x : ℝ) : normalizedDenominator (x : ℂ) ≠ 0 := by
  have hpos (y : ℝ) (hy : 0 < y) : normalizedDenominator (y : ℂ) ≠ 0 := by
    intro hz
    have h : cylinderDenominator y (besselI0 y) (besselI1 y) = 0 := by
      exact_mod_cast (calc
        (cylinderDenominator y (besselI0 y) (besselI1 y) : ℂ) =
          complexDenominator (y : ℂ) := (complexDenominator_at_real y).symm
        _ = (y : ℂ) ^ 2 * normalizedDenominator (y : ℂ) := (normalizedDenominator_mul_sq _).symm
        _ = 0 := by rw [hz, mul_zero])
    exact (cylinderDenominator_pos hy).ne' h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa only [Complex.ofReal_neg, normalizedDenominator_neg] using hpos (-x) (neg_pos.mpr hx)
  · norm_num [normalizedDenominator_zero]
  · exact hpos x hx

/-- The capillary symbol with its removable value at zero. -/
def extendedOmega (z : ℂ) : ℂ :=
  (1 - z ^ 2) * (besselEven 1 z / 2) ^ 2 / (2 * normalizedDenominator z)

/-- The strain symbol with its removable value at zero. -/
def extendedBe (z : ℂ) : ℂ :=
  3 * (besselEven 0 z ^ 2 - complexI1 z ^ 2 - besselEven 0 z * (besselEven 1 z / 2)) /
    (2 * normalizedDenominator z)

theorem extendedOmega_zero : extendedOmega 0 = 1 / 6 := by
  norm_num [extendedOmega, normalizedDenominator_zero, besselEven_zero]

theorem extendedBe_zero : extendedBe 0 = 1 := by
  norm_num [extendedBe, normalizedDenominator_zero, besselEven_zero, complexI1_eq_besselEven]

theorem extendedOmega_analyticAt {z : ℂ} (hz : normalizedDenominator z ≠ 0) :
    AnalyticAt ℂ extendedOmega z := by
  apply AnalyticAt.div _ (analyticAt_const.mul (normalizedDenominator_analyticAt z))
    (mul_ne_zero two_ne_zero hz)
  exact (analyticAt_const.sub (analyticAt_id.pow 2)).mul
    (((besselEven_analyticAt 1 z).div_const (c := 2)).pow 2)

theorem extendedBe_analyticAt {z : ℂ} (hz : normalizedDenominator z ≠ 0) :
    AnalyticAt ℂ extendedBe z := by
  apply AnalyticAt.div _ (analyticAt_const.mul (normalizedDenominator_analyticAt z))
    (mul_ne_zero two_ne_zero hz)
  exact analyticAt_const.mul
    ((((besselEven_analyticAt 0 z).pow 2).sub ((complexI1_analyticAt z).pow 2)).sub
      ((besselEven_analyticAt 0 z).mul ((besselEven_analyticAt 1 z).div_const (c := 2))))

theorem extendedOmega_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    extendedOmega z = complexOmega z := by
  change (1 - z ^ 2) * (besselEven 1 z / 2)^2 / (2 * normalizedDenominator z) =
    (1 - z ^ 2) * complexI1 z ^ 2 / (2 * complexDenominator z)
  rw [← normalizedDenominator_mul_sq, complexI1_eq_besselEven]
  by_cases hd : normalizedDenominator z = 0
  · simp [hd]
  · field_simp [hd, hz]

theorem extendedBe_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    extendedBe z = complexBe z := by
  change 3 * (besselEven 0 z ^ 2 - complexI1 z ^ 2 - besselEven 0 z * (besselEven 1 z / 2)) /
    (2 * normalizedDenominator z) = 3 * z *
    (z * (complexI0 z ^ 2 - complexI1 z ^ 2) - complexI0 z * complexI1 z) /
    (2 * complexDenominator z)
  rw [← normalizedDenominator_mul_sq, complexI0_eq_besselEven, complexI1_eq_besselEven]
  by_cases hd : normalizedDenominator z = 0
  · simp [hd]
  · field_simp [hd, hz]

theorem extendedOmega_ofReal {x : ℝ} (hx : x ≠ 0) :
    extendedOmega (x : ℂ) = (cylinderOmega x (besselI0 x) (besselI1 x) : ℂ) := by
  rw [extendedOmega_eq_of_ne_zero (Complex.ofReal_ne_zero.mpr hx)]
  change (1 - (x : ℂ) ^ 2) * complexI1 (x : ℂ) ^ 2 / (2 * complexDenominator (x : ℂ)) = _
  rw [complexI1_ofReal, complexDenominator_at_real]
  unfold cylinderOmega
  push_cast
  rfl

theorem extendedBe_ofReal {x : ℝ} (hx : x ≠ 0) :
    extendedBe (x : ℂ) = (cylinderBe x (besselI0 x) (besselI1 x) : ℂ) := by
  rw [extendedBe_eq_of_ne_zero (Complex.ofReal_ne_zero.mpr hx)]
  change 3 * (x : ℂ) *
    ((x : ℂ) * (complexI0 (x : ℂ) ^ 2 - complexI1 (x : ℂ) ^ 2) -
      complexI0 (x : ℂ) * complexI1 (x : ℂ)) / (2 * complexDenominator (x : ℂ)) = _
  rw [complexI0_ofReal, complexI1_ofReal, complexDenominator_at_real]
  unfold cylinderBe
  push_cast
  rfl

theorem extendedOmega_neg (z : ℂ) : extendedOmega (-z) = extendedOmega z := by
  simp [extendedOmega, besselEven_neg, normalizedDenominator_neg]

theorem extendedBe_neg (z : ℂ) : extendedBe (-z) = extendedBe z := by
  simp [extendedBe, besselEven_neg, normalizedDenominator_neg, complexI1_eq_besselEven, neg_div]

theorem normalizedDenominator_ne_zero_on_strip :
    ∃ ε > 0, ∀ z : ℂ, |z.im| < ε → normalizedDenominator z ≠ 0 := by
  apply even_nonzero_on_strip
    (continuous_iff_continuousAt.2 fun z => (normalizedDenominator_analyticAt z).continuousAt)
    normalizedDenominator_neg normalizedDenominator_ofReal_ne_zero
  exact complexDenominator_eventually_ne_zero.mono fun z hz h =>
    hz (by rw [← normalizedDenominator_mul_sq, h, mul_zero])

theorem cylinder_symbols_analytic_on_strip :
    ∃ ε > 0, AnalyticOnNhd ℂ extendedOmega {z : ℂ | |z.im| < ε} ∧
      AnalyticOnNhd ℂ extendedBe {z : ℂ | |z.im| < ε} := by
  obtain ⟨ε, hε, h⟩ := normalizedDenominator_ne_zero_on_strip
  exact ⟨ε, hε, fun z hz => extendedOmega_analyticAt (h z hz),
    fun z hz => extendedBe_analyticAt (h z hz)⟩

private theorem extended_symbols_sector_bounds :
    ∃ ρ ≥ (1 : ℝ), ∃ C > 0, ∀ z : ℂ, ρ ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 →
      normalizedDenominator z ≠ 0 ∧ ‖extendedOmega z + z / 2‖ ≤ C ∧ ‖extendedBe z‖ ≤ C := by
  obtain ⟨C₀, hC₀, hΩ⟩ := complexOmega_plus_half_id.exists_pos
  obtain ⟨C₁, hC₁, hBe⟩ := complexBe_inv_id.exists_pos
  have hevent : ∀ᶠ z : ℂ in sectorAtInfinity, complexDenominator z ≠ 0 ∧
      ‖complexOmega z + z / 2‖ ≤ C₀ ∧ ‖complexBe z‖ ≤ C₁ * ‖z⁻¹‖ := by
    filter_upwards [complexDenominator_eventually_ne_zero, hΩ.bound, hBe.bound] with z hz hω hb
    exact ⟨hz, by simpa using hω, hb⟩
  obtain ⟨r, hr⟩ := exists_quarter_sector_tail hevent
  refine ⟨max 1 r, le_max_left _ _, max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro z hz ha
  have hnorm : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hnz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hnorm)
  obtain ⟨hd, hω, hb⟩ := hr z ((le_max_right _ _).trans hz) ha
  rw [← extendedOmega_eq_of_ne_zero hnz] at hω
  rw [← extendedBe_eq_of_ne_zero hnz] at hb
  have hib : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm
  refine ⟨fun h => hd (by rw [← normalizedDenominator_mul_sq, h, mul_zero]),
    hω.trans (le_max_left _ _), hb.trans ?_⟩
  calc
    C₁ * ‖z⁻¹‖ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hib hC₁.le
    _ ≤ max C₀ C₁ := by rw [mul_one]; exact le_max_right _ _

theorem cylinder_symbols_Cauchy_right :
    ∃ R ≥ (2 : ℝ), ∃ C > 0, ∀ (n : ℕ) (z : ℂ), R ≤ z.re → |z.im| ≤ 1 →
      ‖iteratedDeriv n (fun w : ℂ => extendedOmega w + w / 2) z‖ ≤
        (n.factorial : ℝ) * C / (z.re / 4) ^ n ∧
      ‖iteratedDeriv n extendedBe z‖ ≤ (n.factorial : ℝ) * C / (z.re / 4) ^ n := by
  obtain ⟨ρ, _, C, hC, hbound⟩ := extended_symbols_sector_bounds
  refine ⟨max 2 (2 * ρ), le_max_left _ _, C, hC, ?_⟩
  intro n z hz hi
  have hω : DifferentiableOn ℂ (fun w : ℂ => extendedOmega w + w / 2)
      {w : ℂ | ρ ≤ ‖w‖ ∧ |w.arg| ≤ Real.pi / 4} := by
    intro w hw
    exact ((extendedOmega_analyticAt (hbound w hw.1 hw.2).1).add
      (analyticAt_id.div_const (c := 2))).differentiableAt.differentiableWithinAt
  have hb : DifferentiableOn ℂ extendedBe {w : ℂ | ρ ≤ ‖w‖ ∧ |w.arg| ≤ Real.pi / 4} := by
    intro w hw
    exact (extendedBe_analyticAt (hbound w hw.1 hw.2).1).differentiableAt.differentiableWithinAt
  exact ⟨norm_iteratedDeriv_right_half_strip hω (fun w hn ha => (hbound w hn ha).2.1) hz hi n,
    norm_iteratedDeriv_right_half_strip hb (fun w hn ha => (hbound w hn ha).2.2) hz hi n⟩

/-- The cylindrical linearized Stokes multiplier with radius and axial strain. -/
def cylinderMultiplier (R e : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ)⁻¹ * extendedOmega ((R : ℂ) * z) + (e : ℂ) * (extendedBe ((R : ℂ) * z) - 1 / 2)

theorem cylinderMultiplier_ofReal {R x : ℝ} (hR : R ≠ 0) (hx : x ≠ 0) (e : ℝ) :
    cylinderMultiplier R e (x : ℂ) =
      ((R⁻¹ * cylinderOmega (R * x) (besselI0 (R * x)) (besselI1 (R * x)) +
        e * (cylinderBe (R * x) (besselI0 (R * x)) (besselI1 (R * x)) - 1 / 2) : ℝ) : ℂ) := by
  unfold cylinderMultiplier
  rw [← Complex.ofReal_mul, extendedOmega_ofReal (mul_ne_zero hR hx),
    extendedBe_ofReal (mul_ne_zero hR hx)]
  push_cast
  rfl

theorem cylinderMultiplier_zero (R e : ℝ) :
    cylinderMultiplier R e 0 = (R : ℂ)⁻¹ / 6 + (e : ℂ) / 2 := by
  simp only [cylinderMultiplier, mul_zero, extendedOmega_zero, extendedBe_zero]
  ring

theorem cylinderMultiplier_neg (R e : ℝ) (z : ℂ) :
    cylinderMultiplier R e (-z) = cylinderMultiplier R e z := by
  simp [cylinderMultiplier, extendedOmega_neg, extendedBe_neg]

private theorem cylinderMultiplier_analyticAt {R e : ℝ} {z : ℂ}
    (hz : normalizedDenominator ((R : ℂ) * z) ≠ 0) :
    AnalyticAt ℂ (cylinderMultiplier R e) z := by
  have hR : AnalyticAt ℂ (fun w : ℂ => (R : ℂ) * w) z := analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.mul ((extendedOmega_analyticAt hz).comp hR)).add
    (analyticAt_const.mul (((extendedBe_analyticAt hz).comp hR).sub analyticAt_const))

theorem cylinderMultiplier_analytic_on_strip :
    ∃ ε > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ,
      AnalyticOnNhd ℂ (cylinderMultiplier R e) {z : ℂ | |z.im| < ε} := by
  obtain ⟨ε, hε, h⟩ := normalizedDenominator_ne_zero_on_strip
  refine ⟨ε / 2, by positivity, fun R hR e z hz => cylinderMultiplier_analyticAt (h _ ?_)⟩
  have hR0 : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1
  have him : |z.im| < ε / 2 := hz
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hR0]
  calc
    R * |z.im| ≤ 2 * |z.im| := mul_le_mul_of_nonneg_right hR.2 (abs_nonneg _)
    _ < ε := by linarith

theorem cylinderMultiplier_sector_bounds {K : ℝ} (hK : 0 ≤ K) :
    ∃ ρ ≥ (1 : ℝ), ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      DifferentiableOn ℂ (fun z : ℂ => cylinderMultiplier R e z + (1 / 2 : ℂ) * z)
        {z : ℂ | ρ ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi / 4} ∧
      ∀ z : ℂ, ρ ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 →
        ‖cylinderMultiplier R e z + (1 / 2 : ℂ) * z‖ ≤ C := by
  obtain ⟨ρ, hρ, C, hC, hbound⟩ := extended_symbols_sector_bounds
  refine ⟨2 * ρ, by linarith, 2 * C + K * (C + 1 / 2), by positivity, ?_⟩
  intro R hR e he
  have hR0 : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1
  have hRnz : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hscaled (z : ℂ) (hz : 2 * ρ ≤ ‖z‖) (ha : |z.arg| ≤ Real.pi / 4) :=
    hbound ((R : ℂ) * z) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
      exact (show ρ ≤ (1 / 2 : ℝ) * ‖z‖ by linarith).trans
        (mul_le_mul_of_nonneg_right hR.1 (norm_nonneg z)))
      (by simpa only [Complex.arg_real_mul z hR0] using ha)
  constructor
  · intro z hz
    exact ((cylinderMultiplier_analyticAt (hscaled z hz.1 hz.2).1).add
      (analyticAt_const.mul analyticAt_id)).differentiableAt.differentiableWithinAt
  · intro z hz ha
    have hsplit : cylinderMultiplier R e z + (1 / 2 : ℂ) * z =
        (R : ℂ)⁻¹ * (extendedOmega ((R : ℂ) * z) + (R : ℂ) * z / 2) +
          (e : ℂ) * (extendedBe ((R : ℂ) * z) - 1 / 2) := by
      have hcancel : (R : ℂ)⁻¹ * ((R : ℂ) * z / 2) = z / 2 := by
        rw [← mul_div_assoc, inv_mul_cancel_left₀ hRnz]
      rw [cylinderMultiplier, mul_add, hcancel]
      ring
    have hb : ‖extendedBe ((R : ℂ) * z) - 1 / 2‖ ≤ C + 1 / 2 := by
      simpa [norm_div] using (norm_sub_le _ (1 / 2 : ℂ)).trans
        (add_le_add_left (hscaled z hz ha).2.2 ‖(1 / 2 : ℂ)‖)
    have hInv : ‖(R : ℂ)⁻¹‖ ≤ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, ← one_div]
      exact (div_le_iff₀ hR0).mpr (by linarith [hR.1])
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add
      (mul_le_mul hInv (hscaled z hz ha).2.1 (norm_nonneg _) (by norm_num))
      (mul_le_mul he hb (norm_nonneg _) hK)

theorem cylinderMultiplier_weighted_tail {K : ℝ} (hK : 0 ≤ K) :
    ∃ S ≥ (2 : ℝ), ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ (j : ℕ) (z : ℂ), S ≤ |z.re| → |z.im| ≤ 1 →
        ‖iteratedDeriv (j + 2) (fun w : ℂ => w ^ j * cylinderMultiplier R e w) z‖ ≤
          ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2) / z.re ^ 2 := by
  obtain ⟨ρ, _, C, hC, h⟩ := cylinderMultiplier_sector_bounds hK
  refine ⟨max 2 (2 * ρ), le_max_left _ _, C, hC, ?_⟩
  intro R hR e he j z hz hi
  obtain ⟨hd, hbound⟩ := h R hR e he
  by_cases hre : 0 ≤ z.re
  · rw [abs_of_nonneg hre] at hz
    exact norm_iteratedDeriv_weighted_right_half_strip hd hbound hz hi j
  · rw [abs_of_nonpos (le_of_not_ge hre)] at hz
    simpa only [neg_sq] using
      norm_iteratedDeriv_weighted_even_left_half_strip
        (cylinderMultiplier_neg R e) hd hbound hz hi j

end

end DropFormation.Manuscript.AppC.Lemma04Strip
