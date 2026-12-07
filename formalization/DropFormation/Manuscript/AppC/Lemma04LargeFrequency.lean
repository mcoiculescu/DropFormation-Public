import DropFormation.Manuscript.AppA.Lemma04
import DropFormation.Manuscript.AppC.Lemma04Bessel
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Topology.Algebra.Order.Field

/-!
# Large frequencies in Lemma C.4

The two coefficients in Lemma A.4 determine the cancellations in the
denominator and the corrections to the cylindrical symbols in the right
complex sector and on the positive real axis.
-/

namespace DropFormation.Manuscript.AppC.Lemma04LargeFrequency

open Asymptotics Filter
open scoped Topology
open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel

noncomputable section

private def coefficient {𝕜 : Type*} [Field 𝕜] (ν : ℕ) : 𝕜 := 1 / 8 - (ν : 𝕜) / 2

private def symbolDenominator {𝕜 : Type*} [Field 𝕜] (x a b : 𝕜) : 𝕜 :=
  x ^ 2 * (a ^ 2 - b ^ 2) - b ^ 2

private def symbolOmega {𝕜 : Type*} [Field 𝕜] (x a b : 𝕜) : 𝕜 :=
  (1 - x ^ 2) * b ^ 2 / (2 * symbolDenominator x a b)

private def symbolBe {𝕜 : Type*} [Field 𝕜] (x a b : 𝕜) : 𝕜 :=
  3 * x * (x * (a ^ 2 - b ^ 2) - a * b) / (2 * symbolDenominator x a b)

private structure NormalizedSymbolEstimates {𝕜 : Type*} [NormedField 𝕜] (l : Filter 𝕜)
    (amp : ℕ → 𝕜 → 𝕜) : Prop where
  denominatorSubFrequency :
    (fun x ↦ symbolDenominator x (amp 0 x) (amp 1 x) - x) =O[l] (fun _ ↦ (1 : 𝕜))
  strainCancellation :
    (fun x ↦ x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x) =O[l] (fun x ↦ x⁻¹)
  denominatorNeZero : ∀ᶠ x in l, symbolDenominator x (amp 0 x) (amp 1 x) ≠ 0
  omegaCorrection :
    (fun x ↦ symbolOmega x (amp 0 x) (amp 1 x) + x / 2) =O[l] (fun _ ↦ (1 : 𝕜))
  strain : (fun x ↦ symbolBe x (amp 0 x) (amp 1 x)) =O[l] (fun x ↦ x⁻¹)

private theorem normalized_symbol_estimates {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    {l : Filter 𝕜} (amp : ℕ → 𝕜 → 𝕜)
    (hexp : ∀ {ν : ℕ}, (ν = 0 ∨ ν = 1) →
      (fun x : 𝕜 ↦ amp ν x - (1 + (coefficient ν : 𝕜) * x⁻¹)) =O[l] (fun x ↦ x⁻¹ ^ 2))
    (hinv : (fun x : 𝕜 ↦ x⁻¹) =o[l] (fun _ ↦ (1 : 𝕜)))
    (hne : ∀ᶠ x in l, x ≠ 0) :
    NormalizedSymbolEstimates l amp := by
  let normalizedDenominator (x : 𝕜) := symbolDenominator x (amp 0 x) (amp 1 x)
  have inv_sq_bigO_inv : (fun x : 𝕜 ↦ x⁻¹ ^ 2) =O[l] (fun x : 𝕜 ↦ x⁻¹) :=
    ((isBigO_refl (fun x : 𝕜 ↦ x⁻¹) l).mul hinv.isBigO).congr
      (fun _ ↦ (pow_two _).symm) (fun _ ↦ mul_one _)

  have amp_sub_one : ∀ {ν : ℕ}, (ν = 0 ∨ ν = 1) →
      (fun x : 𝕜 ↦ amp ν x - 1) =O[l] (fun x : 𝕜 ↦ x⁻¹) := fun {ν} hν ↦
    (((hexp hν).trans inv_sq_bigO_inv).add
      ((isBigO_refl (fun x : 𝕜 ↦ x⁻¹) l).const_mul_left (coefficient ν : 𝕜))).congr_left
      (fun _ ↦ by ring)

  have amp_bigO_one : ∀ {ν : ℕ}, (ν = 0 ∨ ν = 1) →
      amp ν =O[l] (fun _ : 𝕜 ↦ (1 : 𝕜)) := fun {ν} hν ↦
    (((amp_sub_one hν).trans hinv.isBigO).add (isBigO_refl (fun _ : 𝕜 ↦ (1 : 𝕜)) l)).congr_left
      (fun _ ↦ by ring)

  have amp_square_expansion : ∀ {ν : ℕ}, (ν = 0 ∨ ν = 1) →
      (fun x : 𝕜 ↦ amp ν x ^ 2 - (1 + 2 * (coefficient ν : 𝕜) * x⁻¹)) =O[l]
        (fun x : 𝕜 ↦ x⁻¹ ^ 2) := by
    intro ν hν
    have hsum : (fun x : 𝕜 ↦ amp ν x + (1 + (coefficient ν : 𝕜) * x⁻¹)) =O[l]
        (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
      (amp_bigO_one hν).add ((isBigO_refl (fun _ : 𝕜 ↦ (1 : 𝕜)) l).add
        (hinv.isBigO.const_mul_left (coefficient ν : 𝕜)))
    have hsquare :
        (fun x : 𝕜 ↦ ((coefficient ν : 𝕜) * x⁻¹) ^ 2) =O[l] (fun x : 𝕜 ↦ x⁻¹ ^ 2) :=
      ((isBigO_refl (fun x : 𝕜 ↦ x⁻¹ ^ 2) l).const_mul_left ((coefficient ν : 𝕜) ^ 2)).congr_left
        (fun _ ↦ by ring)
    exact ((((hexp hν).mul hsum).congr_right (fun _ ↦ mul_one _)).add hsquare).congr_left
      (fun _ ↦ by ring)

  have amp0_sq_sub_amp1_sq :
      (fun x : 𝕜 ↦ amp 0 x ^ 2 - amp 1 x ^ 2 - x⁻¹) =O[l] (fun x : 𝕜 ↦ x⁻¹ ^ 2) := by
    apply ((amp_square_expansion (ν := 0) (.inl rfl)).sub
      (amp_square_expansion (ν := 1) (.inr rfl))).congr_left
    intro x
    norm_num [coefficient]
    ring

  have amp_product_sub_one :
      (fun x : 𝕜 ↦ amp 0 x * amp 1 x - 1) =O[l] (fun x : 𝕜 ↦ x⁻¹) :=
    ((((amp_sub_one (ν := 0) (.inl rfl)).mul (amp_bigO_one (ν := 1) (.inr rfl))).congr_right
      (fun _ ↦ mul_one _)).add (amp_sub_one (ν := 1) (.inr rfl))).congr_left (fun _ ↦ by ring)

  have one_littleO_id : (fun _ : 𝕜 ↦ (1 : 𝕜)) =o[l] (fun x : 𝕜 ↦ x) := by
    have hinv_ne : ∀ᶠ x : 𝕜 in l, x⁻¹ = 0 → (1 : 𝕜) = 0 :=
      hne.mono fun _ hx h ↦ (inv_ne_zero hx h).elim
    simpa only [inv_one, inv_inv] using hinv.inv_rev hinv_ne

  have amp1_sq_bigO_one : (fun x : 𝕜 ↦ amp 1 x ^ 2) =O[l] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
    ((amp_bigO_one (ν := 1) (.inr rfl)).mul (amp_bigO_one (ν := 1) (.inr rfl))).congr
      (fun _ ↦ (pow_two _).symm) (fun _ ↦ one_mul _)

  have amp1_sq_sub_one :
      (fun x : 𝕜 ↦ amp 1 x ^ 2 - 1) =O[l] (fun x : 𝕜 ↦ x⁻¹) :=
    ((((amp_sub_one (ν := 1) (.inr rfl)).mul (amp_bigO_one (ν := 1) (.inr rfl))).congr_right
      (fun _ ↦ mul_one _)).add (amp_sub_one (ν := 1) (.inr rfl))).congr_left (fun _ ↦ by ring)

  have x_sq_mul_sq_difference_error :
      (fun x : 𝕜 ↦ x ^ 2 * (amp 0 x ^ 2 - amp 1 x ^ 2 - x⁻¹)) =O[l] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
    refine ((isBigO_refl (fun x : 𝕜 ↦ x ^ 2) l).mul amp0_sq_sub_amp1_sq).congr' .rfl ?_
    filter_upwards [hne] with x hx
    field_simp [hx]

  have normalizedDenominator_sub_id :
      (fun x : 𝕜 ↦ normalizedDenominator x - x) =O[l] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
    refine (x_sq_mul_sq_difference_error.sub amp1_sq_bigO_one).congr' ?_ .rfl
    filter_upwards [hne] with x hx
    simp only [normalizedDenominator, symbolDenominator]
    field_simp [hx]
    ring

  have normalizedDenominator_equivalent : normalizedDenominator ~[l] (fun x : 𝕜 ↦ x) :=
    normalizedDenominator_sub_id.trans_isLittleO one_littleO_id


  have hden_ne : ∀ᶠ x in l, normalizedDenominator x ≠ 0 := by
    obtain ⟨C, hC⟩ := normalizedDenominator_equivalent.isBigO_symm.isBigOWith
    filter_upwards [hC.bound, hne] with x hb hx
    intro hd
    simp [hd] at hb
    exact hx hb

  have normalizedDenominator_inv :
      (fun x : 𝕜 ↦ (normalizedDenominator x)⁻¹) =O[l] (fun x : 𝕜 ↦ x⁻¹) :=
    normalizedDenominator_equivalent.isBigO_symm.inv_rev
      (hne.mono fun _ hx h ↦ (hx h).elim)

  have omega_correction_numerator :
      (fun x : 𝕜 ↦ amp 1 x ^ 2 + x ^ 2 * (1 - amp 1 x ^ 2) + x * (normalizedDenominator x - x)) =O[l]
        (fun x : 𝕜 ↦ x) := by
    have hfirst := amp1_sq_bigO_one.trans one_littleO_id.isBigO
    have hsecond : (fun x : 𝕜 ↦ x ^ 2 * (1 - amp 1 x ^ 2)) =O[l] (fun x : 𝕜 ↦ x) := by
      have h := ((isBigO_refl (fun x : 𝕜 ↦ x ^ 2) l).mul amp1_sq_sub_one.neg_left).congr_left
        (fun x ↦ show x ^ 2 * -(amp 1 x ^ 2 - 1) = x ^ 2 * (1 - amp 1 x ^ 2) by ring)
      refine h.congr' .rfl ?_
      filter_upwards [hne] with x hx
      field_simp [hx]
    have hthird := ((isBigO_refl (fun x : 𝕜 ↦ x) l).mul normalizedDenominator_sub_id).congr_right
      (fun _ ↦ mul_one _)
    exact (hfirst.add hsecond).add hthird

  have cylinderOmega_plus_half_id :
      (fun x : 𝕜 ↦ symbolOmega x (amp 0 x) (amp 1 x) + x / 2) =O[l]
        (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
    refine ((omega_correction_numerator.mul normalizedDenominator_inv).const_mul_left (1 / 2)).congr' ?_ ?_
    · filter_upwards [hden_ne] with x hx
      change 1 / 2 * ((amp 1 x ^ 2 + x ^ 2 * (1 - amp 1 x ^ 2) + x * (normalizedDenominator x - x)) *
        (normalizedDenominator x)⁻¹) = (1 - x ^ 2) * amp 1 x ^ 2 / (2 * normalizedDenominator x) + x / 2
      field_simp [hx]
      ring
    · exact hne.mono fun _ hx ↦ mul_inv_cancel₀ hx

  have be_cancellation :
      (fun x : 𝕜 ↦ x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x) =O[l] (fun x : 𝕜 ↦ x⁻¹) := by
    have h : (fun x : 𝕜 ↦ x * (amp 0 x ^ 2 - amp 1 x ^ 2 - x⁻¹)) =O[l] (fun x : 𝕜 ↦ x⁻¹) := by
      refine ((isBigO_refl (fun x : 𝕜 ↦ x) l).mul amp0_sq_sub_amp1_sq).congr' .rfl ?_
      filter_upwards [hne] with x hx
      field_simp [hx]
    refine (h.sub amp_product_sub_one).congr' ?_ .rfl
    filter_upwards [hne] with x hx
    field_simp [hx]
    ring

  have cylinderBe_inv_id :
      (fun x : 𝕜 ↦ symbolBe x (amp 0 x) (amp 1 x)) =O[l] (fun x : 𝕜 ↦ x⁻¹) := by
    have hnum : (fun x : 𝕜 ↦ x * (x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x)) =O[l]
        (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
      refine ((isBigO_refl (fun x : 𝕜 ↦ x) l).mul be_cancellation).congr' .rfl ?_
      exact hne.mono (fun _ hx ↦ mul_inv_cancel₀ hx)
    refine (((hnum.mul normalizedDenominator_inv).const_mul_left (3 / 2)).congr_right
      (fun _ ↦ one_mul _)).congr' ?_ .rfl
    apply Eventually.of_forall
    intro x
    change 3 / 2 * (x * (x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x) *
      (normalizedDenominator x)⁻¹) = 3 * x * (x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x) /
        (2 * normalizedDenominator x)
    ring

  exact ⟨normalizedDenominator_sub_id, be_cancellation, hden_ne,
    cylinderOmega_plus_half_id, cylinderBe_inv_id⟩

/-- Frequencies approaching infinity while staying in the right sector of angle `π/4`. -/
def sectorAtInfinity : Filter ℂ :=
  comap (norm : ℂ → ℝ) atTop ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 4}

/-- The principal normalization in Lemma A.4. -/
def complexBesselPrefactor (z : ℂ) : ℂ :=
  Complex.exp z / ((2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))

/-- The modified Bessel function of order `ν` after dividing by the common prefactor. -/
def complexAmp (ν : ℕ) (z : ℂ) : ℂ := besselCosine ν z / complexBesselPrefactor z

theorem complexBesselPrefactor_ne_zero {z : ℂ} (hz : z ≠ 0) :
    complexBesselPrefactor z ≠ 0 := by
  have hbase : (2 * (Real.pi : ℂ) * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz
  unfold complexBesselPrefactor
  rw [Complex.cpow_def_of_ne_zero hbase]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem norm_tendsto_sectorAtInfinity : Tendsto (norm : ℂ → ℝ) sectorAtInfinity atTop :=
  tendsto_comap.mono_left inf_le_left

theorem ofReal_tendsto_sectorAtInfinity : Tendsto Complex.ofReal atTop sectorAtInfinity := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, ?_⟩
  · refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (max b 0)] with x hx
    rw [Function.comp_apply, Complex.norm_of_nonneg ((le_max_right b 0).trans hx)]
    exact (le_max_left b 0).trans hx
  · rw [tendsto_principal]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change |(x : ℂ).arg| ≤ Real.pi / 4
    rw [Complex.arg_ofReal_of_nonneg hx, abs_zero]
    positivity

theorem sectorAtInfinity_neBot : NeBot sectorAtInfinity :=
  ofReal_tendsto_sectorAtInfinity.neBot

theorem sectorAtInfinity_eventually_ne_zero : ∀ᶠ z in sectorAtInfinity, z ≠ 0 :=
  (norm_tendsto_sectorAtInfinity.eventually_gt_atTop 0).mono fun _ h ↦ norm_pos_iff.mp h

theorem sectorAtInfinity_inv_littleO_one :
    (fun z : ℂ ↦ z⁻¹) =o[sectorAtInfinity] (fun _ : ℂ ↦ (1 : ℂ)) := by
  apply (isLittleO_one_iff ℂ).mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using
    tendsto_inv_atTop_zero.comp norm_tendsto_sectorAtInfinity

theorem complexAmp_expansion {ν : ℕ} (hν : ν = 0 ∨ ν = 1) :
    (fun z : ℂ ↦ complexAmp ν z - (1 + (1 / 8 - (ν : ℂ) / 2) / z)) =O[sectorAtInfinity]
      (fun z : ℂ ↦ z⁻¹ ^ 2) := by
  obtain ⟨C, R, _, hR, hsector⟩ :=
    DropFormation.Manuscript.AppA.Lemma04.result (Real.pi / 4) (by positivity)
      (by linarith [Real.pi_pos])
  have harg : ∀ᶠ z : ℂ in sectorAtInfinity, |z.arg| ≤ Real.pi / 4 := by
    apply Filter.Eventually.filter_mono (f₂ := 𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 4}) inf_le_right
    simp
  apply IsBigO.of_bound C
  filter_upwards [norm_tendsto_sectorAtInfinity.eventually_ge_atTop R, harg] with z hz hargz
  obtain ⟨ε, hε, heq⟩ := hsector ν z hν hz (by linarith)
  have hc := complexBesselPrefactor_ne_zero (norm_pos_iff.mp (hR.trans_le hz))
  have hn : complexAmp ν z = 1 + (1 / 8 - (ν : ℂ) / 2) / z + ε := by
    apply (div_eq_iff hc).mpr
    simpa only [complexBesselPrefactor, mul_comm] using heq
  rw [hn, add_sub_cancel_left]
  simpa only [norm_pow, norm_inv, inv_pow, div_eq_mul_inv] using hε

/-- The Bessel denominator from the radial symbol, regarded as a function of complex frequency. -/
def complexDenominator (z : ℂ) : ℂ := symbolDenominator z (complexI0 z) (complexI1 z)

/-- The capillary part of the radial symbol at complex frequency. -/
def complexOmega (z : ℂ) : ℂ := symbolOmega z (complexI0 z) (complexI1 z)

/-- The strain part of the radial symbol at complex frequency. -/
def complexBe (z : ℂ) : ℂ := symbolBe z (complexI0 z) (complexI1 z)

private theorem complexI0_eq_scaled_amp {z : ℂ} (hz : z ≠ 0) :
    complexI0 z = complexBesselPrefactor z * complexAmp 0 z := by
  simp [complexAmp, besselCosine_zero_eq_series, div_eq_mul_inv, complexBesselPrefactor_ne_zero hz,
    mul_left_comm]

private theorem complexI1_eq_scaled_amp {z : ℂ} (hz : z ≠ 0) :
    complexI1 z = complexBesselPrefactor z * complexAmp 1 z := by
  simp [complexAmp, besselCosine_one_eq_series, div_eq_mul_inv, complexBesselPrefactor_ne_zero hz,
    mul_left_comm]

private theorem complexDenominator_scaled {z : ℂ} (hz : z ≠ 0) :
    complexDenominator z = complexBesselPrefactor z ^ 2 * symbolDenominator z (complexAmp 0 z) (complexAmp 1 z) := by
  unfold complexDenominator
  conv_lhs => rw [complexI0_eq_scaled_amp hz, complexI1_eq_scaled_amp hz]
  unfold symbolDenominator
  ring

private theorem sector_normalized_symbol_estimates :
    NormalizedSymbolEstimates sectorAtInfinity complexAmp :=
  normalized_symbol_estimates complexAmp
    (fun hν ↦ by simpa [coefficient, div_eq_mul_inv] using complexAmp_expansion hν)
    sectorAtInfinity_inv_littleO_one sectorAtInfinity_eventually_ne_zero

theorem complexDenominator_div_prefactor_sq_sub_id :
    (fun z : ℂ ↦ complexDenominator z / complexBesselPrefactor z ^ 2 - z) =O[sectorAtInfinity]
      (fun _ : ℂ ↦ (1 : ℂ)) := by
  refine sector_normalized_symbol_estimates.denominatorSubFrequency.congr' ?_ .rfl
  filter_upwards [sectorAtInfinity_eventually_ne_zero] with z hz
  rw [complexDenominator_scaled hz]
  field_simp [complexBesselPrefactor_ne_zero hz]

theorem complexBe_cancellation :
    (fun z : ℂ ↦ (z * (complexI0 z ^ 2 - complexI1 z ^ 2) - complexI0 z * complexI1 z) /
      complexBesselPrefactor z ^ 2) =O[sectorAtInfinity] (fun z : ℂ ↦ z⁻¹) := by
  refine sector_normalized_symbol_estimates.strainCancellation.congr' ?_ .rfl
  filter_upwards [sectorAtInfinity_eventually_ne_zero] with z hz
  rw [complexI0_eq_scaled_amp hz, complexI1_eq_scaled_amp hz]
  field_simp [complexBesselPrefactor_ne_zero hz]

theorem complexDenominator_eventually_ne_zero : ∀ᶠ z in sectorAtInfinity, complexDenominator z ≠ 0 := by
  filter_upwards [sectorAtInfinity_eventually_ne_zero, sector_normalized_symbol_estimates.denominatorNeZero] with z hz hd
  rw [complexDenominator_scaled hz]
  exact mul_ne_zero (pow_ne_zero _ (complexBesselPrefactor_ne_zero hz)) hd

theorem complexOmega_plus_half_id :
    (fun z : ℂ ↦ complexOmega z + z / 2) =O[sectorAtInfinity] (fun _ : ℂ ↦ (1 : ℂ)) := by
  refine sector_normalized_symbol_estimates.omegaCorrection.congr' ?_ .rfl
  filter_upwards [sectorAtInfinity_eventually_ne_zero, sector_normalized_symbol_estimates.denominatorNeZero] with z hz hd
  unfold complexOmega symbolOmega
  change _ + _ = (1 - z ^ 2) * complexI1 z ^ 2 / (2 * complexDenominator z) + _
  rw [complexDenominator_scaled hz, complexI1_eq_scaled_amp hz]
  field_simp [complexBesselPrefactor_ne_zero hz, hd]

theorem complexBe_inv_id : complexBe =O[sectorAtInfinity] (fun z : ℂ ↦ z⁻¹) := by
  refine sector_normalized_symbol_estimates.strain.congr' ?_ .rfl
  filter_upwards [sectorAtInfinity_eventually_ne_zero, sector_normalized_symbol_estimates.denominatorNeZero] with z hz hd
  unfold complexBe symbolBe
  change _ = _ / (2 * complexDenominator z)
  rw [complexDenominator_scaled hz, complexI0_eq_scaled_amp hz, complexI1_eq_scaled_amp hz]
  field_simp [complexBesselPrefactor_ne_zero hz, hd]

/-- The common positive-real prefactor \(e^x/\sqrt{2\pi x}\) in Lemma A.4. -/
def besselPrefactor (x : ℝ) : ℝ := Real.exp x / Real.sqrt (2 * Real.pi * x)

private abbrev realBessel (ν : ℕ) (x : ℝ) : ℝ :=
  if ν = 0 then besselI0 x else besselI1 x

/-- The real Bessel coefficient divided by its common leading prefactor. -/
def amp (ν : ℕ) (x : ℝ) : ℝ := realBessel ν x / besselPrefactor x

private theorem besselPrefactor_pos {x : ℝ} (hx : 0 < x) : 0 < besselPrefactor x := by
  unfold besselPrefactor
  positivity

private theorem besselCosine_ofReal {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (x : ℝ) :
    besselCosine ν (x : ℂ) = (realBessel ν x : ℂ) := by
  rcases hν with rfl | rfl
  · simp [realBessel, besselCosine_zero_eq_series]
  · simp [realBessel, besselCosine_one_eq_series]

private theorem principal_factor_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (2 * (Real.pi : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi * x) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

private theorem amp_expansion {ν : ℕ} (hν : ν = 0 ∨ ν = 1) :
    (fun x : ℝ ↦ amp ν x - (1 + coefficient ν * x⁻¹)) =O[atTop]
      (fun x : ℝ ↦ x⁻¹ ^ 2) := by
  obtain ⟨C, R, _, hR, hsec⟩ :=
    DropFormation.Manuscript.AppA.Lemma04.result (Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop R] with x hxR
  have hx := hR.trans_le hxR
  obtain ⟨ε, hε, heq⟩ := hsec ν (x : ℂ) hν
    (by rwa [Complex.norm_of_nonneg hx.le])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos])
  rw [principal_factor_ofReal hx.le, besselCosine_ofReal hν, ← Complex.ofReal_exp,
    ← Complex.ofReal_div] at heq
  have hamp : (amp ν x : ℂ) = 1 + (1 / 8 - (ν : ℂ) / 2) / (x : ℂ) + ε := by
    unfold amp
    rw [Complex.ofReal_div, div_eq_iff (Complex.ofReal_ne_zero.mpr (besselPrefactor_pos hx).ne'), mul_comm]
    exact heq
  have herr : ((amp ν x - (1 + coefficient ν * x⁻¹) : ℝ) : ℂ) = ε := by
    unfold coefficient
    push_cast
    rw [hamp]
    ring
  rw [← herr, Complex.norm_real, Complex.norm_of_nonneg hx.le] at hε
  rw [Real.norm_of_nonneg (sq_nonneg (x⁻¹))]
  simpa only [inv_pow, div_eq_mul_inv] using hε

/-- The denominator after removing the square of the common Bessel prefactor. -/
def normalizedDenominator (x : ℝ) : ℝ := cylinderDenominator x (amp 0 x) (amp 1 x)

private theorem besselI0_eq_prefactor_mul_amp {x : ℝ} (hx : 0 < x) :
    besselI0 x = besselPrefactor x * amp 0 x := by
  simp [amp, realBessel, div_eq_mul_inv, (besselPrefactor_pos hx).ne', mul_left_comm]

private theorem besselI1_eq_prefactor_mul_amp {x : ℝ} (hx : 0 < x) :
    besselI1 x = besselPrefactor x * amp 1 x := by
  simp [amp, realBessel, div_eq_mul_inv, (besselPrefactor_pos hx).ne', mul_left_comm]

theorem cylinderDenominator_eq_prefactor_sq_mul {x : ℝ} (hx : 0 < x) :
    cylinderDenominator x (besselI0 x) (besselI1 x) = besselPrefactor x ^ 2 * normalizedDenominator x := by
  rw [besselI0_eq_prefactor_mul_amp hx, besselI1_eq_prefactor_mul_amp hx]
  unfold normalizedDenominator cylinderDenominator
  ring

private theorem normalizedDenominator_pos {x : ℝ} (hx : 0 < x) : 0 < normalizedDenominator x := by
  have h := cylinderDenominator_pos hx
  rw [cylinderDenominator_eq_prefactor_sq_mul hx] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

private theorem inv_littleO_one : (fun x : ℝ ↦ x⁻¹) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isLittleO_one_iff ℝ).2 tendsto_inv_atTop_zero

private theorem one_littleO_id : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun x : ℝ ↦ x) := by
  have hne : ∀ᶠ x : ℝ in atTop, x⁻¹ = 0 → (1 : ℝ) = 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx h ↦ (inv_ne_zero hx.ne' h).elim
  simpa only [inv_one, inv_inv] using inv_littleO_one.inv_rev hne

private theorem real_normalized_symbol_estimates :
    NormalizedSymbolEstimates atTop amp :=
  normalized_symbol_estimates amp amp_expansion inv_littleO_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')

theorem normalizedDenominator_sub_id :
    (fun x : ℝ ↦ normalizedDenominator x - x) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  real_normalized_symbol_estimates.denominatorSubFrequency

theorem normalizedDenominator_equivalent : normalizedDenominator ~[atTop] (fun x : ℝ ↦ x) :=
  normalizedDenominator_sub_id.trans_isLittleO one_littleO_id

theorem cylinderDenominator_equivalent :
    (fun x : ℝ ↦ cylinderDenominator x (besselI0 x) (besselI1 x)) ~[atTop]
      (fun x : ℝ ↦ x * besselPrefactor x ^ 2) := by
  have h := (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ besselPrefactor x ^ 2)
    (l := atTop)).mul normalizedDenominator_equivalent
  refine (h.congr_right (Eventually.of_forall fun x ↦ mul_comm _ x)).congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (cylinderDenominator_eq_prefactor_sq_mul hx).symm

private theorem cylinderOmega_eq_normalized {x : ℝ} (hx : 0 < x) :
    cylinderOmega x (besselI0 x) (besselI1 x) = cylinderOmega x (amp 0 x) (amp 1 x) := by
  unfold cylinderOmega
  rw [cylinderDenominator_eq_prefactor_sq_mul hx, besselI1_eq_prefactor_mul_amp hx]
  change (1 - x ^ 2) * (besselPrefactor x * amp 1 x) ^ 2 /
    (2 * (besselPrefactor x ^ 2 * normalizedDenominator x)) =
      (1 - x ^ 2) * amp 1 x ^ 2 / (2 * normalizedDenominator x)
  field_simp [(besselPrefactor_pos hx).ne', (normalizedDenominator_pos hx).ne']

private theorem cylinderBe_eq_normalized {x : ℝ} (hx : 0 < x) :
    cylinderBe x (besselI0 x) (besselI1 x) = cylinderBe x (amp 0 x) (amp 1 x) := by
  unfold cylinderBe
  rw [cylinderDenominator_eq_prefactor_sq_mul hx, besselI0_eq_prefactor_mul_amp hx,
    besselI1_eq_prefactor_mul_amp hx]
  change 3 * x * (x * ((besselPrefactor x * amp 0 x) ^ 2 - (besselPrefactor x * amp 1 x) ^ 2)
    - (besselPrefactor x * amp 0 x) * (besselPrefactor x * amp 1 x)) /
    (2 * (besselPrefactor x ^ 2 * normalizedDenominator x)) =
      3 * x * (x * (amp 0 x ^ 2 - amp 1 x ^ 2) - amp 0 x * amp 1 x) /
        (2 * normalizedDenominator x)
  field_simp [(besselPrefactor_pos hx).ne', (normalizedDenominator_pos hx).ne']

theorem cylinderOmega_plus_half_id :
    (fun x : ℝ ↦ cylinderOmega x (besselI0 x) (besselI1 x) + x / 2) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine real_normalized_symbol_estimates.omegaCorrection.congr' ?_ .rfl
  exact (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
    congrArg (fun y : ℝ ↦ y + x / 2) (cylinderOmega_eq_normalized hx).symm

theorem cylinderBe_inv_id :
    (fun x : ℝ ↦ cylinderBe x (besselI0 x) (besselI1 x)) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  refine real_normalized_symbol_estimates.strain.congr' ?_ .rfl
  exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
    (cylinderBe_eq_normalized hx).symm

end

end DropFormation.Manuscript.AppC.Lemma04LargeFrequency
