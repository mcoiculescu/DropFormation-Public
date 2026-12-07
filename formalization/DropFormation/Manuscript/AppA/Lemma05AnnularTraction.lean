import DropFormation.Manuscript.AppA.Lemma05FlatModes
import DropFormation.Manuscript.AppA.Lemma05AnnularProfiles
import DropFormation.Manuscript.AppA.Lemma05AnnularFourierConvention

/-!
# The annular traction kernel bound in Lemma A.5

The Cartesian and polar formulas give the same flat traction modes. Their
dilations have degree one below total derivative order for velocity and
degree equal to total derivative order for pressure.
-/

open MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform

namespace DropFormation.Manuscript.AppA.Lemma05AnnularTraction

noncomputable section

open Lemma05FlatModes Lemma05AnnularKernel Lemma05AnnularProfiles Lemma05AnnularFourierConvention

/-- Scaling the tangential frequency preserves its unit direction. -/
def scaleFrequency (a : ℝ) (ha : 0 < a) (k : Frequency) : Frequency :=
  ⟨a * k.rate, k.direction, mul_pos ha k.rate_pos, k.direction_unit⟩

theorem scaleFrequency_component (a : ℝ) (ha : 0 < a) (k : Frequency) (i : Fin 2) :
    (scaleFrequency a ha k).component i = a * k.component i := by
  simp only [scaleFrequency, Frequency.component, mul_assoc]

theorem iteratedDeriv_decayingMode_velocity_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (A B : ℂ) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (decayingMode (a * t) (A / (a : ℂ)) B) y =
      ((a : ℂ) ^ j / (a : ℂ)) * iteratedDeriv j (decayingMode t A B) (a * y) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hExponent : -(a * t) * y = -t * (a * y) := by ring
  rw [iteratedDeriv_decayingMode (mul_pos ha ht), iteratedDeriv_decayingMode ht]
  simp only [decayingMode, hExponent, Complex.ofReal_mul]
  rw [show -((a : ℂ) * (t : ℂ)) = (a : ℂ) * -(t : ℂ) by ring, mul_pow]
  field_simp [ha', ht']

theorem tangentialVelocity_scale {a : ℝ} (ha : 0 < a) (η : ℝ) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (tangentialVelocity η (scaleFrequency a ha k) G g i) y =
      ((a : ℂ) ^ j / (a : ℂ)) * iteratedDeriv j (tangentialVelocity η k G g i) (a * y) := by
  have hA : tangentialA η (scaleFrequency a ha k) G i = tangentialA η k G i / (a : ℂ) := by
    simp only [tangentialA, directionDot, scaleFrequency, Complex.ofReal_mul]
    rw [div_div]
    congr 1
    ring
  unfold tangentialVelocity
  rw [hA]
  exact iteratedDeriv_decayingMode_velocity_scale ha k.rate_pos _ _ j y

theorem normalVelocity_scale {a : ℝ} (ha : 0 < a) (η : ℝ) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (normalVelocity η (scaleFrequency a ha k) G g) y =
      ((a : ℂ) ^ j / (a : ℂ)) * iteratedDeriv j (normalVelocity η k G g) (a * y) := by
  have hA : normalA η (scaleFrequency a ha k) g = normalA η k g / (a : ℂ) := by
    simp only [normalA, scaleFrequency, Complex.ofReal_mul, div_div]
    congr 1
    ring
  unfold normalVelocity
  rw [hA]
  exact iteratedDeriv_decayingMode_velocity_scale ha k.rate_pos _ _ j y

theorem pressure_scale {a : ℝ} (ha : 0 < a) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (pressure (scaleFrequency a ha k) G g) y =
      (a : ℂ) ^ j * iteratedDeriv j (pressure k G g) (a * y) := by
  have hExponent : -(a * k.rate) * y = -k.rate * (a * y) := by ring
  unfold pressure
  change iteratedDeriv j (decayingMode (a * k.rate) (pressureAmplitude k G g) 0) y = _
  rw [iteratedDeriv_decayingMode (mul_pos ha k.rate_pos), iteratedDeriv_decayingMode k.rate_pos]
  simp only [decayingMode, hExponent, Complex.ofReal_mul, mul_zero, sub_zero, add_zero]
  rw [show -((a : ℂ) * (k.rate : ℂ)) = (a : ℂ) * -(k.rate : ℂ) by ring, mul_pow]
  ring

/-- The tangential derivatives multiply each Fourier mode by its corresponding powers. -/
def tangentialDerivativeFactor (k : Frequency) (l : Fin 2 → ℕ) : ℂ :=
  ∏ i, (Complex.I * (k.component i : ℂ)) ^ l i

theorem tangentialDerivativeFactor_scale {a : ℝ} (ha : 0 < a) (k : Frequency)
    (l : Fin 2 → ℕ) :
    tangentialDerivativeFactor (scaleFrequency a ha k) l =
      (a : ℂ) ^ (∑ i, l i) * tangentialDerivativeFactor k l := by
  have hFactor (i : Fin 2) :
      (Complex.I * ((scaleFrequency a ha k).component i : ℂ)) ^ l i =
        (a : ℂ) ^ l i * (Complex.I * (k.component i : ℂ)) ^ l i := by
    rw [scaleFrequency_component, Complex.ofReal_mul,
      show Complex.I * ((a : ℂ) * (k.component i : ℂ)) =
        (a : ℂ) * (Complex.I * (k.component i : ℂ)) by ring, mul_pow]
  simp_rw [tangentialDerivativeFactor, hFactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The exact total-order homogeneity of the tangential velocity mode. -/
theorem mixed_tangentialVelocity_scale {a : ℝ} (ha : 0 < a) (η : ℝ) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    tangentialDerivativeFactor (scaleFrequency a ha k) l *
        iteratedDeriv j (tangentialVelocity η (scaleFrequency a ha k) G g i) y =
      (a ^ (((j + ∑ i, l i : ℕ) : ℤ) - 1) : ℝ) •
        (tangentialDerivativeFactor k l * iteratedDeriv j (tangentialVelocity η k G g i) (a * y)) := by
  rw [tangentialDerivativeFactor_scale ha, tangentialVelocity_scale ha,
    zpow_natCast_sub_one₀ ha.ne', Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_pow, pow_add]
  simp only [div_eq_mul_inv]
  ring

/-- The exact total-order homogeneity of the normal velocity mode. -/
theorem mixed_normalVelocity_scale {a : ℝ} (ha : 0 < a) (η : ℝ) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    tangentialDerivativeFactor (scaleFrequency a ha k) l *
        iteratedDeriv j (normalVelocity η (scaleFrequency a ha k) G g) y =
      (a ^ (((j + ∑ i, l i : ℕ) : ℤ) - 1) : ℝ) •
        (tangentialDerivativeFactor k l * iteratedDeriv j (normalVelocity η k G g) (a * y)) := by
  rw [tangentialDerivativeFactor_scale ha, normalVelocity_scale ha,
    zpow_natCast_sub_one₀ ha.ne', Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_pow, pow_add]
  simp only [div_eq_mul_inv]
  ring

/-- The exact total-order homogeneity of the pressure mode. -/
theorem mixed_pressure_scale {a : ℝ} (ha : 0 < a) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    tangentialDerivativeFactor (scaleFrequency a ha k) l *
        iteratedDeriv j (pressure (scaleFrequency a ha k) G g) y =
      (a ^ (j + ∑ i, l i : ℕ) : ℝ) •
        (tangentialDerivativeFactor k l * iteratedDeriv j (pressure k G g) (a * y)) := by
  rw [tangentialDerivativeFactor_scale ha, pressure_scale ha, Complex.real_smul,
    Complex.ofReal_pow, pow_add]
  ring

/-- The audited Fourier modes take the ordinary Cartesian tangential frequency. -/
def ofCartesian (ξ : Plane) (hξ : ξ ≠ 0) : Frequency :=
  ⟨‖ξ‖, fun i => ξ i / ‖ξ‖, norm_pos_iff.mpr hξ, by
    have hRate : ‖ξ‖ ≠ 0 := (norm_pos_iff.mpr hξ).ne'
    simp_rw [div_pow, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_inv_cancel₀ (pow_ne_zero _ hRate)]⟩

theorem ofCartesian_component (ξ : Plane) (hξ : ξ ≠ 0) (i : Fin 2) :
    (ofCartesian ξ hξ).component i = ξ i := by
  show ‖ξ‖ * (ξ i / ‖ξ‖) = ξ i
  rw [mul_div_assoc', mul_comm ‖ξ‖, mul_div_cancel_right₀ _ (norm_pos_iff.mpr hξ).ne']

theorem ofCartesian_smul {a : ℝ} (ha : 0 < a) {ξ : Plane} (hξ : ξ ≠ 0) :
    ofCartesian (a • ξ) (smul_ne_zero ha.ne' hξ) = scaleFrequency a ha (ofCartesian ξ hξ) := by
  have hRate : ‖a • ξ‖ = a * ‖ξ‖ := norm_smul_of_nonneg ha.le _
  have hDirection : (fun i : Fin 2 => (a • ξ) i / ‖a • ξ‖) = fun i => ξ i / ‖ξ‖ := by
    funext i
    rw [PiLp.smul_apply, smul_eq_mul, hRate, mul_div_mul_left _ _ ha.ne']
  unfold ofCartesian scaleFrequency
  congr 1

def cartesianDirection (i : Fin 2) (ξ : Plane) : ℂ :=
  ((ξ i / ‖ξ‖ : ℝ) : ℂ)

def cartesianDirectionDot (G : Fin 2 → ℂ) (ξ : Plane) : ℂ :=
  ∑ i, cartesianDirection i ξ * G i

def cartesianTangentialA (η : ℝ) (G : Fin 2 → ℂ) (i : Fin 2) (ξ : Plane) : ℂ :=
  (G i - cartesianDirection i ξ * cartesianDirectionDot G ξ / 2) /
    ((η : ℂ) * (‖ξ‖ : ℂ))

def cartesianNormalA (η : ℝ) (g : ℂ) (ξ : Plane) : ℂ :=
  g / (2 * (η : ℂ) * (‖ξ‖ : ℂ))

def cartesianPressureAmplitude (G : Fin 2 → ℂ) (g : ℂ) (ξ : Plane) : ℂ :=
  g - Complex.I * cartesianDirectionDot G ξ

def cartesianTangentialB (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2)
    (ξ : Plane) : ℂ :=
  -(Complex.I * cartesianDirection i ξ) * cartesianPressureAmplitude G g ξ / (2 * (η : ℂ))

def cartesianNormalB (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ) (ξ : Plane) : ℂ :=
  cartesianPressureAmplitude G g ξ / (2 * (η : ℂ))

def cartesianDerivativeFactor (l : Fin 2 → ℕ) (ξ : Plane) : ℂ :=
  ∏ i, (Complex.I * (ξ i : ℂ)) ^ l i

theorem cartesianTangentialA_eq (η : ℝ) (G : Fin 2 → ℂ) (i : Fin 2) (ξ : Plane)
    (hξ : ξ ≠ 0) :
    cartesianTangentialA η G i ξ = tangentialA η (ofCartesian ξ hξ) G i := rfl

theorem cartesianNormalA_eq (η : ℝ) (g : ℂ) (ξ : Plane) (hξ : ξ ≠ 0) :
    cartesianNormalA η g ξ = normalA η (ofCartesian ξ hξ) g := rfl

theorem cartesianPressureAmplitude_eq (G : Fin 2 → ℂ) (g : ℂ) (ξ : Plane)
    (hξ : ξ ≠ 0) :
    cartesianPressureAmplitude G g ξ = pressureAmplitude (ofCartesian ξ hξ) G g := rfl

theorem cartesianTangentialB_eq (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2)
    (ξ : Plane) (hξ : ξ ≠ 0) :
    cartesianTangentialB η G g i ξ =
      tangentialB η (ofCartesian ξ hξ) (pressureAmplitude (ofCartesian ξ hξ) G g) i := rfl

theorem cartesianNormalB_eq (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ) (ξ : Plane)
    (hξ : ξ ≠ 0) :
    cartesianNormalB η G g ξ = normalB η (pressureAmplitude (ofCartesian ξ hξ) G g) := rfl

theorem cartesianDerivativeFactor_eq (l : Fin 2 → ℕ) (ξ : Plane) (hξ : ξ ≠ 0) :
    cartesianDerivativeFactor l ξ = tangentialDerivativeFactor (ofCartesian ξ hξ) l := by
  simp only [cartesianDerivativeFactor, tangentialDerivativeFactor, ofCartesian_component]

private theorem contDiffAt_cartesianCoordinate (i : Fin 2) (ξ : Plane) :
    ContDiffAt ℝ ∞ (fun z : Plane => z i) ξ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

private theorem contDiffAt_cartesianDirection (i : Fin 2) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianDirection i) ξ := by
  have hratio : ContDiffAt ℝ ∞ (fun z : Plane => z i / ‖z‖) ξ :=
    (contDiffAt_cartesianCoordinate i ξ).div (contDiffAt_norm ℝ hξ)
      (norm_pos_iff.mpr hξ).ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hratio

private theorem contDiffAt_cartesianDirectionDot (G : Fin 2 → ℂ) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianDirectionDot G) ξ := by
  unfold cartesianDirectionDot
  exact ContDiffAt.sum fun i _ => (contDiffAt_cartesianDirection i hξ).mul contDiffAt_const

theorem contDiffAt_cartesianTangentialA {η : ℝ} (hη : 0 < η) (G : Fin 2 → ℂ)
    (i : Fin 2) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianTangentialA η G i) ξ := by
  have hNum : ContDiffAt ℝ ∞
      (fun z : Plane => G i - cartesianDirection i z * cartesianDirectionDot G z / 2) ξ :=
    contDiffAt_const.sub (((contDiffAt_cartesianDirection i hξ).mul
      (contDiffAt_cartesianDirectionDot G hξ)).div_const 2)
  have hDen : ContDiffAt ℝ ∞ (fun z : Plane => η * ‖z‖) ξ :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hξ)
  have hReal : ContDiffAt ℝ ∞ (fun z : Plane => (η * ‖z‖)⁻¹) ξ := by
    change ContDiffAt ℝ ∞ ((fun z : Plane => η * ‖z‖)⁻¹) ξ
    exact hDen.inv (mul_ne_zero hη.ne' (norm_pos_iff.mpr hξ).ne')
  have hInv : ContDiffAt ℝ ∞ (fun z : Plane => (((η * ‖z‖)⁻¹ : ℝ) : ℂ)) ξ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hReal
  unfold cartesianTangentialA
  simpa only [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_mul] using hNum.mul hInv

theorem contDiffAt_cartesianNormalA {η : ℝ} (hη : 0 < η) (g : ℂ)
    {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianNormalA η g) ξ := by
  have hDen : ContDiffAt ℝ ∞ (fun z : Plane => 2 * η * ‖z‖) ξ :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hξ)
  have hReal : ContDiffAt ℝ ∞ (fun z : Plane => (2 * η * ‖z‖)⁻¹) ξ := by
    change ContDiffAt ℝ ∞ ((fun z : Plane => 2 * η * ‖z‖)⁻¹) ξ
    exact hDen.inv (mul_ne_zero (mul_ne_zero two_ne_zero hη.ne') (norm_pos_iff.mpr hξ).ne')
  have hInv : ContDiffAt ℝ ∞ (fun z : Plane => (((2 * η * ‖z‖)⁻¹ : ℝ) : ℂ)) ξ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hReal
  unfold cartesianNormalA
  simpa only [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (contDiffAt_const (c := g)).mul hInv

theorem contDiffAt_cartesianPressureAmplitude (G : Fin 2 → ℂ) (g : ℂ)
    {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianPressureAmplitude G g) ξ :=
  contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_cartesianDirectionDot G hξ))

theorem contDiffAt_cartesianTangentialB (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ)
    (i : Fin 2) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianTangentialB η G g i) ξ :=
  (((contDiffAt_const.mul (contDiffAt_cartesianDirection i hξ)).neg).mul
    (contDiffAt_cartesianPressureAmplitude G g hξ)).div_const (2 * (η : ℂ))

theorem contDiffAt_cartesianNormalB (η : ℝ) (G : Fin 2 → ℂ) (g : ℂ)
    {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (cartesianNormalB η G g) ξ :=
  (contDiffAt_cartesianPressureAmplitude G g hξ).div_const (2 * (η : ℂ))

theorem contDiff_cartesianDerivativeFactor (l : Fin 2 → ℕ) :
    ContDiff ℝ ∞ (cartesianDerivativeFactor l) := by
  unfold cartesianDerivativeFactor
  refine contDiff_prod fun i _ => (contDiff_const.mul ?_).pow (l i)
  exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The fixed profile part of the annular velocity symbol, for any component. -/
def velocityConstantProfile (θ A B F : Plane → ℂ) (j : ℕ) (ξ : Plane) : ℂ :=
  θ ξ * (F ξ * (-(‖ξ‖ : ℂ)) ^ j * (A ξ - (j : ℂ) / (‖ξ‖ : ℂ) * B ξ))

/-- The coefficient of normalized height in the annular velocity symbol. -/
def velocityLinearProfile (θ B F : Plane → ℂ) (j : ℕ) (ξ : Plane) : ℂ :=
  θ ξ * (F ξ * (-(‖ξ‖ : ℂ)) ^ j * B ξ)

theorem dampedProfile_eq_velocity_mode (θ A B F : Plane → ℂ) (j : ℕ) (Y : ℝ)
    (ξ : Plane) (hξ : ξ ≠ 0) :
    dampedProfile (velocityConstantProfile θ A B F j) (velocityLinearProfile θ B F j) Y ξ =
      θ ξ * F ξ * iteratedDeriv j (decayingMode ‖ξ‖ (A ξ) (B ξ)) Y := by
  rw [iteratedDeriv_decayingMode (norm_pos_iff.mpr hξ)]
  simp only [dampedProfile, velocityConstantProfile, velocityLinearProfile, decayingMode, Complex.real_smul]
  rw [show -Y * ‖ξ‖ = -‖ξ‖ * Y by ring]
  ring

private theorem contDiff_cutoff_mul {θ H : Plane → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : (0 : Plane) ∉ tsupport θ)
    (hH : ∀ ξ : Plane, ξ ≠ 0 → ContDiffAt ℝ ∞ H ξ) :
    ContDiff ℝ ∞ (fun ξ : Plane => θ ξ * H ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ)))
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hθ₀] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · exact hθ.contDiffAt.mul (hH ξ hξ)

private theorem contDiffAt_complex_rate {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Plane => (‖z‖ : ℂ)) ξ :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiffAt_norm ℝ hξ)

private theorem contDiffAt_normal_order_ratio (j : ℕ) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Plane => (j : ℂ) / (‖z‖ : ℂ)) ξ := by
  have h : ContDiffAt ℝ ∞ (fun z : Plane => (j : ℝ) / ‖z‖) ξ := by
    change ContDiffAt ℝ ∞ ((fun _ : Plane => (j : ℝ)) / norm) ξ
    exact contDiffAt_const.div (contDiffAt_norm ℝ hξ) (norm_pos_iff.mpr hξ).ne'
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_div,
    Complex.ofReal_natCast] using Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h

/-- The fixed cutoff velocity profiles inherit both compact support and smoothness. -/
theorem velocity_profiles_smooth {θ A B F : Plane → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : (0 : Plane) ∉ tsupport θ)
    (hA : ∀ ξ : Plane, ξ ≠ 0 → ContDiffAt ℝ ∞ A ξ)
    (hB : ∀ ξ : Plane, ξ ≠ 0 → ContDiffAt ℝ ∞ B ξ)
    (hF : ∀ ξ : Plane, ξ ≠ 0 → ContDiffAt ℝ ∞ F ξ) (j : ℕ) :
    ContDiff ℝ ∞ (velocityConstantProfile θ A B F j) ∧
    ContDiff ℝ ∞ (velocityLinearProfile θ B F j) := by
  constructor
  · unfold velocityConstantProfile
    apply contDiff_cutoff_mul hθ hθ₀
    intro ξ hξ
    have hBase := (hF ξ hξ).mul ((contDiffAt_complex_rate hξ).neg.pow j)
    have hAffine := (hA ξ hξ).sub ((contDiffAt_normal_order_ratio j hξ).mul (hB ξ hξ))
    exact hBase.mul hAffine
  · unfold velocityLinearProfile
    apply contDiff_cutoff_mul hθ hθ₀
    intro ξ hξ
    exact ((hF ξ hξ).mul ((contDiffAt_complex_rate hξ).neg.pow j)).mul (hB ξ hξ)

/-- An output component of the flat traction correction. -/
inductive TractionComponent
  | tangential (i : Fin 2)
  | normal
  | pressure

/-- The corresponding velocity or pressure mode of the audited flat correction. -/
def TractionComponent.mode (component : TractionComponent) (η : ℝ) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) : ℝ → ℂ :=
  match component with
  | .tangential i => tangentialVelocity η k G g i
  | .normal => normalVelocity η k G g
  | .pressure => Lemma05FlatModes.pressure k G g

/-- The Fourier homogeneity after the indicated total number of derivatives. -/
def TractionComponent.degree (component : TractionComponent) (j : ℕ) (l : Fin 2 → ℕ) : ℤ :=
  match component with
  | .tangential _ | .normal => ((j + ∑ i, l i : ℕ) : ℤ) - 1
  | .pressure => ((j + ∑ i, l i : ℕ) : ℤ)

private def TractionComponent.cartesianA (component : TractionComponent) (η : ℝ)
    (G : Fin 2 → ℂ) (g : ℂ) : Plane → ℂ :=
  match component with
  | .tangential i => cartesianTangentialA η G i
  | .normal => cartesianNormalA η g
  | .pressure => cartesianPressureAmplitude G g

private def TractionComponent.cartesianB (component : TractionComponent) (η : ℝ)
    (G : Fin 2 → ℂ) (g : ℂ) : Plane → ℂ :=
  match component with
  | .tangential i => cartesianTangentialB η G g i
  | .normal => cartesianNormalB η G g
  | .pressure => 0

private theorem component_amplitude_smooth (component : TractionComponent) {η : ℝ}
    (hη : 0 < η) (G : Fin 2 → ℂ) (g : ℂ) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (component.cartesianA η G g) ξ ∧
      ContDiffAt ℝ ∞ (component.cartesianB η G g) ξ := by
  cases component with
  | tangential i => exact
      ⟨contDiffAt_cartesianTangentialA hη G i hξ, contDiffAt_cartesianTangentialB η G g i hξ⟩
  | normal => exact ⟨contDiffAt_cartesianNormalA hη g hξ, contDiffAt_cartesianNormalB η G g hξ⟩
  | pressure => exact ⟨contDiffAt_cartesianPressureAmplitude G g hξ, contDiffAt_const⟩

private theorem component_mode_from_cartesian (component : TractionComponent) (η : ℝ)
    (G : Fin 2 → ℂ) (g : ℂ) {ξ : Plane} (hξ : ξ ≠ 0) :
    decayingMode ‖ξ‖ (component.cartesianA η G g ξ) (component.cartesianB η G g ξ) =
      component.mode η (ofCartesian ξ hξ) G g := by
  cases component <;> rfl

private theorem component_mode_scale (component : TractionComponent) {a : ℝ} (ha : 0 < a)
    (η : ℝ) (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    tangentialDerivativeFactor (scaleFrequency a ha k) l *
        iteratedDeriv j (component.mode η (scaleFrequency a ha k) G g) y =
      a ^ component.degree j l •
        (tangentialDerivativeFactor k l * iteratedDeriv j (component.mode η k G g) (a * y)) := by
  cases component with
  | tangential i => exact mixed_tangentialVelocity_scale ha η k G g i j l y
  | normal => exact mixed_normalVelocity_scale ha η k G g j l y
  | pressure => simpa only [TractionComponent.degree, TractionComponent.mode, zpow_natCast] using
      mixed_pressure_scale ha k G g j l y

/-- The cutoff Fourier symbol for an actual mixed derivative of a flat traction component. -/
def cutoffDerivativeSymbol (component : TractionComponent) (θ : Plane → ℂ) (a η : ℝ)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) (ξ : Plane) : ℂ :=
  if hξ : ξ ≠ 0 then
    θ (a⁻¹ • ξ) * (tangentialDerivativeFactor (ofCartesian ξ hξ) l *
      iteratedDeriv j (component.mode η (ofCartesian ξ hξ) G g) y)
  else 0

/-- The exact two-dimensional annular kernel estimate for the flat traction correction.
The degree is total derivative order minus one for velocity and total derivative order
for pressure. The Fourier phase is the angular-frequency phase of the traction modes. -/
theorem integral_norm_annular_traction_le (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
      (∫ x : Plane,
        ‖angularInverse (cutoffDerivativeSymbol component θ ((2 : ℝ) ^ n) η G g j l y) x‖) ≤
      C * (2 : ℝ) ^ (component.degree j l * n) * Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) := by
  let A := component.cartesianA η G g
  let B := component.cartesianB η G g
  let F := cartesianDerivativeFactor l
  let P := velocityConstantProfile θ A B F j
  let Q := velocityLinearProfile θ B F j
  have hθ₀ : (0 : Plane) ∉ tsupport θ := fun h =>
    (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hθK h))
  have hZero : θ 0 = 0 := image_eq_zero_of_notMem_tsupport hθ₀
  have hP : tsupport P ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j *
      (A z - (j : ℂ) / (‖z‖ : ℂ) * B z))).trans hθK
  have hQ : tsupport Q ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j * B z)).trans hθK
  obtain ⟨hPs, hQs⟩ := velocity_profiles_smooth hθ hθ₀
    (fun _ hz => (component_amplitude_smooth component hη G g hz).1)
    (fun _ hz => (component_amplitude_smooth component hη G g hz).2)
    (fun _ _ => (contDiff_cartesianDerivativeFactor l).contDiffAt) j
  obtain ⟨C, hC, hMass⟩ := integral_norm_dyadic_le (P := P) (Q := Q)
    hK hP hQ hPs hQs hr hMin
  refine ⟨C, hC, ?_⟩
  intro n y hy
  let a : ℝ := (2 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num : 0 < (2 : ℝ)) _
  have hPower : a ^ component.degree j l = (2 : ℝ) ^ (component.degree j l * n) :=
    (zpow_mul' (2 : ℝ) (component.degree j l) n).symm
  have hSymbol : cutoffDerivativeSymbol component θ a η G g j l y =
      fun ξ : Plane => a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ) := by
    funext ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [cutoffDerivativeSymbol, dampedProfile, P, Q, velocityConstantProfile, velocityLinearProfile, hZero]
    · have hζ : a⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hξ
      have hPolar : ofCartesian ξ hξ = scaleFrequency a ha (ofCartesian (a⁻¹ • ξ) hζ) := by
        simpa only [smul_inv_smul₀ ha.ne'] using ofCartesian_smul ha hζ
      rw [cutoffDerivativeSymbol, dite_eq_left hξ, hPolar, component_mode_scale component ha]
      change _ = a ^ component.degree j l •
        dampedProfile (velocityConstantProfile θ A B F j) (velocityLinearProfile θ B F j)
          (a * y) (a⁻¹ • ξ)
      rw [dampedProfile_eq_velocity_mode θ A B F j _ _ hζ]
      dsimp [A, B, F]
      rw [cartesianDerivativeFactor_eq l _ hζ, component_mode_from_cartesian component η G g hζ]
      ring
  change (∫ x : Plane, ‖angularInverse (cutoffDerivativeSymbol component θ a η G g j l y) x‖)
    ≤ _
  rw [hSymbol, integral_norm_angularInverse, hPower]
  exact hMass n y hy (component.degree j l)

/-- The Fourier multiplier matrix is obtained by prescribing a unit traction in
one of the three Cartesian directions. -/
def tractionMatrixEntry (output : TractionComponent) (input : Fin 3) (θ : Plane → ℂ)
    (a η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) : Plane → ℂ :=
  cutoffDerivativeSymbol output θ a η (fun i => if i.val = input.val then 1 else 0)
    (if input.val = 2 then 1 else 0) j l y

/-- Smooth compactly supported `Symbol` realization of `cutoffDerivativeSymbol` when `θ` has
compact support away from `0` in `K`. -/
def cutoffDerivativeSymbolSchwartz (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) : Symbol :=
  let A := component.cartesianA η G g
  let B := component.cartesianB η G g
  let F := cartesianDerivativeFactor l
  let P := velocityConstantProfile θ A B F j
  let Q := velocityLinearProfile θ B F j
  have hθ₀ : (0 : Plane) ∉ tsupport θ := fun h =>
    (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hθK h))
  have hZero : θ 0 = 0 := image_eq_zero_of_notMem_tsupport hθ₀
  have hP : tsupport P ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j *
      (A z - (j : ℂ) / (‖z‖ : ℂ) * B z))).trans hθK
  have hQ : tsupport Q ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j * B z)).trans hθK
  have hK₀ : (0 : Plane) ∉ K := fun h => (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 h)
  let hPQs := velocity_profiles_smooth hθ hθ₀
    (fun _ hz => (component_amplitude_smooth component hη G g hz).1)
    (fun _ hz => (component_amplitude_smooth component hη G g hz).2)
    (fun _ _ => (contDiff_cartesianDerivativeFactor l).contDiffAt) j
  let hSymbol : cutoffDerivativeSymbol component θ a η G g j l y =
      fun ξ : Plane => a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ) := by
    funext ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [cutoffDerivativeSymbol, dampedProfile, P, Q, velocityConstantProfile,
        velocityLinearProfile, hZero]
    · have hζ : a⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hξ
      have hPolar : ofCartesian ξ hξ = scaleFrequency a ha (ofCartesian (a⁻¹ • ξ) hζ) := by
        simpa only [smul_inv_smul₀ ha.ne'] using ofCartesian_smul ha hζ
      rw [cutoffDerivativeSymbol, dite_eq_left hξ, hPolar, component_mode_scale component ha]
      change _ = a ^ component.degree j l •
        dampedProfile (velocityConstantProfile θ A B F j) (velocityLinearProfile θ B F j)
          (a * y) (a⁻¹ • ξ)
      rw [dampedProfile_eq_velocity_mode θ A B F j _ _ hζ]
      dsimp [A, B, F]
      rw [cartesianDerivativeFactor_eq l _ hζ, component_mode_from_cartesian component η G g hζ]
      ring
  let hSmooth : ContDiff ℝ ∞ (cutoffDerivativeSymbol component θ a η G g j l y) := by
    rw [hSymbol]
    exact ((dampedProfile_smooth hK.isClosed hK₀ hP hQ hPQs.1 hPQs.2 (a * y)).comp
      (contDiff_id.const_smul a⁻¹)).const_smul _
  let hSupp : tsupport (cutoffDerivativeSymbol component θ a η G g j l y) ⊆
      (fun ξ : Plane => a • ξ) '' K := by
    rw [hSymbol]
    refine closure_minimal (fun ξ hξ => ?_)
      ((hK.image (continuous_id.const_smul a)).isClosed)
    have hIn : a⁻¹ • ξ ∈ tsupport (dampedProfile P Q (a * y)) := by
      refine subset_closure fun h0 => hξ ?_
      change a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ) = 0
      rw [h0, smul_zero]
    exact ⟨a⁻¹ • ξ, dampedProfile_support hK.isClosed hP hQ (a * y) hIn, smul_inv_smul₀ ha.ne' ξ⟩
  HasCompactSupport.toSchwartzMap
    ((hK.image (continuous_id.const_smul a)).of_isClosed_subset (isClosed_tsupport _) hSupp)
    hSmooth

lemma cutoffDerivativeSymbolSchwartz_apply (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) (ξ : Plane) :
    cutoffDerivativeSymbolSchwartz component hK hθK hθ hη ha hr hMin G g j l y ξ =
      cutoffDerivativeSymbol component θ a η G g j l y ξ := rfl

lemma cutoffDerivativeSymbolSchwartz_notMem_zero (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    (0 : Plane) ∉ tsupport ((cutoffDerivativeSymbolSchwartz component hK hθK hθ hη ha hr hMin
      G g j l y : Symbol) : Plane → ℂ) := by
  intro h0
  have hSub : tsupport (cutoffDerivativeSymbol component θ a η G g j l y) ⊆
      {ξ : Plane | a * r ≤ ‖ξ‖} := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_le continuous_const continuous_norm)
    change a * r ≤ ‖ξ‖
    by_cases hξ0 : ξ = 0
    · exfalso; apply hξ; subst ξ; simp [cutoffDerivativeSymbol]
    · have hθnz : θ (a⁻¹ • ξ) ≠ 0 := fun hZero => hξ (by simp [cutoffDerivativeSymbol, hξ0, hZero])
      have hMinξ : r ≤ ‖a⁻¹ • ξ‖ := hMin (a⁻¹ • ξ) (hθK (subset_closure hθnz))
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le] at hMinξ
      calc
        a * r ≤ a * (a⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_left hMinξ ha.le
        _ = ‖ξ‖ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hMem := hSub h0
  simp only [Set.mem_ofPred_eq, norm_zero] at hMem
  linarith [mul_pos ha hr]

theorem continuous_cutoffDerivativeSymbol (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (_hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) :
    Continuous (fun p : ℝ × Plane =>
      cutoffDerivativeSymbol component θ a η G g j l p.1 p.2) := by
  let A := component.cartesianA η G g
  let B := component.cartesianB η G g
  let F := cartesianDerivativeFactor l
  let P := velocityConstantProfile θ A B F j
  let Q := velocityLinearProfile θ B F j
  have hθ₀ : (0 : Plane) ∉ tsupport θ := fun h =>
    (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hθK h))
  have hZero : θ 0 = 0 := image_eq_zero_of_notMem_tsupport hθ₀
  have hPQs := velocity_profiles_smooth hθ hθ₀
    (fun _ hz => (component_amplitude_smooth component hη G g hz).1)
    (fun _ hz => (component_amplitude_smooth component hη G g hz).2)
    (fun _ _ => (contDiff_cartesianDerivativeFactor l).contDiffAt) j
  have hEq : (fun p : ℝ × Plane =>
        cutoffDerivativeSymbol component θ a η G g j l p.1 p.2) =
      fun p : ℝ × Plane =>
        a ^ component.degree j l • dampedProfile P Q (a * p.1) (a⁻¹ • p.2) := by
    ext p
    by_cases hξ : p.2 = 0
    · simp [cutoffDerivativeSymbol, hξ, dampedProfile, P, Q, velocityConstantProfile,
        velocityLinearProfile, hZero]
    · have hζ : a⁻¹ • p.2 ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hξ
      have hPolar : ofCartesian p.2 hξ = scaleFrequency a ha (ofCartesian (a⁻¹ • p.2) hζ) := by
        simpa only [smul_inv_smul₀ ha.ne'] using ofCartesian_smul ha hζ
      rw [cutoffDerivativeSymbol, dite_eq_left hξ, hPolar, component_mode_scale component ha,
        mul_smul_comm]
      change a ^ component.degree j l • (θ (a⁻¹ • p.2) *
          (tangentialDerivativeFactor (ofCartesian (a⁻¹ • p.2) hζ) l *
            iteratedDeriv j (component.mode η (ofCartesian (a⁻¹ • p.2) hζ) G g) (a * p.1))) =
        a ^ component.degree j l •
          dampedProfile (velocityConstantProfile θ A B F j)
            (velocityLinearProfile θ B F j) (a * p.1) (a⁻¹ • p.2)
      rw [← mul_assoc, dampedProfile_eq_velocity_mode θ A B F j _ _ hζ]
      dsimp [A, B, F]
      rw [cartesianDerivativeFactor_eq l _ hζ, component_mode_from_cartesian component η G g hζ]
  rw [hEq]
  unfold dampedProfile
  refine ((Real.continuous_exp.comp ?_).smul ?_).const_smul (a ^ component.degree j l)
  · exact ((continuous_fst.const_mul a).neg).mul
      (continuous_norm.comp (continuous_snd.const_smul a⁻¹))
  · exact (hPQs.1.continuous.comp (continuous_snd.const_smul a⁻¹)).add
      ((continuous_fst.const_mul a).smul
        (hPQs.2.continuous.comp (continuous_snd.const_smul a⁻¹)))

/-- Pointwise spatial polynomial decay for the annular traction kernel of order `N`. -/
theorem norm_annular_traction_le (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → ∀ (y : ℝ), 0 ≤ y → ∀ (x : Plane),
      ‖angularInverse (cutoffDerivativeSymbol component θ a η G g j l y) x‖ ≤
        C * Real.exp (-(r / 2) * (a * y)) *
          a ^ ((2 : ℤ) + component.degree j l) / (1 + a * ‖x‖) ^ N := by
  let A := component.cartesianA η G g
  let B := component.cartesianB η G g
  let F := cartesianDerivativeFactor l
  let P := velocityConstantProfile θ A B F j
  let Q := velocityLinearProfile θ B F j
  have hθ₀ : (0 : Plane) ∉ tsupport θ := fun h =>
    (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hθK h))
  have hZero : θ 0 = 0 := image_eq_zero_of_notMem_tsupport hθ₀
  have hP : tsupport P ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j *
      (A z - (j : ℂ) / (‖z‖ : ℂ) * B z))).trans hθK
  have hQ : tsupport Q ⊆ K :=
    (tsupport_mul_subset_left (f := θ) (g := fun z => F z * (-(‖z‖ : ℂ)) ^ j * B z)).trans hθK
  obtain ⟨hPs, hQs⟩ := velocity_profiles_smooth hθ hθ₀
    (fun _ hz => (component_amplitude_smooth component hη G g hz).1)
    (fun _ hz => (component_amplitude_smooth component hη G g hz).2)
    (fun _ _ => (contDiff_cartesianDerivativeFactor l).contDiffAt) j
  obtain ⟨C₀, hC₀, hBd⟩ := norm_damped_scaled_inverse_le hK hP hQ hPs hQs hr hMin N hN
  refine ⟨C₀ * ((2 * Real.pi) ^ (2 : ℕ))⁻¹ * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro a ha y hy x
  have hSymbol : cutoffDerivativeSymbol component θ a η G g j l y =
      fun ξ : Plane => a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ) := by
    funext ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [cutoffDerivativeSymbol, dampedProfile, P, Q, velocityConstantProfile,
        velocityLinearProfile, hZero]
    · have hζ : a⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hξ
      have hPolar : ofCartesian ξ hξ = scaleFrequency a ha (ofCartesian (a⁻¹ • ξ) hζ) := by
        simpa only [smul_inv_smul₀ ha.ne'] using ofCartesian_smul ha hζ
      rw [cutoffDerivativeSymbol, dite_eq_left hξ, hPolar, component_mode_scale component ha]
      change _ = a ^ component.degree j l •
        dampedProfile (velocityConstantProfile θ A B F j) (velocityLinearProfile θ B F j)
          (a * y) (a⁻¹ • ξ)
      rw [dampedProfile_eq_velocity_mode θ A B F j _ _ hζ]
      dsimp [A, B, F]
      rw [cartesianDerivativeFactor_eq l _ hζ, component_mode_from_cartesian component η G g hζ]
      ring
  have hAng : ‖angularInverse (cutoffDerivativeSymbol component θ a η G g j l y) x‖ =
      ((2 * Real.pi) ^ (2 : ℕ))⁻¹ *
        ‖(𝓕⁻ (fun ξ : Plane => a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ)))
          ((2 * Real.pi)⁻¹ • x)‖ := by
    rw [angularInverse_eq_scaled_inverse, hSymbol, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hAng]
  have hDec := hBd (a * y) a (mul_nonneg ha.le hy) ha (component.degree j l) ((2 * Real.pi)⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg ha.le] at hDec
  have hPowEq : a ^ component.degree j l * a ^ (2 : ℕ) = a ^ ((2 : ℤ) + component.degree j l) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_intCast a (component.degree j l),
      ← Real.rpow_intCast a ((2 : ℤ) + component.degree j l), ← Real.rpow_add ha]
    congr 1; push_cast; ring
  have hDenPos : 0 < 1 + a * ‖(2 * Real.pi)⁻¹ • x‖ := by positivity
  have hDenCmp : 1 + a * ‖x‖ ≤ (2 * Real.pi) * (1 + a * ‖(2 * Real.pi)⁻¹ • x‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hX : (2 * Real.pi) * (a * ((2 * Real.pi)⁻¹ * ‖x‖)) = a * ‖x‖ := by
      field_simp [(by positivity : 2 * Real.pi ≠ 0)]
    linarith [hX, Real.pi_gt_three]
  have hInvPow : (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ ^ N ≤ (2 * Real.pi) ^ N * (1 + a * ‖x‖)⁻¹ ^ N := by
    have hInv : (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ ≤ (2 * Real.pi) * (1 + a * ‖x‖)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + a * ‖x‖)]
      calc
        (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ * (1 + a * ‖x‖) ≤
            (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ * ((2 * Real.pi) * (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)) :=
          mul_le_mul_of_nonneg_left hDenCmp (inv_nonneg.mpr hDenPos.le)
        _ = 2 * Real.pi := by field_simp [hDenPos.ne']
    have := pow_le_pow_left₀ (inv_nonneg.mpr hDenPos.le) hInv N
    simpa only [mul_pow] using this
  have hStep : ((2 * Real.pi) ^ (2 : ℕ))⁻¹ *
        ‖(𝓕⁻ (fun ξ : Plane => a ^ component.degree j l • dampedProfile P Q (a * y) (a⁻¹ • ξ)))
          ((2 * Real.pi)⁻¹ • x)‖ ≤
      ((2 * Real.pi) ^ (2 : ℕ))⁻¹ *
        (C₀ * Real.exp (-(r / 2) * (a * y)) * a ^ ((2 : ℤ) + component.degree j l) *
          ((1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ ^ N)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hPowEq, div_eq_mul_inv, ← inv_pow] at hDec
    exact hDec
  refine hStep.trans ?_
  calc
    ((2 * Real.pi) ^ (2 : ℕ))⁻¹ *
        (C₀ * Real.exp (-(r / 2) * (a * y)) * a ^ ((2 : ℤ) + component.degree j l) *
          (1 + a * ‖(2 * Real.pi)⁻¹ • x‖)⁻¹ ^ N)
      ≤ ((2 * Real.pi) ^ (2 : ℕ))⁻¹ *
        (C₀ * Real.exp (-(r / 2) * (a * y)) * a ^ ((2 : ℤ) + component.degree j l) *
          ((2 * Real.pi) ^ N * (1 + a * ‖x‖)⁻¹ ^ N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hInvPow (mul_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)
          (zpow_pos ha _).le)) (by positivity)
    _ = (C₀ * ((2 * Real.pi) ^ (2 : ℕ))⁻¹ * (2 * Real.pi) ^ N) *
          Real.exp (-(r / 2) * (a * y)) * a ^ ((2 : ℤ) + component.degree j l) / (1 + a * ‖x‖) ^ N := by
      rw [div_eq_mul_inv, inv_pow]
      ring

/-- The kernel bound for every column of the flat traction Fourier multiplier. -/
theorem integral_norm_annular_traction_entry_le (output : TractionComponent) (input : Fin 3)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K) (hθK : tsupport θ ⊆ K)
    (hθ : ContDiff ℝ ∞ θ) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) (j : ℕ) (l : Fin 2 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
      (∫ x : Plane,
        ‖angularInverse (tractionMatrixEntry output input θ ((2 : ℝ) ^ n) η j l y) x‖) ≤
      C * (2 : ℝ) ^ (output.degree j l * n) * Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) :=
  integral_norm_annular_traction_le output hK hθK hθ hη hr hMin
    (fun i => if i.val = input.val then 1 else 0) (if input.val = 2 then 1 else 0) j l

theorem norm_annular_traction_entry_le (output : TractionComponent) (input : Fin 3)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K) (hθK : tsupport θ ⊆ K)
    (hθ : ContDiff ℝ ∞ θ) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) (j : ℕ) (l : Fin 2 → ℕ) (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → ∀ (y : ℝ), 0 ≤ y → ∀ (x : Plane),
      ‖angularInverse (tractionMatrixEntry output input θ a η j l y) x‖ ≤
        C * Real.exp (-(r / 2) * (a * y)) *
          a ^ ((2 : ℤ) + output.degree j l) / (1 + a * ‖x‖) ^ N :=
  norm_annular_traction_le output hK hθK hθ hη hr hMin
    (fun i => if i.val = input.val then 1 else 0) (if input.val = 2 then 1 else 0) j l N hN

/-- Pointwise spatial polynomial decay for the annular traction kernel on any lower-bounded
half-line `y₀ ≤ y`. -/
theorem norm_annular_traction_lower (component : TractionComponent)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (hr : 0 < r) (ha : 0 < a) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (G : Fin 2 → ℂ) (g : ℂ) (j : ℕ) (l : Fin 2 → ℕ) (y₀ : ℝ)
    (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ), y₀ ≤ y → ∀ (z' : Plane),
      ‖angularInverse (cutoffDerivativeSymbol component θ a η G g j l y) z'‖ ≤
        C / (1 + a * ‖z'‖) ^ N := by
  let A := component.cartesianA η G g
  let B := component.cartesianB η G g
  let F := cartesianDerivativeFactor l
  let P := velocityConstantProfile θ A B F j
  let Q := velocityLinearProfile θ B F j
  let t₀ : ℝ := a * y₀
  have hθ₀ : (0 : Plane) ∉ tsupport θ := fun h =>
    (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hθK h))
  have hPQs := velocity_profiles_smooth hθ hθ₀
    (fun _ hz => (component_amplitude_smooth component hη G g hz).1)
    (fun _ hz => (component_amplitude_smooth component hη G g hz).2)
    (fun _ _ => (contDiff_cartesianDerivativeFactor l).contDiffAt) j
  have hP_supp : tsupport P ⊆ K := by
    refine closure_minimal (fun ζ hζ => ?_) hK.isClosed
    by_contra hNot
    apply hζ
    have hθz : θ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hθK h)
    simp [P, velocityConstantProfile, hθz]
  have hQ_supp : tsupport Q ⊆ K := by
    refine closure_minimal (fun ζ hζ => ?_) hK.isClosed
    by_contra hNot
    apply hζ
    have hθz : θ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hθK h)
    simp [Q, velocityLinearProfile, hθz]
  let Ptilde (ζ : Plane) : ℂ := ((Real.exp (-t₀ * ‖ζ‖) : ℝ) : ℂ) • (P ζ + (t₀ : ℂ) * Q ζ)
  let Qtilde (ζ : Plane) : ℂ := ((Real.exp (-t₀ * ‖ζ‖) : ℝ) : ℂ) • Q ζ
  have hExp_cd : ∀ ζ : Plane, ζ ≠ 0 →
      ContDiffAt ℝ ∞ (fun z : Plane => ((Real.exp (-t₀ * ‖z‖) : ℝ) : ℂ)) ζ := fun ζ hζ =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp ζ
      (ContDiffAt.exp ((contDiffAt_const (c := -t₀)).mul (contDiffAt_id.norm ℝ hζ)))
  have hPtilde_cd : ContDiff ℝ ∞ Ptilde := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ K
    · have hζ0 : ζ ≠ 0 := fun h => by
        subst h
        exact (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 hζ)
      exact (hExp_cd ζ hζ0).smul (hPQs.1.contDiffAt.add (contDiffAt_const.mul hPQs.2.contDiffAt))
    · have hVan : ∀ᶠ z in nhds ζ, Ptilde z = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hζ] with z hz
        have hP0 : P z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hP_supp h)
        have hQ0 : Q z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hQ_supp h)
        simp [Ptilde, hP0, hQ0]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hVan
  have hQtilde_cd : ContDiff ℝ ∞ Qtilde := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ K
    · have hζ0 : ζ ≠ 0 := fun h => by
        subst h
        exact (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 hζ)
      exact (hExp_cd ζ hζ0).smul hPQs.2.contDiffAt
    · have hVan : ∀ᶠ z in nhds ζ, Qtilde z = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hζ] with z hz
        have hQ0 : Q z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hQ_supp h)
        simp [Qtilde, hQ0]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hVan
  have hPtilde_supp : tsupport Ptilde ⊆ K := by
    refine closure_minimal (fun ζ hζ => ?_) hK.isClosed
    by_contra hNot
    apply hζ
    have hP0 : P ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hP_supp h)
    have hQ0 : Q ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hQ_supp h)
    simp [Ptilde, hP0, hQ0]
  have hQtilde_supp : tsupport Qtilde ⊆ K := by
    refine closure_minimal (fun ζ hζ => ?_) hK.isClosed
    by_contra hNot
    apply hζ
    have hQ0 : Q ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hQ_supp h)
    simp [Qtilde, hQ0]
  obtain ⟨C₀, hC₀, hBound⟩ := norm_damped_scaled_inverse_le hK
    hPtilde_supp hQtilde_supp hPtilde_cd hQtilde_cd hr hMin N hN
  let c2pi : ℝ := (2 * Real.pi) ^ (2 : ℕ)
  let C : ℝ := c2pi⁻¹ * C₀ * a ^ (2 + component.degree j l) * (1 + 2 * Real.pi) ^ N
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun y hy z' => ?_⟩
  have hY : 0 ≤ a * (y - y₀) := mul_nonneg ha.le (sub_nonneg.mpr hy)
  have hEqSym : cutoffDerivativeSymbol component θ a η G g j l y =
      fun ξ => a ^ component.degree j l • dampedProfile Ptilde Qtilde (a * (y - y₀)) (a⁻¹ • ξ) := by
    ext ξ
    by_cases hξ : ξ = 0
    · have hP0 : P 0 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hP_supp h))
      have hQ0 : Q 0 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        (not_le_of_gt hr) (by simpa only [norm_zero] using hMin 0 (hQ_supp h))
      simp [cutoffDerivativeSymbol, hξ, dampedProfile, Ptilde, Qtilde, hP0, hQ0]
    · have hζ : a⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hξ
      have hPolar : ofCartesian ξ hξ = scaleFrequency a ha (ofCartesian (a⁻¹ • ξ) hζ) := by
        simpa only [smul_inv_smul₀ ha.ne'] using ofCartesian_smul ha hζ
      rw [cutoffDerivativeSymbol, dite_eq_left hξ, hPolar, component_mode_scale component ha,
        mul_smul_comm]
      congr 1
      have hV := dampedProfile_eq_velocity_mode θ A B F j (a * y) (a⁻¹ • ξ) hζ
      dsimp only [A, B, F] at hV
      rw [cartesianDerivativeFactor_eq l _ hζ, component_mode_from_cartesian component η G g hζ] at hV
      rw [← mul_assoc, ← hV]
      dsimp only [dampedProfile, Ptilde, Qtilde, t₀]
      have hExpProd : ((Real.exp (-(a * (y - y₀)) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) *
          ((Real.exp (-(a * y₀) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) =
          ((Real.exp (-(a * y) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 1; congr 1; ring
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
      change ((Real.exp (-(a * y) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) * (P (a⁻¹ • ξ) + (↑a * ↑y : ℂ) * Q (a⁻¹ • ξ)) =
        ((Real.exp (-(a * (y - y₀)) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) *
          (((Real.exp (-(a * y₀) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) * (P (a⁻¹ • ξ) + (↑a * ↑y₀ : ℂ) * Q (a⁻¹ • ξ)) +
            (↑a * (↑y - ↑y₀) : ℂ) * (((Real.exp (-(a * y₀) * ‖a⁻¹ • ξ‖) : ℝ) : ℂ) * Q (a⁻¹ • ξ)))
      rw [← hExpProd]
      ring
  rw [hEqSym, angularInverse_eq_scaled_inverse]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) 2))]
  have hB := hBound (a * (y - y₀)) a hY ha (component.degree j l) ((2 * Real.pi)⁻¹ • z')
  have hExpLe : Real.exp (-(r / 2) * (a * (y - y₀))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [div_nonneg hr.le zero_le_two, hY])
  have hDen : 1 + a * ‖z'‖ ≤ (1 + 2 * Real.pi) * (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) := by
    have hNorm : ‖a • ((2 * Real.pi)⁻¹ • z')‖ = (2 * Real.pi)⁻¹ * (a * ‖z'‖) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))]
      ring
    rw [hNorm]
    have h1 : (1 : ℝ) ≤ 1 + 2 * Real.pi := by linarith [Real.pi_pos]
    have h2 : a * ‖z'‖ ≤ (1 + 2 * Real.pi) * ((2 * Real.pi)⁻¹ * (a * ‖z'‖)) := by
      have hPi : (2 * Real.pi) ≤ 1 + 2 * Real.pi := by linarith
      calc a * ‖z'‖ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (a * ‖z'‖)) := by
            field_simp [Real.pi_pos.ne']
        _ ≤ (1 + 2 * Real.pi) * ((2 * Real.pi)⁻¹ * (a * ‖z'‖)) := by
            refine mul_le_mul_of_nonneg_right hPi (by positivity)
    linarith
  have hDenPow : (1 + a * ‖z'‖) ^ N ≤
      (1 + 2 * Real.pi) ^ N * (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hDen N
  have hScale : a ^ component.degree j l * a ^ (2 : ℕ) = a ^ (2 + component.degree j l) := by
    rw [← zpow_natCast a 2, ← zpow_add₀ ha.ne', add_comm]
    norm_cast
  have hBd1 : ‖(𝓕⁻ (fun ξ => a ^ component.degree j l • dampedProfile Ptilde Qtilde (a * (y - y₀)) (a⁻¹ • ξ)))
      ((2 * Real.pi)⁻¹ • z')‖ ≤ C₀ * a ^ (2 + component.degree j l) / (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N := by
    refine hB.trans ?_
    rw [hScale]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C₀ * Real.exp (-(r / 2) * (a * (y - y₀))) * a ^ (2 + component.degree j l)
        ≤ C₀ * 1 * a ^ (2 + component.degree j l) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpLe hC₀) (zpow_pos ha _).le
      _ = C₀ * a ^ (2 + component.degree j l) := by ring
  have hDiv : (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N > 0 := by positivity
  have hQuot : (1 : ℝ) / (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N ≤
      (1 + 2 * Real.pi) ^ N / (1 + a * ‖z'‖) ^ N := by
    rw [div_le_div_iff₀ hDiv (by positivity)]
    simpa only [one_mul] using hDenPow
  calc c2pi⁻¹ * ‖(𝓕⁻ (fun ξ => a ^ component.degree j l •
          dampedProfile Ptilde Qtilde (a * (y - y₀)) (a⁻¹ • ξ))) ((2 * Real.pi)⁻¹ • z')‖
      ≤ c2pi⁻¹ * (C₀ * a ^ (2 + component.degree j l) / (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N) :=
        mul_le_mul_of_nonneg_left hBd1 (by positivity)
    _ = (c2pi⁻¹ * C₀ * a ^ (2 + component.degree j l)) *
          ((1 : ℝ) / (1 + ‖a • ((2 * Real.pi)⁻¹ • z')‖) ^ N) := by ring
    _ ≤ (c2pi⁻¹ * C₀ * a ^ (2 + component.degree j l)) *
          ((1 + 2 * Real.pi) ^ N / (1 + a * ‖z'‖) ^ N) :=
        mul_le_mul_of_nonneg_left hQuot (by positivity)
    _ = C / (1 + a * ‖z'‖) ^ N := by
        dsimp only [C]
        ring

theorem norm_annular_traction_entry_le_lower (output : TractionComponent) (input : Fin 3)
    {θ : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hθK : tsupport θ ⊆ K) (hθ : ContDiff ℝ ∞ θ) {η r a : ℝ}
    (hη : 0 < η) (hr : 0 < r) (ha : 0 < a) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (j : ℕ) (l : Fin 2 → ℕ) (y₀ : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ), y₀ ≤ y → ∀ (z' : Plane),
      ‖angularInverse (tractionMatrixEntry output input θ a η j l y) z'‖ ≤
        C / (1 + a * ‖z'‖) ^ N :=
  norm_annular_traction_lower output hK hθK hθ hη hr ha hMin
    (fun i => if i.val = input.val then 1 else 0) (if input.val = 2 then 1 else 0) j l y₀ N hN

end

end DropFormation.Manuscript.AppA.Lemma05AnnularTraction
