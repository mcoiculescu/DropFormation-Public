import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat half-space traction modes in Lemma A.5

The Fourier mode uses a real tangential frequency and the inward normal
coordinate `y`. The physical traction is taken against the outward normal
`-e₃`. The normal derivatives in the transformed equations are real
derivatives of complex-valued fields.
-/

open scoped BigOperators

namespace DropFormation.Manuscript.AppA.Lemma05FlatModes

noncomputable section

/-- The polar coordinates of a nonzero tangential frequency. -/
structure Frequency where
  rate : ℝ
  direction : Fin 2 → ℝ
  rate_pos : 0 < rate
  direction_unit : ∑ i, (direction i) ^ 2 = 1

def Frequency.component (k : Frequency) (i : Fin 2) : ℝ :=
  k.rate * k.direction i

/-- The polar coordinates realize any nonzero frequency in the tangent plane. -/
theorem exists_frequency (ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0) :
    ∃ k : Frequency, k.component = ξ := by
  let s : ℝ := ∑ i, (ξ i) ^ 2
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < s := by
    by_contra! h
    apply hξ
    funext j
    have hj : (ξ j) ^ 2 ≤ s :=
      Finset.single_le_sum (fun i _ => sq_nonneg (ξ i)) (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp (le_antisymm (hj.trans h) (sq_nonneg _))
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hsquare : r ^ 2 = s := Real.sq_sqrt hs₀
  refine ⟨⟨r, fun j => ξ j / r, hr, ?_⟩, ?_⟩
  · simp_rw [div_pow, div_eq_mul_inv]
    rw [← Finset.sum_mul, hsquare, mul_inv_cancel₀ hs.ne']
  · funext j
    change r * (ξ j / r) = ξ j
    field_simp [hr.ne']

/-- The real direction paired with a complex tangential amplitude. -/
def directionDot (k : Frequency) (v : Fin 2 → ℂ) : ℂ :=
  ∑ i, (k.direction i : ℂ) * v i

private theorem directionDot_sub (k : Frequency) (v w : Fin 2 → ℂ) :
    directionDot k (fun i => v i - w i) = directionDot k v - directionDot k w := by
  simp only [directionDot, Fin.sum_univ_two]
  ring

private theorem directionDot_div (k : Frequency) (v : Fin 2 → ℂ) (c : ℂ) :
    directionDot k (fun i => v i / c) = directionDot k v / c := by
  simp only [directionDot, Fin.sum_univ_two, div_eq_mul_inv]
  ring

private theorem directionDot_direction (k : Frequency) (c : ℂ) :
    directionDot k (fun i => (k.direction i : ℂ) * c) = c := by
  have h : ∑ i : Fin 2, (k.direction i : ℂ) ^ 2 = 1 := by
    exact_mod_cast k.direction_unit
  calc
    _ = (∑ i : Fin 2, (k.direction i : ℂ) ^ 2) * c := by
      simp only [directionDot, Fin.sum_univ_two]
      ring
    _ = c := by rw [h, one_mul]

private theorem rate_ne_zero (k : Frequency) : (k.rate : ℂ) ≠ 0 := by
  exact_mod_cast k.rate_pos.ne'

private theorem viscosity_ne_zero {η : ℝ} (hη : 0 < η) : (η : ℂ) ≠ 0 := by
  exact_mod_cast hη.ne'

/-- An affine normal amplitude multiplied by the decaying exponential. -/
def decayingMode (t : ℝ) (A B : ℂ) (y : ℝ) : ℂ :=
  (A + (y : ℂ) * B) * (Real.exp (-t * y) : ℂ)

private theorem decay_hasDerivAt (t y : ℝ) :
    HasDerivAt (fun z : ℝ => (Real.exp (-t * z) : ℂ))
      (-(t : ℂ) * (Real.exp (-t * y) : ℂ)) y := by
  have h := ((hasDerivAt_id y).const_mul (-t)).exp.ofReal_comp
  simpa only [id_eq, mul_one, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using h

theorem decayingMode_hasDerivAt (t : ℝ) (A B : ℂ) (y : ℝ) :
    HasDerivAt (decayingMode t A B)
      (decayingMode t (B - (t : ℂ) * A) (-(t : ℂ) * B) y) y := by
  have hlinear : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
  have h := (((hlinear.mul_const B).const_add A).mul (decay_hasDerivAt t y))
  refine h.congr_deriv ?_
  simp only [decayingMode, one_mul]
  ring

theorem decayingMode_deriv (t : ℝ) (A B : ℂ) :
    deriv (decayingMode t A B) = decayingMode t (B - (t : ℂ) * A) (-(t : ℂ) * B) :=
  funext fun y => (decayingMode_hasDerivAt t A B y).deriv

private theorem decayingMode_laplacian (t : ℝ) (A B : ℂ) (y : ℝ) :
    deriv (deriv (decayingMode t A B)) y - (t : ℂ) ^ 2 * decayingMode t A B y =
      -2 * (t : ℂ) * B * (Real.exp (-t * y) : ℂ) := by
  rw [decayingMode_deriv, decayingMode_deriv]
  simp only [decayingMode]
  ring

/-- Boundary and linear normal amplitudes in the flat traction formula. -/
def tangentialA (η : ℝ) (k : Frequency) (G : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  (G i - (k.direction i : ℂ) * directionDot k G / 2) / ((η : ℂ) * (k.rate : ℂ))

def normalA (η : ℝ) (k : Frequency) (g : ℂ) : ℂ :=
  g / (2 * (η : ℂ) * (k.rate : ℂ))

def pressureAmplitude (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) : ℂ :=
  g - Complex.I * directionDot k G

def tangentialB (η : ℝ) (k : Frequency) (c : ℂ) (i : Fin 2) : ℂ :=
  -(Complex.I * (k.direction i : ℂ)) * c / (2 * (η : ℂ))

def normalB (η : ℝ) (c : ℂ) : ℂ :=
  c / (2 * (η : ℂ))

def tangentialVelocity (η : ℝ) (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ)
    (i : Fin 2) : ℝ → ℂ :=
  decayingMode k.rate (tangentialA η k G i) (tangentialB η k (pressureAmplitude k G g) i)

def normalVelocity (η : ℝ) (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) : ℝ → ℂ :=
  decayingMode k.rate (normalA η k g) (normalB η (pressureAmplitude k G g))

def pressure (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) : ℝ → ℂ :=
  decayingMode k.rate (pressureAmplitude k G g) 0

private theorem directionDot_tangentialA (η : ℝ) (k : Frequency) (G : Fin 2 → ℂ) :
    directionDot k (tangentialA η k G) = directionDot k G / (2 * (η : ℂ) * (k.rate : ℂ)) := by
  have h : (fun i => (k.direction i : ℂ) * directionDot k G / 2) =
      fun i => (k.direction i : ℂ) * (directionDot k G / 2) := by
    funext i
    ring
  unfold tangentialA
  rw [directionDot_div, directionDot_sub, h, directionDot_direction]
  rw [show directionDot k G - directionDot k G / 2 = directionDot k G / 2 by ring]
  rw [div_div]
  congr 1
  ring

private theorem directionDot_tangentialB (η : ℝ) (k : Frequency) (c : ℂ) :
    directionDot k (tangentialB η k c) = -(Complex.I * normalB η c) := by
  have h : tangentialB η k c = fun i => (k.direction i : ℂ) * -(Complex.I * normalB η c) := by
    funext i
    simp only [tangentialB, normalB, div_eq_mul_inv]
    ring
  rw [h, directionDot_direction]

/-- The constant coefficient of the divergence equation. -/
theorem pressure_amplitude_relation {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) : pressureAmplitude k G g =
      2 * (η : ℂ) * ((k.rate : ℂ) * normalA η k g -
        Complex.I * (k.rate : ℂ) * directionDot k (tangentialA η k G)) := by
  rw [directionDot_tangentialA]
  unfold pressureAmplitude normalA
  field_simp [viscosity_ne_zero hη, rate_ne_zero k]

/-- Tangential momentum for the actual complex Fourier mode. -/
theorem tangential_momentum {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) (y : ℝ) :
    -(η : ℂ) * (deriv (deriv (tangentialVelocity η k G g i)) y -
      (k.rate : ℂ) ^ 2 * tangentialVelocity η k G g i y) +
      Complex.I * (k.component i : ℂ) * pressure k G g y = 0 := by
  rw [tangentialVelocity, decayingMode_laplacian]
  simp only [tangentialB, Frequency.component, Complex.ofReal_mul, pressure, decayingMode,
    mul_zero, add_zero]
  field_simp [viscosity_ne_zero hη]
  ring

/-- Normal momentum for the actual complex Fourier mode. -/
theorem normal_momentum {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (y : ℝ) :
    -(η : ℂ) * (deriv (deriv (normalVelocity η k G g)) y -
      (k.rate : ℂ) ^ 2 * normalVelocity η k G g y) + deriv (pressure k G g) y = 0 := by
  rw [normalVelocity, decayingMode_laplacian, pressure, decayingMode_deriv]
  simp only [normalB, decayingMode, mul_zero, zero_sub, add_zero]
  field_simp [viscosity_ne_zero hη]
  ring

/-- The tangential divergence term is expressed using the real wave direction. -/
private theorem sum_fourier_derivatives (k : Frequency) (v : Fin 2 → ℂ) :
    (∑ i : Fin 2, Complex.I * (k.component i : ℂ) * v i) =
      Complex.I * (k.rate : ℂ) * directionDot k v := by
  simp only [Frequency.component, Complex.ofReal_mul, directionDot, Fin.sum_univ_two]
  ring

private theorem directionDot_mode (k : Frequency) (A B : Fin 2 → ℂ) (y : ℝ) :
    directionDot k (fun i => decayingMode k.rate (A i) (B i) y) =
      decayingMode k.rate (directionDot k A) (directionDot k B) y := by
  simp only [decayingMode, directionDot, Fin.sum_univ_two]
  ring

/-- The Fourier mode is divergence free at every normal coordinate. -/
theorem divergence {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (y : ℝ) :
    (∑ i : Fin 2, Complex.I * (k.component i : ℂ) * tangentialVelocity η k G g i y) +
      deriv (normalVelocity η k G g) y = 0 := by
  rw [sum_fourier_derivatives]
  simp_rw [tangentialVelocity]
  rw [directionDot_mode, directionDot_tangentialB, normalVelocity, decayingMode_deriv]
  simp only [decayingMode]
  have hA : normalB η (pressureAmplitude k G g) =
      (k.rate : ℂ) * normalA η k g -
        Complex.I * (k.rate : ℂ) * directionDot k (tangentialA η k G) := by
    unfold normalB
    rw [pressure_amplitude_relation hη]
    field_simp [viscosity_ne_zero hη]
  rw [hA]
  ring_nf
  simp [Complex.I_sq]

/-- Every normal derivative remains an affine amplitude times the exponential. -/
theorem iteratedDeriv_decayingMode {t : ℝ} (ht : 0 < t) (A B : ℂ) (n : ℕ) :
    iteratedDeriv n (decayingMode t A B) = fun y =>
      (-(t : ℂ)) ^ n * decayingMode t (A - (n : ℂ) / (t : ℂ) * B) B y := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h := (decayingMode_hasDerivAt t (A - (n : ℂ) / (t : ℂ) * B) B y).const_mul
      ((-(t : ℂ)) ^ n)
    rw [h.deriv]
    simp only [decayingMode, Nat.cast_succ, pow_succ]
    field_simp [ht']
    ring

/-- The sum of the norms of the three prescribed traction components. -/
def loadNorm (G : Fin 2 → ℂ) (g : ℂ) : ℝ :=
  (∑ i, ‖G i‖) + ‖g‖

theorem loadNorm_nonneg (G : Fin 2 → ℂ) (g : ℂ) : 0 ≤ loadNorm G g :=
  add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

private theorem direction_norm_le (k : Frequency) (i : Fin 2) :
    ‖(k.direction i : ℂ)‖ ≤ 1 := by
  have h : (k.direction i) ^ 2 ≤ ∑ j : Fin 2, (k.direction j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k.direction j)) (Finset.mem_univ i)
  rw [k.direction_unit] at h
  rw [Complex.norm_real, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one,
    sq_abs, one_pow]
  exact h

theorem component_abs_le_rate (k : Frequency) (i : Fin 2) : |k.component i| ≤ k.rate := by
  have h := direction_norm_le k i
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Frequency.component, abs_mul, abs_of_pos k.rate_pos, mul_one] using
    mul_le_mul_of_nonneg_left h k.rate_pos.le

private theorem directionDot_norm_le (k : Frequency) (G : Fin 2 → ℂ) :
    ‖directionDot k G‖ ≤ ∑ i, ‖G i‖ := by
  unfold directionDot
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (direction_norm_le k i) (norm_nonneg (G i))

private theorem component_norm_le_loadNorm (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) :
    ‖G i‖ ≤ loadNorm G g :=
  calc
    _ ≤ ∑ j : Fin 2, ‖G j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (G j)) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_right (norm_nonneg g)

theorem pressureAmplitude_norm_le (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) :
    ‖pressureAmplitude k G g‖ ≤ loadNorm G g := by
  unfold pressureAmplitude loadNorm
  calc
    _ ≤ ‖g‖ + ‖Complex.I * directionDot k G‖ := norm_sub_le _ _
    _ = ‖directionDot k G‖ + ‖g‖ := by rw [norm_mul, Complex.norm_I, one_mul, add_comm]
    _ ≤ _ := add_le_add (directionDot_norm_le k G) le_rfl

theorem tangentialA_norm_le {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) :
    ‖tangentialA η k G i‖ ≤ 3 * loadNorm G g / (2 * η * k.rate) := by
  have hdot : ‖directionDot k G‖ ≤ loadNorm G g :=
    (directionDot_norm_le k G).trans (le_add_of_nonneg_right (norm_nonneg g))
  have hw : ‖(k.direction i : ℂ) * directionDot k G / 2‖ ≤ loadNorm G g / 2 := by
    rw [norm_div, norm_mul, Complex.norm_two]
    have hwt : ‖(k.direction i : ℂ)‖ * ‖directionDot k G‖ ≤ loadNorm G g := by
      calc
        _ ≤ 1 * ‖directionDot k G‖ :=
          mul_le_mul_of_nonneg_right (direction_norm_le k i) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hdot
    exact div_le_div_of_nonneg_right hwt (by norm_num)
  rw [tangentialA, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη, abs_of_pos k.rate_pos]
  calc
    _ ≤ (‖G i‖ + ‖(k.direction i : ℂ) * directionDot k G / 2‖) / (η * k.rate) :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (mul_nonneg hη.le k.rate_pos.le)
    _ ≤ (loadNorm G g + loadNorm G g / 2) / (η * k.rate) :=
      div_le_div_of_nonneg_right (add_le_add (component_norm_le_loadNorm G g i) hw)
        (mul_nonneg hη.le k.rate_pos.le)
    _ = _ := by ring

theorem normalA_norm_le {η : ℝ} (hη : 0 < η) (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) :
    ‖normalA η k g‖ ≤ 3 * loadNorm G g / (2 * η * k.rate) := by
  rw [normalA, norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη, abs_of_pos k.rate_pos]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num) hη.le) k.rate_pos.le)
  have hg : ‖g‖ ≤ loadNorm G g := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  linarith [loadNorm_nonneg G g]

theorem tangentialB_norm_le {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) :
    ‖tangentialB η k (pressureAmplitude k G g) i‖ ≤ loadNorm G g / (2 * η) := by
  simp only [tangentialB, norm_div, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hDir : |k.direction i| ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using direction_norm_le k i
  calc
    _ ≤ 1 * ‖pressureAmplitude k G g‖ :=
      mul_le_mul_of_nonneg_right hDir (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact pressureAmplitude_norm_le k G g

theorem normalB_norm_le {η : ℝ} (hη : 0 < η) (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) :
    ‖normalB η (pressureAmplitude k G g)‖ ≤ loadNorm G g / (2 * η) := by
  rw [normalB, norm_div, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hη]
  exact div_le_div_of_nonneg_right (pressureAmplitude_norm_le k G g) (by positivity)

private theorem iteratedDeriv_decayingMode_norm_le {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y)
    (A B : ℂ) (n : ℕ) :
    ‖iteratedDeriv n (decayingMode t A B) y‖ ≤
      t ^ n * (‖A‖ + (y + (n : ℝ) / t) * ‖B‖) * Real.exp (-t * y) := by
  have hAB : ‖A - (n : ℂ) / (t : ℂ) * B + (y : ℂ) * B‖ ≤
      ‖A‖ + (y + (n : ℝ) / t) * ‖B‖ := by
    calc
      _ ≤ (‖A‖ + ‖(n : ℂ) / (t : ℂ) * B‖) + ‖(y : ℂ) * B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = _ := by
        simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg hy]
        ring
  simp only [iteratedDeriv_decayingMode ht, decayingMode, norm_mul, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le)
    (pow_nonneg ht.le _)

private theorem affine_mul_exp_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ((n : ℝ) + 3 + u) * Real.exp (-u) ≤ ((n : ℝ) + 5) * Real.exp (-u / 2) := by
  have hexp : 1 ≤ Real.exp (u / 2) := Real.one_le_exp (div_nonneg hu (by norm_num))
  have hu' : u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hProd : (n : ℝ) + 3 ≤ ((n : ℝ) + 3) * Real.exp (u / 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ (n : ℝ) + 3 by positivity)
  have hlin : (n : ℝ) + 3 + u ≤ ((n : ℝ) + 5) * Real.exp (u / 2) := by
    calc
      _ ≤ ((n : ℝ) + 3) * Real.exp (u / 2) + 2 * Real.exp (u / 2) :=
        add_le_add hProd hu'
      _ = _ := by ring
  calc
    _ ≤ (((n : ℝ) + 5) * Real.exp (u / 2)) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem velocity_decay_bound {η t y g : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hy : 0 ≤ y) (hg : 0 ≤ g) (A B : ℂ) (n : ℕ)
    (hA : ‖A‖ ≤ 3 * g / (2 * η * t)) (hB : ‖B‖ ≤ g / (2 * η)) :
    ‖iteratedDeriv n (decayingMode t A B) y‖ ≤
      ((n : ℝ) + 5) / (2 * η) * (t ^ n / t) * g * Real.exp (-(t * y) / 2) := by
  have hCoeff : 0 ≤ y + (n : ℝ) / t := add_nonneg hy (div_nonneg (Nat.cast_nonneg _) ht.le)
  calc
    _ ≤ t ^ n * (‖A‖ + (y + (n : ℝ) / t) * ‖B‖) * Real.exp (-t * y) :=
      iteratedDeriv_decayingMode_norm_le ht hy A B n
    _ ≤ t ^ n * (3 * g / (2 * η * t) + (y + (n : ℝ) / t) * (g / (2 * η))) *
          Real.exp (-t * y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_left hB hCoeff))
          (pow_nonneg ht.le _)) (Real.exp_pos _).le
    _ = (t ^ n / t) * (g / (2 * η)) * (((n : ℝ) + 3 + t * y) * Real.exp (-(t * y))) := by
      rw [neg_mul]
      field_simp [hη.ne', ht.ne']
      ring
    _ ≤ (t ^ n / t) * (g / (2 * η)) * (((n : ℝ) + 5) * Real.exp (-(t * y) / 2)) :=
      mul_le_mul_of_nonneg_left (affine_mul_exp_le (mul_nonneg ht.le hy) n) (by positivity)
    _ = _ := by ring

/-- The tangential velocity has the order `n - 1` after `n` normal derivatives. -/
theorem tangentialVelocity_normalDerivative_norm_le {η y : ℝ} (hη : 0 < η) (hy : 0 ≤ y)
    (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) (n : ℕ) :
    ‖iteratedDeriv n (tangentialVelocity η k G g i) y‖ ≤
      ((n : ℝ) + 5) / (2 * η) * (k.rate ^ n / k.rate) *
        loadNorm G g * Real.exp (-(k.rate * y) / 2) :=
  velocity_decay_bound hη k.rate_pos hy (loadNorm_nonneg G g) _ _ n
    (tangentialA_norm_le hη k G g i) (tangentialB_norm_le hη k G g i)

/-- The normal velocity has the same derivative order and decay as the tangential velocity. -/
theorem normalVelocity_normalDerivative_norm_le {η y : ℝ} (hη : 0 < η) (hy : 0 ≤ y)
    (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ) (n : ℕ) :
    ‖iteratedDeriv n (normalVelocity η k G g) y‖ ≤
      ((n : ℝ) + 5) / (2 * η) * (k.rate ^ n / k.rate) *
        loadNorm G g * Real.exp (-(k.rate * y) / 2) :=
  velocity_decay_bound hη k.rate_pos hy (loadNorm_nonneg G g) _ _ n
    (normalA_norm_le hη k G g) (normalB_norm_le hη k G g)

/-- The pressure derivative has order `n` and the unweakened exponential decay. -/
theorem pressure_normalDerivative_norm_le (k : Frequency) (G : Fin 2 → ℂ) (g : ℂ)
    (n : ℕ) (y : ℝ) :
    ‖iteratedDeriv n (pressure k G g) y‖ ≤
      k.rate ^ n * loadNorm G g * Real.exp (-k.rate * y) := by
  simp only [pressure, iteratedDeriv_decayingMode k.rate_pos, decayingMode, mul_zero,
    sub_zero, add_zero, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos k.rate_pos, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pressureAmplitude_norm_le k G g) (Real.exp_pos _).le)
    (pow_nonneg k.rate_pos.le _)

/-- Normal traction against the outward normal `-e₃`. -/
theorem normal_traction {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) :
    pressure k G g 0 - 2 * (η : ℂ) * deriv (normalVelocity η k G g) 0 = g := by
  rw [pressure, normalVelocity, decayingMode_deriv]
  simp only [decayingMode, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Real.exp_zero, Complex.ofReal_one, mul_one, normalA, normalB]
  field_simp [viscosity_ne_zero hη, rate_ne_zero k]
  ring

/-- Tangential traction against the outward normal `-e₃`. -/
theorem tangential_traction {η : ℝ} (hη : 0 < η) (k : Frequency)
    (G : Fin 2 → ℂ) (g : ℂ) (i : Fin 2) :
    -(η : ℂ) * (deriv (tangentialVelocity η k G g i) 0 +
      Complex.I * (k.component i : ℂ) * normalVelocity η k G g 0) = G i := by
  rw [tangentialVelocity, decayingMode_deriv, normalVelocity]
  simp only [decayingMode, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Real.exp_zero, Complex.ofReal_one, mul_one, tangentialA, tangentialB,
    normalA, pressureAmplitude, Frequency.component, Complex.ofReal_mul]
  field_simp [viscosity_ne_zero hη, rate_ne_zero k]
  ring_nf
  simp [Complex.I_sq]

end

end DropFormation.Manuscript.AppA.Lemma05FlatModes
