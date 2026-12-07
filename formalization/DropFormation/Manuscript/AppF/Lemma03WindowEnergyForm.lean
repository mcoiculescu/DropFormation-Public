import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppF.FrameBand
import DropFormation.Manuscript.AppF.FrameHolder
import DropFormation.Manuscript.AppF.FrameWeight
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on a time slice

Spatial rescaling, the four graded derivatives and their Hölder modulus,
and the implication from Appendix B's window energy estimate to (D4).
-/

namespace DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The dimensionless derivative of order `j`. -/
def jet (h : ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  h z ^ (j - 1) * iteratedDeriv j h z

/-- The signed lift is used before taking the absolute value of its natural length. -/
def naturalDistance (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  |∫ z in x..y, (h z)⁻¹|

def radiusFrame (h : ℝ → ℝ) (Z ρ : ℝ) (x : ℝ) : ℝ :=
  h (Z + ρ * x) / ρ

def envelope (A ω H : ℝ) : ℝ :=
  A * (min 1 H) ^ ω

private theorem frame_smooth {h : ℝ → ℝ} {Z ρ : ℝ} (hh : ContDiff ℝ 4 h) :
    ContDiff ℝ 4 (radiusFrame h Z ρ) := by
  exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ

theorem frame_jet {h : ℝ → ℝ} {Z ρ : ℝ} (hh : ContDiff ℝ 4 h)
    (hρ : 0 < ρ) (j : ℕ) (hj : 1 ≤ j) (h4 : j ≤ 4) (x : ℝ) :
    jet (radiusFrame h Z ρ) j x = jet h j (Z + ρ * x) := by
  have hhj : ContDiff ℝ j h := hh.of_le (by exact_mod_cast h4)
  have hhshift : ContDiff ℝ j (fun z => h (Z + z)) :=
    hhj.comp (contDiff_const.add contDiff_id)
  have hscale :
      iteratedDeriv j (radiusFrame h Z ρ) x =
        ρ ^ (j - 1) * iteratedDeriv j h (Z + ρ * x) := by
    unfold radiusFrame
    rw [iteratedDeriv_div_const]
    have heq := congrFun (iteratedDeriv_comp_const_mul hhshift ρ) x
    change iteratedDeriv j (fun t => h (Z + ρ * t)) x =
      ρ ^ j * iteratedDeriv j (fun t => h (Z + t)) (ρ * x) at heq
    rw [heq, iteratedDeriv_comp_const_add]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    change ρ ^ (k + 1) * iteratedDeriv (k + 1) h (Z + ρ * x) / ρ =
      ρ ^ k * iteratedDeriv (k + 1) h (Z + ρ * x)
    rw [pow_succ, mul_right_comm (ρ ^ k) ρ, mul_div_cancel_right₀ _ hρ.ne']
  unfold jet
  rw [hscale]
  unfold radiusFrame
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]

theorem frame_distance {h : ℝ → ℝ} {Z ρ : ℝ} (x y : ℝ) :
    naturalDistance (radiusFrame h Z ρ) x y =
      naturalDistance h (Z + ρ * x) (Z + ρ * y) := by
  unfold naturalDistance radiusFrame
  apply congrArg abs
  simp only [inv_div]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := x) (b := y) (f := fun z => (h (Z + z))⁻¹) ρ
  change ρ * (∫ z in x..y, (h (Z + ρ * z))⁻¹) =
    (∫ z in ρ*x..ρ*y, (h (Z + z))⁻¹) at hscale
  rw [hscale]
  exact intervalIntegral.integral_comp_add_left (f := fun z => (h z)⁻¹)
    (a := ρ*x) (b := ρ*y) Z

theorem frame_height {h : ℝ → ℝ} {Z ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    h (Z + ρ * x) = ρ * radiusFrame h Z ρ x := by
  unfold radiusFrame
  calc
    h (Z + ρ * x) = (h (Z + ρ * x) / ρ) * ρ := (div_mul_cancel₀ _ hρ.ne').symm
    _ = ρ * (h (Z + ρ * x) / ρ) := mul_comm _ _

private theorem envelope_nonneg {A ω H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    0 ≤ envelope A ω H := mul_nonneg hA (Real.rpow_nonneg (le_min zero_le_one hH) _)

private theorem envelope_pos {A ω H : ℝ} (hA : 0 < A) (hH : 0 < H) :
    0 < envelope A ω H := mul_pos hA (Real.rpow_pos_of_pos (lt_min zero_lt_one hH) _)

private theorem envelope_le_scale {A ω H : ℝ}
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hH : 0 ≤ H) :
    envelope A ω H ≤ A := by
  unfold envelope
  exact mul_le_of_le_one_right hA <|
    Real.rpow_le_one (le_min zero_le_one hH) (min_le_left _ _) hω

private theorem envelope_le_double {A ω ρ H : ℝ} (hA : 0 ≤ A)
    (hω : 0 ≤ ω) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (hb : H ≤ 2 * ρ) :
    envelope A ω H ≤ (2 : ℝ) ^ ω * envelope A ω ρ := by
  have hmin : min 1 H ≤ 2 * min 1 ρ := by
    rcases le_total ρ 1 with hr | hr
    · exact (min_le_right _ _).trans (by simpa [min_eq_right hr] using hb)
    · rw [min_eq_left hr]
      exact (min_le_left _ _).trans (by norm_num)
  calc
    envelope A ω H ≤ A * (2 * min 1 ρ) ^ ω :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one hH) hmin hω) hA
    _ = (2 : ℝ) ^ ω * envelope A ω ρ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_min zero_le_one hρ)]
      unfold envelope
      ring

private theorem jet_one (h : ℝ → ℝ) (z : ℝ) : jet h 1 z = deriv h z := by
  simp [jet, iteratedDeriv_one]

/-- The quantity `s₂,₄` in the window energy estimate. -/
def gradedSize (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  max |jet b 1 x| (max (Real.sqrt |jet b 2 x|)
    (max (Real.sqrt |jet b 3 x|) (Real.sqrt |jet b 4 x|)))

theorem gradedSize_nonneg (b : ℝ → ℝ) (x : ℝ) : 0 ≤ gradedSize b x :=
  (abs_nonneg _).trans (le_max_left _ _)

private theorem gradedSize_le {b : ℝ → ℝ} {x w C : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hC : 1 ≤ C)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet b j x| ≤ C * w ^ j) :
    gradedSize b x ≤ C * w := by
  have hC0 : 0 ≤ C := by linarith
  have hsq (j : ℕ) (hj : 2 ≤ j) (hj4 : j ≤ 4) :
      Real.sqrt |jet b j x| ≤ C * w := by
    have hj' : 1 ≤ j := by omega
    have hjw : w ^ j ≤ w ^ 2 := pow_le_pow_of_le_one hw hw1 hj
    have hCC : C ≤ C ^ 2 := by nlinarith
    have hbound := (hjet j hj' hj4).trans ((mul_le_mul_of_nonneg_left hjw hC0).trans
      (mul_le_mul_of_nonneg_right hCC (sq_nonneg w)))
    have hbound' : |jet b j x| ≤ (C * w) ^ 2 := by
      simpa only [mul_pow] using hbound
    exact (Real.sqrt_le_sqrt hbound').trans_eq (Real.sqrt_sq (mul_nonneg hC0 hw))
  have h1 : |jet b 1 x| ≤ C * w := by simpa using hjet 1 (by norm_num) (by norm_num)
  exact max_le h1 (max_le (hsq 2 (by norm_num) (by norm_num))
    (max_le (hsq 3 (by norm_num) (by norm_num)) (hsq 4 (by norm_num) (by norm_num))))

/-- The window `W_M` in normalized spatial coordinates. -/
def windowDomain (b : ℝ → ℝ) (M : ℝ) : Set Cartesian :=
  {x | |x 2| < M ∧ x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2}

/-- The rescaled left side of the window energy inequality in Appendix B. -/
def windowEnergy (b : ℝ → ℝ) (Tscaled : ℝ) (u : Cartesian → Cartesian) (M : ℝ) : ℝ≥0∞ :=
  let e := (Tscaled - b 0) / (3 * (b 0) ^ 2)
  ∫⁻ x in windowDomain b M, ENNReal.ofReal
    (∑ j : Fin 3, ∑ i : Fin 3,
      ((fderivWithin ℝ u (windowDomain b M) x) (EuclideanSpace.single j 1) i
        - if i = j then (if i = 2 then e else -(e / 2)) else 0) ^ 2)

def localSize (b : ℝ → ℝ) (Tscaled M : ℝ) : ℝ :=
  sSup {r | ∃ x, |x| < M ∧ r = (1 + |Tscaled / b x|) * gradedSize b x}

def screenedSize (b : ℝ → ℝ) (Tscaled μ M : ℝ) : ℝ :=
  sSup {r | ∃ x y, |y| < M + 201/100 ∧
    r = Real.exp (-μ * naturalDistance b x y / 4) *
      ((1 + |Tscaled / b x|) * gradedSize b x ^ 2)}

/-- Appendix B's window estimate after rescaling physical lengths by `ρ`.
Its premises express the radius band, `s₂,₄ ≤ 1`, and `4δ ≤ μ`. -/
def WindowEnergyEstimate (b : ℝ → ℝ) (Tscaled : ℝ) (u : Cartesian → Cartesian)
    (M μ Cenergy : ℝ) : Prop :=
  (∀ x, |x| < M → b x ∈ Icc (1 / 2) 2) →
  (∀ x, gradedSize b x ≤ 1) →
  (∀ x, 4 * |jet b 1 x| ≤ μ ∧ 4 * |jet b 2 x| ≤ μ) →
  windowEnergy b Tscaled u M ≤ ENNReal.ofReal (Cenergy *
    (M ^ 3 * localSize b Tscaled M ^ 2 +
      (M + 3) * μ⁻¹ * screenedSize b Tscaled μ M ^ 2))

private theorem localSize_bounds {b : ℝ → ℝ} {Tscaled M C u : ℝ} (hM : 0 < M)
    (hT : ∀ x, 0 < Tscaled / b x ∧ Tscaled / b x < 3 / 2)
    (hsize : ∀ x, |x| < M → gradedSize b x ≤ C * u) :
    0 ≤ localSize b Tscaled M ∧ localSize b Tscaled M ≤ (5/2) * C * u := by
  have point (x : ℝ) (hx : |x| < M) :
      (1 + |Tscaled / b x|) * gradedSize b x ≤ (5/2) * C * u := by
    have hcoeff : 1 + |Tscaled / b x| ≤ 5/2 := by
      rw [abs_of_pos (hT x).1]
      linarith [(hT x).2]
    calc
      _ ≤ (5/2) * gradedSize b x :=
        mul_le_mul_of_nonneg_right hcoeff (gradedSize_nonneg _ _)
      _ ≤ (5/2) * C * u := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsize _ hx) (by norm_num)
  have hm0 : |(0 : ℝ)| < M := by simpa using hM
  have hnonempty : {r | ∃ x, |x| < M ∧
      r = (1 + |Tscaled / b x|) * gradedSize b x}.Nonempty :=
    ⟨_, 0, hm0, rfl⟩
  have hbdd : BddAbove {r | ∃ x, |x| < M ∧
      r = (1 + |Tscaled / b x|) * gradedSize b x} := by
    refine ⟨(5/2) * C * u, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact point x hx
  constructor
  · have h0 : 0 ≤ (1 + |Tscaled / b 0|) * gradedSize b 0 :=
      mul_nonneg (by positivity) (gradedSize_nonneg b 0)
    exact h0.trans (le_csSup hbdd ⟨0, hm0, rfl⟩)
  · exact csSup_le hnonempty (by
      rintro r ⟨x, hx, rfl⟩
      exact point x hx)

private theorem screenedSize_bounds {b : ℝ → ℝ} {Tscaled μ M C u : ℝ} (hM : 0 < M)
    (hC : 0 ≤ C)
    (hT : ∀ x, 0 < Tscaled / b x ∧ Tscaled / b x < 3 / 2)
    {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsize : ∀ x, gradedSize b x ≤ C * w x)
    (hscreen : ∀ x y, Real.exp (-μ * naturalDistance b x y / 4) * w x ^ 2 ≤ w y ^ 2)
    (hlocal : ∀ y, |y| < M + 201/100 → w y ≤ 2 * u) (hu : 0 ≤ u) :
    0 ≤ screenedSize b Tscaled μ M ∧ screenedSize b Tscaled μ M ≤ 10 * C ^ 2 * u ^ 2 := by
  have point (x y : ℝ) (hy : |y| < M + 201/100) :
      Real.exp (-μ * naturalDistance b x y / 4) * ((1 + |Tscaled / b x|) * gradedSize b x ^ 2)
        ≤ 10 * C ^ 2 * u ^ 2 := by
    have hcoeff : 1 + |Tscaled / b x| ≤ 5/2 := by
      rw [abs_of_pos (hT x).1]
      linarith [(hT x).2]
    have hsizesq := (sq_le_sq₀ (gradedSize_nonneg b x) (mul_nonneg hC (hw x))).mpr (hsize x)
    have hwsq := (sq_le_sq₀ (hw y) (by positivity : 0 ≤ 2 * u)).mpr (hlocal y hy)
    calc
      _ ≤ Real.exp (-μ * naturalDistance b x y / 4) * ((5/2) * (C * w x) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hsizesq
          (sq_nonneg _) (by norm_num)) (Real.exp_nonneg _)
      _ = ((5/2) * C ^ 2) * (Real.exp (-μ * naturalDistance b x y / 4) * w x ^ 2) := by ring
      _ ≤ ((5/2) * C ^ 2) * w y ^ 2 :=
        mul_le_mul_of_nonneg_left (hscreen x y) (by positivity)
      _ ≤ ((5/2) * C ^ 2) * (2 * u) ^ 2 :=
        mul_le_mul_of_nonneg_left hwsq (by positivity)
      _ = _ := by ring
  have hm0 : |(0 : ℝ)| < M + 201/100 := by rw [abs_zero]; linarith
  have hnonempty : {r | ∃ x y, |y| < M + 201/100 ∧
      r = Real.exp (-μ * naturalDistance b x y / 4) *
        ((1 + |Tscaled / b x|) * gradedSize b x ^ 2)}.Nonempty :=
    ⟨_, 0, 0, hm0, rfl⟩
  have hbdd : BddAbove {r | ∃ x y, |y| < M + 201/100 ∧
      r = Real.exp (-μ * naturalDistance b x y / 4) *
        ((1 + |Tscaled / b x|) * gradedSize b x ^ 2)} := by
    refine ⟨10 * C ^ 2 * u ^ 2, ?_⟩
    rintro r ⟨x, y, hy, rfl⟩
    exact point x y hy
  constructor
  · have h0 : 0 ≤ Real.exp (-μ * naturalDistance b 0 0 / 4) *
        ((1 + |Tscaled / b 0|) * gradedSize b 0 ^ 2) := by positivity
    exact h0.trans (le_csSup hbdd ⟨0, 0, hm0, rfl⟩)
  · exact csSup_le hnonempty (by
      rintro r ⟨x, y, hy, rfl⟩
      exact point x y hy)

/-- Normalized strain bound from local first-order and screened second-order envelopes. -/
theorem absorb_energy {M μ Cenergy C u E : ℝ}
    (hM : 2 ≤ M) (hμ : 0 < μ) (hCenergy : 0 ≤ Cenergy) (hC : 0 ≤ C)
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    {ψ ℰ : ℝ}
    (hψ : 0 ≤ ψ ∧ ψ ≤ 5 * C * u)
    (hℰ : 0 ≤ ℰ ∧ ℰ ≤ 10 * C ^ 2 * u ^ 2)
    (henergy : E ≤ Cenergy * (M ^ 3 * ψ ^ 2 + (M + 3) * μ⁻¹ * ℰ ^ 2)) :
    E ≤ (Cenergy * (25 * C ^ 2 + 100 * C ^ 4 * μ⁻¹)) * M ^ 3 * u ^ 2 := by
  have hm0 : 0 ≤ M := by linarith
  have hM3 : M + 3 ≤ M ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ M - 2 by linarith),
      mul_nonneg (show 0 ≤ M + 1 by linarith) (show 0 ≤ 2 * M - 3 by linarith)]
  have hψ2 : ψ ^ 2 ≤ (5 * C * u) ^ 2 :=
    (sq_le_sq₀ hψ.1 (by positivity)).mpr hψ.2
  have hℰ2 : ℰ ^ 2 ≤ (10 * C ^ 2 * u ^ 2) ^ 2 :=
    (sq_le_sq₀ hℰ.1 (by positivity)).mpr hℰ.2
  have hu4 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu hu1 (by norm_num)
  calc
    _ ≤ Cenergy * (M ^ 3 * ψ ^ 2 + (M + 3) * μ⁻¹ * ℰ ^ 2) := henergy
    _ ≤ Cenergy * (M ^ 3 * (5 * C * u) ^ 2 +
        M ^ 3 * μ⁻¹ * (10 * C ^ 2 * u ^ 2) ^ 2) := by
      gcongr
    _ = Cenergy * (M ^ 3 * (25 * C ^ 2 * u ^ 2) +
        (M ^ 3 * μ⁻¹ * (100 * C ^ 4)) * u ^ 4) := by ring
    _ ≤ Cenergy * (M ^ 3 * (25 * C ^ 2 * u ^ 2) +
        (M ^ 3 * μ⁻¹ * (100 * C ^ 4)) * u ^ 2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The radius band, four derivative bounds, fourth-order Hölder modulus,
and strain estimate of Lemma F.3. The separate Appendix B energy result is
supplied through its normalized statement `WindowEnergyEstimate`. The
constants are independent of the positive reference radius and the slice. -/
theorem result_of_windowEnergy {α ω μ C C₄ Cenergy : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hω : 0 < ω) (hω1 : ω < 1)
    (hμ : 0 < μ) (hC : 1 ≤ C) (hC₄ : 0 ≤ C₄) (henergyC : 0 ≤ Cenergy) :
    ∃ CD ≥ (3 : ℝ), ∃ KE > (0 : ℝ), ∃ A₀ > (0 : ℝ),
      ∀ (h : ℝ → ℝ) (u : Cartesian → Cartesian) (A Z ρ M T : ℝ),
      let b := radiusFrame h Z ρ
      let w := fun z => envelope A ω (h z)
      let wρ := envelope A ω ρ
      let εD := CD * wρ
      ContDiff ℝ 4 h → (∀ z, 0 < h z) → 0 < A → A ≤ A₀ → 0 < ρ →
      (∀ z, 0 < T / h z ∧ T / h z < 3/2) →
      (∀ z, |jet h 1 z| ≤ w z) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ C * w z ^ j) →
      (∀ x y, naturalDistance h x y ≤ 1 →
        |jet h 4 x - jet h 4 y| ≤ C₄ * w x ^ (4 + α) * naturalDistance h x y ^ α) →
      b 0 ∈ Icc (3/4 : ℝ) (5/4) → 2 ≤ M → (M + 3) * wρ ≤ 1/8 →
      WindowEnergyEstimate b (T / ρ) u M μ Cenergy →
      (∀ x, |x| ≤ M → b x ∈ Icc (1/2 : ℝ) 2) ∧
      (∀ x, |x| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ εD ^ j) ∧
      (∀ x y, |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
        |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ εD ^ (4 + α) * |x - y| ^ α) ∧
      windowEnergy b (T / ρ) u M ≤ ENNReal.ofReal (KE * M ^ 3 * εD ^ 2) := by
  let J : ℝ := 32 * (C + C₄ + 1)
  let CD : ℝ := 112 * J + 3
  let KE : ℝ := Cenergy * (25 * C ^ 2 + 100 * C ^ 4 * μ⁻¹) + 1
  let A₀ : ℝ := min 1 (min (1/C) (min (μ/(4*C)) (μ/(8*ω))))
  have hCpos : 0 < C := by linarith
  have hJ : 0 < J := by dsimp [J]; linarith
  have hCD : 3 ≤ CD := by dsimp [CD]; linarith
  have hKE : 0 < KE := by dsimp [KE]; positivity
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  refine ⟨CD, hCD, KE, hKE, A₀, hA₀, ?_⟩
  intro h u A Z ρ M T
  dsimp only
  intro hh hpos hA hsmall hρ hT hfirst hjet hmod hcenter hM hwidth henergy
  let b := radiusFrame h Z ρ
  let w := fun x => envelope A ω (ρ * b x)
  let wρ := envelope A ω ρ
  let εD := CD * wρ
  have hA1 : A ≤ 1 := hsmall.trans (min_le_left _ _)
  have hA' : A ≤ min (1/C) (min (μ/(4*C)) (μ/(8*ω))) :=
    hsmall.trans (min_le_right _ _)
  have hAC : C * A ≤ 1 := by
    have h := hA'.trans (min_le_left _ _)
    have hh := (le_div_iff₀ hCpos).1 h
    simpa only [mul_comm] using hh
  have hAμ : A ≤ μ/(4*C) := hA'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAω : 8 * ω * A ≤ μ := by
    have h := hA'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (show 0 < 8*ω by positivity)).1 h
    nlinarith
  have hb : ContDiff ℝ 4 b := frame_smooth hh
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hbd : Differentiable ℝ b := hb1.differentiable (by norm_num)
  have hbpos (x : ℝ) : 0 < b x := div_pos (hpos _) hρ
  have hρb (x : ℝ) : ρ * b x = h (Z + ρ*x) := (frame_height hρ x).symm
  have hw (x : ℝ) : 0 ≤ w x := envelope_nonneg hA.le (mul_nonneg hρ.le (hbpos x).le)
  have hwA (x : ℝ) : w x ≤ A :=
    envelope_le_scale hA.le hω.le (mul_nonneg hρ.le (hbpos x).le)
  have hwρ : 0 < wρ := envelope_pos hA hρ
  have hwρ1 : wρ ≤ 1 := (envelope_le_scale hA.le hω.le hρ.le).trans hA1
  have hbase (x : ℝ) (hx : b x ≤ 2) :
      w x ≤ (2 : ℝ)^ω * wρ :=
    envelope_le_double hA.le hω.le hρ.le (mul_nonneg hρ.le (hbpos x).le)
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hx hρ.le)
  have hpow : (2 : ℝ)^ω ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hω1.le
  have hbjet (x : ℝ) (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      |jet b j x| ≤ C * w x ^ j := by
    rw [frame_jet hh hρ j hj hj4 x]
    simpa only [w, hρb] using hjet (Z + ρ*x) j hj hj4
  have hbslope (x : ℝ) : |deriv b x| ≤ w x := by
    rw [← jet_one b, frame_jet hh hρ 1 (by norm_num) (by norm_num) x]
    simpa only [w, hρb] using hfirst (Z + ρ*x)
  have hband (x : ℝ) (hx : |x| ≤ M + 3) : b x ∈ Icc (1/2 : ℝ) 2 := by
    have h := FrameBand.sliceBand (fun y => (hbd y).hasDerivAt) hcenter hwρ.le hω1 hwidth
      (fun y _ hy => (hbslope y).trans (hbase y hy.2)) hx
    exact ⟨h.1.le, h.2.le⟩
  have hlocw (x : ℝ) (hx : |x| ≤ M + 3) : w x ≤ 2 * wρ :=
    (hbase x (hband x hx).2).trans (mul_le_mul_of_nonneg_right hpow hwρ.le)
  have hsize (x : ℝ) : gradedSize b x ≤ C * w x :=
    gradedSize_le (hw x) ((hwA x).trans hA1) hC (fun j hj hj4 => hbjet x j hj hj4)
  have hT' (x : ℝ) : 0 < (T/ρ)/b x ∧ (T/ρ)/b x < 3/2 := by
    rw [div_div, hρb]
    exact hT _
  have hscreen (x y : ℝ) :
      Real.exp (-μ * naturalDistance b x y / 4) * w x ^ 2 ≤ w y ^ 2 :=
    FrameWeight.screened_envelope hb1 hbpos (fun x => (hbslope x).trans (hwA x))
      hρ hω.le hA.le hAω x y
  have hψ := localSize_bounds (show 0 < M by linarith) hT'
    (fun x hx => (hsize x).trans (mul_le_mul_of_nonneg_left
      (hlocw x (by linarith)) hCpos.le))
  have hψ' : 0 ≤ localSize b (T/ρ) M ∧ localSize b (T/ρ) M ≤ 5 * C * wρ :=
    ⟨hψ.1, by linarith [hψ.2]⟩
  -- The same cap hypotheses used in Appendix B hold uniformly on this slice.
  have hsizeOne (x : ℝ) : gradedSize b x ≤ 1 :=
    (hsize x).trans ((mul_le_mul_of_nonneg_left (hwA x) hCpos.le).trans hAC)
  have hAμ' : 4 * C * A ≤ μ := by
    have hh := (le_div_iff₀ (show 0 < 4*C by positivity)).1 hAμ
    nlinarith
  have hsmallJet (x : ℝ) : 4 * |jet b 1 x| ≤ μ ∧ 4 * |jet b 2 x| ≤ μ := by
    constructor
    · rw [jet_one]
      have h : 4 * A ≤ 4 * C * A :=
        calc
          _ = 4 * (1 : ℝ) * A := by ring
          _ ≤ _ := by gcongr
      exact (mul_le_mul_of_nonneg_left ((hbslope x).trans (hwA x)) (by norm_num)).trans
        (h.trans hAμ')
    · have h : w x ^ 2 ≤ A := (by nlinarith [hw x, (hwA x).trans hA1, hwA x])
      exact (by
        calc
          4 * |jet b 2 x| ≤ 4 * (C * w x ^ 2) :=
            mul_le_mul_of_nonneg_left (hbjet x 2 (by norm_num) (by norm_num)) (by norm_num)
          _ ≤ 4 * C * A := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hCpos.le) (by norm_num)
          _ ≤ μ := hAμ')
  have hscreenB := screenedSize_bounds (show 0 < M by linarith) hCpos.le hT' hw hsize
    hscreen (fun y hy => hlocw y (by linarith)) hwρ.le
  have henergy' := henergy (fun x hx => hband x (by linarith)) hsizeOne hsmallJet
  have henergyFinal := absorb_energy hM hμ henergyC hCpos.le hwρ.le hwρ1 hψ' hscreenB le_rfl
  change (∀ x, |x| ≤ M → b x ∈ Icc (1/2 : ℝ) 2) ∧ _ ∧ _ ∧
    windowEnergy b (T/ρ) u M ≤ ENNReal.ofReal (KE * M ^ 3 * εD ^ 2)
  refine ⟨fun x hx => hband x (by linarith), ?_, ?_, ?_⟩
  · intro x hx j hj hj4
    have hbx := hband x (by linarith)
    have hu0 : 0 ≤ wρ := hwρ.le
    have hbound := (hbjet x j hj hj4).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hw x) (hlocw x (by linarith)) j) hCpos.le
    have hp : (1/2 : ℝ) ^ (j - 1) ≤ b x ^ (j - 1) :=
      pow_le_pow_left₀ (by norm_num) hbx.1 _
    rw [jet, abs_mul, abs_of_pos (pow_pos (hbpos x) _), mul_comm] at hbound
    have hhalf : (1/8 : ℝ) ≤ b x ^ (j - 1) := by
      refine le_trans ?_ hp
      calc
        (1/8 : ℝ) = (1/2 : ℝ)^3 := by norm_num
        _ ≤ (1/2 : ℝ)^(j-1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hscaled : (1/8 : ℝ) * |iteratedDeriv j b x| ≤ C * (2 * wρ) ^ j := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)).trans hbound
    have hCexp : 128 * C ≤ CD ^ j := by
      have hCD1 : 1 ≤ CD := by linarith
      calc
        128 * C ≤ CD := by dsimp [CD, J]; linarith
        _ = CD ^ 1 := by rw [pow_one]
        _ ≤ CD ^ j := pow_le_pow_right₀ hCD1 hj
    have h2exp : (2 : ℝ) ^ j ≤ 16 := by
      exact (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj4).trans_eq (by norm_num)
    have hcoeff : 8 * C * (2 : ℝ) ^ j ≤ 128 * C := by nlinarith
    rw [mul_pow]
    calc
      |iteratedDeriv j b x| ≤ (8 * C * (2 : ℝ) ^ j) * wρ ^ j := by
        rw [mul_pow] at hscaled
        nlinarith
      _ ≤ (128 * C) * wρ ^ j := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hu0 _)
      _ ≤ CD ^ j * wρ ^ j := mul_le_mul_of_nonneg_right hCexp (pow_nonneg hu0 _)
  · intro x y hx hy hxy
    have hx' : x ∈ Icc (-M) M := abs_le.mp hx
    have hy' : y ∈ Icc (-M) M := abs_le.mp hy
    have hbLower (z : ℝ) (hz : z ∈ Icc (-M) M) : (1/2 : ℝ) ≤ b z :=
      (hband z (by have hz' := abs_le.mpr hz; linarith)).1
    have hLip (v : ℝ) (hv : v ∈ Icc (-M) M) (z : ℝ) (hz : z ∈ Icc (-M) M) :
        |b v - b z| ≤ 2 * wρ * |v-z| := by
      have H := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (hbd r).hasDerivAt.hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          exact (hbslope r).trans (hlocw r (by have hr' := abs_le.mpr hr; linarith)))
        hz hv
      simpa only [Real.norm_eq_abs] using H
    have hjet4 (z : ℝ) (hz : z ∈ Icc (-M) M) :
        |jet b 4 z| ≤ J * wρ ^ 4 := by
      have hz' := abs_le.mpr hz
      have hh := (hbjet z 4 (by norm_num) (by norm_num)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hw z) (hlocw z (by linarith)) 4) hCpos.le)
      rw [mul_pow] at hh
      refine hh.trans ?_
      dsimp [J]
      have hcoeff : C * (2 : ℝ)^4 ≤ 32 * (C + C₄ + 1) := by norm_num; linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hwρ.le 4)]
    have h4mod (v : ℝ) (hv : v ∈ Icc (-M) M) (z : ℝ) (_hz : z ∈ Icc (-M) M)
        (hd : naturalDistance b v z ≤ 1) :
        |jet b 4 v - jet b 4 z| ≤ J * wρ ^ (4+α) * naturalDistance b v z ^ α := by
      have hd' : naturalDistance h (Z+ρ*v) (Z+ρ*z) ≤ 1 := by
        rw [← frame_distance (h := h) (Z := Z) (ρ := ρ) v z]; exact hd
      have hmd := hmod (Z+ρ*v) (Z+ρ*z) hd'
      rw [← frame_distance (h := h) (Z := Z) (ρ := ρ) v z, ← hρb] at hmd
      rw [frame_jet hh hρ 4 (by norm_num) (by norm_num) v,
        frame_jet hh hρ 4 (by norm_num) (by norm_num) z]
      refine hmd.trans ?_
      have hv' := abs_le.mpr hv
      have hwp := Real.rpow_le_rpow (hw v) (hlocw v (by linarith)) (show 0 ≤ 4 + α by linarith)
      have h2 : (2 : ℝ)^(4+α) ≤ 32 := by
        have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show 4+α ≤ (5 : ℝ) by linarith)
        have hfive : (2 : ℝ) ^ (5 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast (2 : ℝ) 5
        exact (hh.trans_eq hfive).trans_eq (by norm_num)
      have hpow' : w v ^ (4+α) ≤ 32 * wρ ^ (4+α) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hwρ.le] at hwp
        exact hwp.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      calc
        _ ≤ C₄ * (32 * wρ ^ (4+α)) * naturalDistance b v z ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hC₄)
            (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          have hc : C₄ * 32 ≤ J := by dsimp [J]; linarith
          exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hwρ.le _)
    have hholder := FrameHolder.fourth_derivative_holder
      hJ.le hwρ hwρ1 hα hα1 hx' hy' hxy hbLower hLip hjet4
      (fun v z => abs_nonneg _) (fun v hv z hz => FrameHolder.natural_distance_le hbLower hv hz)
      h4mod
    have hrecover (z : ℝ) : (b z)⁻¹ ^ 3 * jet b 4 z = iteratedDeriv 4 b z := by
      change (b z)⁻¹ ^ 3 * ((b z) ^ 3 * iteratedDeriv 4 b z) = iteratedDeriv 4 b z
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hbpos z).ne'), one_mul]
    rw [hrecover x, hrecover y] at hholder
    refine hholder.trans ?_
    rw [Real.mul_rpow (by linarith : 0 ≤ CD) hwρ.le]
    have hcd : 112 * J ≤ CD ^ (4+α) := by
      exact (show 112 * J ≤ CD by dsimp [CD]; linarith).trans <|
        Real.self_le_rpow_of_one_le (show 1 ≤ CD by linarith) (by linarith)
    gcongr
  · refine henergy'.trans (ENNReal.ofReal_le_ofReal (henergyFinal.trans ?_))
    change _ ≤ KE * M ^ 3 * (CD * wρ) ^ 2
    rw [mul_pow]
    have hcd : wρ ^ 2 ≤ CD ^ 2 * wρ ^ 2 := by
      have hc : 1 ≤ CD ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg wρ)]
    have hke : Cenergy * (25 * C ^ 2 + 100 * C ^ 4 * μ⁻¹) ≤ KE := by
      dsimp [KE]
      linarith
    gcongr


end

end DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
