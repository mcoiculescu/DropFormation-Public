import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The frozen Fourier evolution used in Lemma 7.3

For a single Fourier mode on the circle, the operator
`-a |D| + b ∂z` acts by the complex scalar below. The integrating-factor
formula solves that mode, with uniqueness on a closed time interval.
-/

open Set MeasureTheory Filter
open scoped Topology

attribute [local instance 1500] NormedSpace.complexToReal

namespace DropFormation.Manuscript.S07.Lemma03FrozenMode

/-- The physical angular frequency of mode `k` on the circle of length `L`. -/
noncomputable def waveNumber (L : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / L

/-- The symbol of the frozen operator. -/
noncomputable def frozenSymbol (L a b : ℝ) (k : ℤ) : ℂ :=
  ((-a * |waveNumber L k| : ℝ) : ℂ) + Complex.I * ((b * waveNumber L k : ℝ) : ℂ)

/-- The exponential Fourier multiplier at elapsed time `t`. -/
noncomputable def multiplier (z : ℂ) (t : ℝ) : ℂ := Complex.exp (z * (t : ℂ))

theorem norm_frozen_multiplier (L a b : ℝ) (k : ℤ) (t : ℝ) :
    ‖multiplier (frozenSymbol L a b k) t‖ =
      Real.exp (-a * |waveNumber L k| * t) := by
  rw [multiplier, Complex.norm_exp]
  congr 1
  simp [frozenSymbol, Complex.mul_re]

/-- On a high annulus the modal multiplier decays at a dyadic rate. -/
theorem norm_frozen_multiplier_le_on_annulus {L a b t : ℝ} {k : ℤ} {j : ℕ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hk : (2 : ℝ) ^ j ≤ |waveNumber L k|) :
    ‖multiplier (frozenSymbol L a b k) t‖ ≤ Real.exp (-(a * 2 ^ j * t)) := by
  rw [norm_frozen_multiplier]
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) ht))

@[simp]
theorem multiplier_zero (z : ℂ) : multiplier z 0 = 1 := by simp [multiplier]

theorem multiplier_add (z : ℂ) (t r : ℝ) :
    multiplier z (t + r) = multiplier z t * multiplier z r := by
  simp [multiplier, mul_add, Complex.exp_add]

theorem multiplier_neg_left (z : ℂ) (t : ℝ) :
    multiplier z t * multiplier (-z) t = 1 := by
  rw [multiplier, multiplier, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

theorem hasDerivAt_multiplier (z : ℂ) (t : ℝ) :
    HasDerivAt (multiplier z) (z * multiplier z t) t := by
  have h := (Complex.hasDerivAt_exp (z * (t : ℂ))).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul z)
  change HasDerivAt (fun r : ℝ => Complex.exp (z * (r : ℂ)))
    (z * Complex.exp (z * (t : ℂ))) t
  simpa only [Function.comp_apply, id_eq, mul_one, mul_comm] using h.comp_ofReal

/-- Integrating-factor formula for the frozen inhomogeneous mode. -/
noncomputable def modeSolution (z x : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  multiplier z t * (x + ∫ r in (0 : ℝ)..t, multiplier (-z) r * f r)

@[simp]
theorem modeSolution_zero (z x : ℂ) (f : ℝ → ℂ) :
    modeSolution z x f 0 = x := by simp [modeSolution]

theorem modeSolution_duhamel (z x : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    modeSolution z x f t =
      multiplier z t * x + ∫ r in (0 : ℝ)..t, multiplier z (t - r) * f r := by
  rw [modeSolution, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change multiplier z t * (multiplier (-z) r * f r) = multiplier z (t - r) * f r
  rw [← mul_assoc]
  congr 1
  rw [multiplier, multiplier, multiplier, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasDerivAt_modeSolution (z x : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (modeSolution z x f) (z * modeSolution z x f t + f t) t := by
  let g := fun r => multiplier (-z) r * f r
  have hg : Continuous g := by
    unfold g multiplier
    fun_prop
  have hInt := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable (0 : ℝ) t) hg.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt
  have hAlg : z * multiplier z t * (x + ∫ r in (0 : ℝ)..t, g r) + multiplier z t * g t =
      z * modeSolution z x f t + f t := by
    simp [modeSolution, g, ← mul_assoc, multiplier_neg_left]
  rw [← hAlg]
  exact (hasDerivAt_multiplier z t).mul (hInt.const_add x)

/-- Uniqueness on a finite interval for the inhomogeneous complex mode. -/
theorem mode_unique_on (z : ℂ) {f u v : ℝ → ℂ} {T : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (z * u t + f t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (z * v t + f t) (Icc 0 T) t)
    (h0 : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  let w := fun r => multiplier (-z) r * (u r - v r)
  have hw (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt w 0 (Icc 0 T) r := by
    have hAlg : -z * multiplier (-z) r * (u r - v r) +
        multiplier (-z) r * ((z * u r + f r) - (z * v r + f r)) = 0 := by ring
    rw [← hAlg]
    exact ((hasDerivAt_multiplier (-z) r).hasDerivWithinAt).mul ((hu r hr).sub (hv r hr))
  intro t ht
  have hcont : ContinuousOn w (Icc 0 t) := fun r hr =>
    ((hw r ⟨hr.1, hr.2.trans ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_right ht.2)
  have hder (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt w 0 r :=
    (hw r ⟨hr.1.le, (hr.2.trans_le ht.2).le⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hder
    (continuous_const.intervalIntegrable 0 t)
  have hw0 : w 0 = 0 := by simp [w, h0]
  have hwt : w t = 0 := by
    simpa only [intervalIntegral.integral_zero, hw0, sub_zero] using h.symm
  have hnonzero : multiplier (-z) t ≠ 0 := Complex.exp_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hwt).resolve_left hnonzero)

end DropFormation.Manuscript.S07.Lemma03FrozenMode
