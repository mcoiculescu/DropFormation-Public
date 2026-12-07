import DropFormation.Manuscript.AppB.Lemma01SideChart
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Normal and area in the positive meridian chart

The positive square-root graph gives the same outward normal as the radial
wall. Its area times the angular Jacobian is the polar wall area density
with respect to the ordinary angular coordinate.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SideTractionChart

open MeasureTheory Set Lemma01SideChart Lemma01PolarAverage
open Lemma01OrthogonalAction (angleHaar)

noncomputable section

theorem hasDerivAt_sideGraph_transverse {h : ℝ → ℝ} {y z : ℝ} (hRad : 0 < h z ^ 2 - y ^ 2) :
    HasDerivAt (fun v => sideGraph h v z) (-y / sideGraph h y z) y := by
  have hPower : HasDerivAt (fun v : ℝ => v ^ 2) (2 * y) y := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (hasDerivAt_id y).fun_pow 2
  have hD : HasDerivAt (fun v : ℝ => h z ^ 2 - v ^ 2) (-(2 * y)) y :=
    hPower.const_sub (h z ^ 2)
  apply (hD.sqrt hRad.ne').congr_deriv
  change -(2 * y) / (2 * sideGraph h y z) = -y / sideGraph h y z
  rw [← mul_neg, mul_div_mul_left _ _ two_ne_zero]

theorem hasDerivAt_sideGraph_axial {h : ℝ → ℝ} {y z : ℝ} (hh : DifferentiableAt ℝ h z)
    (hRad : 0 < h z ^ 2 - y ^ 2) :
    HasDerivAt (sideGraph h y) (h z * deriv h z / sideGraph h y z) z := by
  have hPower : HasDerivAt (fun t => h t ^ 2) (2 * h z * deriv h z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh.hasDerivAt.fun_pow 2
  apply ((hPower.sub_const (y ^ 2)).sqrt hRad.ne').congr_deriv
  change 2 * h z * deriv h z / (2 * sideGraph h y z) = h z * deriv h z / sideGraph h y z
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Surface area per unit transverse and axial coordinate in the side chart. -/
def sideAreaFactor (h : ℝ → ℝ) (y z : ℝ) : ℝ :=
  Real.sqrt (1 + deriv (fun v => sideGraph h v z) y ^ 2 + deriv (sideGraph h y) z ^ 2)

theorem sideAreaFactor_eq {h : ℝ → ℝ} {y z : ℝ} (hh : DifferentiableAt ℝ h z) (hPos : 0 < h z)
    (hRad : 0 < h z ^ 2 - y ^ 2) :
    sideAreaFactor h y z = h z * Real.sqrt (1 + deriv h z ^ 2) / sideGraph h y z := by
  have hx : 0 < sideGraph h y z := Real.sqrt_pos.mpr hRad
  have hs : sideGraph h y z ^ 2 = h z ^ 2 - y ^ 2 := Real.sq_sqrt hRad.le
  have hSlope : 0 ≤ 1 + deriv h z ^ 2 := by positivity
  rw [sideAreaFactor, (hasDerivAt_sideGraph_transverse hRad).deriv,
    (hasDerivAt_sideGraph_axial hh hRad).deriv]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg hPos.le (Real.sqrt_nonneg _)) hx.le)).mp
  rw [Real.sq_sqrt (by positivity)]
  simp only [div_pow, neg_sq, mul_pow, Real.sq_sqrt hSlope]
  field_simp [hx.ne']
  nlinarith only [hs]

theorem sideAreaFactor_mul_sideGraph {h : ℝ → ℝ} {y z : ℝ} (hh : DifferentiableAt ℝ h z)
    (hPos : 0 < h z) (hRad : 0 < h z ^ 2 - y ^ 2) :
    sideAreaFactor h y z * sideGraph h y z = h z * Real.sqrt (1 + deriv h z ^ 2) := by
  have hx : sideGraph h y z ≠ 0 := (Real.sqrt_pos.mpr hRad).ne'
  rw [sideAreaFactor_eq hh hPos hRad, div_mul_cancel₀ _ hx]

/-- The outward unit normal for the fluid below the positive side chart. -/
def sideUnitNormal (h : ℝ → ℝ) (y z : ℝ) : Cartesian :=
  let A := sideAreaFactor h y z
  WithLp.toLp 2 ![1 / A, -deriv (fun v => sideGraph h v z) y / A, -deriv (sideGraph h y) z / A]

theorem sideUnitNormal_eq_radial {h : ℝ → ℝ} {y z : ℝ} (hh : DifferentiableAt ℝ h z)
    (hPos : 0 < h z) (hRad : 0 < h z ^ 2 - y ^ 2) :
    sideUnitNormal h y z = WithLp.toLp 2 ![
      sideGraph h y z / h z / Real.sqrt (1 + deriv h z ^ 2),
      y / h z / Real.sqrt (1 + deriv h z ^ 2),
      -deriv h z / Real.sqrt (1 + deriv h z ^ 2)] := by
  have hx : 0 < sideGraph h y z := Real.sqrt_pos.mpr hRad
  have hw : 0 < Real.sqrt (1 + deriv h z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold sideUnitNormal
  rw [sideAreaFactor_eq hh hPos hRad, (hasDerivAt_sideGraph_transverse hRad).deriv,
    (hasDerivAt_sideGraph_axial hh hRad).deriv]
  ext i
  fin_cases i <;> field_simp [hx.ne', hw.ne', hPos.ne']

/-- The side chart gives the same normal as the physical periodic wall. -/
theorem sideUnitNormal_eq_outwardNormal {L : ℝ} {h : AddCircle L → ℝ} {y z : ℝ}
    (hh : DifferentiableAt ℝ (liftCircle L h) z) (hPos : 0 < liftCircle L h z)
    (hRad : 0 < liftCircle L h z ^ 2 - y ^ 2) :
    sideUnitNormal (liftCircle L h) y z =
      outwardNormal h (WithLp.toLp 2 ![sideGraph (liftCircle L h) y z, y]) z :=
  sideUnitNormal_eq_radial hh hPos hRad

private theorem radicand_angle (r θ : ℝ) : r ^ 2 - (r * Real.sin θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
  calc
    _ = r ^ 2 * (1 - Real.sin θ ^ 2) := by ring
    _ = r ^ 2 * Real.cos θ ^ 2 := by rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq θ]]
    _ = _ := by ring

private theorem radicand_pos_at_angle {h : ℝ → ℝ} {z θ : ℝ} (hh : 0 < h z)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < h z ^ 2 - (h z * Real.sin θ) ^ 2 := by
  rw [radicand_angle]
  exact pow_pos (mul_pos hh (Real.cos_pos_of_mem_Ioo hθ)) 2

theorem sideGraph_at_angle {h : ℝ → ℝ} {z θ : ℝ} (hh : 0 < h z)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sideGraph h (h z * Real.sin θ) z = h z * Real.cos θ := by
  rw [sideGraph, radicand_angle, Real.sqrt_sq (mul_pos hh (Real.cos_pos_of_mem_Ioo hθ)).le]

theorem wallPoint_eq_sideChart_of_angle {h : ℝ → ℝ} {z θ : ℝ} (hh : 0 < h z)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    wallPoint h (θ : Real.Angle) z =
      WithLp.toLp 2 ![sideGraph h (h z * Real.sin θ) z, h z * Real.sin θ, z] := by
  rw [wallPoint_eq, Real.Angle.cos_coe, Real.Angle.sin_coe, sideGraph_at_angle hh hθ]

theorem sideUnitNormal_at_angle {h : ℝ → ℝ} {z θ : ℝ} (hh : DifferentiableAt ℝ h z)
    (hPos : 0 < h z) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sideUnitNormal h (h z * Real.sin θ) z = WithLp.toLp 2 ![
      Real.cos θ / Real.sqrt (1 + deriv h z ^ 2),
      Real.sin θ / Real.sqrt (1 + deriv h z ^ 2),
      -deriv h z / Real.sqrt (1 + deriv h z ^ 2)] := by
  rw [sideUnitNormal_eq_radial hh hPos (radicand_pos_at_angle hPos hθ), sideGraph_at_angle hPos hθ,
    mul_div_cancel_left₀ _ hPos.ne', mul_div_cancel_left₀ _ hPos.ne']

/-- The angular change of variable has Jacobian equal to the positive graph coordinate. -/
theorem hasDerivAt_angleToSide {h : ℝ → ℝ} {z θ : ℝ} (hh : 0 < h z)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t => h z * Real.sin t) (sideGraph h (h z * Real.sin θ) z) θ := by
  rw [sideGraph_at_angle hh hθ]
  exact (Real.hasDerivAt_sin θ).const_mul (h z)

/-- The graph area integral is the polar area integral on any real angular subarc of the patch. -/
theorem integral_sideArea_eq_angle {h : ℝ → ℝ} {z a b : ℝ} (hh : DifferentiableAt ℝ h z)
    (hPos : 0 < h z) (hArc : Icc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (f : ℝ → ℝ) :
    (∫ y in (fun θ => h z * Real.sin θ) '' Icc a b, f y * sideAreaFactor h y z) =
      ∫ θ in Icc a b, f (h z * Real.sin θ) * (h z * Real.sqrt (1 + deriv h z ^ 2)) := by
  let G (θ : ℝ) := h z * Real.sin θ
  have hMono : StrictMonoOn G (Icc a b) := by
    intro u hu v hv huv
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
      (Ioo_subset_Icc_self (hArc hu)) (Ioo_subset_Icc_self (hArc hv)) huv) hPos
  have hD : ∀ θ ∈ Icc a b, HasDerivWithinAt G (sideGraph h (G θ) z) (Icc a b) θ :=
    fun θ hθ => (hasDerivAt_angleToSide hPos (hArc hθ)).hasDerivWithinAt
  calc
    _ = ∫ θ in Icc a b, |sideGraph h (G θ) z| • (f (G θ) * sideAreaFactor h (G θ) z) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hD hMono.injOn
        (fun y => f y * sideAreaFactor h y z)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ hθ
      have hRad : 0 < h z ^ 2 - G θ ^ 2 := radicand_pos_at_angle hPos (hArc hθ)
      have hx : 0 < sideGraph h (G θ) z := Real.sqrt_pos.mpr hRad
      change |sideGraph h (G θ) z| • (f (G θ) * sideAreaFactor h (G θ) z) =
        f (G θ) * (h z * Real.sqrt (1 + deriv h z ^ 2))
      rw [abs_of_pos hx, smul_eq_mul]
      calc
        _ = f (G θ) * (sideAreaFactor h (G θ) z * sideGraph h (G θ) z) := by ring
        _ = _ := by rw [sideAreaFactor_mul_sideGraph hh hPos hRad]

/-- Lebesgue integration on a real subarc equals integration on its probability Haar image,
with the factor of the full circumference. -/
theorem integral_realSubarc_eq_angleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hArc : Icc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (f : Real.Angle → E) :
    (∫ t in Icc a b, f (t : Real.Angle)) =
      (2 * Real.pi) • ∫ θ in ((↑) : ℝ → Real.Angle) '' Icc a b, f θ ∂angleHaar := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let q : ℝ → AddCircle (2 * Real.pi) := (↑)
  let F : AddCircle (2 * Real.pi) → E := f
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let I := Icc a b
  let J := Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  let A := q '' I
  have hIJ : I ⊆ J := by
    intro x hx
    have hθ := hArc hx
    exact ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2, Real.pi_pos]⟩
  have hA : MeasurableSet A :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))).isClosed.measurableSet
  have hMem (t : ℝ) (ht : t ∈ J) : q t ∈ A ↔ t ∈ I := by
    constructor
    · rintro ⟨u, hu, he⟩
      have heq : u = t := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi)
        (a := -Real.pi) (hIJ hu) ht).mp he
      exact heq ▸ hu
    · exact fun htI => mem_image_of_mem q htI
  change (∫ t in I, F (q t)) = (2 * Real.pi) • ∫ θ in A, F θ ∂μ
  calc
    _ = ∫ t in J, I.indicator (fun u => F (q u)) t := by
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hIJ]
    _ = ∫ t in J, A.indicator F (q t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change I.indicator (fun u => F (q u)) t = A.indicator F (q t)
      by_cases hi : t ∈ I
      · rw [indicator_of_mem hi, indicator_of_mem ((hMem t ht).mpr hi)]
      · rw [indicator_of_notMem hi, indicator_of_notMem (fun h => hi ((hMem t ht).mp h))]
    _ = ∫ θ : AddCircle (2 * Real.pi), A.indicator F θ :=
      AddCircle.integral_preimage (2 * Real.pi) (-Real.pi) (A.indicator F)
    _ = (2 * Real.pi) • ∫ θ, A.indicator F θ ∂μ := by
      change (∫ θ : AddCircle (2 * Real.pi), A.indicator F θ) =
        (2 * Real.pi) • ∫ θ : AddCircle (2 * Real.pi), A.indicator F θ ∂AddCircle.haarAddCircle
      rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    _ = _ := by rw [integral_indicator hA]

/-- The side chart area integral on a subarc uses the physical lateral density with
normalized angular Haar measure. -/
theorem integral_sideArea_eq_angleHaar {h : ℝ → ℝ} {z a b : ℝ} (hh : DifferentiableAt ℝ h z)
    (hPos : 0 < h z) (hArc : Icc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (f : ℝ → ℝ) :
    (∫ y in (fun θ => h z * Real.sin θ) '' Icc a b, f y * sideAreaFactor h y z) =
      (2 * Real.pi * h z * Real.sqrt (1 + deriv h z ^ 2)) *
        ∫ θ in ((↑) : ℝ → Real.Angle) '' Icc a b, f (h z * θ.sin) ∂angleHaar := by
  let d := h z * Real.sqrt (1 + deriv h z ^ 2)
  rw [integral_sideArea_eq_angle hh hPos hArc f]
  calc
    _ = (2 * Real.pi) *
        ∫ θ in ((↑) : ℝ → Real.Angle) '' Icc a b, f (h z * θ.sin) * d ∂angleHaar := by
      simpa only [Real.Angle.sin_coe, smul_eq_mul] using
        integral_realSubarc_eq_angleHaar hArc (fun θ => f (h z * θ.sin) * d)
    _ = _ := by
      rw [integral_mul_const]
      dsimp only [d]
      ring

end

end DropFormation.Manuscript.AppB.Lemma01SideTractionChart
