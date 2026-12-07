import DropFormation.Manuscript.AppC.Lemma04Traction

/-!
# Cylinder Stokes amplitudes in Section C.3

The radial velocity and pressure have real amplitudes. The axial velocity
has the displayed real amplitude multiplied by the imaginary unit.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma04Ansatz

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel
open DropFormation.Manuscript.AppC.Lemma04Traction

noncomputable section

def radialVelocity (x C P r : ℝ) : ℝ :=
  C * besselI1 (x * r) + (P / 2) * (r * besselI0 (x * r))

def axialVelocityAmplitude (x C P r : ℝ) : ℝ :=
  (C + P / x) * besselI0 (x * r) + (P / 2) * (r * besselI1 (x * r))

def pressure (x P r : ℝ) : ℝ := P * besselI0 (x * r)

private theorem hasDerivAt_besselI0_radial {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    HasDerivAt (fun s => besselI0 (x * s)) (x * besselI1 (x * r)) r := by
  have h0 := (hasDerivAt_besselI0 (mul_pos hx hr).le).comp r ((hasDerivAt_id r).const_mul x)
  apply h0.congr_deriv
  rw [mul_one, mul_comm]

private theorem hasDerivAt_besselI1_radial {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    HasDerivAt (fun s => besselI1 (x * s)) (x * besselI0 (x * r) - besselI1 (x * r) / r) r := by
  have h1 := (hasDerivAt_besselI1 (mul_pos hx hr)).comp r ((hasDerivAt_id r).const_mul x)
  apply h1.congr_deriv
  have h : (besselI0 (x * r) - besselI1 (x * r) / (x * r)) * (x * 1) =
      x * besselI0 (x * r) - besselI1 (x * r) / r := by
    field_simp [hx.ne', hr.ne']
  exact h

theorem radialVelocity_hasDerivAt {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (C P : ℝ) :
    HasDerivAt (radialVelocity x C P)
      (C * (x * besselI0 (x * r) - besselI1 (x * r) / r) +
        P / 2 * (besselI0 (x * r) + r * (x * besselI1 (x * r)))) r := by
  have h := ((hasDerivAt_besselI1_radial hx hr).const_mul C).add
    (((hasDerivAt_id r).mul (hasDerivAt_besselI0_radial hx hr)).const_mul (P / 2))
  apply h.congr_deriv
  simp only [id_eq, one_mul]

theorem axialVelocityAmplitude_hasDerivAt {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (C P : ℝ) :
    HasDerivAt (axialVelocityAmplitude x C P)
      ((C + P / x) * (x * besselI1 (x * r)) + P / 2 * (r * (x * besselI0 (x * r)))) r := by
  have h := ((hasDerivAt_besselI0_radial hx hr).const_mul (C + P / x)).add
    (((hasDerivAt_id r).mul (hasDerivAt_besselI1_radial hx hr)).const_mul (P / 2))
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  field_simp [hr.ne']
  ring

theorem pressure_hasDerivAt {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (P : ℝ) :
    HasDerivAt (pressure x P) (P * (x * besselI1 (x * r))) r :=
  (hasDerivAt_besselI0_radial hx hr).const_mul P

theorem cylinderAnsatz_divergence {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (C P : ℝ) :
    deriv (radialVelocity x C P) r + radialVelocity x C P r / r -
      x * axialVelocityAmplitude x C P r = 0 := by
  rw [(radialVelocity_hasDerivAt hx hr C P).deriv]
  unfold radialVelocity axialVelocityAmplitude
  field_simp [hx.ne', hr.ne']
  ring

theorem cylinderAnsatz_normal_traction {x : ℝ} (hx : 0 < x) (C P : ℝ) :
    2 * deriv (radialVelocity x C P) 1 - pressure x P 1 =
      2 * (x * besselI0 x - besselI1 x) * C + x * besselI1 x * P := by
  rw [(radialVelocity_hasDerivAt hx zero_lt_one C P).deriv]
  simp only [pressure, mul_one, div_one, one_mul]
  ring

theorem cylinderAnsatz_shear_traction {x : ℝ} (hx : 0 < x) (C P : ℝ) :
    x * radialVelocity x C P 1 + deriv (axialVelocityAmplitude x C P) 1 =
      2 * x * besselI1 x * C + (x * besselI0 x + besselI1 x) * P := by
  rw [(axialVelocityAmplitude_hasDerivAt hx zero_lt_one C P).deriv]
  simp only [radialVelocity, mul_one, one_mul]
  field_simp [hx.ne']
  ring

theorem cylinderAnsatz_radial_momentum {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (C P : ℝ) :
    deriv (deriv (radialVelocity x C P)) r + deriv (radialVelocity x C P) r / r -
      radialVelocity x C P r / r ^ 2 - x ^ 2 * radialVelocity x C P r =
        deriv (pressure x P) r := by
  have h0 := hasDerivAt_besselI0_radial hx hr
  have h1 := hasDerivAt_besselI1_radial hx hr
  have hd := hasDerivAt_id r
  have hSecond := ((h0.const_mul x).sub (h1.div hd hr.ne')).const_mul C |>.add
    ((h0.add (hd.mul (h1.const_mul x))).const_mul (P / 2))
  have heq : deriv (radialVelocity x C P) =ᶠ[𝓝 r] fun s =>
      C * (x * besselI0 (x * s) - besselI1 (x * s) / s) +
        P / 2 * (besselI0 (x * s) + s * (x * besselI1 (x * s))) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (radialVelocity_hasDerivAt hx hs C P).deriv
  rw [(hSecond.congr_of_eventuallyEq heq).deriv, (radialVelocity_hasDerivAt hx hr C P).deriv,
    (pressure_hasDerivAt hx hr P).deriv]
  simp only [radialVelocity, id_eq, one_mul, mul_one]
  field_simp [hr.ne']
  ring

theorem cylinderAnsatz_axial_momentum {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (C P : ℝ) :
    deriv (deriv (axialVelocityAmplitude x C P)) r + deriv (axialVelocityAmplitude x C P) r / r -
      x ^ 2 * axialVelocityAmplitude x C P r = x * pressure x P r := by
  have h0 := hasDerivAt_besselI0_radial hx hr
  have h1 := hasDerivAt_besselI1_radial hx hr
  have hSecond := ((h1.const_mul x).const_mul (C + P / x)).add
    (((hasDerivAt_id r).mul (h0.const_mul x)).const_mul (P / 2))
  have heq : deriv (axialVelocityAmplitude x C P) =ᶠ[𝓝 r] fun s =>
      (C + P / x) * (x * besselI1 (x * s)) + P / 2 * (s * (x * besselI0 (x * s))) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (axialVelocityAmplitude_hasDerivAt hx hs C P).deriv
  rw [(hSecond.congr_of_eventuallyEq heq).deriv, (axialVelocityAmplitude_hasDerivAt hx hr C P).deriv]
  simp only [axialVelocityAmplitude, pressure, id_eq, one_mul]
  field_simp [hx.ne', hr.ne']
  ring

theorem cylinderAnsatz_solved_traction {x : ℝ} (hx : 0 < x) (e : ℝ) :
    ∃! p : ℝ × ℝ,
      2 * deriv (radialVelocity x p.1 p.2) 1 - pressure x p.2 1 = 1 - x ^ 2 ∧
      x * radialVelocity x p.1 p.2 1 + deriv (axialVelocityAmplitude x p.1 p.2) 1 = 3 * e * x ∧
      radialVelocity x p.1 p.2 1 =
        cylinderOmega x (besselI0 x) (besselI1 x) + e * cylinderBe x (besselI0 x) (besselI1 x) := by
  obtain ⟨p, hp, hp_unique⟩ := cylinder_traction_solve_at_bessel hx e
  refine ⟨p, ⟨?_, ?_, ?_⟩, fun q hq => hp_unique q ⟨?_, ?_⟩⟩
  · simpa only [cylinderAnsatz_normal_traction hx] using hp.1
  · simpa only [cylinderAnsatz_shear_traction hx] using hp.2
  · simpa only [radialVelocity, mul_one, one_mul, div_mul_eq_mul_div] using
      cylinder_traction_radial_trace (cylinderDenominator_pos hx).ne' hp.1 hp.2
  · simpa only [cylinderAnsatz_normal_traction hx] using hq.1
  · simpa only [cylinderAnsatz_shear_traction hx] using hq.2.1

end

end DropFormation.Manuscript.AppC.Lemma04Ansatz
