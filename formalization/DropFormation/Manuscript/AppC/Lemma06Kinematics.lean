import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma06MovingFrame
import DropFormation.Manuscript.AppC.Prop01RadialTrace
import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The central gauge and the kinematic remainder in Lemma C.6

The axial section mean is taken on the physical disc. Its derivative law
identifies the centrally normalized wall velocity with the fixed-force
graph operator in the moving frame.
-/

namespace DropFormation.Manuscript.AppC.Lemma06Kinematics

open MeasureTheory Set
open scoped Interval
open AppB.Lemma01MeanSubtraction (axialUnit)
open Lemma02RampCancellation (rampSlab)
open Lemma06Cutoff Lemma06MovingFrame
open Prop01RadialTrace (radialMean radialMean_eq_discMean)
open S02.Prop01Balance (sectionPoint)

/-- The meridian integral for the axial flux, before multiplication by `2π`. -/
noncomputable def radialFlux (b : ℝ → ℝ) (u : Cartesian → Cartesian) (z : ℝ) : ℝ :=
  ∫ r in 0..b z, r * u (meridianPoint r z) 2

/-- The axial velocity averaged on the section of radius `b z`. -/
noncomputable def sectionAxialMean (b : ℝ → ℝ) (u : Cartesian → Cartesian) (z : ℝ) : ℝ :=
  radialMean (b z) (fun r => u (meridianPoint r z) 2)

theorem sectionAxialMean_eq_disc {b : ℝ → ℝ} {u : Cartesian → Cartesian}
    {J : Set ℝ} {z : ℝ} (hz : z ∈ J) (hR : 0 < b z)
    (hAxis : CartesianAxisymmetricOn (rampSlab b J) u) :
    sectionAxialMean b u z =
      (∫ y in Metric.ball (0 : Transverse) (b z), u (sectionPoint y z) 2) / (Real.pi * (b z) ^ 2) := by
  rw [sectionAxialMean, radialMean_eq_discMean hR]
  congr 1
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro y hy
  have hRad : ‖y‖ < b z := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hMerid : meridianPoint ‖y‖ z ∈ rampSlab b J := by
    refine ⟨hz, ?_⟩
    change ‖(periodicProjection 0 (meridianPoint ‖y‖ z)).1‖ < b z
    rw [norm_transverse_meridian, abs_of_nonneg (norm_nonneg _)]
    exact hRad
  exact (cartesianAxisymmetric_axial_eq_meridian hAxis hMerid).symm

theorem sectionAxialMean_sub {b : ℝ → ℝ} {u v : Cartesian → Cartesian} {z : ℝ}
    (hu : IntervalIntegrable (fun r => r * u (meridianPoint r z) 2) volume 0 (b z))
    (hv : IntervalIntegrable (fun r => r * v (meridianPoint r z) 2) volume 0 (b z)) :
    sectionAxialMean b (fun p => u p - v p) z = sectionAxialMean b u z - sectionAxialMean b v z := by
  unfold sectionAxialMean radialMean
  rw [← mul_sub, ← intervalIntegral.integral_sub hu hv]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only [PiLp.sub_apply, mul_sub]

private theorem radialMean_const {R c : ℝ} (hR : R ≠ 0) : radialMean R (fun _ => c) = c := by
  unfold radialMean
  rw [show (fun r : ℝ => r * c) = (fun r => c * r) from funext fun r => mul_comm r c,
    intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  field_simp [hR]

/-- Subtract the central section mean by an actual axial translation of the field. -/
noncomputable def normalizeCentralGauge (b : ℝ → ℝ) (u : Cartesian → Cartesian)
    (p : Cartesian) : Cartesian :=
  u p - sectionAxialMean b u 0 • axialUnit

theorem normalizeCentralGauge_zero {b : ℝ → ℝ} {u : Cartesian → Cartesian} (hR : b 0 ≠ 0)
    (hu : IntervalIntegrable (fun r => r * u (meridianPoint r 0) 2) volume 0 (b 0)) :
    sectionAxialMean b (normalizeCentralGauge b u) 0 = 0 := by
  let c := sectionAxialMean b u 0
  have hConst : (c • axialUnit) 2 = c := by
    simp [axialUnit, PiLp.smul_apply, smul_eq_mul]
  have hInt : IntervalIntegrable (fun r : ℝ => r * (c • axialUnit) 2) volume 0 (b 0) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  change sectionAxialMean b (fun p => u p - c • axialUnit) 0 = 0
  rw [sectionAxialMean_sub hu hInt]
  change c - radialMean (b 0) (fun r => (c • axialUnit) 2) = 0
  rw [hConst, radialMean_const hR, sub_self]

theorem fderiv_normalizeCentralGauge (b : ℝ → ℝ) (u : Cartesian → Cartesian) (p : Cartesian) :
    fderiv ℝ (normalizeCentralGauge b u) p = fderiv ℝ u p :=
  fderiv_sub_const _

/-- The section-mean corrected wall velocity \(\mathcal V(b)\). -/
noncomputable def reducedGraphVelocity (b : ℝ → ℝ) (u : Cartesian → Cartesian) (z : ℝ) : ℝ :=
  u (meridianPoint (b z) z) 0 -
    deriv b z * (u (meridianPoint (b z) z) 2 - sectionAxialMean b u z)

/-- The correction \(\mathcal V_1(b)=\mathcal V(b)+eb/2\). -/
noncomputable def correctedGraphVelocity (b : ℝ → ℝ) (u : Cartesian → Cartesian)
    (e z : ℝ) : ℝ := reducedGraphVelocity b u z + e * b z / 2

noncomputable def frameIntegrand (b : ℝ → ℝ) (u : Cartesian → Cartesian) (e z : ℝ) : ℝ :=
  2 * correctedGraphVelocity b u e z / b z

/-- The integral correction in the central frame. -/
noncomputable def framePrimitive (b : ℝ → ℝ) (u : Cartesian → Cartesian) (e z : ℝ) : ℝ :=
  ∫ y in 0..z, frameIntegrand b u e y

/-- The graph operator in the frame with central axial section mean zero. -/
noncomputable def framedGraphVelocity (b : ℝ → ℝ) (u : Cartesian → Cartesian) (e z : ℝ) : ℝ :=
  reducedGraphVelocity b u z - e * z * deriv b z + framePrimitive b u e z * deriv b z

theorem hasDerivAt_sectionAxialMean_of_radialFlux {b : ℝ → ℝ} {u : Cartesian → Cartesian}
    {z : ℝ} (hR : 0 < b z) (hb : DifferentiableAt ℝ b z)
    (hFlux : HasDerivAt (radialFlux b u) (-(b z * wallKinematicVelocity b u z)) z) :
    HasDerivAt (sectionAxialMean b u) (-(2 * reducedGraphVelocity b u z / b z)) z := by
  have hMean : sectionAxialMean b u = fun y => (2 * radialFlux b u y) / (b y) ^ 2 := by
    funext y
    simp only [sectionAxialMean, radialMean, radialFlux, div_eq_mul_inv]
    ring
  rw [hMean]
  have hd := (hFlux.const_mul 2).div (hb.hasDerivAt.fun_pow 2) (pow_ne_zero _ hR.ne')
  refine hd.congr_deriv ?_
  unfold reducedGraphVelocity wallKinematicVelocity
  rw [hMean]
  field_simp [hR.ne']
  ring

/-- The section-mean derivative and the central gauge recover the physical
wall velocity in the moving frame, for either orientation of the integral. -/
theorem framedGraphVelocity_eq_wall {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    (hGauge : sectionAxialMean b u 0 = 0) (hR : ∀ y ∈ uIcc 0 z, 0 < b y)
    (hMean : ∀ y ∈ uIcc 0 z,
      HasDerivAt (sectionAxialMean b u) (-(2 * reducedGraphVelocity b u y / b y)) y)
    (hInt : IntervalIntegrable (frameIntegrand b u e) volume 0 z) :
    framedGraphVelocity b u e z = wallKinematicVelocity b u z := by
  have hPrimitiveDerivative (y : ℝ) (hy : y ∈ uIcc 0 z) :
      HasDerivAt (fun x => e * x - sectionAxialMean b u x) (frameIntegrand b u e y) y := by
    refine (((hasDerivAt_id y).const_mul e).sub (hMean y hy)).congr_deriv ?_
    unfold frameIntegrand correctedGraphVelocity
    field_simp [(hR y hy).ne']
    ring
  have hPrimitive : framePrimitive b u e z = e * z - sectionAxialMean b u z := by
    simpa only [framePrimitive, mul_zero, hGauge, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hPrimitiveDerivative hInt
  unfold framedGraphVelocity reducedGraphVelocity wallKinematicVelocity
  rw [hPrimitive]
  ring

/-- The trace of `d = u − uSharp` on the common physical graph. -/
noncomputable def kinematicRemainder (b : ℝ → ℝ) (u uSharp : Cartesian → Cartesian) (z : ℝ) : ℝ :=
  wallKinematicVelocity b (fun p => u p - uSharp p) z

theorem sectionAxialMean_difference_zero {b : ℝ → ℝ} {u uSharp : Cartesian → Cartesian} {M : ℝ}
    (hu : IntervalIntegrable (fun r => r * u (meridianPoint r 0) 2) volume 0 (b 0))
    (huSharp : IntervalIntegrable (fun r => r * uSharp (meridianPoint r 0) 2) volume 0 (b 0))
    (hGauge : sectionAxialMean b u 0 = 0)
    (hGaugeSharp : sectionAxialMean (localizedRadius M b) uSharp 0 = 0) :
    sectionAxialMean b (fun p => u p - uSharp p) 0 = 0 := by
  have hCommon : sectionAxialMean b uSharp 0 = 0 := by
    simpa only [sectionAxialMean, localizedRadius_zero] using hGaugeSharp
  rw [sectionAxialMean_sub hu huSharp, hGauge, hCommon, sub_zero]

/-- Subtract the centrally normalized fixed-force graph velocity on the common inner graph. -/
theorem wallKinematicVelocity_eq_framed_add_remainder {b : ℝ → ℝ}
    {u uSharp : Cartesian → Cartesian} {M e z : ℝ} (hM : 0 < M) (hz : |z| ≤ M / 4)
    (hGauge : sectionAxialMean (localizedRadius M b) uSharp 0 = 0)
    (hR : ∀ y ∈ uIcc 0 z, 0 < localizedRadius M b y)
    (hMean : ∀ y ∈ uIcc 0 z, HasDerivAt (sectionAxialMean (localizedRadius M b) uSharp)
      (-(2 * reducedGraphVelocity (localizedRadius M b) uSharp y / localizedRadius M b y)) y)
    (hInt : IntervalIntegrable (frameIntegrand (localizedRadius M b) uSharp e) volume 0 z) :
    wallKinematicVelocity b u z = framedGraphVelocity (localizedRadius M b) uSharp e z +
      kinematicRemainder b u uSharp z := by
  have hzInner : |z| < M / 2 := by linarith only [hM, hz]
  rw [framedGraphVelocity_eq_wall hGauge hR hMean hInt]
  unfold kinematicRemainder wallKinematicVelocity
  rw [localizedRadius_eq_inner hM b hzInner.le, localizedRadius_deriv_eq_inner hM b hzInner]
  simp only [PiLp.sub_apply]
  ring

/-- The localized graph equation in the manuscript's moving time coordinates. -/
theorem hasDerivWithinAt_localized_graph_equation {L α T t₀ h₀ s ζ M e : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z : ℝ → ℝ}
    {uSharp : Cartesian → Cartesian}
    (hScale : 0 < h₀) (ht₀ : t₀ ∈ Ico 0 T) (hs : s ∈ windowTimes t₀ h₀)
    (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hKin : KinematicOn (Ico 0 T) h u)
    (hZ : HasDerivWithinAt Z (centreSpeed h u Z (windowTime t₀ h₀ s))
      (Ico 0 T) (windowTime t₀ h₀ s))
    (hPos : ∀ t ∈ Ico 0 T, ∀ z, 0 < h t z) (hM : 0 < M) (hz : |ζ| ≤ M / 4)
    (hGauge : sectionAxialMean (localizedRadius M (movingRadius h Z t₀ h₀ s)) uSharp 0 = 0)
    (hR : ∀ y ∈ uIcc 0 ζ, 0 < localizedRadius M (movingRadius h Z t₀ h₀ s) y)
    (hMean : ∀ y ∈ uIcc 0 ζ, HasDerivAt
      (sectionAxialMean (localizedRadius M (movingRadius h Z t₀ h₀ s)) uSharp)
      (-(2 * reducedGraphVelocity (localizedRadius M (movingRadius h Z t₀ h₀ s)) uSharp y /
        localizedRadius M (movingRadius h Z t₀ h₀ s) y)) y)
    (hInt : IntervalIntegrable
      (frameIntegrand (localizedRadius M (movingRadius h Z t₀ h₀ s)) uSharp e) volume 0 ζ) :
    HasDerivWithinAt (fun r => movingRadius h Z t₀ h₀ r ζ)
      (framedGraphVelocity (localizedRadius M (movingRadius h Z t₀ h₀ s)) uSharp e ζ +
        kinematicRemainder (movingRadius h Z t₀ h₀ s)
          (movingVelocity u Z (centreSpeed h u Z) t₀ h₀ s) uSharp ζ) (windowTimes t₀ h₀) s :=
  (hasDerivWithinAt_movingRadius_on_window hScale ht₀ hs hReg hKin hZ hPos).congr_deriv
    (wallKinematicVelocity_eq_framed_add_remainder hM hz hGauge hR hMean hInt)

end DropFormation.Manuscript.AppC.Lemma06Kinematics
