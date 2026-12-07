import DropFormation.Manuscript.AppA.Lemma05CapDivergence
import DropFormation.Manuscript.AppA.Lemma05CapCompact
import DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm

/-!
# The shifted cap operator in the weak regularity proof

On a connected cap with the first Korn estimate and compact velocity
embedding, positivity of the shift on an open patch yields a coercive
form. The lifted divergence on a convex cap or its graph chart then gives
the bounded inverse of the two physical mixed equations.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CapMixedSolve

open MeasureTheory Filter Set
open Lemma05NormalShear Lemma05CapHilbert Lemma05CapDivergence Lemma05MixedInverse
open Lemma05ShiftCoercivity Lemma05ShiftedWeakForm
open scoped ENNReal ContDiff

variable {Ω O : Set Cartesian} {ρ : Cartesian → ℝ} {η C : ℝ}

theorem isInvertible_shiftedCap_mixedOperator
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hO : IsOpen O) (hOne : O.Nonempty) (hSub : O ⊆ Ω)
    (hCompact : IsCompactOperator (Lemma02WeakH1Closed.velocityProjection Ω))
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x) (hPos : ∀ x ∈ O, 0 < ρ x) (hη : 0 < η) (hC : 0 < C)
    (hFirst : ∀ v : Lemma02WeakH1Closed.VelocityJets Ω, ‖v.val.1‖ + ‖v.val.2‖ ≤
      C * (‖Lemma02ZeroTrace.strainLp Ω v.val.2‖ + ‖v.val.1‖))
    (E : Lemma02ZeroTrace.ScalarLp Ω →L[ℝ] CapVelocity Ω)
    (hE : Function.RightInverse E (divergence Ω)) :
    (mixedOperator (shiftedForm η hρ) (divergence Ω)).IsInvertible := by
  have hKorn := exists_physical_shifted_korn hΩ hConn hO hOne hSub hCompact hρ hNonneg hPos hη hC hFirst
  have hCoercive := shiftedForm_isCoerciveOnKernel hρ hNonneg hKorn
  let S := physicalCapMixedInverse hρ E hE hCoercive
  refine ⟨S.symm, ?_⟩
  exact ContinuousLinearMap.ext fun w =>
    mixedInverse_symm_apply (shiftedForm η hρ) (divergence Ω) E hE hCoercive w

set_option maxHeartbeats 800000 in
theorem isInvertible_shearedCap_mixedOperator {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {U : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hConv : Convex ℝ U)
    (hO : IsOpen O) (hOne : O.Nonempty) (hSub : O ⊆ shear a '' U)
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict (shear a '' U)))
    (hNonneg : ∀ x, 0 ≤ ρ x) (hPos : ∀ x ∈ O, 0 < ρ x) (hη : 0 < η) :
    (mixedOperator (shiftedForm η hρ) (divergence (shear a '' U))).IsInvertible := by
  obtain ⟨E, hE⟩ := exists_shearedCap_fullDivergenceLift ha hU hUb hUne hConv
  obtain ⟨C, hC, hFirst⟩ := Lemma05CapFirstKorn.exists_shearedCap_firstKorn ha hU hUb hUne hConv
  have hCompact := Lemma05CapCompact.isCompactOperator_sheared_convex_cap_velocityProjection
    hU hUb hConv hUne ha
  have hOpen : IsOpen (shear a '' U) := (shearHomeomorph ha).isOpenMap U hU
  have hConn : IsConnected (shear a '' U) :=
    (hConv.isConnected hUne).image _ (contDiff_shear ha).continuous.continuousOn
  exact isInvertible_shiftedCap_mixedOperator hOpen hConn hO hOne hSub hCompact hρ hNonneg hPos hη hC
    hFirst E hE

set_option maxHeartbeats 800000 in
/-- A smooth nonnegative shift supported away from the target patch gives
the bounded inverse on the sheared cap. -/
theorem exists_shifted_shearedCap_mixedOperator {a : Transverse → ℝ}
    (ha : ContDiff ℝ ∞ a) {U V : Set Cartesian} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hConv : Convex ℝ U) (hOff : (shear a '' U \ closure V).Nonempty)
    (hη : 0 < η) :
    ∃ (ρ : Cartesian → ℝ) (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict (shear a '' U))),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ shear a '' U \ closure V ∧
      (∀ x, 0 ≤ ρ x) ∧ (mixedOperator (shiftedForm η hρ) (divergence (shear a '' U))).IsInvertible := by
  have hOpen : IsOpen (shear a '' U) := (shearHomeomorph ha).isOpenMap U hU
  have hAvail : IsOpen (shear a '' U \ closure V) := hOpen.sdiff isClosed_closure
  obtain ⟨x, hx⟩ := hOff
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hAvail x hx
  let B := Metric.ball x (r / 2)
  let K := Metric.closedBall x (r / 2)
  have hK : IsCompact K := isCompact_closedBall x (r / 2)
  have hKS : K ⊆ shear a '' U \ closure V :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
  obtain ⟨χ, hχ, hχc, hχK, hχOne⟩ := Lemma03WeakExtension.exists_cutoff hK hAvail hKS
  let ρ : Cartesian → ℝ := fun y => χ y * χ y
  have hSmooth : ContDiff ℝ ∞ ρ := hχ.mul hχ
  have hCompact : HasCompactSupport ρ := hχc.mul_left
  have hSupp : tsupport ρ ⊆ shear a '' U \ closure V := tsupport_mul_subset_left.trans hχK
  have hNonneg (y : Cartesian) : 0 ≤ ρ y := mul_self_nonneg (χ y)
  have hPos (y : Cartesian) (hy : y ∈ B) : 0 < ρ y := by
    have hOne : χ y = 1 := (hχOne y (Metric.ball_subset_closedBall hy)).self_of_nhds
    simp [ρ, hOne]
  have hB : B ⊆ shear a '' U := fun y hy => (hKS (Metric.ball_subset_closedBall hy)).1
  have hρ := memLp_sqrt_shift (Ω := shear a '' U) hSmooth.continuous hCompact
  refine ⟨ρ, hρ, hSmooth, hCompact, hSupp, hNonneg, ?_⟩
  exact isInvertible_shearedCap_mixedOperator ha hU hUb hUne hConv Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self (half_pos hr)⟩ hB hρ hNonneg hPos hη

end DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
