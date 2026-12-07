import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.AppC.Lemma06CapillaryExistence
import DropFormation.Manuscript.AppC.Lemma06PatchTransfer
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma03InvariantPressure
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01Slab
import DropFormation.Manuscript.S02.Prop01Shrink
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Moving-frame graph equation in Appendix C Lemma C.6

Proves the `\eqref{win:lin:remeq}` half of `AppC.Lemma06Statement.statement`:
along any `CentreWindow` trajectory of a `StokesEvolution`, the normalized
radius profile solves the fixed-force moving-frame equation with kinematic
remainder `Lemma06Statement.remainder`.
-/

namespace DropFormation.Manuscript.AppC.Lemma06MovingEquation

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Manifold Topology
open AppA.Lemma01Dilation AppA.Lemma03LocalMollify AppA.Lemma05Statement
open AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage AppB.Lemma01Statement
open AppB.Lemma01WeakSymmetry AppB.ScreenedPressureSlab
open AppC.Lemma02Dilation AppC.Lemma02RampCancellation AppC.Lemma02RadiusSlab AppC.Lemma02Stress
open AppC.Lemma03InvariantPressure
open AppC.Lemma06CapillaryExistence AppC.Lemma06Cutoff AppC.Lemma06Kinematics
open AppC.Lemma06MovingFrame AppC.Lemma06PatchTransfer AppC.Lemma06Statement
open AppC.Lemma06WindowDivergence (weakDerivative_of_contDiffOn stress_smul_scaling)
open AppC.Prop01GraphBoundary AppC.Prop01GraphChange AppC.Prop01RadialTrace AppC.WindowSetting
open AppF.Lemma03WindowEnergyForm
open S02.Prop01Balance S02.Prop01Shrink S02.Prop01Slab
open S05.Theorem02FirstContact S05.Theorem02InductionQuantity S05.Theorem02WindowHypotheses

noncomputable section

private theorem mem_graphTube_iff {g : ℝ → ℝ} (x : Cartesian) :
    x ∈ graphTube g ↔ ‖!₂[x 0, x 1]‖ < g (x 2) := Iff.rfl

private theorem mem_unitSlab_iff {g : ℝ → ℝ} {a : ℝ} (x : Cartesian) :
    x ∈ unitSlab g a ↔ |x 2| < a ∧ ‖!₂[x 0, x 1]‖ < g (x 2) := Iff.rfl

/-! ### Part 1: Time derivative of `windowRadius` along `normalizedTimes` -/

private theorem abs_deriv_liftCircle_sub_le {L α : ℝ} (f g : HolderProfile L 10 α) (y : ℝ) :
    |deriv (liftCircle L f.val) y - deriv (liftCircle L g.val) y| ≤ dist f g := by
  have hEd : edist (deriv (liftCircle L f.val) y) (deriv (liftCircle L g.val) y) ≤ edist f g := by
    calc
      edist (deriv (liftCircle L f.val) y) (deriv (liftCircle L g.val) y)
          = edist (circleJet L 1 f.val y) (circleJet L 1 g.val y) := by
            simp only [circleJet, iteratedDeriv_one]
      _ ≤ ⨆ z : ℝ, edist (circleJet L 1 f.val z) (circleJet L 1 g.val z) :=
            le_iSup (fun z : ℝ => edist (circleJet L 1 f.val z) (circleJet L 1 g.val z)) y
      _ ≤ holderJetEDist L 10 f.val g.val := by
            unfold holderJetEDist
            exact Finset.single_le_sum
              (f := fun j => ⨆ z : ℝ, edist (circleJet L j f.val z) (circleJet L j g.val z))
              (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))
      _ ≤ holderEDist L 10 α f.val g.val := le_self_add
      _ = edist f g := rfl
  rw [← Real.dist_eq, dist_edist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top f g) hEd

private theorem hasDerivWithinAt_windowLift_pos {L α tb : ℝ}
    {h : ℝ → HolderProfile L 10 α} {velocity : ℝ → Velocity L} {Z : ℝ → ℝ}
    {t₀ z₀ s ζ : ℝ} (hPos0 : 0 < graphLift h t₀ z₀)
    (htMem : t₀ ∈ Icc 0 tb) (hCont : ContinuousOn h (Icc 0 tb))
    (hKin : KinematicOn (Icc 0 tb) (fun t => (h t).val) velocity)
    (hs : s ∈ normalizedTimes t₀ (graphLift h t₀ z₀))
    (hZ : HasDerivWithinAt Z
      (graphLift h t₀ z₀ *
        graphMeanVelocity h velocity (physicalTime t₀ (graphLift h t₀ z₀) s) (Z s))
      (normalizedTimes t₀ (graphLift h t₀ z₀)) s) :
    HasDerivWithinAt
      (fun r => liftCircle L (h (physicalTime t₀ (graphLift h t₀ z₀) r)).val
        (Z r + graphLift h t₀ z₀ * ζ))
      (graphLift h t₀ z₀ *
        kinematicVelocity (h (physicalTime t₀ (graphLift h t₀ z₀) s)).val
          (velocity (physicalTime t₀ (graphLift h t₀ z₀) s)) (Z s + graphLift h t₀ z₀ * ζ) +
        deriv (liftCircle L (h (physicalTime t₀ (graphLift h t₀ z₀) s)).val)
          (Z s + graphLift h t₀ z₀ * ζ) *
        (graphLift h t₀ z₀ *
          graphMeanVelocity h velocity (physicalTime t₀ (graphLift h t₀ z₀) s) (Z s)))
      (normalizedTimes t₀ (graphLift h t₀ z₀)) s := by
  let ρ₀ := graphLift h t₀ z₀
  let times := normalizedTimes t₀ ρ₀
  let t : ℝ → ℝ := fun r => physicalTime t₀ ρ₀ r
  let z : ℝ → ℝ := fun r => Z r + ρ₀ * ζ
  let D := deriv (liftCircle L (h (t s)).val) (z s)
  let Z' := ρ₀ * graphMeanVelocity h velocity (t s) (Z s)
  have hMaps : MapsTo t times (Icc 0 tb) := fun r hr => by
    have hr' := physicalTime_mem hPos0 hr
    exact ⟨hr'.1, hr'.2.trans htMem.2⟩
  have htDeriv : HasDerivWithinAt t ρ₀ times s := by
    have ha : HasDerivAt (fun r : ℝ => t₀ + ρ₀ * r) ρ₀ s := by
      simpa using ((hasDerivAt_id s).const_mul ρ₀).const_add t₀
    exact ha.hasDerivWithinAt
  have hFixed : HasDerivWithinAt (fun r => liftCircle L (h (t r)).val (z s))
      (ρ₀ * kinematicVelocity (h (t s)).val (velocity (t s)) (z s)) times s := by
    have hc : HasDerivWithinAt ((fun τ => liftCircle L (h τ).val (z s)) ∘ t)
        (kinematicVelocity (h (t s)).val (velocity (t s)) (z s) * ρ₀) times s :=
      (hKin (t s) (hMaps hs) (z s)).comp s htDeriv hMaps
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (mul_comm _ _)
  have hzDeriv : HasDerivWithinAt z Z' times s := hZ.add_const (ρ₀ * ζ)
  have hzCont : ContinuousWithinAt z times s := hzDeriv.continuousWithinAt
  have htCont : ContinuousWithinAt t times s := htDeriv.continuousWithinAt
  have hhCont : ContinuousWithinAt (fun r => h (t r)) times s :=
    (hCont (t s) (hMaps hs)).comp htCont hMaps
  have hSlopeZ : Tendsto (slope z s) (𝓝[times \ {s}] s) (𝓝 Z') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hzDeriv
  have hDCont : ContinuousAt (fun y => deriv (liftCircle L (h (t s)).val) y) (z s) :=
    ((h (t s)).property.1.continuous_deriv (by simp)).continuousAt
  have hErr : Tendsto (fun r => (r - s)⁻¹ *
      (liftCircle L (h (t r)).val (z r) - liftCircle L (h (t r)).val (z s) - D * (z r - z s)))
      (𝓝[times \ {s}] s) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let M₁ := |Z'| + 1
    have hM₁ : 0 < M₁ := by positivity
    let δ := η / (2 * M₁)
    have hδ : 0 < δ := by positivity
    have hDistH : ∀ᶠ r in 𝓝[times \ {s}] s, dist (h (t r)) (h (t s)) < δ / 2 :=
      (Metric.tendsto_nhds.mp (hhCont.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)))
        (δ / 2) (half_pos hδ)
    obtain ⟨δz, hδz, hDz⟩ := Metric.continuousAt_iff.mp hDCont (δ / 2) (half_pos hδ)
    have hDistZ : ∀ᶠ r in 𝓝[times \ {s}] s, dist (z r) (z s) < δz :=
      (Metric.tendsto_nhds.mp (hzCont.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)))
        δz hδz
    have hSlopeBnd : ∀ᶠ r in 𝓝[times \ {s}] s, ‖slope z s r‖ ≤ M₁ := by
      have hNear := (Metric.tendsto_nhds.mp hSlopeZ) 1 zero_lt_one
      filter_upwards [hNear] with r hr
      calc
        ‖slope z s r‖ = ‖(slope z s r - Z') + Z'‖ := by congr 1; ring
        _ ≤ ‖slope z s r - Z'‖ + ‖Z'‖ := norm_add_le _ _
        _ ≤ 1 + |Z'| := add_le_add hr.le (by rw [Real.norm_eq_abs])
        _ = M₁ := add_comm _ _
    have hMemTimes : ∀ᶠ r in 𝓝[times \ {s}] s, r ∈ times ∧ r ≠ s := by
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun _ hr => hr
    filter_upwards [hDistH, hDistZ, hSlopeBnd, hMemTimes] with r hHr hZr hSr _
    let g : ℝ → ℝ := fun u => liftCircle L (h (t r)).val u - D * u
    have hgSmooth : ContDiff ℝ 10 g :=
      (h (t r)).property.1.sub (contDiff_const.mul contDiff_id)
    have hgDeriv (y : ℝ) : HasDerivAt g (deriv (liftCircle L (h (t r)).val) y - D) y := by
      have h1 := ((h (t r)).property.1.differentiable (by simp) y).hasDerivAt
      have h2 := (hasDerivAt_id' y).const_mul D
      have hSub := h1.sub h2
      rw [mul_one] at hSub
      exact hSub
    have hgCont : Continuous (fun y => deriv (liftCircle L (h (t r)).val) y - D) :=
      (hgSmooth.continuous_deriv (by simp)).congr fun y => (hgDeriv y).deriv
    have hgEq : g (z r) - g (z s) = ∫ y in z s..z r, (deriv (liftCircle L (h (t r)).val) y - D) := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgDeriv y)
        (hgCont.intervalIntegrable (z s) (z r))
    have hBoundOn : ∀ y ∈ uIcc (z s) (z r), ‖deriv (liftCircle L (h (t r)).val) y - D‖ ≤ δ := by
      intro y hy
      rw [Real.norm_eq_abs]
      have hyDist : dist y (z s) < δz := by
        rw [Real.dist_eq] at hZr ⊢
        have hSeg : |y - z s| ≤ |z r - z s| := by
          rcases le_total (z s) (z r) with hle | hle
          · rw [uIcc_of_le hle] at hy
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith only [hy.2]
          · rw [uIcc_of_ge hle] at hy
            rw [abs_sub_comm y (z s), abs_of_nonneg (sub_nonneg.mpr hy.2),
              abs_sub_comm (z r) (z s), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith only [hy.1]
        exact hSeg.trans_lt hZr
      have h1 : |deriv (liftCircle L (h (t r)).val) y - deriv (liftCircle L (h (t s)).val) y| < δ / 2 :=
        (abs_deriv_liftCircle_sub_le (h (t r)) (h (t s)) y).trans_lt hHr
      have h2 : |deriv (liftCircle L (h (t s)).val) y - D| < δ / 2 := by
        simpa only [Real.dist_eq] using hDz hyDist
      calc
        |deriv (liftCircle L (h (t r)).val) y - D|
            ≤ |deriv (liftCircle L (h (t r)).val) y - deriv (liftCircle L (h (t s)).val) y| +
              |deriv (liftCircle L (h (t s)).val) y - D| := abs_sub_le _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h1.le h2.le
        _ = δ := add_halves δ
    have hgBnd : |g (z r) - g (z s)| ≤ δ * |z r - z s| := by
      have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := z s) (b := z r)
        (fun y hy => hBoundOn y (uIoc_subset_uIcc hy))
      rw [← hgEq, Real.norm_eq_abs] at hInt
      exact hInt
    have hgDiff : liftCircle L (h (t r)).val (z r) - liftCircle L (h (t r)).val (z s) - D * (z r - z s) =
        g (z r) - g (z s) := by
      dsimp only [g]
      ring
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, hgDiff]
    have hSlopeNorm : |r - s|⁻¹ * |z r - z s| = ‖slope z s r‖ := by
      rw [slope_def_module, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    calc
      |r - s|⁻¹ * |g (z r) - g (z s)| ≤ |r - s|⁻¹ * (δ * |z r - z s|) :=
        mul_le_mul_of_nonneg_left hgBnd (inv_nonneg.mpr (abs_nonneg _))
      _ = δ * (|r - s|⁻¹ * |z r - z s|) := by ring
      _ = δ * ‖slope z s r‖ := by rw [hSlopeNorm]
      _ ≤ δ * M₁ := mul_le_mul_of_nonneg_left hSr hδ.le
      _ = η / 2 := by dsimp only [δ]; field_simp [hM₁.ne']
      _ < η := half_lt_self hη
  have hSecond : Tendsto (fun r => (r - s)⁻¹ *
      (liftCircle L (h (t r)).val (z r) - liftCircle L (h (t r)).val (z s)))
      (𝓝[times \ {s}] s) (𝓝 (D * Z')) := by
    have hSum : Tendsto (fun r => D * slope z s r + (r - s)⁻¹ *
        (liftCircle L (h (t r)).val (z r) - liftCircle L (h (t r)).val (z s) - D * (z r - z s)))
        (𝓝[times \ {s}] s) (𝓝 (D * Z' + 0)) :=
      (hSlopeZ.const_mul D).add hErr
    rw [add_zero] at hSum
    refine hSum.congr (fun r => ?_)
    simp only [slope_def_module, smul_eq_mul]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hFirst := hasDerivWithinAt_iff_tendsto_slope.mp hFixed
  refine (hFirst.add hSecond).congr' ?_
  refine Eventually.of_forall fun r => ?_
  simp only [slope_def_module, smul_eq_mul]
  ring

private theorem hasDerivWithinAt_windowRadius_wall {L α tb : ℝ}
    {h : ℝ → HolderProfile L 10 α} {velocity : ℝ → Velocity L} {Z : ℝ → ℝ}
    {t₀ z₀ s ζ : ℝ} (ht₀ : t₀ ∈ Icc 0 tb)
    (hPosAll : ∀ t ∈ Icc 0 tb, ∀ w : ℝ, 0 < graphLift h t w)
    (hCont : ContinuousOn h (Icc 0 tb))
    (hKin : KinematicOn (Icc 0 tb) (fun t => (h t).val) velocity)
    (hZ : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀),
      HasDerivWithinAt Z
        (graphLift h t₀ z₀ *
          graphMeanVelocity h velocity (physicalTime t₀ (graphLift h t₀ z₀) τ) (Z τ))
        (normalizedTimes t₀ (graphLift h t₀ z₀)) τ)
    (hs : s ∈ normalizedTimes t₀ (graphLift h t₀ z₀)) :
    HasDerivWithinAt (fun r => windowRadius h Z t₀ z₀ r ζ)
      (wallKinematicVelocity (windowRadius h Z t₀ z₀ s)
        (graphWindowVelocity h velocity Z t₀ z₀ s) ζ)
      (normalizedTimes t₀ (graphLift h t₀ z₀)) s := by
  let ρ₀ := graphLift h t₀ z₀
  have hPos0 : 0 < ρ₀ := hPosAll t₀ ht₀ z₀
  by_cases ht₀0 : t₀ = 0
  · subst ht₀0
    have hTimesEq : normalizedTimes 0 (graphLift h 0 z₀) = {0} := by
      simp only [normalizedTimes, zero_div, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
        neg_zero, Icc_self]
    have hs0 : s = 0 := by
      have hs' := hs
      rw [hTimesEq] at hs'
      exact mem_singleton_iff.mp hs'
    subst hs0
    rw [hasDerivWithinAt_iff_tendsto_slope, hTimesEq]
    have hDiffEmpty : ({(0 : ℝ)} \ {(0 : ℝ)} : Set ℝ) = ∅ := Set.sdiff_self
    rw [hDiffEmpty, nhdsWithin_empty]
    exact tendsto_bot
  · have hLift := hasDerivWithinAt_windowLift_pos (ζ := ζ) hPos0 ht₀ hCont hKin hs (hZ s hs)
    have hDiv := hLift.div_const ρ₀
    refine hDiv.congr_deriv ?_
    let t := physicalTime t₀ ρ₀ s
    let z := Z s + ρ₀ * ζ
    have htMem : t ∈ Icc 0 tb := by
      have hm := physicalTime_mem hPos0 hs
      exact ⟨hm.1, hm.2.trans ht₀.2⟩
    have hPosZ : 0 < liftCircle L (h t).val z := hPosAll t htMem z
    let b := windowRadius h Z t₀ z₀ s
    let u := graphWindowVelocity h velocity Z t₀ z₀ s
    let V := graphMeanVelocity h velocity t (Z s)
    have hbDiff : DifferentiableAt ℝ (liftCircle L (h t).val) z :=
      ((h t).property.1.differentiable (by simp) z)
    have hDerivB : deriv b ζ = deriv (liftCircle L (h t).val) z := by
      have hComp : HasDerivAt (fun x => liftCircle L (h t).val (Z s + ρ₀ * x) / ρ₀)
          ((deriv (liftCircle L (h t).val) z * ρ₀) / ρ₀) ζ := by
        have hAff : HasDerivAt (fun x : ℝ => Z s + ρ₀ * x) ρ₀ ζ := by
          have ha := ((hasDerivAt_id' ζ).const_mul ρ₀).const_add (Z s)
          rw [mul_one] at ha
          exact ha
        exact (hbDiff.hasDerivAt.comp ζ hAff).div_const ρ₀
      change deriv (fun x => liftCircle L (h t).val (Z s + ρ₀ * x) / ρ₀) ζ = _
      rw [hComp.deriv, mul_div_cancel_right₀ _ hPos0.ne']
    have hPt : ρ₀ • meridianPoint (b ζ) ζ + EuclideanSpace.single (2 : Fin 3) (Z s) =
        meridianPoint (liftCircle L (h t).val z) z := by
      ext i
      fin_cases i
      · change ρ₀ * (liftCircle L (h t).val z / ρ₀) + 0 = liftCircle L (h t).val z
        rw [add_zero, mul_comm, div_mul_cancel₀ _ hPos0.ne']
      · simp [meridianPoint, PiLp.add_apply, PiLp.smul_apply]
      · simp [meridianPoint, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
    have hU : u (meridianPoint (b ζ) ζ) =
        liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) -
          EuclideanSpace.single (2 : Fin 3) V := by
      change liftField L (velocity t) (ρ₀ • meridianPoint (b ζ) ζ + EuclideanSpace.single (2 : Fin 3) (Z s)) -
          EuclideanSpace.single (2 : Fin 3) V = _
      rw [hPt]
    have hKW : kinematicVelocity (h t).val (velocity t) z =
        wallKinematicVelocity (liftCircle L (h t).val) (liftField L (velocity t)) z := by
      change radialVelocity (velocity t) (periodicProjection L (meridianPoint (liftCircle L (h t).val z) z)) - _ = _
      rw [radialVelocity_meridian (velocity t) hPosZ z]
      rfl
    have hL : wallKinematicVelocity (liftCircle L (h t).val) (liftField L (velocity t)) z =
        liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 0 -
          deriv (liftCircle L (h t).val) z *
            liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 2 := rfl
    have hR : wallKinematicVelocity b u ζ =
        u (meridianPoint (b ζ) ζ) 0 - deriv b ζ * u (meridianPoint (b ζ) ζ) 2 := rfl
    rw [hKW]
    change (ρ₀ * wallKinematicVelocity (liftCircle L (h t).val) (liftField L (velocity t)) z +
        deriv (liftCircle L (h t).val) z * (ρ₀ * V)) / ρ₀ =
      wallKinematicVelocity b u ζ
    rw [hL, hR, hDerivB, hU]
    simp only [PiLp.sub_apply, PiLp.single_apply]
    change (ρ₀ * (liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 0 -
        deriv (liftCircle L (h t).val) z *
          liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 2) +
        deriv (liftCircle L (h t).val) z * (ρ₀ * V)) / ρ₀ =
      (liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 0 -
        if (0 : Fin 3) = 2 then V else 0) -
        deriv (liftCircle L (h t).val) z *
          (liftField L (velocity t) (meridianPoint (liftCircle L (h t).val z) z) 2 -
            if (2 : Fin 3) = 2 then V else 0)
    simp only [Fin.reduceEq, ↓reduceIte, sub_zero]
    field_simp [hPos0.ne']
    ring

/-! ### Part 2: Global cutoff bounds and uniform patch Holder budgets for `bSharp` -/

private theorem exists_windowBump_bound :
    ∃ B_bump : ℝ, 1 ≤ B_bump ∧ ∀ j ≤ 3, ∀ w : ℝ, |iteratedDeriv j (windowBump : ℝ → ℝ) w| ≤ B_bump := by
  have hCont (j : ℕ) : Continuous (iteratedDeriv j (windowBump : ℝ → ℝ)) :=
    (windowBump.contDiff (n := ⊤)).continuous_iteratedDeriv j (by simp)
  have hSub (j : ℕ) : ∃ B ≥ (1 : ℝ), ∀ w : ℝ, |iteratedDeriv j (windowBump : ℝ → ℝ) w| ≤ B := by
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hCont j).continuousOn : ContinuousOn (iteratedDeriv j (windowBump : ℝ → ℝ)) (Icc (-1 : ℝ) 1))
    refine ⟨max B0 1, le_max_right _ _, fun w => ?_⟩
    by_cases hw : w ∈ Icc (-1 : ℝ) 1
    · exact (hB0 w hw).trans (le_max_left _ _)
    · have hGt : (3 / 4 : ℝ) < |w| := by
        have hNot : ¬ (-1 ≤ w ∧ w ≤ 1) := hw
        rcases lt_or_ge w (-1) with hlt | hge
        · rw [abs_of_neg (by linarith)]; linarith
        · have h1 : 1 < w := lt_of_not_ge fun hle => hNot ⟨hge, hle⟩
          rw [abs_of_pos (by linarith)]; linarith
      have hNear : {y : ℝ | (3 / 4 : ℝ) < |y|} ∈ 𝓝 w :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hGt
      have hEqZero : (windowBump : ℝ → ℝ) =ᶠ[𝓝 w] 0 :=
        mem_of_superset hNear fun y hy => by
          apply windowBump.zero_of_le_dist
          simpa only [dist_zero_right, Real.norm_eq_abs] using (hy : (3 / 4 : ℝ) < |y|).le
      have hIter : iteratedDeriv j (windowBump : ℝ → ℝ) w = 0 := by
        rw [hEqZero.iteratedDeriv_eq j]
        simp
      rw [hIter, abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
  obtain ⟨B1, _, h1⟩ := hSub 1
  obtain ⟨B2, _, h2⟩ := hSub 2
  obtain ⟨B3, _, h3⟩ := hSub 3
  let B := max 1 (max B1 (max B2 B3))
  refine ⟨B, le_max_left _ _, fun j hj w => ?_⟩
  rcases Nat.le_succ_iff.mp hj with hj2 | rfl
  · rcases Nat.le_succ_iff.mp hj2 with hj1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with rfl | rfl
      · simpa only [iteratedDeriv_zero, abs_of_nonneg windowBump.nonneg] using
          windowBump.le_one.trans (le_max_left 1 _)
      · exact (h1 w).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h2 w).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (h3 w).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private theorem iteratedDeriv_windowCutoff_le {B_bump M : ℝ}
    (hBump : ∀ j ≤ 3, ∀ w : ℝ, |iteratedDeriv j (windowBump : ℝ → ℝ) w| ≤ B_bump)
    (hM : 0 < M) {j : ℕ} (hj : j ≤ 3) (z : ℝ) :
    |iteratedDeriv j (windowCutoff M) z| ≤ B_bump / M ^ j := by
  have hEq : ∀ j' : ℕ, j' ≤ 3 → ∀ x, iteratedDeriv j' (windowCutoff M) x =
      M⁻¹ ^ j' * iteratedDeriv j' (windowBump : ℝ → ℝ) (x / M) := by
    intro j' hj'
    induction j' with
    | zero =>
      intro x
      simp [windowCutoff]
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv k (windowCutoff M) =
          fun y => M⁻¹ ^ k * iteratedDeriv k (windowBump : ℝ → ℝ) (y / M) from
            funext (ih (by omega))]
      have hDifBump : DifferentiableAt ℝ (iteratedDeriv k (windowBump : ℝ → ℝ)) (x / M) :=
        (windowBump.contDiff (n := 4)).differentiable_iteratedDeriv k
          (by exact_mod_cast (show k < 4 by omega)) (x / M)
      have hComp : HasDerivAt (fun y => M⁻¹ ^ k * iteratedDeriv k (windowBump : ℝ → ℝ) (y / M))
          (M⁻¹ ^ k * (iteratedDeriv (k + 1) (windowBump : ℝ → ℝ) (x / M) * M⁻¹)) x := by
        have hDiv : HasDerivAt (fun y : ℝ => y / M) M⁻¹ x := by
          simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const M⁻¹
        have hc := hDifBump.hasDerivAt.comp x hDiv
        rw [← iteratedDeriv_succ] at hc
        exact hc.const_mul (M⁻¹ ^ k)
      rw [hComp.deriv, pow_succ]
      ring
  rw [hEq j hj z, abs_mul, abs_pow, abs_inv, abs_of_pos hM, inv_pow, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hBump j hj (z / M)) (pow_nonneg hM.le j)

private theorem localizedRadius_global_bounds {B_bump M ε : ℝ}
    (hBump : ∀ j ≤ 3, ∀ w : ℝ, |iteratedDeriv j (windowBump : ℝ → ℝ) w| ≤ B_bump)
    (hB_ge : 1 ≤ B_bump) (hM : 20 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {b : ℝ → ℝ} (hbCont : ContDiff ℝ 4 b)
    (hbBand : ∀ z, |z| ≤ M → b z ∈ Icc (1 / 2 : ℝ) 2)
    (hbDeriv : ∀ z, |z| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) :
    let bSharp := localizedRadius M b
    ContDiff ℝ 4 bSharp ∧
    (∀ z, 1 / 2 ≤ bSharp z ∧ bSharp z ≤ 2) ∧
    (∀ z, |bSharp z - b 0| ≤ M * ε) ∧
    (∀ z, |deriv bSharp z| ≤ 2 * B_bump * ε) ∧
    (∀ z, |iteratedDeriv 2 bSharp z| ≤ 4 * B_bump * ε) ∧
    (∀ z, |iteratedDeriv 3 bSharp z| ≤ 8 * B_bump * ε) := by
  intro bSharp
  have hMpos : 0 < M := by linarith
  have hMge1 : 1 ≤ M := by linarith
  have hSmooth : ContDiff ℝ 4 bSharp :=
    contDiff_const.add ((contDiff_windowCutoff M).mul (hbCont.sub contDiff_const))
  have hBandAll := localizedRadius_bounds hMpos (fun z hz => hbBand z (abs_le.mpr hz))
  have hC0 : ∀ z, |bSharp z - b 0| ≤ M * ε :=
    (localizedRadius_c0_bounds hMpos
      (fun z _ => (hbCont.differentiable (by norm_num) z))
      (fun z hz => by
        simpa only [iteratedDeriv_one, pow_one] using
          hbDeriv z (abs_le.mpr hz) 1 le_rfl (by norm_num))).1
  have hBnd (z : ℝ) :
      |deriv bSharp z| ≤ 2 * B_bump * ε ∧
      |iteratedDeriv 2 bSharp z| ≤ 4 * B_bump * ε ∧
      |iteratedDeriv 3 bSharp z| ≤ 8 * B_bump * ε := by
    by_cases hz : (3 / 4 : ℝ) * M < |z|
    · have hNear : {x : ℝ | (3 / 4 : ℝ) * M < |x|} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hz
      have hConst : bSharp =ᶠ[𝓝 z] (fun _ => b 0) :=
        mem_of_superset hNear fun x hx => by
          change b 0 + windowCutoff M x * (b x - b 0) = b 0
          rw [windowCutoff_eq_zero hMpos hx.le, zero_mul, add_zero]
      have hd1 : deriv bSharp z = 0 := by rw [hConst.deriv_eq, deriv_const]
      have hd2 : iteratedDeriv 2 bSharp z = 0 := by
        rw [hConst.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']
      have hd3 : iteratedDeriv 3 bSharp z = 0 := by
        rw [hConst.iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          deriv_const', deriv_const', deriv_const']
      rw [hd1, hd2, hd3, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
    · have hzM : |z| ≤ M := by linarith [not_lt.mp hz]
      let χ := windowCutoff M
      let f : ℝ → ℝ := fun x => b x - b 0
      have hχC : ContDiff ℝ 4 χ := contDiff_windowCutoff M
      have hfC : ContDiff ℝ 4 f := hbCont.sub contDiff_const
      have hf0 : |f z| ≤ M * ε := by
        have hSlopeB := abs_sub_center_le_of_slope hMpos.le
          (fun x _ => (hbCont.differentiable (by norm_num) x))
          (fun x hx => by
            simpa only [iteratedDeriv_one, pow_one] using
              hbDeriv x (abs_le.mpr hx) 1 le_rfl (by norm_num))
          (abs_le.mp hzM)
        exact hSlopeB.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hzM hε0.le)
      have hDf_eq (j : ℕ) (hj1 : 1 ≤ j) :
          iteratedDeriv j f = iteratedDeriv j b := by
        rcases j with _ | k
        · omega
        · funext x
          have h1 : deriv f = deriv b := by
            funext y
            exact deriv_sub_const (b 0)
          rw [iteratedDeriv_succ', h1, ← iteratedDeriv_succ']
      have hf1 : |deriv f z| ≤ ε := by
        have h := hbDeriv z hzM 1 le_rfl (by norm_num)
        rw [iteratedDeriv_one] at h
        simpa only [f, deriv_sub_const, pow_one] using h
      have hf2 : |iteratedDeriv 2 f z| ≤ ε := by
        have h := hbDeriv z hzM 2 (by norm_num) (by norm_num)
        rw [hDf_eq 2 (by norm_num)]
        exact h.trans (pow_le_of_le_one hε0.le hε1 (by norm_num))
      have hf3 : |iteratedDeriv 3 f z| ≤ ε := by
        have h := hbDeriv z hzM 3 (by norm_num) (by norm_num)
        rw [hDf_eq 3 (by norm_num)]
        exact h.trans (pow_le_of_le_one hε0.le hε1 (by norm_num))
      have hχ0 : |χ z| ≤ 1 := by
        rw [abs_of_nonneg (windowCutoff_mem_Icc M z).1]
        exact (windowCutoff_mem_Icc M z).2
      have hχ1 : |deriv χ z| ≤ B_bump / M := by
        simpa only [iteratedDeriv_one, pow_one] using
          iteratedDeriv_windowCutoff_le hBump hMpos (j := 1) (by omega) z
      have hχ2 : |iteratedDeriv 2 χ z| ≤ B_bump / M ^ 2 :=
        iteratedDeriv_windowCutoff_le hBump hMpos (j := 2) (by omega) z
      have hχ3 : |iteratedDeriv 3 χ z| ≤ B_bump / M ^ 3 :=
        iteratedDeriv_windowCutoff_le hBump hMpos (j := 3) (by omega) z
      have hD1_fn : deriv bSharp = fun x => deriv χ x * f x + χ x * deriv f x := by
        funext x
        have hdχ := (hχC.differentiable (by norm_num) x).hasDerivAt
        have hdf := (hfC.differentiable (by norm_num) x).hasDerivAt
        have hc := (hdχ.mul hdf).const_add (b 0)
        rw [show bSharp = fun y => b 0 + χ y * f y from rfl]
        exact hc.deriv
      have hD2_fn : iteratedDeriv 2 bSharp = fun x =>
          iteratedDeriv 2 χ x * f x + 2 * (deriv χ x * deriv f x) + χ x * iteratedDeriv 2 f x := by
        funext x
        rw [iteratedDeriv_succ, iteratedDeriv_one, hD1_fn]
        have hχd1 : HasDerivAt (deriv χ) (iteratedDeriv 2 χ x) x := by
          rw [iteratedDeriv_succ, ← iteratedDeriv_one (f := χ)]
          exact (hχC.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
        have hfd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
          rw [iteratedDeriv_succ, ← iteratedDeriv_one (f := f)]
          exact (hfC.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
        have hχd0 : HasDerivAt χ (deriv χ x) x := (hχC.differentiable (by norm_num) x).hasDerivAt
        have hfd0 : HasDerivAt f (deriv f x) x := (hfC.differentiable (by norm_num) x).hasDerivAt
        have hc := (hχd1.mul hfd0).add (hχd0.mul hfd1)
        change deriv (deriv χ * f + χ * deriv f) x = _
        rw [hc.deriv]
        ring
      have hD3_fn : iteratedDeriv 3 bSharp = fun x =>
          iteratedDeriv 3 χ x * f x + 3 * (iteratedDeriv 2 χ x * deriv f x) +
            3 * (deriv χ x * iteratedDeriv 2 f x) + χ x * iteratedDeriv 3 f x := by
        funext x
        rw [iteratedDeriv_succ, hD2_fn]
        have hχd2 : HasDerivAt (iteratedDeriv 2 χ) (iteratedDeriv 3 χ x) x := by
          have hD := (hχC.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
          rwa [← iteratedDeriv_succ] at hD
        have hfd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
          have hD := (hfC.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
          rwa [← iteratedDeriv_succ] at hD
        have hχd1 : HasDerivAt (deriv χ) (iteratedDeriv 2 χ x) x := by
          rw [iteratedDeriv_succ, ← iteratedDeriv_one (f := χ)]
          exact (hχC.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
        have hfd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
          rw [iteratedDeriv_succ, ← iteratedDeriv_one (f := f)]
          exact (hfC.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
        have hχd0 : HasDerivAt χ (deriv χ x) x := (hχC.differentiable (by norm_num) x).hasDerivAt
        have hfd0 : HasDerivAt f (deriv f x) x := (hfC.differentiable (by norm_num) x).hasDerivAt
        have hc := ((hχd2.mul hfd0).add (hχd1.mul hfd1)).add ((hχd1.mul hfd1).add (hχd0.mul hfd2))
        have hEq2 : (fun y => iteratedDeriv 2 χ y * f y + 2 * (deriv χ y * deriv f y) +
            χ y * iteratedDeriv 2 f y) =
            (iteratedDeriv 2 χ * f + deriv χ * deriv f) +
              (deriv χ * deriv f + χ * iteratedDeriv 2 f) := by
          funext y; simp only [Pi.add_apply, Pi.mul_apply]; ring
        rw [hEq2, hc.deriv]
        ring
      have hB1 : |deriv bSharp z| ≤ 2 * B_bump * ε := by
        rw [hD1_fn]
        have hT1 : |deriv χ z * f z| ≤ B_bump * ε := by
          rw [abs_mul]
          calc
            |deriv χ z| * |f z| ≤ (B_bump / M) * (M * ε) :=
              mul_le_mul hχ1 hf0 (abs_nonneg _) (by positivity)
            _ = B_bump * ε := by field_simp [hMpos.ne']
        have hT2 : |χ z * deriv f z| ≤ B_bump * ε := by
          rw [abs_mul]
          calc
            |χ z| * |deriv f z| ≤ 1 * ε := mul_le_mul hχ0 hf1 (abs_nonneg _) zero_le_one
            _ = ε := one_mul ε
            _ ≤ B_bump * ε := le_mul_of_one_le_left hε0.le hB_ge
        calc
          |deriv χ z * f z + χ z * deriv f z| ≤ |deriv χ z * f z| + |χ z * deriv f z| := abs_add_le _ _
          _ ≤ B_bump * ε + B_bump * ε := add_le_add hT1 hT2
          _ = 2 * B_bump * ε := by ring
      have hB2 : |iteratedDeriv 2 bSharp z| ≤ 4 * B_bump * ε := by
        rw [hD2_fn]
        have hT1 : |iteratedDeriv 2 χ z * f z| ≤ B_bump * ε := by
          rw [abs_mul]
          calc
            |iteratedDeriv 2 χ z| * |f z| ≤ (B_bump / M ^ 2) * (M * ε) :=
              mul_le_mul hχ2 hf0 (abs_nonneg _) (by positivity)
            _ = (B_bump * ε) / M := by field_simp [hMpos.ne']
            _ ≤ B_bump * ε := div_le_self (by positivity) hMge1
        have hT2 : |2 * (deriv χ z * deriv f z)| ≤ 2 * B_bump * ε := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
          calc
            2 * (|deriv χ z| * |deriv f z|) ≤ 2 * ((B_bump / M) * ε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hχ1 hf1 (abs_nonneg _) (by positivity)) (by norm_num)
            _ = 2 * (B_bump * ε) / M := by ring
            _ ≤ 2 * (B_bump * ε) := div_le_self (by positivity) hMge1
            _ = 2 * B_bump * ε := by ring
        have hT3 : |χ z * iteratedDeriv 2 f z| ≤ B_bump * ε := by
          rw [abs_mul]
          exact (mul_le_mul hχ0 hf2 (abs_nonneg _) zero_le_one).trans
            (by simpa only [one_mul] using le_mul_of_one_le_left hε0.le hB_ge)
        calc
          |iteratedDeriv 2 χ z * f z + 2 * (deriv χ z * deriv f z) + χ z * iteratedDeriv 2 f z|
              ≤ |iteratedDeriv 2 χ z * f z + 2 * (deriv χ z * deriv f z)| +
                |χ z * iteratedDeriv 2 f z| := abs_add_le _ _
          _ ≤ (|iteratedDeriv 2 χ z * f z| + |2 * (deriv χ z * deriv f z)|) +
                |χ z * iteratedDeriv 2 f z| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (B_bump * ε + 2 * B_bump * ε) + B_bump * ε :=
                add_le_add (add_le_add hT1 hT2) hT3
          _ = 4 * B_bump * ε := by ring
      have hB3 : |iteratedDeriv 3 bSharp z| ≤ 8 * B_bump * ε := by
        rw [hD3_fn]
        have hT1 : |iteratedDeriv 3 χ z * f z| ≤ B_bump * ε := by
          rw [abs_mul]
          calc
            |iteratedDeriv 3 χ z| * |f z| ≤ (B_bump / M ^ 3) * (M * ε) :=
              mul_le_mul hχ3 hf0 (abs_nonneg _) (by positivity)
            _ = (B_bump * ε) / M ^ 2 := by field_simp [hMpos.ne']
            _ ≤ B_bump * ε := div_le_self (by positivity) (one_le_pow₀ hMge1)
        have hT2 : |3 * (iteratedDeriv 2 χ z * deriv f z)| ≤ 3 * B_bump * ε := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul]
          calc
            3 * (|iteratedDeriv 2 χ z| * |deriv f z|) ≤ 3 * ((B_bump / M ^ 2) * ε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hχ2 hf1 (abs_nonneg _) (by positivity)) (by norm_num)
            _ = 3 * (B_bump * ε) / M ^ 2 := by ring
            _ ≤ 3 * B_bump * ε := by
              rw [mul_assoc]; exact div_le_self (by positivity) (one_le_pow₀ hMge1)
        have hT3 : |3 * (deriv χ z * iteratedDeriv 2 f z)| ≤ 3 * B_bump * ε := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul]
          calc
            3 * (|deriv χ z| * |iteratedDeriv 2 f z|) ≤ 3 * ((B_bump / M) * ε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hχ1 hf2 (abs_nonneg _) (by positivity)) (by norm_num)
            _ = 3 * (B_bump * ε) / M := by ring
            _ ≤ 3 * B_bump * ε := by
              rw [mul_assoc]; exact div_le_self (by positivity) hMge1
        have hT4 : |χ z * iteratedDeriv 3 f z| ≤ B_bump * ε := by
          rw [abs_mul]
          exact (mul_le_mul hχ0 hf3 (abs_nonneg _) zero_le_one).trans
            (by simpa only [one_mul] using le_mul_of_one_le_left hε0.le hB_ge)
        calc
          |iteratedDeriv 3 χ z * f z + 3 * (iteratedDeriv 2 χ z * deriv f z) +
                3 * (deriv χ z * iteratedDeriv 2 f z) + χ z * iteratedDeriv 3 f z|
              ≤ |iteratedDeriv 3 χ z * f z + 3 * (iteratedDeriv 2 χ z * deriv f z) +
                  3 * (deriv χ z * iteratedDeriv 2 f z)| + |χ z * iteratedDeriv 3 f z| :=
                  abs_add_le _ _
          _ ≤ (|iteratedDeriv 3 χ z * f z + 3 * (iteratedDeriv 2 χ z * deriv f z)| +
                |3 * (deriv χ z * iteratedDeriv 2 f z)|) + |χ z * iteratedDeriv 3 f z| :=
                  add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|iteratedDeriv 3 χ z * f z| + |3 * (iteratedDeriv 2 χ z * deriv f z)|) +
                |3 * (deriv χ z * iteratedDeriv 2 f z)|) + |χ z * iteratedDeriv 3 f z| :=
                  add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ ((B_bump * ε + 3 * B_bump * ε) + 3 * B_bump * ε) + B_bump * ε :=
                add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
          _ = 8 * B_bump * ε := by ring
      exact ⟨hB1, hB2, hB3⟩
  exact ⟨hSmooth, hBandAll, hC0, fun z => (hBnd z).1, fun z => (hBnd z).2.1, fun z => (hBnd z).2.2⟩

private theorem iteratedDeriv_scale_translate_apply {R₀ z₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) {j : ℕ} (hj : j ≤ 4) (t : ℝ) :
    iteratedDeriv j (fun y => f (z₀ + R₀ * y) / R₀) t =
      R₀ ^ j / R₀ * iteratedDeriv j f (z₀ + R₀ * t) := by
  have hFun : ∀ j' ≤ 4, ∀ y, iteratedDeriv j' (fun x => f (z₀ + R₀ * x) / R₀) y =
      R₀ ^ j' / R₀ * iteratedDeriv j' f (z₀ + R₀ * y) := by
    intro j' hj'
    induction j' with
    | zero =>
      intro y
      simp only [iteratedDeriv_zero, pow_zero, one_div]
      ring
    | succ k ih =>
      intro y
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun x => f (z₀ + R₀ * x) / R₀) =
          fun x => R₀ ^ k / R₀ * iteratedDeriv k f (z₀ + R₀ * x) from funext (ih (by omega))]
      have hk : (k : ℕ∞ω) < 4 := by exact_mod_cast (show k < 4 by omega)
      have hDf : DifferentiableAt ℝ (iteratedDeriv k f) (z₀ + R₀ * y) :=
        hf.differentiable_iteratedDeriv k hk (z₀ + R₀ * y)
      have hAff : HasDerivAt (fun x : ℝ => z₀ + R₀ * x) R₀ y := by
        simpa using ((hasDerivAt_id y).const_mul R₀).const_add z₀
      have hc := (hDf.hasDerivAt.comp y hAff).const_mul (R₀ ^ k / R₀)
      have hc' : deriv (fun x => R₀ ^ k / R₀ * iteratedDeriv k f (z₀ + R₀ * x)) y =
          R₀ ^ k / R₀ * (deriv (iteratedDeriv k f) (z₀ + R₀ * y) * R₀) := hc.deriv
      rw [hc', ← iteratedDeriv_succ, pow_succ]
      ring
  exact hFun j hj t

private theorem closedPatchJets_holderBudget_local {h : ℝ → ℝ}
    (hhC : ContDiff ℝ 4 h) (hh0 : ∀ t ∈ Icc (-1 : ℝ) 1, |h t| ≤ 4)
    (hh1 : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv h t| ≤ 1)
    (hh2 : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 h t| ≤ 1)
    (hh3 : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 h t| ≤ 1) :
    ∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h 2, HolderBudget Jh (1 / 2) 10 := by
  let Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h 2 := {
    isOpen := isOpen_Ioo
    contDiffOn := (hhC.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).contDiffOn
    jet := fun j => iteratedFDeriv ℝ j h
    agree := fun j hj x hx => by
      symm
      exact iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioo.uniqueDiffOn
        ((hhC.of_le (by exact_mod_cast (hj.trans (by omega : 2 ≤ 4)))).contDiffAt) hx
    continuous := fun j hj =>
      (hhC.continuous_iteratedFDeriv (by exact_mod_cast (hj.trans (by omega : 2 ≤ 4)))).continuousOn
  }
  refine ⟨Jh, fun j => if j = 0 then 4 else 1, 2, ?_, ?_⟩
  · refine ⟨fun j _ => by split_ifs <;> norm_num, by norm_num, fun j hj x hx => ?_, fun x hx y hy _ => ?_⟩
    · rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hx
      change ‖iteratedFDeriv ℝ j h x‖ ≤ if j = 0 then 4 else 1
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      rcases Nat.le_succ_iff.mp hj with hj1 | rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with rfl | rfl
        · simpa only [iteratedDeriv_zero, ↓reduceIte] using hh0 x hx
        · simpa only [iteratedDeriv_one, Nat.one_ne_zero, ↓reduceIte] using hh1 x hx
      · simpa only [Nat.reduceEqDiff, ↓reduceIte] using hh2 x hx
    · rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hx hy
      change ‖iteratedFDeriv ℝ 2 h x - iteratedFDeriv ℝ 2 h y‖ ≤ 2 * dist x y ^ (1 / 2 : ℝ)
      have hDiff2 : ∀ t ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 h) t := fun t _ =>
        (hhC.differentiable_iteratedFDeriv (by norm_num : ((2 : ℕ) : WithTop ℕ∞) < 4)) t
      have hFDeriv2 : ∀ t ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (iteratedFDeriv ℝ 2 h) t‖ ≤ 1 := fun t ht => by
        rw [norm_fderiv_iteratedFDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact hh3 t ht
      have hMVT := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun t ht => hDiff2 t ht) (fun t ht => hFDeriv2 t ht) hy hx
      have hDistLe2 : ‖x - y‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hHalf : ‖x - y‖ ≤ 2 * dist x y ^ (1 / 2 : ℝ) := by
        have hd : dist x y = ‖x - y‖ := rfl
        rw [hd]
        by_cases hZero : ‖x - y‖ = 0
        · simp [hZero]
        · have hPos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
          have hPow : ‖x - y‖ = ‖x - y‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hPos]; norm_num
          have hHalfLe : ‖x - y‖ ^ (1 / 2 : ℝ) ≤ 2 := by
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hDistLe2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            exact h1.trans (by
              rw [← Real.sqrt_eq_rpow]
              calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                _ = 2 := by norm_num)
          calc
            ‖x - y‖ = ‖x - y‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := hPow
            _ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hHalfLe (Real.rpow_nonneg (norm_nonneg _) _)
      calc
        ‖iteratedFDeriv ℝ 2 h x - iteratedFDeriv ℝ 2 h y‖ ≤ 1 * ‖x - y‖ := hMVT
        _ = ‖x - y‖ := one_mul _
        _ ≤ 2 * dist x y ^ (1 / 2 : ℝ) := hHalf
  · simp [Finset.sum_range_succ]
    norm_num

/-! ### Part 3: Scaling & translation of `IsCapillarySolution`, pressure axisymmetry, and interior `C¹` + `div = 0` -/

private theorem rotation_affine_comm (θ : Real.Angle) (R₀ z₀ : ℝ) (y : Cartesian) :
    rotation θ (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) =
      R₀ • rotation θ y + EuclideanSpace.single (2 : Fin 3) z₀ := by
  ext i
  fin_cases i
  · simp [rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem rotateCartesian_affine_comm (φ R₀ z₀ : ℝ) (y : Cartesian) :
    rotateCartesian φ (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) =
      R₀ • rotateCartesian φ y + EuclideanSpace.single (2 : Fin 3) z₀ := by
  simpa only [rotation_real] using rotation_affine_comm (φ : Real.Angle) R₀ z₀ y

private theorem scaleTranslate_mem_graphTube {R₀ z₀ : ℝ} (hR₀ : 0 < R₀)
    {b h_loc : ℝ → ℝ} (hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀) (y : Cartesian) :
    y ∈ graphTube h_loc ↔ R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀ ∈ graphTube b := by
  have hz : (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) 2 = z₀ + R₀ * y 2 := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
  have hT : ‖!₂[(R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) 0,
      (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) 1]‖ = R₀ * ‖!₂[y 0, y 1]‖ := by
    have hV : !₂[(R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) 0,
        (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀) 1] = R₀ • (!₂[y 0, y 1] : Transverse) := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hV, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀]
  rw [mem_graphTube_iff, mem_graphTube_iff, hz, hT, hh (y 2), lt_div_iff₀ hR₀, mul_comm]

private theorem capillaryWallPairing_scaleTranslate {R₀ z₀ : ℝ} (hR₀ : 0 < R₀)
    {b h_loc : ℝ → ℝ} (hbC : ContDiff ℝ 2 b) (hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀)
    {φ : Cartesian → Cartesian} :
    let ψ : Cartesian → Cartesian := fun x => φ (R₀⁻¹ • (x - EuclideanSpace.single (2 : Fin 3) z₀))
    capillaryWallPairing b ψ = R₀ * capillaryWallPairing h_loc φ := by
  intro ψ
  have hh1 (t : ℝ) : deriv h_loc t = deriv b (z₀ + R₀ * t) := by
    have heq : h_loc = fun s => b (z₀ + R₀ * s) / R₀ := funext hh
    rw [heq]
    have ha : HasDerivAt (fun s : ℝ => z₀ + R₀ * s) R₀ t := by
      simpa using ((hasDerivAt_id t).const_mul R₀).const_add z₀
    have hd : HasDerivAt (fun s => b (z₀ + R₀ * s) / R₀) (deriv b (z₀ + R₀ * t) * R₀ / R₀) t :=
      ((hbC.differentiable (by norm_num) (z₀ + R₀ * t)).hasDerivAt.comp t ha).div_const R₀
    rw [hd.deriv, mul_div_cancel_right₀ _ hR₀.ne']
  have hh2 (t : ℝ) : deriv (deriv h_loc) t = R₀ * deriv (deriv b) (z₀ + R₀ * t) := by
    rw [show deriv h_loc = fun s => deriv b (z₀ + R₀ * s) from funext hh1]
    have ha : HasDerivAt (fun s : ℝ => z₀ + R₀ * s) R₀ t := by
      simpa using ((hasDerivAt_id t).const_mul R₀).const_add z₀
    have hD1 : DifferentiableAt ℝ (deriv b) (z₀ + R₀ * t) := by
      rw [← iteratedDeriv_one]
      exact hbC.differentiable_iteratedDeriv 1 (by norm_num) (z₀ + R₀ * t)
    have hd : HasDerivAt (fun s => deriv b (z₀ + R₀ * s)) (deriv (deriv b) (z₀ + R₀ * t) * R₀) t := by
      change HasDerivAt (deriv b ∘ fun s => z₀ + R₀ * s) _ t
      exact hD1.hasDerivAt.comp t ha
    rw [hd.deriv, mul_comm]
  have hNF (t : ℝ) : normalFactor b (z₀ + R₀ * t) = normalFactor h_loc t := by
    simp only [normalFactor, hh1]
  have hB_eq (t : ℝ) : b (z₀ + R₀ * t) = R₀ * h_loc t := by
    rw [hh t, mul_div_cancel₀ _ hR₀.ne']
  have hCurv (t : ℝ) : graphCurvature b (z₀ + R₀ * t) = R₀⁻¹ * graphCurvature h_loc t := by
    simp only [graphCurvature, hB_eq t, hh2 t, hNF t]
    field_simp [hR₀.ne']
  have hNorm (θ t : ℝ) : wallNormal b θ (z₀ + R₀ * t) = wallNormal h_loc θ t := by
    simp only [wallNormal, hh1, hNF]
  have hPsi (θ t : ℝ) : ψ (wallParam b θ (z₀ + R₀ * t)) = φ (wallParam h_loc θ t) := by
    have hPt : wallParam b θ (z₀ + R₀ * t) = R₀ • wallParam h_loc θ t + EuclideanSpace.single (2 : Fin 3) z₀ := by
      ext i
      fin_cases i
      · simp [wallParam, hB_eq t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp [wallParam, hB_eq t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp [wallParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [ψ, hPt, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR₀.ne', one_smul]
  let F : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature b z * inner ℝ (wallNormal b θ z) (ψ (wallParam b θ z)) *
      (b z * normalFactor b z)
  let G : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * Real.pi,
    graphCurvature h_loc t * inner ℝ (wallNormal h_loc θ t) (φ (wallParam h_loc θ t)) *
      (h_loc t * normalFactor h_loc t)
  have hFG (t : ℝ) : F (z₀ + R₀ * t) = G t := by
    dsimp only [F, G]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [hCurv t, hNorm θ t, hPsi θ t, hNF t, hB_eq t]
    field_simp [hR₀.ne']
  change (∫ z, F z) = R₀ * ∫ t, G t
  rw [← integral_add_left_eq_self F z₀]
  have hScaleInt : (∫ x : ℝ, F (z₀ + x)) = R₀ * ∫ t : ℝ, F (z₀ + R₀ * t) := by
    have hc := Measure.integral_comp_mul_left (fun x => F (z₀ + x)) R₀
    rw [abs_inv, abs_of_pos hR₀, smul_eq_mul] at hc
    calc
      (∫ x : ℝ, F (z₀ + x)) = R₀ * (R₀⁻¹ * ∫ x : ℝ, F (z₀ + x)) := by field_simp [hR₀.ne']
      _ = R₀ * ∫ t : ℝ, F (z₀ + R₀ * t) := by rw [← hc]
  rw [hScaleInt]
  exact congrArg (R₀ * ·) (integral_congr_ae (Eventually.of_forall hFG))

private theorem isOpen_graphTube_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    IsOpen (graphTube g) :=
  isOpen_graphTube hg

private structure ScaleTranslateCapillary (b h_loc : ℝ → ℝ)
    (W : Cartesian → Cartesian) (G : Cartesian → Cartesian →L[ℝ] Cartesian) (q : Cartesian → ℝ) : Prop where
  weakGrad : WeakDerivative volume (graphTube h_loc) W G
  divZero : ∀ᵐ y ∂volume.restrict (graphTube h_loc), divergenceOf (G y) = 0
  axis : ∀ φ : ℝ, ∀ᵐ y ∂volume.restrict (graphTube h_loc),
    W (rotateCartesian φ y) = rotateCartesian φ (W y)
  swirl : ∀ᵐ y ∂volume.restrict (graphTube h_loc), -y 1 * W y 0 + y 0 * W y 1 = 0
  weakTract : ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
    ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ φ y) =
      -capillaryWallPairing h_loc φ
  locallyH1 : ∀ a b', MemLp W 2 (volume.restrict (rampSlab h_loc (Icc a b'))) ∧
    MemLp G 2 (volume.restrict (rampSlab h_loc (Icc a b')))

private theorem scaleTranslate_capillary {R T R₀ z₀ : ℝ} (hR₀ : 0 < R₀)
    {b h_loc : ℝ → ℝ} (hbC : ContDiff ℝ 2 b) (hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R T b u A p) :
    let W : Cartesian → Cartesian := fun y => u (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let G : Cartesian → Cartesian →L[ℝ] Cartesian :=
      fun y => R₀ • A (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let q : Cartesian → ℝ := fun y => R₀ * p (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    ScaleTranslateCapillary b h_loc W G q := by
  intro W G q
  let c := EuclideanSpace.single (2 : Fin 3) z₀
  let Φ := dilation c R₀ hR₀.ne'
  have hΦ : ∀ y, Φ y = R₀ • y + c := fun y => by rw [dilation_apply, add_comm]
  have hbCont : Continuous b := hbC.continuous
  have hhCont : Continuous h_loc := by
    have heq : h_loc = fun t => b (z₀ + R₀ * t) / R₀ := funext hh
    rw [heq]
    exact (hbCont.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R₀
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbCont
  have hDomTube : normalizedDomain c R₀ hR₀.ne' (graphTube b) = graphTube h_loc := by
    ext y
    rw [normalizedDomain, mem_preimage, hΦ y]
    exact (scaleTranslate_mem_graphTube hR₀ hh y).symm
  have hQMP := dilation_quasiMeasurePreserving c hR₀ hTubeOpen.measurableSet
  rw [hDomTube] at hQMP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hWD := weakDerivative_dilation c hR₀ hTubeOpen.measurableSet hSol.weakGradient
    rw [hDomTube] at hWD
    change WeakDerivative volume (graphTube h_loc) (fun y => u (Φ y))
      (fun y => R₀ • A (Φ y)) at hWD
    rw [show W = fun y => u (Φ y) from funext fun y => by dsimp only [W, c]; rw [← hΦ y],
      show G = (fun y => R₀ • A (Φ y)) from funext fun y => by dsimp only [G, c]; rw [← hΦ y] ]
    exact hWD
  · filter_upwards [hQMP.ae hSol.divergenceFree] with y hy
    change divergenceOf (R₀ • A (Φ y)) = 0
    have hDivSmul : divergenceOf (R₀ • A (Φ y)) = R₀ * divergenceOf (A (Φ y)) := by
      simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hDivSmul, hy, mul_zero]
  · intro φ
    filter_upwards [hQMP.ae (hSol.axisymmetric φ)] with y hy
    change u (R₀ • rotateCartesian φ y + c) = rotateCartesian φ (u (R₀ • y + c))
    rw [← rotateCartesian_affine_comm φ R₀ z₀ y, ← hΦ y]
    exact hy
  · filter_upwards [hQMP.ae hSol.swirlFree] with y hy
    have hy' : -((Φ y) 1) * (u (Φ y)) 0 + (Φ y) 0 * (u (Φ y)) 1 = 0 := hy
    have h0 : (Φ y) 0 = R₀ * y 0 := by simp [hΦ, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : (Φ y) 1 = R₀ * y 1 := by simp [hΦ, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h0, h1] at hy'
    have hEq : -y 1 * W y 0 + y 0 * W y 1 = R₀⁻¹ * (-(R₀ * y 1) * (u (Φ y)) 0 + (R₀ * y 0) * (u (Φ y)) 1) := by
      simp only [W, hΦ y]
      field_simp [hR₀.ne']
      ring
    rw [hEq, hy', mul_zero]
  · intro φ hφ
    let ψ : Cartesian → Cartesian := fun x => φ (Φ.symm x)
    have hΦSymm : ∀ x, Φ.symm x = R₀⁻¹ • (x - c) := fun _ => rfl
    have hψC : ContDiff ℝ 1 ψ := hφ.1.comp (contDiff_dilation_symm c R₀ hR₀.ne')
    have hψSupp : ∃ N, ∀ x : Cartesian, N ≤ |x 2| → ψ x = 0 := by
      obtain ⟨N₀, hN₀⟩ := hφ.2
      refine ⟨R₀ * N₀ + |z₀|, fun x hx => ?_⟩
      apply hN₀
      have hx2 : (Φ.symm x) 2 = R₀⁻¹ * (x 2 - z₀) := by
        simp [hΦSymm, c, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hx2, abs_mul, abs_inv, abs_of_pos hR₀]
      have hSub : R₀ * N₀ ≤ |x 2 - z₀| := by
        have hTri : |x 2| - |z₀| ≤ |x 2 - z₀| := by
          have := abs_add_le (x 2 - z₀) z₀
          simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr this
        linarith
      exact (le_inv_mul_iff₀ hR₀).mpr hSub
    have hWeakψ := hSol.weakTraction ψ ⟨hψC, hψSupp⟩
    have hScalePair : capillaryWallPairing b ψ = R₀ * capillaryWallPairing h_loc φ := by
      simpa only [ψ, hΦSymm, c] using capillaryWallPairing_scaleTranslate hR₀ hbC hh
    have hFDerivψ (y : Cartesian) :
        fderiv ℝ ψ (Φ y) = R₀⁻¹ • fderiv ℝ φ y := by
      have hDφ : HasFDerivAt φ (fderiv ℝ φ y) y :=
        ((hφ.1.differentiable (by simp) y)).hasFDerivAt
      have hDSymm : HasFDerivAt Φ.symm (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian) (Φ y) := by
        simpa only [Φ.symm_apply_apply] using hasFDerivAt_dilation_symm c R₀ hR₀.ne' (Φ y)
      rw [← Φ.symm_apply_apply y] at hDφ
      have hComp := (hDφ.comp (Φ y) hDSymm).fderiv
      change fderiv ℝ ψ (Φ y) = _ at hComp
      rw [hComp]
      ext v i
      simp
    have hStressInt : ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ φ y) =
        R₀⁻¹ * ∫ x in graphTube b, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x) := by
      have hFrob (y : Cartesian) :
          frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ φ y) =
            R₀ ^ 2 * frobeniusPairing (stress 1 (p (Φ y)) (A (Φ y))) (fderiv ℝ ψ (Φ y)) := by
        have hStress : stress 1 (q y) (G y) = R₀ • stress 1 (p (Φ y)) (A (Φ y)) := by
          dsimp only [q, G]
          rw [show R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀ = Φ y from by
            change R₀ • y + c = Φ y; exact (hΦ y).symm]
          exact stress_smul_scaling R₀ (p (Φ y)) (A (Φ y))
        have hFderivEq : fderiv ℝ φ y = R₀ • fderiv ℝ ψ (Φ y) := by
          rw [hFDerivψ y, smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
        rw [hStress, hFderivEq]
        simp [frobeniusPairing, smul_apply, inner_smul_left, inner_smul_right]
        simp only [← Finset.mul_sum]
        ring
      have hInd : ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ φ y) =
          ∫ y : Cartesian, (graphTube b).indicator
            (fun x => R₀ ^ 2 * frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) (Φ y) := by
        rw [← integral_indicator (isOpen_graphTube_of_continuous hhCont).measurableSet]
        congr 1
        funext y
        by_cases hy : y ∈ graphTube h_loc
        · have hyΦ : Φ y ∈ graphTube b := by
            rw [hΦ y]
            exact (scaleTranslate_mem_graphTube hR₀ hh y).mp hy
          simp [hy, hyΦ, hFrob y]
        · have hyΦ : Φ y ∉ graphTube b := fun h =>
            hy ((scaleTranslate_mem_graphTube hR₀ hh y).mpr (by rwa [← hΦ y]))
          simp [hy, hyΦ]
      rw [hInd, integral_comp_dilation c hR₀, smul_eq_mul, integral_indicator hTubeOpen.measurableSet,
        integral_const_mul]
      field_simp [hR₀.ne']
    rw [hStressInt, hWeakψ, hScalePair]
    field_simp [hR₀.ne']
  · intro a b'
    let Ω_phys := rampSlab b (Icc (z₀ + R₀ * a) (z₀ + R₀ * b'))
    have hMeasΩ : MeasurableSet Ω_phys := by
      have hEqΩ : Ω_phys = graphTube b ∩
          {x : Cartesian | x 2 ∈ Icc (z₀ + R₀ * a) (z₀ + R₀ * b')} := by
        ext x
        simp only [Ω_phys, rampSlab, mem_inter_iff, mem_ofPred_eq, mem_graphTube_iff]
        tauto
      rw [hEqΩ]
      exact hTubeOpen.measurableSet.inter
        (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable)
    have hDomSlab : normalizedDomain c R₀ hR₀.ne' Ω_phys = rampSlab h_loc (Icc a b') := by
      ext y
      rw [normalizedDomain, mem_preimage, hΦ y]
      have hz : (R₀ • y + c) 2 = z₀ + R₀ * y 2 := by
        simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
      have hMemIcc : (R₀ • y + c) 2 ∈ Icc (z₀ + R₀ * a) (z₀ + R₀ * b') ↔ y 2 ∈ Icc a b' := by
        rw [hz]
        exact ⟨fun h => ⟨le_of_mul_le_mul_left (by linarith [h.1]) hR₀,
            le_of_mul_le_mul_left (by linarith [h.2]) hR₀⟩,
          fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
      dsimp only [Ω_phys, rampSlab, mem_ofPred_eq]
      exact and_congr hMemIcc (by dsimp only [c]; exact (scaleTranslate_mem_graphTube hR₀ hh y).symm)
    have hLoc := hSol.locallyH1 (z₀ + R₀ * a) (z₀ + R₀ * b')
    have hW : MemLp W 2 (volume.restrict (rampSlab h_loc (Icc a b'))) := by
      have hm := memLp_comp_dilation c hR₀ hMeasΩ hLoc.1
      rw [hDomSlab] at hm
      exact hm.ae_eq (Eventually.of_forall fun y => by
        dsimp only [W, Function.comp_apply, c]; rw [hΦ y])
    have hG : MemLp G 2 (volume.restrict (rampSlab h_loc (Icc a b'))) := by
      have hm := (memLp_comp_dilation c hR₀ hMeasΩ hLoc.2).const_smul R₀
      rw [hDomSlab] at hm
      exact hm.ae_eq (Eventually.of_forall fun y => by
        dsimp only [G, Pi.smul_apply, Function.comp_apply, c]; rw [hΦ y])
    exact ⟨hW, hG⟩

private theorem strain_smul_linear (r : ℝ) (M : Cartesian →L[ℝ] Cartesian) :
    strain (r • M) = r • strain M := by
  have hAdj : ContinuousLinearMap.adjoint (r • M) = r • ContinuousLinearMap.adjoint M := by
    refine ContinuousLinearMap.ext fun w => ext_inner_right ℝ fun z => ?_
    simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
  ext v i
  simp only [strain, hAdj, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private theorem sectionMean_scale_zero {R : ℝ} (hR : 0 < R) {b h₁ : ℝ → ℝ}
    (hh : ∀ t, h₁ t = b (0 + R * t) / R) {u : Cartesian → Cartesian} (z : ℝ) :
    let W : Cartesian → Cartesian := fun y => u (R • y + EuclideanSpace.single (2 : Fin 3) 0)
    sectionMean h₁ W z = sectionMean b u (R * z) := by
  intro W
  have hB_eq : b (R * z) = R * h₁ z := by
    rw [hh z, zero_add, mul_div_cancel₀ _ hR.ne']
  unfold sectionMean
  have hMap : ∀ w : Transverse,
      W (sectionPoint w z) 2 = u (sectionPoint (R • w) (R * z)) 2 := fun w => by
    have hPt : R • sectionPoint w z + EuclideanSpace.single (2 : Fin 3) 0 =
        sectionPoint (R • w) (R * z) := by
      ext i
      fin_cases i
      · simp [sectionPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · simp [sectionPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · simp [sectionPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [W, hPt]
  have hBall : (fun w : Transverse => R • w) ⁻¹' Metric.ball (0 : Transverse) (b (R * z)) =
      Metric.ball (0 : Transverse) (h₁ z) := by
    ext w
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR, hB_eq, mul_lt_mul_iff_right₀ hR]
  have hInt : (∫ w in Metric.ball (0 : Transverse) (b (R * z)), u (sectionPoint w (R * z)) 2) =
      R ^ 2 * ∫ w in Metric.ball (0 : Transverse) (h₁ z), u (sectionPoint (R • w) (R * z)) 2 := by
    have hInd := Measure.integral_comp_smul volume (fun w : Transverse =>
      (Metric.ball (0 : Transverse) (b (R * z))).indicator (fun y => u (sectionPoint y (R * z)) 2) w) R
    rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hR] at hInd
    have hIndEq : (fun w : Transverse => (Metric.ball (0 : Transverse) (b (R * z))).indicator
        (fun y => u (sectionPoint y (R * z)) 2) (R • w)) =
        (Metric.ball (0 : Transverse) (h₁ z)).indicator
          (fun w => u (sectionPoint (R • w) (R * z)) 2) := by
      funext w
      by_cases hw : w ∈ Metric.ball (0 : Transverse) (h₁ z)
      · have hwR : R • w ∈ Metric.ball (0 : Transverse) (b (R * z)) := by rwa [← hBall] at hw
        simp [hw, hwR]
      · have hwR : R • w ∉ Metric.ball (0 : Transverse) (b (R * z)) := by rwa [← hBall] at hw
        simp [hw, hwR]
    rw [hIndEq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at hInd
    calc
      (∫ w in Metric.ball (0 : Transverse) (b (R * z)), u (sectionPoint w (R * z)) 2)
          = R ^ 2 * ((R ^ 2)⁻¹ * ∫ w in Metric.ball (0 : Transverse) (b (R * z)),
              u (sectionPoint w (R * z)) 2) := by field_simp [hR.ne']
      _ = R ^ 2 * ∫ w in Metric.ball (0 : Transverse) (h₁ z), u (sectionPoint (R • w) (R * z)) 2 := by
            rw [← smul_eq_mul ((R ^ 2)⁻¹) _, ← hInd]
  rw [show (fun w => W (sectionPoint w z) 2) = fun w => u (sectionPoint (R • w) (R * z)) 2 from
    funext hMap]
  rw [hInt, hB_eq, mul_pow]
  field_simp [hR.ne', Real.pi_ne_zero]

private theorem rotation_measurePreserving_graphTube {h : ℝ → ℝ}
    (hm : MeasurableSet (graphTube h)) (θ : Real.Angle) :
    MeasurePreserving (rotation θ) (volume.restrict (graphTube h)) (volume.restrict (graphTube h)) := by
  have hPre : (rotation θ) ⁻¹' graphTube h = graphTube h := by
    ext x
    rw [mem_preimage, mem_graphTube_iff, mem_graphTube_iff]
    have hNorm : ‖!₂[(rotation θ x) 0, (rotation θ x) 1]‖ = ‖!₂[x 0, x 1]‖ := by
      have hSq : ‖!₂[(rotation θ x) 0, (rotation θ x) 1]‖ ^ 2 = ‖!₂[x 0, x 1]‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, rotation_apply, PiLp.toLp_apply]
        have hc := Real.Angle.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
    rw [hNorm, rotation_axial θ x]
  have hMP := (rotation_measurePreserving θ).restrict_preimage (s := graphTube h) hm
  rwa [hPre] at hMP

private theorem pressure_axisymmetric_of_fixedForce
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement)
    {M T : ℝ} (hM : 20 < M) (hMhalf : 1 ≤ M / 2)
    {b : ℝ → ℝ} (hbC : ContDiff ℝ 4 b)
    (hbBand : ∀ z, 1 / 2 ≤ b z ∧ b z ≤ 2)
    (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hbSmall : ∀ z, |b z - b 0| ≤ 1 / 20 ∧ |deriv b z| ≤ 1 / 40 ∧ |iteratedDeriv 2 b z| ≤ 1 / 160)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b u A p)
    (θ : Real.Angle) :
    (fun x => p (rotation θ x)) =ᵐ[volume.restrict (graphTube b)] p := by
  let R := b 0
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (hbBand 0).1
  have hR2 : R ≤ 2 := (hbBand 0).2
  let h₁ : ℝ → ℝ := fun t => b (0 + R * t) / R
  have hh₁ : ∀ t, h₁ t = b (0 + R * t) / R := fun _ => rfl
  have hh₁Cont : ContDiff ℝ 3 h₁ :=
    ((hbC.of_le (by norm_num)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R
  have hh₁Band (t : ℝ) : 9 / 10 ≤ h₁ t ∧ h₁ t ≤ 11 / 10 := by
    have hDiff : |h₁ t - 1| ≤ 1 / 10 := by
      have hbDiff : |b (0 + R * t) - R| ≤ 1 / 20 := (hbSmall (0 + R * t)).1
      rw [show h₁ t - 1 = (b (0 + R * t) - R) / R by dsimp only [h₁]; field_simp [hR0.ne'],
        abs_div, abs_of_pos hR0]
      exact (div_le_div_of_nonneg_right hbDiff hR0.le).trans (by
        rw [div_le_iff₀ hR0]
        linarith only [(hbBand 0).1])
    exact ⟨by linarith [(abs_le.mp hDiff).1], by linarith [(abs_le.mp hDiff).2]⟩
  have hh₁Deriv (t : ℝ) : |deriv h₁ t| ≤ 1 / 40 := by
    have heq : deriv h₁ t = deriv b (0 + R * t) := by
      have ha : HasDerivAt (fun s : ℝ => 0 + R * s) R t := by
        simpa using ((hasDerivAt_id t).const_mul R).const_add 0
      have hd : HasDerivAt (fun s => b (0 + R * s) / R) (deriv b (0 + R * t) * R / R) t :=
        ((hbC.differentiable (by norm_num) (0 + R * t)).hasDerivAt.comp t ha).div_const R
      rw [hd.deriv, mul_div_cancel_right₀ _ hR0.ne']
    rw [heq]
    exact (hbSmall (0 + R * t)).2.1
  have hh₁Curv (t : ℝ) : |h₁ t * deriv (deriv h₁) t| ≤ 1 / 40 := by
    have h2 : deriv (deriv h₁) t = R * deriv (deriv b) (0 + R * t) := by
      have hD1 : deriv h₁ = fun s => deriv b (0 + R * s) := by
        funext s
        have ha : HasDerivAt (fun y : ℝ => 0 + R * y) R s := by
          simpa using ((hasDerivAt_id s).const_mul R).const_add 0
        have hd : HasDerivAt (fun y => b (0 + R * y) / R) (deriv b (0 + R * s) * R / R) s :=
          ((hbC.differentiable (by norm_num) (0 + R * s)).hasDerivAt.comp s ha).div_const R
        rw [hd.deriv, mul_div_cancel_right₀ _ hR0.ne']
      rw [hD1]
      have ha : HasDerivAt (fun y : ℝ => 0 + R * y) R t := by
        simpa using ((hasDerivAt_id t).const_mul R).const_add 0
      have hDf : DifferentiableAt ℝ (deriv b) (0 + R * t) := by
        rw [← iteratedDeriv_one]
        exact hbC.differentiable_iteratedDeriv 1 (by norm_num) (0 + R * t)
      have hd : HasDerivAt (fun y => deriv b (0 + R * y)) (deriv (deriv b) (0 + R * t) * R) t := by
        change HasDerivAt (deriv b ∘ fun y => 0 + R * y) _ t
        exact hDf.hasDerivAt.comp t ha
      rw [hd.deriv, mul_comm]
    rw [h2, abs_mul, abs_mul, abs_of_pos hR0,
      show deriv (deriv b) = iteratedDeriv 2 b from by rw [iteratedDeriv_succ, iteratedDeriv_one] ]
    have h11 : |h₁ t| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [(hh₁Band t).1])]
      linarith [(hh₁Band t).2]
    have hD2 := (hbSmall (0 + R * t)).2.2
    calc
      |h₁ t| * (R * |iteratedDeriv 2 b (0 + R * t)|) ≤ 2 * (2 * (1 / 160)) :=
        mul_le_mul h11 (mul_le_mul hR2 hD2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = 1 / 40 := by norm_num
  have hh₁Out : ∀ t ∉ Icc (-(M / R)) (M / R), h₁ t = 1 := by
    intro t ht
    have hOut : 0 + R * t ∉ Icc (-M) M := by
      intro hm
      apply ht
      rw [zero_add] at hm
      exact ⟨by rw [← neg_div, div_le_iff₀ hR0]; linarith [hm.1],
        (le_div_iff₀ hR0).mpr (by linarith [hm.2])⟩
    dsimp only [h₁]
    rw [hbOut _ hOut]
    exact div_self hR0.ne'
  obtain ⟨_, _, hUnit⟩ := exists_continuousOn_fixedForceSolution_unit hB1 hC3
  have hMR : 1 ≤ M / R := hMhalf.trans (div_le_div_of_nonneg_left (by linarith) hR0 hR2)
  obtain ⟨u₀, A₀, p₀, hSol₀, _, hUnique₀, _⟩ :=
    hUnit (M / R) (T / R) h₁ hMR hh₁Cont hh₁Band hh₁Deriv hh₁Curv hh₁Out
  have hScale := scaleTranslate_capillary hR0 (hbC.of_le (by norm_num)) hh₁ hSol
  let W : Cartesian → Cartesian := fun y => u (R • y + EuclideanSpace.single (2 : Fin 3) 0)
  let G : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun y => R • A (R • y + EuclideanSpace.single (2 : Fin 3) 0)
  let q : Cartesian → ℝ := fun y => R * p (R • y + EuclideanSpace.single (2 : Fin 3) 0)
  let Φ₀ := dilation (EuclideanSpace.single (2 : Fin 3) (0 : ℝ)) R hR0.ne'
  have hΦ₀ : ∀ y, Φ₀ y = R • y + EuclideanSpace.single (2 : Fin 3) 0 :=
    fun y => by rw [dilation_apply, add_comm]
  have hTubeB : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC.continuous
  have hTube1 : IsOpen (graphTube h₁) := isOpen_graphTube_of_continuous hh₁Cont.continuous
  have hDom1 : normalizedDomain (EuclideanSpace.single (2 : Fin 3) 0) R hR0.ne' (graphTube b) =
      graphTube h₁ := by
    ext y
    rw [normalizedDomain, mem_preimage, hΦ₀ y]
    exact (scaleTranslate_mem_graphTube hR0 hh₁ y).symm
  have hQMP₀ := dilation_quasiMeasurePreserving (EuclideanSpace.single (2 : Fin 3) 0) hR0 hTubeB.measurableSet
  rw [hDom1] at hQMP₀
  have hCap₁ : IsCapillarySolution 1 (T / R) h₁ W G q := by
    refine ⟨⟨M / R + 1, fun z hz => hh₁Out z fun hm => ?_⟩, hScale.weakGrad, hScale.locallyH1, ?_, ?_,
      hScale.divZero, hScale.axis, hScale.swirl, hScale.weakTract, ?_⟩
    · have : M / R + 1 ≤ |z| := hz
      have hNeg : -(M / R) ≤ z ∧ z ≤ M / R := hm
      linarith [abs_le.mpr hNeg]
    · have hBkg : backgroundStrain 1 (T / R) = R * backgroundStrain R T := by
        simp only [backgroundStrain]
        field_simp [hR0.ne']
      have hGradEq : stretchingGradient (backgroundStrain 1 (T / R)) =
          R • stretchingGradient (backgroundStrain R T) := by
        unfold stretchingGradient
        rw [hBkg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_smul]
        congr 1
        dsimp only [stretchingRate]
        split_ifs <;> ring
      have hSt : MemLp (fun x => strain (A x - stretchingGradient (backgroundStrain R T)))
          2 (volume.restrict (graphTube b)) := hSol.strainL2
      have hPull := memLp_comp_dilation (EuclideanSpace.single (2 : Fin 3) 0) hR0 hTubeB.measurableSet hSt
      rw [hDom1] at hPull
      have hFin : MemLp (fun y => R • strain (A (Φ₀ y) - stretchingGradient (backgroundStrain R T)))
          2 (volume.restrict (graphTube h₁)) := hPull.const_smul R
      rw [show (fun y => strain (G y - stretchingGradient (backgroundStrain 1 (T / R)))) =
          fun y => R • strain (A (Φ₀ y) - stretchingGradient (backgroundStrain R T)) from by
        funext y
        have hSub : G y - stretchingGradient (backgroundStrain 1 (T / R)) =
            R • (A (Φ₀ y) - stretchingGradient (backgroundStrain R T)) := by
          dsimp only [G]
          rw [← hΦ₀ y, hGradEq]
          exact (smul_sub R (A (Φ₀ y)) (stretchingGradient (backgroundStrain R T))).symm
        rw [hSub, strain_smul_linear, hΦ₀ y] ]
      exact hFin
    · have hBkg : backgroundStrain 1 (T / R) = R * backgroundStrain R T := by
        simp only [backgroundStrain]
        field_simp [hR0.ne']
      have hPrEq : stretchingPressure 1 (backgroundStrain 1 (T / R)) =
          R * stretchingPressure R (backgroundStrain R T) := by
        simp only [stretchingPressure, hBkg]
        field_simp [hR0.ne']
      have hPr : MemLp (fun x => p x - stretchingPressure R (backgroundStrain R T))
          2 (volume.restrict (graphTube b)) := hSol.pressureL2
      have hPull := memLp_comp_dilation (EuclideanSpace.single (2 : Fin 3) 0) hR0 hTubeB.measurableSet hPr
      rw [hDom1] at hPull
      have hFin : MemLp (fun y => R * (p (Φ₀ y) - stretchingPressure R (backgroundStrain R T)))
          2 (volume.restrict (graphTube h₁)) := hPull.const_smul R
      rw [show (fun y => q y - stretchingPressure 1 (backgroundStrain 1 (T / R))) =
          fun y => R * (p (Φ₀ y) - stretchingPressure R (backgroundStrain R T)) from by
        funext y
        simp only [q, hPrEq, hΦ₀ y]
        ring]
      exact hFin
    · obtain ⟨m, hmCont, hm0, hmAe⟩ := hSol.centralMean
      refine ⟨fun z => m (R * z), hmCont.comp (continuous_const.mul continuous_id), by simpa using hm0, ?_⟩
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR0.ne').ae hmAe] with z hz
      rw [sectionMean_scale_zero hR0 hh₁ z]
      simpa only [smul_eq_mul] using hz
  have hQeq : q =ᵐ[volume.restrict (graphTube h₁)] p₀ := (hUnique₀ W G q hCap₁).2.2
  have hP0Rot := capillary_pressure_axisymmetric (hh₁Cont.of_le (by norm_num)) hSol₀ hUnique₀ θ
  have hRotMP := rotation_measurePreserving_graphTube hTube1.measurableSet θ
  have hQRot1 : (fun y => q (rotation θ y)) =ᵐ[volume.restrict (graphTube h₁)]
      (fun y => p₀ (rotation θ y)) :=
    hRotMP.quasiMeasurePreserving.ae_eq_comp hQeq
  have hQRot : (fun y => q (rotation θ y)) =ᵐ[volume.restrict (graphTube h₁)] q :=
    hQRot1.trans (hP0Rot.trans hQeq.symm)
  have hZ0 : EuclideanSpace.single (2 : Fin 3) (0 : ℝ) = 0 := by
    ext i; fin_cases i <;> simp
  have hDomSymm : normalizedDomain (EuclideanSpace.single (2 : Fin 3) 0) R⁻¹ (inv_ne_zero hR0.ne') (graphTube h₁) =
      graphTube b := by
    ext x
    rw [normalizedDomain, mem_preimage]
    have hS : dilation (EuclideanSpace.single (2 : Fin 3) (0 : ℝ)) R⁻¹ (inv_ne_zero hR0.ne') x =
        R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0 := by
      rw [dilation_apply, add_comm]
    rw [hS, scaleTranslate_mem_graphTube hR0 hh₁]
    have hEqX : R • (R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0) +
        EuclideanSpace.single (2 : Fin 3) 0 = x := by
      rw [hZ0, add_zero, add_zero, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    rw [hEqX]
  have hQMPSymm := dilation_quasiMeasurePreserving (EuclideanSpace.single (2 : Fin 3) 0)
    (inv_pos.mpr hR0) hTube1.measurableSet
  rw [hDomSymm] at hQMPSymm
  filter_upwards [hQMPSymm.ae hQRot] with x hx
  have hS : dilation (EuclideanSpace.single (2 : Fin 3) (0 : ℝ)) R⁻¹ (inv_ne_zero hR0.ne') x =
      R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0 := by
    rw [dilation_apply, add_comm]
  rw [hS] at hx
  have hRotComm : R • rotation θ (R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0) +
      EuclideanSpace.single (2 : Fin 3) 0 = rotation θ x := by
    rw [hZ0, add_zero, add_zero, map_smul, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  have hIdX : R • (R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0) +
      EuclideanSpace.single (2 : Fin 3) 0 = x := by
    rw [hZ0, add_zero, add_zero, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  change R * p (R • rotation θ (R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0) +
      EuclideanSpace.single (2 : Fin 3) 0) =
    R * p (R • (R⁻¹ • x + EuclideanSpace.single (2 : Fin 3) 0) +
      EuclideanSpace.single (2 : Fin 3) 0) at hx
  rw [hRotComm, hIdX] at hx
  exact mul_left_cancel₀ hR0.ne' hx

private theorem lateralPairing_eq_neg_capillaryWallPairing {h : ℝ → ℝ}
    {vFun : Cartesian → Cartesian} (_hvCont : ContDiff ℝ 1 vFun)
    (hvEnd : EndSupportedTest vFun) (hhPos : ∀ z, h z ≠ 0) :
    lateralPairing h 1 vFun (fun θ z => capillaryWallTraction h (wallPoint h θ z)) =
      -capillaryWallPairing h vFun := by
  have hIntegrand (z : ℝ) :
      lateralAreaDensity h z * ∫ θ : Real.Angle,
          inner ℝ (vFun (wallPoint h θ z)) (capillaryWallTraction h (wallPoint h θ z))
          ∂angleHaar =
        -(∫ θ in (0 : ℝ)..2 * Real.pi,
          graphCurvature h z * inner ℝ (wallNormal h θ z) (vFun (wallParam h θ z)) *
            (h z * normalFactor h z)) := by
    have hPre : (∫ θ : Real.Angle, inner ℝ (vFun (wallPoint h θ z))
          (capillaryWallTraction h (wallPoint h θ z)) ∂angleHaar) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          inner ℝ (vFun (wallPoint h (θ : Real.Angle) z))
            (capillaryWallTraction h (wallPoint h (θ : Real.Angle) z)) := by
      have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      let g : Real.Angle → ℝ := fun θ =>
        inner ℝ (vFun (wallPoint h θ z)) (capillaryWallTraction h (wallPoint h θ z))
      have h1 : (∫ θ : Real.Angle, g θ ∂angleHaar) =
          (2 * Real.pi)⁻¹ • ∫ θ : AddCircle (2 * Real.pi), g θ :=
        AddCircle.integral_haarAddCircle (T := 2 * Real.pi) (f := g)
      have h2 : (∫ θ in (0 : ℝ)..2 * Real.pi, g (θ : Real.Angle)) =
          ∫ θ : AddCircle (2 * Real.pi), g θ := by
        have hCoe : ∀ θ : ℝ, (θ : Real.Angle) = (θ : AddCircle (2 * Real.pi)) := fun _ => rfl
        simpa [zero_add, hCoe] using AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g
      rw [h1, ← h2, smul_eq_mul]
    rw [hPre, lateralAreaDensity]
    have hPi : (2 * Real.pi * h z * normalFactor h z) * ((2 * Real.pi)⁻¹) =
        h z * normalFactor h z := by
      field_simp [Real.pi_ne_zero]
    change (2 * Real.pi * h z * √(1 + deriv h z ^ 2)) * ((2 * Real.pi)⁻¹ * _) = _
    rw [← mul_assoc]
    have hNF : √(1 + deriv h z ^ 2) = normalFactor h z := rfl
    rw [hNF, hPi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [capillaryWallTraction_wallPoint (hhPos z) (θ : Real.Angle), inner_smul_right,
      real_inner_comm]
    have hWP : wallPoint h (θ : Real.Angle) z = wallParam h θ z := by
      ext i
      fin_cases i
      · simp [wallPoint, wallParam, meridianPoint, rotation_apply]; ring
      · simp [wallPoint, wallParam, meridianPoint, rotation_apply]; ring
      · simp [wallPoint, wallParam, meridianPoint, rotation_apply]
    have hWN : wallNormalAngle h (θ : Real.Angle) z = wallNormal h θ z := by
      ext i
      fin_cases i <;> simp [wallNormalAngle, wallNormal]
    rw [hWP, hWN]
    ring
  obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
  unfold lateralPairing capillaryWallPairing
  have hComplZero : ∀ z ∉ Ioo (-1 : ℝ) 1,
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        graphCurvature h z * inner ℝ (wallNormal h θ z) (vFun (wallParam h θ z)) *
          (h z * normalFactor h z)) = 0 := by
    intro z hz
    have hzJ : z ∉ J := fun hm => hz (hJSub hm)
    have hZeroTheta : ∀ θ, vFun (wallParam h θ z) = 0 := fun θ => (hJv (wallParam h θ z) hzJ).1
    simp [hZeroTheta]
  rw [← integral_neg]
  have hEq : ∫ z in Ioo (-1 : ℝ) 1,
      lateralAreaDensity h z * ∫ θ : Real.Angle,
        inner ℝ (vFun (wallPoint h θ z)) (capillaryWallTraction h (wallPoint h θ z)) ∂angleHaar =
      ∫ z in Ioo (-1 : ℝ) 1,
        -(∫ θ in (0 : ℝ)..2 * Real.pi,
          graphCurvature h z * inner ℝ (wallNormal h θ z) (vFun (wallParam h θ z)) *
            (h z * normalFactor h z)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z _
    exact hIntegrand z
  rw [hEq, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  rw [hComplZero z hz, neg_zero]

private theorem slabWeakSolution_capillary_patch
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement)
    {M T z₀ : ℝ} (hM : 20 < M) (hMhalf : 1 ≤ M / 2)
    {b : ℝ → ℝ} (hbC : ContDiff ℝ 4 b)
    (hbBand : ∀ z, 1 / 2 ≤ b z ∧ b z ≤ 2)
    (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hbSmall : ∀ z, |b z - b 0| ≤ 1 / 20 ∧ |deriv b z| ≤ 1 / 40 ∧ |iteratedDeriv 2 b z| ≤ 1 / 160)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b u A p) :
    let R₀ := b z₀
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    let W : Cartesian → Cartesian := fun y => u (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let G : Cartesian → Cartesian →L[ℝ] Cartesian :=
      fun y => R₀ • A (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let q : Cartesian → ℝ := fun y => R₀ * p (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    SlabWeakSolution h_loc W G q 0 0 0 (capillaryWallTraction h_loc) := by
  intro R₀ h_loc W G q
  have hR₀ : 0 < R₀ := lt_of_lt_of_le (by norm_num) (hbBand z₀).1
  have hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀ := fun _ => rfl
  have hhCont : ContDiff ℝ 4 h_loc :=
    (hbC.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
  have hhPos : ∀ t, 0 < h_loc t := fun t => div_pos (lt_of_lt_of_le (by norm_num) (hbBand _).1) hR₀
  have hScale := scaleTranslate_capillary hR₀ (hbC.of_le (by norm_num)) hh hSol
  let c := EuclideanSpace.single (2 : Fin 3) z₀
  let Φ := dilation c R₀ hR₀.ne'
  have hΦ : ∀ y, Φ y = R₀ • y + c := fun y => by rw [dilation_apply, add_comm]
  have hUnitSubTube : unitSlab h_loc 1 ⊆ graphTube h_loc := fun y hy => hy.2
  have hUnitSubSlab : unitSlab h_loc 1 ⊆ rampSlab h_loc (Icc (-1) 1) := fun y hy =>
    ⟨⟨(abs_lt.mp hy.1).1.le, (abs_lt.mp hy.1).2.le⟩, hy.2⟩
  have hMeasUnit : MeasurableSet (unitSlab h_loc 1) :=
    (isOpen_unitSlab fun _ _ => hhCont.continuous.continuousAt).measurableSet
  have hRestUnit : volume.restrict (unitSlab h_loc 1) ≤ volume.restrict (graphTube h_loc) :=
    Measure.restrict_mono hUnitSubTube le_rfl
  have hRestSlab : volume.restrict (unitSlab h_loc 1) ≤ volume.restrict (rampSlab h_loc (Icc (-1) 1)) :=
    Measure.restrict_mono hUnitSubSlab le_rfl
  have hLoc := hScale.locallyH1 (-1) 1
  have hVelMem : MemLp W 2 (volume.restrict (unitSlab h_loc 1)) := hLoc.1.mono_measure hRestSlab
  have hGradMem : MemLp G 2 (volume.restrict (unitSlab h_loc 1)) := hLoc.2.mono_measure hRestSlab
  have hPresMem : MemLp q 2 (volume.restrict (unitSlab h_loc 1)) := by
    have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC.continuous
    have hDomTube : normalizedDomain c R₀ hR₀.ne' (graphTube b) = graphTube h_loc := by
      ext y; rw [normalizedDomain, mem_preimage, hΦ y]; exact (scaleTranslate_mem_graphTube hR₀ hh y).symm
    have hSub : unitSlab h_loc 1 ⊆ normalizedDomain c R₀ hR₀.ne' (graphTube b) := by
      rw [hDomTube]; exact hUnitSubTube
    have hPrPull := (memLp_comp_dilation c hR₀ hTubeOpen.measurableSet hSol.pressureL2).mono_measure
      (Measure.restrict_mono hSub le_rfl)
    have hConst : MemLp (fun _ : Cartesian =>
        R₀ * stretchingPressure (b 0) (backgroundStrain (b 0) T)) 2 (volume.restrict (unitSlab h_loc 1)) := by
      have hBnd : unitSlab h_loc 1 ⊆ Metric.closedBall 0 5 := fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hY01 : ‖!₂[y 0, y 1]‖ ≤ 4 := by
          have h1 : h_loc (y 2) ≤ 4 :=
            (div_le_div_of_nonneg_right (hbBand _).2 hR₀.le).trans (by
              rw [div_le_iff₀ hR₀]; linarith only [(hbBand z₀).1])
          exact (hy.2.le.trans h1)
        have hY2 : |y 2| ≤ 1 := hy.1.le
        have hSq : ‖y‖ ^ 2 ≤ 5 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hTr : y 0 ^ 2 + y 1 ^ 2 = ‖!₂[y 0, y 1]‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            simp
          have h16 : ‖!₂[y 0, y 1]‖ ^ 2 ≤ 4 ^ 2 :=
            (sq_le_sq₀ (norm_nonneg (!₂[y 0, y 1])) (by norm_num)).mpr hY01
          have h1 : y 2 ^ 2 ≤ 1 := by rw [← sq_abs (y 2)]; nlinarith [hY2, abs_nonneg (y 2)]
          linarith [hTr, h16, h1]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hSq
      have : IsFiniteMeasure (volume.restrict (unitSlab h_loc 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBnd).trans_lt measure_closedBall_lt_top⟩
      exact memLp_const _
    have hSum := (hPrPull.const_smul R₀).add hConst
    refine hSum.ae_eq (Eventually.of_forall fun y => ?_)
    simp [q]
    ring
  have hWeakGrad : WeakDerivative volume (unitSlab h_loc 1) W G :=
    weakDerivative_mono hUnitSubTube hMeasUnit
      (isOpen_graphTube_of_continuous hhCont.continuous).measurableSet hScale.weakGrad
  have hSymm : AppA.Lemma02SlabSymmetry.SlabSymmetric h_loc 1 W :=
    ⟨fun θ => (hScale.axis θ).filter_mono (ae_mono hRestUnit),
     hScale.swirl.filter_mono (ae_mono hRestUnit)⟩
  have hPAxis : ∀ θ : Real.Angle,
      (fun y => q (rotation θ y)) =ᵐ[volume.restrict (unitSlab h_loc 1)] q := by
    intro θ
    have hP := pressure_axisymmetric_of_fixedForce hB1 hC3 hM hMhalf hbC hbBand hbOut hbSmall hSol θ
    have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC.continuous
    have hQMP := dilation_quasiMeasurePreserving c hR₀ hTubeOpen.measurableSet
    rw [show normalizedDomain c R₀ hR₀.ne' (graphTube b) = graphTube h_loc by
      ext y; rw [normalizedDomain, mem_preimage, hΦ y]; exact (scaleTranslate_mem_graphTube hR₀ hh y).symm] at hQMP
    have hQ : (fun y => q (rotation θ y)) =ᵐ[volume.restrict (graphTube h_loc)] q := by
      filter_upwards [hQMP.ae hP] with y hy
      dsimp only [q]
      rw [← rotation_affine_comm θ R₀ z₀ y, show R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀ = Φ y from by
        change R₀ • y + c = Φ y; exact (hΦ y).symm]
      dsimp only [Φ] at hy ⊢
      rw [hy]
    exact hQ.filter_mono (ae_mono hRestUnit)
  have hDiv : ∀ᵐ y ∂volume.restrict (unitSlab h_loc 1), divergenceOf (G y) = 0 :=
    hScale.divZero.filter_mono (ae_mono hRestUnit)
  refine ⟨hVelMem, hGradMem, hPresMem, hWeakGrad, hSymm, hPAxis, hDiv, fun v hvC hvEnd _ _ => ?_⟩
  have hvTube : IsTubeTest v := ⟨hvC, by
    obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
    exact ⟨1, fun x hx => (hJv x fun hm => absurd (abs_lt.mpr (hJSub hm)) (not_lt.mpr hx)).1⟩⟩
  have hTr := hScale.weakTract v hvTube
  have hUnitEq : ∫ y in unitSlab h_loc 1, frobeniusPairing (stress 1 (q y) (G y) + (0 : Cartesian → Tensor) y) (fderiv ℝ v y) =
      ∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y) := by
    have hTubeLocOpen : IsOpen (graphTube h_loc) := isOpen_graphTube_of_continuous hhCont.continuous
    have h1 : (∫ y in unitSlab h_loc 1, frobeniusPairing (stress 1 (q y) (G y) + (0 : Cartesian → Tensor) y) (fderiv ℝ v y)) =
        ∫ y : Cartesian, (unitSlab h_loc 1).indicator
          (fun x => frobeniusPairing (stress 1 (q x) (G x)) (fderiv ℝ v x)) y := by
      rw [← integral_indicator hMeasUnit]
      congr 1; funext y; by_cases hy : y ∈ unitSlab h_loc 1 <;> simp [hy]
    have h2 : (∫ y in graphTube h_loc, frobeniusPairing (stress 1 (q y) (G y)) (fderiv ℝ v y)) =
        ∫ y : Cartesian, (graphTube h_loc).indicator
          (fun x => frobeniusPairing (stress 1 (q x) (G x)) (fderiv ℝ v x)) y :=
      (integral_indicator hTubeLocOpen.measurableSet).symm
    rw [h1, h2]
    congr 1
    funext y
    by_cases hyU : y ∈ unitSlab h_loc 1
    · simp [hyU, hUnitSubTube hyU]
    · by_cases hyG : y ∈ graphTube h_loc
      · obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
        have hyNotJ : y 2 ∉ J := fun hm => hyU ⟨abs_lt.mpr (hJSub hm), hyG⟩
        simp [hyU, hyG, frobeniusPairing, (hJv y hyNotJ).2]
      · simp [hyU, hyG]
  rw [hUnitEq, hTr]
  have hPair : lateralPairing h_loc 1 v (fun θ z => capillaryWallTraction h_loc (wallPoint h_loc θ z)) =
      -capillaryWallPairing h_loc v :=
    lateralPairing_eq_neg_capillaryWallPairing hvC hvEnd (fun z => (hhPos z).ne')
  rw [hPair]
  simp

private theorem contDiffOn_and_divZero_fixedForceVelocity
    (hB1 : AppB.Lemma01Statement.statement) (hC3 : AppC.Lemma03Statement.statement)
    {M T : ℝ} (hM : 20 < M) (hMhalf : 1 ≤ M / 2)
    {b : ℝ → ℝ} (hbC : ContDiff ℝ 4 b)
    (hbBand : ∀ z, 1 / 2 ≤ b z ∧ b z ≤ 2)
    (hbOut : ∀ z ∉ Icc (-M) M, b z = b 0)
    (hbSmall : ∀ z, |b z - b 0| ≤ 1 / 20 ∧ |deriv b z| ≤ 1 / 40 ∧ |iteratedDeriv 2 b z| ≤ 1 / 160 ∧
      |iteratedDeriv 3 b z| ≤ 1 / 16)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution (b 0) T b u A p)
    (huContCl : ContinuousOn u (closure (graphTube b))) :
    ContDiffOn ℝ 1 u (graphTube b) ∧
    (∀ x ∈ graphTube b, divergenceOf (fderiv ℝ u x) = 0) := by
  obtain ⟨_, _, hL1⟩ := hB1 1 (1 / 2) 10 le_rfl (by norm_num) (by norm_num)
  have hPatch (z₀ : ℝ) :
      let R₀ := b z₀
      let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
      let Φ := dilation (EuclideanSpace.single (2 : Fin 3) z₀) R₀
        (lt_of_lt_of_le (by norm_num) (hbBand z₀).1).ne'
      ContDiffOn ℝ 1 u (Φ '' unitSlab h_loc (1 / 2)) ∧
      (∀ x ∈ Φ '' unitSlab h_loc (1 / 2), divergenceOf (fderiv ℝ u x) = 0) := by
    intro R₀ h_loc Φ
    have hR₀ : 0 < R₀ := lt_of_lt_of_le (by norm_num) (hbBand z₀).1
    have hR₀2 : R₀ ≤ 2 := (hbBand z₀).2
    have hΦ : ∀ y, Φ y = R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀ :=
      fun y => by rw [dilation_apply, add_comm]
    have hh : ∀ t, h_loc t = b (z₀ + R₀ * t) / R₀ := fun _ => rfl
    have hhC : ContDiff ℝ 4 h_loc :=
      (hbC.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
    have hhPos : ∀ t, 0 < h_loc t := fun t => div_pos (lt_of_lt_of_le (by norm_num) (hbBand _).1) hR₀
    have hh0 : ∀ t ∈ Icc (-1 : ℝ) 1, |h_loc t| ≤ 4 := fun t _ => by
      rw [abs_of_pos (hhPos t)]
      exact (div_le_div_of_nonneg_right (hbBand _).2 hR₀.le).trans (by
        rw [div_le_iff₀ hR₀]; linarith only [(hbBand z₀).1])
    have hh1 : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv h_loc t| ≤ 1 := fun t _ => by
      rw [← iteratedDeriv_one, iteratedDeriv_scale_translate_apply hbC (by omega : 1 ≤ 4) t,
        pow_one, div_self hR₀.ne', one_mul, iteratedDeriv_one]
      exact (hbSmall _).2.1.trans (by norm_num)
    have hh2 : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 h_loc t| ≤ 1 := fun t _ => by
      rw [iteratedDeriv_scale_translate_apply hbC (by omega : 2 ≤ 4) t, pow_two,
        mul_div_cancel_right₀ _ hR₀.ne', abs_mul, abs_of_pos hR₀]
      exact (mul_le_mul hR₀2 (hbSmall _).2.2.1 (abs_nonneg _) (by positivity)).trans (by norm_num)
    have hh3 : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 h_loc t| ≤ 1 := fun t _ => by
      rw [iteratedDeriv_scale_translate_apply hbC (by omega : 3 ≤ 4) t, pow_succ _ 2,
        show R₀ ^ 2 * R₀ / R₀ = R₀ ^ 2 by field_simp [hR₀.ne'], abs_mul, abs_pow, abs_of_pos hR₀]
      have hSq : R₀ ^ 2 ≤ 4 := by nlinarith
      exact (mul_le_mul hSq (hbSmall _).2.2.2 (abs_nonneg _) (by positivity)).trans (by norm_num)
    have hhBandIoo : ∀ t ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h_loc t ∧ h_loc t ≤ 11 / 10 := fun t ht => by
      have hDiff : |b (z₀ + R₀ * t) - b z₀| ≤ 1 / 40 * (R₀ * |t|) := by
        have hSeg : |z₀ + R₀ * t - z₀| = R₀ * |t| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hR₀]
        have hBndF : ∀ x : ℝ, ‖fderiv ℝ b x‖ ≤ (1 / 40 : ℝ) := fun x => by
          have hd := (hbC.differentiable (by norm_num) x).hasDerivAt.hasFDerivAt.fderiv
          rw [hd]
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, mul_comm |v| |deriv b x|]
          exact mul_le_mul_of_nonneg_right (hbSmall x).2.1 (abs_nonneg v)
        rcases le_total z₀ (z₀ + R₀ * t) with hle | hle
        · have hmvt' := (convex_Icc z₀ (z₀ + R₀ * t)).norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => (hbC.differentiable (by norm_num) x))
            (fun x _ => hBndF x)
            (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          simpa only [Real.norm_eq_abs, hSeg] using hmvt'
        · have hmvt' := (convex_Icc (z₀ + R₀ * t) z₀).norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => (hbC.differentiable (by norm_num) x))
            (fun x _ => hBndF x)
            (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          simpa only [Real.norm_eq_abs, abs_sub_comm (b z₀) (b (z₀ + R₀ * t)),
            abs_sub_comm z₀ (z₀ + R₀ * t), hSeg] using hmvt'
      have htAbs : |t| ≤ 1 := abs_le.mpr (Ioo_subset_Icc_self ht)
      have hRel : |h_loc t - 1| ≤ 1 / 10 := by
        rw [show h_loc t - 1 = (b (z₀ + R₀ * t) - R₀) / R₀ by dsimp only [h_loc]; field_simp [hR₀.ne'] ]
        change |(b (z₀ + R₀ * t) - b z₀) / R₀| ≤ 1 / 10
        rw [abs_div, abs_of_pos hR₀]
        calc
          |b (z₀ + R₀ * t) - b z₀| / R₀ ≤ (1 / 40 * (R₀ * |t|)) / R₀ :=
            div_le_div_of_nonneg_right hDiff hR₀.le
          _ = 1 / 40 * |t| := by field_simp [hR₀.ne']
          _ ≤ 1 / 40 * 1 := mul_le_mul_of_nonneg_left htAbs (by norm_num)
          _ ≤ 1 / 10 := by norm_num
      exact ⟨by linarith [(abs_le.mp hRel).1], by linarith [(abs_le.mp hRel).2]⟩
    obtain ⟨Jh, hBudget⟩ := closedPatchJets_holderBudget_local hhC hh0 hh1 hh2 hh3
    let W : Cartesian → Cartesian := fun y => u (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let G : Cartesian → Cartesian →L[ℝ] Cartesian :=
      fun y => R₀ • A (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    let q : Cartesian → ℝ := fun y => R₀ * p (R₀ • y + EuclideanSpace.single (2 : Fin 3) z₀)
    have hWeakSlab := slabWeakSolution_capillary_patch hB1 hC3 hM hMhalf hbC hbBand hbOut
      (fun z => ⟨(hbSmall z).1, (hbSmall z).2.1, (hbSmall z).2.2.1⟩) hSol (z₀ := z₀)
    obtain ⟨Bg, hBg⟩ := holderData_polarTraction_capillary (hhC.of_le (by norm_num)) hhPos
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hS1Open : IsOpen (unitSlab h_loc 1) :=
      isOpen_unitSlab fun _ _ => hhC.continuous.continuousAt
    have hF0 := forceBound_zero_fun (unitSlab h_loc 1) (1 / 2 : ℝ)
    have hΦ0 := holderData_zero_fun (E := Cartesian) (F := Tensor) hS1Open (k := 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hq0 := holderData_zero_fun (E := Cartesian) (F := ℝ) hS1Open (k := 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    obtain ⟨Wr, _, _, _, hWrEq, _, ⟨Jr, _, _, _, _⟩, _, _⟩ :=
      hL1 h_loc Jh hhBandIoo hBudget W G q 0 0 0 (capillaryWallTraction h_loc) 0 0 0 Bg
        hWeakSlab hF0 hΦ0 hq0 hBg
    have hOpenHalf : IsOpen (unitSlab h_loc (1 / 2)) :=
      isOpen_unitSlab fun _ _ => hhC.continuous.continuousAt
    have hWCont : ContinuousOn W (closure (unitSlab h_loc (1 / 2))) := by
      rw [show W = u ∘ Φ from funext fun y => by dsimp only [W]; rw [← hΦ y]; rfl]
      refine huContCl.comp Φ.continuous.continuousOn ?_
      intro y hy
      have hyCl : y ∈ closure (graphTube h_loc) :=
        closure_mono (fun w hw => hw.2) hy
      have hImg : Φ '' graphTube h_loc = graphTube b := by
        ext x
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, rfl⟩; rw [hΦ w]; exact (scaleTranslate_mem_graphTube hR₀ hh w).mp hw
        · intro hx
          refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
          rw [scaleTranslate_mem_graphTube hR₀ hh, ← hΦ, Φ.apply_symm_apply]; exact hx
      have hMaps : MapsTo Φ (closure (graphTube h_loc)) (closure (graphTube b)) :=
        (isClosed_closure.preimage Φ.continuous).closure_subset_iff.mpr fun x hx =>
          subset_closure (by rw [← hImg]; exact ⟨x, hx, rfl⟩)
      exact hMaps hyCl
    let Jr0 : Cartesian → Cartesian := fun y => Jr.jet 0 y (fun _ => 0)
    have hJr0Cont : ContinuousOn Jr0 (closure (unitSlab h_loc (1 / 2))) := by
      have hEv : Continuous (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian
          (fun _ => 0)) := ContinuousLinearMap.continuous _
      exact hEv.comp_continuousOn (Jr.continuous 0 (Nat.zero_le 1))
    have hAeJr0 : Jr0 =ᵐ[volume.restrict (unitSlab h_loc (1 / 2))] W := by
      filter_upwards [ae_restrict_mem hOpenHalf.measurableSet, hWrEq] with y hy hWy
      dsimp only [Jr0]
      rw [Jr.agree 0 (Nat.zero_le 1) hy, iteratedFDerivWithin_zero_apply, hWy]
    have hEqW_Jr0 : Set.EqOn Jr0 W (closure (unitSlab h_loc (1 / 2))) :=
      eqOn_closure_of_ae_eq_open hOpenHalf hJr0Cont hWCont hAeJr0
    have hEqW_Wr : Set.EqOn Wr W (unitSlab h_loc (1 / 2)) := fun y hy => by
      have h1 : Wr y = Jr0 y := by
        dsimp only [Jr0]
        rw [Jr.agree 0 (Nat.zero_le 1) hy, iteratedFDerivWithin_zero_apply]
      rw [h1, hEqW_Jr0 (subset_closure hy)]
    have hWContDiff : ContDiffOn ℝ 1 W (unitSlab h_loc (1 / 2)) :=
      Jr.contDiffOn.congr fun y hy => (hEqW_Wr hy).symm
    have hHalfSub1 : unitSlab h_loc (1 / 2) ⊆ unitSlab h_loc 1 := fun y hy =>
      ⟨by linarith [hy.1], hy.2⟩
    have hWD_W : WeakDerivative volume (unitSlab h_loc (1 / 2)) W (fderiv ℝ W) :=
      weakDerivative_of_contDiffOn hOpenHalf hWContDiff
    have hWD_G : WeakDerivative volume (unitSlab h_loc (1 / 2)) W G :=
      weakDerivative_mono hHalfSub1 hOpenHalf.measurableSet
        (isOpen_unitSlab fun _ _ => hhC.continuous.continuousAt).measurableSet hWeakSlab.weakGradient
    have hHalfBnd : unitSlab h_loc (1 / 2) ⊆ Metric.closedBall 0 5 := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy2 : |y 2| ≤ 1 := by linarith [hy.1]
      have hy01 : ‖!₂[y 0, y 1]‖ ≤ 4 := hy.2.le.trans (by
        have h4 := hh0 (y 2) (abs_le.mp hy2)
        exact (le_abs_self _).trans h4)
      have hSq : ‖y‖ ^ 2 ≤ 5 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hTr : y 0 ^ 2 + y 1 ^ 2 = ‖!₂[y 0, y 1]‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        have h16 : ‖!₂[y 0, y 1]‖ ^ 2 ≤ 4 ^ 2 :=
          (sq_le_sq₀ (norm_nonneg (!₂[y 0, y 1])) (by norm_num)).mpr hy01
        have h1 : y 2 ^ 2 ≤ 1 := by rw [← sq_abs (y 2)]; nlinarith [hy2, abs_nonneg (y 2)]
        linarith [hTr, h16, h1]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hSq
    have : IsFiniteMeasure (volume.restrict (unitSlab h_loc (1 / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hHalfBnd).trans_lt measure_closedBall_lt_top⟩
    have hFderivAe (e : Cartesian) :
        ∀ᵐ y ∂volume.restrict (unitSlab h_loc (1 / 2)), fderiv ℝ W y e = G y e := by
      have hIntLoc : LocallyIntegrableOn (fun y => fderiv ℝ W y e - G y e)
          (unitSlab h_loc (1 / 2)) volume := by
        have h1 : ContinuousOn (fun y => fderiv ℝ W y e) (unitSlab h_loc (1 / 2)) :=
          (hWContDiff.continuousOn_fderiv_of_isOpen hOpenHalf (by simp)).clm_apply continuousOn_const
        have hGSub : MemLp G 2 (volume.restrict (unitSlab h_loc (1 / 2))) :=
          hWeakSlab.gradient_memLp.mono_measure (Measure.restrict_mono hHalfSub1 le_rfl)
        have h2 : IntegrableOn (fun y => G y e) (unitSlab h_loc (1 / 2)) volume :=
          ((ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hGSub).integrable (by norm_num)
        exact (h1.locallyIntegrableOn hOpenHalf.measurableSet).sub h2.locallyIntegrableOn
      have hTestZero : ∀ ψ : Cartesian → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ unitSlab h_loc (1 / 2) →
          ∫ y : Cartesian, ψ y • (fderiv ℝ W y e - G y e) = 0 := by
        intro ψ hψC hψK hψU
        have h1 := hWD_W e ψ hψC hψK hψU
        have h2 := hWD_G e ψ hψC hψK hψU
        have hEq1 : ∫ y in unitSlab h_loc (1 / 2), ψ y • (fderiv ℝ W y e) =
            ∫ y in unitSlab h_loc (1 / 2), ψ y • (G y e) :=
          neg_inj.mp (h1.symm.trans h2)
        have hCompl : ∀ y ∉ unitSlab h_loc (1 / 2), ψ y • (fderiv ℝ W y e - G y e) = 0 := by
          intro y hy
          have hy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hψU hm)
          rw [hy0, zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hCompl]
        let F₁ : Cartesian → Cartesian := fun y => ψ y • fderiv ℝ W y e
        let F₂ : Cartesian → Cartesian := fun y => ψ y • G y e
        have hF₁Cont : Continuous F₁ := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ unitSlab h_loc (1 / 2)
          · have hψA : ContinuousAt ψ y := hψC.continuous.continuousAt
            have hFA : ContinuousAt (fun w => fderiv ℝ W w e) y :=
              ((hWContDiff.continuousOn_fderiv_of_isOpen hOpenHalf (by simp)).clm_apply
                continuousOn_const).continuousAt (hOpenHalf.mem_nhds hy)
            exact hψA.smul hFA
          · have hyOut : y ∉ tsupport ψ := fun hm => hy (hψU hm)
            have hZero : F₁ =ᶠ[𝓝 y] 0 :=
              mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hyOut) (fun w hw => by
                change ψ w • fderiv ℝ W w e = 0
                rw [image_eq_zero_of_notMem_tsupport hw, zero_smul])
            exact continuousAt_const.congr hZero.symm
        have hF₁K : HasCompactSupport F₁ :=
          hψK.mono fun _ hx h0 => hx (by simp [F₁, h0])
        have hInt₁ : IntegrableOn F₁ (unitSlab h_loc (1 / 2)) volume :=
          (hF₁Cont.integrable_of_hasCompactSupport hF₁K).integrableOn
        have hInt₂ : IntegrableOn F₂ (unitSlab h_loc (1 / 2)) volume := by
          have hGSub : MemLp G 2 (volume.restrict (unitSlab h_loc (1 / 2))) :=
            hWeakSlab.gradient_memLp.mono_measure (Measure.restrict_mono hHalfSub1 le_rfl)
          have hGe : IntegrableOn (fun y => G y e) (unitSlab h_loc (1 / 2)) volume :=
            ((ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hGSub).integrable (by norm_num)
          obtain ⟨Cψ, hCψ⟩ := hψK.exists_bound_of_continuousOn hψC.continuous.continuousOn
          exact hGe.bdd_smul (max Cψ 0) hψC.continuous.aestronglyMeasurable
            (Eventually.of_forall fun y => by
              by_cases hy : y ∈ tsupport ψ
              · exact (hCψ y hy).trans (le_max_left _ _)
              · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
                exact le_max_right _ _)
        have hSubEq : (fun y => ψ y • (fderiv ℝ W y e - G y e)) = fun y => F₁ y - F₂ y := by
          funext y; simp [F₁, F₂, smul_sub]
        rw [hSubEq, integral_sub hInt₁ hInt₂]
        change (∫ y in unitSlab h_loc (1 / 2), ψ y • fderiv ℝ W y e) -
            (∫ y in unitSlab h_loc (1 / 2), ψ y • G y e) = 0
        rw [hEq1, sub_self]
      have hZeroAe := hOpenHalf.ae_eq_zero_of_integral_contDiff_smul_eq_zero hIntLoc hTestZero
      rw [ae_restrict_iff' hOpenHalf.measurableSet]
      filter_upwards [hZeroAe] with y hy hyMem
      exact sub_eq_zero.mp (hy hyMem)
    have hDivWAe : ∀ᵐ y ∂volume.restrict (unitSlab h_loc (1 / 2)), divergenceOf (fderiv ℝ W y) = 0 := by
      have h0 := hFderivAe (EuclideanSpace.single (0 : Fin 3) 1)
      have h1 := hFderivAe (EuclideanSpace.single (1 : Fin 3) 1)
      have h2 := hFderivAe (EuclideanSpace.single (2 : Fin 3) 1)
      have hDivG : ∀ᵐ y ∂volume.restrict (unitSlab h_loc (1 / 2)), divergenceOf (G y) = 0 :=
        hWeakSlab.divergence.filter_mono (ae_mono (Measure.restrict_mono hHalfSub1 le_rfl))
      filter_upwards [h0, h1, h2, hDivG] with y hy0 hy1 hy2 hyG
      simp only [divergenceOf, Fin.sum_univ_three] at hyG ⊢
      rw [hy0, hy1, hy2]
      exact hyG
    have hDivW : ∀ y ∈ unitSlab h_loc (1 / 2), divergenceOf (fderiv ℝ W y) = 0 := by
      intro y hy
      by_contra hNe
      have hContDiv : ContinuousOn (fun w => divergenceOf (fderiv ℝ W w)) (unitSlab h_loc (1 / 2)) := by
        have hFD := hWContDiff.continuousOn_fderiv_of_isOpen hOpenHalf (by simp)
        unfold divergenceOf
        refine continuousOn_finsetSum _ fun i _ => ?_
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
          (hFD.clm_apply continuousOn_const))
      have hCA : ContinuousAt (fun w => divergenceOf (fderiv ℝ W w)) y :=
        hContDiv.continuousAt (hOpenHalf.mem_nhds hy)
      have hEv : ∀ᶠ w in 𝓝 y, w ∈ unitSlab h_loc (1 / 2) ∧ divergenceOf (fderiv ℝ W w) ≠ 0 :=
        Filter.inter_mem (hOpenHalf.mem_nhds hy) (hCA.eventually_ne hNe)
      obtain ⟨U, hUSub, hUOpen, hyU⟩ := eventually_nhds_iff.mp hEv
      have hPosVol : 0 < volume (U ∩ unitSlab h_loc (1 / 2)) :=
        (hUOpen.inter hOpenHalf).measure_pos volume ⟨y, ⟨hyU, hy⟩⟩
      have hAeZero : ∀ᵐ w ∂volume.restrict (unitSlab h_loc (1 / 2)), w ∉ U := by
        filter_upwards [hDivWAe] with w hw hwU
        exact (hUSub w hwU).2 hw
      rw [ae_restrict_iff' hOpenHalf.measurableSet] at hAeZero
      have hEqSet : {w | ¬(w ∈ unitSlab h_loc (1 / 2) → w ∉ U)} = U ∩ unitSlab h_loc (1 / 2) := by
        ext w; simp [and_comm]
      have hZeroVol : volume (U ∩ unitSlab h_loc (1 / 2)) = 0 := by
        rw [← hEqSet]
        exact ae_iff.mp hAeZero
      exact hPosVol.ne' hZeroVol
    have hUContDiff : ContDiffOn ℝ 1 u (Φ '' unitSlab h_loc (1 / 2)) := by
      have hEqU : ∀ x, u x = W (Φ.symm x) := fun x => by
        change u x = u (R₀ • (R₀⁻¹ • (x - EuclideanSpace.single (2 : Fin 3) z₀)) +
          EuclideanSpace.single (2 : Fin 3) z₀)
        simp [smul_smul, mul_inv_cancel₀ hR₀.ne']
      rw [show u = fun x => W (Φ.symm x) from funext hEqU]
      refine hWContDiff.comp (contDiff_dilation_symm _ R₀ hR₀.ne').contDiffOn ?_
      rintro x ⟨y, hy, rfl⟩
      simpa only [Φ.symm_apply_apply] using hy
    have hUDiv : ∀ x ∈ Φ '' unitSlab h_loc (1 / 2), divergenceOf (fderiv ℝ u x) = 0 := by
      rintro x ⟨y, hy, rfl⟩
      have hEqU : ∀ z, u z = W (Φ.symm z) := fun z => by
        change u z = u (R₀ • (R₀⁻¹ • (z - EuclideanSpace.single (2 : Fin 3) z₀)) +
          EuclideanSpace.single (2 : Fin 3) z₀)
        simp [smul_smul, mul_inv_cancel₀ hR₀.ne']
      have hDW : HasFDerivAt W (fderiv ℝ W y) y :=
        ((hWContDiff.contDiffAt (hOpenHalf.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have hDS : HasFDerivAt Φ.symm (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian) (Φ y) := by
        simpa only [Φ.symm_apply_apply] using hasFDerivAt_dilation_symm
          (EuclideanSpace.single (2 : Fin 3) z₀) R₀ hR₀.ne' (Φ y)
      have hDU : HasFDerivAt u ((fderiv ℝ W y).comp (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) (Φ y) := by
        rw [show u = W ∘ Φ.symm from funext hEqU]
        have hDW' : HasFDerivAt W (fderiv ℝ W y) (Φ.symm (Φ y)) := by
          rw [Φ.symm_apply_apply]
          exact hDW
        exact hDW'.comp (Φ y) hDS
      rw [hDU.fderiv]
      have hDivScale : divergenceOf ((fderiv ℝ W y).comp (R₀⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) =
          R₀⁻¹ * divergenceOf (fderiv ℝ W y) := by
        simp only [divergenceOf, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hDivScale, hDivW y hy, mul_zero]
    exact ⟨hUContDiff, hUDiv⟩
  have hCover : ∀ x ∈ graphTube b,
      ContDiffAt ℝ 1 u x ∧ divergenceOf (fderiv ℝ u x) = 0 := by
    intro x hx
    let z₀ := x 2
    let R₀ := b z₀
    have hR₀ : 0 < R₀ := lt_of_lt_of_le (by norm_num) (hbBand z₀).1
    let h_loc : ℝ → ℝ := fun t => b (z₀ + R₀ * t) / R₀
    let Φ := dilation (EuclideanSpace.single (2 : Fin 3) z₀) R₀ hR₀.ne'
    let y := Φ.symm x
    have hyMem : y ∈ unitSlab h_loc (1 / 2) := by
      have hy01 : !₂[y 0, y 1] = R₀⁻¹ • !₂[x 0, x 1] := by
        ext i; fin_cases i <;> simp [y, Φ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hy2 : y 2 = 0 := by
        simp [y, Φ, z₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rw [hy2]; norm_num
      · change ‖!₂[y 0, y 1]‖ < h_loc (y 2)
        rw [hy01, hy2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₀)]
        change R₀⁻¹ * ‖!₂[x 0, x 1]‖ < b (z₀ + R₀ * 0) / R₀
        rw [mul_zero, add_zero, div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left ((mem_graphTube_iff x).mp hx) (inv_pos.mpr hR₀)
    have hxImg : x ∈ Φ '' unitSlab h_loc (1 / 2) := ⟨y, hyMem, Φ.apply_symm_apply x⟩
    have hhC_loc : ContDiff ℝ 4 h_loc :=
      (hbC.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
    have hOpenImg : IsOpen (Φ '' unitSlab h_loc (1 / 2)) :=
      Φ.isOpenMap _ (isOpen_unitSlab fun _ _ => hhC_loc.continuous.continuousAt)
    obtain ⟨hC, hD⟩ := hPatch z₀
    exact ⟨hC.contDiffAt (hOpenImg.mem_nhds hxImg), hD x hxImg⟩
  exact ⟨fun x hx => (hCover x hx).1.contDiffWithinAt, fun x hx => (hCover x hx).2⟩

/-! ### Part 4: Axisymmetry, central gauge, radial flux derivative, and moving-frame equation -/

private theorem cartesianAxisymmetricOn_fixedForce {b : ℝ → ℝ} (hbC : Continuous b)
    {u : Cartesian → Cartesian}
    (hAxisAe : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube b),
      u (rotateCartesian φ x) = rotateCartesian φ (u x))
    (huContCl : ContinuousOn u (closure (graphTube b))) :
    CartesianAxisymmetricOn (graphTube b) u := by
  intro x hx φ
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbC
  have hLCont : ContinuousOn (fun y => u (rotateCartesian φ y)) (closure (graphTube b)) := by
    refine huContCl.comp (rotation (φ : Real.Angle)).continuous.continuousOn ?_
    have hPre : ∀ θ : Real.Angle, ∀ w : Cartesian, rotation θ w ∈ graphTube b ↔ w ∈ graphTube b := by
      intro θ w
      rw [mem_graphTube_iff, mem_graphTube_iff]
      have hNorm : ‖!₂[(rotation θ w) 0, (rotation θ w) 1]‖ = ‖!₂[w 0, w 1]‖ := by
        have hSq : ‖!₂[(rotation θ w) 0, (rotation θ w) 1]‖ ^ 2 = ‖!₂[w 0, w 1]‖ ^ 2 := by
          simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, rotation_apply, PiLp.toLp_apply]
          have hc := Real.Angle.cos_sq_add_sin_sq θ
          nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
      rw [hNorm, rotation_axial]
    have hImg : (rotation (φ : Real.Angle)) '' graphTube b = graphTube b := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact (hPre (φ : Real.Angle) w).mpr hw
      · intro hy
        refine ⟨rotation (-(φ : Real.Angle)) y, (hPre (-(φ : Real.Angle)) y).mpr hy,
          by simp [← rotation_add, rotation_zero]⟩
    exact fun y hy => (isClosed_closure.preimage (rotation (φ : Real.Angle)).continuous).closure_subset_iff.mpr
      (fun w hw => subset_closure (by rw [← hImg]; exact ⟨w, hw, rfl⟩)) hy
  have hRCont : ContinuousOn (fun y => rotateCartesian φ (u y)) (closure (graphTube b)) :=
    (rotation (φ : Real.Angle)).continuous.continuousOn.comp huContCl (mapsTo_univ _ _)
  exact (eqOn_closure_of_ae_eq_open hTubeOpen hLCont hRCont (hAxisAe φ)) (subset_closure hx)

private theorem meridianPoint_mem_closure_graphTube {b : ℝ → ℝ} (_hbCont : Continuous b)
    (hbPos : ∀ z, 0 < b z) {r z : ℝ} (hr0 : 0 ≤ r) (hrb : r ≤ b z) :
    meridianPoint r z ∈ closure (graphTube b) := by
  by_cases hLt : r < b z
  · refine subset_closure ?_
    change ‖!₂[r, (0 : ℝ)]‖ < b z
    have hNorm : ‖!₂[r, (0 : ℝ)]‖ = r := by
      have hSq : ‖!₂[r, (0 : ℝ)]‖ ^ 2 = r ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
    rw [hNorm]
    exact hLt
  · have hEq : r = b z := le_antisymm hrb (not_lt.mp hLt)
    subst hEq
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => meridianPoint ((1 - 1 / ((n : ℝ) + 2)) * b z) z, fun n => ?_, ?_⟩
    · change ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ < b z
      have h0 : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * b z := by
        have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        exact mul_nonneg h1.le (hbPos z).le
      have hNorm : ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ =
          (1 - 1 / ((n : ℝ) + 2)) * b z := by
        have hSq : ‖!₂[(1 - 1 / ((n : ℝ) + 2)) * b z, (0 : ℝ)]‖ ^ 2 =
            ((1 - 1 / ((n : ℝ) + 2)) * b z) ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact (sq_eq_sq₀ (norm_nonneg _) h0).mp hSq
      rw [hNorm]
      nlinarith [hbPos z, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    · have hRec : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply]
          push_cast
          ring_nf
      have hLim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * b z) atTop (𝓝 ((1 - 0) * b z)) :=
        (tendsto_const_nhds.sub hRec).mul_const (b z)
      rw [sub_zero, one_mul] at hLim
      have hContMer : Continuous (fun ρ => meridianPoint ρ z) := by
        have heq : (fun ρ => meridianPoint ρ z) = fun ρ =>
            ρ • EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) z := by
          funext ρ; ext i; fin_cases i <;> simp [meridianPoint]
        rw [heq]
        exact (continuous_id.smul continuous_const).add continuous_const
      exact hContMer.continuousAt.tendsto.comp hLim

private theorem sectionAxialMean_fixedForce_zero {R T : ℝ} {b : ℝ → ℝ}
    (hbCont : Continuous b) (hbPos : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hSol : IsFixedForceSolution R T b u A p)
    (huContCl : ContinuousOn u (closure (graphTube b)))
    (hAxis : CartesianAxisymmetricOn (graphTube b) u) :
    sectionAxialMean b u 0 = 0 := by
  have hDisc0 : sectionAxialMean b u 0 =
      (∫ y in Metric.ball (0 : Transverse) (b 0), (u (sectionPoint y 0)).ofLp 2) /
        (Real.pi * b 0 ^ 2) := by
    have hRamp : rampSlab b (univ : Set ℝ) = graphTube b := by
      ext x; simp [rampSlab, mem_graphTube_iff]
    have hAxisRamp : CartesianAxisymmetricOn (rampSlab b (univ : Set ℝ)) u := by
      rw [hRamp]; exact hAxis
    exact sectionAxialMean_eq_disc (mem_univ 0) (hbPos 0) hAxisRamp
  have hEqSec : sectionAxialMean b u 0 = sectionMean b u 0 := by
    rw [hDisc0, sectionMean]
  have hSecMeanEq (z : ℝ) :
      sectionMean b u z = 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint (b z * r) z) 2 := by
    have hRamp : rampSlab b (univ : Set ℝ) = graphTube b := by
      ext x; simp [rampSlab, mem_graphTube_iff]
    have hAxisRamp : CartesianAxisymmetricOn (rampSlab b (univ : Set ℝ)) u := by
      rw [hRamp]; exact hAxis
    have hDisc := sectionAxialMean_eq_disc (mem_univ z) (hbPos z) hAxisRamp
    have hSecEq : sectionMean b u z = sectionAxialMean b u z := by
      rw [hDisc, sectionMean]
    rw [hSecEq, sectionAxialMean, radialMean]
    have hInt : (∫ r in (0 : ℝ)..b z, r * u (meridianPoint r z) 2) =
        b z ^ 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint (b z * r) z) 2 := by
      have hc := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun r => r * u (meridianPoint r z) 2) (b z)
      simp only [smul_eq_mul, mul_zero, mul_one] at hc
      rw [← hc]
      have hMul : b z * ∫ r in (0 : ℝ)..1, (b z * r) * u (meridianPoint (b z * r) z) 2 =
          b z ^ 2 * ∫ r in (0 : ℝ)..1, r * u (meridianPoint (b z * r) z) 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; funext r; ring
      exact hMul
    rw [hInt]
    field_simp [(hbPos z).ne']
  have hContMean : ContinuousOn (sectionMean b u) (Icc (-1 : ℝ) 1) := by
    let clampZ : ℝ → ℝ := fun z => max (-1) (min 1 z)
    let clampR : ℝ → ℝ := fun r => max 0 (min 1 r)
    let F : ℝ × ℝ → ℝ := fun p => p.2 * u (meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) 2
    have hFCont : Continuous F := by
      have hClZ : Continuous clampZ := continuous_const.max (continuous_const.min continuous_id)
      have hClR : Continuous clampR := continuous_const.max (continuous_const.min continuous_id)
      have hMer : Continuous (fun p : ℝ × ℝ =>
          meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) := by
        have hEq : (fun p : ℝ × ℝ =>
            meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) = fun p =>
            (b (clampZ p.1) * clampR p.2) • EuclideanSpace.single (0 : Fin 3) 1 +
              (clampZ p.1) • EuclideanSpace.single (2 : Fin 3) 1 := by
          funext p; ext i; fin_cases i <;> simp [meridianPoint]
        rw [hEq]
        exact (((hbCont.comp (hClZ.comp continuous_fst)).mul (hClR.comp continuous_snd)).smul
          continuous_const).add ((hClZ.comp continuous_fst).smul continuous_const)
      have hInCl : ∀ p : ℝ × ℝ,
          meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1) ∈ closure (graphTube b) := fun p => by
        refine meridianPoint_mem_closure_graphTube hbCont hbPos ?_ ?_
        · exact mul_nonneg (hbPos _).le (le_max_left _ _)
        · exact mul_le_of_le_one_right (hbPos _).le (max_le (by norm_num) (min_le_left _ _))
      have hU : Continuous (fun p : ℝ × ℝ =>
          u (meridianPoint (b (clampZ p.1) * clampR p.2) (clampZ p.1)) 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
          (continuousOn_univ.mp (huContCl.comp hMer.continuousOn (fun p _ => hInCl p)))
      exact continuous_snd.mul hU
    have hIntCont : Continuous (fun z : ℝ => 2 * ∫ r in (0 : ℝ)..1, F (z, r)) := by
      refine continuous_const.mul ?_
      have hC1 : Continuous (fun z => ∫ r in Ioc (0 : ℝ) 1, F (z, r)) := by
        have hcc := continuous_parametric_integral_of_continuous (μ := volume)
          (f := fun z r => F (z, r)) hFCont (s := Icc 0 1) isCompact_Icc
        simpa only [integral_Icc_eq_integral_Ioc] using hcc
      simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hC1
    refine hIntCont.continuousOn.congr fun z hz => ?_
    rw [hSecMeanEq z]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    have hCZ : clampZ z = z := by
      simp only [clampZ, min_eq_right hz.2, max_eq_right hz.1]
    have hCR : clampR r = r := by
      simp only [clampR, min_eq_right hr.2, max_eq_right hr.1]
    simp only [F, hCZ, hCR]
  obtain ⟨m, hmCont, hm0, hmAe⟩ := hSol.centralMean
  have hAeRest : sectionMean b u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] m :=
    hmAe.filter_mono (ae_mono Measure.restrict_le_self)
  have hEq : Set.EqOn (sectionMean b u) m (closure (Ioo (-1 : ℝ) 1)) :=
    eqOn_closure_of_ae_eq_open isOpen_Ioo
      (hContMean.mono (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]))
      (hmCont.continuousOn.mono (subset_univ _)) hAeRest
  have h0Mem : (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    norm_num
  rw [hEqSec, hEq h0Mem, hm0]

private theorem hasDerivAt_interiorSection_local {b slope : ℝ → ℝ} {q : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (z : ℝ) (hb0 : 0 ≤ b z) (hU : IsOpen U)
    (hb : ∀ x, HasDerivAt b (slope x) x) (hs : Continuous slope)
    (hq : ContDiffOn ℝ 1 q U)
    (hSub : ({z} : Set ℝ) ×ˢ Icc 0 (b z) ⊆ U) :
    HasDerivAt (fun x => ∫ r in 0..b x, r * q (x, r))
      ((∫ r in 0..b z, r * fderiv ℝ q (z, r) (1, 0)) + b z * slope z * q (z, b z)) z := by
  let K := ({z} : Set ℝ) ×ˢ Icc 0 (b z)
  have hK : IsClosed K := isClosed_singleton.prod isClosed_Icc
  have hDisjoint : Disjoint Uᶜ K := disjoint_left.2 fun p hp hk => hp (hSub hk)
  obtain ⟨χ, hZero, hOne, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) hU.isClosed_compl hK hDisjoint (n := 1)
  let qExt (p : ℝ × ℝ) := χ p * q p
  have hχ : ContDiff ℝ 1 (fun p => χ p) := χ.contMDiff.contDiff
  have hExt : ContDiff ℝ 1 qExt := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hχ.contDiffAt.mul (hq.contDiffAt (hU.mem_nhds hp))
    have hZero' : ∀ᶠ y in 𝓝 p, χ y = 0 :=
      hZero.filter_mono (nhds_le_nhdsSet (show p ∈ Uᶜ from hp))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hZero'.mono fun y hy => by simp [qExt, hy])
  have hd (p : ℝ × ℝ) : HasFDerivAt qExt (fderiv ℝ qExt p) p :=
    (hExt.differentiable (by simp) p).hasFDerivAt
  have hdd : Continuous (fderiv ℝ qExt) := hExt.continuous_fderiv (by simp)
  have hFormula := S02.Prop01Slab.hasDerivAt_sectionIntegral z hb hs hd hdd
  obtain ⟨N, ⟨hN, hKN⟩, hχN⟩ := (hasBasis_nhdsSet K).mem_iff.mp hOne
  have hEqAt (p : ℝ × ℝ) (hp : p ∈ K) : qExt =ᶠ[𝓝 p] q :=
    mem_of_superset (hN.mem_nhds (hKN hp)) fun y hy => by
      have hχy : χ y = 1 := hχN hy
      simp [qExt, hχy]
  have hIntegral :
      (∫ r in 0..b z, r * fderiv ℝ qExt (z, r) (1, 0)) =
        ∫ r in 0..b z, r * fderiv ℝ q (z, r) (1, 0) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb0] at hr
    change r * fderiv ℝ qExt (z, r) (1, 0) = r * fderiv ℝ q (z, r) (1, 0)
    rw [(hEqAt (z, r) ⟨rfl, hr⟩).fderiv_eq]
  have hWall : qExt (z, b z) = q (z, b z) :=
    (hEqAt (z, b z) ⟨rfl, hb0, le_rfl⟩).self_of_nhds
  rw [hIntegral, hWall] at hFormula
  let scale (p : ℝ × ℝ) := (p.1, b p.1 * p.2)
  have hBc : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  have hScale : Continuous scale := by unfold scale; fun_prop
  have hBox : ({z} : Set ℝ) ×ˢ Icc 0 1 ⊆ scale ⁻¹' N := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change x = z at hx
    subst x
    exact hKN ⟨rfl, mul_nonneg hb0 ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hb0⟩
  obtain ⟨A, B, hA, _, hzA, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hN.preimage hScale) hBox
  refine hFormula.congr_of_eventuallyEq
    (mem_of_superset (hA.mem_nhds (hzA (mem_singleton z))) fun x hx => ?_)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 1) : q (x, b x * t) = qExt (x, b x * t) := by
    have hOne' : χ (x, b x * t) = 1 :=
      hχN (show scale (x, t) ∈ N from hAB (show (x, t) ∈ A ×ˢ B from ⟨hx, hB ht⟩))
    simp [qExt, hOne']
  have hRescale (f : ℝ → ℝ) :
      (∫ r in 0..b x, r * f r) = b x * ∫ t in 0..1, (b x * t) * f (b x * t) := by
    symm
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) (b x)
  change (∫ r in 0..b x, r * q (x, r)) = ∫ r in 0..b x, r * qExt (x, r)
  rw [hRescale (fun r => q (x, r)), hRescale (fun r => qExt (x, r))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  change (b x * t) * q (x, b x * t) = (b x * t) * qExt (x, b x * t)
  rw [hEq t ht]

private theorem hasDerivAt_sectionAxialMean_fixedForce {b : ℝ → ℝ}
    (hbC : ContDiff ℝ 2 b) (hbPos : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian}
    (huCont : ContDiffOn ℝ 1 u (graphTube b))
    (huContCl : ContinuousOn u (closure (graphTube b)))
    (hAxis : CartesianAxisymmetricOn (graphTube b) u)
    (hDiv : ∀ x ∈ graphTube b, divergenceOf (fderiv ℝ u x) = 0)
    (y : ℝ) :
    HasDerivAt (sectionAxialMean b u) (-(2 * reducedGraphVelocity b u y / b y)) y := by
  have hbCont : Continuous b := hbC.continuous
  let merCoords : ℝ × ℝ → Cartesian := fun p => meridianPoint p.2 p.1
  have hMerC : ContDiff ℝ 1 merCoords := by
    have heq : merCoords = fun p : ℝ × ℝ =>
        p.2 • EuclideanSpace.single (0 : Fin 3) 1 + p.1 • EuclideanSpace.single (2 : Fin 3) 1 := by
      funext p; ext i; fin_cases i <;> simp [merCoords, meridianPoint]
    rw [heq]
    exact (contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)
  have hTubeOpen : IsOpen (graphTube b) := isOpen_graphTube_of_continuous hbCont
  let U := merCoords ⁻¹' graphTube b
  have hUOpen : IsOpen U := hTubeOpen.preimage hMerC.continuous
  have hInto {z r : ℝ} (hr0 : 0 ≤ r) (hrb : r < b z) : (z, r) ∈ U := by
    change ‖!₂[r, (0 : ℝ)]‖ < b z
    have hNorm : ‖!₂[r, (0 : ℝ)]‖ = r := by
      have hSq : ‖!₂[r, (0 : ℝ)]‖ ^ 2 = r ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp hSq
    rwa [hNorm]
  let axial : ℝ × ℝ → ℝ := fun p => u (meridianPoint p.2 p.1) 2
  let radial : ℝ × ℝ → ℝ := fun p => u (meridianPoint p.2 p.1) 0
  have hRadCont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => u (meridianPoint p.2 p.1) i)
      (radialStrip b) := fun i => by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
      (huContCl.comp hMerC.continuous.continuousOn fun p hp => ?_)
    exact meridianPoint_mem_closure_graphTube hbCont hbPos hp.1 hp.2
  have hSub : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ,
      HasDerivAt (fun x => ∫ r in (0 : ℝ)..c * b x, r * axial (x, r))
        (-(c * b z * radial (z, c * b z)) + c * b z * (c * deriv b z) * axial (z, c * b z)) z := by
    intro c hc z
    let b_c (x : ℝ) := c * b x
    let slope_c (x : ℝ) := c * deriv b x
    have hbc0 : 0 ≤ b_c z := mul_nonneg hc.1.le (hbPos z).le
    have hbcLt : b_c z < b z := by
      simpa only [b_c, one_mul] using mul_lt_mul_of_pos_right hc.2 (hbPos z)
    have hDer (x : ℝ) : HasDerivAt b_c (slope_c x) x :=
      ((hbC.differentiable (by norm_num) x).hasDerivAt).const_mul c
    have hSCont : Continuous slope_c :=
      continuous_const.mul (hbC.continuous_deriv (by norm_num))
    have hqC : ContDiffOn ℝ 1 axial U :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp_contDiffOn
        (huCont.comp hMerC.contDiffOn (mapsTo_preimage _ _))
    have hSubK : ({z} : Set ℝ) ×ˢ Icc 0 (b_c z) ⊆ U := by
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      change x = z at hx
      subst x
      exact hInto hr.1 (hr.2.trans_lt hbcLt)
    have hSec := hasDerivAt_interiorSection_local z hbc0 hUOpen hDer hSCont hqC hSubK
    let R_fn (r : ℝ) := r * u (meridianPoint r z) 0
    have hRCont : ContinuousOn R_fn (Icc 0 (b_c z)) := by
      have hC : Continuous (fun r : ℝ => meridianPoint r z) :=
        hMerC.continuous.comp (continuous_const.prodMk continuous_id)
      have hV : ContinuousOn (fun r : ℝ => u (meridianPoint r z)) (Icc 0 (b_c z)) :=
        huCont.continuousOn.comp hC.continuousOn fun r hr => hInto hr.1 (hr.2.trans_lt hbcLt)
      exact continuous_id.continuousOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hV)
    have hContF : ContinuousOn (fderiv ℝ axial) U :=
      hqC.continuousOn_fderiv_of_isOpen hUOpen (by simp)
    have hIntF : IntervalIntegrable (fun r => r * fderiv ℝ axial (z, r) (1, 0)) volume 0 (b_c z) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hbc0]
      exact continuous_id.continuousOn.mul
        ((hContF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun r hr => hInto hr.1 (hr.2.trans_lt hbcLt))).clm_apply continuousOn_const)
    have hRadDeriv (r : ℝ) (hr : r ∈ Ioo 0 (b_c z)) :
        HasDerivAt R_fn (-(r * fderiv ℝ axial (z, r) (1, 0))) r := by
      have hUmem : (z, r) ∈ U := hInto hr.1.le (hr.2.trans hbcLt)
      have hMerMem : meridianPoint r z ∈ graphTube b := hUmem
      have hDq : HasFDerivAt axial (fderiv ℝ axial (z, r)) (z, r) :=
        ((hqC.contDiffAt (hUOpen.mem_nhds hUmem)).differentiableAt (by simp)).hasFDerivAt
      have hInput : HasDerivAt (fun x : ℝ => (x, r)) (1, 0) z :=
        (hasDerivAt_id z).prodMk (hasDerivAt_const z r)
      have hAxEq : deriv (fun x => u (meridianPoint r x) 2) z = fderiv ℝ axial (z, r) (1, 0) := by
        change deriv (axial ∘ fun x : ℝ => (x, r)) z = _
        exact (hDq.comp_hasDerivAt z hInput).deriv
      have hDu : HasFDerivAt u (fderiv ℝ u (meridianPoint r z)) (meridianPoint r z) :=
        ((huCont.contDiffAt (hTubeOpen.mem_nhds hMerMem)).differentiableAt (by simp)).hasFDerivAt
      have hDivRad := hasDerivAt_mul_meridianRadialCartesian hAxis hMerMem hDu
      have hDivAx := hasDerivAt_meridianAxialCartesian hDu
      rw [hDiv _ hMerMem, mul_zero, zero_sub] at hDivRad
      rw [← hDivAx.deriv, hAxEq] at hDivRad
      exact hDivRad
    have hBnd : (∫ r in 0..b_c z, -(r * fderiv ℝ axial (z, r) (1, 0))) = R_fn (b_c z) := by
      simpa only [R_fn, zero_mul, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc0 hRCont hRadDeriv hIntF.neg
    rw [intervalIntegral.integral_neg] at hBnd
    rw [neg_eq_iff_eq_neg.mp hBnd] at hSec
    exact hSec
  have hShrunk := hasDerivAt_sectionIntegral_of_shrunk hbCont (hbC.continuous_deriv (by norm_num))
    hbPos (hRadCont 2) (hRadCont 0) hSub y
  have hFlux : HasDerivAt (radialFlux b u) (-(b y * wallKinematicVelocity b u y)) y := by
    change HasDerivAt (fun x => ∫ r in (0 : ℝ)..b x, r * axial (x, r)) _ y
    refine hShrunk.congr_deriv ?_
    dsimp only [axial, radial, wallKinematicVelocity]
    ring
  exact hasDerivAt_sectionAxialMean_of_radialFlux (hbPos y)
    (hbC.differentiable (by norm_num) y) hFlux

theorem moving_frame_equation_of_inputs
    (hB1 : AppB.Lemma01Statement.statement)
    (hC3 : AppC.Lemma03Statement.statement) :
    ∃ δ₀, 0 < δ₀ ∧
      ∀ (L α tb : ℝ) (h : ℝ → HolderProfile L 10 α)
        (velocity : ℝ → Velocity L) (pressure : ℝ → Pressure L),
        0 < α → α < 1 → StokesEvolution L α tb h velocity pressure →
        ∀ (Z : ℝ → ℝ) (t₀ z₀ ε K KE M : ℝ),
          CentreWindow tb h velocity pressure Z t₀ z₀ ε K KE M →
          20 < M → ε * M ≤ δ₀ →
          ∀ s ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ ζ : ℝ, |ζ| ≤ M / 4 →
            HasDerivWithinAt (fun r => windowRadius h Z t₀ z₀ r ζ)
              (frameGraphOperator (windowRadius h Z t₀ z₀ s 0)
                (windowTension h velocity pressure t₀ z₀ s)
                (sharpRadius h Z M t₀ z₀ s) ζ +
               remainder h velocity pressure Z M t₀ z₀ s ζ)
              (normalizedTimes t₀ (graphLift h t₀ z₀)) s := by
  obtain ⟨B_bump, hB_ge, hBump⟩ := exists_windowBump_bound
  obtain ⟨_, δ_cap, _, hδcap0, _, hCap⟩ := exists_regularFixedForceSolution_of_inputs hB1 hC3
  let δ₀ := min δ_cap (1 / (640 * B_bump + 640))
  have hδ₀ : 0 < δ₀ := lt_min hδcap0 (by positivity)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro L α tb h velocity pressure _ _ hStokes Z t₀ z₀ ε K KE M hWin hM hSmall s hs ζ hζ
  let ρ₀ := graphLift h t₀ z₀
  have hPos0 : 0 < ρ₀ := hStokes.graph_positive t₀ hWin.centre_time z₀
  have hPosAll : ∀ t ∈ Icc 0 tb, ∀ w : ℝ, 0 < graphLift h t w := hStokes.graph_positive
  have hWall := hasDerivWithinAt_windowRadius_wall (ζ := ζ) hWin.centre_time hPosAll
    hStokes.graph_continuous hStokes.kinematic hWin.trajectory hs
  let t := physicalTime t₀ ρ₀ s
  let b := windowRadius h Z t₀ z₀ s
  let bSharp := sharpRadius h Z M t₀ z₀ s
  let T := windowTension h velocity pressure t₀ z₀ s
  let u := graphWindowVelocity h velocity Z t₀ z₀ s
  let uSharp := fixedForceVelocity (b 0) T bSharp
  let e := backgroundStrain (b 0) T
  have hε0 : 0 < ε := hWin.scale_pos
  have hSmallCap : M * ε ≤ δ_cap := by
    rw [mul_comm]; exact hSmall.trans (min_le_left _ _)
  have hSmallNum : M * ε ≤ 1 / (640 * B_bump + 640) := by
    rw [mul_comm]; exact hSmall.trans (min_le_right _ _)
  have hεLe1 : ε ≤ 1 := by
    have hM1 : 1 ≤ M := by linarith
    have h2 : M * ε ≤ 1 := hSmallNum.trans (by
      rw [div_le_one (by positivity)]; linarith)
    nlinarith
  have hBCont : ContDiff ℝ 4 b := by
    have htDiff : ContDiff ℝ 4 (liftCircle L (h t).val) :=
      (h t).property.1.of_le (by norm_num)
    exact ((htDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ₀)
  have hbBand : ∀ z, |z| ≤ M → b z ∈ Icc (1 / 2 : ℝ) 2 := fun z hz => hWin.radius_band s hs z hz
  have hbDeriv : ∀ z, |z| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j :=
    fun z hz j hj1 hj4 => hWin.derivatives s hs z hz j hj1 hj4
  obtain ⟨ASharp, pSharp, hFix, huSharpContCl, _⟩ :=
    hCap (T := T) hM hε0 hSmallCap hBCont hbBand hbDeriv
  obtain ⟨hbSharpC, hbSharpBand, hbSharpC0, hbSharpD1, hbSharpD2, hbSharpD3⟩ :=
    localizedRadius_global_bounds hBump hB_ge hM hε0 hεLe1 hBCont hbBand hbDeriv
  have hEpsSmall : ε ≤ 1 / (12800 * B_bump + 12800) := by
    have h20 : 20 * ε ≤ 1 / (640 * B_bump + 640) :=
      (mul_le_mul_of_nonneg_right hM.le hε0.le).trans hSmallNum
    rw [show (1 : ℝ) / (12800 * B_bump + 12800) = (1 / (640 * B_bump + 640)) / 20 by field_simp; ring]
    exact (le_div_iff₀' (by norm_num)).mpr h20
  have hbSharpSmall : ∀ z, |bSharp z - bSharp 0| ≤ 1 / 20 ∧ |deriv bSharp z| ≤ 1 / 40 ∧
      |iteratedDeriv 2 bSharp z| ≤ 1 / 160 ∧ |iteratedDeriv 3 bSharp z| ≤ 1 / 16 := fun z => by
    have hB0Eq : bSharp 0 = b 0 := localizedRadius_zero M b
    rw [hB0Eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hbSharpC0 z).trans (hSmallNum.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
    · exact (hbSharpD1 z).trans (by
        have h1 := mul_le_mul_of_nonneg_left hEpsSmall (by positivity : 0 ≤ 2 * B_bump)
        rw [mul_one_div] at h1
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    · exact (hbSharpD2 z).trans (by
        have h1 := mul_le_mul_of_nonneg_left hEpsSmall (by positivity : 0 ≤ 4 * B_bump)
        rw [mul_one_div] at h1
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    · exact (hbSharpD3 z).trans (by
        have h1 := mul_le_mul_of_nonneg_left hEpsSmall (by positivity : 0 ≤ 8 * B_bump)
        rw [mul_one_div] at h1
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hbSharpOut : ∀ z ∉ Icc (-M) M, bSharp z = bSharp 0 := fun z hz => by
    have hGe : (3 / 4 : ℝ) * M ≤ |z| := by
      have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      linarith
    simp only [bSharp, sharpRadius, localizedRadius, windowCutoff_eq_zero (by linarith : 0 < M) hGe,
      zero_mul, add_zero, localizedRadius_zero]
  have hMhalf : 1 ≤ M / 2 := by linarith
  have hbSharp0 : bSharp 0 = b 0 := localizedRadius_zero M b
  have hSol0 : IsFixedForceSolution (bSharp 0) T bSharp uSharp ASharp pSharp := by
    rw [hbSharp0]; exact hFix
  have hbSharpBand' : ∀ z, 1 / 2 ≤ bSharp z ∧ bSharp z ≤ 2 := hbSharpBand
  obtain ⟨huSharpContDiff, huSharpDiv⟩ :=
    contDiffOn_and_divZero_fixedForceVelocity hB1 hC3 hM hMhalf hbSharpC hbSharpBand'
      hbSharpOut hbSharpSmall hSol0 huSharpContCl
  have hAxis : CartesianAxisymmetricOn (graphTube bSharp) uSharp :=
    cartesianAxisymmetricOn_fixedForce hbSharpC.continuous hFix.axisymmetric huSharpContCl
  have hGauge : sectionAxialMean bSharp uSharp 0 = 0 :=
    sectionAxialMean_fixedForce_zero hbSharpC.continuous
      (fun z => lt_of_lt_of_le (by norm_num) (hbSharpBand z).1) hFix huSharpContCl hAxis
  have hR : ∀ y ∈ uIcc 0 ζ, 0 < bSharp y := fun y _ =>
    lt_of_lt_of_le (by norm_num) (hbSharpBand y).1
  have hMeanAll (y : ℝ) :
      HasDerivAt (sectionAxialMean bSharp uSharp)
        (-(2 * reducedGraphVelocity bSharp uSharp y / bSharp y)) y :=
    hasDerivAt_sectionAxialMean_fixedForce (hbSharpC.of_le (by norm_num))
      (fun z => lt_of_lt_of_le (by norm_num) (hbSharpBand z).1) huSharpContDiff huSharpContCl
      hAxis huSharpDiv y
  have hMean : ∀ y ∈ uIcc 0 ζ,
      HasDerivAt (sectionAxialMean bSharp uSharp)
        (-(2 * reducedGraphVelocity bSharp uSharp y / bSharp y)) y := fun y _ => hMeanAll y
  have hMeanCont : Continuous (sectionAxialMean bSharp uSharp) :=
    continuous_iff_continuousAt.mpr fun y => (hMeanAll y).continuousAt
  have hInt : IntervalIntegrable (frameIntegrand bSharp uSharp e) volume 0 ζ := by
    have hContFrame : Continuous (frameIntegrand bSharp uSharp e) := by
      unfold frameIntegrand
      refine Continuous.div ?_ hbSharpC.continuous (fun y => (lt_of_lt_of_le (by norm_num) (hbSharpBand y).1).ne')
      refine continuous_const.mul ?_
      unfold correctedGraphVelocity reducedGraphVelocity
      refine (Continuous.sub ?_ ?_).add ((continuous_const.mul hbSharpC.continuous).div_const 2)
      · have hMerCont : Continuous (fun y => meridianPoint (bSharp y) y) := by
          have heq : (fun y => meridianPoint (bSharp y) y) = fun y =>
              bSharp y • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (2 : Fin 3) 1 := by
            funext y; ext i; fin_cases i <;> simp [meridianPoint]
          rw [heq]
          exact (hbSharpC.continuous.smul continuous_const).add (continuous_id.smul continuous_const)
        have hInCl : ∀ y : ℝ, meridianPoint (bSharp y) y ∈ closure (graphTube bSharp) := fun y =>
          meridianPoint_mem_closure_graphTube hbSharpC.continuous
            (fun z => lt_of_lt_of_le (by norm_num) (hbSharpBand z).1)
            (lt_of_lt_of_le (by norm_num) (hbSharpBand y).1).le le_rfl
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
          (continuousOn_univ.mp (huSharpContCl.comp hMerCont.continuousOn (fun y _ => hInCl y)))
      · refine (hbSharpC.continuous_deriv (by norm_num)).mul (Continuous.sub ?_ hMeanCont)
        have hMerCont : Continuous (fun y => meridianPoint (bSharp y) y) := by
          have heq : (fun y => meridianPoint (bSharp y) y) = fun y =>
              bSharp y • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (2 : Fin 3) 1 := by
            funext y; ext i; fin_cases i <;> simp [meridianPoint]
          rw [heq]
          exact (hbSharpC.continuous.smul continuous_const).add (continuous_id.smul continuous_const)
        have hInCl : ∀ y : ℝ, meridianPoint (bSharp y) y ∈ closure (graphTube bSharp) := fun y =>
          meridianPoint_mem_closure_graphTube hbSharpC.continuous
            (fun z => lt_of_lt_of_le (by norm_num) (hbSharpBand z).1)
            (lt_of_lt_of_le (by norm_num) (hbSharpBand y).1).le le_rfl
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
          (continuousOn_univ.mp (huSharpContCl.comp hMerCont.continuousOn (fun y _ => hInCl y)))
    exact hContFrame.intervalIntegrable 0 ζ
  have hDecomp := wallKinematicVelocity_eq_framed_add_remainder (b := b) (u := u) (uSharp := uSharp)
    (e := e) (by linarith) hζ hGauge hR hMean hInt
  refine hWall.congr_deriv ?_
  change wallKinematicVelocity b u ζ = frameGraphOperator (b 0) T bSharp ζ +
    wallKinematicVelocity b (fun x => u x - uSharp x) ζ
  exact hDecomp

end

end DropFormation.Manuscript.AppC.Lemma06MovingEquation
