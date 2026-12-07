import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S07.Prop01MovingEvaluation

/-!
# The kinematic equation in the moving window of Lemma C.6

The fixed reference radius rescales both axial position and time. The time
derivative of the translated graph uses the axial velocity relative to the
centre's sectional mean.
-/

namespace DropFormation.Manuscript.AppC.Lemma06MovingFrame

open Filter Set
open scoped ContDiff Topology
open S07.Prop01MovingEvaluation (tendsto_liftCircle_eval)

noncomputable section

/-- The affine change from window time to the original time. -/
def windowTime (t₀ h₀ s : ℝ) : ℝ := t₀ + h₀ * s

/-- The backward window truncated at the initial time. -/
def windowTimes (t₀ h₀ : ℝ) : Set ℝ := Icc (-(min 1 (t₀ / h₀))) 0

theorem mapsTo_windowTime {t₀ h₀ T : ℝ} (hScale : 0 < h₀) (ht₀ : t₀ ∈ Ico 0 T) :
    MapsTo (windowTime t₀ h₀) (windowTimes t₀ h₀) (Ico 0 T) := by
  intro s hs
  have hlower : -(t₀ / h₀) ≤ s := (neg_le_neg (min_le_right (1 : ℝ) (t₀ / h₀))).trans hs.1
  have hmul : h₀ * (t₀ / h₀) = t₀ := by rw [mul_comm, div_mul_cancel₀ _ hScale.ne']
  have hleft := mul_le_mul_of_nonneg_left hlower hScale.le
  rw [mul_neg, hmul] at hleft
  have hright : h₀ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hScale.le hs.2
  change 0 ≤ t₀ + h₀ * s ∧ t₀ + h₀ * s < T
  exact ⟨by linarith only [hleft], by linarith only [hright, ht₀.2]⟩

/-- The periodic graph lifted and expressed in the translating radius frame. -/
def movingRadius {L : ℝ} (h : ℝ → AddCircle L → ℝ) (Z : ℝ → ℝ)
    (t₀ h₀ s ζ : ℝ) : ℝ :=
  let t := windowTime t₀ h₀ s
  liftCircle L (h t) (Z t + h₀ * ζ) / h₀

theorem movingRadius_zero_zero {L t₀ : ℝ} {h : ℝ → AddCircle L → ℝ} {Z : ℝ → ℝ}
    (hScale : liftCircle L (h t₀) (Z t₀) ≠ 0) :
    movingRadius h Z t₀ (liftCircle L (h t₀) (Z t₀)) 0 0 = 1 := by
  simp [movingRadius, windowTime, hScale]

/-- The original sectional mean on the centre path in the periodic lift. -/
def centreSpeed {L : ℝ} (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L)
    (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  S02.Prop01.meanVelocity (fun z τ => liftCircle L (h τ) z) (S02.Prop01.flux h u) (Z t) t

/-- The actual lifted velocity in translating coordinates. -/
def movingVelocity {L : ℝ} (u : ℝ → Velocity L) (Z V : ℝ → ℝ) (t₀ h₀ s : ℝ)
    (x : Cartesian) : Cartesian :=
  let t := windowTime t₀ h₀ s
  liftField L (u t) (h₀ • x + EuclideanSpace.single 2 (Z t)) - EuclideanSpace.single 2 (V t)

/-- The graph velocity computed at the wall meridian. -/
def wallKinematicVelocity (b : ℝ → ℝ) (v : Cartesian → Cartesian) (ζ : ℝ) : ℝ :=
  let wall := meridianPoint (b ζ) ζ
  v wall 0 - deriv b ζ * v wall 2

private theorem scale_meridianPoint (h₀ c r ζ : ℝ) :
    h₀ • meridianPoint r ζ + EuclideanSpace.single 2 c = meridianPoint (h₀ * r) (c + h₀ * ζ) := by
  ext i
  fin_cases i <;> simp [meridianPoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, add_comm]

private theorem kinematicVelocity_eq_wall {L : ℝ} (h : AddCircle L → ℝ) (u : Velocity L)
    (z : ℝ) (hPos : 0 < liftCircle L h z) :
    kinematicVelocity h u z = wallKinematicVelocity (liftCircle L h) (liftField L u) z := by
  change radialVelocity u (periodicProjection L (meridianPoint (liftCircle L h z) z)) - _ = _
  rw [radialVelocity_meridian u hPos z]
  rfl

theorem deriv_movingRadius {L t₀ h₀ s ζ : ℝ} {h : ℝ → AddCircle L → ℝ} {Z : ℝ → ℝ}
    (hScale : h₀ ≠ 0)
    (hh : DifferentiableAt ℝ (liftCircle L (h (windowTime t₀ h₀ s)))
      (Z (windowTime t₀ h₀ s) + h₀ * ζ)) :
    deriv (movingRadius h Z t₀ h₀ s) ζ =
      deriv (liftCircle L (h (windowTime t₀ h₀ s))) (Z (windowTime t₀ h₀ s) + h₀ * ζ) := by
  have hspace : HasDerivAt (fun x => Z (windowTime t₀ h₀ s) + h₀ * x) h₀ ζ :=
    (hasDerivAt_const_mul h₀).const_add _
  change deriv (fun x => liftCircle L (h (windowTime t₀ h₀ s))
    (Z (windowTime t₀ h₀ s) + h₀ * x) / h₀) ζ = _
  simpa only [Function.comp_def, mul_div_cancel_right₀ _ hScale] using
    ((hh.hasDerivAt.comp ζ hspace).div_const h₀).deriv

/-- The axial velocity subtracts the centre speed, while the physical and
scaled wall slopes coincide. -/
theorem wallKinematicVelocity_movingVelocity {L t₀ h₀ s ζ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z V : ℝ → ℝ} (hScale : h₀ ≠ 0)
    (hh : DifferentiableAt ℝ (liftCircle L (h (windowTime t₀ h₀ s)))
      (Z (windowTime t₀ h₀ s) + h₀ * ζ))
    (hPos : 0 < liftCircle L (h (windowTime t₀ h₀ s)) (Z (windowTime t₀ h₀ s) + h₀ * ζ)) :
    wallKinematicVelocity (movingRadius h Z t₀ h₀ s) (movingVelocity u Z V t₀ h₀ s) ζ =
      kinematicVelocity (h (windowTime t₀ h₀ s)) (u (windowTime t₀ h₀ s))
        (Z (windowTime t₀ h₀ s) + h₀ * ζ) +
      deriv (liftCircle L (h (windowTime t₀ h₀ s))) (Z (windowTime t₀ h₀ s) + h₀ * ζ) *
        V (windowTime t₀ h₀ s) := by
  let t := windowTime t₀ h₀ s
  let z := Z t + h₀ * ζ
  have hPoint : h₀ • meridianPoint (movingRadius h Z t₀ h₀ s ζ) ζ +
      EuclideanSpace.single 2 (Z t) = meridianPoint (liftCircle L (h t) z) z := by
    rw [scale_meridianPoint]
    change meridianPoint (h₀ * (liftCircle L (h t) z / h₀)) z = _
    rw [mul_comm h₀, div_mul_cancel₀ _ hScale]
  have hVel : movingVelocity u Z V t₀ h₀ s (meridianPoint (movingRadius h Z t₀ h₀ s ζ) ζ) =
      liftField L (u t) (meridianPoint (liftCircle L (h t) z) z) - EuclideanSpace.single 2 (V t) := by
    unfold movingVelocity
    exact congrArg (fun x => liftField L (u t) x - EuclideanSpace.single 2 (V t)) hPoint
  rw [kinematicVelocity_eq_wall (h t) (u t) z hPos]
  simp only [wallKinematicVelocity, deriv_movingRadius hScale hh, hVel, PiLp.sub_apply,
    PiLp.single_apply]
  let w := liftField L (u t) (meridianPoint (liftCircle L (h t) z) z)
  let a := deriv (liftCircle L (h t)) z
  change (w 0 - (if (0 : Fin 3) = 2 then V t else 0)) -
    a * (w 2 - (if (2 : Fin 3) = 2 then V t else 0)) = w 0 - a * w 2 + a * V t
  simp
  ring

private theorem hasDerivWithinAt_moving_liftCircle {L α : ℝ} {times : Set ℝ}
    {v : ℝ → LittleHolder L 2 α} {d : LittleHolder L 2 α} {z : ℝ → ℝ} {b s : ℝ}
    (hv : HasDerivWithinAt v d times s) (hz : HasDerivWithinAt z b times s) :
    HasDerivWithinAt (fun r => liftCircle L (v r) (z r))
      (liftCircle L d (z s) + deriv (liftCircle L (v s)) (z s) * b) times s := by
  have hprofile : ContDiff ℝ 2 (liftCircle L (v s)) := (v s).val.property.1
  have hspace : DifferentiableAt ℝ (liftCircle L (v s)) (z s) :=
    hprofile.differentiable (by norm_num) (z s)
  have hsp : HasDerivWithinAt (fun r => liftCircle L (v s) (z r))
      (deriv (liftCircle L (v s)) (z s) * b) times s :=
    hspace.hasDerivAt.comp_hasDerivWithinAt s hz
  have hzLimit : Tendsto z (𝓝[times \ {s}] s) (𝓝 (z s)) :=
    hz.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have htimeLimit := tendsto_liftCircle_eval (hasDerivWithinAt_iff_tendsto_slope.mp hv) hzLimit
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (htimeLimit.add (hasDerivWithinAt_iff_tendsto_slope.mp hsp)).congr' ?_
  refine Eventually.of_forall fun r => ?_
  simp only [slope_def_module]
  change (r - s)⁻¹ * (liftCircle L (v r) (z r) - liftCircle L (v s) (z r)) +
      (r - s)⁻¹ * (liftCircle L (v s) (z r) - liftCircle L (v s) (z s)) =
    (r - s)⁻¹ * (liftCircle L (v r) (z r) - liftCircle L (v s) (z s))
  rw [← mul_add, sub_add_sub_cancel]

/-- The rescaled time derivative equals the wall velocity relative to the
moving centre, including for one-sided differentiation in time. -/
theorem hasDerivWithinAt_movingRadius {L α T t₀ h₀ s ζ : ℝ} [Fact (0 < L)]
    {times : Set ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z V : ℝ → ℝ}
    (hScale : 0 < h₀) (hreg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hKin : KinematicOn (Ico 0 T) h u) (hs : s ∈ times)
    (hTimes : MapsTo (windowTime t₀ h₀) times (Ico 0 T))
    (hZ : HasDerivWithinAt Z (V (windowTime t₀ h₀ s)) (Ico 0 T) (windowTime t₀ h₀ s))
    (hPos : 0 < liftCircle L (h (windowTime t₀ h₀ s)) (Z (windowTime t₀ h₀ s) + h₀ * ζ)) :
    HasDerivWithinAt (fun r => movingRadius h Z t₀ h₀ r ζ)
      (wallKinematicVelocity (movingRadius h Z t₀ h₀ s) (movingVelocity u Z V t₀ h₀ s) ζ) times s := by
  let t := windowTime t₀ h₀ s
  let z := Z t + h₀ * ζ
  have ht : t ∈ Ico 0 T := hTimes hs
  obtain ⟨_, v, d, _, _, _, hvals, hder⟩ := hreg
  have hAt : liftCircle L (v t) = liftCircle L (h t) :=
    congrArg (liftCircle L) (hvals t ht).2
  have hFixed : HasDerivWithinAt (fun r => liftCircle L (h r) z) (liftCircle L (d t) z)
      (Ico 0 T) t := by
    have hFixedProfile : HasDerivWithinAt (fun r => liftCircle L (v r) z)
        (liftCircle L (d t) z) (Ico 0 T) t := by
      simpa only [mul_zero, add_zero] using hasDerivWithinAt_moving_liftCircle
        (hder t ht) (hasDerivWithinAt_const t (Ico 0 T) z)
    exact hFixedProfile.congr_of_mem (fun r hr => (congrFun (hvals r hr).2 (z : AddCircle L)).symm) ht
  have hUnique := uniqueDiffOn_Ico 0 T t ht
  have hTimeValue : liftCircle L (d t) z = kinematicVelocity (h t) (u t) z :=
    (hFixed.derivWithin hUnique).symm.trans ((hKin t ht z).derivWithin hUnique)
  have hClock : HasDerivWithinAt (windowTime t₀ h₀) h₀ times s :=
    ((hasDerivAt_const_mul h₀).const_add t₀).hasDerivWithinAt
  have hPath : HasDerivWithinAt (fun r => v (windowTime t₀ h₀ r)) (h₀ • d t) times s :=
    (hder t ht).scomp s hClock hTimes
  have hArg : HasDerivWithinAt (fun r => Z (windowTime t₀ h₀ r) + h₀ * ζ) (V t * h₀) times s :=
    (hZ.comp s hClock hTimes).add_const _
  have hAlong : HasDerivWithinAt (fun r => liftCircle L (h (windowTime t₀ h₀ r))
        (Z (windowTime t₀ h₀ r) + h₀ * ζ))
      (liftCircle L (h₀ • d t) z + deriv (liftCircle L (v t)) z * (V t * h₀)) times s := by
    refine (hasDerivWithinAt_moving_liftCircle hPath hArg).congr_of_mem ?_ hs
    intro r hr
    exact (congrFun (hvals _ (hTimes hr)).2
      ((Z (windowTime t₀ h₀ r) + h₀ * ζ : ℝ) : AddCircle L)).symm
  have hSpace : DifferentiableAt ℝ (liftCircle L (h t)) z := by
    rw [← hAt]
    exact ((v t).val.property.1 : ContDiff ℝ 2 (liftCircle L (v t))).differentiable (by norm_num) z
  refine (hAlong.div_const h₀).congr_deriv ?_
  change (h₀ * liftCircle L (d t) z + deriv (liftCircle L (v t)) z * (V t * h₀)) / h₀ = _
  rw [hTimeValue, hAt, wallKinematicVelocity_movingVelocity hScale.ne' hSpace hPos]
  apply (div_eq_iff hScale.ne').mpr
  ring

/-- Apply the moving-frame equation on the manuscript's backward window
when the centre follows the sectional mean velocity. -/
theorem hasDerivWithinAt_movingRadius_on_window {L α T t₀ h₀ s ζ : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z : ℝ → ℝ}
    (hScale : 0 < h₀) (ht₀ : t₀ ∈ Ico 0 T) (hs : s ∈ windowTimes t₀ h₀)
    (hreg : HasGraphTimeRegularity (Ico 0 T) α h) (hKin : KinematicOn (Ico 0 T) h u)
    (hZ : HasDerivWithinAt Z (centreSpeed h u Z (windowTime t₀ h₀ s))
      (Ico 0 T) (windowTime t₀ h₀ s))
    (hPos : ∀ t ∈ Ico 0 T, ∀ z, 0 < h t z) :
    HasDerivWithinAt (fun r => movingRadius h Z t₀ h₀ r ζ)
      (wallKinematicVelocity (movingRadius h Z t₀ h₀ s)
        (movingVelocity u Z (centreSpeed h u Z) t₀ h₀ s) ζ) (windowTimes t₀ h₀) s :=
  hasDerivWithinAt_movingRadius hScale hreg hKin hs (mapsTo_windowTime hScale ht₀) hZ
    (hPos _ (mapsTo_windowTime hScale ht₀ hs) _)

end

end DropFormation.Manuscript.AppC.Lemma06MovingFrame
