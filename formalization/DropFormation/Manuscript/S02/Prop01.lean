import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01Labels
import DropFormation.Manuscript.S02.Prop01Period

/-!
# Proposition 2.1

The sectional Stokes balances and the normalization give an exact evolution
in transported volume labels on the real lift of the periodic tube.
-/

namespace DropFormation.Manuscript.S02.Prop01

open Filter MeasureTheory Set
open scoped Topology
open Prop01Balance Prop01Labels

noncomputable section

private theorem exists_compactTimeWindow {times : Set ℝ} (hI : OrdConnected times)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ times) (ht : t ∈ times) :
    ∃ c d : ℝ, Icc c d ⊆ times ∧ t₀ ∈ Icc c d ∧ t ∈ Icc c d ∧ Icc c d ∈ 𝓝[times] t := by
  have hlower : ∃ c ∈ times, c ≤ t₀ ∧ c ≤ t ∧ Ici c ∈ 𝓝[times] t := by
    by_cases h : ∃ x ∈ times, x < t
    · obtain ⟨x, hx, hxt⟩ := h
      let c := min x t₀
      have hc : c ∈ times := by simpa only [c] using min_rec' (fun y => y ∈ times) hx ht₀
      have hct : c < t := (min_le_left _ _).trans_lt hxt
      exact ⟨c, hc, min_le_right _ _, hct.le,
        mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct)) Ioi_subset_Ici_self⟩
    · push Not at h
      exact ⟨t, ht, h t₀ ht₀, le_rfl,
        mem_of_superset self_mem_nhdsWithin fun x hx => h x hx⟩
  have hupper : ∃ d ∈ times, t₀ ≤ d ∧ t ≤ d ∧ Iic d ∈ 𝓝[times] t := by
    by_cases h : ∃ x ∈ times, t < x
    · obtain ⟨x, hx, htx⟩ := h
      let d := max x t₀
      have hd : d ∈ times := by simpa only [d] using max_rec' (fun y => y ∈ times) hx ht₀
      have htd : t < d := htx.trans_le (le_max_left _ _)
      exact ⟨d, hd, le_max_right _ _, htd.le,
        mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htd)) Iio_subset_Iic_self⟩
    · push Not at h
      exact ⟨t, ht, h t₀ ht₀, le_rfl,
        mem_of_superset self_mem_nhdsWithin fun x hx => h x hx⟩
  obtain ⟨c, hc, hc₀, hct, hLc⟩ := hlower
  obtain ⟨d, hd, hd₀, hdt, hUd⟩ := hupper
  exact ⟨c, d, hI.out hc hd, ⟨hc₀, hd₀⟩, ⟨hct, hdt⟩, inter_mem hLc hUd⟩

/-- The sectional mean velocity on the periodic lift of the tube. -/
def meanVelocity (h Q : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  Q z t / (Real.pi * h z t ^ 2)

private theorem meanVelocity_periodic {h Q : ℝ → ℝ → ℝ} {L t : ℝ}
    (hh : Function.Periodic (fun z => h z t) L) (hQ : Function.Periodic (fun z => Q z t) L) :
    Function.Periodic (fun z => meanVelocity h Q z t) L := by
  intro z
  simp only [meanVelocity, hh z, hQ z]

private theorem hasDerivAt_meanVelocity {h Q Qz : ℝ → ℝ → ℝ} {t : ℝ}
    (hh : ContDiff ℝ 1 (fun z => h z t)) (hPos : ∀ z, 0 < h z t)
    (hQz : ∀ z, HasDerivAt (fun x => Q x t) (Qz z t) z) (z : ℝ) :
    HasDerivAt (fun x => meanVelocity h Q x t)
      ((Qz z t * (Real.pi * h z t ^ 2) - Q z t * (Real.pi * (2 * h z t *
        deriv (fun x => h x t) z))) / (Real.pi * h z t ^ 2) ^ 2) z := by
  have hh' := (hh.differentiable (by norm_num) z).hasDerivAt
  have hs : HasDerivAt (fun x => h x t ^ 2)
      (2 * h z t * deriv (fun x => h x t) z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh'.fun_pow 2
  exact (hQz z).div (hs.const_mul Real.pi)
    (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hPos z).ne'))

private theorem continuous_meanVelocity_deriv {h Q Qz : ℝ → ℝ → ℝ} {t : ℝ}
    (hh : ContDiff ℝ 1 (fun z => h z t)) (hPos : ∀ z, 0 < h z t)
    (hQ : ∀ z, HasDerivAt (fun x => Q x t) (Qz z t) z)
    (hQz : Continuous (fun z => Qz z t)) :
    Continuous (deriv fun z => meanVelocity h Q z t) := by
  have hc : Continuous (fun z => Q z t) :=
    continuous_iff_continuousAt.mpr fun z => (hQ z).continuousAt
  rw [show (deriv fun z => meanVelocity h Q z t) = _ from
    funext fun z => (hasDerivAt_meanVelocity hh hPos hQ z).deriv]
  exact ((hQz.mul (continuous_const.mul (hh.continuous.pow 2))).sub
    (hc.mul (continuous_const.mul
      ((continuous_const.mul hh.continuous).mul hh.continuous_deriv_one)))).div
    ((continuous_const.mul (hh.continuous.pow 2)).pow 2)
    (fun z => pow_ne_zero 2 (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hPos z).ne')))

/-- The flux, force, tension and remainder in the reduction, with axial coordinate first. -/
def flux {L : ℝ} (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L) (z t : ℝ) : ℝ :=
  sectionFlux (h t) (u t) z

def force {L : ℝ} (η γ : ℝ) (h : ℝ → AddCircle L → ℝ)
    (u : ℝ → Velocity L) (p : ℝ → Pressure L) (z t : ℝ) : ℝ :=
  axialForce η γ (h t) (u t) (p t) z

def tension {L : ℝ} (η γ : ℝ) (h : ℝ → AddCircle L → ℝ)
    (u : ℝ → Velocity L) (p : ℝ → Pressure L) (t : ℝ) : ℝ :=
  force η γ h u p 0 t / Real.pi

def sectionError {L : ℝ} (η γ : ℝ) (h : ℝ → AddCircle L → ℝ)
    (u : ℝ → Velocity L) (p : ℝ → Pressure L) (z t : ℝ) : ℝ :=
  let G (x τ : ℝ) := liftCircle L (h τ) x
  force η γ h u p z t / Real.pi - γ * G z t -
    3 * η * G z t ^ 2 * deriv (fun x => meanVelocity G (flux h u) x t) z

/-- The two slab balances, transported labels, and the transformed radius and period laws. -/
structure VolumeLabelReduction {L : ℝ} (η γ : ℝ) (times : Set ℝ) (t₀ : ℝ)
    (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L) (p : ℝ → Pressure L)
    (s Z : ℝ → ℝ → ℝ) : Prop where
  forceBalance : ∀ z t, t ∈ times → HasDerivAt (fun x => force η γ h u p x t) 0 z
  massBalance : ∀ z t, t ∈ times → HasDerivWithinAt
    (fun τ => liftCircle L (h τ) z ^ 2)
    (-deriv (fun x => liftCircle L (h t) x ^ 2 *
      meanVelocity (fun y τ => liftCircle L (h τ) y) (flux h u) x t) z) times t
  labelAxial : ∀ z t, t ∈ times → HasDerivAt (fun x => s x t) (liftCircle L (h t) z ^ 2) z
  labelTime : ∀ z t, t ∈ times → HasDerivWithinAt (s z) (-flux h u z t / Real.pi) times t
  labelTransport : ∀ z t, t ∈ times → HasDerivWithinAt (s z)
    (-(meanVelocity (fun y τ => liftCircle L (h τ) y) (flux h u) z t *
      deriv (fun x => s x t) z)) times t
  conservedVolume : ∀ t ∈ times,
    labelPeriod (fun x τ => liftCircle L (h τ) x) L t =
      labelPeriod (fun x τ => liftCircle L (h τ) x) L t₀
  labelShift : ∀ z t, t ∈ times → s (z + L) t = s z t +
    labelPeriod (fun x τ => liftCircle L (h τ) x) L t₀
  inverseLeft : ∀ z t, t ∈ times → Z (s z t) t = z
  inverseRight : ∀ l t, t ∈ times → s (Z l t) t = l
  inverseAxial : ∀ l t, t ∈ times →
    HasDerivAt (fun x => Z x t) ((liftCircle L (h t) (Z l t) ^ 2)⁻¹) l
  inverseTime : ∀ l t, t ∈ times → HasDerivWithinAt (Z l)
    (meanVelocity (fun y τ => liftCircle L (h τ) y) (flux h u) (Z l t) t) times t
  radiusLaw : ∀ l t, t ∈ times → HasDerivWithinAt
    (fun τ => liftCircle L (h τ) (Z l τ))
    (γ / (6 * η) * (1 - (tension η γ h u p t - sectionError η γ h u p (Z l t) t) /
      (γ * liftCircle L (h t) (Z l t)))) times t
  periodLength : ∀ t ∈ times,
    L = ∫ l in 0..labelPeriod (fun x τ => liftCircle L (h τ) x) L t₀,
      (liftCircle L (h t) (Z l t) ^ 2)⁻¹
  tensionLaw : ∀ t ∈ times,
    let S := labelPeriod (fun x τ => liftCircle L (h τ) x) L t₀
    let H := fun l => liftCircle L (h t) (Z l t)
    let E := fun l => sectionError η γ h u p (Z l t) t
    tension η γ h u p t =
      (γ * (∫ l in 0..S, (H l ^ 3)⁻¹) + ∫ l in 0..S, E l * (H l ^ 4)⁻¹) /
        (∫ l in 0..S, (H l ^ 4)⁻¹)

/-- Classical Stokes flow satisfies the volume-label evolution and period identities. -/
theorem result {L η γ : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ)
    {times : Set ℝ} (hI : OrdConnected times) {z₀ t₀ : ℝ} (ht₀ : t₀ ∈ times)
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    (hPos : ∀ t ∈ times, ∀ z, 0 < h t z)
    (hAxis : ∀ t ∈ times, ContDiff ℝ 2 (liftCircle L (h t)))
    {dh : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hJoint : ∀ x ∈ univ ×ˢ times,
      HasFDerivWithinAt (fun y : ℝ × ℝ => liftCircle L (h y.2) y.1) (dh x) (univ ×ˢ times) x)
    (hDerivative : ContinuousOn dh (univ ×ˢ times))
    (hStokes : ∀ t ∈ times, ClassicalStokes η γ (h t) (u t) (p t))
    (hKinematic : ∀ z t, t ∈ times → dh (z, t) (0, 1) = kinematicVelocity (h t) (u t) z) :
    ∃ s Z : ℝ → ℝ → ℝ,
      s = volumeLabel (fun x τ => liftCircle L (h τ) x) (flux h u) z₀ t₀ ∧
        VolumeLabelReduction η γ times t₀ h u p s Z := by
  let G (z t : ℝ) := liftCircle L (h t) z
  let Q := flux h u
  let Qz (z t : ℝ) := -(2 * Real.pi * G z t * dh (z, t) (0, 1))
  let s := volumeLabel G Q z₀ t₀
  let S := labelPeriod G L t₀
  let V := meanVelocity G Q
  have hL : 0 < L := Fact.out
  have hgPos (z t : ℝ) (ht : t ∈ times) : 0 < G z t := hPos t ht _
  have hgC1 (t : ℝ) (ht : t ∈ times) : ContDiff ℝ 1 (fun x => G x t) :=
    (hAxis t ht).of_le (by norm_num)
  have hgC (t : ℝ) (ht : t ∈ times) : Continuous (fun x => G x t) := (hgC1 t ht).continuous
  have hh (t : ℝ) (ht : t ∈ times) : Continuous (h t) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (hgC t ht)
  have hgPeriod (t : ℝ) : Function.Periodic (fun x => G x t) L := liftCircle_periodic (h t)
  have hQPeriod (t : ℝ) : Function.Periodic (fun x => Q x t) L := sectionFlux_periodic (u t)
  have hQderiv (z t : ℝ) (ht : t ∈ times) : HasDerivAt (fun x => Q x t) (Qz z t) z := by
    exact (hasDerivAt_sectionFlux (hh t ht) (hPos t ht) (hgC1 t ht) (hStokes t ht) z).congr_deriv
      (by simp only [Qz, G, hKinematic z t ht])
  have hJointC : ContinuousOn (fun x : ℝ × ℝ => G x.1 x.2) (univ ×ˢ times) :=
    fun x hx => (hJoint x hx).continuousWithinAt
  have hQzC : ContinuousOn (fun x : ℝ × ℝ => Qz x.1 x.2) (univ ×ˢ times) :=
    ((continuousOn_const.mul hJointC).mul (hDerivative.clm_apply continuousOn_const)).neg
  have hArea (z t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt (fun τ => G z τ ^ 2) (-Qz z t / Real.pi) times t := by
    have hslope := (hJoint (z, t) ⟨mem_univ _, ht⟩).comp_hasDerivWithinAt_of_eq t
      (f := fun τ : ℝ => (z, τ))
      (((hasDerivAt_const t z).prodMk (hasDerivAt_id t)).hasDerivWithinAt)
      (fun τ hτ => show (z, τ) ∈ univ ×ˢ times from ⟨mem_univ _, hτ⟩) rfl
    have hsquare : HasDerivWithinAt (fun τ => G z τ ^ 2)
        (2 * G z t * dh (z, t) (0, 1)) times t := by
      simpa only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, G] using hslope.fun_pow 2
    refine hsquare.congr_deriv ?_
    change 2 * G z t * dh (z, t) (0, 1) = -(-(2 * Real.pi * G z t * dh (z, t) (0, 1))) / Real.pi
    field_simp [Real.pi_ne_zero]
  have hWindow (t : ℝ) (ht : t ∈ times) := exists_compactTimeWindow hI ht₀ ht
  have hLabelTime (z t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt (s z) (-Q z t / Real.pi) times t := by
    obtain ⟨c, d, hsub, hbase, hnow, hnear⟩ := hWindow t ht
    have hDom : (univ : Set ℝ) ×ˢ Icc c d ⊆ univ ×ˢ times :=
      prod_mono_right hsub
    have hQd := fun x τ hτ => hQderiv x τ (hsub hτ)
    have hMean : ∀ τ ∈ Icc c d, (∫ x in 0..L, Q x τ) = 0 := fun τ hτ =>
      sectionFlux_integral_eq_zero (hh τ (hsub hτ)) (hStokes τ (hsub hτ))
    have hQc := continuousOn_sectionFlux_from_normalization hL (hnow.1.trans hnow.2)
      (hQzC.mono hDom) hQd hMean
    have hd := hasDerivWithinAt_volumeLabel_time (z₀ := z₀) (z := z) hbase hnow
      (hJointC.mono hDom) hQc (hQzC.mono hDom) hQd
      (fun x τ hτ => (hArea x τ (hsub hτ)).mono hsub)
    exact hd.mono_of_mem_nhdsWithin hnear
  have hConserve (t : ℝ) (ht : t ∈ times) : labelPeriod G L t = S := by
    obtain ⟨c, d, hsub, hbase, hnow, _⟩ := hWindow t ht
    have hDom : (univ : Set ℝ) ×ˢ Icc c d ⊆ univ ×ˢ times := prod_mono_right hsub
    exact labelPeriod_timeInvariantOn hbase hnow (hJointC.mono hDom) (hQzC.mono hDom)
      (fun τ _ => hQPeriod τ) (fun x τ hτ => hQderiv x τ (hsub hτ))
      (fun x τ hτ => (hArea x τ (hsub hτ)).mono hsub)
  have hShift (z t : ℝ) (ht : t ∈ times) : s (z + L) t = s z t + S := by
    simpa only [Int.cast_one, one_mul, hConserve t ht] using
      (volumeLabel_shift_int (Q := Q) (z₀ := z₀) (t₀ := t₀) (z := z) 1
        (hgC t ht) (hgPeriod t))
  let chart (t : ℝ) (ht : t ∈ times) : ℝ ≃o ℝ :=
    volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL (hgC t ht)
      (fun z => hgPos z t ht) (hgPeriod t)
  classical
  let Z (l t : ℝ) := if ht : t ∈ times then (chart t ht).symm l else 0
  have hZ (l t : ℝ) (ht : t ∈ times) : Z l t = (chart t ht).symm l := dite_eq_left ht
  have hLeft (z t : ℝ) (ht : t ∈ times) : Z (s z t) t = z := by
    rw [hZ _ _ ht]
    exact (chart t ht).symm_apply_apply z
  have hRight (l t : ℝ) (ht : t ∈ times) : s (Z l t) t = l := by
    rw [hZ _ _ ht]
    exact (chart t ht).apply_symm_apply l
  have hZspace (l t : ℝ) (ht : t ∈ times) :
      HasDerivAt (fun x => Z x t) ((G (Z l t) t ^ 2)⁻¹) l := by
    simp_rw [hZ _ t ht]
    exact hasDerivAt_inverseVolumeLabel (Q := Q) (z₀ := z₀) (t₀ := t₀) hL
      (hgC t ht) (fun z => hgPos z t ht) (hgPeriod t) l
  have hZshift (l t : ℝ) (ht : t ∈ times) : Z (l + S) t = Z l t + L := by
    rw [← hLeft (Z l t + L) t ht, hShift (Z l t) t ht, hRight l t ht]
  have hZtime (l t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt (Z l) (V (Z l t) t) times t := by
    obtain ⟨c, d, hsub, _, hnow, hnear⟩ := hWindow t ht
    have hDom : (univ : Set ℝ) ×ˢ Icc c d ⊆ univ ×ˢ times := prod_mono_right hsub
    have hd := hasDerivWithinAt_inverseVolumeLabel_time (z₀ := z₀) (t₀ := t₀)
      hnow (hJointC.mono hDom) (fun z τ hτ => hgPos z τ (hsub hτ))
      (fun z τ hτ => (hLabelTime z τ (hsub hτ)).mono hsub)
      (fun τ hτ => hRight l τ (hsub hτ))
    exact (hd.mono_of_mem_nhdsWithin hnear).congr_deriv (by simp [V, meanVelocity, div_div])
  have hVderiv (z t : ℝ) (ht : t ∈ times) :
      HasDerivAt (fun x => V x t) (deriv (fun x => V x t) z) z :=
    (hasDerivAt_meanVelocity (hgC1 t ht) (fun x => hgPos x t ht)
      (fun x => hQderiv x t ht) z).differentiableAt.hasDerivAt
  have hVgrad (t : ℝ) (ht : t ∈ times) : Continuous (deriv fun x => V x t) := by
    apply continuous_meanVelocity_deriv (hgC1 t ht) (fun x => hgPos x t ht)
      (fun x => hQderiv x t ht)
    exact continuousOn_univ.mp (hQzC.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ => ⟨mem_univ _, ht⟩)
  have hVQ (z t : ℝ) (ht : t ∈ times) : Real.pi * G z t ^ 2 * V z t = Q z t := by
    dsimp only [V, meanVelocity]
    field_simp [Real.pi_ne_zero, (hgPos z t ht).ne']
  have hFconst (z t : ℝ) (ht : t ∈ times) : force η γ h u p z t = force η γ h u p 0 t :=
    axialForce_eq (hh t ht) (hPos t ht) (hAxis t ht) (hStokes t ht) z 0
  have hE (z t : ℝ) (ht : t ∈ times) : sectionError η γ h u p z t =
      tension η γ h u p t - γ * G z t - 3 * η * G z t ^ 2 * deriv (fun x => V x t) z := by
    simp only [sectionError, hFconst z t ht, tension, G, V, Q]
  have hS : 0 < S := labelPeriod_pos hL (hgC t₀ ht₀) (fun z => hgPos z t₀ ht₀)
  refine ⟨s, Z, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, hLabelTime, ?_, hConserve, hShift, hLeft, hRight, hZspace, hZtime, ?_, ?_, ?_⟩
  · intro z t ht
    exact hasDerivAt_axialForce (hh t ht) (hPos t ht) (hAxis t ht) (hStokes t ht) z
  · intro z t ht
    have hMeanFlux : (fun x => G x t ^ 2 * V x t) = fun x => Q x t / Real.pi := by
      funext x
      apply (eq_div_iff Real.pi_ne_zero).mpr
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hVQ x t ht
    rw [hMeanFlux, ((hQderiv z t ht).div_const Real.pi).deriv, ← neg_div]
    exact hArea z t ht
  · intro z t ht
    exact hasDerivAt_volumeLabel_axial z₀ t₀ z t (hgC t ht)
  · intro z t ht
    refine (hLabelTime z t ht).congr_deriv ?_
    change -Q z t / Real.pi = -(V z t * deriv (fun x => s x t) z)
    rw [(hasDerivAt_volumeLabel_axial (Q := Q) z₀ t₀ z t (hgC t ht)).deriv]
    dsimp only [V, meanVelocity]
    field_simp [Real.pi_ne_zero, (hgPos z t ht).ne']
  · intro l t ht
    have hM : HasDerivAt (fun x => Real.pi * G x t ^ 2 * V x t)
        (-(2 * Real.pi * G (Z l t) t * dh (Z l t, t) (0, 1))) (Z l t) := by
      simp_rw [hVQ _ t ht]
      exact hQderiv (Z l t) t ht
    have hd := hasDerivWithinAt_labelRadius_of_mass ht (hgPos (Z l t) t ht)
      (hJoint (Z l t, t) ⟨mem_univ _, ht⟩) (hZtime l t ht) (hVderiv (Z l t) t ht) hM
    exact hd.congr_deriv (Prop01Period.radiusLaw hγ hη (hgPos (Z l t) t ht)
      (hE (Z l t) t ht) rfl)
  · intro t ht
    have hZc : Continuous (fun l => Z l t) :=
      continuous_iff_continuousAt.mpr fun l => (hZspace l t ht).continuousAt
    refine Prop01Period.periodLength ((hgC t ht).comp hZc) (fun l => hgPos (Z l t) t ht)
      (fun l => hZspace l t ht) ?_
    simpa only [zero_add] using hZshift 0 t ht
  · intro t ht
    have hZc : Continuous (fun l => Z l t) :=
      continuous_iff_continuousAt.mpr fun l => (hZspace l t ht).continuousAt
    have hEc : Continuous (fun l => sectionError η γ h u p (Z l t) t) := by
      simp_rw [hE _ t ht]
      exact ((continuous_const.sub (continuous_const.mul ((hgC t ht).comp hZc))).sub
        ((continuous_const.mul (((hgC t ht).comp hZc).pow 2)).mul ((hVgrad t ht).comp hZc)))
    refine Prop01Period.tensionQuotient hS ((hgC t ht).comp hZc)
      (fun l => hgPos (Z l t) t ht) hEc (hVgrad t ht) (fun l => hZspace l t ht)
      (fun z => hVderiv z t ht) ?_ (fun l => hE (Z l t) t ht)
    have hZS : Z S t = Z 0 t + L := by simpa only [zero_add] using hZshift 0 t ht
    rw [hZS]
    exact meanVelocity_periodic (hgPeriod t) (hQPeriod t) (Z 0 t)

end

end DropFormation.Manuscript.S02.Prop01
