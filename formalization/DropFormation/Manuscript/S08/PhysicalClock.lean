import DropFormation.Manuscript.S04.Prop02Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The physical clock in §8

Section 4 uses `t̂ = γ t / (6 η)` and `dσ = d t̂ / m`. With `γ = η = 1`, the
physical time and its terminal value are six times the respective scalar
times. The inverse clock maps physical times below the terminal value to
logarithmic times and diverges at the terminal value from the left.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.S08.PhysicalClock

open S04.Prop02Asymptotics

/-- Physical time in the normalization `γ = η = 1`. -/
noncomputable def physicalTime (m : ℝ → ℝ) (σ : ℝ) : ℝ :=
  6 * ∫ r in (0 : ℝ)..σ, m r

/-- The physical terminal time from the scalar mass tail. -/
noncomputable def physicalTerminalTime (m : ℝ → ℝ) : ℝ := 6 * scalarTerminalTime m

/-- The inverse of the physical clock on `Ici 0`. -/
noncomputable def logarithmicTime (m : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn (physicalTime m) (Ici 0)

@[simp]
theorem physicalTime_zero (m : ℝ → ℝ) : physicalTime m 0 = 0 := by simp [physicalTime]

private theorem physicalTime_agrees_with_extension (m : ℝ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    physicalTime m σ = physicalTime (fun r => m (max 0 r)) σ := by
  unfold physicalTime
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hσ] at hr
  change m r = m (max 0 r)
  rw [max_eq_right hr.1]

/-- The forward physical clock has derivative `6m`, including the right derivative at zero. -/
theorem hasDerivWithinAt_physicalTime {m : ℝ → ℝ} (hc : ContinuousOn m (Ici (0 : ℝ)))
    {σ : ℝ} (hσ : 0 ≤ σ) : HasDerivWithinAt (physicalTime m) (6 * m σ) (Ici 0) σ := by
  let extended := fun r : ℝ => m (max 0 r)
  have hExtended : Continuous extended := hc.comp_continuous (continuous_const.max continuous_id)
    (fun r => mem_Ici.mpr (le_max_left 0 r))
  have hDeriv : HasDerivAt (physicalTime extended) (6 * extended σ) σ :=
    (intervalIntegral.integral_hasDerivAt_right (hExtended.intervalIntegrable 0 σ)
      hExtended.stronglyMeasurable.stronglyMeasurableAtFilter hExtended.continuousAt).const_mul 6
  refine (hDeriv.hasDerivWithinAt.congr_of_mem (fun _ hx =>
    physicalTime_agrees_with_extension m hx) hσ).congr_deriv ?_
  simp [extended, max_eq_right hσ]

theorem hasDerivAt_physicalTime {m : ℝ → ℝ} (hc : ContinuousOn m (Ici (0 : ℝ)))
    {σ : ℝ} (hσ : 0 < σ) : HasDerivAt (physicalTime m) (6 * m σ) σ :=
  (hasDerivWithinAt_physicalTime hc hσ.le).hasDerivAt (Ici_mem_nhds hσ)

theorem continuousOn_physicalTime {m : ℝ → ℝ} (hc : ContinuousOn m (Ici (0 : ℝ))) :
    ContinuousOn (physicalTime m) (Ici 0) :=
  fun _ hσ => (hasDerivWithinAt_physicalTime hc hσ).continuousWithinAt

private theorem intervalIntegrable_mass {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable m volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (hm.mono_set fun _ ht => ha.trans_lt ht.1)

/-- The physical clock is determined by its initial value and derivative. -/
theorem eq_physicalTime_of_derivative {m t : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn t (Ici (0 : ℝ))) (hZero : t 0 = 0)
    (hDeriv : ∀ σ > 0, HasDerivAt t (6 * m σ) σ) : EqOn t (physicalTime m) (Ici 0) := by
  intro σ hσ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ
    (hc.mono Icc_subset_Ici_self) (fun r hr => hDeriv r hr.1)
    ((intervalIntegrable_mass hm le_rfl hσ).const_mul 6)
  rw [hZero, sub_zero, intervalIntegral.integral_const_mul] at h
  exact h.symm

theorem strictMonoOn_physicalTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hp : ∀ σ ≥ 0, 0 < m σ) : StrictMonoOn (physicalTime m) (Ici 0) := by
  intro a ha b _ hab
  have hInt := intervalIntegrable_mass hm ha hab.le
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mass hm le_rfl ha) hInt
  have hPos := intervalIntegral.intervalIntegral_pos_of_pos_on hInt (fun t ht => hp t
    (ha.trans ht.1.le)) hab
  unfold physicalTime
  linarith only [hAdd, hPos]

theorem tendsto_physicalTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ))) :
    Tendsto (physicalTime m) atTop (𝓝 (physicalTerminalTime m)) :=
  (intervalIntegral_tendsto_integral_Ioi 0 hm tendsto_id).const_mul 6

theorem physicalTime_nonneg {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hp : ∀ σ ≥ 0, 0 < m σ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ physicalTime m σ := by
  simpa only [physicalTime_zero] using
    (strictMonoOn_physicalTime hm hp).monotoneOn (mem_Ici.mpr le_rfl) hσ hσ

theorem physicalTime_lt_terminal {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hp : ∀ σ ≥ 0, 0 < m σ) {σ : ℝ} (hσ : 0 ≤ σ) :
    physicalTime m σ < physicalTerminalTime m := by
  have hMono := strictMonoOn_physicalTime hm hp
  have hNext : 0 ≤ σ + 1 := by linarith only [hσ]
  refine (hMono hσ hNext (lt_add_one σ)).trans_le ?_
  apply ge_of_tendsto (tendsto_physicalTime hm)
  filter_upwards [eventually_ge_atTop (σ + 1)] with r hr
  exact hMono.monotoneOn hNext (hNext.trans hr) hr

theorem physicalTerminalTime_pos {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hp : ∀ σ ≥ 0, 0 < m σ) : 0 < physicalTerminalTime m := by
  simpa only [physicalTime_zero] using physicalTime_lt_terminal hm hp (σ := 0) le_rfl

/-- Physical time gives a bijection between nonnegative logarithmic times and the physical
half-open time interval. -/
theorem bijOn_physicalTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ) :
    BijOn (physicalTime m) (Ici 0) (Ico 0 (physicalTerminalTime m)) := by
  refine ⟨fun _ hs => ⟨physicalTime_nonneg hm hp hs, physicalTime_lt_terminal hm hp hs⟩,
    (strictMonoOn_physicalTime hm hp).injOn, ?_⟩
  intro t ht
  have hLate : ∀ᶠ σ in atTop, t < physicalTime m σ :=
    (tendsto_physicalTime hm).eventually (Ioi_mem_nhds ht.2)
  obtain ⟨b, hb, hbt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hLate).exists
  have ht' : t ∈ Icc (physicalTime m 0) (physicalTime m b) :=
    ⟨by simpa only [physicalTime_zero] using ht.1, hbt.le⟩
  rcases intermediate_value_Icc hb ((continuousOn_physicalTime hc).mono Icc_subset_Ici_self) ht'
    with ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.1, rfl⟩

theorem logarithmicTime_physicalTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hp : ∀ σ ≥ 0, 0 < m σ) {σ : ℝ} (hσ : 0 ≤ σ) :
    logarithmicTime m (physicalTime m σ) = σ :=
  (strictMonoOn_physicalTime hm hp).injOn.leftInvOn_invFunOn hσ

private theorem logarithmicTime_spec {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ico 0 (physicalTerminalTime m)) :
    0 ≤ logarithmicTime m t ∧ physicalTime m (logarithmicTime m t) = t :=
  Function.invFunOn_pos ((bijOn_physicalTime hm hc hp).surjOn ht)

theorem logarithmicTime_nonneg {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ico 0 (physicalTerminalTime m)) : 0 ≤ logarithmicTime m t :=
  (logarithmicTime_spec hm hc hp ht).1

theorem physicalTime_logarithmicTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ico 0 (physicalTerminalTime m)) :
    physicalTime m (logarithmicTime m t) = t := (logarithmicTime_spec hm hc hp ht).2

theorem strictMonoOn_logarithmicTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ) :
    StrictMonoOn (logarithmicTime m) (Ico 0 (physicalTerminalTime m)) := by
  intro s hs t ht hst
  obtain ⟨hs₀, hsEq⟩ := logarithmicTime_spec hm hc hp hs
  obtain ⟨ht₀, htEq⟩ := logarithmicTime_spec hm hc hp ht
  by_contra! h
  have h' := (strictMonoOn_physicalTime hm hp).monotoneOn ht₀ hs₀ h
  rw [hsEq, htEq] at h'
  exact (not_le_of_gt hst) h'

theorem logarithmicTime_pos {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ioo 0 (physicalTerminalTime m)) : 0 < logarithmicTime m t := by
  have hZero : logarithmicTime m 0 = 0 := by
    simpa only [physicalTime_zero] using logarithmicTime_physicalTime hm hp (σ := 0) le_rfl
  have hlt := strictMonoOn_logarithmicTime hm hc hp
    (show (0 : ℝ) ∈ Ico 0 (physicalTerminalTime m) from ⟨le_rfl, physicalTerminalTime_pos hm hp⟩)
    (show t ∈ Ico 0 (physicalTerminalTime m) from ⟨ht.1.le, ht.2⟩) ht.1
  simpa only [hZero] using hlt

theorem hasDerivAt_logarithmicTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ioo 0 (physicalTerminalTime m)) :
    HasDerivAt (logarithmicTime m) ((6 * m (logarithmicTime m t))⁻¹) t := by
  let J := Ioo (0 : ℝ) (physicalTerminalTime m)
  have hImage : logarithmicTime m '' J = Ioi 0 := by
    ext σ
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact logarithmicTime_pos hm hc hp hs
    · intro hσ
      change 0 < σ at hσ
      have h₀ := (strictMonoOn_physicalTime hm hp)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσ.le) hσ
      rw [physicalTime_zero] at h₀
      exact ⟨physicalTime m σ, ⟨h₀, physicalTime_lt_terminal hm hp hσ.le⟩,
        logarithmicTime_physicalTime hm hp hσ.le⟩
  have hJ : J ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hσ := logarithmicTime_pos hm hc hp ht
  have hMono := (strictMonoOn_logarithmicTime hm hc hp).mono (Ioo_subset_Ico_self :
    J ⊆ Ico 0 (physicalTerminalTime m))
  have hCont : ContinuousAt (logarithmicTime m) t :=
    hMono.continuousAt_of_image_mem_nhds hJ (hImage.symm ▸ Ioi_mem_nhds hσ)
  refine HasDerivAt.of_local_left_inverse hCont (hasDerivAt_physicalTime hc hσ)
    (mul_pos (by norm_num) (hp _ hσ.le)).ne' ?_
  filter_upwards [hJ] with s hs
  exact physicalTime_logarithmicTime hm hc hp (Ioo_subset_Ico_self hs)

/-- As physical time approaches its terminal value from the left, logarithmic time diverges. -/
theorem tendsto_logarithmicTime {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ) :
    Tendsto (logarithmicTime m) (𝓝[<] physicalTerminalTime m) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let σ := max 0 b
  have hσ : 0 ≤ σ := le_max_left _ _
  have h₀ := physicalTime_nonneg hm hp hσ
  have hT := physicalTime_lt_terminal hm hp hσ
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hmono := strictMonoOn_logarithmicTime hm hc hp
    (show physicalTime m σ ∈ Ico 0 (physicalTerminalTime m) from ⟨h₀, hT⟩)
    (show t ∈ Ico 0 (physicalTerminalTime m) from ⟨h₀.trans ht.1.le, ht.2⟩) ht.1
  rw [logarithmicTime_physicalTime hm hp hσ] at hmono
  exact (le_max_right (0 : ℝ) b).trans hmono.le

/-- The exact remaining-time identity used to pass the scalar limits to physical time. -/
theorem physicalTerminalTime_sub_eq {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ)
    {t : ℝ} (ht : t ∈ Ico 0 (physicalTerminalTime m)) :
    physicalTerminalTime m - t = 6 * scalarTimeRemaining m (logarithmicTime m t) := by
  obtain ⟨hσ, htEq⟩ := logarithmicTime_spec hm hc hp ht
  calc
    _ = physicalTerminalTime m - physicalTime m (logarithmicTime m t) := by rw [htEq]
    _ = _ := by
      rw [scalarTimeRemaining_eq_sub hm hσ, physicalTerminalTime, physicalTime]
      ring

/-- The mass slope in physical time is the scalar slope divided by six. -/
theorem tendsto_physicalMass_rate {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ) {χ : ℝ}
    (h : Tendsto (fun σ => m σ / scalarTimeRemaining m σ) atTop (𝓝 χ)) :
    Tendsto (fun t => m (logarithmicTime m t) / (physicalTerminalTime m - t))
      (𝓝[<] physicalTerminalTime m) (𝓝 (χ / 6)) := by
  refine ((h.comp (tendsto_logarithmicTime hm hc hp)).div_const 6).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (physicalTerminalTime_pos hm hp)] with t ht
  change m (logarithmicTime m t) / scalarTimeRemaining m (logarithmicTime m t) / 6 = _
  rw [physicalTerminalTime_sub_eq hm hc hp (Ioo_subset_Ico_self ht), div_div, mul_comm]

/-- The physical length coefficient is multiplied by `6⁻ᵟ`. -/
theorem tendsto_physicalLength_scale {m l : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hc : ContinuousOn m (Ici (0 : ℝ))) (hp : ∀ σ ≥ 0, 0 < m σ) {δ scale : ℝ}
    (h : Tendsto (fun σ => l σ / (scalarTimeRemaining m σ) ^ δ) atTop (𝓝 scale)) :
    Tendsto (fun t => l (logarithmicTime m t) / (physicalTerminalTime m - t) ^ δ)
      (𝓝[<] physicalTerminalTime m) (𝓝 (scale / (6 : ℝ) ^ δ)) := by
  refine ((h.comp (tendsto_logarithmicTime hm hc hp)).div_const ((6 : ℝ) ^ δ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (physicalTerminalTime_pos hm hp)] with t ht
  have hTime := physicalTerminalTime_sub_eq hm hc hp (Ioo_subset_Ico_self ht)
  have hTail : 0 ≤ scalarTimeRemaining m (logarithmicTime m t) := by
    linarith only [hTime, ht.2]
  change l (logarithmicTime m t) / (scalarTimeRemaining m (logarithmicTime m t)) ^ δ / (6 : ℝ) ^ δ = _
  rw [hTime, Real.mul_rpow (by norm_num : 0 ≤ (6 : ℝ)) hTail, div_div, mul_comm]

end DropFormation.Manuscript.S08.PhysicalClock
