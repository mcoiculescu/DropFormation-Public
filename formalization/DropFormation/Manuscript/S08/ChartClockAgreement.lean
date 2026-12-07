import DropFormation.Manuscript.S08.PhysicalClock
import DropFormation.Manuscript.S08.TerminalMass

/-!
# The integral clock of the positive graph and the clock of its scalar chart
-/

namespace DropFormation.Manuscript.S08.ChartClockAgreement

open Filter MeasureTheory Set
open scoped Topology

theorem hasDerivWithinAt_graph_logarithmicTime {T : ℝ} {m : ℝ → ℝ}
    (hCont : ContinuousOn m (Ico 0 T)) (hPos : ∀ t ∈ Ico 0 T, 0 < m t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (TerminalMass.logarithmicTime m) ((6 * m t)⁻¹) (Ico 0 T) t := by
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  let u (v : ℝ) := min b (max 0 v)
  have hContU : Continuous u := continuous_const.min (continuous_const.max continuous_id)
  have hURange (v : ℝ) : u v ∈ Ico 0 T :=
    ⟨le_min (ht.1.trans htb.le) (le_max_left _ _), (min_le_left _ _).trans_lt hbT⟩
  have hU (v : ℝ) (hv : v ∈ Icc 0 b) : u v = v := by
    simp [u, max_eq_right hv.1, min_eq_right hv.2]
  let f (v : ℝ) := (6 * m (u v))⁻¹
  have hf : Continuous f :=
    (continuous_const.mul (hCont.comp_continuous hContU hURange)).inv₀ fun v =>
      (mul_pos (by norm_num) (hPos (u v) (hURange v))).ne'
  have hEq : EqOn (TerminalMass.logarithmicTime m) (fun s => ∫ v in (0 : ℝ)..s, f v) (Icc 0 b) := by
    intro s hs
    unfold TerminalMass.logarithmicTime
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hs.1] at hv
    change (6 * m v)⁻¹ = (6 * m (u v))⁻¹
    rw [hU v ⟨hv.1, hv.2.trans hs.2⟩]
  have hBd : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  have hNear : Icc (0 : ℝ) b ∈ 𝓝[Ico 0 T] t := by
    apply mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds htb)))
    exact fun _ hv => ⟨hv.1.1, hv.2.le⟩
  have hD := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine ((hD.hasDerivWithinAt.congr_of_mem hEq hBd).mono_of_mem_nhdsWithin hNear).congr_deriv ?_
  change (6 * m (u t))⁻¹ = _
  rw [hU t hBd]

private theorem graph_clock_strictMono {T : ℝ} {m : ℝ → ℝ}
    (hCont : ContinuousOn m (Ico 0 T)) (hPos : ∀ t ∈ Ico 0 T, 0 < m t) :
    StrictMonoOn (TerminalMass.logarithmicTime m) (Ico 0 T) := by
  have hD := fun t ht => hasDerivWithinAt_graph_logarithmicTime hCont hPos (t := t) ht
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _)
    (fun t ht => (hD t ht).continuousWithinAt)
    (fun t ht => (hD t (interior_subset ht)).mono interior_subset)
    (fun t ht => inv_pos.mpr (mul_pos (by norm_num) (hPos t (interior_subset ht))))

/-- The scalar chart uses the same maximum time as the physical graph. The
two clocks are inverse on the entire positive physical interval. -/
theorem chart_clock_agreement {T : ℝ} {m M : ℝ → ℝ} (hT : 0 < T)
    (hCont : ContinuousOn m (Ico 0 T)) (hPos : ∀ t ∈ Ico 0 T, 0 < m t)
    (hClock : Tendsto (TerminalMass.logarithmicTime m) (𝓝[<] T) atTop)
    (hM : IntegrableOn M (Ioi 0)) (hMC : ContinuousOn M (Ici 0)) (hMP : ∀ σ ≥ 0, 0 < M σ)
    (hMass : ∀ t ∈ Ico 0 T, M (TerminalMass.logarithmicTime m t) = m t) :
    PhysicalClock.physicalTerminalTime M = T ∧
      EqOn (PhysicalClock.logarithmicTime M) (TerminalMass.logarithmicTime m) (Ico 0 T) := by
  let σ := TerminalMass.logarithmicTime m
  have hσ₀ : σ 0 = 0 := by simp [σ, TerminalMass.logarithmicTime]
  have hStart : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hσpos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < σ t := by
    have hStrict := graph_clock_strictMono hCont hPos hStart (Ioo_subset_Ico_self ht) ht.1
    exact hσ₀ ▸ hStrict
  have hσnonneg (t : ℝ) (ht : t ∈ Ico 0 T) : 0 ≤ σ t := by
    have hWeak := (graph_clock_strictMono hCont hPos).monotoneOn hStart ht ht.1
    exact hσ₀ ▸ hWeak
  let f := PhysicalClock.physicalTime M ∘ σ
  have hfCont : ContinuousOn f (Ico 0 T) :=
    (PhysicalClock.continuousOn_physicalTime hMC).comp
      (fun t ht => (hasDerivWithinAt_graph_logarithmicTime hCont hPos ht).continuousWithinAt)
      (fun t ht => hσnonneg t ht)
  have hfDeriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt f 1 t := by
    have hN : Ico (0 : ℝ) T ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self
    have hσD := (hasDerivWithinAt_graph_logarithmicTime hCont hPos
      (Ioo_subset_Ico_self ht)).hasDerivAt hN
    refine ((PhysicalClock.hasDerivAt_physicalTime hMC (hσpos t ht)).comp t hσD).congr_deriv ?_
    rw [hMass t (Ioo_subset_Ico_self ht), mul_inv_cancel₀ (mul_pos (by norm_num) (hPos t (Ioo_subset_Ico_self ht))).ne']
  have hfZero : f 0 = 0 := by simp [f, hσ₀]
  have hfEq (t : ℝ) (ht : t ∈ Ico 0 T) : f t = t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hfCont.mono fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩)
      (fun s hs => hfDeriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (continuous_const.intervalIntegrable 0 t : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t)
    simpa [hfZero] using h.symm
  have hComp := (PhysicalClock.tendsto_physicalTime hM).comp hClock
  have hLate : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (0 : ℝ) T := Ioo_mem_nhdsLT hT
  have hToT : Tendsto f (𝓝[<] T) (𝓝 T) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] T) (𝓝 T)).congr'
    exact hLate.mono fun t ht => (hfEq t (Ioo_subset_Ico_self ht)).symm
  refine ⟨tendsto_nhds_unique hComp hToT, ?_⟩
  intro t ht
  have hEq : PhysicalClock.physicalTime M (σ t) = t := hfEq t ht
  change PhysicalClock.logarithmicTime M t = σ t
  conv_lhs => rw [← hEq]
  exact PhysicalClock.logarithmicTime_physicalTime hM hMP (hσnonneg t ht)

end DropFormation.Manuscript.S08.ChartClockAgreement
