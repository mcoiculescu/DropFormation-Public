import DropFormation.Manuscript.S04.Prop02
import DropFormation.Manuscript.S08.CentredProfileLimit
import DropFormation.Manuscript.S08.PhysicalClock

/-!
# Physical-time limits from Proposition 4.2
-/

namespace DropFormation.Manuscript.S08.PhysicalChartLimits

open Filter Set
open scoped Topology
open S03.Prop01 (deltaZero two_lt_deltaZero)
open S04.Prop02 PhysicalClock

theorem mass_constant_eq : (Similarity.qOfDelta deltaZero - 1) / 6 = Similarity.chiMin deltaZero := by
  unfold Similarity.qOfDelta Similarity.chiMin
  have hδ : deltaZero - 1 ≠ 0 := by linarith only [two_lt_deltaZero]
  field_simp [hδ]
  ring

theorem physical_chart_limits {μ : ℝ} {C : Chart} {P : Parameters μ}
    {A : ℝ} (hμ : 0 < μ) (hκ : 0 < P.κ) (h : ChartHypotheses C P (Ici 0))
    (hLimits : C.Limits P.κ) (hDecay : ∀ σ ≥ 0, |C.tension σ| ≤ A * Real.exp (-μ * σ)) :
    let T := physicalTerminalTime C.m
    let σ := logarithmicTime C.m
    0 < T ∧ (∀ᶠ t in 𝓝[<] T, 0 < C.l (σ t)) ∧
    Tendsto (fun t => C.tension (σ t)) (𝓝[<] T) (𝓝 0) ∧
    ∃ sStar lengthScale : ℝ, 0 < lengthScale ∧
      Tendsto (fun t => C.m (σ t) / (T - t)) (𝓝[<] T) (𝓝 (Similarity.chiMin deltaZero)) ∧
      Tendsto (fun t => C.l (σ t) / (T - t) ^ deltaZero) (𝓝[<] T) (𝓝 lengthScale) ∧
      Tendsto (fun t => (sStar - C.centre (σ t)) / C.l (σ t)) (𝓝[<] T) (𝓝 0) ∧
      TendstoLocallyUniformly
        (fun t y => C.normalizedHeight (σ t) (sStar + C.l (σ t) * y))
        (Similarity.profile deltaZero two_lt_deltaZero) (𝓝[<] T) := by
  obtain ⟨hmI, sStar, scale, hScale, hMass, hLength, hCentre, hMoving⟩ := hLimits
  have hm := h.mass_pos
  have hT := physicalTerminalTime_pos hmI hm
  have hClock := tendsto_logarithmicTime hmI h.mass_continuous hm
  have hEll : ∀ᶠ σ in atTop, 0 < C.l σ :=
    (eventually_ge_atTop (0 : ℝ)).mono h.scale_pos
  have hExp : Tendsto (fun σ : ℝ => Real.exp (-μ * σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hμ)).mpr tendsto_id)
  have hAbove : Tendsto (fun σ : ℝ => A * Real.exp (-μ * σ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul A
  have hP : Tendsto C.tension atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAbove
      (Eventually.of_forall fun σ => abs_nonneg (C.tension σ))
      ((eventually_ge_atTop (0 : ℝ)).mono hDecay)
  have hShift := CentredProfileLimit.relativeCentre_tendsto_zero hκ hEll hCentre
  have hFixed := CentredProfileLimit.tendstoUniformlyOn_fixedLabelProfile two_lt_deltaZero
    hEll hShift hMoving
  have hPhysicalMass := tendsto_physicalMass_rate hmI h.mass_continuous hm hMass
  rw [mass_constant_eq] at hPhysicalMass
  exact ⟨hT, hClock.eventually hEll, hP.comp hClock, sStar, scale / (6 : ℝ) ^ deltaZero,
    div_pos hScale (Real.rpow_pos_of_pos (by norm_num) _), hPhysicalMass,
    tendsto_physicalLength_scale hmI h.mass_continuous hm hLength, hShift.comp hClock,
    CentredProfileLimit.tendstoLocallyUniformly_comp_logTime hClock hFixed⟩

end DropFormation.Manuscript.S08.PhysicalChartLimits
