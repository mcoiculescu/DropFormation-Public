import DropFormation.Manuscript.S04.Prop02

/-!
# Physical initial tension in Proposition F.1

The uncorrected height-moment ratio in (boot:data-q) differs from the
physical tension by the weighted closure error. The period constraint
gives this difference exactly, and the pointwise relative error bounds
both the raw and the centre-normalized tension.
-/

open Filter MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01PhysicalTension

open S04.Prop02 (Chart)
open S03.Prop01 (selectedTension deltaZero one_lt_selectedTension)

/-- The data for the physical period identity at the initial slice. -/
structure InitialPhysicalPeriod (C : Chart) : Prop where
  period_pos : 0 < C.period
  mass_pos : 0 < C.m 0
  height_continuous : ContinuousOn (C.H 0) C.periodSet
  height_pos : ∀ s ∈ C.periodSet, 0 < C.H 0 s
  error_measurable : AEMeasurable (C.E 0) (volume.restrict C.periodSet)
  period_identity : C.T 0 =
    (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * (C.H 0 s ^ (4 : ℕ))⁻¹) /
      (∫ s in C.periodSet, (C.H 0 s ^ (4 : ℕ))⁻¹)

/-- The initial height-moment ratio denoted by (q_0) in (boot:data-q). -/
def uncorrectedTension (C : Chart) : ℝ :=
  (∫ s in C.periodSet, (C.H 0 s ^ (3 : ℕ))⁻¹) /
    (C.m 0 * (∫ s in C.periodSet, (C.H 0 s ^ (4 : ℕ))⁻¹))

theorem uncorrectedTension_eq_intervalIntegral {C : Chart} (hS : 0 ≤ C.period) :
    uncorrectedTension C =
      (∫ s in C.periodStart..C.periodStart + C.period, (C.H 0 s ^ (3 : ℕ))⁻¹) /
        (C.m 0 * (∫ s in C.periodStart..C.periodStart + C.period, (C.H 0 s ^ (4 : ℕ))⁻¹)) := by
  simp only [uncorrectedTension, Chart.periodSet, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hS)]

private theorem moment_integrable {C : Chart} (h : InitialPhysicalPeriod C) (k : ℕ) :
    IntegrableOn (fun s => (C.H 0 s ^ k)⁻¹) C.periodSet := by
  have hCont : ContinuousOn (fun s => (C.H 0 s ^ k)⁻¹) C.periodSet :=
    (h.height_continuous.pow k).inv₀ (fun s hs => pow_ne_zero _ (h.height_pos s hs).ne')
  exact hCont.integrableOn_compact (show IsCompact C.periodSet from isCompact_Icc)

private theorem moment_pos {C : Chart} (h : InitialPhysicalPeriod C) (k : ℕ) :
    0 < ∫ s in C.periodSet, (C.H 0 s ^ k)⁻¹ := by
  have hMeas : MeasurableSet C.periodSet := measurableSet_Icc
  have hNonneg : ∀ᵐ s ∂volume.restrict C.periodSet, 0 ≤ (C.H 0 s ^ k)⁻¹ := by
    filter_upwards [ae_restrict_mem hMeas] with s hs
    exact (inv_pos.mpr (pow_pos (h.height_pos s hs) k)).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hNonneg (moment_integrable h k)).mpr
  have hSupport : Function.support (fun s => (C.H 0 s ^ k)⁻¹) ∩ C.periodSet = C.periodSet := by
    ext s
    constructor
    · exact fun hs => hs.2
    · intro hs
      exact ⟨(inv_pos.mpr (pow_pos (h.height_pos s hs) k)).ne', hs⟩
  rw [hSupport, Chart.periodSet, Real.volume_Icc, add_sub_cancel_left]
  exact ENNReal.ofReal_pos.mpr h.period_pos

theorem uncorrectedTension_pos {C : Chart} (h : InitialPhysicalPeriod C) :
    0 < uncorrectedTension C :=
  div_pos (moment_pos h 3) (mul_pos h.mass_pos (moment_pos h 4))

/-- A relative closure-error bound controls the physical period quotient. -/
theorem abs_physicalTension_sub_uncorrected_le {C : Chart} {β : ℝ}
    (h : InitialPhysicalPeriod C)
    (hError : ∀ s ∈ C.periodSet, |C.E 0 s| ≤ β * C.H 0 s) :
    |C.T 0 / C.m 0 - uncorrectedTension C| ≤ β * uncorrectedTension C := by
  let F (k : ℕ) (s : ℝ) := (C.H 0 s ^ k)⁻¹
  let G (s : ℝ) := C.E 0 s * F 4 s
  let I (k : ℕ) := ∫ s in C.periodSet, F k s
  let J := ∫ s in C.periodSet, G s
  have hI3 : IntegrableOn (F 3) C.periodSet := moment_integrable h 3
  have hI4 : IntegrableOn (F 4) C.periodSet := moment_integrable h 4
  have hDen : 0 < I 4 := moment_pos h 4
  have hMeas : MeasurableSet C.periodSet := measurableSet_Icc
  have hReduce (s : ℝ) (hs : s ∈ C.periodSet) : C.H 0 s * F 4 s = F 3 s := by
    change C.H 0 s * (C.H 0 s ^ (3 + 1 : ℕ))⁻¹ = (C.H 0 s ^ (3 : ℕ))⁻¹
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (h.height_pos s hs).ne', one_mul]
  have hDom (s : ℝ) (hs : s ∈ C.periodSet) : |G s| ≤ β * F 3 s := by
    have hPos : 0 ≤ F 4 s := (inv_pos.mpr (pow_pos (h.height_pos s hs) 4)).le
    change |C.E 0 s * F 4 s| ≤ β * F 3 s
    rw [abs_mul, abs_of_nonneg hPos, ← hReduce s hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hError s hs) hPos
  have hGMeas : AEMeasurable G (volume.restrict C.periodSet) :=
    h.error_measurable.mul hI4.aemeasurable
  have hG : IntegrableOn G C.periodSet := by
    refine (hI3.const_mul β).mono' hGMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hMeas] with s hs
    rw [Real.norm_eq_abs]
    exact hDom s hs
  have hJ : |J| ≤ β * I 3 := by
    calc
      _ ≤ ∫ s in C.periodSet, |G s| := by
        simpa only [J, Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict C.periodSet) G)
      _ ≤ ∫ s in C.periodSet, β * F 3 s :=
        setIntegral_mono_on hG.abs (hI3.const_mul β) hMeas hDom
      _ = _ := integral_const_mul β (F 3)
  have hT : C.T 0 = (I 3 + J) / I 4 := by
    have hNum : (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * F 4 s) = I 3 + J := by
      calc
        _ = ∫ s in C.periodSet, F 3 s + G s := by
          apply setIntegral_congr_fun hMeas
          intro s hs
          simp only [G, add_mul, hReduce s hs]
        _ = _ := integral_add hI3 hG
    exact h.period_identity.trans (congrArg (· / I 4) hNum)
  have hDiff : C.T 0 / C.m 0 - uncorrectedTension C = J / (C.m 0 * I 4) := by
    rw [hT]
    change (I 3 + J) / I 4 / C.m 0 - I 3 / (C.m 0 * I 4) = _
    field_simp [hDen.ne', h.mass_pos.ne']
    ring
  rw [hDiff, abs_div, abs_of_pos (mul_pos h.mass_pos hDen)]
  exact (div_le_div_of_nonneg_right hJ (mul_pos h.mass_pos hDen).le).trans_eq
    (mul_div_assoc β (I 3) (C.m 0 * I 4))

/-- The selected exponent and selected tension use the exact reciprocal
parameterizations from Proposition 3.1. -/
theorem qOfDelta_deltaZero_eq_selectedTension :
    Similarity.qOfDelta deltaZero = selectedTension := by
  have hq : selectedTension - 1 ≠ 0 := (sub_pos.mpr one_lt_selectedTension).ne'
  have hδ : deltaZero - 1 ≠ 0 := by linarith [S03.Prop01.two_lt_deltaZero]
  have hDelta : deltaZero - 1 = 1 / (2 * (selectedTension - 1)) := by
    simp only [S03.Prop01.deltaZero, S03.Prop01Tail.delta, add_sub_cancel_left]
  calc
    Similarity.qOfDelta deltaZero = 1 + 1 / (2 * (deltaZero - 1)) := by
      unfold Similarity.qOfDelta
      field_simp [hδ]
      ring
    _ = selectedTension := by
      rw [hDelta]
      field_simp [hq]
      ring

private theorem selectedTension_interval : (5 / 4 : ℝ) < selectedTension ∧ selectedTension < 3 / 2 := by
  have hLow : 1.42557838419 < selectedTension := S03.Prop01.result.choose_spec.choose_spec.2.2.1
  have hHigh : selectedTension < 1.42557838420 := S03.Prop01.result.choose_spec.choose_spec.2.2.2.1
  exact ⟨by linarith only [hLow], by linarith only [hHigh]⟩

/-- The same relative error bound controls the centre-normalized scalar
modulation when the centre has the initial minimum height. -/
theorem abs_centeredTension_le {C : Chart} {β : ℝ}
    (h : InitialPhysicalPeriod C)
    (hError : ∀ s ∈ C.periodSet, |C.E 0 s| ≤ β * C.H 0 s)
    (hCentre : C.centre 0 ∈ C.periodSet) (hCentreHeight : C.H 0 (C.centre 0) = C.m 0) :
    |C.tension 0| ≤ |uncorrectedTension C - selectedTension| + β * (uncorrectedTension C + 1) := by
  have hRaw := abs_physicalTension_sub_uncorrected_le h hError
  have hC : |C.E 0 (C.centre 0) / C.m 0| ≤ β := by
    rw [abs_div, abs_of_pos h.mass_pos]
    exact (div_le_iff₀ h.mass_pos).mpr
      (by simpa only [hCentreHeight] using hError (C.centre 0) hCentre)
  have hSplit : C.tension 0 =
      (C.T 0 / C.m 0 - uncorrectedTension C) +
        (uncorrectedTension C - selectedTension) + -(C.E 0 (C.centre 0) / C.m 0) := by
    change (C.T 0 - C.E 0 (C.centre 0)) / C.m 0 - Similarity.qOfDelta deltaZero = _
    rw [qOfDelta_deltaZero_eq_selectedTension, sub_div]
    ring
  calc
    _ ≤ |(C.T 0 / C.m 0 - uncorrectedTension C) + (uncorrectedTension C - selectedTension)| +
        |C.E 0 (C.centre 0) / C.m 0| := by
      rw [hSplit, ← abs_neg (C.E 0 (C.centre 0) / C.m 0)]
      exact abs_add_le _ _
    _ ≤ |C.T 0 / C.m 0 - uncorrectedTension C| + |uncorrectedTension C - selectedTension| + β :=
      add_le_add (abs_add_le _ _) hC
    _ ≤ _ := by linarith only [hRaw]

/-- An uncorrected moment ratio within (eta/4) of the selected tension,
and relative closure error at most (eta/12), give both the strict raw
tension interval and the initial scalar modulation margin. -/
theorem strict_initial_physical_tension {C : Chart} {η β : ℝ}
    (h : InitialPhysicalPeriod C) (hηU : η ≤ 1 / 4)
    (hβ : 0 ≤ β) (hβU : β ≤ η / 12)
    (hError : ∀ s ∈ C.periodSet, |C.E 0 s| ≤ β * C.H 0 s)
    (hCentre : C.centre 0 ∈ C.periodSet) (hCentreHeight : C.H 0 (C.centre 0) = C.m 0)
    (hClose : |uncorrectedTension C - selectedTension| < η / 4) :
    1 < C.T 0 / C.m 0 ∧ C.T 0 / C.m 0 < 2 ∧ |C.tension 0| < η / 2 := by
  obtain ⟨hLow, hHigh⟩ := selectedTension_interval
  obtain ⟨hNearLow, hNearHigh⟩ := abs_lt.mp hClose
  have hL : 19 / 16 < uncorrectedTension C := by linarith only [hηU, hLow, hNearLow]
  have hU : uncorrectedTension C < 25 / 16 := by linarith only [hηU, hHigh, hNearHigh]
  have hRaw : |C.T 0 / C.m 0 - uncorrectedTension C| ≤ η / 6 :=
    (abs_physicalTension_sub_uncorrected_le h hError).trans
      (calc
        _ ≤ β * 2 := mul_le_mul_of_nonneg_left (by linarith only [hU]) hβ
        _ ≤ _ := by linarith only [hβU])
  have hCorrection : β * (uncorrectedTension C + 1) ≤ η / 4 := by
    calc
      _ ≤ β * 3 := mul_le_mul_of_nonneg_left (by linarith only [hU]) hβ
      _ ≤ _ := by linarith only [hβU]
  obtain ⟨hRawLow, hRawHigh⟩ := abs_le.mp hRaw
  refine ⟨by linarith only [hηU, hL, hRawLow], by linarith only [hηU, hU, hRawHigh], ?_⟩
  exact (abs_centeredTension_le h hError hCentre hCentreHeight).trans_lt
    (by linarith only [hClose, hCorrection])

/-- The strict tension margins persist for a quadratic relative error once
the initial slenderness is sufficiently small. -/
theorem exists_strict_initial_physical_tension_of_quadratic_error {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hηU : η ≤ 1 / 4) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ → ∀ {C : Chart},
      InitialPhysicalPeriod C →
      (∀ s ∈ C.periodSet, |C.E 0 s / C.H 0 s| ≤ M * ε ^ (2 : ℕ)) →
      C.centre 0 ∈ C.periodSet → C.H 0 (C.centre 0) = C.m 0 →
      |uncorrectedTension C - selectedTension| < η / 4 →
      1 < C.T 0 / C.m 0 ∧ C.T 0 / C.m 0 < 2 ∧ |C.tension 0| < η / 2 := by
  have hDen : 0 < 12 * (M + 1) := by positivity
  refine ⟨min 1 (η / (12 * (M + 1))), lt_min zero_lt_one (div_pos hη hDen), ?_⟩
  intro ε hε hε₀ C h hError hCentre hCentreHeight hClose
  have hOne : ε ≤ 1 := hε₀.le.trans (min_le_left _ _)
  have hSq : ε ^ (2 : ℕ) ≤ ε := by
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hOne)]
  have hSmall : ε * (12 * (M + 1)) ≤ η :=
    (le_div_iff₀ hDen).mp (hε₀.le.trans (min_le_right _ _))
  have hBeta : M * ε ^ (2 : ℕ) ≤ η / 12 := by
    calc
      _ ≤ M * ε := mul_le_mul_of_nonneg_left hSq hM
      _ ≤ (M + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = (ε * (12 * (M + 1))) / 12 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hSmall (by norm_num)
  have hError' (s : ℝ) (hs : s ∈ C.periodSet) :
      |C.E 0 s| ≤ (M * ε ^ (2 : ℕ)) * C.H 0 s := by
    have hh := h.height_pos s hs
    have hrel := hError s hs
    rw [abs_div, abs_of_pos hh] at hrel
    exact (div_le_iff₀ hh).mp hrel
  exact strict_initial_physical_tension h hηU (by positivity) hBeta hError'
    hCentre hCentreHeight hClose

end DropFormation.Manuscript.AppF.Prop01PhysicalTension
