import DropFormation.Manuscript.AppC.Lemma05DilationMeasurability

/-!
# Radius and strain on the time window of Lemma C.5

The radius and strain are measurable on the window. Their extensions to the
real line allow the time integrals and the dilation to use their usual domains.
-/

namespace DropFormation.Manuscript.AppC.Lemma05WindowData

open Filter MeasureTheory Set

noncomputable section

/-- The measurable inputs on the time window ending at zero. -/
structure WindowData (a K : ℝ) where
  radius : Icc a 0 → ℝ
  strain : Icc a 0 → ℝ
  radius_measurable : Measurable radius
  strain_measurable : Measurable strain
  radius_mem : ∀ t, radius t ∈ Icc (1 / 2 : ℝ) 2
  strain_bound : ∀ t, |strain t| ≤ K

namespace WindowData

variable {a K : ℝ}

/-- The radius is extended by one outside the time window. -/
def radiusOnLine (W : WindowData a K) : ℝ → ℝ :=
  Function.extend (Subtype.val : Icc a 0 → ℝ) W.radius (fun _ => 1)

/-- The strain is extended by zero outside the time window. -/
def strainOnLine (W : WindowData a K) : ℝ → ℝ :=
  Function.extend (Subtype.val : Icc a 0 → ℝ) W.strain (fun _ => 0)

/-- The dilation is the exponential of the oriented strain primitive. -/
def scale (W : WindowData a K) : ℝ → ℝ :=
  Lemma05Dilation.dilation W.strainOnLine

@[simp] theorem radiusOnLine_apply (W : WindowData a K) {t : ℝ} (ht : t ∈ Icc a 0) :
    W.radiusOnLine t = W.radius ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply W.radius (fun _ => 1) ⟨t, ht⟩

@[simp] theorem strainOnLine_apply (W : WindowData a K) {t : ℝ} (ht : t ∈ Icc a 0) :
    W.strainOnLine t = W.strain ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply W.strain (fun _ => 0) ⟨t, ht⟩

theorem radiusOnLine_of_notMem (W : WindowData a K) {t : ℝ} (ht : t ∉ Icc a 0) :
    W.radiusOnLine t = 1 := by
  unfold radiusOnLine
  apply Function.extend_apply'
  rintro ⟨s, hs⟩
  exact ht (hs ▸ s.property)

theorem strainOnLine_of_notMem (W : WindowData a K) {t : ℝ} (ht : t ∉ Icc a 0) :
    W.strainOnLine t = 0 := by
  unfold strainOnLine
  apply Function.extend_apply'
  rintro ⟨s, hs⟩
  exact ht (hs ▸ s.property)

theorem measurable_radiusOnLine (W : WindowData a K) : Measurable W.radiusOnLine :=
  (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc a 0))).measurable_extend
    W.radius_measurable measurable_const

theorem measurable_strainOnLine (W : WindowData a K) : Measurable W.strainOnLine :=
  (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc a 0))).measurable_extend
    W.strain_measurable measurable_const

theorem measurable_scale (W : WindowData a K) : Measurable W.scale :=
  Lemma05Dilation.measurable_dilation W.measurable_strainOnLine

theorem radiusOnLine_mem (W : WindowData a K) (t : ℝ) :
    W.radiusOnLine t ∈ Icc (1 / 2 : ℝ) 2 := by
  by_cases ht : t ∈ Icc a 0
  · rw [W.radiusOnLine_apply ht]
    exact W.radius_mem ⟨t, ht⟩
  · rw [W.radiusOnLine_of_notMem ht]
    exact ⟨by
      simpa only [div_one] using
        one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) (one_le_two : (1 : ℝ) ≤ 2),
      one_le_two⟩

theorem strainOnLine_abs_le (W : WindowData a K) (hK : 0 ≤ K) (t : ℝ) :
    |W.strainOnLine t| ≤ K := by
  by_cases ht : t ∈ Icc a 0
  · rw [W.strainOnLine_apply ht]
    exact W.strain_bound ⟨t, ht⟩
  · rw [W.strainOnLine_of_notMem ht, abs_zero]
    exact hK

@[simp] theorem scale_zero (W : WindowData a K) : W.scale 0 = 1 := by
  simp [scale]

theorem scale_pos (W : WindowData a K) (t : ℝ) : 0 < W.scale t :=
  Lemma05Dilation.dilation_pos W.strainOnLine t

theorem scale_mem (W : WindowData a K) (hK : 0 ≤ K) (ha : -1 ≤ a) (t : ℝ)
    (ht : t ∈ Icc a 0) : W.scale t ∈ Icc (Real.exp (-K)) (Real.exp K) :=
  Lemma05Dilation.dilation_bounds (fun r _ => W.strainOnLine_abs_le hK r)
    (Icc_subset_Icc ha le_rfl ht)

theorem windowParameters_mem (W : WindowData a K) (hK : 0 ≤ K) (ha : -1 ≤ a) (t : ℝ)
    (ht : t ∈ Icc a 0) :
    W.radiusOnLine t ∈ Icc (1 / 2 : ℝ) 2 ∧ |W.strainOnLine t| ≤ K ∧
      W.scale t ∈ Icc (Real.exp (-K)) (Real.exp K) :=
  ⟨W.radiusOnLine_mem t, W.strainOnLine_abs_le hK t, W.scale_mem hK ha t ht⟩

/-- The time derivative of the dilation on the prescribed window. -/
theorem ae_hasDerivAt_scale (W : WindowData a K) (hK : 0 ≤ K) (ha : -1 ≤ a) :
    ∀ᵐ t ∂(volume.restrict (Icc a 0)), HasDerivAt W.scale (W.strainOnLine t * W.scale t) t := by
  have he := Lemma05Dilation.intervalIntegrable_strain W.measurable_strainOnLine
    (fun t _ => W.strainOnLine_abs_le hK t)
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha le_rfl)
    (Lemma05Dilation.ae_hasDerivAt_dilation he)

end WindowData

end

end DropFormation.Manuscript.AppC.Lemma05WindowData
