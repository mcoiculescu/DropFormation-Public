import DropFormation.Definitions.MainStatement

/-!
# Loss of positive continuation at pinch-off

The minimum is continuous in the little Hölder norm. A finite-time zero limit
of that minimum rules out a positive extension in each time regularity class.
-/

namespace DropFormation

open Filter Set
open scoped Topology

private theorem continuous_holderProfile {L : ℝ} {k : ℕ} {α : ℝ}
    (f : HolderProfile L k α) : Continuous (fun z => f z) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr f.property.1.continuous

private theorem minimumRadius_pos {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Continuous f) (hpos : ∀ z, 0 < f z) : 0 < minimumRadius f := by
  obtain ⟨z, hz⟩ := (isLeast_minimumRadius hf).1
  rw [← hz]
  exact hpos z

theorem lipschitzWith_holderProfile_minimumRadius {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ} :
    LipschitzWith 1 (fun f : HolderProfile L k α => minimumRadius (fun z => f z)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hmin (u v : HolderProfile L k α) :
      minimumRadius (fun z => u z) - minimumRadius (fun z => v z) ≤ dist u v := by
    obtain ⟨z, hz⟩ := (isLeast_minimumRadius (continuous_holderProfile v)).1
    change v z = minimumRadius (fun w => v w) at hz
    have hPoint := (isLeast_minimumRadius (continuous_holderProfile u)).2 (mem_range_self z)
    have hDist := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_holderProfile_eval z)) u v
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hDist
    calc
      _ = minimumRadius (fun w => u w) - v z :=
        congrArg (fun q => minimumRadius (fun w => u w) - q) hz.symm
      _ ≤ u z - v z := sub_le_sub_right hPoint _
      _ ≤ |u z - v z| := le_abs_self _
      _ ≤ _ := hDist
  exact abs_sub_le_iff.mpr ⟨hmin f g, by simpa only [dist_comm] using hmin g f⟩

theorem HasPinchRate.tendsto_minimumRadius_zero {L : ℝ} {h : ℝ → AddCircle L → ℝ}
    {δ γ η T : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hδ : 1 < δ)
    (hRate : HasPinchRate h δ γ η T) :
    Tendsto (fun t => minimumRadius (h t)) (𝓝[<] T) (𝓝 0) := by
  let c := Similarity.chiMin δ * (γ / η)
  have hc : 0 < c := mul_pos (div_pos one_pos (mul_pos (by norm_num) (sub_pos.mpr hδ)))
    (div_pos hγ hη)
  have hDenom : Tendsto (fun t => c * (T - t)) (𝓝[<] T) (𝓝 0) := by
    have hCont : Continuous (fun t : ℝ => c * (T - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hLim := (hCont.continuousAt (x := T)).continuousWithinAt (s := Iio T)
    change Tendsto (fun t : ℝ => c * (T - t)) (𝓝[<] T) (𝓝 (c * (T - T))) at hLim
    simpa only [sub_self, mul_zero] using hLim
  have hProduct := hRate.mul hDenom
  rw [mul_zero] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (mul_ne_zero hc.ne' (sub_pos.mpr (show t < T from ht)).ne')

theorem noPositiveStokesExtension_of_pinchRate {L : ℝ} [Fact (0 < L)]
    {η γ α δ T : ℝ} {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hδ : 1 < δ) (hT : 0 < T)
    (hRate : HasPinchRate h δ γ η T) :
    ¬ ∃ T' > T, ∃ g, IsPositiveStokesEvolution η γ α T' h₀ g ∧ EqOn g h (Ico 0 T) := by
  rintro ⟨T', hT', g, hg, heq⟩
  have hTmem : T ∈ Ico 0 T' := ⟨hT.le, hT'⟩
  obtain ⟨_, hpos, hreg, _⟩ := hg
  obtain ⟨v₃, _, _, hv₃, _, _, hvals, _⟩ := hreg
  have hmin : ContinuousOn (fun t => minimumRadius (g t)) (Ico 0 T') := by
    have hComp := lipschitzWith_holderProfile_minimumRadius.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn hv₃)
    exact hComp.congr (fun t ht => congrArg minimumRadius (hvals t ht).1.symm)
  have hTnear : Ico 0 T' ∈ 𝓝 T := mem_of_superset (Ioo_mem_nhds hT hT') Ioo_subset_Ico_self
  have hNear : Ico 0 T' ∈ 𝓝[<] T := nhdsWithin_le_nhds hTnear
  have hLim : Tendsto (fun t => minimumRadius (g t)) (𝓝[<] T) (𝓝 (minimumRadius (g T))) :=
    (hmin T hTmem).mono_left (nhdsWithin_le_of_mem hNear)
  have hEqNear : (fun t => minimumRadius (g t)) =ᶠ[𝓝[<] T] fun t => minimumRadius (h t) := by
    have hPositive : ∀ᶠ t in 𝓝[<] T, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds hT)
    have hBefore : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
    filter_upwards [hBefore, hPositive] with t hleft hzero
    exact congrArg minimumRadius (heq ⟨hzero.le, hleft⟩)
  have hZero := hRate.tendsto_minimumRadius_zero hγ hη hδ
  have hEquality := tendsto_nhds_unique (hLim.congr' hEqNear) hZero
  have hgT : Continuous (g T) := by
    rw [← (hvals T hTmem).1]
    exact continuous_holderProfile (v₃ T).val
  exact (minimumRadius_pos hgT (hpos T hTmem)).ne' hEquality

end DropFormation
