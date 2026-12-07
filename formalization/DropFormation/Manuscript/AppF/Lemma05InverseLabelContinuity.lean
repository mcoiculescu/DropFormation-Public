import DropFormation.Manuscript.S02.Prop01
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Joint continuity of the inverse volume label in Lemma F.5

Two fixed labels bracket the moving label. Continuity of their inverse-label
values in time gives a common bound for all nearby labels and times.
-/

namespace DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity

open Filter Set
open scoped Topology
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction)

/-- Separately continuous real functions with monotone label slices are
jointly continuous. The time parameter may carry any topology. -/
theorem continuous_of_monotone_label {T : Type*} [TopologicalSpace T] {F : T → ℝ → ℝ}
    (hMono : ∀ t, Monotone (F t)) (hLabel : ∀ t, Continuous (F t))
    (hTime : ∀ s, Continuous (fun t => F t s)) :
    Continuous (fun q : T × ℝ => F q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  apply continuousAt_def.mpr
  intro V hV
  obtain ⟨lower, upper, hTarget, hVSubset⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hPreimage : F q₀.1 ⁻¹' Ioo lower upper ∈ 𝓝 q₀.2 :=
    (hLabel q₀.1).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hTarget.1 hTarget.2)
  obtain ⟨a, b, hab, hLabelsSubset⟩ := mem_nhds_iff_exists_Ioo_subset.mp hPreimage
  obtain ⟨lo, hloA, hloCenter⟩ := exists_between hab.1
  obtain ⟨hi, hhiCenter, hhiB⟩ := exists_between hab.2
  have hLo : F q₀.1 lo ∈ Ioo lower upper :=
    hLabelsSubset (show lo ∈ Ioo a b from ⟨hloA, hloCenter.trans hab.2⟩)
  have hHi : F q₀.1 hi ∈ Ioo lower upper :=
    hLabelsSubset (show hi ∈ Ioo a b from ⟨hab.1.trans hhiCenter, hhiB⟩)
  have hLoAt : ContinuousAt (fun q : T × ℝ => F q.1 lo) q₀ :=
    (hTime lo).continuousAt.comp' continuous_fst.continuousAt
  have hHiAt : ContinuousAt (fun q : T × ℝ => F q.1 hi) q₀ :=
    (hTime hi).continuousAt.comp' continuous_fst.continuousAt
  have hLoNear : ∀ᶠ q in 𝓝 q₀, lower < F q.1 lo :=
    hLoAt.eventually_mem (Ioi_mem_nhds hLo.1)
  have hHiNear : ∀ᶠ q in 𝓝 q₀, F q.1 hi < upper :=
    hHiAt.eventually_mem (Iio_mem_nhds hHi.2)
  have hLabelNear : ∀ᶠ q in 𝓝 q₀, q.2 ∈ Ioo lo hi :=
    continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds hloCenter hhiCenter)
  change ∀ᶠ q in 𝓝 q₀, F q.1 q.2 ∈ V
  filter_upwards [hLoNear, hHiNear, hLabelNear] with q hLower hUpper hBetween
  exact hVSubset ⟨hLower.trans_le (hMono q.1 hBetween.1.le),
    (hMono q.1 hBetween.2.le).trans_lt hUpper⟩

/-- The positive reduction of Proposition 2.1 gives a jointly continuous
real inverse lift on its time subtype and on the entire label line. -/
theorem continuous_volumeLabel_inverse {L η γ : ℝ} {times : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ times t₀ h u p A Z)
    (hPos : ∀ t ∈ times, ∀ z, 0 < h t z) :
    Continuous (fun q : times × ℝ => Z q.2 q.1.1) := by
  let F (t : times) (s : ℝ) := Z s t.1
  change Continuous (fun q : times × ℝ => F q.1 q.2)
  refine continuous_of_monotone_label ?_ ?_ ?_
  · intro t
    apply StrictMono.monotone
    apply strictMono_of_deriv_pos
    intro s
    change 0 < deriv (fun x => Z x t.1) s
    rw [(hRed.inverseAxial s t.1 t.2).deriv]
    exact inv_pos.mpr (pow_pos (hPos t.1 t.2 (Z s t.1 : AddCircle L)) 2)
  · intro t
    exact (show Differentiable ℝ (F t) from
      fun s => (hRed.inverseAxial s t.1 t.2).differentiableAt).continuous
  · intro s
    have hCont : ContinuousOn (Z s) times :=
      fun t ht => (hRed.inverseTime s t ht).continuousWithinAt
    exact hCont.domRestrict

end DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity
