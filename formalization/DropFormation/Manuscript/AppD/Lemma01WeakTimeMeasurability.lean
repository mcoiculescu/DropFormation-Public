import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measurability of the weighted Lebesgue slices in Lemma D.1

Joint measurability yields a measurable L¹-valued trajectory. Countably many
distance tests express the Borel structure of the continuous test pairing.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

private theorem measurable_of_edist_measurable {T X : Type*} [MeasurableSpace T]
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {F : T → X} (hF : ∀ p : X, Measurable (fun t => edist (F t) p)) :
    Measurable F := by
  refine measurable_of_isOpen fun U hU => ?_
  let I : Set (X × ℝ≥0∞) := {b | Metric.eball b.1 b.2 ⊆ U}
  let V : X × ℝ≥0∞ → Set X := fun b => Metric.eball b.1 b.2
  have hcover : (⋃ b ∈ I, V b) = U := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun _ hb => hb
    · intro x hx
      obtain ⟨r, hr, hsub⟩ := EMetric.isOpen_iff.mp hU x hx
      exact mem_iUnion₂.mpr ⟨(x, r), hsub, Metric.mem_eball_self hr⟩
  obtain ⟨B, _, hB, hBcover⟩ :=
    TopologicalSpace.isOpen_biUnion_countable I V (fun _ _ => Metric.isOpen_eball)
  rw [← hcover, ← hBcover]
  simp_rw [preimage_iUnion]
  refine MeasurableSet.biUnion hB fun b _ => ?_
  exact measurableSet_lt (hF b.1) measurable_const

theorem stronglyMeasurable_l1Slices {T : Type*} [MeasurableSpace T]
    {g : T × ℝ → ℂ} (hg : StronglyMeasurable g)
    (hs : ∀ t : T, MemLp (fun x : ℝ => g (t, x)) 1 (volume : Measure ℝ)) :
    StronglyMeasurable (fun t : T => (hs t).toLp (fun x : ℝ => g (t, x))) := by
  let : MeasurableSpace (Lp ℂ 1 (volume : Measure ℝ)) := borel _
  let : BorelSpace (Lp ℂ 1 (volume : Measure ℝ)) := ⟨rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology ℂ := Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  refine Measurable.stronglyMeasurable <| measurable_of_edist_measurable fun p => ?_
  have hp : Measurable (fun z : T × ℝ => p z.2) :=
    (Lp.stronglyMeasurable p).measurable.comp measurable_snd
  have hprod : Measurable (fun z : T × ℝ => ‖g z - p z.2‖ₑ) :=
    (hg.measurable.sub hp).enorm
  have hdist (t : T) :
      edist ((hs t).toLp (fun x : ℝ => g (t, x))) p =
        ∫⁻ x : ℝ, ‖g (t, x) - p x‖ₑ := by
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_congr_ae
    filter_upwards [(hs t).coeFn_toLp] with x hx
    simp only [Pi.sub_apply, hx]
  simp_rw [hdist]
  exact hprod.lintegral_prod_right'

/-- A spatial slice is represented by zero when its integral of the norm is infinite. -/
noncomputable def l1ClassOrZero (f : ℝ → ℂ) : Lp ℂ 1 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp f 1 volume then h.toLp f else 0

theorem l1ClassOrZero_of_memLp {f : ℝ → ℂ} (hf : MemLp f 1 volume) :
    l1ClassOrZero f = hf.toLp f := by
  rw [l1ClassOrZero, dite_eq_left hf]

theorem l1ClassOrZero_congr {f h : ℝ → ℂ} (hfh : f =ᵐ[volume] h) :
    l1ClassOrZero f = l1ClassOrZero h := by
  classical
  by_cases hf : MemLp f 1 volume
  · have hh := (memLp_congr_ae hfh).mp hf
    rw [l1ClassOrZero, l1ClassOrZero, dite_eq_left hf, dite_eq_left hh]
    exact hf.toLp_congr hh hfh
  · have hh : ¬ MemLp h 1 volume := fun hp => hf ((memLp_congr_ae hfh).mpr hp)
    rw [l1ClassOrZero, l1ClassOrZero, dite_eq_right hf, dite_eq_right hh]

theorem stronglyMeasurable_l1SlicesOrZero {T : Type*} [MeasurableSpace T]
    {g : T × ℝ → ℂ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun t : T => l1ClassOrZero (fun x : ℝ => g (t, x))) := by
  classical
  let : MeasurableSpace (Lp ℂ 1 (volume : Measure ℝ)) := borel _
  let : BorelSpace (Lp ℂ 1 (volume : Measure ℝ)) := ⟨rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology ℂ := Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  refine Measurable.stronglyMeasurable <| measurable_of_edist_measurable fun p => ?_
  have hp : Measurable (fun z : T × ℝ => p z.2) :=
    (Lp.stronglyMeasurable p).measurable.comp measurable_snd
  have hprod : Measurable (fun z : T × ℝ => ‖g z - p z.2‖ₑ) :=
    (hg.measurable.sub hp).enorm
  have hnorm : Measurable (fun t : T => ∫⁻ x : ℝ, ‖g (t, x)‖ₑ) :=
    hg.measurable.enorm.lintegral_prod_right'
  have hmem (t : T) :
      MemLp (fun x : ℝ => g (t, x)) 1 volume ↔ (∫⁻ x : ℝ, ‖g (t, x)‖ₑ) < ∞ := by
    have ht : StronglyMeasurable (fun x : ℝ => g (t, x)) :=
      hg.comp_measurable measurable_prodMk_left
    simp only [MemLp, ht.aestronglyMeasurable, true_and, eLpNorm_one_eq_lintegral_enorm]
  have hS : MeasurableSet {t : T | MemLp (fun x : ℝ => g (t, x)) 1 volume} := by
    simp_rw [hmem]
    exact measurableSet_lt hnorm measurable_const
  have hdist (t : T) :
      edist (l1ClassOrZero (fun x : ℝ => g (t, x))) p =
        if MemLp (fun x : ℝ => g (t, x)) 1 volume
          then ∫⁻ x : ℝ, ‖g (t, x) - p x‖ₑ else edist 0 p := by
    by_cases ht : MemLp (fun x : ℝ => g (t, x)) 1 volume
    · rw [ite_eq_left ht, l1ClassOrZero_of_memLp ht, Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
      apply lintegral_congr_ae
      filter_upwards [ht.coeFn_toLp] with x hx
      simp only [Pi.sub_apply, hx]
    · simp [l1ClassOrZero, ht]
  simp_rw [hdist]
  exact Measurable.ite hS (hprod.lintegral_prod_right') measurable_const

theorem aestronglyMeasurable_l1SlicesOrZero {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {g : T × ℝ → ℂ} (hg : AEStronglyMeasurable g (μ.prod volume)) :
    AEStronglyMeasurable (fun t : T => l1ClassOrZero (fun x : ℝ => g (t, x))) μ := by
  refine (stronglyMeasurable_l1SlicesOrZero hg.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  exact (Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk).mono (fun _ ht => l1ClassOrZero_congr ht.symm)

end DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

