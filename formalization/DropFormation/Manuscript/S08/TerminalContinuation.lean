import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.S07.Prop01ContinuationRestart
import DropFormation.Manuscript.S08.PrecompactHolder

/-!
# Continuation excludes a uniformly positive terminal minimum
-/

namespace DropFormation.Manuscript.S08.TerminalContinuation

open Filter Set
open scoped ContDiff Topology
open S07.Prop01ContinuationMaximal S07.Prop01ContinuationRestart
open AppF.Lemma03 (jet)

/-- With a positive lower radius, the graded whole-period inequalities
bound the ordinary derivatives through order four. -/
theorem ordinary_jet_bounds {h : ℝ → ℝ} {c U B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hHeight : ∀ z, c ≤ h z ∧ h z ≤ U)
    (hJets : ∀ z j, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ B) :
    ∀ j ≤ 4, ∀ z, |iteratedDeriv j h z| ≤
      max U (∑ i ∈ Finset.range 5, B / c^(i - 1)) := by
  intro j hj z
  rcases Nat.eq_zero_or_pos j with rfl | hjPos
  · rw [iteratedDeriv_zero, abs_of_pos (hc.trans_le (hHeight z).1)]
    exact (hHeight z).2.trans (le_max_left _ _)
  · have hz : 0 < h z := hc.trans_le (hHeight z).1
    have hBound := hJets z j hjPos hj
    rw [jet, abs_mul, abs_of_pos (pow_pos hz _), mul_comm] at hBound
    calc
      |iteratedDeriv j h z| ≤ B / h z ^ (j - 1) := (le_div_iff₀ (pow_pos hz _)).mpr hBound
      _ ≤ B / c ^ (j - 1) := div_le_div_of_nonneg_left hB (pow_pos hc _)
        (pow_le_pow_left₀ hc.le (hHeight z).1 _)
      _ ≤ ∑ i ∈ Finset.range 5, B / c^(i - 1) :=
        Finset.single_le_sum (f := fun i : ℕ => B / c^(i - 1))
          (fun i _ => div_nonneg hB (pow_nonneg hc.le _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ _ := le_max_right _ _

/-- Apply the compact positive-data continuation criterion to the late-time
graphs. The compactness step uses uniform ordinary derivatives through four. -/
theorem not_uniformly_positive_minimum {L η γ α T : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ} {m : ℝ → ℝ} (hT : 0 < T)
    (hα : α ∈ Ioo (0 : ℝ) 1)
    (hEvo : IsPositiveStokesEvolution η γ α T h₀ h)
    (hMax : IsUniqueMaximalStokesEvolution η γ α T h₀ h)
    (hSmooth : IsSmoothPositiveTime h T)
    (hMin : ∀ t ∈ Ioo 0 T, ∀ z, m t ≤ h t z)
    (hBound : ∃ U, ∀ t ∈ Ioo 0 T, ∀ z, h t z ≤ U)
    (hGraded : ∃ B ≥ 0, ∀ t ∈ Ioo 0 T, ∀ z j, 1 ≤ j → j ≤ 4 →
      |jet (liftCircle L (h t)) j z| ≤ B)
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (hLocal : ∀ f : LittleHolder L 3 α, (∀ z, 0 < f z) →
      ∃ (U : Set (LittleHolder L 3 α)) (S : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < S ∧
        ∀ g ∈ U, (∀ z, 0 < g z) →
          ∃ w, IsPositiveStokesEvolution η γ α S (fun z ↦ g z) w) :
    ¬ ∃ c > 0, ∀ t ∈ Ico 0 T, c ≤ m t := by
  rintro ⟨c, hc, hLower⟩
  obtain ⟨U, hU⟩ := hBound
  obtain ⟨B, hB, hJet⟩ := hGraded
  obtain ⟨v₃, _, _, _, _, _, hValues, _⟩ := hEvo.2.2.1
  let K := v₃ '' Ioo (0 : ℝ) T
  have hGraph (t : ℝ) (ht : t ∈ Ioo 0 T) : (v₃ t : AddCircle L → ℝ) = h t :=
    (hValues t ⟨ht.1.le, ht.2⟩).1
  have hSpace (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (v₃ t)) := by
    rw [hGraph t ht]
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hDom : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, z) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩
    exact (hSmooth.contDiffAt hDom).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hFloor (f : LittleHolder L 3 α) (hf : f ∈ K) (z : AddCircle L) : c ≤ f z := by
    obtain ⟨t, ht, rfl⟩ := hf
    rw [show v₃ t z = h t z from congrFun (hGraph t ht) z]
    exact (hLower t ⟨ht.1.le, ht.2⟩).trans (hMin t ht z)
  have hOrd (t : ℝ) (ht : t ∈ Ioo 0 T) (j : ℕ) (hj : j ≤ 4) (z : ℝ) :
      |circleJet L j (v₃ t) z| ≤ max U (∑ i ∈ Finset.range 5, B / c^(i - 1)) := by
    unfold circleJet
    rw [hGraph t ht]
    exact ordinary_jet_bounds hc hB (fun x =>
      ⟨(hLower t ⟨ht.1.le, ht.2⟩).trans (hMin t ht x), hU t ht x⟩) (hJet t ht) j hj z
  have hK : IsCompact (closure K) := by
    apply PrecompactHolder.isCompact_closure_of_uniform_circleJet_bounds hα.1 hα.2
    · rintro _ ⟨t, ht, rfl⟩
      exact (hSpace t ht).of_le (by simp)
    · refine ⟨max U (∑ i ∈ Finset.range 5, B / c^(i - 1)), ?_⟩
      intro f hf
      obtain ⟨t, ht, rfl⟩ := hf
      exact hOrd t ht
  have hLate : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (0 : ℝ) T := Ioo_mem_nhdsLT hT
  have hTail : ∀ᶠ t in 𝓝[<] T, ∃ f ∈ K, (fun z ↦ f z) = h t :=
    hLate.mono fun t ht => ⟨v₃ t, mem_image_of_mem _ ht, hGraph t ht⟩
  exact hMax.2 (exists_extension_of_precompact_positive_tail hUnique hT hEvo hK hc
    hFloor hLocal hTail)

end DropFormation.Manuscript.S08.TerminalContinuation
