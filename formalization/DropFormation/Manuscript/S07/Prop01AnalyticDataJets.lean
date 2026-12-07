import DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
import DropFormation.Manuscript.S07.Prop01TranslatedDataJets

/-!
# Higher spatial jets from analytic dependence on the initial datum

Translation of an order-(3+j) datum is a (C^j) curve in the
order-three little Hölder space. If the analytic solution map takes that
curve to the translated evolution, its parameter derivative identifies
the higher spatial jets on the full closed time interval.
-/

namespace DropFormation.Manuscript.S07.Prop01AnalyticDataJets

open Filter Set
open scoped ContDiff Topology
open Prop01AxialTranslation Prop01AxialTranslationOrbit Prop01TranslatedDataJets

/-- Analytic dependence on translated data supplies spatial regularity and
joint continuity of all spatial jets through order (j+k). The output
path can be either the graph or a supplier of its time derivative. -/
theorem spatial_jets_of_analytic_data_translation {L α T : ℝ} {j k : ℕ}
    (hL : 0 < L) (hα : α ∈ Ioo (0 : ℝ) 1) (f : LittleHolder L (3 + j) α)
    {S : LittleHolder L 3 α → C(Icc (0 : ℝ) T, LittleHolder L k α)}
    {h : ℝ → AddCircle L → ℝ}
    (hS : AnalyticAt ℝ S (lowerAxialOrders hL hα.1.le hα.2.le 3 j f))
    (hTranslate : ∀ (t : Icc (0 : ℝ) T) (z : ℝ),
      (fun s ↦ liftCircle L (S (translateLittleHolder s
        (lowerAxialOrders hL hα.1.le hα.2.le 3 j f)) t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (h t) (z + s))) :
    (∀ t : Icc (0 : ℝ) T, ContDiff ℝ ((j + k : ℕ) : ℕ∞ω) (liftCircle L (h t))) ∧
      ∀ n ≤ j + k,
        Continuous (fun tz : Icc (0 : ℝ) T × ℝ ↦
          iteratedDeriv n (liftCircle L (h tz.1)) tz.2) := by
  let f₀ := lowerAxialOrders hL hα.1.le hα.2.le 3 j f
  let A (s : ℝ) := translateLittleHolder s f₀
  have hA : ContDiff ℝ j A := contDiff_translateLittleHolder hL hα.1.le hα.2.le j f
  have hZero : A 0 = f₀ := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change translateLittleHolder 0 f₀ z = f₀ z
    simp only [translateLittleHolder_apply, AddCircle.coe_zero, add_zero]
  have hSA : AnalyticAt ℝ S (A 0) := by
    rw [hZero]
    exact hS
  have hF : ContDiffAt ℝ (j : ℕ∞ω) (S ∘ A) 0 :=
    hSA.contDiffAt.comp 0 hA.contDiffAt
  refine ⟨contDiff_lift_add_order_of_translatedData hF hTranslate, ?_⟩
  intro n hn
  by_cases hnj : n ≤ j
  · have hnF : ContDiffAt ℝ (n : ℕ∞ω) (S ∘ A) 0 :=
      hF.of_le (by exact_mod_cast hnj)
    simpa only [Nat.add_zero] using
      continuous_axial_jets_of_translatedData (i := 0) hnF hTranslate (Nat.zero_le k)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge hnj))
    exact continuous_axial_jets_of_translatedData hF hTranslate (by omega)

end DropFormation.Manuscript.S07.Prop01AnalyticDataJets
