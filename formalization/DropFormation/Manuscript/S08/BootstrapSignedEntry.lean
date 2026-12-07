import DropFormation.Manuscript.S08.BootstrapSignedMaxGronwall
import DropFormation.Manuscript.S06.Prop01Tension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
An outer signed characteristic starts at time zero or at its last meeting
with the core boundary. The integration segment stays outside the core,
and its time budgets are bounded by the corresponding full-interval
budgets.
-/

namespace DropFormation.Manuscript.S08.BootstrapSignedEntry

open MeasureTheory Set
open S06.Prop01Tension (labelBracket)

/-- The terminal signed point admits the integration segment used in the
derivative hierarchy. The last core boundary time exists by compactness. -/
theorem exists_signed_entry {T c : ℝ} {Λ : ℝ → ℝ}
    (hT : 0 ≤ T) (hΛ : ContinuousOn Λ (Icc 0 T)) (hEnd : c ≤ |Λ T|) :
    ∃ a ∈ Icc (0 : ℝ) T, (a = 0 ∨ |Λ a| = c) ∧ ∀ t ∈ Icc a T, c ≤ |Λ t| := by
  let A := Icc (0 : ℝ) T ∩ (fun t => |Λ t|) ⁻¹' {c}
  have hA : IsCompact A :=
    isCompact_Icc.of_isClosed_subset
      (hΛ.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hCross (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hLt : |Λ t| < c) :
      ∃ u ∈ A, t < u := by
    have hSub : Icc t T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ht.1
    obtain ⟨u, hu, huLevel⟩ := intermediate_value_Icc ht.2 (hΛ.abs.mono hSub)
      (show c ∈ Icc |Λ t| |Λ T| from ⟨hLt.le, hEnd⟩)
    refine ⟨u, ⟨hSub hu, huLevel⟩, lt_of_le_of_ne hu.1 ?_⟩
    intro hEq
    exact hLt.ne (hEq.symm ▸ huLevel)
  by_cases hAEmpty : A = ∅
  · refine ⟨0, ⟨le_rfl, hT⟩, Or.inl rfl, fun t ht => le_of_not_gt ?_⟩
    intro hLt
    obtain ⟨u, hu, _⟩ := hCross t ht hLt
    rw [hAEmpty] at hu
    exact hu
  · obtain ⟨a, ha, hMax⟩ := hA.exists_isGreatest (Set.nonempty_iff_ne_empty.mpr hAEmpty)
    refine ⟨a, ha.1, Or.inr ha.2, fun t ht => le_of_not_gt ?_⟩
    intro hLt
    obtain ⟨u, hu, htu⟩ := hCross t ⟨ha.1.1.trans ht.1, ht.2⟩ hLt
    exact (not_lt_of_ge (hMax hu)) (ht.1.trans_lt htu)

/-- A restriction to a last-entry segment does not increase a
nonnegative time budget. -/
theorem integral_le_full_of_nonneg {a T : ℝ} {f : ℝ → ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hf : ContinuousOn f (Icc 0 T))
    (h₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ f t) :
    (∫ t in a..T, f t) ≤ ∫ t in (0 : ℝ)..T, f t := by
  apply intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun t ht => h₀ t (Ioc_subset_Icc_self ht))
  · exact hf.intervalIntegrable_of_Icc (ha.1.trans ha.2)

/-- At either signed core entry a bound on the ordinary derivatives
supplies the common weighted incoming bound, with factor two. -/
theorem weighted_core_entry_le {y c B J : ℝ} (hy : |y| = c) (hc : c ≤ 1 / 16)
    (hJ : |J| ≤ B) (k : Fin 4) : |labelBracket y ^ k.val * J| ≤ 2 * B := by
  have hc₀ : 0 ≤ c := hy ▸ abs_nonneg y
  have hBracket : labelBracket y = Real.sqrt (1 + c ^ 2) := by
    unfold labelBracket
    rw [← hy, sq_abs]
  have hWeight := (BootstrapSignedMaxGronwall.core_entry_weight_lt_two hc₀ hc k).le
  rw [hBracket, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
  exact mul_le_mul hWeight hJ (abs_nonneg J) (by norm_num)

/-- Both choices of incoming data give the same weighted target and the
same upper bounds on the accumulated scalar and forcing budgets. -/
theorem exists_signed_entry_data {T c N_init N_core : ℝ} {Λ p M₁ D : ℝ → ℝ}
    {J : Fin 4 → ℝ → ℝ}
    (hT : 0 ≤ T) (hc : c ≤ 1 / 16) (hΛ : ContinuousOn Λ (Icc 0 T))
    (hEnd : c ≤ |Λ T|) (hpC : ContinuousOn p (Icc 0 T))
    (hMC : ContinuousOn M₁ (Icc 0 T)) (hDC : ContinuousOn D (Icc 0 T))
    (hD₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ D t)
    (hp : (∫ t in (0 : ℝ)..T, |p t|) ≤ 3 / 20)
    (hResidual : (∫ t in (0 : ℝ)..T, |M₁ t| + D t) ≤ 1 / 20)
    (hInitialSlope : J 0 0 ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (hInitialJets : ∀ i : Fin 4, |labelBracket (Λ 0) ^ i.val * J i 0| ≤ N_init)
    (hCoreSlope : ∀ t ∈ Icc (0 : ℝ) T, |Λ t| = c → J 0 t ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (hCoreJets : ∀ t ∈ Icc (0 : ℝ) T, |Λ t| = c → ∀ i : Fin 4, |J i t| ≤ N_core) :
    ∃ a ∈ Icc (0 : ℝ) T, (a = 0 ∨ |Λ a| = c) ∧
      (∀ t ∈ Icc a T, c ≤ |Λ t|) ∧ J 0 a ∈ Icc (2 / 3 : ℝ) (3 / 2) ∧
      (∀ i : Fin 4, |labelBracket (Λ a) ^ i.val * J i a| ≤ max N_init (2 * N_core)) ∧
      (∫ t in a..T, |p t|) ≤ 3 / 20 ∧
      (∫ t in a..T, |M₁ t| + D t) ≤ 1 / 20 := by
  obtain ⟨a, ha, hEntry, hOutside⟩ := exists_signed_entry hT hΛ hEnd
  have hInC : J 0 a ∈ Icc (2 / 3 : ℝ) (3 / 2) :=
    hEntry.elim (fun h => h.symm ▸ hInitialSlope) (hCoreSlope a ha)
  have hInJets (i : Fin 4) : |labelBracket (Λ a) ^ i.val * J i a| ≤ max N_init (2 * N_core) := by
    rcases hEntry with rfl | h
    · exact (hInitialJets i).trans (le_max_left _ _)
    · exact (weighted_core_entry_le h hc (hCoreJets a ha h i) i).trans (le_max_right _ _)
  exact ⟨a, ha, hEntry, hOutside, hInC, hInJets,
    (integral_le_full_of_nonneg ha hpC.abs (fun t _ => abs_nonneg (p t))).trans hp,
    (integral_le_full_of_nonneg ha (hMC.abs.add hDC)
      (fun t ht => add_nonneg (abs_nonneg (M₁ t)) (hD₀ t ht))).trans hResidual⟩

end DropFormation.Manuscript.S08.BootstrapSignedEntry
