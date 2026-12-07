import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequence of ordered pairs at first contact
-/

namespace DropFormation.Manuscript.AppE.Lemma01ContactSequence

open Filter Set Lemma01PairQuotient
open scoped Topology

/-- The initial unweighted quotient from F.1 bounds the weighted quotient,
including its value on the diagonal. -/
theorem initial_pairModulus_le {X : Type*} [MetricSpace X]
    {H A : X → ℝ} {ε κ q α m K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hH : ∀ x, 0 < H x) (hm : ∀ x, m ≤ H x)
    (hPair : ∀ x y, |A x - A y| ≤ K * pairScale ε κ q α (H x) (H y) (dist x y))
    (x y : X) : pairModulus ε κ q α m H A x y ≤ K := by
  by_cases hxy : x = y
  · subst y
    simpa only [pairModulus_diagonal] using hK
  have hN : 0 < pairScale ε κ q α (H x) (H y) (dist x y) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ)
      (Real.rpow_pos_of_pos (half_pos (add_pos (hH x) (hH y))) q))
      (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)
  have hW : firstLabelWeight m (H x) ≤ 1 := by
    rw [firstLabelWeight]
    apply Real.exp_le_one_iff.mpr
    have hu := (div_le_one (hH x)).mpr (hm x)
    linarith only [hu]
  rw [pairModulus, div_le_iff₀ hN]
  exact (mul_le_of_le_one_left (abs_nonneg _) hW).trans (hPair x y)

/-- If the same level can be reached at arbitrarily small slenderness,
choose a sequence of first contacts on the actual label circles. Their
periods may vary with the data and the slenderness. -/
theorem exists_firstContact_sequence {Data : Type*} {S ε finish : Data → ℝ} {L : ℝ}
    {score : (p : Data) → ℝ → (AddCircle (S p) × AddCircle (S p)) → ℝ}
    (hS : ∀ p, 0 < S p)
    (hCont : ∀ p, ContinuousOn
      (fun y : ℝ × (AddCircle (S p) × AddCircle (S p)) => score p y.1 y.2)
      (Icc 0 (finish p) ×ˢ univ))
    (hInitial : ∀ p z, score p 0 z < L)
    (hHits : ∀ ρ : ℝ, 0 < ρ → ∃ p, 0 < ε p ∧ ε p < ρ ∧
      ∃ t ∈ Icc 0 (finish p), ∃ z, L ≤ score p t z) :
    ∃ p : ℕ → Data, Tendsto (fun n => ε (p n)) atTop (𝓝 0) ∧
      ∀ n, 0 < ε (p n) ∧ ∃ t ∈ Ioc 0 (finish (p n)), ∃ z, score (p n) t z = L ∧
        (∀ u ∈ Ico 0 t, ∀ w, score (p n) u w < L) ∧ (∀ w, score (p n) t w ≤ L) := by
  have hChoose (n : ℕ) := hHits (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp hSmall hHit using hChoose
  refine ⟨p, squeeze_zero (fun n => (hp n).le) (fun n => (hSmall n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro n
  let : Fact (0 < S (p n)) := ⟨hS (p n)⟩
  exact ⟨hp n, exists_firstContact (hCont (p n)) (hInitial (p n)) (hHit n)⟩

end DropFormation.Manuscript.AppE.Lemma01ContactSequence
