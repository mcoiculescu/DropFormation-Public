import DropFormation.Manuscript.S08.BootstrapContinuation
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Pointwise whole-period jet bounds in §8

A finite constraint parameter records the four dimensionless derivative
orders. Compactness of the period and finiteness of the orders give the
family used by the bootstrap continuation.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuationPeriod

/-- The excess in the whole-period bound for the selected derivative order. -/
def jetResidual {X : Type*} (a : ℝ → ℕ → X → ℝ) (B ε : ℝ) (t : ℝ) (p : Fin 4 × X) : ℝ :=
  |a t ((p.1 : ℕ) + 1) p.2| - 2 * B * ε ^ ((p.1 : ℕ) + 1)

private theorem order_mem (i : Fin 4) : (i : ℕ) + 1 ∈ Icc (1 : ℕ) 4 := by
  have hi := i.isLt
  exact ⟨by omega, by omega⟩

/-- The fixed finite family gives exactly the orders one through four. -/
theorem forall_jetResidual_iff {X : Type*} {K : Set X} {a : ℝ → ℕ → X → ℝ}
    {B ε t : ℝ} {P : ℝ → Prop} :
    (∀ p ∈ (univ : Set (Fin 4)) ×ˢ K, P (jetResidual a B ε t p)) ↔
      ∀ j ∈ Icc (1 : ℕ) 4, ∀ s ∈ K, P (|a t j s| - 2 * B * ε ^ j) := by
  constructor
  · intro h j hj s hs
    have hj₁ := hj.1
    have hj₄ := hj.2
    let i : Fin 4 := ⟨j - 1, by omega⟩
    have hi : (i : ℕ) + 1 = j := by dsimp only [i]; omega
    simpa only [jetResidual, hi] using h (i, s) ⟨mem_univ _, hs⟩
  · intro h p hp
    exact h _ (order_mem p.1) p.2 hp.2

/-- The weak family is the doubled whole-period jet bound. -/
theorem forall_jetResidual_le_zero_iff {X : Type*} {K : Set X} {a : ℝ → ℕ → X → ℝ}
    {B ε t : ℝ} :
    (∀ p ∈ (univ : Set (Fin 4)) ×ˢ K, jetResidual a B ε t p ≤ 0) ↔
      ∀ j ∈ Icc (1 : ℕ) 4, ∀ s ∈ K, |a t j s| ≤ 2 * B * ε ^ j := by
  simpa only [sub_nonpos] using
    (forall_jetResidual_iff (K := K) (a := a) (B := B) (ε := ε) (t := t) (P := (· ≤ 0)))

/-- The strict family is the strict doubled whole-period jet bound. -/
theorem forall_jetResidual_lt_zero_iff {X : Type*} {K : Set X} {a : ℝ → ℕ → X → ℝ}
    {B ε t : ℝ} :
    (∀ p ∈ (univ : Set (Fin 4)) ×ˢ K, jetResidual a B ε t p < 0) ↔
      ∀ j ∈ Icc (1 : ℕ) 4, ∀ s ∈ K, |a t j s| < 2 * B * ε ^ j := by
  simpa only [sub_neg] using
    (forall_jetResidual_iff (K := K) (a := a) (B := B) (ε := ε) (t := t) (P := (· < 0)))

/-- Joint continuity of each of the four derivatives gives joint continuity
of the fixed finite family. -/
theorem continuousOn_jetResidual {X : Type*} [TopologicalSpace X]
    {D : Set ℝ} {K : Set X} {a : ℝ → ℕ → X → ℝ} {B ε : ℝ}
    (hJet : ∀ j ∈ Icc (1 : ℕ) 4,
      ContinuousOn (fun p : ℝ × X => a p.1 j p.2) (D ×ˢ K)) :
    ContinuousOn (fun p : ℝ × (Fin 4 × X) => jetResidual a B ε p.1 p.2)
      (D ×ˢ ((univ : Set (Fin 4)) ×ˢ K)) := by
  let f (p : (ℝ × X) × Fin 4) :=
    |a p.1.1 ((p.2 : ℕ) + 1) p.1.2| - 2 * B * ε ^ ((p.2 : ℕ) + 1)
  have hF : ContinuousOn f ((D ×ˢ K) ×ˢ (univ : Set (Fin 4))) := by
    apply continuousOn_prod_of_discrete_right.mpr
    intro i
    have hSection : ContinuousOn (fun p : ℝ × X =>
        |a p.1 ((i : ℕ) + 1) p.2| - 2 * B * ε ^ ((i : ℕ) + 1)) (D ×ˢ K) :=
      (hJet _ (order_mem i)).abs.sub continuousOn_const
    apply hSection.mono
    intro p hp
    have hPoint : (p, i) ∈ (D ×ˢ K) ×ˢ (univ : Set (Fin 4)) := hp
    exact hPoint.1
  exact hF.comp
    ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)).continuousOn
    (fun _ p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩)

theorem isCompact_jet_parameters {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) : IsCompact ((univ : Set (Fin 4)) ×ˢ K) :=
  isCompact_univ.prod hK

end DropFormation.Manuscript.S08.BootstrapContinuationPeriod
