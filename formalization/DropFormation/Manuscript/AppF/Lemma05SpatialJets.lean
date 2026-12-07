import DropFormation.Manuscript.AppF.Prop01ParametricJets
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Joint continuity of the spatial jets in Lemma F.5

Multiplication and smooth scalar composition preserve the continuity in
time of the spatial derivatives used in the signed chart.
-/

namespace DropFormation.Manuscript.AppF.Lemma05SpatialJets

open Set
open scoped BigOperators ContDiff

/-- A family of spatial functions has continuous derivatives through
order `n` in the given time and space domain. -/
def ContinuousSpatialJetsOn {T : Type*} [TopologicalSpace T] (n : ℕ)
    (F : T → ℝ → ℝ) (D : Set (T × ℝ)) : Prop :=
  (∀ p ∈ D, ContDiffAt ℝ n (F p.1) p.2) ∧
    ∀ j ≤ n, ContinuousOn (fun p : T × ℝ => iteratedDeriv j (F p.1) p.2) D

theorem ContinuousSpatialJetsOn.of_joint {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : T → ℝ → ℝ} {D : Set (T × ℝ)} (hF : JointSpatialJets n F) :
    ContinuousSpatialJetsOn n F D :=
  ⟨fun p _ => (hF.slices p.1).contDiffAt, fun j hj => (hF.joint j hj).continuousOn⟩

theorem ContinuousSpatialJetsOn.continuousOn {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : T → ℝ → ℝ} {D : Set (T × ℝ)} (h : ContinuousSpatialJetsOn n F D) :
    ContinuousOn (fun p : T × ℝ => F p.1 p.2) D := by
  simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_le n)

theorem ContinuousSpatialJetsOn.of_le {T : Type*} [TopologicalSpace T]
    {m n : ℕ} {F : T → ℝ → ℝ} {D : Set (T × ℝ)}
    (hF : ContinuousSpatialJetsOn n F D) (hmn : m ≤ n) : ContinuousSpatialJetsOn m F D := by
  have hle : (m : ℕ∞ω) ≤ n := by exact_mod_cast hmn
  exact ⟨fun p hp => (hF.1 p hp).of_le hle, fun j hj => hF.2 j (hj.trans hmn)⟩

theorem ContinuousSpatialJetsOn.deriv {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : T → ℝ → ℝ} {D : Set (T × ℝ)}
    (hF : ContinuousSpatialJetsOn (n + 1) F D) :
    ContinuousSpatialJetsOn n (fun t => deriv (F t)) D := by
  refine ⟨fun p hp => (hF.1 p hp).derivWithin (by simp), ?_⟩
  intro j hj
  simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (Nat.add_le_add_right hj 1)

theorem continuousSpatialJetsOn_id {T : Type*} [TopologicalSpace T] {n : ℕ}
    {D : Set (T × ℝ)} : ContinuousSpatialJetsOn n (fun (_ : T) x => x) D :=
  .of_joint .spatial_id

theorem ContinuousSpatialJetsOn.mul {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F G : T → ℝ → ℝ} {D : Set (T × ℝ)}
    (hF : ContinuousSpatialJetsOn n F D) (hG : ContinuousSpatialJetsOn n G D) :
    ContinuousSpatialJetsOn n (fun t x => F t x * G t x) D := by
  refine ⟨fun p hp => (hF.1 p hp).mul (hG.1 p hp), ?_⟩
  intro j hj
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      ContinuousOn (fun p : T × ℝ => (j.choose i : ℝ) *
        iteratedDeriv i (F p.1) p.2 * iteratedDeriv (j - i) (G p.1) p.2) D :=
    (continuousOn_const.mul (hF.2 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj))).mul
      (hG.2 (j - i) ((Nat.sub_le j i).trans hj))
  refine (continuousOn_finsetSum (Finset.range (j + 1)) hTerm).congr ?_
  intro p hp
  have hle : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  exact iteratedDeriv_fun_mul ((hF.1 p hp).of_le hle) ((hG.1 p hp).of_le hle)

theorem ContinuousSpatialJetsOn.comp {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : T → ℝ → ℝ} {g : ℝ → ℝ} {D : Set (T × ℝ)} {V : Set ℝ}
    (hF : ContinuousSpatialJetsOn n F D) (hV : IsOpen V) (hg : ContDiffOn ℝ n g V)
    (hRange : MapsTo (fun p : T × ℝ => F p.1 p.2) D V) :
    ContinuousSpatialJetsOn n (fun t x => g (F t x)) D := by
  have hOuter (p : T × ℝ) (hp : p ∈ D) : ContDiffAt ℝ n g (F p.1 p.2) :=
    hg.contDiffAt (hV.mem_nhds (hRange hp))
  refine ⟨fun p hp => (hOuter p hp).comp p.2 (hF.1 p hp), ?_⟩
  intro j hj
  have hgj (i : ℕ) (hi : i ≤ n) : ContinuousOn (iteratedDeriv i g) V := by
    have hle : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
    exact (hg.continuousOn_iteratedDerivWithin hle hV.uniqueDiffOn).congr
      (fun y hy => (iteratedDerivWithin_of_isOpen hV hy).symm)
  have hTerm (c : OrderedFinpartition j) (_ : c ∈ Finset.univ) :
      ContinuousOn (fun p : T × ℝ => iteratedDeriv c.length g (F p.1 p.2) *
        ∏ i, iteratedDeriv (c.partSize i) (F p.1) p.2) D := by
    have hOuterTerm := (hgj c.length (c.length_le.trans hj)).comp hF.continuousOn hRange
    have hInnerTerm : ContinuousOn (fun p : T × ℝ => ∏ i, iteratedDeriv (c.partSize i) (F p.1) p.2) D :=
      continuousOn_finsetProd Finset.univ (fun i _ => hF.2 (c.partSize i) ((c.partSize_le i).trans hj))
    exact hOuterTerm.mul hInnerTerm
  refine (continuousOn_finsetSum Finset.univ hTerm).congr ?_
  intro p hp
  have hle : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  exact iteratedDeriv_comp_eq_sum_orderedFinpartition (hOuter p hp) (hF.1 p hp) hle

end DropFormation.Manuscript.AppF.Lemma05SpatialJets
