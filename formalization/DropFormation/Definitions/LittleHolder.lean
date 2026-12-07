import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DropFormation.Definitions.Geometry

/-!
# Little Hölder spaces on the axial circle

The manuscript's space \(c^{k,\alpha}(\mathbb T_L)\) is the closure of
the smooth profiles in the \(C^{k,\alpha}\) topology. We use the periodic
lift to define derivatives and the quotient circle metric in the
Hölder seminorm. The intended parameters are \(L>0\) and \(0<\alpha<1\).
-/

open scoped BigOperators ENNReal

namespace DropFormation

/-- The \(j\)-th derivative of the periodic lift. -/
noncomputable def circleJet (L : ℝ) (j : ℕ) (f : AddCircle L → ℝ) : ℝ → ℝ :=
  iteratedDeriv j (liftCircle L f)

theorem circleJet_periodic (L : ℝ) (j : ℕ) (f : AddCircle L → ℝ) :
    Function.Periodic (circleJet L j f) L := by
  have h : (fun z => liftCircle L f (z + L)) = liftCircle L f :=
    funext (liftCircle_periodic f)
  intro z
  have shifted := iteratedDeriv_comp_add_const j (liftCircle L f) L
  rw [h] at shifted
  exact (congrFun shifted z).symm

/-- The sup distance between derivatives through order \(k\), summed over their orders. -/
noncomputable def holderJetEDist (L : ℝ) (k : ℕ)
    (f g : AddCircle L → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ⨆ z : ℝ, edist (circleJet L j f z) (circleJet L j g z)

private noncomputable def increment (L : ℝ) (k : ℕ) (f : AddCircle L → ℝ)
    (x y : ℝ) : ℝ :=
  circleJet L k f x - circleJet L k f y

/-- The order-\(\alpha\) Hölder seminorm of the difference of the \(k\)-th derivatives.
Pairs representing the same circle point contribute zero. -/
noncomputable def holderIncrementEDist (L : ℝ) (k : ℕ) (α : ℝ)
    (f g : AddCircle L → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (y : ℝ),
    if (x : AddCircle L) = (y : AddCircle L) then 0 else
      edist (increment L k f x y) (increment L k g x y) /
        ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α)

/-- The \(C^{k,\alpha}\) distance, extended to allow an infinite value. -/
noncomputable def holderEDist (L : ℝ) (k : ℕ) (α : ℝ)
    (f g : AddCircle L → ℝ) : ℝ≥0∞ :=
  holderJetEDist L k f g + holderIncrementEDist L k α f g

variable {L α : ℝ} {k : ℕ}

@[simp] theorem holderEDist_self (f : AddCircle L → ℝ) : holderEDist L k α f f = 0 := by
  classical
  simp [holderEDist, holderJetEDist, holderIncrementEDist]

theorem holderEDist_comm (f g : AddCircle L → ℝ) :
    holderEDist L k α f g = holderEDist L k α g f := by
  unfold holderEDist holderJetEDist holderIncrementEDist
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    congr 1
    funext z
    exact edist_comm _ _
  · congr 1
    funext x
    congr 1
    funext y
    rw [edist_comm (increment L k f x y)]

private theorem holderJetEDist_triangle (f g h : AddCircle L → ℝ) :
    holderJetEDist L k f h ≤ holderJetEDist L k f g + holderJetEDist L k g h := by
  unfold holderJetEDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  apply iSup_le
  intro z
  exact (edist_triangle _ (circleJet L j g z) _).trans
    (add_le_add (le_iSup (fun z => edist (circleJet L j f z) (circleJet L j g z)) z)
      (le_iSup (fun z => edist (circleJet L j g z) (circleJet L j h z)) z))

private theorem holderIncrementEDist_triangle (f g h : AddCircle L → ℝ) :
    holderIncrementEDist L k α f h ≤
      holderIncrementEDist L k α f g + holderIncrementEDist L k α g h := by
  unfold holderIncrementEDist
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  split_ifs with hxy
  · exact zero_le
  let d := ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α)
  calc
    _ ≤ (edist (increment L k f x y) (increment L k g x y) +
        edist (increment L k g x y) (increment L k h x y)) / d :=
      ENNReal.div_le_div_right (edist_triangle _ _ _) _
    _ = _ := ENNReal.add_div
    _ ≤ _ := by
      gcongr
      · refine le_trans ?_ (le_iSup₂_of_le x y le_rfl)
        simp [hxy, d]
      · refine le_trans ?_ (le_iSup₂_of_le x y le_rfl)
        simp [hxy, d]

theorem holderEDist_triangle (f g h : AddCircle L → ℝ) :
    holderEDist L k α f h ≤ holderEDist L k α f g + holderEDist L k α g h := by
  unfold holderEDist
  rw [add_add_add_comm]
  exact add_le_add (holderJetEDist_triangle f g h) (holderIncrementEDist_triangle f g h)

private theorem edist_eval_le_holderEDist (f g : AddCircle L → ℝ) (z : ℝ) :
    edist (f (z : AddCircle L)) (g (z : AddCircle L)) ≤ holderEDist L k α f g := by
  calc
    _ = edist (circleJet L 0 f z) (circleJet L 0 g z) := by
      simp [circleJet, liftCircle]
    _ ≤ ⨆ y : ℝ, edist (circleJet L 0 f y) (circleJet L 0 g y) :=
      le_iSup (fun y : ℝ => edist (circleJet L 0 f y) (circleJet L 0 g y)) z
    _ ≤ holderJetEDist L k f g := by
      unfold holderJetEDist
      exact Finset.single_le_sum
        (f := fun j => ⨆ y : ℝ, edist (circleJet L j f y) (circleJet L j g y))
        (fun _ _ => zero_le) (by simp : 0 ∈ Finset.range (k + 1))
    _ ≤ holderEDist L k α f g := le_self_add

theorem eq_of_holderEDist_eq_zero {f g : AddCircle L → ℝ}
    (h : holderEDist L k α f g = 0) : f = g := by
  funext z
  refine Quotient.inductionOn z fun x => ?_
  have hle := edist_eval_le_holderEDist (α := α) (k := k) f g x
  rw [h, nonpos_iff_eq_zero] at hle
  exact edist_eq_zero.mp hle

/-- The classical \(C^{k,\alpha}\) space on the circle. -/
def HolderProfile (L : ℝ) (k : ℕ) (α : ℝ) :=
  {f : AddCircle L → ℝ //
    ContDiff ℝ k (liftCircle L f) ∧ holderEDist L k α f 0 ≠ ⊤}

instance : CoeFun (HolderProfile L k α) (fun _ => AddCircle L → ℝ) :=
  ⟨Subtype.val⟩

noncomputable instance holderProfileEMetricSpace : EMetricSpace (HolderProfile L k α) where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist (fun f g => holderEDist L k α f.val g.val)
    (fun f => holderEDist_self f.val) (fun f g => holderEDist_comm f.val g.val)
    (fun f g h => holderEDist_triangle f.val g.val h.val)
  eq_of_edist_eq_zero h := Subtype.ext (eq_of_holderEDist_eq_zero h)

/-- The metric of the classical Hölder space. -/
noncomputable instance holderProfileMetricSpace : MetricSpace (HolderProfile L k α) :=
  EMetricSpace.toMetricSpace fun f g => by
    change holderEDist L k α f.val g.val ≠ ⊤
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.property.2, ?_⟩)
      (holderEDist_triangle f.val 0 g.val)
    rw [holderEDist_comm]
    exact g.property.2

theorem holderProfile_dist (f g : HolderProfile L k α) :
    dist f g = (holderEDist L k α f.val g.val).toReal := rfl

theorem lipschitzWith_holderProfile_eval (z : AddCircle L) :
    LipschitzWith 1 (fun f : HolderProfile L k α => f z) := by
  intro f g
  rw [ENNReal.coe_one, one_mul]
  change edist (f.val z) (g.val z) ≤ holderEDist L k α f.val g.val
  exact Quotient.inductionOn z (fun x => edist_eval_le_holderEDist f.val g.val x)

/-- The smooth profiles in the classical \(C^{k,\alpha}\) space. -/
def smoothHolderProfiles (L : ℝ) (k : ℕ) (α : ℝ) : Set (HolderProfile L k α) :=
  {f | ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val)}

theorem mem_closure_smoothHolderProfiles_iff (f : HolderProfile L k α) :
    f ∈ closure (smoothHolderProfiles L k α) ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : HolderProfile L k α,
        ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L g.val) ∧
        (holderEDist L k α f.val g.val).toReal < ε := by
  simpa only [holderProfile_dist, smoothHolderProfiles, Set.mem_ofPred_eq]
    using Metric.mem_closure_iff (s := smoothHolderProfiles L k α) (a := f)

/-- The little Hölder space \(c^{k,\alpha}(\mathbb T_L)\) with its induced topology. -/
def LittleHolder (L : ℝ) (k : ℕ) (α : ℝ) :=
  ↥(closure (smoothHolderProfiles L k α))

instance : CoeFun (LittleHolder L k α) (fun _ => AddCircle L → ℝ) :=
  ⟨fun f => f.val.val⟩

noncomputable instance : MetricSpace (LittleHolder L k α) :=
  inferInstanceAs (MetricSpace ↥(closure (smoothHolderProfiles L k α)))

end DropFormation
