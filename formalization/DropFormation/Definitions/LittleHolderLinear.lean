import DropFormation.Definitions.LittleHolder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Abel

/-!
# The normed linear structure on the periodic Hölder spaces
-/

open Filter
open scoped ENNReal Topology

namespace DropFormation

variable {L α : ℝ} {k : ℕ}

private theorem contDiffAt_lift_of_le {f : AddCircle L → ℝ} {j : ℕ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hj : j ≤ k) (z : ℝ) :
    ContDiffAt ℝ j (liftCircle L f) z :=
  (hf.of_le (by exact_mod_cast hj)).contDiffAt

@[simp] theorem circleJet_zero (L : ℝ) (j : ℕ) (z : ℝ) :
    circleJet L j 0 z = 0 := by
  change iteratedDeriv j (0 : ℝ → ℝ) z = 0
  exact iteratedDeriv_const_zero

theorem circleJet_add {f g : AddCircle L → ℝ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g))
    {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    circleJet L j (f + g) z = circleJet L j f z + circleJet L j g z :=
  iteratedDeriv_add (contDiffAt_lift_of_le hf hj z) (contDiffAt_lift_of_le hg hj z)

theorem circleJet_smul {f : AddCircle L → ℝ} (a : ℝ)
    (hf : ContDiff ℝ k (liftCircle L f)) {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    circleJet L j (a • f) z = a • circleJet L j f z :=
  iteratedDeriv_const_smul (contDiffAt_lift_of_le hf hj z) a

private theorem real_edist_add_add (a b c : ℝ) :
    edist (a + c) (b + c) = edist a b := by
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
  congr 1
  abel

theorem holderEDist_add_right {f g w : AddCircle L → ℝ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g))
    (hw : ContDiff ℝ k (liftCircle L w)) :
    holderEDist L k α (f + w) (g + w) = holderEDist L k α f g := by
  unfold holderEDist holderJetEDist holderIncrementEDist
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    congr 1
    funext z
    rw [circleJet_add hf hw hjk, circleJet_add hg hw hjk, real_edist_add_add]
  · congr 1
    funext x
    congr 1
    funext y
    split_ifs
    · rfl
    congr 1
    change edist (circleJet L k (f + w) x - circleJet L k (f + w) y)
        (circleJet L k (g + w) x - circleJet L k (g + w) y) =
      edist (circleJet L k f x - circleJet L k f y) (circleJet L k g x - circleJet L k g y)
    simp only [circleJet_add hf hw le_rfl, circleJet_add hg hw le_rfl, add_sub_add_comm,
      real_edist_add_add]

theorem holderEDist_smul {f g : AddCircle L → ℝ} (a : ℝ)
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g)) :
    holderEDist L k α (a • f) (a • g) =
      (↑‖a‖₊ : ℝ≥0∞) * holderEDist L k α f g := by
  unfold holderEDist holderJetEDist holderIncrementEDist
  rw [mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ENNReal.mul_iSup]
    congr 1
    funext z
    rw [circleJet_smul a hf hjk, circleJet_smul a hg hjk, edist_smul₀]
    rfl
  · simp only [ENNReal.mul_iSup]
    congr 1
    funext x
    congr 1
    funext y
    split_ifs
    · simp
    rw [← mul_div_assoc]
    congr 1
    change edist (circleJet L k (a • f) x - circleJet L k (a • f) y)
        (circleJet L k (a • g) x - circleJet L k (a • g) y) =
      (↑‖a‖₊ : ℝ≥0∞) *
        edist (circleJet L k f x - circleJet L k f y) (circleJet L k g x - circleJet L k g y)
    simp only [circleJet_smul a hf le_rfl, circleJet_smul a hg le_rfl, ← smul_sub, edist_smul₀]
    rfl

private theorem contDiff_lift_zero :
    ContDiff ℝ k (liftCircle L (0 : AddCircle L → ℝ)) := by
  change ContDiff ℝ k (fun _ : ℝ => (0 : ℝ))
  exact contDiff_const

private theorem finite_edist_add {f g : AddCircle L → ℝ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g))
    (hff : holderEDist L k α f 0 ≠ ⊤) (hgf : holderEDist L k α g 0 ≠ ⊤) :
    holderEDist L k α (f + g) 0 ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (holderEDist_triangle (α := α) (k := k) (f + g) g 0)
  have h := holderEDist_add_right (α := α) hf contDiff_lift_zero hg
  rw [zero_add] at h
  rw [h]
  exact ENNReal.add_ne_top.mpr ⟨hff, hgf⟩

private theorem finite_edist_smul {f : AddCircle L → ℝ} (a : ℝ)
    (hf : ContDiff ℝ k (liftCircle L f)) (hff : holderEDist L k α f 0 ≠ ⊤) :
    holderEDist L k α (a • f) 0 ≠ ⊤ := by
  have h := holderEDist_smul (α := α) a hf contDiff_lift_zero
  rw [smul_zero] at h
  rw [h]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hff

/-- The classical Hölder regularity and norm are closed under pointwise linear operations. -/
noncomputable def holderProfileSubmodule (L : ℝ) (k : ℕ) (α : ℝ) :
    Submodule ℝ (AddCircle L → ℝ) where
  carrier := {f | ContDiff ℝ k (liftCircle L f) ∧ holderEDist L k α f 0 ≠ ⊤}
  zero_mem' := ⟨contDiff_lift_zero, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, finite_edist_add hf.1 hg.1 hf.2 hg.2⟩
  smul_mem' a _ hf := ⟨hf.1.const_smul a, finite_edist_smul a hf.1 hf.2⟩

noncomputable instance : AddCommGroup (HolderProfile L k α) :=
  inferInstanceAs (AddCommGroup ↥(holderProfileSubmodule L k α))

noncomputable instance : Module ℝ (HolderProfile L k α) :=
  inferInstanceAs (Module ℝ ↥(holderProfileSubmodule L k α))

/-- The norm induces the metric already used to take the closure of the smooth profiles. -/
noncomputable instance : NormedAddCommGroup (HolderProfile L k α) where
  __ := holderProfileMetricSpace
  norm f := (holderEDist L k α f.val 0).toReal
  dist_eq f g := by
    rw [holderProfile_dist]
    change (holderEDist L k α f.val g.val).toReal =
      (holderEDist L k α (-f.val + g.val) 0).toReal
    congr 1
    have h := holderEDist_add_right (α := α) (w := -f.val)
      f.property.1 g.property.1 f.property.1.neg
    rw [add_neg_cancel, add_comm g.val, holderEDist_comm 0] at h
    exact h.symm

noncomputable instance : NormedSpace ℝ (HolderProfile L k α) where
  norm_smul_le a f := by
    change (holderEDist L k α (a • f.val) 0).toReal ≤
      ‖a‖ * (holderEDist L k α f.val 0).toReal
    have h := holderEDist_smul (α := α) a f.property.1 contDiff_lift_zero
    rw [smul_zero] at h
    rw [h, ENNReal.toReal_mul]
    rfl

private noncomputable def smoothHolderSubmodule (L : ℝ) (k : ℕ) (α : ℝ) :
    Submodule ℝ (HolderProfile L k α) where
  carrier := smoothHolderProfiles L k α
  zero_mem' := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val) := hf
    have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L g.val) := hg
    exact hf'.add hg'
  smul_mem' a f hf := by
    have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val) := hf
    exact hf'.const_smul a

private noncomputable def littleHolderSubmodule (L : ℝ) (k : ℕ) (α : ℝ) :
    Submodule ℝ (HolderProfile L k α) :=
  (smoothHolderSubmodule L k α).topologicalClosure

noncomputable instance : NormedAddCommGroup (LittleHolder L k α) :=
  inferInstanceAs (NormedAddCommGroup ↥(littleHolderSubmodule L k α))

noncomputable instance : NormedSpace ℝ (LittleHolder L k α) :=
  inferInstanceAs (NormedSpace ℝ ↥(littleHolderSubmodule L k α))

theorem littleHolder_edist (f g : LittleHolder L k α) :
    edist f g = holderEDist L k α f.val.val g.val.val := rfl

theorem littleHolder_norm (f : LittleHolder L k α) :
    ‖f‖ = (holderEDist L k α f.val.val 0).toReal := rfl

@[simp] theorem littleHolder_add_apply (f g : LittleHolder L k α) (z : AddCircle L) :
    (f + g) z = f z + g z := rfl

@[simp] theorem littleHolder_smul_apply (a : ℝ) (f : LittleHolder L k α) (z : AddCircle L) :
    (a • f) z = a * f z := rfl

/-- The derivative in the little Hölder norm is the limit of the pointwise
difference quotients in that same norm. -/
theorem littleHolder_hasDerivWithinAt_iff
    (f : ℝ → LittleHolder L k α) (f' : LittleHolder L k α) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f f' s t ↔
      Tendsto (fun τ => holderEDist L k α
        (fun z => (f τ z - f t z) / (τ - t)) (fun z => f' z))
        (𝓝[s \ {t}] t) (𝓝 0) := by
  have h : ∀ τ : ℝ, edist (slope f t τ) f' =
      holderEDist L k α (fun z => (f τ z - f t z) / (τ - t)) (fun z => f' z) := by
    intro τ
    rw [slope_def_module, littleHolder_edist]
    congr 1
    funext z
    change (τ - t)⁻¹ * (f τ z - f t z) = (f τ z - f t z) / (τ - t)
    rw [div_eq_mul_inv, mul_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, EMetric.tendsto_nhds,
    ENNReal.nhds_zero_basis.tendsto_right_iff]
  simp only [h, Set.mem_Iio]

/-- Difference quotients can be computed using the underlying profiles
on the time interval alone. -/
theorem littleHolder_hasDerivWithinAt_iff_on
    (f : ℝ → LittleHolder L k α) (f' : LittleHolder L k α) (s : Set ℝ) (t : ℝ)
    (h : ℝ → AddCircle L → ℝ) (ht : t ∈ s)
    (hvals : ∀ τ ∈ s, (fun z => f τ z) = h τ) :
    HasDerivWithinAt f f' s t ↔
      Tendsto (fun τ => holderEDist L k α
        (fun z => (h τ z - h t z) / (τ - t)) (fun z => f' z))
        (𝓝[s \ {t}] t) (𝓝 0) := by
  rw [littleHolder_hasDerivWithinAt_iff]
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [← hvals τ hτ.1, ← hvals t ht]

end DropFormation
