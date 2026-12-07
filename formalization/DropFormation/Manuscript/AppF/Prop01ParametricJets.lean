import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Joint continuity of spatial derivatives

The parameter space has only a topology. Differentiation and the inverse
function theorem act in the real spatial variable.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set Filter
open scoped ContDiff

/-- A family smooth to the given order in the spatial variable, with each
spatial derivative jointly continuous in the parameter and position. -/
structure JointSpatialJets {A : Type*} [TopologicalSpace A] (n : ℕ)
    (f : A → ℝ → ℝ) : Prop where
  slices : ∀ a, ContDiff ℝ n (f a)
  joint : ∀ j ≤ n, Continuous (fun p : A × ℝ => iteratedDeriv j (f p.1) p.2)

namespace JointSpatialJets

variable {A : Type*} [TopologicalSpace A] {f g : A → ℝ → ℝ} {n : ℕ}

theorem continuous (hf : JointSpatialJets n f) : Continuous (fun p : A × ℝ => f p.1 p.2) := by
  simpa only [iteratedDeriv_zero] using hf.joint 0 n.zero_le

theorem zero (hf : Continuous (fun p : A × ℝ => f p.1 p.2)) : JointSpatialJets 0 f := by
  refine ⟨fun a => contDiff_zero.mpr (hf.comp (continuous_const.prodMk continuous_id)), ?_⟩
  intro j hj
  simpa only [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero] using hf

theorem of_le (hf : JointSpatialJets n f) {k : ℕ} (hk : k ≤ n) : JointSpatialJets k f :=
  ⟨fun a => (hf.slices a).of_le (by exact_mod_cast hk), fun j hj => hf.joint j (hj.trans hk)⟩

theorem constant_in_space {u : A → ℝ} (hu : Continuous u) :
    JointSpatialJets n (fun a _ => u a) := by
  refine ⟨fun _ => contDiff_const, ?_⟩
  intro j hj
  cases j with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      hu.comp' (continuous_fst : Continuous (Prod.fst : A × ℝ → A))
  | succ j =>
    simpa only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false] using
      (continuous_const : Continuous (fun _ : A × ℝ => (0 : ℝ)))

theorem spatial_id : JointSpatialJets n (fun (_ : A) x => x) := by
  refine ⟨fun _ => contDiff_id, ?_⟩
  intro j hj
  simp only [iteratedDeriv_fun_id]
  split_ifs
  · exact continuous_snd
  · exact continuous_const
  · exact continuous_const

theorem deriv (hf : JointSpatialJets (n + 1) f) : JointSpatialJets n (fun a => _root_.deriv (f a)) := by
  refine ⟨fun a => ?_, ?_⟩
  · have ha := hf.slices a
    rw [Nat.cast_succ] at ha
    exact (contDiff_succ_iff_deriv.mp ha).2.2
  · intro j hj
    simpa only [iteratedDeriv_succ'] using hf.joint (j + 1) (Nat.succ_le_succ hj)

theorem of_deriv (hf : Continuous (fun p : A × ℝ => f p.1 p.2))
    (hd : ∀ a, Differentiable ℝ (f a)) (hdf : JointSpatialJets n (fun a => _root_.deriv (f a))) :
    JointSpatialJets (n + 1) f := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨hd a, by simp, hdf.slices a⟩
  · intro j hj
    cases j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j => simpa only [iteratedDeriv_succ'] using hdf.joint j (Nat.le_of_succ_le_succ hj)

theorem neg (hf : JointSpatialJets n f) : JointSpatialJets n (fun a x => -f a x) :=
  ⟨fun a => (hf.slices a).neg, fun j hj => by
    simp only [iteratedDeriv_fun_neg]
    exact continuous_neg.comp (hf.joint j hj)⟩

theorem add (hf : JointSpatialJets n f) (hg : JointSpatialJets n g) :
    JointSpatialJets n (fun a x => f a x + g a x) := by
  refine ⟨fun a => (hf.slices a).add (hg.slices a), ?_⟩
  intro j hj
  have hEq (p : A × ℝ) := iteratedDeriv_fun_add
    ((hf.slices p.1).of_le (show (j : ℕ∞ω) ≤ n by exact_mod_cast hj)).contDiffAt
    ((hg.slices p.1).of_le (show (j : ℕ∞ω) ≤ n by exact_mod_cast hj)).contDiffAt
    (x := p.2)
  simp_rw [hEq]
  exact (hf.joint j hj).add (hg.joint j hj)

theorem mul (hf : JointSpatialJets n f) (hg : JointSpatialJets n g) :
    JointSpatialJets n (fun a x => f a x * g a x) := by
  refine ⟨fun a => (hf.slices a).mul (hg.slices a), ?_⟩
  intro j hj
  have hEq (p : A × ℝ) := iteratedDeriv_fun_mul
    ((hf.slices p.1).of_le (show (j : ℕ∞ω) ≤ n by exact_mod_cast hj)).contDiffAt
    ((hg.slices p.1).of_le (show (j : ℕ∞ω) ≤ n by exact_mod_cast hj)).contDiffAt
    (x := p.2)
  simp_rw [hEq]
  apply continuous_finsetSum
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (continuous_const.mul (hf.joint i (hij.trans hj))).mul
    (hg.joint (j - i) ((Nat.sub_le j i).trans hj))

theorem comp (hf : JointSpatialJets n f) (hg : JointSpatialJets n g) :
    JointSpatialJets n (fun a x => f a (g a x)) := by
  induction n generalizing f g with
  | zero => exact zero (hf.continuous.comp (continuous_fst.prodMk hg.continuous))
  | succ n ih =>
    have hfD a := (hf.slices a).differentiable (by simp)
    have hgD a := (hg.slices a).differentiable (by simp)
    have hJoint : Continuous (fun p : A × ℝ => f p.1 (g p.1 p.2)) :=
      hf.continuous.comp (continuous_fst.prodMk hg.continuous)
    apply of_deriv (f := fun a x => f a (g a x)) hJoint
      (fun a => (hfD a).comp (hgD a))
    have hEq : (fun a => _root_.deriv (fun x => f a (g a x))) =
        fun a x => _root_.deriv (f a) (g a x) * _root_.deriv (g a) x := by
      funext a x
      exact deriv_comp x (hfD a _) (hgD a x)
    rw [hEq]
    exact (ih hf.deriv (hg.of_le (Nat.le_succ n))).mul hg.deriv

theorem inv (hf : JointSpatialJets n f) (hnz : ∀ a x, f a x ≠ 0) :
    JointSpatialJets n (fun a x => (f a x)⁻¹) := by
  induction n with
  | zero => exact zero (hf.continuous.inv₀ (fun p => hnz p.1 p.2))
  | succ n ih =>
    have hfD a := (hf.slices a).differentiable (by simp)
    apply of_deriv (f := fun a x => (f a x)⁻¹) (hf.continuous.inv₀ (fun p => hnz p.1 p.2))
      (fun a x => ((hfD a x).hasDerivAt.inv (hnz a x)).differentiableAt)
    have hEq : (fun a => _root_.deriv (fun x => (f a x)⁻¹)) =
        fun a x => -_root_.deriv (f a) x * ((f a x)⁻¹ * (f a x)⁻¹) := by
      funext a x
      rw [deriv_fun_inv'' (hfD a x) (hnz a x), div_eq_mul_inv, pow_two, mul_inv_rev]
    rw [hEq]
    have hi := ih (hf.of_le (Nat.le_succ n))
    exact hf.deriv.neg.mul (hi.mul hi)

/-- Raising a positive spatial profile to a fixed real power preserves
the joint spatial jet property. -/
theorem rpow_const (hf : JointSpatialJets n f) (hp : ∀ a x, 0 < f a x) (r : ℝ) :
    JointSpatialJets n (fun a x => f a x ^ r) := by
  induction n generalizing r with
  | zero => exact zero (hf.continuous.rpow_const (fun p => Or.inl (hp p.1 p.2).ne'))
  | succ n ih =>
    have hJoint := hf.continuous.rpow_const (p := r) (fun p => Or.inl (hp p.1 p.2).ne')
    have hfD a := (hf.slices a).differentiable (by simp)
    have hD (a : A) (x : ℝ) : HasDerivAt (fun y => f a y ^ r)
        (_root_.deriv (f a) x * r * f a x ^ (r - 1)) x :=
      (hfD a x).hasDerivAt.rpow_const (Or.inl (hp a x).ne')
    apply of_deriv (f := fun a x => f a x ^ r) hJoint (fun a x => (hD a x).differentiableAt)
    have hEq : (fun a => _root_.deriv (fun x => f a x ^ r)) =
        fun a x => _root_.deriv (f a) x * r * f a x ^ (r - 1) := by
      funext a x
      exact (hD a x).deriv
    rw [hEq]
    exact (hf.deriv.mul (.constant_in_space continuous_const)).mul
      (ih (hf.of_le (Nat.le_succ n)) (r - 1))

/-- Inverting a continuous family of increasing bijections preserves joint
continuity. The two open rays pull back to strict inequalities on the
original family. -/
theorem continuous_orderIso_symm {e : A → ℝ ≃o ℝ}
    (he : Continuous (fun p : A × ℝ => e p.1 p.2)) :
    Continuous (fun p : A × ℝ => (e p.1).symm p.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro x
  have hArg : Continuous (fun p : A × ℝ => (p.1, x)) := continuous_fst.prodMk continuous_const
  have hk : Continuous (fun p : A × ℝ => e p.1 x) := he.comp hArg
  constructor
  · convert isOpen_lt hk continuous_snd using 1
    ext p
    exact (e p.1).lt_symm_apply
  · convert isOpen_lt continuous_snd hk using 1
    ext p
    exact (e p.1).symm_apply_lt

/-- Joint continuity through any finite order for inverse coordinate maps
with nonvanishing spatial derivative. -/
theorem orderIso_symm {e : A → ℝ ≃o ℝ} (he : JointSpatialJets n (fun a x => e a x))
    (hnz : ∀ a x, _root_.deriv (e a) x ≠ 0) : JointSpatialJets n (fun a x => (e a).symm x) := by
  induction n with
  | zero => exact zero (continuous_orderIso_symm he.continuous)
  | succ n ih =>
    have hFor a := (he.slices a).differentiable (by simp)
    have hInv (a : A) (x : ℝ) :
        HasDerivAt (e a).symm (_root_.deriv (e a) ((e a).symm x))⁻¹ x :=
      ((hFor a ((e a).symm x)).hasDerivAt).of_local_left_inverse
        (e a).symm.continuous.continuousAt (hnz a ((e a).symm x))
        (Eventually.of_forall (e a).apply_symm_apply)
    apply of_deriv (f := fun a x => (e a).symm x) (continuous_orderIso_symm he.continuous)
      (fun a x => (hInv a x).differentiableAt)
    have hEq : (fun a => _root_.deriv ((e a).symm : ℝ → ℝ)) =
        fun a x => (_root_.deriv (e a) ((e a).symm x))⁻¹ := by
      funext a x
      exact (hInv a x).deriv
    rw [hEq]
    exact (he.deriv.comp (ih (he.of_le (Nat.le_succ n)))).inv (fun a x => hnz a ((e a).symm x))

end JointSpatialJets

end DropFormation.Manuscript.AppF
