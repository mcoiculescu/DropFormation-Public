import DropFormation.Manuscript.S05.Prop01WeightedClosure
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Ordinary reciprocal jets in the moving window

The coefficient of `b⁻¹ ^ n` in the ordinary reciprocal jet is evaluated
with the weighted jet convention of Proposition 5.1 and force parameter
one. Differentiation of this prefactor contributes the term `-n a₁` to
the next expansion.
-/

namespace DropFormation.Manuscript.S05.WindowReciprocalJets

open Prop01JetIdentities Prop01WeightedEvaluation Prop01WeightedMonomials

private def reciprocalPrefactorTerm (n : ℕ) (t : Monomial) : Monomial :=
  { t with coeff := -(n : ℚ) * t.coeff, jets := 1 :: t.jets }

/-- Weighted coefficients of the ordinary derivatives of the reciprocal radius. -/
def reciprocalExpansion : ℕ → Expansion
  | 0 => [⟨1, 1, 0, []⟩]
  | n + 1 =>
    let p := reciprocalExpansion n
    differentiate p ++ p.map (reciprocalPrefactorTerm n)

/-- Every term has weight exactly `n` and each positive jet order is at most `n`. -/
theorem reciprocalExpansion_jet_shape {n : ℕ} {t : Monomial}
    (ht : t ∈ reciprocalExpansion n) :
    t.normalPower = 0 ∧ t.jets.sum = n ∧ t.forcePower ≤ 1 ∧
      ∀ j ∈ t.jets, 1 ≤ j ∧ j ≤ n := by
  induction n generalizing t with
  | zero =>
    have heq : t = ⟨1, 1, 0, []⟩ := List.mem_singleton.mp ht
    subst t
    simp
  | succ n ih =>
    have hvalid : Valid n (max 1 n) (reciprocalExpansion n) := by
      intro s hs
      obtain ⟨_, hweight, hforce, hjets⟩ := ih hs
      exact ⟨le_of_eq hweight.symm, hforce, fun j hj =>
        ⟨(hjets j hj).1, (hjets j hj).2.trans (le_max_right 1 n)⟩⟩
    rw [reciprocalExpansion, List.mem_append] at ht
    rcases ht with hdiff | hscale
    · have he (s : Monomial) (hs : s ∈ reciprocalExpansion n) :
          s.normalPower = 0 ∧ s.jets.sum = n := by
        obtain ⟨hnormal, hweight, _, _⟩ := ih hs
        exact ⟨hnormal, hweight⟩
      obtain ⟨hnormal, hweight⟩ :=
        differentiate_exact_weight (le_max_left 1 n) hvalid he t hdiff
      obtain ⟨_, hforce, hjets⟩ := differentiate_valid (le_max_left 1 n) hvalid t hdiff
      exact ⟨hnormal, hweight, hforce, fun j hj =>
        ⟨(hjets j hj).1, (List.le_sum_of_mem hj).trans_eq hweight⟩⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hscale
      obtain ⟨hnormal, hweight, hforce, hjets⟩ := ih hs
      refine ⟨hnormal, ?_, hforce, ?_⟩
      · change 1 + s.jets.sum = n + 1
        omega
      · intro j hj
        change j ∈ 1 :: s.jets at hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨le_rfl, Nat.succ_pos n⟩
        · exact ⟨(hjets j hj).1, (hjets j hj).2.trans (Nat.le_succ n)⟩

theorem reciprocalExpansion_valid (n : ℕ) :
    Valid n (max 1 n) (reciprocalExpansion n) := by
  intro t ht
  obtain ⟨_, hweight, hforce, hjets⟩ := reciprocalExpansion_jet_shape ht
  exact ⟨le_of_eq hweight.symm, hforce, fun j hj =>
    ⟨(hjets j hj).1, (hjets j hj).2.trans (le_max_right 1 n)⟩⟩

theorem reciprocalExpansion_exact_weight {n : ℕ} {t : Monomial}
    (ht : t ∈ reciprocalExpansion n) : t.normalPower = 0 ∧ t.jets.sum = n :=
  ⟨(reciprocalExpansion_jet_shape ht).1, (reciprocalExpansion_jet_shape ht).2.1⟩

private theorem evaluate_reciprocalPrefactor (n : ℕ) (θ q : ℝ) (a : ℕ → ℝ)
    (p : Expansion) :
    evaluate θ q a (p.map (reciprocalPrefactorTerm n)) =
      (-(n : ℝ) * a 1) * evaluate θ q a p := by
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    change (reciprocalPrefactorTerm n t).eval θ q a +
      evaluate θ q a (p.map (reciprocalPrefactorTerm n)) =
      (-(n : ℝ) * a 1) * (t.eval θ q a + evaluate θ q a p)
    rw [ih]
    simp only [reciprocalPrefactorTerm, Monomial.eval, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_natCast, List.map_cons, List.prod_cons]
    ring

theorem physicalEval_reciprocalExpansion_succ (b : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    physicalEval b 1 (reciprocalExpansion (n + 1)) x =
      physicalEval b 1 (differentiate (reciprocalExpansion n)) x +
      (-(n : ℝ) * jet b 1 x) * physicalEval b 1 (reciprocalExpansion n) x := by
  let p := reciprocalExpansion n
  let θ := forceRatio b 1 x
  let q := inverseSlope b x
  let a := fun j => jet b j x
  change evaluate θ q a (differentiate p ++ p.map (reciprocalPrefactorTerm n)) =
    evaluate θ q a (differentiate p) + (-(n : ℝ) * a 1) * evaluate θ q a p
  calc
    _ = evaluate θ q a (differentiate p) + evaluate θ q a (p.map (reciprocalPrefactorTerm n)) := by
      simp only [evaluate, List.map_append, List.sum_append]
    _ = _ := by rw [evaluate_reciprocalPrefactor]

private theorem hasDerivAt_reciprocalPow {b : ℝ → ℝ} {x : ℝ}
    (hb : DifferentiableAt ℝ b x) (hx : b x ≠ 0) (n : ℕ) :
    HasDerivAt (fun y => (b y)⁻¹ ^ n)
      (-(n : ℝ) * (b x)⁻¹ ^ (n + 1) * deriv b x) x := by
  have hpower := (hasDerivAt_zpow (-(n : ℤ)) (b x) (Or.inl hx)).comp x hb.hasDerivAt
  have hExp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
  simpa only [Function.comp_def, hExp, zpow_neg, zpow_natCast, inv_pow, Int.cast_neg,
    Int.cast_natCast] using hpower

/-- The ordinary derivative of the reciprocal radius has the indicated weighted expansion. -/
theorem iteratedDeriv_inv_eq (n : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ (max 2 n : ℕ) b) (hpos : ∀ x, b x ≠ 0) (x : ℝ) :
    iteratedDeriv n (fun y => (b y)⁻¹) x =
      (b x)⁻¹ ^ n * physicalEval b 1 (reciprocalExpansion n) x := by
  induction n generalizing x with
  | zero =>
    simp [iteratedDeriv_zero, reciprocalExpansion, physicalEval, evaluate, Monomial.eval,
      forceRatio, one_div]
  | succ n ih =>
    have hn : max 2 n ≤ max 2 (n + 1) := by omega
    have hPrev : iteratedDeriv n (fun y => (b y)⁻¹) =
        fun y => (b y)⁻¹ ^ n * physicalEval b 1 (reciprocalExpansion n) y :=
      funext (fun y => ih (hb.of_le (by exact_mod_cast hn)) y)
    have hJets (j : ℕ) (hj : j ≤ max 1 n) :
        DifferentiableAt ℝ (iteratedDeriv j b) x := by
      have hj' : j < max 2 (n + 1) := by omega
      exact hb.differentiable_iteratedDeriv j (by exact_mod_cast hj') x
    have hb' : DifferentiableAt ℝ b x := by
      simpa only [iteratedDeriv_zero] using hJets 0 (Nat.zero_le _)
    have hEval := hasDerivAt_physicalEval (h := b) (z := x) 1 (le_max_left 1 n)
      (reciprocalExpansion_valid n) (hpos x) hJets
    have hderiv := (hasDerivAt_reciprocalPow hb' (hpos x) n).fun_mul hEval
    rw [iteratedDeriv_succ, hPrev, hderiv.deriv, physicalEval_reciprocalExpansion_succ, jet_one,
      pow_succ', div_eq_mul_inv]
    ring

end DropFormation.Manuscript.S05.WindowReciprocalJets
