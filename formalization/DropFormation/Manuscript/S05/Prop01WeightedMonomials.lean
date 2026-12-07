import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Weighted differentiation of the monomials in Proposition 5.1

The jet `a_j` has weight `j`. The force ratio and inverse normal factor
have weight zero. Differentiation raises the jet weight by one, with a
weight-three contribution when the derivative falls on the normal factor.
-/

namespace DropFormation.Manuscript.S05.Prop01WeightedMonomials

/-- A monomial in the force ratio, inverse normal factor, and normalized jets. -/
structure Monomial where
  coeff : ℚ
  forcePower : ℕ
  normalPower : ℕ
  jets : List ℕ

abbrev Expansion := List Monomial

def Monomial.eval (t : Monomial) (θ q : ℝ) (a : ℕ → ℝ) : ℝ :=
  (t.coeff : ℝ) * (θ ^ t.forcePower * (q ^ t.normalPower * (t.jets.map a).prod))

def evaluate (θ q : ℝ) (a : ℕ → ℝ) (p : Expansion) : ℝ :=
  (p.map fun t => t.eval θ q a).sum

/-- Minimum jet weight, maximum jet index, and affine force dependence. -/
def Valid (n m : ℕ) (p : Expansion) : Prop :=
  ∀ t ∈ p, n ≤ t.jets.sum ∧ t.forcePower ≤ 1 ∧
    ∀ j ∈ t.jets, 1 ≤ j ∧ j ≤ m

instance (n m : ℕ) (p : Expansion) : Decidable (Valid n m p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, n ≤ t.jets.sum ∧ t.forcePower ≤ 1 ∧
    ∀ j ∈ t.jets, 1 ≤ j ∧ j ≤ m))

private def differentiateJets : List ℕ → List (ℚ × List ℕ)
  | [] => []
  | j :: js =>
      (((j - 1 : ℕ) : ℚ), 1 :: j :: js) :: (1, (j + 1) :: js) ::
        (differentiateJets js).map fun p => (p.1, j :: p.2)

private def differentiateNormal (t : Monomial) : Expansion :=
  if t.normalPower = 0 then [] else
    [{ t with coeff := -(t.normalPower : ℚ) * t.coeff,
              normalPower := t.normalPower + 2, jets := 1 :: 2 :: t.jets }]

/-- The formal product rule for the three sorts of factors. -/
def differentiateMonomial (t : Monomial) : Expansion :=
  [{ t with coeff := -(t.forcePower : ℚ) * t.coeff, jets := 1 :: t.jets }] ++
  differentiateNormal t ++
  (differentiateJets t.jets).map (fun p => { t with coeff := t.coeff * p.1, jets := p.2 })

def differentiate (p : Expansion) : Expansion := p.flatMap differentiateMonomial

private theorem differentiateJets_shape {m : ℕ} (hm : 1 ≤ m) {js : List ℕ}
    (hj : ∀ j ∈ js, 1 ≤ j ∧ j ≤ m) {u : ℚ × List ℕ}
    (hu : u ∈ differentiateJets js) :
    u.2.sum = js.sum + 1 ∧ ∀ k ∈ u.2, 1 ≤ k ∧ k ≤ m + 1 := by
  induction js generalizing u with
  | nil => simp [differentiateJets] at hu
  | cons j js ih =>
    have hj₀ := hj j (by simp)
    have hjs : ∀ k ∈ js, 1 ≤ k ∧ k ≤ m := fun k hk => hj k (by simp [hk])
    simp only [differentiateJets, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨v, hv, rfl⟩
    · refine ⟨by simp [List.sum_cons, Nat.add_comm 1], ?_⟩
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · omega
      · omega
      · have := hjs k hk
        omega
    · refine ⟨by simp [List.sum_cons]; omega, ?_⟩
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · omega
      · have := hjs k hk
        omega
    · obtain ⟨hw, hv'⟩ := ih hjs hv
      refine ⟨by simp [List.sum_cons, hw, Nat.add_assoc], ?_⟩
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · omega
      · exact hv' k hk

/-- Each differentiation raises the lower bound on jet weight by one and
uses at most one additional jet index. -/
theorem differentiate_valid {n m : ℕ} {p : Expansion} (hm : 1 ≤ m)
    (hp : Valid n m p) : Valid (n + 1) (m + 1) (differentiate p) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨hweight, hforce, hjets⟩ := hp u hu
  simp only [differentiateMonomial, List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (rfl | hnormal) | ⟨r, hr, rfl⟩
  · refine ⟨by simp [List.sum_cons]; omega, hforce, ?_⟩
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · omega
    · have := hjets j hj
      omega
  · by_cases hzero : u.normalPower = 0
    · simp [differentiateNormal, hzero] at hnormal
    · simp only [differentiateNormal, hzero, ite_false, List.mem_singleton] at hnormal
      subst t
      refine ⟨by simp [List.sum_cons]; omega, hforce, ?_⟩
      intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · omega
      · omega
      · have := hjets j hj
        omega
  · obtain ⟨hrw, hrj⟩ := differentiateJets_shape hm hjets hr
    exact ⟨by simp [hrw]; omega, hforce, hrj⟩

/-- Without a normal factor, all formal derivatives increase the homogeneous
jet weight by exactly one. -/
theorem differentiate_exact_weight {n m : ℕ} {p : Expansion} (hm : 1 ≤ m)
    (hp : Valid n m p) (hWeight : ∀ t ∈ p, t.normalPower = 0 ∧ t.jets.sum = n) :
    ∀ t ∈ differentiate p, t.normalPower = 0 ∧ t.jets.sum = n + 1 := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨hNormal, hSum⟩ := hWeight u hu
  have hJets := (hp u hu).2.2
  have hEmpty : differentiateNormal u = [] := ite_eq_left hNormal
  simp [differentiateMonomial, hEmpty] at ht
  rcases ht with rfl | ⟨c, js, hv, rfl⟩
  · exact ⟨hNormal, by simp [List.sum_cons, hSum, Nat.add_comm]⟩
  · exact ⟨hNormal, (differentiateJets_shape hm hJets hv).1.trans (congrArg (· + 1) hSum)⟩

private def evalJetTerms (a : ℕ → ℝ) (p : List (ℚ × List ℕ)) : ℝ :=
  (p.map fun u => (u.1 : ℝ) * (u.2.map a).prod).sum

private theorem evalJetTerms_consJets (a : ℕ → ℝ) (j : ℕ) (p : List (ℚ × List ℕ)) :
    evalJetTerms a (p.map fun u => (u.1, j :: u.2)) = a j * evalJetTerms a p := by
  induction p with
  | nil => simp [evalJetTerms]
  | cons u p ih =>
    simp only [List.map_cons, evalJetTerms, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ring

private theorem evalJetDerivative_cons (a : ℕ → ℝ) (j : ℕ) (js : List ℕ) :
    evalJetTerms a (differentiateJets (j :: js)) =
      (((j - 1 : ℕ) : ℝ) * a 1 * a j + a (j + 1)) * (js.map a).prod +
        a j * evalJetTerms a (differentiateJets js) := by
  change (↑((j - 1 : ℕ) : ℚ) : ℝ) * (a 1 * (a j * (js.map a).prod)) +
    ((↑(1 : ℚ) : ℝ) * (a (j + 1) * (js.map a).prod) +
      evalJetTerms a ((differentiateJets js).map fun u => (u.1, j :: u.2))) = _
  rw [evalJetTerms_consJets]
  push_cast
  ring

private theorem hasDerivAt_jetProduct {r z : ℝ} (a : ℕ → ℝ → ℝ)
    {js : List ℕ}
    (ha : ∀ j ∈ js, HasDerivAt (a j)
      ((((j - 1 : ℕ) : ℝ) * a 1 z * a j z + a (j + 1) z) / r) z) :
    HasDerivAt (fun x => (js.map fun j => a j x).prod)
      (evalJetTerms (fun j => a j z) (differentiateJets js) / r) z := by
  induction js with
  | nil => simpa [evalJetTerms, differentiateJets] using hasDerivAt_const z (1 : ℝ)
  | cons j js ih =>
    have hTail := ih (fun i hi => ha i (by simp [hi]))
    have hProduct := (ha j (by simp)).fun_mul hTail
    refine hProduct.congr_deriv ?_
    rw [evalJetDerivative_cons]
    ring

private theorem hasDerivAt_forcePower {r z : ℝ} (θ : ℝ → ℝ) {b : ℝ}
    (hθ : HasDerivAt θ (-b * θ z / r) z) (p : ℕ) :
    HasDerivAt (fun x => θ x ^ p) (-(p : ℝ) * b * θ z ^ p / r) z := by
  cases p with
  | zero => simpa using hasDerivAt_const z (1 : ℝ)
  | succ p =>
    refine (hθ.fun_pow (p + 1)).congr_deriv ?_
    simp [pow_succ]
    ring

private theorem hasDerivAt_normalPower {r z : ℝ} (q : ℝ → ℝ) {b : ℝ}
    (hq : HasDerivAt q (-b * q z ^ 3 / r) z) (p : ℕ) :
    HasDerivAt (fun x => q x ^ p) (-(p : ℝ) * b * q z ^ (p + 2) / r) z := by
  cases p with
  | zero => simpa using hasDerivAt_const z (1 : ℝ)
  | succ p =>
    refine (hq.fun_pow (p + 1)).congr_deriv ?_
    simp [show p.succ + 2 = p + 3 by omega, pow_add]
    ring

private theorem evaluate_append (θ q : ℝ) (a : ℕ → ℝ) (p s : Expansion) :
    evaluate θ q a (p ++ s) = evaluate θ q a p + evaluate θ q a s := by
  simp [evaluate, List.map_append, List.sum_append]

private theorem evaluate_jetTerms (θ q : ℝ) (a : ℕ → ℝ) (t : Monomial)
    (p : List (ℚ × List ℕ)) :
    evaluate θ q a (p.map (fun u => { t with coeff := t.coeff * u.1, jets := u.2 })) =
      (t.coeff : ℝ) * (θ ^ t.forcePower * (q ^ t.normalPower * evalJetTerms a p)) := by
  induction p with
  | nil => simp [evaluate, evalJetTerms]
  | cons u p ih =>
    change ({ t with coeff := t.coeff * u.1, jets := u.2 } : Monomial).eval θ q a +
      evaluate θ q a (p.map _) = _
    rw [ih]
    simp [Monomial.eval, evalJetTerms]
    ring

private theorem evaluate_differentiateMonomial (θ q : ℝ) (a : ℕ → ℝ) (t : Monomial) :
    evaluate θ q a (differentiateMonomial t) =
      (t.coeff : ℝ) * (
        (-(t.forcePower : ℝ) * a 1 * θ ^ t.forcePower) *
          (q ^ t.normalPower * (t.jets.map a).prod) +
        θ ^ t.forcePower * ((-(t.normalPower : ℝ) * (a 1 * a 2) *
          q ^ (t.normalPower + 2)) * (t.jets.map a).prod +
          q ^ t.normalPower * evalJetTerms a (differentiateJets t.jets))) := by
  rw [differentiateMonomial, evaluate_append, evaluate_append, evaluate_jetTerms]
  by_cases hn : t.normalPower = 0
  · simp [differentiateNormal, hn, evaluate, Monomial.eval]
    ring
  · simp [differentiateNormal, hn, evaluate, Monomial.eval]
    ring

private theorem hasDerivAt_monomial {r z : ℝ} (θ q : ℝ → ℝ)
    (a : ℕ → ℝ → ℝ) (t : Monomial)
    (hθ : HasDerivAt θ (-a 1 z * θ z / r) z)
    (hq : HasDerivAt q (-(a 1 z * a 2 z) * q z ^ 3 / r) z)
    (ha : ∀ j ∈ t.jets, HasDerivAt (a j)
      ((((j - 1 : ℕ) : ℝ) * a 1 z * a j z + a (j + 1) z) / r) z) :
    HasDerivAt (fun x => t.eval (θ x) (q x) (fun j => a j x))
      (evaluate (θ z) (q z) (fun j => a j z) (differentiateMonomial t) / r) z := by
  have hInner := (hasDerivAt_forcePower θ hθ t.forcePower).fun_mul
    ((hasDerivAt_normalPower q hq t.normalPower).fun_mul (hasDerivAt_jetProduct a ha))
  have h := hInner.const_mul (t.coeff : ℝ)
  refine h.congr_deriv ?_
  rw [evaluate_differentiateMonomial]
  ring

/-- The derivative represented by the formal weighted product rule. Here
`r = h(z)` converts one ordinary derivative to a homogeneous derivative. -/
theorem hasDerivAt_evaluate {n m : ℕ} {r z : ℝ} (θ q : ℝ → ℝ)
    (a : ℕ → ℝ → ℝ) {p : Expansion} (hp : Valid n m p)
    (hθ : HasDerivAt θ (-a 1 z * θ z / r) z)
    (hq : HasDerivAt q (-(a 1 z * a 2 z) * q z ^ 3 / r) z)
    (ha : ∀ j, 1 ≤ j → j ≤ m → HasDerivAt (a j)
      ((((j - 1 : ℕ) : ℝ) * a 1 z * a j z + a (j + 1) z) / r) z) :
    HasDerivAt (fun x => evaluate (θ x) (q x) (fun j => a j x) p)
      (evaluate (θ z) (q z) (fun j => a j z) (differentiate p) / r) z := by
  induction p with
  | nil => simpa [differentiate, evaluate] using hasDerivAt_const z (0 : ℝ)
  | cons t p ih =>
    have ht := hp t (by simp)
    have hTail := ih (fun u hu => hp u (by simp [hu]))
    have hHead := hasDerivAt_monomial θ q a t hθ hq
      (fun j hj => ha j (ht.2.2 j hj).1 (ht.2.2 j hj).2)
    refine (hHead.fun_add hTail).congr_deriv ?_
    change _ = evaluate (θ z) (q z) (fun j => a j z)
      (differentiateMonomial t ++ differentiate p) / r
    rw [evaluate_append, add_div]

end DropFormation.Manuscript.S05.Prop01WeightedMonomials
