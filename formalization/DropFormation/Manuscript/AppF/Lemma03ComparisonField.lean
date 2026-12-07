import DropFormation.Definitions.Geometry
import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppB.WindowEnergy
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01StressDivergence
import DropFormation.Manuscript.S05.Prop01ComparisonRecursion
import DropFormation.Manuscript.S05.Prop01RadialProfiles
import DropFormation.Manuscript.S05.Prop01WeightedClosure

/-!
# The cubic comparison velocity and pressure for Lemma F.3

Evaluates the `M = 3` comparison expansion `Prop01ComparisonRecursion.comparison 3`
with exact normal factor on any `ContDiff ℝ 4` positive periodic radius profile
`b : ℝ → ℝ` and scaled tension `T`. Proves `ContDiff ℝ 2` regularity, exact
incompressibility, `O(2)` symmetry and zero swirl, quasi-periodicity with constant
axial drift, exact sectional force, and uniform pointwise residual and gradient
comparison bounds in terms of `gradedSize b`.
-/

namespace DropFormation.Manuscript.AppF.Lemma03ComparisonField

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ContDiff
open DropFormation.Manuscript.AppB.WindowEnergy
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
  (gradedSize gradedSize_nonneg jet naturalDistance windowDomain)
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open DropFormation.Manuscript.S05.Prop01ComparisonRecursion
open DropFormation.Manuscript.S05.Prop01JetIdentities (D_jet hasDerivAt_forceRatio jet_one jet_two)
open DropFormation.Manuscript.S05.Prop01RadialProfiles (comparisonMean comparisonMean_shift hasDerivAt_comparisonMean)

noncomputable section

/-- Extract the radial slice of degree `k` from an `Expansion`, dropping the radial power. -/
def coeffAt (k : ℕ) (p : Expansion) : Expansion :=
  (p.filter fun t => t.powers.radial == k).map fun t => ⟨{ t.powers with radial := 0 }, t.coeff⟩

/-- Exact normal factor `(1 + a₁²)^(-1/2)`. -/
def iota (a₁ : ℝ) : ℝ := (Real.sqrt (1 + a₁ ^ 2))⁻¹

/-- Difference between the exact normal factor and its quartic Taylor jet. -/
def iotaTail (a₁ : ℝ) : ℝ := iota a₁ - (1 - a₁ ^ 2 / 2 + 3 * a₁ ^ 4 / 8)

/-- Difference between `ι³` and its quartic Taylor jet. -/
def iotaCubedTail (a₁ : ℝ) : ℝ := iota a₁ ^ 3 - (1 - 3 * a₁ ^ 2 / 2 + 15 * a₁ ^ 4 / 8)

/-- Natural axial derivative of `iotaTail`. -/
def iotaTailD (a₁ a₂ : ℝ) : ℝ := a₁ * a₂ * (1 - 3 * a₁ ^ 2 / 2 - iota a₁ ^ 3)

/-- Sum of absolute values of coefficients of an `Expansion`. -/
def coeffMass : Expansion → ℝ
  | [] => 0
  | t :: p => |(t.coeff : ℝ)| + coeffMass p

theorem coeffMass_nonneg (p : Expansion) : 0 ≤ coeffMass p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih => exact add_nonneg (abs_nonneg _) ih

/-- Every monomial in `p` has `force ≤ 1` and jet orders inside `[1, maxJet]`. -/
def hasJetRange (maxJet : ℕ) (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.force ≤ 1 ∧ ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ maxJet

instance (maxJet : ℕ) (p : Expansion) : Decidable (hasJetRange maxJet p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.force ≤ 1 ∧ ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ maxJet))

private theorem coeffAt_mem_jetRange {k maxJet : ℕ} {p : Expansion} (hp : hasJetRange maxJet p) :
    hasJetRange maxJet (coeffAt k p) := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
  exact hp t (List.mem_filter.mp ht).1

/-- Evaluate a `radial = 0` expansion at `z` using jets of `b` and force ratio `T / b z`. -/
def evalZ (b : ℝ → ℝ) (T : ℝ) (p : Expansion) (z : ℝ) : ℝ :=
  evaluate 0 (T / b z) (fun j => jet b j z) p

theorem evalZ_eq_evaluate (b : ℝ → ℝ) (T : ℝ) (p : Expansion)
    (hp : ∀ t ∈ p, t.powers.radial = 0) (r z : ℝ) :
    evaluate r (T / b z) (fun j => jet b j z) p = evalZ b T p z := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have htr : t.powers.radial = 0 := hp t (by simp)
    have hp' : ∀ u ∈ p, u.powers.radial = 0 := fun u hu => hp u (by simp [hu])
    simp only [evalZ, evaluate, Term.eval, Powers.eval, htr, pow_zero]
    exact congrArg (_ + ·) (ih hp')

private theorem evalZ_zero_of_eq_nil {p : Expansion} (hp : p = []) (b : ℝ → ℝ) (T z : ℝ) :
    evalZ b T p z = 0 := by
  subst hp
  rfl

theorem evalZ_congr_diff {p q : Expansion}
    (hpq : collect (p ++ collect (q.map fun t => { t with coeff := -1 * t.coeff })) = [])
    (b : ℝ → ℝ) (T z : ℝ) :
    evalZ b T p z = evalZ b T q z := by
  have h := congrArg (evaluate 0 (T / b z) (fun j => jet b j z)) hpq
  rw [evaluate_collect] at h
  have happ : ∀ u v : Expansion,
      evaluate 0 (T / b z) (fun j => jet b j z) (u ++ v) =
        evaluate 0 (T / b z) (fun j => jet b j z) u +
          evaluate 0 (T / b z) (fun j => jet b j z) v := by
    intro u v
    induction u with
    | nil => simp [evaluate]
    | cons t u ih => simp [evaluate, ih, add_assoc]
  have hscale : ∀ u : Expansion,
      evaluate 0 (T / b z) (fun j => jet b j z)
        (collect (u.map fun t => { t with coeff := -1 * t.coeff })) =
        -(evaluate 0 (T / b z) (fun j => jet b j z) u) := by
    intro u
    rw [evaluate_collect]
    induction u with
    | nil => simp [evaluate]
    | cons t u ih =>
      simp only [List.map_cons, evaluate, Term.eval, Rat.cast_mul, Rat.cast_neg, Rat.cast_one] at ih ⊢
      linarith
  rw [happ, hscale] at h
  change evalZ b T p z + -(evalZ b T q z) = 0 at h
  linarith

/-- Structural decomposition of `comparison 3` into radial polynomial slices, verified by `decide +kernel`. -/
def compB : Expansion := (comparison 3).b
def compV0 : Expansion := coeffAt 0 (comparison 3).v
def compV2 : Expansion := coeffAt 2 (comparison 3).v
def compP0 : Expansion := coeffAt 0 (pressure iotaJet (comparison 3))
def compP2 : Expansion := coeffAt 2 (pressure iotaJet (comparison 3))
def compPC0 : Expansion := coeffAt 0 (comparison 3).pressureCorrection
def compPC2 : Expansion := coeffAt 2 (comparison 3).pressureCorrection
def compL0 : Expansion := coeffAt 1 (S05.Prop01ComparisonRecursion.radialVelocity (comparison 3))
def compL2 : Expansion := coeffAt 3 (S05.Prop01ComparisonRecursion.radialVelocity (comparison 3))
def compS0 : Expansion := coeffAt 0 (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))
def compS2 : Expansion := coeffAt 2 (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))

theorem compB_radial_zero : ∀ t ∈ compB, t.powers.radial = 0 := by decide +kernel
theorem compV0_radial_zero : ∀ t ∈ compV0, t.powers.radial = 0 := by decide +kernel
theorem compV2_radial_zero : ∀ t ∈ compV2, t.powers.radial = 0 := by decide +kernel
theorem compPC0_radial_zero : ∀ t ∈ compPC0, t.powers.radial = 0 := by decide +kernel
theorem compPC2_radial_zero : ∀ t ∈ compPC2, t.powers.radial = 0 := by decide +kernel
theorem compL0_radial_zero : ∀ t ∈ compL0, t.powers.radial = 0 := by decide +kernel
theorem compL2_radial_zero : ∀ t ∈ compL2, t.powers.radial = 0 := by decide +kernel
theorem compS0_radial_zero : ∀ t ∈ compS0, t.powers.radial = 0 := by decide +kernel
theorem compS2_radial_zero : ∀ t ∈ compS2, t.powers.radial = 0 := by decide +kernel

theorem compB_jetRange : hasJetRange 2 compB := by decide +kernel
theorem compV0_jetRange : hasJetRange 1 compV0 := by decide +kernel
theorem compV2_jetRange : hasJetRange 1 compV2 := by decide +kernel
theorem compPC0_jetRange : hasJetRange 2 compPC0 := by decide +kernel
theorem compPC2_jetRange : hasJetRange 2 compPC2 := by decide +kernel
theorem compL0_jetRange : hasJetRange 2 compL0 := by decide +kernel
theorem compL2_jetRange : hasJetRange 2 compL2 := by decide +kernel

private def insertJet' (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | j :: js => if n ≤ j then n :: j :: js else j :: insertJet' n js

private def sortJets' : List ℕ → List ℕ
  | [] => []
  | j :: js => insertJet' j (sortJets' js)

def addE (p q : Expansion) : Expansion := collect (p ++ q)
def scaleE (c : ℚ) (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with coeff := c * t.coeff })
def subE (p q : Expansion) : Expansion := addE p (scaleE (-1) q)
def mulE (p q : Expansion) : Expansion :=
  collect (p.flatMap fun t => q.map fun u =>
    ⟨⟨t.powers.radial + u.powers.radial, t.powers.force + u.powers.force,
      sortJets' (t.powers.jets ++ u.powers.jets)⟩, t.coeff * u.coeff⟩)
def jetE (n : ℕ) : Expansion := [⟨⟨0, 0, [n]⟩, 1⟩]
def wallE (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with powers := { t.powers with radial := 0 } })
def rhoE (n : ℕ) : Expansion := [⟨⟨n, 0, []⟩, 1⟩]

/-- Axial traction residual polynomial at the wall (`r = b z`). -/
def axialTraction (A : Comparison) : Expansion :=
  let L := S05.Prop01ComparisonRecursion.radialVelocity A
  let stressZ := subE (addE (axial 0 L) (radialDerivative A.v))
    (mulE (jetE 1) (subE (scaleE 2 (S05.Prop01ComparisonRecursion.axialStrain A)) (pressure iotaJet A)))
  subE (wallE stressZ) (mulE (jetE 1) (subE iotaJet (mulE (jetE 2) iotaCubedJet)))

theorem compB_eq : subE (comparison 3).b compB = [] := by decide +kernel
theorem compV_eq : subE (comparison 3).v (addE compV0 (mulE (rhoE 2) compV2)) = [] := by decide +kernel
theorem compPC_eq : subE (comparison 3).pressureCorrection (addE compPC0 (mulE (rhoE 2) compPC2)) = [] := by decide +kernel
theorem compL_eq : subE (S05.Prop01ComparisonRecursion.radialVelocity (comparison 3))
    (addE (mulE (rhoE 1) compL0) (mulE (rhoE 3) compL2)) = [] := by decide +kernel
theorem compS_eq : subE (S05.Prop01ComparisonRecursion.axialStrain (comparison 3)) (addE compS0 (mulE (rhoE 2) compS2)) = [] := by decide +kernel
theorem compP_eq : subE (pressure iotaJet (comparison 3)) (addE compP0 (mulE (rhoE 2) compP2)) = [] := by decide +kernel

theorem axialTraction_cubic : vanishesBelow 3 (axialTraction (comparison 3)) := by decide +kernel
theorem axialTraction_jetRange : hasJetRange 3 (axialTraction (comparison 3)) := by decide +kernel
theorem radialMomentum_jetRange : hasJetRange 4 (radialMomentum (comparison 3)) := by decide +kernel
theorem axialMomentum_jetRange : hasJetRange 3 (axialMomentum (comparison 3)) := by decide +kernel
theorem radialTraction_jetRange : hasJetRange 3 (radialTraction (comparison 3)) := by decide +kernel

theorem div_id0 : addE (scaleE 2 compL0) (addE compB (axial 0 compV0)) = [] := by decide +kernel
theorem div_id2 : addE (scaleE 4 compL2) (axial (-2) compV2) = [] := by decide +kernel
theorem radMom_slice1 : subE (coeffAt 1 (radialMomentum (comparison 3)))
    (subE (addE (scaleE 8 compL2) (axial (-2) (axial (-1) compL0))) (scaleE 2 compP2)) = [] := by decide +kernel
theorem radMom_slice3 : subE (coeffAt 3 (radialMomentum (comparison 3)))
    (axial (-4) (axial (-3) compL2)) = [] := by decide +kernel
theorem radMom_only_13 : subE (radialMomentum (comparison 3))
    (addE (mulE (rhoE 1) (coeffAt 1 (radialMomentum (comparison 3))))
          (mulE (rhoE 3) (coeffAt 3 (radialMomentum (comparison 3))))) = [] := by decide +kernel
theorem axMom_slice0 : subE (coeffAt 0 (axialMomentum (comparison 3)))
    (addE (scaleE 4 compV2) (axial (-1) (subE compS0 compP0))) = [] := by decide +kernel
theorem axMom_slice2 : subE (coeffAt 2 (axialMomentum (comparison 3)))
    (axial (-3) (subE compS2 compP2)) = [] := by decide +kernel
theorem axMom_only_02 : subE (axialMomentum (comparison 3))
    (addE (coeffAt 0 (axialMomentum (comparison 3)))
          (mulE (rhoE 2) (coeffAt 2 (axialMomentum (comparison 3))))) = [] := by decide +kernel
theorem compP0_eq : subE compP0
    (addE (subE (addE (scaleE 2 (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))))
      (scaleE 2 iotaJet)) [⟨⟨0, 1, []⟩, 1⟩]) compPC0) = [] := by decide +kernel
theorem compP2_eq : subE compP2 compPC2 = [] := by decide +kernel
theorem radTract_only_0 : subE (radialTraction (comparison 3)) (coeffAt 0 (radialTraction (comparison 3))) = [] := by decide +kernel
theorem radTract_slice0 : subE (coeffAt 0 (radialTraction (comparison 3)))
    (addE (subE (subE (addE (scaleE 2 compL0) (scaleE 6 compL2)) (addE compP0 compP2))
                (mulE (jetE 1) (addE (addE (axial (-1) compL0) (axial (-3) compL2)) (scaleE 2 compV2))))
          (subE iotaJet (mulE (jetE 2) iotaCubedJet))) = [] := by decide +kernel
theorem axTract_slice0 : subE (axialTraction (comparison 3))
    (subE (subE (addE (addE (axial (-1) compL0) (axial (-3) compL2)) (scaleE 2 compV2))
                (mulE (jetE 1) (subE (scaleE 2 (addE compS0 compS2)) (addE compP0 compP2))))
          (mulE (jetE 1) (subE iotaJet (mulE (jetE 2) iotaCubedJet)))) = [] := by decide +kernel
theorem compS0_eq : subE compS0 (addE compB (axial 0 compV0)) = [] := by decide +kernel
theorem compS2_eq : subE compS2 (axial (-2) compV2) = [] := by decide +kernel
theorem compS0_add_half_compS2 :
    subE (addE compS0 (scaleE (1 / 2) compS2))
      (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) = [] := by
  decide +kernel
theorem compPC0_add_half_compPC2 :
    addE compPC0 (scaleE (1 / 2) compPC2) = [] := by decide +kernel

theorem compS0_jetRange : hasJetRange 2 compS0 := by decide +kernel
theorem compS2_jetRange : hasJetRange 2 compS2 := by decide +kernel
theorem compP0_jetRange : hasJetRange 2 compP0 := by decide +kernel
theorem compP2_jetRange : hasJetRange 2 compP2 := by decide +kernel
theorem compB_jetRange3 : hasJetRange 3 compB := by decide +kernel
theorem compL0_ax_jetRange : hasJetRange 3 (axial (-1) compL0) := by decide +kernel
theorem compL2_ax_jetRange : hasJetRange 3 (axial (-3) compL2) := by decide +kernel
theorem compS0_ax_jetRange : hasJetRange 3 compS0 := by decide +kernel
theorem compS2_ax_jetRange : hasJetRange 3 compS2 := by decide +kernel
theorem compP0_ax_jetRange : hasJetRange 3 compP0 := by decide +kernel
theorem compP2_ax_jetRange : hasJetRange 3 compP2 := by decide +kernel

private theorem compL0_ax_rad : ∀ t ∈ axial (-1) compL0, t.powers.radial = 0 := by decide +kernel
private theorem compL2_ax_rad : ∀ t ∈ axial (-3) compL2, t.powers.radial = 0 := by decide +kernel
private theorem compP0_rad : ∀ t ∈ compP0, t.powers.radial = 0 := by decide +kernel
private theorem compP2_rad : ∀ t ∈ compP2, t.powers.radial = 0 := by decide +kernel

private theorem jet_eq (b : ℝ → ℝ) (j : ℕ) (z : ℝ) :
    jet b j z = S05.Prop01JetIdentities.jet b j z := rfl

private theorem contDiff_iteratedDeriv_add {b : ℝ → ℝ} {m j : ℕ} (hb : ContDiff ℝ (m + j) b) :
    ContDiff ℝ m (iteratedDeriv j b) := by
  induction j generalizing m with
  | zero => simpa using hb
  | succ j ih =>
    have hb' : ContDiff ℝ ((m + 1) + j) b := by
      refine hb.of_le ?_
      norm_cast
      omega
    have h1 : ContDiff ℝ (m + 1) (iteratedDeriv j b) := ih hb'
    have h2 : ContDiff ℝ m (deriv (iteratedDeriv j b)) := (contDiff_succ_iff_deriv.mp h1).2.2
    simpa only [iteratedDeriv_succ] using h2

private theorem contDiff_deriv_of_succ {b : ℝ → ℝ} {m : ℕ} (hb : ContDiff ℝ (m + 1) b) :
    ContDiff ℝ m (deriv b) :=
  (contDiff_succ_iff_deriv.mp hb).2.2

/-- Continuity and smoothness of `evalZ`. -/
theorem contDiff_jet {b : ℝ → ℝ} {m j : ℕ} (hb : ContDiff ℝ (m + j) b) (_hj : 1 ≤ j) :
    ContDiff ℝ m (fun z => jet b j z) := by
  unfold jet
  have h0 : ContDiff ℝ m b := hb.of_le (by exact_mod_cast Nat.le_add_right m j)
  have h1 : ContDiff ℝ m (iteratedDeriv j b) := contDiff_iteratedDeriv_add hb
  exact (h0.pow (j - 1)).mul h1

theorem contDiff_evalZ {b : ℝ → ℝ} {T : ℝ} {p : Expansion} {m maxJet : ℕ}
    (hb : ContDiff ℝ (m + maxJet) b) (hpos : ∀ z, 0 < b z) (hp : hasJetRange maxJet p) :
    ContDiff ℝ m (evalZ b T p) := by
  unfold evalZ
  induction p with
  | nil => simpa [evaluate] using contDiff_const
  | cons t p ih =>
    have ht := hp t (by simp)
    have hp' : hasJetRange maxJet p := fun u hu => hp u (by simp [hu])
    simp only [evaluate, Term.eval, Powers.eval]
    have hForce : ContDiff ℝ m (fun z => (T / b z) ^ t.powers.force) :=
      ((contDiff_const.div (hb.of_le (by exact_mod_cast Nat.le_add_right m maxJet))
        (fun z => (hpos z).ne')).pow t.powers.force)
    have hJets : ContDiff ℝ m (fun z => (t.powers.jets.map (fun j => jet b j z)).prod) := by
      have hlist : ∀ js : List ℕ, (∀ j ∈ js, 1 ≤ j ∧ j ≤ maxJet) →
          ContDiff ℝ m (fun z => (js.map (fun j => jet b j z)).prod) := by
        intro js hjs
        induction js with
        | nil => simpa using contDiff_const
        | cons j js ihj =>
          have hj := hjs j (by simp)
          have hjb : ContDiff ℝ (m + j) b := hb.of_le (by exact_mod_cast Nat.add_le_add_left hj.2 m)
          simpa using (contDiff_jet hjb hj.1).mul (ihj fun k hk => hjs k (by simp [hk]))
      exact hlist t.powers.jets ht.2
    have hTerm : ContDiff ℝ m (fun z => (t.coeff : ℝ) * (0 ^ t.powers.radial *
        (T / b z) ^ t.powers.force * (t.powers.jets.map (fun j => jet b j z)).prod)) :=
      contDiff_const.mul ((contDiff_const.mul hForce).mul hJets)
    simpa [add_comm] using hTerm.add (ih hp')

private def ofComparison (t : Term) : S05.Prop01WeightedMonomials.Monomial :=
  ⟨t.coeff, t.powers.force, 0, t.powers.jets⟩

private def toComp (m : S05.Prop01WeightedMonomials.Monomial) : Term :=
  ⟨⟨0, m.forcePower, sortJets' m.jets⟩, m.coeff⟩

private theorem prod_insertJet' (f : ℕ → ℝ) (n : ℕ) (js : List ℕ) :
    ((insertJet' n js).map f).prod = f n * (js.map f).prod := by
  induction js with
  | nil => simp [insertJet']
  | cons j js ih =>
    by_cases h : n ≤ j
    · simp [insertJet', h, List.prod_cons]
    · simp only [insertJet', ite_eq_right h, List.map_cons, List.prod_cons, ih]
      ring

private theorem prod_sortJets' (f : ℕ → ℝ) (js : List ℕ) :
    ((sortJets' js).map f).prod = (js.map f).prod := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [sortJets', prod_insertJet', ih]

private theorem evalZ_ofComparison_eq (b : ℝ → ℝ) (T z : ℝ) (p : Expansion)
    (hr : ∀ t ∈ p, t.powers.radial = 0) :
    S05.Prop01WeightedEvaluation.physicalEval b T (p.map ofComparison) z = evalZ b T p z := by
  unfold S05.Prop01WeightedEvaluation.physicalEval evalZ S05.Prop01WeightedMonomials.evaluate
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have htr := hr t (by simp)
    have ih' := ih (fun u hu => hr u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons, evaluate, S05.Prop01WeightedMonomials.Monomial.eval,
      ofComparison, Term.eval, Powers.eval, htr, pow_zero, one_mul,
      S05.Prop01JetIdentities.forceRatio, ← jet_eq] at ih' ⊢
    rw [ih']

private theorem evalZ_toComp_eq (b : ℝ → ℝ) (T z : ℝ) (q : S05.Prop01WeightedMonomials.Expansion)
    (hq : ∀ m ∈ q, m.normalPower = 0) :
    evalZ b T (q.map toComp) z = S05.Prop01WeightedEvaluation.physicalEval b T q z := by
  unfold S05.Prop01WeightedEvaluation.physicalEval evalZ S05.Prop01WeightedMonomials.evaluate
  induction q with
  | nil => simp [evaluate]
  | cons m q ih =>
    have hm := hq m (by simp)
    have ih' := ih (fun u hu => hq u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons, evaluate, Term.eval, Powers.eval, toComp, pow_zero,
      one_mul, prod_sortJets', S05.Prop01WeightedMonomials.Monomial.eval, hm,
      S05.Prop01JetIdentities.forceRatio, ← jet_eq] at ih' ⊢
    rw [ih']

private theorem differentiate_normalZero {maxJet : ℕ} (hm : 1 ≤ maxJet)
    (q : S05.Prop01WeightedMonomials.Expansion)
    (hValid : S05.Prop01WeightedMonomials.Valid 0 maxJet q)
    (hq : ∀ m ∈ q, m.normalPower = 0) :
    ∀ m ∈ S05.Prop01WeightedMonomials.differentiate q, m.normalPower = 0 := by
  intro m hm'
  obtain ⟨u, hu, hm_u⟩ := List.mem_flatMap.mp hm'
  have hu0 : u.normalPower = 0 := hq u hu
  have hValid_u : S05.Prop01WeightedMonomials.Valid u.jets.sum maxJet [u] := by
    intro v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    have huv := hValid u hu
    exact ⟨le_rfl, huv.2.1, huv.2.2⟩
  have hW_u : ∀ v ∈ [u], v.normalPower = 0 ∧ v.jets.sum = u.jets.sum := by
    intro v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact ⟨hu0, rfl⟩
  have hm_sing : m ∈ S05.Prop01WeightedMonomials.differentiate [u] := by
    simpa [S05.Prop01WeightedMonomials.differentiate] using hm_u
  exact (S05.Prop01WeightedMonomials.differentiate_exact_weight hm hValid_u hW_u m hm_sing).1

theorem hasDerivAt_evalZ_of_match {b : ℝ → ℝ} {T : ℝ} {p : Expansion} {maxJet : ℕ}
    (hm : 1 ≤ maxJet) (hb : ContDiff ℝ (maxJet + 1) b) (hpos : ∀ z, 0 < b z)
    (hp : hasJetRange maxJet p) (hr : ∀ t ∈ p, t.powers.radial = 0)
    (hmatch : subE (axialJetDerivative p)
      ((S05.Prop01WeightedMonomials.differentiate (p.map ofComparison)).map toComp) = [])
    (z : ℝ) :
    HasDerivAt (evalZ b T p) (evalZ b T (axialJetDerivative p) z / b z) z := by
  have hValid : S05.Prop01WeightedMonomials.Valid 0 maxJet (p.map ofComparison) := by
    intro m hm'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm'
    exact ⟨Nat.zero_le _, hp t ht⟩
  have hDiff : ∀ j ≤ maxJet, DifferentiableAt ℝ (iteratedDeriv j b) z := by
    intro j hj
    have hb_le : ContDiff ℝ (1 + j : ℕ) b := by
      refine hb.of_le ?_
      norm_cast
      omega
    have hc : ContDiff ℝ 1 (iteratedDeriv j b) := contDiff_iteratedDeriv_add hb_le
    exact hc.differentiable one_ne_zero z
  have hd := S05.Prop01WeightedEvaluation.hasDerivAt_physicalEval (h := b) (z := z) T hm hValid
    (hpos z).ne' hDiff
  have hFun : S05.Prop01WeightedEvaluation.physicalEval b T (p.map ofComparison) = evalZ b T p := by
    funext y
    exact evalZ_ofComparison_eq b T y p hr
  have hDeriv : S05.Prop01WeightedEvaluation.physicalEval b T
      (S05.Prop01WeightedMonomials.differentiate (p.map ofComparison)) z =
      evalZ b T (axialJetDerivative p) z := by
    have h0 : ∀ m ∈ p.map ofComparison, m.normalPower = 0 := by
      intro m hm'
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm'
      rfl
    rw [← evalZ_toComp_eq b T z _ (differentiate_normalZero hm _ hValid h0)]
    exact (evalZ_congr_diff hmatch b T z).symm
  rw [hFun, hDeriv] at hd
  exact hd

theorem evalZ_addE (b : ℝ → ℝ) (T z : ℝ) (p q : Expansion) :
    evalZ b T (addE p q) z = evalZ b T p z + evalZ b T q z := by
  unfold evalZ addE
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih => simp only [List.cons_append, evaluate, ih, add_assoc]

theorem evalZ_scaleE (b : ℝ → ℝ) (T z : ℝ) (c : ℚ) (p : Expansion) :
    evalZ b T (scaleE c p) z = (c : ℝ) * evalZ b T p z := by
  unfold evalZ scaleE
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    simp only [List.map_cons, evaluate, ih, Term.eval, Rat.cast_mul]
    ring

theorem evalZ_subE (b : ℝ → ℝ) (T z : ℝ) (p q : Expansion) :
    evalZ b T (subE p q) z = evalZ b T p z - evalZ b T q z := by
  rw [subE, evalZ_addE, evalZ_scaleE]
  ring

private def scaleAxDeriv (k : ℕ) (p : Expansion) : Expansion :=
  p.map fun t => ⟨{ t.powers with jets := insertJet' 1 t.powers.jets }, (-(k : ℚ)) * t.coeff⟩

private theorem evalZ_scaleAxDeriv (b : ℝ → ℝ) (T z : ℝ) (k : ℕ) (p : Expansion)
    (hr : ∀ t ∈ p, t.powers.radial = 0) :
    evalZ b T (scaleAxDeriv k p) z = -(k : ℝ) * deriv b z * evalZ b T p z := by
  unfold evalZ scaleAxDeriv
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have htr := hr t (by simp)
    have ih' := ih (fun u hu => hr u (by simp [hu]))
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, htr, pow_zero, one_mul,
      prod_insertJet', Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast, jet_eq, jet_one] at ih' ⊢
    rw [ih']
    ring

theorem hasDerivAt_evalZ_div_pow_of_match {b : ℝ → ℝ} {T : ℝ} {p : Expansion} {maxJet k : ℕ}
    (hm : 1 ≤ maxJet) (hb : ContDiff ℝ (maxJet + 1) b) (hpos : ∀ z, 0 < b z)
    (hp : hasJetRange maxJet p) (hr : ∀ t ∈ p, t.powers.radial = 0)
    (hmatch : subE (axialJetDerivative p)
      ((S05.Prop01WeightedMonomials.differentiate (p.map ofComparison)).map toComp) = [])
    (hax : subE (axial (-(k : ℚ)) p) (addE (axialJetDerivative p) (scaleAxDeriv k p)) = [])
    (z : ℝ) :
    HasDerivAt (fun y => evalZ b T p y / b y ^ k)
      (evalZ b T (axial (-(k : ℚ)) p) z / b z ^ (k + 1)) z := by
  have hF := hasDerivAt_evalZ_of_match (T := T) hm hb hpos hp hr hmatch z
  have hb1 : DifferentiableAt ℝ b z :=
    (hb.differentiable (by norm_cast)) z
  have hPow : HasDerivAt (fun y => b y ^ k) ((k : ℝ) * b z ^ (k - 1) * deriv b z) z := by
    simpa using hb1.hasDerivAt.fun_pow k
  have hDiv := hF.fun_div hPow (pow_ne_zero k (hpos z).ne')
  have hEq : evalZ b T (axial (-(k : ℚ)) p) z =
      evalZ b T (axialJetDerivative p) z - (k : ℝ) * deriv b z * evalZ b T p z := by
    rw [evalZ_congr_diff hax b T z, evalZ_addE, evalZ_scaleAxDeriv b T z k p hr]
    ring
  rw [hEq]
  refine hDiv.congr_deriv ?_
  have hbne : b z ≠ 0 := (hpos z).ne'
  cases k with
  | zero =>
    simp
  | succ m =>
    have hpow1 : b z ^ (m + 1) ≠ 0 := pow_ne_zero _ hbne
    have hpow2 : (b z ^ (m + 1)) ^ 2 ≠ 0 := pow_ne_zero _ hpow1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hbne, hpow1, hpow2]
    ring

/-! ### Concrete derivative matchers for `comparison 3` -/

theorem compL0_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compL0 y / b y)
      (evalZ b T (axial (-1) compL0) z / b z ^ 2) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compL0) (maxJet := 2) (k := 1)
    (by decide) (hb.of_le (by norm_num)) hpos compL0_jetRange compL0_radial_zero
    (by decide +kernel) (by decide +kernel) z

theorem compL0_ax_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T (axial (-1) compL0) y / b y ^ 2)
      (evalZ b T (axial (-2) (axial (-1) compL0)) z / b z ^ 3) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := axial (-1) compL0)
    (maxJet := 3) (k := 2) (by decide) hb hpos compL0_ax_jetRange compL0_ax_rad
    (by decide +kernel) (by decide +kernel) z

theorem compL2_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compL2 y / b y ^ 3)
      (evalZ b T (axial (-3) compL2) z / b z ^ 4) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compL2) (maxJet := 2) (k := 3)
    (by decide) (hb.of_le (by norm_num)) hpos compL2_jetRange compL2_radial_zero
    (by decide +kernel) (by decide +kernel) z

theorem compL2_ax_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T (axial (-3) compL2) y / b y ^ 4)
      (evalZ b T (axial (-4) (axial (-3) compL2)) z / b z ^ 5) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := axial (-3) compL2)
    (maxJet := 3) (k := 4) (by decide) hb hpos compL2_ax_jetRange compL2_ax_rad
    (by decide +kernel) (by decide +kernel) z

theorem compV0_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (evalZ b T compV0) (evalZ b T (axial 0 compV0) z / b z) z := by
  have h := hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compV0) (maxJet := 1) (k := 0)
    (by decide) (hb.of_le (by norm_num)) hpos compV0_jetRange compV0_radial_zero
    (by decide +kernel) (by decide +kernel) z
  simpa only [Nat.cast_zero, neg_zero, pow_zero, div_one, zero_add, pow_one] using h

theorem compV2_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compV2 y / b y ^ 2)
      (evalZ b T (axial (-2) compV2) z / b z ^ 3) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compV2) (maxJet := 1) (k := 2)
    (by decide) (hb.of_le (by norm_num)) hpos compV2_jetRange compV2_radial_zero
    (by decide +kernel) (by decide +kernel) z

theorem compS0_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compS0 y / b y)
      (evalZ b T (axial (-1) compS0) z / b z ^ 2) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compS0) (maxJet := 2) (k := 1)
    (by decide) (hb.of_le (by norm_num)) hpos compS0_jetRange compS0_radial_zero
    (by decide +kernel) (by decide +kernel) z

theorem compS2_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compS2 y / b y ^ 3)
      (evalZ b T (axial (-3) compS2) z / b z ^ 4) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compS2) (maxJet := 2) (k := 3)
    (by decide) (hb.of_le (by norm_num)) hpos compS2_jetRange compS2_radial_zero
    (by decide +kernel) (by decide +kernel) z

theorem compP0_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compP0 y / b y)
      (evalZ b T (axial (-1) compP0) z / b z ^ 2) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compP0) (maxJet := 2) (k := 1)
    (by decide) (hb.of_le (by norm_num)) hpos compP0_jetRange compP0_rad
    (by decide +kernel) (by decide +kernel) z

theorem compP2_hasDeriv {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => evalZ b T compP2 y / b y ^ 3)
      (evalZ b T (axial (-3) compP2) z / b z ^ 4) z := by
  simpa using hasDerivAt_evalZ_div_pow_of_match (b := b) (T := T) (p := compP2) (maxJet := 2) (k := 3)
    (by decide) (hb.of_le (by norm_num)) hpos compP2_jetRange compP2_rad
    (by decide +kernel) (by decide +kernel) z

/-- `compV0 + comparisonMean` axial derivative equals `compS0 / b = -2 * compL0 / b`. -/
theorem hasDerivAt_compC0 {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => comparisonMean b (evalZ b T compB) y + evalZ b T compV0 y)
      (evalZ b T compS0 z / b z) z := by
  have hcB := contDiff_evalZ (b := b) (T := T) (m := 2) (hb.of_le (by norm_num)) hpos compB_jetRange
  have hM := hasDerivAt_comparisonMean (hb.continuous) hcB.continuous hpos z
  have hV := compV0_hasDeriv T hb hpos z
  refine (hM.add hV).congr_deriv ?_
  rw [← add_div, ← evalZ_addE, ← evalZ_congr_diff compS0_eq]

theorem contDiff_iota_deriv {b : ℝ → ℝ} {m : ℕ} (hb : ContDiff ℝ (m + 1) b) :
    ContDiff ℝ m (fun z => iota (deriv b z)) := by
  have hd : ContDiff ℝ m (deriv b) := contDiff_deriv_of_succ hb
  have hs : ContDiff ℝ m (fun z => 1 + deriv b z ^ 2) := contDiff_const.add (hd.pow 2)
  exact (hs.sqrt fun z => by positivity).inv fun z => (Real.sqrt_pos.mpr (by positivity)).ne'

theorem hasDerivAt_iotaTail_div {b : ℝ → ℝ} (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (z : ℝ) :
    HasDerivAt (fun y => iotaTail (deriv b y) / b y)
      ((iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z)) / b z ^ 2) z := by
  have hb1 : DifferentiableAt ℝ b z := (hb.differentiable (by norm_num)) z
  have hd : DifferentiableAt ℝ (deriv b) z :=
    (contDiff_deriv_of_succ (m := 1) (hb.of_le (by norm_num))).differentiable one_ne_zero z
  have hsq : HasDerivAt (fun y => 1 + deriv b y ^ 2) (2 * deriv b z * deriv (deriv b) z) z := by
    have := (hasDerivAt_const z (1 : ℝ)).add (hd.hasDerivAt.pow 2)
    refine this.congr_deriv ?_
    simp [Nat.add_one_sub_one]
  have hsqrt : HasDerivAt (fun y => Real.sqrt (1 + deriv b y ^ 2))
      ((2 * deriv b z * deriv (deriv b) z) / (2 * Real.sqrt (1 + deriv b z ^ 2))) z :=
    hsq.sqrt (by positivity)
  have hiota : HasDerivAt (fun y => iota (deriv b y))
      (-(deriv b z * deriv (deriv b) z * iota (deriv b z) ^ 3)) z := by
    have hinv := hsqrt.inv (Real.sqrt_pos.mpr (by positivity)).ne'
    refine hinv.congr_deriv ?_
    have hne : Real.sqrt (1 + deriv b z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    unfold iota
    field_simp [hne]
  have hpoly : HasDerivAt (fun y => 1 - deriv b y ^ 2 / 2 + 3 * deriv b y ^ 4 / 8)
      (deriv (deriv b) z * (-deriv b z + 3 / 2 * deriv b z ^ 3)) z := by
    have h := ((hasDerivAt_const z (1 : ℝ)).sub ((hd.hasDerivAt.pow 2).div_const 2)).add
      (((hd.hasDerivAt.pow 4).const_mul 3).div_const 8)
    refine h.congr_deriv ?_
    simp [Nat.add_one_sub_one]
    ring
  have htail : HasDerivAt (fun y => iotaTail (deriv b y))
      (iotaTailD (jet b 1 z) (jet b 2 z) / b z) z := by
    refine (hiota.sub hpoly).congr_deriv ?_
    rw [jet_eq, jet_one, jet_eq, jet_two, iotaTailD]
    have hbz : b z ≠ 0 := (hpos z).ne'
    field_simp [hbz]
    ring
  refine (htail.div hb1.hasDerivAt (hpos z).ne').congr_deriv ?_
  rw [jet_eq, jet_one]
  have hbz : b z ≠ 0 := (hpos z).ne'
  field_simp [hbz]

theorem evalZ_iotaJet_eq (b : ℝ → ℝ) (T z : ℝ) :
    evalZ b T iotaJet z = 1 - deriv b z ^ 2 / 2 + 3 * deriv b z ^ 4 / 8 := by
  have h : iotaJet = [⟨⟨0, 0, [1, 1, 1, 1]⟩, 3 / 8⟩, ⟨⟨0, 0, []⟩, 1⟩, ⟨⟨0, 0, [1, 1]⟩, -1 / 2⟩] := by
    decide +kernel
  rw [evalZ, h]
  norm_num [evaluate, Term.eval, Powers.eval, jet_eq, jet_one]
  ring

/-- Cubic comparison velocity `u_a` in frame coordinates. -/
def compVelocity (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  let z := x 2
  let bz := b z
  let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
  let urCoeff := (evalZ b T compL0 z + evalZ b T compL2 z * s) / bz
  let uz := comparisonMean b (evalZ b T compB) z + evalZ b T compV0 z + evalZ b T compV2 z * s
  WithLp.toLp 2 ![x 0 * urCoeff, x 1 * urCoeff, uz]

/-- Cubic comparison pressure `p_a` with exact capillary factor `iota`. -/
def compPressure (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : ℝ :=
  let z := x 2
  let bz := b z
  let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
  let pmean := 2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z +
    2 * iota (deriv b z) - T / bz
  (pmean + evalZ b T compPC0 z + evalZ b T compPC2 z * s) / bz

private abbrev coordProj (i : Fin 3) : Cartesian →L[ℝ] ℝ :=
  EuclideanSpace.proj i

theorem compPressure_coeff0_eq (b : ℝ → ℝ) (T z : ℝ) :
    (2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z +
        2 * iota (deriv b z) - T / b z + evalZ b T compPC0 z) / b z =
      evalZ b T compP0 z / b z + 2 * iotaTail (deriv b z) / b z := by
  have hP : evalZ b T compP0 z =
      2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z +
        2 * evalZ b T iotaJet z - T / b z + evalZ b T compPC0 z := by
    rw [evalZ_congr_diff compP0_eq b T z]
    simp only [evalZ_addE, evalZ_subE, evalZ_scaleE]
    have hF : evalZ b T [⟨⟨0, 0 + 1, []⟩, 1⟩] z = T / b z := by
      simp [evalZ, evaluate, Term.eval, Powers.eval]
    change _ = _
    rw [hF]
    norm_num
  rw [hP, evalZ_iotaJet_eq, iotaTail]
  ring

theorem contDiff_compVelocity {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) :
    ContDiff ℝ 2 (compVelocity b T) := by
  have hb2 : ContDiff ℝ 2 b := hb.of_le (by norm_num)
  have hL0 : ContDiff ℝ 2 (evalZ b T compL0) := contDiff_evalZ (m := 2) (maxJet := 2) hb hpos compL0_jetRange
  have hL2 : ContDiff ℝ 2 (evalZ b T compL2) := contDiff_evalZ (m := 2) (maxJet := 2) hb hpos compL2_jetRange
  have hB : ContDiff ℝ 2 (evalZ b T compB) := contDiff_evalZ (m := 2) (maxJet := 2) hb hpos compB_jetRange
  have hV0 : ContDiff ℝ 2 (evalZ b T compV0) :=
    contDiff_evalZ (m := 2) (maxJet := 1) (hb.of_le (by norm_num)) hpos compV0_jetRange
  have hV2 : ContDiff ℝ 2 (evalZ b T compV2) :=
    contDiff_evalZ (m := 2) (maxJet := 1) (hb.of_le (by norm_num)) hpos compV2_jetRange
  have ha₀ : ContDiff ℝ 2 (fun z => evalZ b T compL0 z / b z) :=
    hL0.div hb2 (fun z => (hpos z).ne')
  have ha₂ : ContDiff ℝ 2 (fun z => evalZ b T compL2 z / b z ^ 3) :=
    hL2.div (hb2.pow 3) (fun z => pow_ne_zero 3 (hpos z).ne')
  have hc₂ : ContDiff ℝ 2 (fun z => evalZ b T compV2 z / b z ^ 2) :=
    hV2.div (hb2.pow 2) (fun z => pow_ne_zero 2 (hpos z).ne')
  have hMeanDeriv : ContDiff ℝ 2 (fun z => evalZ b T compB z / b z) :=
    hB.div hb2 (fun z => (hpos z).ne')
  have hc0Mean : ContDiff ℝ 2 (comparisonMean b (evalZ b T compB)) := by
    have hDiff : ContDiff ℝ 3 (comparisonMean b (evalZ b T compB)) :=
      (contDiff_succ_iff_deriv (n := 2)).mpr
        ⟨fun z => (hasDerivAt_comparisonMean hb.continuous hB.continuous hpos z).differentiableAt,
         fun h => absurd h (by decide),
         by simpa only [show deriv (comparisonMean b (evalZ b T compB)) = fun z => evalZ b T compB z / b z from
           funext fun z => (hasDerivAt_comparisonMean hb.continuous hB.continuous hpos z).deriv] using hMeanDeriv⟩
    exact hDiff.of_le (by norm_num)
  have hx0 : ContDiff ℝ 2 (fun x : Cartesian => x 0) := (coordProj 0).contDiff
  have hx1 : ContDiff ℝ 2 (fun x : Cartesian => x 1) := (coordProj 1).contDiff
  have hx2 : ContDiff ℝ 2 (fun x : Cartesian => x 2) := (coordProj 2).contDiff
  have hr2 : ContDiff ℝ 2 (fun x : Cartesian => x 0 ^ 2 + x 1 ^ 2) := (hx0.pow 2).add (hx1.pow 2)
  have hcoeff : ContDiff ℝ 2 (fun x : Cartesian =>
      (evalZ b T compL0 (x 2) / b (x 2)) + (evalZ b T compL2 (x 2) / b (x 2) ^ 3) * (x 0 ^ 2 + x 1 ^ 2)) :=
    (ha₀.comp hx2).add ((ha₂.comp hx2).mul hr2)
  have huz : ContDiff ℝ 2 (fun x : Cartesian =>
      (comparisonMean b (evalZ b T compB) (x 2) + evalZ b T compV0 (x 2)) +
        (evalZ b T compV2 (x 2) / b (x 2) ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) :=
    ((hc0Mean.add hV0).comp hx2).add ((hc₂.comp hx2).mul hr2)
  have hVec : compVelocity b T = fun x =>
      (x 0 * ((evalZ b T compL0 (x 2) / b (x 2)) + (evalZ b T compL2 (x 2) / b (x 2) ^ 3) * (x 0 ^ 2 + x 1 ^ 2))) •
        (WithLp.toLp 2 ![1, 0, 0] : Cartesian) +
      (x 1 * ((evalZ b T compL0 (x 2) / b (x 2)) + (evalZ b T compL2 (x 2) / b (x 2) ^ 3) * (x 0 ^ 2 + x 1 ^ 2))) •
        (WithLp.toLp 2 ![0, 1, 0] : Cartesian) +
      ((comparisonMean b (evalZ b T compB) (x 2) + evalZ b T compV0 (x 2)) +
        (evalZ b T compV2 (x 2) / b (x 2) ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) •
        (WithLp.toLp 2 ![0, 0, 1] : Cartesian) := by
    have h0 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
    have h1 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
    have h2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
    funext x
    ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · dsimp only [compVelocity]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [h0, smul_eq_mul]
      ring
    · dsimp only [compVelocity]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [h1, smul_eq_mul]
      ring
    · dsimp only [compVelocity]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [h2, smul_eq_mul]
      ring
  rw [hVec]
  exact (((hx0.mul hcoeff).smul contDiff_const).add ((hx1.mul hcoeff).smul contDiff_const)).add
    (huz.smul contDiff_const)

theorem contDiff_compPressure {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) :
    ContDiff ℝ 2 (compPressure b T) := by
  have hb2 : ContDiff ℝ 2 b := hb.of_le (by norm_num)
  have hP0 : ContDiff ℝ 2 (evalZ b T compP0) := contDiff_evalZ (m := 2) (maxJet := 2) hb hpos compP0_jetRange
  have hP2 : ContDiff ℝ 2 (evalZ b T compP2) := contDiff_evalZ (m := 2) (maxJet := 2) hb hpos compP2_jetRange
  have hiota : ContDiff ℝ 2 (fun z => iota (deriv b z)) := contDiff_iota_deriv (hb.of_le (by norm_num))
  have htail : ContDiff ℝ 2 (fun z => iotaTail (deriv b z)) := by
    have hd : ContDiff ℝ 2 (deriv b) := contDiff_deriv_of_succ (m := 2) (hb.of_le (by norm_num))
    exact hiota.sub ((contDiff_const.sub ((hd.pow 2).div_const 2)).add
      ((contDiff_const.mul (hd.pow 4)).div_const 8))
  have hp₀ : ContDiff ℝ 2 (fun z => evalZ b T compP0 z / b z + 2 * iotaTail (deriv b z) / b z) :=
    (hP0.div hb2 (fun z => (hpos z).ne')).add
      ((contDiff_const.mul htail).div hb2 (fun z => (hpos z).ne'))
  have hp₂ : ContDiff ℝ 2 (fun z => evalZ b T compP2 z / b z ^ 3) :=
    hP2.div (hb2.pow 3) (fun z => pow_ne_zero 3 (hpos z).ne')
  have hx0 : ContDiff ℝ 2 (fun x : Cartesian => x 0) := (coordProj 0).contDiff
  have hx1 : ContDiff ℝ 2 (fun x : Cartesian => x 1) := (coordProj 1).contDiff
  have hx2 : ContDiff ℝ 2 (fun x : Cartesian => x 2) := (coordProj 2).contDiff
  have hr2 : ContDiff ℝ 2 (fun x : Cartesian => x 0 ^ 2 + x 1 ^ 2) := (hx0.pow 2).add (hx1.pow 2)
  have hEq : compPressure b T = fun x =>
      (evalZ b T compP0 (x 2) / b (x 2) + 2 * iotaTail (deriv b (x 2)) / b (x 2)) +
        (evalZ b T compP2 (x 2) / b (x 2) ^ 3) * (x 0 ^ 2 + x 1 ^ 2) := by
    funext x
    dsimp only [compPressure]
    rw [← compPressure_coeff0_eq b T (x 2), evalZ_congr_diff compP2_eq b T (x 2)]
    have hbz : b (x 2) ≠ 0 := (hpos (x 2)).ne'
    field_simp [hbz]
  rw [hEq]
  exact (hp₀.comp hx2).add ((hp₂.comp hx2).mul hr2)

/-! ### Explicit Jacobian, incompressibility, symmetries, and quasi-periodicity -/

/-- Explicit Jacobian `fderiv ℝ (compVelocity b T) x`. -/
def compVelocityDeriv (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  let z := x 2
  let bz := b z
  let r2 := x 0 ^ 2 + x 1 ^ 2
  let a0 := evalZ b T compL0 z / bz
  let a2 := evalZ b T compL2 z / bz ^ 3
  let da0 := evalZ b T (axial (-1) compL0) z / bz ^ 2
  let da2 := evalZ b T (axial (-3) compL2) z / bz ^ 4
  let dc0 := evalZ b T compS0 z / bz
  let dc2 := evalZ b T compS2 z / bz ^ 3
  let c2 := evalZ b T compV2 z / bz ^ 2
  let p0 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  let col0 : Cartesian := WithLp.toLp 2 ![a0 + a2 * (3 * x 0 ^ 2 + x 1 ^ 2), 2 * a2 * x 0 * x 1, 2 * c2 * x 0]
  let col1 : Cartesian := WithLp.toLp 2 ![2 * a2 * x 0 * x 1, a0 + a2 * (x 0 ^ 2 + 3 * x 1 ^ 2), 2 * c2 * x 1]
  let col2 : Cartesian := WithLp.toLp 2 ![x 0 * (da0 + da2 * r2), x 1 * (da0 + da2 * r2), dc0 + dc2 * r2]
  p0.smulRight col0 + p1.smulRight col1 + p2.smulRight col2

theorem hasFDerivAt_compVelocity {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z)
    (x : Cartesian) :
    HasFDerivAt (compVelocity b T) (compVelocityDeriv b T x) x := by
  let z := x 2
  let bz := b z
  let r2 := x 0 ^ 2 + x 1 ^ 2
  let a0 (y : ℝ) := evalZ b T compL0 y / b y
  let a2 (y : ℝ) := evalZ b T compL2 y / b y ^ 3
  let c0 (y : ℝ) := comparisonMean b (evalZ b T compB) y + evalZ b T compV0 y
  let c2 (y : ℝ) := evalZ b T compV2 y / b y ^ 2
  let p0 : Cartesian →L[ℝ] ℝ := coordProj 0
  let p1 : Cartesian →L[ℝ] ℝ := coordProj 1
  let p2 : Cartesian →L[ℝ] ℝ := coordProj 2
  have ha0 : HasFDerivAt (fun y : Cartesian => a0 (y 2))
      ((evalZ b T (axial (-1) compL0) z / bz ^ 2) • p2) x := by
    change HasFDerivAt (a0 ∘ p2) _ x
    exact (compL0_hasDeriv T hb hpos z).comp_hasFDerivAt x p2.hasFDerivAt
  have ha2 : HasFDerivAt (fun y : Cartesian => a2 (y 2))
      ((evalZ b T (axial (-3) compL2) z / bz ^ 4) • p2) x := by
    change HasFDerivAt (a2 ∘ p2) _ x
    exact (compL2_hasDeriv T hb hpos z).comp_hasFDerivAt x p2.hasFDerivAt
  have hc0 : HasFDerivAt (fun y : Cartesian => c0 (y 2))
      ((evalZ b T compS0 z / bz) • p2) x := by
    change HasFDerivAt (c0 ∘ p2) _ x
    exact (hasDerivAt_compC0 T hb hpos z).comp_hasFDerivAt x p2.hasFDerivAt
  have hc2 : HasFDerivAt (fun y : Cartesian => c2 (y 2))
      ((evalZ b T compS2 z / bz ^ 3) • p2) x := by
    have hV2 := (compV2_hasDeriv T hb hpos z).congr_deriv (by
      rw [← evalZ_congr_diff compS2_eq b T z])
    change HasFDerivAt (c2 ∘ p2) _ x
    exact hV2.comp_hasFDerivAt x p2.hasFDerivAt
  have hr2 : HasFDerivAt (fun y : Cartesian => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • p0 + (2 * x 1) • p1) x := by
    change HasFDerivAt (fun y : Cartesian => p0 y ^ 2 + p1 y ^ 2) _ x
    refine ((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
    ext dx
    have hp0 : p0 x = x 0 := rfl
    have hp1 : p1 x = x 1 := rfl
    simp [hp0, hp1, smul_eq_mul]
  have hprod : HasFDerivAt (fun y : Cartesian => a0 (y 2) + a2 (y 2) * (y 0 ^ 2 + y 1 ^ 2))
      ((evalZ b T (axial (-1) compL0) z / bz ^ 2 + evalZ b T (axial (-3) compL2) z / bz ^ 4 * r2) • p2 +
        (a2 z * (2 * x 0)) • p0 + (a2 z * (2 * x 1)) • p1) x := by
    have h := ha0.add (ha2.mul hr2)
    refine h.congr_fderiv ?_
    ext dx
    simp [smul_eq_mul]
    ring
  have h0 : HasFDerivAt (fun y : Cartesian => y 0 * (a0 (y 2) + a2 (y 2) * (y 0 ^ 2 + y 1 ^ 2)))
      ((a0 z + a2 z * (3 * x 0 ^ 2 + x 1 ^ 2)) • p0 + (2 * a2 z * x 0 * x 1) • p1 +
        (x 0 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 +
          evalZ b T (axial (-3) compL2) z / bz ^ 4 * r2)) • p2) x := by
    refine (p0.hasFDerivAt.mul hprod).congr_fderiv ?_
    ext dx
    have hp0 : p0 x = x 0 := rfl
    simp [hp0, z, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun y : Cartesian => y 1 * (a0 (y 2) + a2 (y 2) * (y 0 ^ 2 + y 1 ^ 2)))
      ((2 * a2 z * x 0 * x 1) • p0 + (a0 z + a2 z * (x 0 ^ 2 + 3 * x 1 ^ 2)) • p1 +
        (x 1 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 +
          evalZ b T (axial (-3) compL2) z / bz ^ 4 * r2)) • p2) x := by
    refine (p1.hasFDerivAt.mul hprod).congr_fderiv ?_
    ext dx
    have hp1 : p1 x = x 1 := rfl
    simp [hp1, z, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun y : Cartesian => c0 (y 2) + c2 (y 2) * (y 0 ^ 2 + y 1 ^ 2))
      ((2 * c2 z * x 0) • p0 + (2 * c2 z * x 1) • p1 +
        (evalZ b T compS0 z / bz + evalZ b T compS2 z / bz ^ 3 * r2) • p2) x := by
    refine (hc0.add (hc2.mul hr2)).congr_fderiv ?_
    ext dx
    simp [smul_eq_mul]
    ring
  have hVec : compVelocity b T = fun y =>
      (y 0 * (a0 (y 2) + a2 (y 2) * (y 0 ^ 2 + y 1 ^ 2))) • (WithLp.toLp 2 ![1, 0, 0] : Cartesian) +
      (y 1 * (a0 (y 2) + a2 (y 2) * (y 0 ^ 2 + y 1 ^ 2))) • (WithLp.toLp 2 ![0, 1, 0] : Cartesian) +
      (c0 (y 2) + c2 (y 2) * (y 0 ^ 2 + y 1 ^ 2)) • (WithLp.toLp 2 ![0, 0, 1] : Cartesian) := by
    have hcomp0 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
    have hcomp1 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
    have hcomp2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
    funext y
    ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · dsimp only [compVelocity, a0, a2, c0, c2]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [hcomp0, smul_eq_mul]
      ring
    · dsimp only [compVelocity, a0, a2, c0, c2]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [hcomp1, smul_eq_mul]
      ring
    · dsimp only [compVelocity, a0, a2, c0, c2]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [hcomp2, smul_eq_mul]
      ring
  rw [hVec]
  refine ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _) |>.congr_fderiv ?_
  ext dx i
  fin_cases i <;> simp [compVelocityDeriv, p0, p1, p2, a0, a2, c2, z, bz, r2, smul_eq_mul] <;> ring

theorem fderiv_compVelocity {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z)
    (x : Cartesian) :
    fderiv ℝ (compVelocity b T) x = compVelocityDeriv b T x :=
  (hasFDerivAt_compVelocity T hb hpos x).fderiv

theorem div_compVelocity {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z)
    (x : Cartesian) :
    divergenceOf (fderiv ℝ (compVelocity b T) x) = 0 := by
  rw [fderiv_compVelocity T hb hpos x]
  simp only [divergenceOf, compVelocityDeriv, Fin.sum_univ_three]
  have hS0 : evalZ b T compS0 (x 2) = -2 * evalZ b T compL0 (x 2) := by
    have h := congrArg (fun p => evalZ b T p (x 2)) div_id0
    rw [evalZ_addE, evalZ_scaleE, ← evalZ_congr_diff compS0_eq b T (x 2)] at h
    change 2 * evalZ b T compL0 (x 2) + evalZ b T compS0 (x 2) = 0 at h
    linarith [h]
  have hS2 : evalZ b T compS2 (x 2) = -4 * evalZ b T compL2 (x 2) := by
    have h := congrArg (fun p => evalZ b T p (x 2)) div_id2
    rw [evalZ_addE, ← evalZ_congr_diff compS2_eq b T (x 2), evalZ_scaleE] at h
    change 4 * evalZ b T compL2 (x 2) + evalZ b T compS2 (x 2) = 0 at h
    linarith [h]
  simp [hS0, hS2]
  have hbz : b (x 2) ≠ 0 := (hpos (x 2)).ne'
  field_simp [hbz]
  ring

theorem axisymmetric_compVelocity (b : ℝ → ℝ) (T : ℝ) :
    CartesianAxisymmetricOn univ (compVelocity b T) := by
  intro x _ θ
  have hax : rotateCartesian θ x 2 = x 2 := by simp [rotateCartesian]
  have hrsq : rotateCartesian θ x 0 ^ 2 + rotateCartesian θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    have h := congrArg (fun t : ℝ => t * (x 0 ^ 2 + x 1 ^ 2)) (Real.sin_sq_add_cos_sq θ)
    simp only [rotateCartesian, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  dsimp only [compVelocity]
  rw [hax, hrsq]
  set ur := (evalZ b T compL0 (x 2) +
    evalZ b T compL2 (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) / b (x 2)
  set uz := comparisonMean b (evalZ b T compB) (x 2) + evalZ b T compV0 (x 2) +
    evalZ b T compV2 (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)
  ext i
  fin_cases i <;> simp [rotateCartesian] <;> ring

theorem swirlFree_compVelocity (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) :
    -x 1 * compVelocity b T x 0 + x 0 * compVelocity b T x 1 = 0 := by
  simp only [compVelocity, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem rotInv_compPressure (b : ℝ → ℝ) (T : ℝ) (θ : ℝ) (x : Cartesian) :
    compPressure b T (rotateCartesian θ x) = compPressure b T x := by
  have hax : rotateCartesian θ x 2 = x 2 := by simp [rotateCartesian]
  have hrsq : rotateCartesian θ x 0 ^ 2 + rotateCartesian θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    have h := congrArg (fun t : ℝ => t * (x 0 ^ 2 + x 1 ^ 2)) (Real.sin_sq_add_cos_sq θ)
    simp only [rotateCartesian, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  simp only [compPressure, hax, hrsq]

/-- Axial drift per unit length of `compVelocity`. -/
def compDrift (b : ℝ → ℝ) (T L : ℝ) : ℝ :=
  comparisonMean b (evalZ b T compB) L / L

private theorem jet_periodic {b : ℝ → ℝ} {L : ℝ} (hb : Function.Periodic b L)
    (j : ℕ) (z : ℝ) : jet b j (z + L) = jet b j z := by
  have hd : ∀ k : ℕ, Function.Periodic (iteratedDeriv k b) L := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      intro w
      rw [iteratedDeriv_succ, ← deriv_comp_add_const (iteratedDeriv k b) L w,
        show (fun y => iteratedDeriv k b (y + L)) = iteratedDeriv k b from funext ih]
  simp [jet, hb z, hd j z]

theorem evalZ_periodic {b : ℝ → ℝ} {T L : ℝ} (hb : Function.Periodic b L) (p : Expansion) (z : ℝ) :
    evalZ b T p (z + L) = evalZ b T p z := by
  simp only [evalZ, hb z,
    show (fun j => jet b j (z + L)) = (fun j => jet b j z) from funext fun j => jet_periodic hb j z]

theorem periodic_comoving_compVelocity {b : ℝ → ℝ} {T L : ℝ} (hL : 0 < L)
    (hb : Function.Periodic b L) (hreg : ContDiff ℝ 2 b) (hpos : ∀ z, 0 < b z) (x : Cartesian) :
    (compVelocity b T (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) -
        (compDrift b T L * (x 2 + L)) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) =
      (compVelocity b T x -
        (compDrift b T L * x 2) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) := by
  have hBcont : Continuous (evalZ b T compB) :=
    (contDiff_evalZ (m := 0) (maxJet := 2) (by simpa using hreg) hpos compB_jetRange).continuous
  have hShift := comparisonMean_shift hreg.continuous hBcont hpos hb (evalZ_periodic hb compB) (x 2)
  have hax : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 2 = x 2 + L := by
    simp
  have hx0 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 0 = x 0 := by
    simp
  have hx1 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 1 = x 1 := by
    simp
  have hdrift : compDrift b T L * L = comparisonMean b (evalZ b T compB) L := by
    rw [compDrift, div_mul_cancel₀ _ hL.ne']
  ext i
  fin_cases i <;> simp [compVelocity, hax, hx0, hx1, hb (x 2), evalZ_periodic hb, hShift]
  linarith [hdrift]

theorem periodic_compPressure {b : ℝ → ℝ} {T L : ℝ} (hb : Function.Periodic b L)
    (x : Cartesian) :
    compPressure b T (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) =
      compPressure b T x := by
  have hax : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 2 = x 2 + L := by
    simp
  have hx0 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 0 = x 0 := by
    simp
  have hx1 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 1 = x 1 := by
    simp
  have hderiv : deriv b (x 2 + L) = deriv b (x 2) := by
    rw [← deriv_comp_add_const b L (x 2), show (fun y => b (y + L)) = b from funext hb]
  simp only [compPressure, hax, hx0, hx1, hb (x 2), evalZ_periodic hb, hderiv]

theorem periodic_fderiv_compVelocity {b : ℝ → ℝ} {T L : ℝ}
    (hb : Function.Periodic b L) (hreg : ContDiff ℝ 4 b) (hpos : ∀ z, 0 < b z) (x : Cartesian) :
    fderiv ℝ (compVelocity b T) (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) =
      fderiv ℝ (compVelocity b T) x := by
  rw [fderiv_compVelocity T hreg hpos, fderiv_compVelocity T hreg hpos]
  have hax : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 2 = x 2 + L := by
    simp
  have hx0 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 0 = x 0 := by
    simp
  have hx1 : (x + L • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)) 1 = x 1 := by
    simp
  dsimp only [compVelocityDeriv]
  simp_rw [hax, hx0, hx1, hb (x 2), evalZ_periodic hb]

end

end DropFormation.Manuscript.AppF.Lemma03ComparisonField
