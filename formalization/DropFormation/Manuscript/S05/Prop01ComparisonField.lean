import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppC.Lemma06CapillaryExistence
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S02.Prop01Slab
import DropFormation.Manuscript.S02.Prop01StressDivergence
import DropFormation.Manuscript.S05.Prop01ExactNormalResidual
import DropFormation.Manuscript.S05.Prop01RadialProfiles
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Quintic comparison velocity and pressure field on the lifted tube

Constructs the explicit smooth axisymmetric comparison field `(u_a, p_a)` from
`Prop01ComparisonRecursion.comparison 5` without any coordinate singularity at
the symmetry axis, proves its divergence-free and exact axial-force properties,
and identifies its interior momentum residual `-Δ u_a + ∇ p_a` and wall traction
residual `stress 1 p_a (∇ u_a) n + κ n` with the weighted quintic residuals.
-/

namespace DropFormation.Manuscript.S05.Prop01ComparisonField

open ContinuousLinearMap MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology
open S02.Prop01Balance (sectionPoint)
open Prop01ComparisonRecursion Prop01ExactNormalResidual Prop01JetIdentities Prop01RadialProfiles

noncomputable section

private abbrev coordProj (i : Fin 3) : Cartesian →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i

@[simp] private theorem coordProj_apply (i : Fin 3) (x : Cartesian) :
    coordProj i x = x i := rfl

private abbrev basisVec (i : Fin 3) : Cartesian := PiLp.single 2 i 1

/-! ## Symbolic expansion helpers and `evalEvenSq` -/

private def insertJetE (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | k :: ks => if j ≤ k then j :: k :: ks else k :: insertJetE j ks

private def sortJetsE : List ℕ → List ℕ
  | [] => []
  | j :: js => insertJetE j (sortJetsE js)

private def mergeJetsE : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => insertJetE x (mergeJetsE xs ys)

def addE (p q : Expansion) : Expansion := collect (p ++ q)

def scaleE (c : ℚ) (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with coeff := c * t.coeff })

def subE (p q : Expansion) : Expansion := addE p (scaleE (-1) q)

private def mulTermE (a b : Term) : Term :=
  ⟨⟨a.powers.radial + b.powers.radial, a.powers.force + b.powers.force,
    mergeJetsE a.powers.jets b.powers.jets⟩, a.coeff * b.coeff⟩

def mulE (p q : Expansion) : Expansion :=
  collect (p.flatMap fun a => q.map (mulTermE a))

def wallE (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with powers := { t.powers with radial := 0 } })

def isEvenRadial (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.radial % 2 = 0

instance (p : Expansion) : Decidable (isEvenRadial p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.radial % 2 = 0))

def isOddRadial (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.radial % 2 = 1

instance (p : Expansion) : Decidable (isOddRadial p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.radial % 2 = 1))

def isZeroRadial (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.radial = 0

instance (p : Expansion) : Decidable (isZeroRadial p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.radial = 0))

/-- Divide the radial exponent of each term by `ρ` (for odd-radial expansions). -/
def radialDivByRho (p : Expansion) : Expansion :=
  p.map fun t => { t with powers := { t.powers with radial := t.powers.radial - 1 } }

theorem isEvenRadial_radialDivByRho {p : Expansion} (hp : isOddRadial p) :
    isEvenRadial (radialDivByRho p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have huOdd := hp u hu
  dsimp only
  omega

/-- Evaluate an expansion as a polynomial in `s = ρ²`, `θ`, and axial jets `a`. -/
def evalEvenSq (s θ : ℝ) (a : ℕ → ℝ) (p : Expansion) : ℝ :=
  (p.map fun t =>
    (t.coeff : ℝ) * s ^ (t.powers.radial / 2) * θ ^ t.powers.force *
      (t.powers.jets.map a).prod).sum

theorem evalEvenSq_nil (s θ : ℝ) (a : ℕ → ℝ) : evalEvenSq s θ a [] = 0 := rfl

theorem evalEvenSq_cons (s θ : ℝ) (a : ℕ → ℝ) (t : Term) (p : Expansion) :
    evalEvenSq s θ a (t :: p) =
      (t.coeff : ℝ) * s ^ (t.powers.radial / 2) * θ ^ t.powers.force *
        (t.powers.jets.map a).prod + evalEvenSq s θ a p := rfl

theorem evalEvenSq_append (s θ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evalEvenSq s θ a (p ++ q) = evalEvenSq s θ a p + evalEvenSq s θ a q := by
  induction p with
  | nil => simp [evalEvenSq]
  | cons t p ih =>
    simp only [List.cons_append, evalEvenSq_cons] at ih ⊢
    rw [ih]
    ring

theorem evalEvenSq_sq {p : Expansion} (hp : isEvenRadial p) (ρ θ : ℝ) (a : ℕ → ℝ) :
    evalEvenSq (ρ ^ 2) θ a p = evaluate ρ θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht : t.powers.radial = 2 * (t.powers.radial / 2) := by
      have := hp t List.mem_cons_self
      omega
    simp only [evalEvenSq_cons, evaluate, Term.eval, Powers.eval]
    rw [← pow_mul, ← ht,
      ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))]
    ring

theorem evalEvenSq_eq_evaluate_sqrt {p : Expansion} (hp : isEvenRadial p)
    {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (a : ℕ → ℝ) :
    evalEvenSq s θ a p = evaluate (Real.sqrt s) θ a p := by
  have hSq := Real.sq_sqrt hs
  conv_lhs => rw [← hSq]
  exact evalEvenSq_sq hp (Real.sqrt s) θ a

private theorem evaluate_append_list (ρ θ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ θ a (p ++ q) = evaluate ρ θ a p + evaluate ρ θ a q := by
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    simp only [List.cons_append, evaluate] at ih ⊢
    rw [ih]
    ring

private theorem prod_insertJetE (j : ℕ) (js : List ℕ) (a : ℕ → ℝ) :
    ((insertJetE j js).map a).prod = a j * (js.map a).prod := by
  induction js with
  | nil => simp [insertJetE]
  | cons k ks ih =>
    by_cases h : j ≤ k
    · simp [insertJetE, h]
    · simp only [insertJetE, h, ↓reduceIte, List.map_cons, List.prod_cons, ih]
      ring

private theorem prod_sortJetsE (js : List ℕ) (a : ℕ → ℝ) :
    ((sortJetsE js).map a).prod = (js.map a).prod := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [sortJetsE, prod_insertJetE, List.map_cons, List.prod_cons, ih]

private theorem prod_mergeJetsE (xs ys : List ℕ) (a : ℕ → ℝ) :
    ((mergeJetsE xs ys).map a).prod = (xs.map a).prod * (ys.map a).prod := by
  induction xs with
  | nil => simp [mergeJetsE]
  | cons x xs ih =>
    simp only [mergeJetsE, prod_insertJetE, ih, List.map_cons, List.prod_cons]
    ring

theorem evalEvenSq_one {p : Expansion} (hp : isEvenRadial p) (θ : ℝ) (a : ℕ → ℝ) :
    evalEvenSq 1 θ a p = evaluate 1 θ a p := by
  simpa only [one_pow] using evalEvenSq_sq hp 1 θ a

theorem evaluate_addE (ρ θ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ θ a (addE p q) = evaluate ρ θ a p + evaluate ρ θ a q := by
  unfold addE
  rw [evaluate_collect]
  exact evaluate_append_list ρ θ a p q

theorem evaluate_scaleE (ρ θ : ℝ) (a : ℕ → ℝ) (c : ℚ) (p : Expansion) :
    evaluate ρ θ a (scaleE c p) = (c : ℝ) * evaluate ρ θ a p := by
  unfold scaleE
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem evaluate_subE (ρ θ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ θ a (subE p q) = evaluate ρ θ a p - evaluate ρ θ a q := by
  rw [subE, evaluate_addE, evaluate_scaleE]
  norm_num
  ring

theorem evaluate_mulE (ρ θ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ θ a (mulE p q) = evaluate ρ θ a p * evaluate ρ θ a q := by
  unfold mulE
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have hRow : ∀ r : Expansion,
        evaluate ρ θ a (r.map (mulTermE t)) = t.eval ρ θ a * evaluate ρ θ a r := by
      intro r
      induction r with
      | nil => simp [evaluate]
      | cons u r ihr =>
        simp only [List.map_cons, evaluate, mulTermE, Term.eval, Powers.eval,
          pow_add, prod_mergeJetsE, Rat.cast_mul] at ihr ⊢
        rw [ihr]
        ring
    simp only [List.flatMap_cons, evaluate_append_list, hRow, ih, evaluate]
    ring

private theorem evaluate_zero_eq_evalEvenSq_of_isZeroRadial {p : Expansion} (hp : isZeroRadial p)
    (s θ : ℝ) (a : ℕ → ℝ) :
    evaluate 0 θ a p = evalEvenSq s θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht0 : t.powers.radial = 0 := hp t List.mem_cons_self
    simp only [evaluate, Term.eval, Powers.eval, evalEvenSq_cons, ht0, Nat.zero_div, pow_zero]
    rw [ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))]
    ring

private theorem continuous_evaluate (θ : ℝ) (a : ℕ → ℝ) (q : Expansion) :
    Continuous (fun ρ : ℝ => evaluate ρ θ a q) := by
  induction q with
  | nil => exact continuous_const
  | cons t q ih =>
    refine Continuous.add ?_ ih
    exact continuous_const.mul
      (((continuous_pow t.powers.radial).mul continuous_const).mul continuous_const)

theorem evaluate_eq_of_subE_nil {p q : Expansion} (h : subE p q = [])
    (ρ θ : ℝ) (a : ℕ → ℝ) : evaluate ρ θ a p = evaluate ρ θ a q := by
  have h' := congrArg (evaluate ρ θ a) h
  rw [evaluate_subE] at h'
  exact sub_eq_zero.mp h'

theorem evaluate_wallE (θ : ℝ) (a : ℕ → ℝ) (p : Expansion) :
    evaluate 1 θ a (wallE p) = evaluate 1 θ a p := by
  unfold wallE
  rw [evaluate_collect]
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, one_pow] at ih ⊢
    rw [ih]

theorem evalEvenSq_eq_of_subE_nil {p q : Expansion} (hp : isEvenRadial p) (hq : isEvenRadial q)
    (h : subE p q = []) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (a : ℕ → ℝ) :
    evalEvenSq s θ a p = evalEvenSq s θ a q := by
  rw [evalEvenSq_eq_evaluate_sqrt hp hs, evalEvenSq_eq_evaluate_sqrt hq hs]
  exact evaluate_eq_of_subE_nil h (Real.sqrt s) θ a

theorem evalEvenSq_radialDivByRho_one {p : Expansion} (hp : isOddRadial p)
    (θ : ℝ) (a : ℕ → ℝ) :
    evalEvenSq 1 θ a (radialDivByRho p) = evaluate 1 θ a p := by
  rw [evalEvenSq_eq_evaluate_sqrt (isEvenRadial_radialDivByRho hp) zero_le_one, Real.sqrt_one]
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [radialDivByRho, List.map_cons, evaluate, Term.eval, Powers.eval,
      one_pow] at ih ⊢
    rw [ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))]

/-! ## Concrete quintic comparison polynomials and axial wall traction -/

def C5 : Comparison := comparison 5
def velRadEvenPoly : Expansion := radialDivByRho (Prop01ComparisonRecursion.radialVelocity C5)
def velAxPoly : Expansion := C5.v
def baseStrainPoly : Expansion := C5.b
def pressCorrPoly : Expansion := C5.pressureCorrection
def pressMeanPoly : Expansion := sectionMean (axialStrain C5)
def axialStrainPoly : Expansion := axialStrain C5
def radMomEvenPoly : Expansion := radialDivByRho (radialMomentum C5)
def axMomPoly : Expansion := axialMomentum C5
def pressTaylorPoly : Expansion := pressure iotaJet C5

/-- Symbolic axial wall traction polynomial `(h / ι) * (stress 1 p_a (∇u_a) n + κ n)_z`
with Taylor normal factors. -/
def axialTractionPoly : Expansion :=
  let j1 : Expansion := [⟨⟨0, 0, [1]⟩, 1⟩]
  let j2 : Expansion := [⟨⟨0, 0, [2]⟩, 1⟩]
  let L := Prop01ComparisonRecursion.radialVelocity C5
  let stress := subE (addE (axial 0 L) (radialDerivative C5.v))
    (mulE j1 (subE (scaleE 2 (axialStrain C5)) (pressure iotaJet C5)))
  subE (wallE stress) (mulE j1 (subE iotaJet (mulE j2 iotaCubedJet)))

/-- Exact-normal axial wall traction residual `(h / ι) * (stress 1 p_a (∇u_a) n + κ n)_z`. -/
def wallAxialResidual (θ : ℝ) (a : ℕ → ℝ) : ℝ :=
  evaluate 1 θ a axialTractionPoly + a 1 * normalTail (a 1) +
    a 1 * a 2 * normalCubeTail (a 1)

theorem axialTractionPoly_vanishesBelow : vanishesBelow 5 axialTractionPoly := by
  decide +kernel

def allowedJets (m : ℕ) (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.force ≤ 1 ∧ ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m

instance (m : ℕ) (p : Expansion) : Decidable (allowedJets m p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.force ≤ 1 ∧
    ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m))

theorem C5_even_parity :
    isOddRadial (Prop01ComparisonRecursion.radialVelocity C5) ∧
    isEvenRadial velRadEvenPoly ∧
    isEvenRadial velAxPoly ∧
    isZeroRadial baseStrainPoly ∧
    isEvenRadial baseStrainPoly ∧
    isEvenRadial pressCorrPoly ∧
    isZeroRadial pressMeanPoly ∧
    isEvenRadial pressMeanPoly ∧
    isEvenRadial axialStrainPoly ∧
    isOddRadial (radialMomentum C5) ∧
    isEvenRadial radMomEvenPoly ∧
    isEvenRadial axMomPoly ∧
    isEvenRadial pressTaylorPoly := by
  decide +kernel

theorem C5_allowedJets :
    allowedJets 4 velRadEvenPoly ∧
    allowedJets 3 velAxPoly ∧
    allowedJets 4 baseStrainPoly ∧
    allowedJets 4 pressCorrPoly ∧
    allowedJets 4 pressMeanPoly ∧
    allowedJets 4 axialStrainPoly ∧
    allowedJets 6 radMomEvenPoly ∧
    allowedJets 5 axMomPoly ∧
    allowedJets 5 (radialTraction C5) ∧
    allowedJets 5 axialTractionPoly ∧
    allowedJets 4 pressTaylorPoly := by
  decide +kernel

theorem maxJet_le_of_allowedJets {m : ℕ} {p : Expansion} (hp : allowedJets m p) :
    ∀ t ∈ p, ∀ j ∈ t.powers.jets, j ≤ m := fun t ht j hj => (hp t ht).2 j hj |>.2

/-! ## Explicit symbolic differential operators matching `C5` -/

private def raiseOneJ : List ℕ → List (List ℕ)
  | [] => []
  | j :: js => sortJetsE ((j + 1) :: js) :: (raiseOneJ js).map fun ks => insertJetE j ks

private def termAxialE (d : ℚ) (t : Term) : Expansion :=
  let p := t.powers
  let c := t.coeff * (d - (p.radial : ℚ) - (p.force : ℚ) + ((p.jets.sum : ℚ) - p.jets.length))
  ⟨{ p with jets := insertJetE 1 p.jets }, c⟩ ::
    (raiseOneJ p.jets).map fun js => ⟨{ p with jets := js }, t.coeff⟩

def axialRawE (d : ℚ) (p : Expansion) : Expansion :=
  p.flatMap (termAxialE d)

def axialOpE (d : ℚ) (p : Expansion) : Expansion :=
  collect (axialRawE d p)

def divRadOpE (p : Expansion) : Expansion :=
  p.map fun t => { t with coeff := t.coeff * ((t.powers.radial : ℚ) + 2) }

def radVecLapOpE (p : Expansion) : Expansion :=
  (p.filter fun t => 2 ≤ t.powers.radial).map fun t =>
    { t with powers := { t.powers with radial := t.powers.radial - 2 },
             coeff := t.coeff * (4 * ((t.powers.radial / 2 : ℚ) * ((t.powers.radial / 2 : ℚ) + 1))) }

def radDerivEvenOpE (p : Expansion) : Expansion :=
  (p.filter fun t => 2 ≤ t.powers.radial).map fun t =>
    { t with powers := { t.powers with radial := t.powers.radial - 2 },
             coeff := t.coeff * (t.powers.radial : ℚ) }

def axScalLapOpE (p : Expansion) : Expansion :=
  (p.filter fun t => 2 ≤ t.powers.radial).map fun t =>
    { t with powers := { t.powers with radial := t.powers.radial - 2 },
             coeff := t.coeff * ((t.powers.radial : ℚ) ^ 2) }

theorem isEvenRadial_axialRawE {d : ℚ} {p : Expansion} (hp : isEvenRadial p) :
    isEvenRadial (axialRawE d p) := by
  intro u hu
  obtain ⟨t, ht, hu'⟩ := List.mem_flatMap.mp hu
  have htE := hp t ht
  simp only [termAxialE, List.mem_cons, List.mem_map] at hu'
  rcases hu' with rfl | ⟨_, _, rfl⟩ <;> exact htE

theorem isEvenRadial_radDerivEvenOpE {p : Expansion} (hp : isEvenRadial p) :
    isEvenRadial (radDerivEvenOpE p) := by
  intro t ht
  unfold radDerivEvenOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have huE := hp u (List.mem_filter.mp hu).1
  have hu2 : 2 ≤ u.powers.radial := of_decide_eq_true (List.mem_filter.mp hu).2
  dsimp only
  omega

theorem isEvenRadial_axScalLapOpE {p : Expansion} (hp : isEvenRadial p) :
    isEvenRadial (axScalLapOpE p) := by
  intro t ht
  unfold axScalLapOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have huE := hp u (List.mem_filter.mp hu).1
  have hu2 : 2 ≤ u.powers.radial := of_decide_eq_true (List.mem_filter.mp hu).2
  dsimp only
  omega

theorem isEvenRadial_radVecLapOpE {p : Expansion} (hp : isEvenRadial p) :
    isEvenRadial (radVecLapOpE p) := by
  intro t ht
  unfold radVecLapOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have huE := hp u (List.mem_filter.mp hu).1
  have hu2 : 2 ≤ u.powers.radial := of_decide_eq_true (List.mem_filter.mp hu).2
  dsimp only
  omega

private theorem allowedJets_insertJetE {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {js : List ℕ} (hjs : ∀ k ∈ js, 1 ≤ k ∧ k ≤ m) :
    ∀ k ∈ insertJetE j js, 1 ≤ k ∧ k ≤ m := by
  induction js with
  | nil =>
    intro k hk
    simp only [insertJetE, List.mem_singleton] at hk
    subst k
    exact ⟨hj1, hjm⟩
  | cons a ks ih =>
    intro k hk
    by_cases hja : j ≤ a
    · simp only [insertJetE, hja, ↓reduceIte, List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · exact ⟨hj1, hjm⟩
      · exact hjs k List.mem_cons_self
      · exact hjs k (List.mem_cons_of_mem _ hk)
    · simp only [insertJetE, hja, ↓reduceIte, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hjs k List.mem_cons_self
      · exact ih (fun b hb => hjs b (List.mem_cons_of_mem _ hb)) k hk

private theorem allowedJets_sortJetsE {m : ℕ} {js : List ℕ}
    (hjs : ∀ k ∈ js, 1 ≤ k ∧ k ≤ m) :
    ∀ k ∈ sortJetsE js, 1 ≤ k ∧ k ≤ m := by
  induction js with
  | nil => simp [sortJetsE]
  | cons a ks ih =>
    exact allowedJets_insertJetE (hjs a List.mem_cons_self).1 (hjs a List.mem_cons_self).2
      (ih fun b hb => hjs b (List.mem_cons_of_mem _ hb))

private theorem allowedJets_raiseOneJ {m : ℕ} {js : List ℕ}
    (hjs : ∀ k ∈ js, 1 ≤ k ∧ k ≤ m) :
    ∀ ks ∈ raiseOneJ js, ∀ k ∈ ks, 1 ≤ k ∧ k ≤ m + 1 := by
  induction js with
  | nil => simp [raiseOneJ]
  | cons a rest ih =>
    intro ks hks
    simp only [raiseOneJ, List.mem_cons, List.mem_map] at hks
    rcases hks with rfl | ⟨ls, hls, rfl⟩
    · refine allowedJets_sortJetsE fun k hk => ?_
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · have ha := hjs a List.mem_cons_self
        exact ⟨by omega, by omega⟩
      · have := hjs k (List.mem_cons_of_mem _ hk)
        exact ⟨this.1, by omega⟩
    · refine allowedJets_insertJetE (hjs a List.mem_cons_self).1
        ((hjs a List.mem_cons_self).2.trans (Nat.le_succ m)) ?_
      exact ih (fun b hb => hjs b (List.mem_cons_of_mem _ hb)) ls hls

theorem allowedJets_axialRawE {d : ℚ} {m : ℕ} {p : Expansion}
    (hp : allowedJets m p) : allowedJets (m + 1) (axialRawE d p) := by
  intro u hu
  obtain ⟨t, ht, hu'⟩ := List.mem_flatMap.mp hu
  have htf := (hp t ht).1
  have htj := (hp t ht).2
  simp only [termAxialE, List.mem_cons, List.mem_map] at hu'
  rcases hu' with rfl | ⟨js, hjs, rfl⟩
  · exact ⟨htf, allowedJets_insertJetE le_rfl (by omega)
      (fun k hk => ⟨(htj k hk).1, (htj k hk).2.trans (Nat.le_succ m)⟩)⟩
  · exact ⟨htf, allowedJets_raiseOneJ htj js hjs⟩

theorem allowedJets_radDerivEvenOpE {m : ℕ} {p : Expansion}
    (hp : allowedJets m p) : allowedJets m (radDerivEvenOpE p) := by
  intro t ht
  unfold radDerivEvenOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hp u (List.mem_filter.mp hu).1

theorem allowedJets_axScalLapOpE {m : ℕ} {p : Expansion}
    (hp : allowedJets m p) : allowedJets m (axScalLapOpE p) := by
  intro t ht
  unfold axScalLapOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hp u (List.mem_filter.mp hu).1

theorem allowedJets_radVecLapOpE {m : ℕ} {p : Expansion}
    (hp : allowedJets m p) : allowedJets m (radVecLapOpE p) := by
  intro t ht
  unfold radVecLapOpE at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hp u (List.mem_filter.mp hu).1

theorem evalEvenSq_axialRawE_eq_axialOpE {d : ℚ} {p : Expansion} (hp : isEvenRadial p)
    {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (a : ℕ → ℝ) (q : Expansion) (hq : isEvenRadial q)
    (hSub : subE (axialOpE d p) q = []) :
    evalEvenSq s θ a (axialRawE d p) = evalEvenSq s θ a q := by
  rw [evalEvenSq_eq_evaluate_sqrt (isEvenRadial_axialRawE hp) hs,
    evalEvenSq_eq_evaluate_sqrt hq hs]
  have h1 : evaluate (Real.sqrt s) θ a (axialRawE d p) = evaluate (Real.sqrt s) θ a (axialOpE d p) := by
    unfold axialOpE
    exact (evaluate_collect _ _ _ _).symm
  exact h1.trans (evaluate_eq_of_subE_nil hSub (Real.sqrt s) θ a)

theorem C5_differential_identities :
    subE (axialOpE 0 velAxPoly) (axial 0 velAxPoly) = [] ∧
    subE (axialOpE (-1) axialStrainPoly) (axial (-1) axialStrainPoly) = [] ∧
    subE (axialOpE (-1) velRadEvenPoly) (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) = [] ∧
    subE (axialOpE (-2) (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))))
      (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) = [] ∧
    subE (axialOpE (-1) pressTaylorPoly) (axial (-1) pressTaylorPoly) = [] ∧
    subE (divRadOpE velRadEvenPoly) (scaleE (-1) axialStrainPoly) = [] ∧
    subE (radVecLapOpE velRadEvenPoly) (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5))) = [] ∧
    subE (radDerivEvenOpE pressTaylorPoly) (radialDivByRho (radialDerivative pressTaylorPoly)) = [] ∧
    subE (axScalLapOpE velAxPoly) (radialLaplacian false velAxPoly) = [] ∧
    subE (addE (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5)))
      (addE (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))))
        (scaleE (-1) (radialDivByRho (radialDerivative pressTaylorPoly)))))
      radMomEvenPoly = [] ∧
    subE (addE (radialLaplacian false velAxPoly)
      (addE (axial (-1) axialStrainPoly) (scaleE (-1) (axial (-1) pressTaylorPoly))))
      axMomPoly = [] ∧
    subE (addE baseStrainPoly (axial 0 velAxPoly)) axialStrainPoly = [] := by
  decide +kernel

theorem C5_wall_identities :
    subE (wallE (addE velRadEvenPoly (radDerivEvenOpE velRadEvenPoly)))
      (wallE (radialDerivative (Prop01ComparisonRecursion.radialVelocity C5))) = [] ∧
    subE (wallE (radDerivEvenOpE velAxPoly)) (wallE (radialDerivative velAxPoly)) = [] ∧
    subE (wallE (subE (subE (scaleE 2 (radialDerivative (Prop01ComparisonRecursion.radialVelocity C5))) pressTaylorPoly)
      (mulE [⟨⟨0, 0, [1]⟩, 1⟩] (addE (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) (radialDerivative velAxPoly)))))
      (subE (radialTraction C5) (subE iotaJet (mulE [⟨⟨0, 0, [2]⟩, 1⟩] iotaCubedJet))) = [] ∧
    subE (wallE (subE (addE (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) (radialDerivative velAxPoly))
      (mulE [⟨⟨0, 0, [1]⟩, 1⟩] (subE (scaleE 2 axialStrainPoly) pressTaylorPoly))))
      (addE axialTractionPoly (mulE [⟨⟨0, 0, [1]⟩, 1⟩] (subE iotaJet (mulE [⟨⟨0, 0, [2]⟩, 1⟩] iotaCubedJet)))) = [] := by
  decide +kernel

theorem C5_extra_even_parity :
    isEvenRadial (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) ∧
    isEvenRadial (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) ∧
    isEvenRadial (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5))) ∧
    isEvenRadial (radialDivByRho (radialDerivative pressTaylorPoly)) ∧
    isOddRadial (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) ∧
    isOddRadial (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) ∧
    isOddRadial (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5)) ∧
    isOddRadial (radialDerivative pressTaylorPoly) := by
  decide +kernel

theorem C5_extra_even_parity2 :
    isEvenRadial (axial (-1) pressTaylorPoly) ∧
    isEvenRadial (radialLaplacian false velAxPoly) ∧
    isEvenRadial (axial (-1) axialStrainPoly) ∧
    isEvenRadial (addE (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5)))
      (addE (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))))
        (scaleE (-1) (radialDivByRho (radialDerivative pressTaylorPoly))))) ∧
    isEvenRadial (addE (radialLaplacian false velAxPoly)
      (addE (axial (-1) axialStrainPoly) (scaleE (-1) (axial (-1) pressTaylorPoly)))) ∧
    subE pressTaylorPoly
      (addE (subE (addE (scaleE 2 pressMeanPoly) (scaleE 2 iotaJet))
        [⟨⟨0, 1, []⟩, 1⟩]) pressCorrPoly) = [] ∧
    isEvenRadial (subE (scaleE 2 axialStrainPoly) pressTaylorPoly) ∧
    isEvenRadial (scaleE (-1) axialStrainPoly) ∧
    isEvenRadial (axial 0 velAxPoly) ∧
    isEvenRadial (addE baseStrainPoly (axial 0 velAxPoly)) := by
  decide +kernel

theorem C5_extra_allowedJets :
    allowedJets 5 (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) := by
  decide +kernel

private theorem c5_even_axPress : isEvenRadial (axial (-1) pressTaylorPoly) :=
  C5_extra_even_parity2.1

private theorem c5_even_radLapAx : isEvenRadial (radialLaplacian false velAxPoly) :=
  C5_extra_even_parity2.2.1

private theorem c5_even_axStrain : isEvenRadial (axial (-1) axialStrainPoly) :=
  C5_extra_even_parity2.2.2.1

private theorem c5_even_radMomSum :
    isEvenRadial (addE (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5)))
      (addE (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))))
        (scaleE (-1) (radialDivByRho (radialDerivative pressTaylorPoly))))) :=
  C5_extra_even_parity2.2.2.2.1

private theorem c5_even_axMomSum :
    isEvenRadial (addE (radialLaplacian false velAxPoly)
      (addE (axial (-1) axialStrainPoly) (scaleE (-1) (axial (-1) pressTaylorPoly)))) :=
  C5_extra_even_parity2.2.2.2.2.1

private theorem c5_eq_pressTaylor :
    subE pressTaylorPoly
      (addE (subE (addE (scaleE 2 pressMeanPoly) (scaleE 2 iotaJet))
        [⟨⟨0, 1, []⟩, 1⟩]) pressCorrPoly) = [] :=
  C5_extra_even_parity2.2.2.2.2.2.1

private theorem c5_even_Sax :
    isEvenRadial (subE (scaleE 2 axialStrainPoly) pressTaylorPoly) :=
  C5_extra_even_parity2.2.2.2.2.2.2.1

private theorem c5_even_negStrain :
    isEvenRadial (scaleE (-1) axialStrainPoly) :=
  C5_extra_even_parity2.2.2.2.2.2.2.2.1

private theorem c5_even_axVelAx :
    isEvenRadial (axial 0 velAxPoly) :=
  C5_extra_even_parity2.2.2.2.2.2.2.2.2.1

private theorem c5_even_baseAddAxVelAx :
    isEvenRadial (addE baseStrainPoly (axial 0 velAxPoly)) :=
  C5_extra_even_parity2.2.2.2.2.2.2.2.2.2

/-! ## Physical comparison velocity, pressure, and residual fields -/

def rSq (x : Cartesian) : ℝ := x 0 ^ 2 + x 1 ^ 2

def ρSq (h : ℝ → ℝ) (x : Cartesian) : ℝ := rSq x / h (x 2) ^ 2

def comparisonBaseStrain (h : ℝ → ℝ) (T z : ℝ) : ℝ :=
  evaluate 0 (T / h z) (fun j => jet h j z) baseStrainPoly

def comparisonAxialMean (h : ℝ → ℝ) (T z : ℝ) : ℝ :=
  comparisonMean h (comparisonBaseStrain h T) z

def comparisonRadialCoeff (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) : ℝ :=
  (h (x 2))⁻¹ * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velRadEvenPoly

def comparisonVelocity (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![
    comparisonRadialCoeff h T x * x 0,
    comparisonRadialCoeff h T x * x 1,
    comparisonAxialMean h T (x 2) +
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly]

def comparisonPressure (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) : ℝ :=
  (h (x 2))⁻¹ * (evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) pressTaylorPoly +
    2 * normalTail (jet h 1 (x 2)))

theorem comparisonPressure_eq_physical {h : ℝ → ℝ} {T : ℝ} {x : Cartesian} :
    comparisonPressure h T x =
      (h (x 2))⁻¹ * physicalPressure C5 (Real.sqrt (ρSq h x)) (T / h (x 2)) (fun j => jet h j (x 2)) := by
  have hEvenP : isEvenRadial pressTaylorPoly := C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2
  have hId := c5_eq_pressTaylor
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  unfold comparisonPressure physicalPressure
  rw [evalEvenSq_eq_evaluate_sqrt hEvenP hNonneg,
    evaluate_eq_of_subE_nil hId, evaluate_addE, evaluate_subE, evaluate_addE,
    evaluate_scaleE, evaluate_scaleE, evaluate_iotaJet]
  have hF : evaluate (Real.sqrt (ρSq h x)) (T / h (x 2)) (fun j => jet h j (x 2))
      [⟨⟨0, 1, []⟩, 1⟩] = T / h (x 2) := by
    simp [evaluate, Term.eval, Powers.eval]
  have hTail : normalPolynomial (jet h 1 (x 2)) + normalTail (jet h 1 (x 2)) =
      (Real.sqrt (1 + jet h 1 (x 2) ^ 2))⁻¹ := by
    unfold normalTail normalFactor; ring
  rw [hF]
  change (h (x 2))⁻¹ * (2 * evaluate _ _ _ pressMeanPoly + 2 * normalPolynomial (jet h 1 (x 2)) - T / h (x 2) +
      evaluate _ _ _ pressCorrPoly + 2 * normalTail (jet h 1 (x 2))) =
    (h (x 2))⁻¹ * (2 * evaluate _ _ _ (sectionMean (axialStrain C5)) + 2 / Real.sqrt (1 + jet h 1 (x 2) ^ 2) -
      T / h (x 2) + evaluate _ _ _ C5.pressureCorrection)
  rw [show pressMeanPoly = sectionMean (axialStrain C5) from rfl,
    show pressCorrPoly = C5.pressureCorrection from rfl, div_eq_mul_inv (2 : ℝ), ← hTail]
  ring

def comparisonBodyForce (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  let z := x 2
  let fR := -(h z ^ 3)⁻¹ *
    evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly
  let fZ := -(h z ^ 2)⁻¹ *
    axialResidual C5 (Real.sqrt (ρSq h x)) (T / h z) (fun j => jet h j z)
  WithLp.toLp 2 ![fR * x 0, fR * x 1, fZ]

def comparisonWallTraction (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  let z := x 2
  let ι := inverseSlope h z
  let wR := (ι / h z ^ 2) * wallResidual C5 (T / h z) (fun j => jet h j z)
  let wZ := (ι / h z) * wallAxialResidual (T / h z) (fun j => jet h j z)
  WithLp.toLp 2 ![wR * x 0, wR * x 1, wZ]

/-! ## Smoothness of `(comparisonVelocity, comparisonPressure)` -/

private theorem contDiffOn_iteratedDeriv {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k j : ℕ} (hh : ContDiffOn ℝ k h I) (hj : j ≤ k) :
    ContDiffOn ℝ (k - j : ℕ) (iteratedDeriv j h) I := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hh
  | succ j ih =>
    have hPrev := ih (Nat.le_of_succ_le hj)
    have hSucc : ContDiffOn ℝ (k - (j + 1) : ℕ) (deriv (iteratedDeriv j h)) I := by
      refine hPrev.deriv_of_isOpen hI ?_
      exact_mod_cast show (k - (j + 1)) + 1 ≤ k - j by omega
    exact hSucc.congr fun z _ => congrFun (iteratedDeriv_succ (n := j) (f := h)) z

private theorem differentiableAt_iteratedDeriv_of_contDiffOn {h : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {k j : ℕ} (hh : ContDiffOn ℝ k h I) (hj : j < k) {z : ℝ} (hz : z ∈ I) :
    DifferentiableAt ℝ (iteratedDeriv j h) z := by
  have hDiff : ContDiffOn ℝ (k - j : ℕ) (iteratedDeriv j h) I :=
    contDiffOn_iteratedDeriv hI hh hj.le
  have hNe : ((k - j : ℕ) : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ((hDiff.differentiableOn hNe) z hz).differentiableAt (hI.mem_nhds hz)

theorem contDiffOn_jet {h : ℝ → ℝ} {I : Set ℝ} {k j : ℕ} (hI : IsOpen I)
    (hh : ContDiffOn ℝ k h I) (hj : j ≤ k) :
    ContDiffOn ℝ (k - j : ℕ) (jet h j) I := by
  have hIter := contDiffOn_iteratedDeriv hI hh hj
  have hPow : ContDiffOn ℝ (k - j : ℕ) (fun z => h z ^ (j - 1)) I :=
    (hh.of_le (Nat.cast_le.mpr (Nat.sub_le k j))).pow _
  exact hPow.mul hIter

theorem contDiff_jet {h : ℝ → ℝ} {k j : ℕ} (hh : ContDiff ℝ k h) (hj : j ≤ k) :
    ContDiff ℝ (k - j : ℕ) (jet h j) := by
  rw [← contDiffOn_univ] at hh ⊢
  exact contDiffOn_jet isOpen_univ hh hj

theorem contDiffOn_evalEvenSq {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k m d : ℕ}
    (hh : ContDiffOn ℝ k h I) (hPos : ∀ z ∈ I, 0 < h z) (T : ℝ)
    {p : Expansion} (hp : ∀ t ∈ p, ∀ j ∈ t.powers.jets, j ≤ m) (hmk : m + d ≤ k) :
    ContDiffOn ℝ (d : ℕ)
      (fun x : Cartesian => evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) p)
      {x : Cartesian | x 2 ∈ I} := by
  let S : Set Cartesian := {x : Cartesian | x 2 ∈ I}
  have hZ_h : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => h (x 2)) S :=
    (hh.of_le (by exact_mod_cast Nat.le_add_left d m |>.trans hmk)).comp
      (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  have hZ_ne (x : Cartesian) (hx : x ∈ S) : h (x 2) ≠ 0 := (hPos (x 2) hx).ne'
  have hρ : ContDiffOn ℝ (d : ℕ) (ρSq h) S := by
    have hr : ContDiff ℝ (d : ℕ) rSq :=
      ((coordProj 0).contDiff.pow 2).add
        ((coordProj 1).contDiff.pow 2)
    exact hr.contDiffOn.div (hZ_h.pow 2) (fun x hx => pow_ne_zero 2 (hZ_ne x hx))
  have hθ : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => T / h (x 2)) S :=
    contDiffOn_const.div hZ_h hZ_ne
  have hJet (j : ℕ) (hj : j ≤ m) :
      ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => jet h j (x 2)) S := by
    have hJd := (contDiffOn_jet hI hh (hj.trans (Nat.le_add_right m d |>.trans hmk))).of_le
      (Nat.cast_le.mpr (show d ≤ k - j by omega))
    exact hJd.comp (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  induction p with
  | nil => exact contDiffOn_const
  | cons t p ih =>
    have hList : ∀ js : List ℕ, (∀ j ∈ js, j ≤ m) →
        ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => (js.map fun j => jet h j (x 2)).prod) S := by
      intro js hjs
      induction js with
      | nil => simp [contDiffOn_const]
      | cons j js ihJ =>
        simp only [List.map_cons, List.prod_cons]
        exact (hJet j (hjs j List.mem_cons_self)).mul
          (ihJ fun u hu => hjs u (List.mem_cons_of_mem _ hu))
    have hTerm : ContDiffOn ℝ (d : ℕ)
        (fun x : Cartesian => (t.coeff : ℝ) * ρSq h x ^ (t.powers.radial / 2) *
          (T / h (x 2)) ^ t.powers.force * (t.powers.jets.map fun j => jet h j (x 2)).prod) S :=
      ((contDiffOn_const.mul (hρ.pow _)).mul (hθ.pow _)).mul
        (hList t.powers.jets (hp t List.mem_cons_self))
    exact hTerm.add (ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)))

theorem contDiffOn_comparisonBaseStrain {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k d : ℕ} (hh : ContDiffOn ℝ k h I) (hPos : ∀ z ∈ I, 0 < h z) (T : ℝ) (hk : 4 + d ≤ k) :
    ContDiffOn ℝ (d : ℕ) (comparisonBaseStrain h T) I := by
  have hSub (z : ℝ) : comparisonBaseStrain h T z =
      evalEvenSq (ρSq h (z • basisVec 2))
        (T / h ((z • basisVec 2) 2))
        (fun j => jet h j ((z • basisVec 2) 2)) baseStrainPoly := by
    have hz : (z • (basisVec 2 : Cartesian)) 2 = z := by simp [basisVec]
    have hr : ρSq h (z • (basisVec 2 : Cartesian)) = 0 := by simp [ρSq, rSq, basisVec]
    simp only [comparisonBaseStrain, hz, hr]
    simpa only [zero_pow (two_ne_zero)] using
      (evalEvenSq_sq C5_even_parity.2.2.2.2.1 0 (T / h z) (fun j => jet h j z)).symm
  have hEv := contDiffOn_evalEvenSq hI hh hPos T (d := d)
    (maxJet_le_of_allowedJets C5_allowedJets.2.2.1) hk
  have hEmb : ContDiffOn ℝ (d : ℕ) (fun z : ℝ => z • (basisVec 2 : Cartesian)) I :=
    (contDiff_id.smul contDiff_const).contDiffOn
  have hInto : MapsTo (fun z : ℝ => z • (basisVec 2 : Cartesian)) I {x | x 2 ∈ I} := by
    intro z hz
    simpa [basisVec] using hz
  refine (hEv.comp hEmb hInto).congr fun z _ => ?_
  simpa only [Function.comp_def] using hSub z

theorem hasDerivAt_comparisonAxialMean {h : ℝ → ℝ} {T : ℝ}
    (hh : ContDiff ℝ 5 h) (hPos : ∀ z, 0 < h z) (z : ℝ) :
    HasDerivAt (comparisonAxialMean h T) (comparisonBaseStrain h T z / h z) z := by
  have hb : Continuous (comparisonBaseStrain h T) := by
    rw [← contDiffOn_univ] at hh
    exact continuousOn_univ.mp
      (contDiffOn_comparisonBaseStrain isOpen_univ hh (fun z _ => hPos z) T (k := 5) (d := 1)
        (by omega)).continuousOn
  exact hasDerivAt_comparisonMean hh.continuous hb hPos z

theorem contDiffOn_comparisonAxialMean {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k d : ℕ} (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ k h I)
    (hPosAll : ∀ z, 0 < h z) (T : ℝ) (hk : 4 + d ≤ k) :
    ContDiffOn ℝ (d + 1 : ℕ) (comparisonAxialMean h T) I := by
  have hQuot : ContDiffOn ℝ (d : ℕ) (fun z => comparisonBaseStrain h T z / h z) I :=
    (contDiffOn_comparisonBaseStrain hI hh (fun z _ => hPosAll z) T hk).div
      (hh.of_le (by exact_mod_cast show d ≤ k by omega)) (fun z _ => (hPosAll z).ne')
  have hDerivEq : EqOn (deriv (comparisonAxialMean h T)) (fun z => comparisonBaseStrain h T z / h z) I :=
    fun z _ => (hasDerivAt_comparisonAxialMean hhAll hPosAll z).deriv
  have hDiff : DifferentiableOn ℝ (comparisonAxialMean h T) I :=
    fun z _ => (hasDerivAt_comparisonAxialMean hhAll hPosAll z).differentiableAt.differentiableWithinAt
  rw [show ((d + 1 : ℕ) : ℕ∞ω) = (d : ℕ∞ω) + 1 by norm_cast]
  refine (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr ⟨hDiff, ?_, hQuot.congr hDerivEq⟩
  intro hTop
  simp at hTop

theorem contDiffOn_comparisonVelocity {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k d : ℕ} (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ k h I)
    (hPosAll : ∀ z, 0 < h z) (T : ℝ) (hk : 4 + d ≤ k) :
    ContDiffOn ℝ (d : ℕ) (comparisonVelocity h T) {x : Cartesian | x 2 ∈ I} := by
  let S : Set Cartesian := {x : Cartesian | x 2 ∈ I}
  have hZh : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => h (x 2)) S :=
    (hh.of_le (by exact_mod_cast show d ≤ k by omega)).comp
      (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  have hRad : ContDiffOn ℝ (d : ℕ) (comparisonRadialCoeff h T) S :=
    (hZh.inv fun x _ => (hPosAll (x 2)).ne').mul
      (contDiffOn_evalEvenSq hI hh (fun z _ => hPosAll z) T (d := d)
        (maxJet_le_of_allowedJets C5_allowedJets.1) hk)
  have hMean : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => comparisonAxialMean h T (x 2)) S :=
    ((contDiffOn_comparisonAxialMean hI hhAll hh hPosAll T hk).of_le
      (by exact_mod_cast Nat.le_succ d)).comp
      (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  have hAx : ContDiffOn ℝ (d : ℕ)
      (fun x : Cartesian => evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly) S :=
    contDiffOn_evalEvenSq hI hh (fun z _ => hPosAll z) T
      (maxJet_le_of_allowedJets C5_allowedJets.2.1) (by omega)
  have hPi : ContDiffOn ℝ (d : ℕ)
      (fun x : Cartesian => ![
        comparisonRadialCoeff h T x * x 0,
        comparisonRadialCoeff h T x * x 1,
        comparisonAxialMean h T (x 2) +
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly]) S := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact hRad.mul (coordProj 0).contDiff.contDiffOn
    · exact hRad.mul (coordProj 1).contDiff.contDiffOn
    · exact hMean.add hAx
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffOn.comp
    hPi (mapsTo_univ _ _)

theorem contDiffOn_comparisonPressure {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k d : ℕ} (hh : ContDiffOn ℝ k h I) (hPos : ∀ z ∈ I, 0 < h z) (T : ℝ) (hk : 4 + d ≤ k) :
    ContDiffOn ℝ (d : ℕ) (comparisonPressure h T) {x : Cartesian | x 2 ∈ I} := by
  let S : Set Cartesian := {x : Cartesian | x 2 ∈ I}
  have hZh : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => h (x 2)) S :=
    (hh.of_le (by exact_mod_cast show d ≤ k by omega)).comp
      (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  have hP : ContDiffOn ℝ (d : ℕ)
      (fun x : Cartesian => evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) pressTaylorPoly) S :=
    contDiffOn_evalEvenSq hI hh hPos T (maxJet_le_of_allowedJets C5_allowedJets.2.2.2.2.2.2.2.2.2.2) hk
  have hJ1 : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => jet h 1 (x 2)) S := by
    have hJd := (contDiffOn_jet hI hh (show 1 ≤ k by omega)).of_le
      (Nat.cast_le.mpr (show d ≤ k - 1 by omega))
    exact hJd.comp (coordProj 2 |>.contDiff.contDiffOn) (fun _ hx => hx)
  have hIota : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => normalFactor (jet h 1 (x 2))) S := by
    have hBase : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => 1 + jet h 1 (x 2) ^ 2) S :=
      contDiffOn_const.add (hJ1.pow 2)
    have hSqrt : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => Real.sqrt (1 + jet h 1 (x 2) ^ 2)) S :=
      hBase.sqrt fun x _ => by positivity
    exact hSqrt.inv fun x _ => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hTail : ContDiffOn ℝ (d : ℕ) (fun x : Cartesian => normalTail (jet h 1 (x 2))) S := by
    refine hIota.sub ?_
    unfold normalPolynomial
    exact ((contDiffOn_const.sub ((hJ1.pow 2).div_const 2)).add
      ((contDiffOn_const.mul (hJ1.pow 4)).div_const 8))
  exact (hZh.inv fun x hx => (hPos (x 2) hx).ne').mul
    (hP.add ((contDiffOn_const (c := (2 : ℝ))).mul hTail))

theorem contDiff_comparisonVelocity {h : ℝ → ℝ} (hh : ContDiff ℝ 6 h) (hPos : ∀ z, 0 < h z) (T : ℝ) :
    ContDiff ℝ 2 (comparisonVelocity h T) := by
  rw [← contDiffOn_univ, ← Set.ofPred_true (α := Cartesian)]
  exact contDiffOn_comparisonVelocity isOpen_univ (hh.of_le (by norm_num)) hh.contDiffOn
    hPos T (k := 6) (d := 2) (by omega)

theorem contDiff_comparisonPressure {h : ℝ → ℝ} (hh : ContDiff ℝ 6 h) (hPos : ∀ z, 0 < h z) (T : ℝ) :
    ContDiff ℝ 2 (comparisonPressure h T) := by
  rw [← contDiffOn_univ, ← Set.ofPred_true (α := Cartesian)]
  exact contDiffOn_comparisonPressure isOpen_univ hh.contDiffOn (fun z _ => hPos z) T
    (k := 6) (d := 2) (by omega)

theorem continuous_comparisonBodyForce {h : ℝ → ℝ} (hh : ContDiff ℝ 6 h)
    (hPos : ∀ z, 0 < h z) (T : ℝ) :
    Continuous (comparisonBodyForce h T) := by
  have hZh : Continuous (fun x : Cartesian => h (x 2)) :=
    hh.continuous.comp (PiLp.continuous_apply 2 _ 2)
  have hJ1 : Continuous (fun x : Cartesian => jet h 1 (x 2)) :=
    (contDiff_jet hh (by decide : 1 ≤ 6)).continuous.comp (PiLp.continuous_apply 2 _ 2)
  have hJ2 : Continuous (fun x : Cartesian => jet h 2 (x 2)) :=
    (contDiff_jet hh (by decide : 2 ≤ 6)).continuous.comp (PiLp.continuous_apply 2 _ 2)
  have hRad : Continuous (fun x : Cartesian =>
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) radMomEvenPoly) := by
    rw [← continuousOn_univ, ← Set.ofPred_true (α := Cartesian)]
    exact (contDiffOn_evalEvenSq isOpen_univ hh.contDiffOn (fun z _ => hPos z) T
      (maxJet_le_of_allowedJets C5_allowedJets.2.2.2.2.2.2.1) (k := 6) (d := 0)
      (by omega)).continuousOn
  have hAxEven : Continuous (fun x : Cartesian =>
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) axMomPoly) := by
    rw [← continuousOn_univ, ← Set.ofPred_true (α := Cartesian)]
    exact (contDiffOn_evalEvenSq isOpen_univ hh.contDiffOn (fun z _ => hPos z) T
      (maxJet_le_of_allowedJets C5_allowedJets.2.2.2.2.2.2.2.1) (k := 6) (d := 0)
      (by omega)).continuousOn
  have hAxEval : Continuous (fun x : Cartesian =>
      evaluate (Real.sqrt (ρSq h x)) (T / h (x 2)) (fun j => jet h j (x 2)) axMomPoly) := by
    refine hAxEven.congr fun x => ?_
    exact evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.1
      (by unfold ρSq rSq; positivity) _ _
  have hN : Continuous (fun x : Cartesian => normalFactor (jet h 1 (x 2))) :=
    ((continuous_const.add (hJ1.pow 2)).sqrt).inv₀ fun x =>
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hTail1 : Continuous (fun x : Cartesian => normalTail (jet h 1 (x 2))) :=
    hN.sub ((continuous_const.sub ((hJ1.pow 2).div_const 2)).add
      (((hJ1.pow 4).const_mul 3).div_const 8))
  have hTailD : Continuous (fun x : Cartesian => normalTailD (jet h 1 (x 2)) (jet h 2 (x 2))) :=
    (hJ1.mul hJ2).mul ((continuous_const.sub (((hJ1.pow 2).const_mul 3).div_const 2)).sub (hN.pow 3))
  have hfR : Continuous (fun x : Cartesian =>
      -(h (x 2) ^ 3)⁻¹ * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) radMomEvenPoly) :=
    ((hZh.pow 3).inv₀ (fun x => pow_ne_zero 3 (hPos (x 2)).ne')).neg.mul hRad
  have hfZ : Continuous (fun x : Cartesian =>
      -(h (x 2) ^ 2)⁻¹ * axialResidual C5 (Real.sqrt (ρSq h x)) (T / h (x 2)) (fun j => jet h j (x 2))) := by
    have hInv := ((hZh.pow 2).inv₀ (fun x => pow_ne_zero 2 (hPos (x 2)).ne')).neg
    refine hInv.mul ?_
    unfold axialResidual
    exact hAxEval.sub ((hTailD.sub (hJ1.mul hTail1)).const_mul 2)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hfR.mul (PiLp.continuous_apply 2 _ 0)
  · exact hfR.mul (PiLp.continuous_apply 2 _ 1)
  · exact hfZ

theorem continuous_comparisonWallTraction {h : ℝ → ℝ} (hh : ContDiff ℝ 6 h)
    (hPos : ∀ z, 0 < h z) (T : ℝ) :
    Continuous (comparisonWallTraction h T) := by
  have hZh : Continuous (fun x : Cartesian => h (x 2)) :=
    hh.continuous.comp (PiLp.continuous_apply 2 _ 2)
  have hJ (j : ℕ) (hj : j ≤ 5) : Continuous (fun x : Cartesian => jet h j (x 2)) :=
    (contDiff_jet hh (hj.trans (by decide : 5 ≤ 6))).continuous.comp (PiLp.continuous_apply 2 _ 2)
  have hJ1 := hJ 1 (by decide)
  have hJ2 := hJ 2 (by decide)
  have hIota : Continuous (fun x : Cartesian => inverseSlope h (x 2)) :=
    ((continuous_const.add ((hh.continuous_deriv (by norm_num)).comp
      (PiLp.continuous_apply 2 _ 2) |>.pow 2)).sqrt).inv₀ fun x =>
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hN : Continuous (fun x : Cartesian => normalFactor (jet h 1 (x 2))) :=
    ((continuous_const.add (hJ1.pow 2)).sqrt).inv₀ fun x =>
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hTail1 : Continuous (fun x : Cartesian => normalTail (jet h 1 (x 2))) :=
    hN.sub ((continuous_const.sub ((hJ1.pow 2).div_const 2)).add (((hJ1.pow 4).const_mul 3).div_const 8))
  have hTail3 : Continuous (fun x : Cartesian => normalCubeTail (jet h 1 (x 2))) :=
    (hN.pow 3).sub ((continuous_const.sub (((hJ1.pow 2).const_mul 3).div_const 2)).add
      (((hJ1.pow 4).const_mul 15).div_const 8))
  have hEval1 (p : Expansion) (hp : ∀ t ∈ p, ∀ j ∈ t.powers.jets, j ≤ 5) :
      Continuous (fun x : Cartesian => evaluate 1 (T / h (x 2)) (fun j => jet h j (x 2)) p) := by
    have hθ : Continuous (fun x : Cartesian => T / h (x 2)) :=
      continuous_const.div hZh (fun x => (hPos (x 2)).ne')
    induction p with
    | nil => simp [evaluate]; exact continuous_const
    | cons t p ih =>
      have ht : Continuous (fun x : Cartesian => t.eval 1 (T / h (x 2)) (fun j => jet h j (x 2))) := by
        have hList : ∀ js : List ℕ, (∀ j ∈ js, j ≤ 5) →
            Continuous (fun x : Cartesian => (js.map fun j => jet h j (x 2)).prod) := by
          intro js hjs
          induction js with
          | nil => simp; exact continuous_const
          | cons j js ihJ =>
            simp only [List.map_cons, List.prod_cons]
            exact (hJ j (hjs j List.mem_cons_self)).mul (ihJ fun u hu => hjs u (List.mem_cons_of_mem _ hu))
        simp only [Term.eval, Powers.eval, one_pow, one_mul]
        exact continuous_const.mul ((hθ.pow _).mul
          (hList t.powers.jets (hp t List.mem_cons_self)))
      exact ht.add (ih fun u hu => hp u (List.mem_cons_of_mem _ hu))
  have hwR : Continuous (fun x : Cartesian =>
      (inverseSlope h (x 2) / h (x 2) ^ 2) * wallResidual C5 (T / h (x 2)) (fun j => jet h j (x 2))) := by
    refine (hIota.div (hZh.pow 2) fun x => pow_ne_zero 2 (hPos (x 2)).ne').mul ?_
    unfold wallResidual
    exact ((hEval1 (radialTraction C5) (maxJet_le_of_allowedJets C5_allowedJets.2.2.2.2.2.2.2.2.1)).sub
      hTail1).sub (hJ2.mul hTail3)
  have hwZ : Continuous (fun x : Cartesian =>
      (inverseSlope h (x 2) / h (x 2)) * wallAxialResidual (T / h (x 2)) (fun j => jet h j (x 2))) := by
    refine (hIota.div hZh fun x => (hPos (x 2)).ne').mul ?_
    unfold wallAxialResidual
    exact ((hEval1 axialTractionPoly (maxJet_le_of_allowedJets C5_allowedJets.2.2.2.2.2.2.2.2.2.1)).add
      (hJ1.mul hTail1)).add ((hJ1.mul hJ2).mul hTail3)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hwR.mul (PiLp.continuous_apply 2 _ 0)
  · exact hwR.mul (PiLp.continuous_apply 2 _ 1)
  · exact hwZ

/-! ## Symmetry and periodicity -/

private theorem rSq_rotateCartesian (θ : ℝ) (x : Cartesian) : rSq (rotateCartesian θ x) = rSq x := by
  unfold rSq rotateCartesian
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * (Real.cos_sq_add_sin_sq θ)

@[simp]
private theorem rotateCartesian_two (θ : ℝ) (x : Cartesian) : (rotateCartesian θ x) 2 = x 2 := rfl

theorem comparisonVelocity_rotation (h : ℝ → ℝ) (T θ : ℝ) (x : Cartesian) :
    comparisonVelocity h T (rotateCartesian θ x) = rotateCartesian θ (comparisonVelocity h T x) := by
  have hCoeff : comparisonRadialCoeff h T (rotateCartesian θ x) = comparisonRadialCoeff h T x := by
    simp only [comparisonRadialCoeff, ρSq, rSq_rotateCartesian, rotateCartesian_two]
  ext i
  fin_cases i
  · rw [comparisonVelocity, hCoeff]
    simp [comparisonVelocity, rotateCartesian]
    ring
  · rw [comparisonVelocity, hCoeff]
    simp [comparisonVelocity, rotateCartesian]
    ring
  · simp [comparisonVelocity, ρSq, rSq_rotateCartesian]

theorem comparisonVelocity_swirlFree (h : ℝ → ℝ) (T : ℝ) (x : Cartesian) :
    -x 1 * comparisonVelocity h T x 0 + x 0 * comparisonVelocity h T x 1 = 0 := by
  simp only [comparisonVelocity, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem comparisonPressure_rotation (h : ℝ → ℝ) (T θ : ℝ) (x : Cartesian) :
    comparisonPressure h T (rotateCartesian θ x) = comparisonPressure h T x := by
  simp only [comparisonPressure, ρSq, rSq_rotateCartesian, rotateCartesian_two]

theorem comparisonBodyForce_rotation (h : ℝ → ℝ) (T θ : ℝ) (x : Cartesian) :
    comparisonBodyForce h T (rotateCartesian θ x) = rotateCartesian θ (comparisonBodyForce h T x) := by
  have hr : ρSq h (rotateCartesian θ x) = ρSq h x := by
    simp only [ρSq, rSq_rotateCartesian, rotateCartesian_two]
  ext i
  fin_cases i
  · rw [comparisonBodyForce, comparisonBodyForce, hr]
    simp [rotateCartesian]
    ring
  · rw [comparisonBodyForce, comparisonBodyForce, hr]
    simp [rotateCartesian]
    ring
  · rw [comparisonBodyForce, comparisonBodyForce, hr]
    simp [rotateCartesian]

private theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro z
  have heq : (fun y => f (y + L)) = f := funext fun y => hf y
  rw [← deriv_comp_add_const f L z, heq]

theorem periodic_iteratedDeriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) L := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    intro z
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih z

theorem jet_periodic {h : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic h L) (j : ℕ) :
    Function.Periodic (jet h j) L := by
  intro z
  unfold jet
  rw [hp z, periodic_iteratedDeriv hp j z]

@[simp]
private theorem addAxialShift_coord (x : Cartesian) (L : ℝ) :
    (x + L • basisVec 2) 0 = x 0 ∧
    (x + L • basisVec 2) 1 = x 1 ∧
    (x + L • basisVec 2) 2 = x 2 + L := by
  simp

theorem rSq_add_axial (x : Cartesian) (L : ℝ) :
    rSq (x + L • basisVec 2) = rSq x := by
  unfold rSq
  simp

theorem ρSq_add_axial {h : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic h L) (x : Cartesian) :
    ρSq h (x + L • basisVec 2) = ρSq h x := by
  unfold ρSq
  rw [rSq_add_axial, (addAxialShift_coord x L).2.2, hp (x 2)]

theorem comparisonBaseStrain_periodic {h : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic h L) (T : ℝ) :
    Function.Periodic (comparisonBaseStrain h T) L := by
  intro z
  unfold comparisonBaseStrain
  rw [hp z]
  simp_rw [jet_periodic hp _ z]

theorem comparisonVelocity_periodic_shift {h : ℝ → ℝ} {L : ℝ}
    (hh : ContDiff ℝ 5 h) (hPos : ∀ z, 0 < h z) (hp : Function.Periodic h L) (T : ℝ)
    (x : Cartesian) :
    comparisonVelocity h T (x + L • basisVec 2) =
      comparisonVelocity h T x + comparisonAxialMean h T L • basisVec 2 := by
  have hb : Continuous (comparisonBaseStrain h T) := by
    rw [← contDiffOn_univ] at hh
    exact continuousOn_univ.mp
      (contDiffOn_comparisonBaseStrain isOpen_univ hh (fun z _ => hPos z) T (k := 5) (d := 1)
        (by omega)).continuousOn
  have hShiftMean : comparisonAxialMean h T (x 2 + L) =
      comparisonAxialMean h T (x 2) + comparisonAxialMean h T L :=
    comparisonMean_shift hh.continuous hb hPos hp (comparisonBaseStrain_periodic hp T) (x 2)
  have hCoeff : comparisonRadialCoeff h T (x + L • basisVec 2) =
      comparisonRadialCoeff h T x := by
    unfold comparisonRadialCoeff
    rw [ρSq_add_axial hp, (addAxialShift_coord x L).2.2, hp (x 2)]
    simp_rw [jet_periodic hp _ (x 2)]
  have hAxEv : evalEvenSq (ρSq h (x + L • basisVec 2))
      (T / h ((x + L • basisVec 2) 2))
      (fun j => jet h j ((x + L • basisVec 2) 2)) velAxPoly =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly := by
    rw [ρSq_add_axial hp, (addAxialShift_coord x L).2.2, hp (x 2)]
    simp_rw [jet_periodic hp _ (x 2)]
  ext i
  have hCases : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → P i := fun P p0 p1 p2 => by
    fin_cases i <;> [exact p0; exact p1; exact p2]
  refine hCases (fun k : Fin 3 =>
    (comparisonVelocity h T (x + L • basisVec 2)).ofLp k =
      (comparisonVelocity h T x + comparisonAxialMean h T L • basisVec 2).ofLp k) ?_ ?_ ?_
  · simp [comparisonVelocity, hCoeff]
  · simp [comparisonVelocity, hCoeff]
  · have hL : (comparisonVelocity h T (x + L • basisVec 2)).ofLp 2 =
        comparisonAxialMean h T ((x + L • basisVec 2) 2) +
          evalEvenSq (ρSq h (x + L • basisVec 2)) (T / h ((x + L • basisVec 2) 2))
            (fun j => jet h j ((x + L • basisVec 2) 2)) velAxPoly := rfl
    have hR : (comparisonVelocity h T x + comparisonAxialMean h T L • basisVec 2).ofLp 2 =
        comparisonAxialMean h T (x 2) +
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly +
          comparisonAxialMean h T L := by
      rw [PiLp.add_apply]
      change comparisonAxialMean h T (x 2) +
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) velAxPoly +
          comparisonAxialMean h T L * (basisVec 2).ofLp 2 = _
      simp [basisVec]
    rw [hL, hR, hAxEv, (addAxialShift_coord x L).2.2, hShiftMean]
    ring

theorem fderiv_comparisonVelocity_periodic {h : ℝ → ℝ} {L : ℝ}
    (hh : ContDiff ℝ 5 h) (hPos : ∀ z, 0 < h z) (hp : Function.Periodic h L) (T : ℝ)
    (x : Cartesian) :
    fderiv ℝ (comparisonVelocity h T) (x + L • basisVec 2) =
      fderiv ℝ (comparisonVelocity h T) x := by
  let k := L • (basisVec 2 : Cartesian)
  have hFun : (fun y => comparisonVelocity h T (y + k)) =
      fun y => comparisonVelocity h T y + comparisonAxialMean h T L • basisVec 2 :=
    funext fun y => comparisonVelocity_periodic_shift hh hPos hp T y
  have hL : fderiv ℝ (fun y => comparisonVelocity h T (y + k)) x =
      fderiv ℝ (comparisonVelocity h T) (x + k) :=
    fderiv_comp_add_right (f := comparisonVelocity h T) k
  have hR : fderiv ℝ (fun y => comparisonVelocity h T y + comparisonAxialMean h T L • basisVec 2) x =
      fderiv ℝ (comparisonVelocity h T) x :=
    fderiv_add_const (comparisonAxialMean h T L • basisVec 2)
  rw [← hL, hFun, hR]

theorem comparisonPressure_periodic {h : ℝ → ℝ} {L : ℝ}
    (hp : Function.Periodic h L) (T : ℝ) (x : Cartesian) :
    comparisonPressure h T (x + L • basisVec 2) = comparisonPressure h T x := by
  unfold comparisonPressure
  rw [ρSq_add_axial hp, (addAxialShift_coord x L).2.2, hp (x 2)]
  simp_rw [jet_periodic hp _ (x 2)]

theorem comparisonBodyForce_periodic {h : ℝ → ℝ} {L : ℝ}
    (hp : Function.Periodic h L) (T : ℝ) (x : Cartesian) :
    comparisonBodyForce h T (x + L • basisVec 2) = comparisonBodyForce h T x := by
  unfold comparisonBodyForce
  dsimp only
  rw [ρSq_add_axial hp, (addAxialShift_coord x L).2.2, hp (x 2)]
  simp_rw [jet_periodic hp _ (x 2)]
  ext i
  fin_cases i <;> simp

theorem comparisonWallTraction_periodic {h : ℝ → ℝ} {L : ℝ}
    (hp : Function.Periodic h L) (T : ℝ) (x : Cartesian) :
    comparisonWallTraction h T (x + L • basisVec 2) = comparisonWallTraction h T x := by
  unfold comparisonWallTraction inverseSlope
  dsimp only
  rw [(addAxialShift_coord x L).2.2, hp (x 2), periodic_deriv hp (x 2)]
  simp_rw [jet_periodic hp _ (x 2)]
  ext i
  fin_cases i <;> simp

/-! ## Calculus of `axialRawE`, `scalarPolyField`, and `radialPolyField` -/

private theorem hasDerivAt_jet_list {h : ℝ → ℝ} {z : ℝ} {js : List ℕ}
    (hh₀ : DifferentiableAt ℝ h z) (hz : h z ≠ 0)
    (hjs : ∀ j ∈ js, 1 ≤ j ∧ DifferentiableAt ℝ (iteratedDeriv j h) z) :
    HasDerivAt (fun y => (js.map fun j => jet h j y).prod)
      ((h z)⁻¹ * (((js.sum : ℝ) - js.length) * jet h 1 z * (js.map fun j => jet h j z).prod +
        ((raiseOneJ js).map fun ks => (ks.map fun k => jet h k z).prod).sum)) z := by
  induction js with
  | nil => simp [raiseOneJ, hasDerivAt_const]
  | cons j js ih =>
    have hj := hjs j List.mem_cons_self
    have hRest : ∀ k ∈ js, 1 ≤ k ∧ DifferentiableAt ℝ (iteratedDeriv k h) z :=
      fun k hk => hjs k (List.mem_cons_of_mem _ hk)
    have hJetD : HasDerivAt (jet h j)
        ((h z)⁻¹ * (((j - 1 : ℕ) : ℝ) * jet h 1 z * jet h j z + jet h (j + 1) z)) z := by
      have hd := D_jet hj.1 hh₀ hj.2
      rw [D] at hd
      refine (differentiableAt_jet hh₀ hj.2).hasDerivAt.congr_deriv ?_
      exact (eq_div_iff hz).mpr (by rw [mul_comm, hd]) |>.trans (by ring)
    have hProdD := hJetD.mul (ih hRest)
    refine hProdD.congr_deriv ?_
    have hRaise : ((raiseOneJ (j :: js)).map fun ks => (ks.map fun k => jet h k z).prod).sum =
        jet h (j + 1) z * (js.map fun k => jet h k z).prod +
          jet h j z * ((raiseOneJ js).map fun ks => (ks.map fun k => jet h k z).prod).sum := by
      simp only [raiseOneJ, List.map_cons, List.sum_cons, prod_sortJetsE, List.map_map,
        Function.comp_def, List.prod_cons]
      congr 1
      clear hProdD hJetD ih hRest hjs hj
      induction js with
      | nil => simp [raiseOneJ]
      | cons k ks _ =>
        have hSumMul : ∀ (L : List (List ℕ)),
            (L.map fun x => ((insertJetE j x).map fun i => jet h i z).prod).sum =
              jet h j z * (L.map fun x => (x.map fun i => jet h i z).prod).sum := by
          intro L
          induction L with
          | nil => simp
          | cons l ls ihl =>
            rw [List.map_cons, List.sum_cons, prod_insertJetE, ihl, List.map_cons, List.sum_cons,
              mul_add]
        exact hSumMul (raiseOneJ (k :: ks))
    have hjNat : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      cases j with
      | zero => omega
      | succ n => simp
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, hRaise, hjNat]
    ring

theorem hasDerivAt_axialRawE {h : ℝ → ℝ} {z T s0 : ℝ} {m : ℕ} {p : Expansion}
    (hpEven : isEvenRadial p) (hpJets : allowedJets m p)
    (hh₀ : DifferentiableAt ℝ h z) (hz : h z ≠ 0)
    (hhJets : ∀ j, 1 ≤ j → j ≤ m → DifferentiableAt ℝ (iteratedDeriv j h) z)
    (d : ℤ) :
    HasDerivAt (fun y => h y ^ d * evalEvenSq (s0 / h y ^ 2) (T / h y) (fun j => jet h j y) p)
      (h z ^ (d - 1) * evalEvenSq (s0 / h z ^ 2) (T / h z) (fun j => jet h j z)
        (axialRawE (d : ℚ) p)) z := by
  have hTermD : ∀ t ∈ p, HasDerivAt
      (fun y => h y ^ d * ((t.coeff : ℝ) * (s0 / h y ^ 2) ^ (t.powers.radial / 2) *
        (T / h y) ^ t.powers.force * (t.powers.jets.map fun j => jet h j y).prod))
      (h z ^ (d - 1) * evalEvenSq (s0 / h z ^ 2) (T / h z) (fun j => jet h j z)
        (termAxialE (d : ℚ) t)) z := by
    intro t ht
    have htEven : t.powers.radial = 2 * (t.powers.radial / 2) := by
      have := hpEven t ht; omega
    let kExp : ℤ := d - (t.powers.radial : ℤ) - (t.powers.force : ℤ)
    let C0 : ℝ := (t.coeff : ℝ) * s0 ^ (t.powers.radial / 2) * T ^ t.powers.force
    have hEq : (fun y => h y ^ d * ((t.coeff : ℝ) * (s0 / h y ^ 2) ^ (t.powers.radial / 2) *
          (T / h y) ^ t.powers.force * (t.powers.jets.map fun j => jet h j y).prod)) =ᶠ[𝓝 z]
        (fun y => C0 * (h y ^ kExp * (t.powers.jets.map fun j => jet h j y).prod)) := by
      filter_upwards [(hh₀.continuousAt.eventually_ne hz)] with y hy
      have hPow2 : (h y ^ 2) ^ (t.powers.radial / 2) = h y ^ t.powers.radial := by
        rw [← pow_mul, ← htEven]
      simp only [C0, kExp, div_pow, hPow2, zpow_sub₀ hy, zpow_natCast]
      field_simp [hy]
    have hkD : HasDerivAt (fun y => h y ^ kExp) ((kExp : ℝ) * h z ^ (kExp - 1) * deriv h z) z := by
      simpa only [Function.comp_def, mul_assoc, mul_comm] using
        (hasDerivAt_zpow kExp (h z) (Or.inl hz)).comp z hh₀.hasDerivAt
    have hJetL := hasDerivAt_jet_list hh₀ hz fun j hj =>
      ⟨(hpJets t ht).2 j hj |>.1, hhJets j ((hpJets t ht).2 j hj |>.1) ((hpJets t ht).2 j hj |>.2)⟩
    have hMain := ((hkD.mul hJetL).const_mul C0).congr_of_eventuallyEq hEq
    refine hMain.congr_deriv ?_
    have hSumRaise : evalEvenSq (s0 / h z ^ 2) (T / h z) (fun j => jet h j z)
        ((raiseOneJ t.powers.jets).map fun js => ⟨{ t.powers with jets := js }, t.coeff⟩) =
        (t.coeff : ℝ) * (s0 / h z ^ 2) ^ (t.powers.radial / 2) * (T / h z) ^ t.powers.force *
          ((raiseOneJ t.powers.jets).map fun ks => (ks.map fun k => jet h k z).prod).sum := by
      clear hMain hJetL hkD hEq
      induction (raiseOneJ t.powers.jets) with
      | nil => simp [evalEvenSq]
      | cons js jss ih =>
        simp only [List.map_cons, evalEvenSq_cons, List.sum_cons, ih]
        ring
    simp only [termAxialE, evalEvenSq_cons, hSumRaise, prod_insertJetE]
    have hPow2 : (h z ^ 2) ^ (t.powers.radial / 2) = h z ^ t.powers.radial := by
      rw [← pow_mul, ← htEven]
    have hJet1 : jet h 1 z = deriv h z := jet_one h z
    simp only [C0, kExp, div_pow, hPow2, zpow_sub₀ hz, zpow_natCast, Int.cast_sub, Int.cast_natCast,
      Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, hJet1]
    field_simp [hz]
    ring
  induction p with
  | nil => simpa [evalEvenSq, axialRawE] using hasDerivAt_const z (0 : ℝ)
  | cons t p ih =>
    have hRest := ih (fun u hu => hpEven u (List.mem_cons_of_mem _ hu))
      (fun u hu => hpJets u (List.mem_cons_of_mem _ hu))
      (fun u hu => hTermD u (List.mem_cons_of_mem _ hu))
    have hFirst := hTermD t List.mem_cons_self
    have hLHS : (fun y => h y ^ d * evalEvenSq (s0 / h y ^ 2) (T / h y) (fun j => jet h j y) (t :: p)) =
        fun y => h y ^ d * ((t.coeff : ℝ) * (s0 / h y ^ 2) ^ (t.powers.radial / 2) *
          (T / h y) ^ t.powers.force * (t.powers.jets.map fun j => jet h j y).prod) +
          h y ^ d * evalEvenSq (s0 / h y ^ 2) (T / h y) (fun j => jet h j y) p := by
      funext y; simp only [evalEvenSq_cons, mul_add]
    rw [hLHS]
    refine (hFirst.add hRest).congr_deriv ?_
    simp only [axialRawE, List.flatMap_cons, evalEvenSq_append, mul_add]

/-! ## Spatial derivatives, divergence, Laplacian, and wall traction -/

def perpVec (x : Cartesian) : Cartesian := WithLp.toLp 2 ![x 0, x 1, 0]

def perpProj : Cartesian →L[ℝ] Cartesian :=
  (coordProj 0).smulRight (basisVec 0) +
    (coordProj 1).smulRight (basisVec 1)

@[simp]
theorem perpProj_apply (x : Cartesian) : perpProj x = perpVec x := by
  ext i
  fin_cases i <;> simp [perpProj, perpVec]

theorem hasFDerivAt_perpVec (x : Cartesian) : HasFDerivAt perpVec perpProj x := by
  simpa only [← funext perpProj_apply] using perpProj.hasFDerivAt

def scalarPolyField (d : ℤ) (h : ℝ → ℝ) (T : ℝ) (p : Expansion) (x : Cartesian) : ℝ :=
  h (x 2) ^ d * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) p

def radialPolyField (d : ℤ) (h : ℝ → ℝ) (T : ℝ) (p : Expansion) (x : Cartesian) : Cartesian :=
  scalarPolyField d h T p x • perpVec x

theorem hasFDerivAt_scalarPolyField {h : ℝ → ℝ} {T : ℝ} {m : ℕ} {p : Expansion}
    (hpEven : isEvenRadial p) (hpJets : allowedJets m p) {x : Cartesian}
    (hh₀ : DifferentiableAt ℝ h (x 2)) (hx : h (x 2) ≠ 0)
    (hhJets : ∀ j, 1 ≤ j → j ≤ m → DifferentiableAt ℝ (iteratedDeriv j h) (x 2)) (d : ℤ) :
    HasFDerivAt (scalarPolyField d h T p)
      ((scalarPolyField (d - 2) h T (radDerivEvenOpE p) x) •
          ((x 0) • coordProj 0 +
            (x 1) • coordProj 1) +
        (scalarPolyField (d - 1) h T (axialRawE (d : ℚ) p) x) •
          coordProj 2) x := by
  let p0 := coordProj 0
  let p1 := coordProj 1
  let p2 := coordProj 2
  let drSq : Cartesian →L[ℝ] ℝ := (2 * x 0) • p0 + (2 * x 1) • p1
  have hrSq : HasFDerivAt rSq drSq x := by
    have h0 : HasFDerivAt (fun y : Cartesian => y 0 ^ 2) ((2 * x 0) • p0) x :=
      ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by ext v; simp [p0])
    have h1 : HasFDerivAt (fun y : Cartesian => y 1 ^ 2) ((2 * x 1) • p1) x :=
      ((p1.hasFDerivAt (x := x)).pow 2).congr_fderiv (by ext v; simp [p1])
    exact h0.add h1
  let cTerm (t : Term) (z : ℝ) : ℝ :=
    (t.coeff : ℝ) * h z ^ (d - 2 * ((t.powers.radial / 2 : ℕ) : ℤ)) *
      (T / h z) ^ t.powers.force * (t.powers.jets.map fun j => jet h j z).prod
  have hZTerm (t : Term) (ht : t ∈ p) : DifferentiableAt ℝ (cTerm t) (x 2) := by
    have hPow : DifferentiableAt ℝ (fun z => h z ^ (d - 2 * ((t.powers.radial / 2 : ℕ) : ℤ))) (x 2) :=
      ((hasDerivAt_zpow _ (h (x 2)) (Or.inl hx)).comp (x 2) hh₀.hasDerivAt).differentiableAt
    have hF : DifferentiableAt ℝ (fun z => (T / h z) ^ t.powers.force) (x 2) :=
      ((differentiableAt_const T).div hh₀ hx).pow _
    have hJ : DifferentiableAt ℝ (fun z => (t.powers.jets.map fun j => jet h j z).prod) (x 2) :=
      (hasDerivAt_jet_list hh₀ hx fun j hj =>
        ⟨(hpJets t ht).2 j hj |>.1, hhJets j ((hpJets t ht).2 j hj |>.1) ((hpJets t ht).2 j hj |>.2)⟩).differentiableAt
    exact (((differentiableAt_const _).mul hPow).mul hF).mul hJ
  have hTermSplit (t : Term) :
      (fun y : Cartesian => h (y 2) ^ d * ((t.coeff : ℝ) * (rSq y / h (y 2) ^ 2) ^ (t.powers.radial / 2) *
          (T / h (y 2)) ^ t.powers.force * (t.powers.jets.map fun j => jet h j (y 2)).prod)) =ᶠ[𝓝 x]
        (fun y : Cartesian => cTerm t (y 2) * rSq y ^ (t.powers.radial / 2)) := by
    have hc2 : ContinuousAt (fun y : Cartesian => y 2) x := p2.continuous.continuousAt
    have hNear : {y : Cartesian | h (y 2) ≠ 0} ∈ 𝓝 x :=
      (hh₀.continuousAt.tendsto.comp hc2.tendsto).eventually_ne hx
    filter_upwards [hNear] with y hy
    have hPow2 : (h (y 2) ^ 2) ^ (t.powers.radial / 2) =
        h (y 2) ^ ((2 : ℤ) * ((t.powers.radial / 2 : ℕ) : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
    simp only [cTerm, div_pow, hPow2, zpow_sub₀ hy]
    field_simp [hy]
  have hRadTerm (t : Term) (ht : t ∈ p) :
      HasFDerivAt (fun y : Cartesian => cTerm t (y 2) * rSq y ^ (t.powers.radial / 2))
        ((deriv (cTerm t) (x 2) * rSq x ^ (t.powers.radial / 2)) • p2 +
          (cTerm t (x 2) * ((if 2 ≤ t.powers.radial then
            (t.powers.radial : ℝ) * rSq x ^ (t.powers.radial / 2 - 1) else 0))) •
            ((x 0) • p0 + (x 1) • p1)) x := by
    have hcz : HasFDerivAt (fun y : Cartesian => cTerm t (y 2)) (deriv (cTerm t) (x 2) • p2) x := by
      simpa only [p2, coordProj_apply, Function.comp_def, smul_eq_mul] using
        ((hZTerm t ht).hasDerivAt.comp_hasFDerivAt x (p2.hasFDerivAt (x := x)))
    have hrPow : HasFDerivAt (fun y : Cartesian => rSq y ^ (t.powers.radial / 2))
        ((((t.powers.radial / 2 : ℕ) : ℝ) * rSq x ^ (t.powers.radial / 2 - 1)) • drSq) x := by
      simpa only [nsmul_eq_mul, mul_smul] using hrSq.pow (t.powers.radial / 2)
    have hProd := hcz.mul hrPow
    refine hProd.congr_fderiv ?_
    have htEven := hpEven t ht
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, drSq, p0, p1, p2, coordProj_apply]
    by_cases h2 : 2 ≤ t.powers.radial
    · have hMul : (2 * ((t.powers.radial / 2 : ℕ) : ℝ)) = (t.powers.radial : ℝ) := by
        have hEqNat : 2 * (t.powers.radial / 2) = t.powers.radial := by omega
        exact_mod_cast hEqNat
      simp only [h2, ↓reduceIte]
      linear_combination (cTerm t (x 2) * rSq x ^ (t.powers.radial / 2 - 1) *
        (x 0 * v 0 + x 1 * v 1)) * hMul
    · have hZero : t.powers.radial / 2 = 0 := by omega
      simp only [h2, ↓reduceIte, hZero, Nat.cast_zero, zero_mul, zero_add, mul_zero]
      ring
  have hAxSlice := hasDerivAt_axialRawE (T := T) hpEven hpJets hh₀ hx hhJets (s0 := rSq x) d
  have hZSum : (p.map fun t => deriv (cTerm t) (x 2) * rSq x ^ (t.powers.radial / 2)).sum =
      scalarPolyField (d - 1) h T (axialRawE (d : ℚ) p) x := by
    have hEqFun : (fun y => h y ^ d * evalEvenSq (rSq x / h y ^ 2) (T / h y) (fun j => jet h j y) p) =ᶠ[𝓝 (x 2)]
        (fun y => (p.map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) := by
      filter_upwards [(hh₀.continuousAt.eventually_ne hx)] with y hy
      clear hRadTerm hTermSplit hrSq hAxSlice hZTerm
      induction p with
      | nil => simp [evalEvenSq]
      | cons t p ih =>
        have hRest := ih (fun u hu => hpEven u (List.mem_cons_of_mem _ hu))
          (fun u hu => hpJets u (List.mem_cons_of_mem _ hu))
        simp only [evalEvenSq_cons, mul_add, List.map_cons, List.sum_cons] at hRest ⊢
        rw [hRest]
        congr 1
        have hPow2 : (h y ^ 2) ^ (t.powers.radial / 2) =
            h y ^ ((2 : ℤ) * ((t.powers.radial / 2 : ℕ) : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
        simp only [cTerm, div_pow, hPow2, zpow_sub₀ hy]
        field_simp [hy]
    have hDiffMap : ∀ q : Expansion, (∀ u ∈ q, DifferentiableAt ℝ (cTerm u) (x 2)) →
        DifferentiableAt ℝ
          (fun y => (q.map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) (x 2) := by
      intro q hq
      induction q with
      | nil => simp [differentiableAt_const]
      | cons u q ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((hq u List.mem_cons_self).mul_const _).add
          (ih fun v hv => hq v (List.mem_cons_of_mem _ hv))
    have hSumDeriv :
        deriv (fun y => (p.map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) (x 2) =
          (p.map fun t => deriv (cTerm t) (x 2) * rSq x ^ (t.powers.radial / 2)).sum := by
      clear hEqFun hAxSlice hRadTerm hTermSplit hpEven hpJets
      induction p with
      | nil => simp
      | cons t p ih =>
        have hd1 : DifferentiableAt ℝ (fun y => cTerm t y * rSq x ^ (t.powers.radial / 2)) (x 2) :=
          (hZTerm t List.mem_cons_self).mul_const _
        have hd2 : DifferentiableAt ℝ
            (fun y => (p.map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) (x 2) :=
          hDiffMap p fun u hu => hZTerm u (List.mem_cons_of_mem _ hu)
        have hEqSum :
            (fun y => ((t :: p).map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) =
              (fun y => cTerm t y * rSq x ^ (t.powers.radial / 2)) +
                (fun y => (p.map fun t => cTerm t y * rSq x ^ (t.powers.radial / 2)).sum) := rfl
        rw [hEqSum, deriv_add hd1 hd2, deriv_mul_const (hZTerm t List.mem_cons_self)]
        simp only [List.map_cons, List.sum_cons, ih (fun u hu => hZTerm u (List.mem_cons_of_mem _ hu))]
    exact ((hAxSlice.congr_of_eventuallyEq hEqFun.symm).deriv.symm.trans hSumDeriv).symm
  have hRadSum : (p.map fun t => cTerm t (x 2) *
      (if 2 ≤ t.powers.radial then (t.powers.radial : ℝ) * rSq x ^ (t.powers.radial / 2 - 1) else 0)).sum =
      scalarPolyField (d - 2) h T (radDerivEvenOpE p) x := by
    clear hZSum hAxSlice hRadTerm hTermSplit hZTerm
    unfold scalarPolyField radDerivEvenOpE ρSq
    rw [mul_comm (h (x 2) ^ (d - 2))]
    induction p with
    | nil => simp [evalEvenSq]
    | cons t p ih =>
      have hRest := ih (fun u hu => hpEven u (List.mem_cons_of_mem _ hu))
        (fun u hu => hpJets u (List.mem_cons_of_mem _ hu))
      by_cases h2 : 2 ≤ t.powers.radial
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, h2, decide_true, ↓reduceIte,
          evalEvenSq_cons, add_mul, hRest]
        congr 1
        have htEven : t.powers.radial = 2 * (t.powers.radial / 2) := by
          have := hpEven t List.mem_cons_self; omega
        have hDiv : (t.powers.radial - 2) / 2 = t.powers.radial / 2 - 1 := by omega
        simp only [cTerm, hDiv, div_pow, ← pow_mul]
        have hPow2 : 2 * (t.powers.radial / 2 - 1) = t.powers.radial - 2 := by omega
        have hPow2' : (2 * ((t.powers.radial / 2 : ℕ) : ℤ)) = t.powers.radial := by
          exact_mod_cast htEven.symm
        rw [hPow2, hPow2']
        have hSub : h (x 2) ^ (d - (t.powers.radial : ℤ)) =
            h (x 2) ^ (d - 2) * ((h (x 2) ^ (t.powers.radial - 2))⁻¹) := by
          rw [← zpow_natCast, ← div_eq_mul_inv, ← zpow_sub₀ hx]
          congr 1
          omega
        rw [hSub]
        field_simp [hx]
        push_cast
        ring
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, h2, decide_false, Bool.false_eq_true,
          ↓reduceIte, mul_zero, zero_add, hRest]
  have hMain : HasFDerivAt
      (fun y : Cartesian => (p.map fun t => h (y 2) ^ d * ((t.coeff : ℝ) *
        (rSq y / h (y 2) ^ 2) ^ (t.powers.radial / 2) * (T / h (y 2)) ^ t.powers.force *
        (t.powers.jets.map fun j => jet h j (y 2)).prod)).sum)
      ((p.map fun t => deriv (cTerm t) (x 2) * rSq x ^ (t.powers.radial / 2)).sum • p2 +
        (p.map fun t => cTerm t (x 2) * (if 2 ≤ t.powers.radial then
          (t.powers.radial : ℝ) * rSq x ^ (t.powers.radial / 2 - 1) else 0)).sum •
          ((x 0) • p0 + (x 1) • p1)) x := by
    clear hRadSum hZSum hAxSlice hZTerm
    induction p with
    | nil => simp [hasFDerivAt_const]
    | cons t p ih =>
      have hFirst := (hRadTerm t List.mem_cons_self).congr_of_eventuallyEq (hTermSplit t)
      have hRest := ih (fun u hu => hpEven u (List.mem_cons_of_mem _ hu))
        (fun u hu => hpJets u (List.mem_cons_of_mem _ hu))
        (fun u hu => hRadTerm u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons, List.sum_cons, add_smul]
      refine (hFirst.add hRest).congr_fderiv ?_
      abel
  have hEqMain : scalarPolyField d h T p =
      fun y : Cartesian => (p.map fun t => h (y 2) ^ d * ((t.coeff : ℝ) *
        (rSq y / h (y 2) ^ 2) ^ (t.powers.radial / 2) * (T / h (y 2)) ^ t.powers.force *
        (t.powers.jets.map fun j => jet h j (y 2)).prod)).sum := by
    clear hpEven hpJets hZTerm hRadTerm hAxSlice hZSum hRadSum hMain hTermSplit
    funext y
    unfold scalarPolyField evalEvenSq ρSq
    induction p with
    | nil => simp
    | cons t p ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ← ih]
  rw [← hEqMain, hRadSum, hZSum] at hMain
  exact hMain.congr_fderiv (add_comm _ _)

theorem hasFDerivAt_radialPolyField {h : ℝ → ℝ} {T : ℝ} {m : ℕ} {p : Expansion}
    (hpEven : isEvenRadial p) (hpJets : allowedJets m p) {x : Cartesian}
    (hh₀ : DifferentiableAt ℝ h (x 2)) (hx : h (x 2) ≠ 0)
    (hhJets : ∀ j, 1 ≤ j → j ≤ m → DifferentiableAt ℝ (iteratedDeriv j h) (x 2)) (d : ℤ) :
    HasFDerivAt (radialPolyField d h T p)
      (((scalarPolyField (d - 2) h T (radDerivEvenOpE p) x) •
          ((x 0) • coordProj 0 +
            (x 1) • coordProj 1) +
        (scalarPolyField (d - 1) h T (axialRawE (d : ℚ) p) x) •
          coordProj 2).smulRight (perpVec x) +
        scalarPolyField d h T p x • perpProj) x :=
  ((hasFDerivAt_scalarPolyField hpEven hpJets hh₀ hx hhJets d).smul
    (hasFDerivAt_perpVec x)).congr_fderiv (add_comm _ _)

theorem divergenceOf_radialPolyField {h : ℝ → ℝ} {T : ℝ} {m : ℕ} {p : Expansion}
    (hpEven : isEvenRadial p) (hpJets : allowedJets m p) {x : Cartesian}
    (hh₀ : DifferentiableAt ℝ h (x 2)) (hx : h (x 2) ≠ 0)
    (hhJets : ∀ j, 1 ≤ j → j ≤ m → DifferentiableAt ℝ (iteratedDeriv j h) (x 2)) (d : ℤ) :
    divergenceOf (fderiv ℝ (radialPolyField d h T p) x) =
      scalarPolyField d h T (divRadOpE p) x := by
  rw [(hasFDerivAt_radialPolyField hpEven hpJets hh₀ hx hhJets d).fderiv]
  simp only [divergenceOf, add_apply, smulRight_apply, smul_apply, smul_eq_mul, perpProj_apply,
    perpVec, coordProj_apply, Fin.sum_univ_three, PiLp.single_apply]
  simp
  have hCombine :
      scalarPolyField (d - 2) h T (radDerivEvenOpE p) x * rSq x +
        2 * scalarPolyField d h T p x = scalarPolyField d h T (divRadOpE p) x := by
    have hrSq : rSq x = ρSq h x * h (x 2) ^ 2 := by unfold ρSq; field_simp [hx]
    have hZPow : h (x 2) ^ (d - 2) * h (x 2) ^ 2 = h (x 2) ^ d := by
      rw [← zpow_natCast, ← zpow_add₀ hx]
      congr 1; ring
    unfold scalarPolyField
    calc _ = h (x 2) ^ d * (ρSq h x *
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (radDerivEvenOpE p) +
          2 * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) p) := by
          rw [hrSq]
          linear_combination hZPow * (ρSq h x *
            evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (radDerivEvenOpE p))
      _ = h (x 2) ^ d * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (divRadOpE p) := by
          congr 1
          clear hpJets hh₀ hhJets
          induction p with
          | nil => simp [evalEvenSq, radDerivEvenOpE, divRadOpE]
          | cons t p ih =>
            have hRest := ih (fun u hu => hpEven u (List.mem_cons_of_mem _ hu))
            by_cases h2 : 2 ≤ t.powers.radial
            · simp only [radDerivEvenOpE, divRadOpE, List.filter_cons, h2, decide_true,
                ↓reduceIte, List.map_cons, evalEvenSq_cons] at hRest ⊢
              have hPow : ρSq h x * ρSq h x ^ ((t.powers.radial - 2) / 2) =
                  ρSq h x ^ (t.powers.radial / 2) := by
                rw [← pow_succ', show (t.powers.radial - 2) / 2 + 1 = t.powers.radial / 2 by omega]
              push_cast
              linear_combination hRest +
                (t.coeff : ℝ) * (t.powers.radial : ℝ) * (T / h (x 2)) ^ t.powers.force *
                  (t.powers.jets.map fun j => jet h j (x 2)).prod * hPow
            · have hZero : t.powers.radial = 0 := by have := hpEven t List.mem_cons_self; omega
              have hFilt : List.filter (fun u => decide (2 ≤ u.powers.radial)) (t :: p) =
                  List.filter (fun u => decide (2 ≤ u.powers.radial)) p := by
                simp [h2]
              simp only [radDerivEvenOpE, divRadOpE, hFilt, List.map_cons, evalEvenSq_cons, hZero,
                Nat.cast_zero, zero_add, Rat.cast_mul, Rat.cast_ofNat] at hRest ⊢
              linear_combination hRest
  have hr : x 0 * x 0 + x 1 * x 1 = rSq x := by unfold rSq; ring
  linear_combination hCombine + scalarPolyField (d - 2) h T (radDerivEvenOpE p) x * hr

theorem divergenceOf_comparisonVelocity {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ 6 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    divergenceOf (fderiv ℝ (comparisonVelocity h T) x) = 0 := by
  have hDiffZ (j : ℕ) (hj : j ≤ 5) : DifferentiableAt ℝ (iteratedDeriv j h) (x 2) :=
    differentiableAt_iteratedDeriv_of_contDiffOn hI hh (k := 6) (by omega) hx
  have hhh₀ : DifferentiableAt ℝ h (x 2) := by
    simpa only [iteratedDeriv_zero] using hDiffZ 0 (by decide)
  have hne : h (x 2) ≠ 0 := (hPosAll (x 2)).ne'
  have hRad := hasFDerivAt_radialPolyField (T := T) C5_even_parity.2.1 C5_allowedJets.1 hhh₀ hne
    (fun j _ hj => hDiffZ j (by omega)) (-1)
  have hMean : HasFDerivAt (fun y : Cartesian => comparisonAxialMean h T (y 2) • basisVec 2)
      ((comparisonBaseStrain h T (x 2) / h (x 2)) •
        (coordProj 2).smulRight
          (basisVec 2)) x := by
    have hd := (hasDerivAt_comparisonAxialMean (T := T) hhAll hPosAll (x 2)).comp_hasFDerivAt x
      ((coordProj 2).hasFDerivAt (x := x))
    exact (hd.smul_const (basisVec 2)).congr_fderiv (by ext v; simp [smul_smul])
  have hAx := hasFDerivAt_scalarPolyField (T := T) C5_even_parity.2.2.1 C5_allowedJets.2.1
    hhh₀ hne (fun j _ hj => hDiffZ j (by omega)) 0
  have hVelEq : comparisonVelocity h T = fun y =>
      radialPolyField (-1) h T velRadEvenPoly y +
        (comparisonAxialMean h T (y 2) + scalarPolyField 0 h T velAxPoly y) • basisVec 2 := by
    funext y
    ext i
    fin_cases i <;> simp [comparisonVelocity, radialPolyField, scalarPolyField, perpVec,
      comparisonRadialCoeff]
  have hCompD : HasFDerivAt (comparisonVelocity h T)
      (fderiv ℝ (radialPolyField (-1) h T velRadEvenPoly) x +
        ((comparisonBaseStrain h T (x 2) / h (x 2)) •
          (coordProj 2).smulRight
            (basisVec 2)) +
        (fderiv ℝ (scalarPolyField 0 h T velAxPoly) x).smulRight (basisVec 2)) x := by
    have hRad' : HasFDerivAt (radialPolyField (-1) h T velRadEvenPoly)
        (fderiv ℝ (radialPolyField (-1) h T velRadEvenPoly) x) x := by
      rw [hRad.fderiv]; exact hRad
    have hAxV := hAx.smul_const (basisVec 2)
    rw [← hAx.fderiv] at hAxV
    have hEqY (y : Cartesian) :
        comparisonVelocity h T y =
          (radialPolyField (-1) h T velRadEvenPoly +
            ((fun z : Cartesian => comparisonAxialMean h T (z 2) • basisVec 2) +
              fun z : Cartesian => scalarPolyField 0 h T velAxPoly z • basisVec 2)) y := by
      rw [hVelEq]
      dsimp only [Pi.add_apply]
      rw [add_smul]
    have hSum : HasFDerivAt (comparisonVelocity h T)
        (fderiv ℝ (radialPolyField (-1) h T velRadEvenPoly) x +
          ((comparisonBaseStrain h T (x 2) / h (x 2)) • (coordProj 2).smulRight (basisVec 2) +
            (fderiv ℝ (scalarPolyField 0 h T velAxPoly) x).smulRight (basisVec 2))) x :=
      (hRad'.add (hMean.add hAxV)).congr_of_eventuallyEq (Filter.Eventually.of_forall hEqY)
    exact hSum.congr_fderiv (by ext v i; simp [add_assoc])
  rw [hCompD.fderiv]
  have hDivAdd : ∀ A B : Cartesian →L[ℝ] Cartesian,
      divergenceOf (A + B) = divergenceOf A + divergenceOf B := fun A B => by
    simp only [divergenceOf, add_apply, PiLp.add_apply, Finset.sum_add_distrib]
  rw [hDivAdd, hDivAdd, divergenceOf_radialPolyField C5_even_parity.2.1 C5_allowedJets.1 hhh₀ hne
    (fun j _ hj => hDiffZ j (by omega)) (-1)]
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  have hRadDivEq : scalarPolyField (-1) h T (divRadOpE velRadEvenPoly) x =
      -(h (x 2))⁻¹ * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) axialStrainPoly := by
    have hEvenDiv : isEvenRadial (divRadOpE velRadEvenPoly) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact C5_even_parity.2.1 u hu
    rw [scalarPolyField, evalEvenSq_eq_of_subE_nil hEvenDiv c5_even_negStrain
      C5_differential_identities.2.2.2.2.2.1 hNonneg,
      evalEvenSq_eq_evaluate_sqrt c5_even_negStrain hNonneg,
      evaluate_scaleE, ← evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.1 hNonneg]
    norm_num [zpow_neg_one]
  have hMeanDiv : divergenceOf ((comparisonBaseStrain h T (x 2) / h (x 2)) •
      (coordProj 2).smulRight
        (basisVec 2)) =
      (h (x 2))⁻¹ * comparisonBaseStrain h T (x 2) := by
    simp [divergenceOf, Fin.sum_univ_three, PiLp.single_apply, div_eq_inv_mul]
  have hAxDiv : divergenceOf ((fderiv ℝ (scalarPolyField 0 h T velAxPoly) x).smulRight
      (basisVec 2)) =
      (h (x 2))⁻¹ * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axial 0 velAxPoly) := by
    rw [hAx.fderiv]
    simp only [divergenceOf, smulRight_apply, add_apply, smul_apply, smul_eq_mul,
      coordProj_apply, Fin.sum_univ_three, PiLp.smul_apply, PiLp.single_apply]
    have hZ0 : ((0 : ℤ) : ℚ) = 0 := rfl
    have hM1 : (0 - 1 : ℤ) = -1 := rfl
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one, scalarPolyField]
    rw [hZ0, hM1, zpow_neg_one,
      evalEvenSq_axialRawE_eq_axialOpE C5_even_parity.2.2.1 hNonneg _ _ _ c5_even_axVelAx
        C5_differential_identities.1]
  have hBaseEq : comparisonBaseStrain h T (x 2) =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) baseStrainPoly :=
    evaluate_zero_eq_evalEvenSq_of_isZeroRadial C5_even_parity.2.2.2.1 _ _ _
  have hSumStrain : comparisonBaseStrain h T (x 2) +
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axial 0 velAxPoly) =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) axialStrainPoly := by
    rw [hBaseEq]
    have hSumEv := evalEvenSq_eq_of_subE_nil (p := addE baseStrainPoly (axial 0 velAxPoly))
      (q := axialStrainPoly) c5_even_baseAddAxVelAx C5_even_parity.2.2.2.2.2.2.2.2.1
      C5_differential_identities.2.2.2.2.2.2.2.2.2.2.2 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    rw [evalEvenSq_eq_evaluate_sqrt c5_even_baseAddAxVelAx hNonneg, evaluate_addE,
      ← evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.1 hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt c5_even_axVelAx hNonneg] at hSumEv
    exact hSumEv
  rw [hRadDivEq, hMeanDiv, hAxDiv]
  linear_combination (h (x 2))⁻¹ * hSumStrain

/-! ## Laplacian and momentum residual -/

private theorem laplacian_eq_of_basis_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {x : Cartesian}
    {g0 g1 g2 : Cartesian → F} {dg0 dg1 dg2 : Cartesian →L[ℝ] F}
    (hf : ∀ᶠ y in 𝓝 x, fderiv ℝ f y =
      (coordProj 0).smulRight (g0 y) +
      (coordProj 1).smulRight (g1 y) +
      (coordProj 2).smulRight (g2 y))
    (hg0 : HasFDerivAt g0 dg0 x) (hg1 : HasFDerivAt g1 dg1 x) (hg2 : HasFDerivAt g2 dg2 x) :
    Laplacian.laplacian f x =
      dg0 (basisVec 0) + dg1 (basisVec 1) +
        dg2 (basisVec 2) := by
  let p0 := coordProj 0
  let p1 := coordProj 1
  let p2 := coordProj 2
  let smulR (p : Cartesian →L[ℝ] ℝ) : F →L[ℝ] (Cartesian →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian F p
  have hDF : HasFDerivAt (fun y => p0.smulRight (g0 y) + p1.smulRight (g1 y) + p2.smulRight (g2 y))
      ((smulR p0).comp dg0 + (smulR p1).comp dg1 + (smulR p2).comp dg2) x :=
    (((smulR p0).hasFDerivAt.comp x hg0).add ((smulR p1).hasFDerivAt.comp x hg1)).add
      ((smulR p2).hasFDerivAt.comp x hg2)
  have hDFf : HasFDerivAt (fderiv ℝ f)
      ((smulR p0).comp dg0 + (smulR p1).comp dg1 + (smulR p2).comp dg2) x :=
    hDF.congr_of_eventuallyEq hf
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  dsimp only
  rw [Fin.sum_univ_three]
  have hTerm (i : Fin 3) :
      iteratedFDeriv ℝ 2 f x ![b i, b i] =
        (((smulR p0).comp dg0 + (smulR p1).comp dg1 + (smulR p2).comp dg2) (b i)) (b i) := by
    rw [iteratedFDeriv_two_apply, hDFf.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hTerm 0, hTerm 1, hTerm 2]
  have hBasis (i : Fin 3) : b i = basisVec i := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, basisVec, EuclideanSpace.single, PiLp.single_apply]
  rw [hBasis 0, hBasis 1, hBasis 2]
  simp only [add_apply, comp_apply, smulR, ContinuousLinearMap.smulRightL,
    p0, p1, p2, basisVec]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [h02, h12, h20, h21]

private theorem evalEvenSq_radDerivEvenOpE_cons (s θ : ℝ) (a : ℕ → ℝ)
    (t : Term) (p : Expansion) :
    evalEvenSq s θ a (radDerivEvenOpE (t :: p)) =
      (if 2 ≤ t.powers.radial then
        (t.coeff : ℝ) * (t.powers.radial : ℝ) * s ^ ((t.powers.radial - 2) / 2) *
          θ ^ t.powers.force * (t.powers.jets.map a).prod
      else 0) + evalEvenSq s θ a (radDerivEvenOpE p) := by
  by_cases h2 : 2 ≤ t.powers.radial
  · simp [radDerivEvenOpE, h2, evalEvenSq_cons]
  · simp [radDerivEvenOpE, h2]

private theorem evalEvenSq_axScalLapOpE_cons (s θ : ℝ) (a : ℕ → ℝ)
    (t : Term) (p : Expansion) :
    evalEvenSq s θ a (axScalLapOpE (t :: p)) =
      (if 2 ≤ t.powers.radial then
        (t.coeff : ℝ) * (t.powers.radial : ℝ) ^ 2 * s ^ ((t.powers.radial - 2) / 2) *
          θ ^ t.powers.force * (t.powers.jets.map a).prod
      else 0) + evalEvenSq s θ a (axScalLapOpE p) := by
  by_cases h2 : 2 ≤ t.powers.radial
  · simp [axScalLapOpE, h2, evalEvenSq_cons]
  · simp [axScalLapOpE, h2]

private theorem evalEvenSq_radVecLapOpE_cons (s θ : ℝ) (a : ℕ → ℝ)
    (t : Term) (p : Expansion) :
    evalEvenSq s θ a (radVecLapOpE (t :: p)) =
      (if 2 ≤ t.powers.radial then
        (t.coeff : ℝ) * (4 * ((t.powers.radial : ℝ) / 2 * ((t.powers.radial : ℝ) / 2 + 1))) *
          s ^ ((t.powers.radial - 2) / 2) * θ ^ t.powers.force * (t.powers.jets.map a).prod
      else 0) + evalEvenSq s θ a (radVecLapOpE p) := by
  by_cases h2 : 2 ≤ t.powers.radial
  · simp [radVecLapOpE, h2, evalEvenSq_cons]
  · simp [radVecLapOpE, h2]

private theorem evalEvenSq_axScalLapOpE (s θ : ℝ) (a : ℕ → ℝ) {p : Expansion}
    (hp : isEvenRadial p) :
    s * evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p)) +
        2 * evalEvenSq s θ a (radDerivEvenOpE p) =
      evalEvenSq s θ a (axScalLapOpE p) := by
  induction p with
  | nil => simp [evalEvenSq, radDerivEvenOpE, axScalLapOpE]
  | cons t p ih =>
    have htE : t.powers.radial % 2 = 0 := hp t List.mem_cons_self
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    rw [evalEvenSq_axScalLapOpE_cons, evalEvenSq_radDerivEvenOpE_cons]
    by_cases h2 : 2 ≤ t.powers.radial
    · have hFilt : radDerivEvenOpE (t :: p) =
          { t with powers := { t.powers with radial := t.powers.radial - 2 },
                   coeff := t.coeff * (t.powers.radial : ℚ) } :: radDerivEvenOpE p := by
        simp [radDerivEvenOpE, h2]
      rw [hFilt, evalEvenSq_radDerivEvenOpE_cons]
      dsimp only
      by_cases h4 : 4 ≤ t.powers.radial
      · have h2sub : 2 ≤ t.powers.radial - 2 := by omega
        have hPow : s * s ^ ((t.powers.radial - 4) / 2) = s ^ ((t.powers.radial - 2) / 2) := by
          rw [← pow_succ', show (t.powers.radial - 4) / 2 + 1 = (t.powers.radial - 2) / 2 by omega]
        simp only [h2, h2sub, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast,
          show t.powers.radial - 2 - 2 = t.powers.radial - 4 by omega, Nat.cast_sub h2, Nat.cast_ofNat]
        calc s * ((t.coeff : ℝ) * (t.powers.radial : ℝ) * ((t.powers.radial : ℝ) - 2) *
                s ^ ((t.powers.radial - 4) / 2) * θ ^ t.powers.force * (t.powers.jets.map a).prod +
              evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p))) +
            2 * ((t.coeff : ℝ) * (t.powers.radial : ℝ) * s ^ ((t.powers.radial - 2) / 2) *
                θ ^ t.powers.force * (t.powers.jets.map a).prod +
              evalEvenSq s θ a (radDerivEvenOpE p))
            = (t.coeff : ℝ) * (t.powers.radial : ℝ) * ((t.powers.radial : ℝ) - 2) *
                (s * s ^ ((t.powers.radial - 4) / 2)) * θ ^ t.powers.force * (t.powers.jets.map a).prod +
              2 * (t.coeff : ℝ) * (t.powers.radial : ℝ) * s ^ ((t.powers.radial - 2) / 2) *
                θ ^ t.powers.force * (t.powers.jets.map a).prod +
              (s * evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p)) +
                2 * evalEvenSq s θ a (radDerivEvenOpE p)) := by ring
          _ = _ := by rw [hPow, ih']; ring
      · have h2eq : t.powers.radial = 2 := by omega
        rw [h2eq]
        simp
        linear_combination ih'
    · have hFilt : radDerivEvenOpE (t :: p) = radDerivEvenOpE p := by
        simp [radDerivEvenOpE, h2]
      rw [hFilt]
      simp only [h2, ↓reduceIte, zero_add]
      exact ih'

theorem laplacian_scalarPolyField {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hh : ContDiffOn ℝ 6 h I) (hPos : ∀ z ∈ I, 0 < h z) (T : ℝ)
    {m : ℕ} {p : Expansion} (hpEven : isEvenRadial p) (hpJets : allowedJets m p) (hm : m + 2 ≤ 6)
    {x : Cartesian} (hx : x 2 ∈ I) (d : ℤ) :
    Laplacian.laplacian (scalarPolyField d h T p) x =
      scalarPolyField (d - 2) h T (axScalLapOpE p) x +
      scalarPolyField (d - 2) h T (axialRawE (d - 1 : ℚ) (axialRawE (d : ℚ) p)) x := by
  let S : Set Cartesian := {y : Cartesian | y 2 ∈ I}
  have hS : IsOpen S := hI.preimage (PiLp.continuous_apply 2 _ 2)
  have hDiffZ (y : Cartesian) (hy : y ∈ S) (j : ℕ) (hj : j ≤ 5) :
      DifferentiableAt ℝ (iteratedDeriv j h) (y 2) :=
    differentiableAt_iteratedDeriv_of_contDiffOn hI hh (k := 6) (by omega) hy
  have hF1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (scalarPolyField d h T p) y =
      (coordProj 0).smulRight
        (scalarPolyField (d - 2) h T (radDerivEvenOpE p) y * y 0) +
      (coordProj 1).smulRight
        (scalarPolyField (d - 2) h T (radDerivEvenOpE p) y * y 1) +
      (coordProj 2).smulRight
        (scalarPolyField (d - 1) h T (axialRawE (d : ℚ) p) y) := by
    filter_upwards [hS.mem_nhds hx] with y hy
    have hy0 : DifferentiableAt ℝ h (y 2) := by
      simpa only [iteratedDeriv_zero] using hDiffZ y hy 0 (by decide)
    have hd := hasFDerivAt_scalarPolyField (T := T) hpEven hpJets hy0 (hPos (y 2) hy).ne'
      (fun j _ hj => hDiffZ y hy j (by omega)) d
    rw [hd.fderiv]
    ext v
    simp
    ring
  have hx0 : DifferentiableAt ℝ h (x 2) := by
    simpa only [iteratedDeriv_zero] using hDiffZ x hx 0 (by decide)
  have hne : h (x 2) ≠ 0 := (hPos (x 2) hx).ne'
  have hFrad := hasFDerivAt_scalarPolyField (T := T) (isEvenRadial_radDerivEvenOpE hpEven)
    (allowedJets_radDerivEvenOpE hpJets) hx0 hne (fun j _ hj => hDiffZ x hx j (by omega)) (d - 2)
  have hFax := hasFDerivAt_scalarPolyField (T := T) (isEvenRadial_axialRawE (d := (d : ℚ)) hpEven)
    (allowedJets_axialRawE (d := (d : ℚ)) hpJets) hx0 hne (fun j _ hj => hDiffZ x hx j (by omega)) (d - 1)
  have hRes := laplacian_eq_of_basis_fderiv hF1
    (hFrad.mul ((coordProj 0).hasFDerivAt (x := x)))
    (hFrad.mul ((coordProj 1).hasFDerivAt (x := x)))
    hFax
  rw [hRes]
  simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply,
    PiLp.single_apply]
  norm_num [Fin.ext_iff]
  have hZPow : h (x 2) ^ (d - 4) * h (x 2) ^ 2 = h (x 2) ^ (d - 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hne]
    congr 1; ring
  have hrSq : rSq x = ρSq h x * h (x 2) ^ 2 := by
    unfold ρSq
    field_simp [hne]
  have hRadCombine :
      (scalarPolyField (d - 4) h T (radDerivEvenOpE (radDerivEvenOpE p)) x * x 0 * x 0 +
          scalarPolyField (d - 2) h T (radDerivEvenOpE p) x) +
        (scalarPolyField (d - 4) h T (radDerivEvenOpE (radDerivEvenOpE p)) x * x 1 * x 1 +
          scalarPolyField (d - 2) h T (radDerivEvenOpE p) x) =
      scalarPolyField (d - 2) h T (axScalLapOpE p) x := by
    have hr : x 0 * x 0 + x 1 * x 1 = ρSq h x * h (x 2) ^ 2 := by
      unfold rSq at hrSq; linear_combination hrSq
    unfold scalarPolyField
    calc _ = h (x 2) ^ (d - 4) *
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
            (radDerivEvenOpE (radDerivEvenOpE p)) * (x 0 * x 0 + x 1 * x 1) +
          2 * (h (x 2) ^ (d - 2) *
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (radDerivEvenOpE p)) := by ring
      _ = h (x 2) ^ (d - 2) * (ρSq h x *
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
            (radDerivEvenOpE (radDerivEvenOpE p)) +
          2 * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
            (radDerivEvenOpE p)) := by
          rw [hr, mul_assoc (h (x 2) ^ (d - 4)), mul_comm _ (ρSq h x * h (x 2) ^ 2),
            ← mul_assoc (h (x 2) ^ (d - 4)), mul_left_comm (h (x 2) ^ (d - 4)) (ρSq h x) (h (x 2) ^ 2),
            hZPow]
          ring
      _ = h (x 2) ^ (d - 2) *
          evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axScalLapOpE p) := by
          rw [evalEvenSq_axScalLapOpE _ _ _ hpEven]
  have hAxExp : d - 1 - 1 = d - 2 := by ring
  have hExp4 : d - 2 - 2 = d - 4 := by ring
  rw [hAxExp, hExp4] at ⊢
  linear_combination hRadCombine

private theorem evalEvenSq_radVecLapOpE (s θ : ℝ) (a : ℕ → ℝ) {p : Expansion}
    (hp : isEvenRadial p) :
    s * evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p)) +
        4 * evalEvenSq s θ a (radDerivEvenOpE p) =
      evalEvenSq s θ a (radVecLapOpE p) := by
  induction p with
  | nil => simp [evalEvenSq, radDerivEvenOpE, radVecLapOpE]
  | cons t p ih =>
    have htE : t.powers.radial % 2 = 0 := hp t List.mem_cons_self
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    rw [evalEvenSq_radVecLapOpE_cons, evalEvenSq_radDerivEvenOpE_cons]
    by_cases h2 : 2 ≤ t.powers.radial
    · have hFilt : radDerivEvenOpE (t :: p) =
          { t with powers := { t.powers with radial := t.powers.radial - 2 },
                   coeff := t.coeff * (t.powers.radial : ℚ) } :: radDerivEvenOpE p := by
        simp [radDerivEvenOpE, h2]
      rw [hFilt, evalEvenSq_radDerivEvenOpE_cons]
      dsimp only
      by_cases h4 : 4 ≤ t.powers.radial
      · have h2sub : 2 ≤ t.powers.radial - 2 := by omega
        have hPow : s * s ^ ((t.powers.radial - 4) / 2) = s ^ ((t.powers.radial - 2) / 2) := by
          rw [← pow_succ', show (t.powers.radial - 4) / 2 + 1 = (t.powers.radial - 2) / 2 by omega]
        simp only [h2, h2sub, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast,
          show t.powers.radial - 2 - 2 = t.powers.radial - 4 by omega, Nat.cast_sub h2, Nat.cast_ofNat]
        calc s * ((t.coeff : ℝ) * (t.powers.radial : ℝ) * ((t.powers.radial : ℝ) - 2) *
                s ^ ((t.powers.radial - 4) / 2) * θ ^ t.powers.force * (t.powers.jets.map a).prod +
              evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p))) +
            4 * ((t.coeff : ℝ) * (t.powers.radial : ℝ) * s ^ ((t.powers.radial - 2) / 2) *
                θ ^ t.powers.force * (t.powers.jets.map a).prod +
              evalEvenSq s θ a (radDerivEvenOpE p))
            = (t.coeff : ℝ) * (t.powers.radial : ℝ) * ((t.powers.radial : ℝ) - 2) *
                (s * s ^ ((t.powers.radial - 4) / 2)) * θ ^ t.powers.force * (t.powers.jets.map a).prod +
              4 * (t.coeff : ℝ) * (t.powers.radial : ℝ) * s ^ ((t.powers.radial - 2) / 2) *
                θ ^ t.powers.force * (t.powers.jets.map a).prod +
              (s * evalEvenSq s θ a (radDerivEvenOpE (radDerivEvenOpE p)) +
                4 * evalEvenSq s θ a (radDerivEvenOpE p)) := by ring
          _ = _ := by rw [hPow, ih']; ring
      · have h2eq : t.powers.radial = 2 := by omega
        have hNot2 : ¬ (2 ≤ 0) := by decide
        simp only [↓reduceIte, h2eq, Nat.sub_self, Nat.zero_div, pow_zero, mul_one,
          Nat.cast_ofNat, hNot2]
        norm_num
        linear_combination ih'
    · have hFilt : radDerivEvenOpE (t :: p) = radDerivEvenOpE p := by
        simp [radDerivEvenOpE, h2]
      rw [hFilt]
      simp only [h2, ↓reduceIte, zero_add]
      exact ih'

theorem hasFDerivAt_comparisonVelocity {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ 5 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    HasFDerivAt (comparisonVelocity h T)
      ((coordProj 0).smulRight
          ((scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) x * x 0) • perpVec x +
            scalarPolyField (-1) h T velRadEvenPoly x • basisVec 0 +
            (scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) x * x 0) •
              basisVec 2) +
        (coordProj 1).smulRight
          ((scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) x * x 1) • perpVec x +
            scalarPolyField (-1) h T velRadEvenPoly x • basisVec 1 +
            (scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) x * x 1) •
              basisVec 2) +
        (coordProj 2).smulRight
          (radialPolyField (-2) h T (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) x +
            scalarPolyField (-1) h T axialStrainPoly x • basisVec 2)) x := by
  have hDiffZ (j : ℕ) (hj : j ≤ 4) : DifferentiableAt ℝ (iteratedDeriv j h) (x 2) :=
    differentiableAt_iteratedDeriv_of_contDiffOn hI hh (k := 5) (by omega) hx
  have hh0 : DifferentiableAt ℝ h (x 2) := by
    simpa only [iteratedDeriv_zero] using hDiffZ 0 (by decide)
  have hne : h (x 2) ≠ 0 := (hPosAll (x 2)).ne'
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  have hRad := hasFDerivAt_radialPolyField (T := T) C5_even_parity.2.1 C5_allowedJets.1 hh0 hne
    (fun j _ hj => hDiffZ j (by omega)) (-1)
  have hMean : HasFDerivAt (fun y : Cartesian => comparisonAxialMean h T (y 2) • basisVec 2)
      ((comparisonBaseStrain h T (x 2) / h (x 2)) •
        (coordProj 2).smulRight
          (basisVec 2)) x := by
    have hd := (hasDerivAt_comparisonAxialMean (T := T) hhAll hPosAll (x 2)).comp_hasFDerivAt x
      ((coordProj 2).hasFDerivAt (x := x))
    exact (hd.smul_const (basisVec 2)).congr_fderiv (by ext v; simp [smul_smul])
  have hAx := hasFDerivAt_scalarPolyField (T := T) C5_even_parity.2.2.1 C5_allowedJets.2.1
    hh0 hne (fun j _ hj => hDiffZ j (by omega)) 0
  have hVelEq : comparisonVelocity h T = fun y =>
      radialPolyField (-1) h T velRadEvenPoly y +
        (comparisonAxialMean h T (y 2) • basisVec 2 +
          scalarPolyField 0 h T velAxPoly y • basisVec 2) := by
    funext y
    ext i
    fin_cases i <;> simp [comparisonVelocity, radialPolyField, scalarPolyField, perpVec,
      comparisonRadialCoeff]
  have hEqY (y : Cartesian) :
      comparisonVelocity h T y =
        (radialPolyField (-1) h T velRadEvenPoly +
          ((fun z : Cartesian => comparisonAxialMean h T (z 2) • basisVec 2) +
            fun z : Cartesian => scalarPolyField 0 h T velAxPoly z • basisVec 2)) y := by
    rw [hVelEq]; rfl
  have hSum : HasFDerivAt (comparisonVelocity h T)
      ((scalarPolyField (-1 - 2) h T (radDerivEvenOpE velRadEvenPoly) x •
              (x 0 • coordProj 0 + x 1 • coordProj 1) +
            scalarPolyField (-1 - 1) h T (axialRawE (-1) velRadEvenPoly) x • coordProj 2).smulRight
          (perpVec x) +
        scalarPolyField (-1) h T velRadEvenPoly x • perpProj +
        ((comparisonBaseStrain h T (x 2) / h (x 2)) • (coordProj 2).smulRight (basisVec 2) +
          (scalarPolyField (0 - 2) h T (radDerivEvenOpE velAxPoly) x •
                (x 0 • coordProj 0 + x 1 • coordProj 1) +
              scalarPolyField (0 - 1) h T (axialRawE 0 velAxPoly) x • coordProj 2).smulRight
            (basisVec 2))) x :=
    (hRad.add (hMean.add (hAx.smul_const (basisVec 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hEqY)
  refine hSum.congr_fderiv ?_
  have hRadZ : scalarPolyField (-2) h T (axialRawE (-1) velRadEvenPoly) x =
      scalarPolyField (-2) h T (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) x := by
    simp only [scalarPolyField]
    rw [evalEvenSq_axialRawE_eq_axialOpE C5_even_parity.2.1 hNonneg _ _ _
      C5_extra_even_parity.1 C5_differential_identities.2.2.1]
  have hBaseEq : comparisonBaseStrain h T (x 2) =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) baseStrainPoly :=
    evaluate_zero_eq_evalEvenSq_of_isZeroRadial C5_even_parity.2.2.2.1 _ _ _
  have hAxZ : comparisonBaseStrain h T (x 2) / h (x 2) +
      scalarPolyField (-1) h T (axialRawE 0 velAxPoly) x =
      scalarPolyField (-1) h T axialStrainPoly x := by
    have hSumEv := evalEvenSq_eq_of_subE_nil (p := addE baseStrainPoly (axial 0 velAxPoly))
      (q := axialStrainPoly) c5_even_baseAddAxVelAx C5_even_parity.2.2.2.2.2.2.2.2.1
      C5_differential_identities.2.2.2.2.2.2.2.2.2.2.2 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    rw [evalEvenSq_eq_evaluate_sqrt c5_even_baseAddAxVelAx hNonneg, evaluate_addE,
      ← evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.1 hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt c5_even_axVelAx hNonneg, ← hBaseEq] at hSumEv
    unfold scalarPolyField
    rw [evalEvenSq_axialRawE_eq_axialOpE C5_even_parity.2.2.1 hNonneg _ _ _
      c5_even_axVelAx C5_differential_identities.1]
    have hZinv : h (x 2) ^ (-1 : ℤ) = (h (x 2))⁻¹ := zpow_neg_one (h (x 2))
    rw [hZinv]
    linear_combination (h (x 2))⁻¹ * hSumEv
  have hM2 : (-1 - 1 : ℤ) = -2 := rfl
  have hM3 : (-1 - 2 : ℤ) = -3 := rfl
  ext v i
  fin_cases i <;>
    simp only [hM2, hM3, Int.reduceSub, add_apply, smul_apply, smulRight_apply,
      smul_eq_mul, perpProj_apply, perpVec, coordProj_apply, PiLp.add_apply, PiLp.smul_apply,
      basisVec, PiLp.single_apply, radialPolyField] <;>
    norm_num [Fin.ext_iff]
  · rw [hRadZ]; ring
  · rw [hRadZ]; ring
  · linear_combination v 2 * hAxZ

theorem laplacian_comparisonVelocity {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ 6 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    Laplacian.laplacian (comparisonVelocity h T) x =
      radialPolyField (-3) h T (radVecLapOpE velRadEvenPoly) x +
      radialPolyField (-3) h T (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) x +
      (scalarPolyField (-2) h T (axScalLapOpE velAxPoly) x +
        scalarPolyField (-2) h T (axial (-1) axialStrainPoly) x) • basisVec 2 := by
  let S : Set Cartesian := {y : Cartesian | y 2 ∈ I}
  have hS : IsOpen S := hI.preimage (PiLp.continuous_apply 2 _ 2)
  have hh5 : ContDiffOn ℝ 5 h I := hh.of_le (by norm_num)
  have hDiffZ (j : ℕ) (hj : j ≤ 5) : DifferentiableAt ℝ (iteratedDeriv j h) (x 2) :=
    differentiableAt_iteratedDeriv_of_contDiffOn hI hh (k := 6) (by omega) hx
  have hh0 : DifferentiableAt ℝ h (x 2) := by
    simpa only [iteratedDeriv_zero] using hDiffZ 0 (by decide)
  have hne : h (x 2) ≠ 0 := (hPosAll (x 2)).ne'
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  let p0 := coordProj 0
  let p1 := coordProj 1
  let p2 := coordProj 2
  let g0 (y : Cartesian) : Cartesian :=
    (scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) y * y 0) • perpVec y +
      scalarPolyField (-1) h T velRadEvenPoly y • basisVec 0 +
      (scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) y * y 0) • basisVec 2
  let g1 (y : Cartesian) : Cartesian :=
    (scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) y * y 1) • perpVec y +
      scalarPolyField (-1) h T velRadEvenPoly y • basisVec 1 +
      (scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) y * y 1) • basisVec 2
  let g2 (y : Cartesian) : Cartesian :=
    radialPolyField (-2) h T (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) y +
      scalarPolyField (-1) h T axialStrainPoly y • basisVec 2
  have hF1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (comparisonVelocity h T) y =
      p0.smulRight (g0 y) + p1.smulRight (g1 y) + p2.smulRight (g2 y) := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact (hasFDerivAt_comparisonVelocity hI hhAll hh5 hPosAll T hy).fderiv
  have hURr := hasFDerivAt_scalarPolyField (T := T) (isEvenRadial_radDerivEvenOpE C5_even_parity.2.1)
    (allowedJets_radDerivEvenOpE C5_allowedJets.1) hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-3)
  have hUR := hasFDerivAt_scalarPolyField (T := T) C5_even_parity.2.1 C5_allowedJets.1
    hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-1)
  have hVZr := hasFDerivAt_scalarPolyField (T := T) (isEvenRadial_radDerivEvenOpE C5_even_parity.2.2.1)
    (allowedJets_radDerivEvenOpE C5_allowedJets.2.1) hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-2)
  have hURz := hasFDerivAt_radialPolyField (T := T) C5_extra_even_parity.1 C5_extra_allowedJets
    hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-2)
  have hAxS := hasFDerivAt_scalarPolyField (T := T) C5_even_parity.2.2.2.2.2.2.2.2.1
    C5_allowedJets.2.2.2.2.2.1 hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-1)
  have hg0 := (((hURr.mul (p0.hasFDerivAt (x := x))).smul (hasFDerivAt_perpVec x)).add
      (hUR.smul_const (basisVec 0))).add
    ((hVZr.mul (p0.hasFDerivAt (x := x))).smul_const (basisVec 2))
  have hg1 := (((hURr.mul (p1.hasFDerivAt (x := x))).smul (hasFDerivAt_perpVec x)).add
      (hUR.smul_const (basisVec 1))).add
    ((hVZr.mul (p1.hasFDerivAt (x := x))).smul_const (basisVec 2))
  have hg2 := hURz.add (hAxS.smul_const (basisVec 2))
  rw [laplacian_eq_of_basis_fderiv hF1 hg0 hg1 hg2]
  have hZPow3 : h (x 2) ^ (-5 : ℤ) * h (x 2) ^ 2 = h (x 2) ^ (-3 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hne]; congr 1
  have hZPow2 : h (x 2) ^ (-4 : ℤ) * h (x 2) ^ 2 = h (x 2) ^ (-2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hne]; congr 1
  have hrSq : rSq x = ρSq h x * h (x 2) ^ 2 := by unfold ρSq; field_simp [hne]
  have hr : x 0 * x 0 + x 1 * x 1 = ρSq h x * h (x 2) ^ 2 := by
    unfold rSq at hrSq; linear_combination hrSq
  have hRadVec :
      scalarPolyField (-5) h T (radDerivEvenOpE (radDerivEvenOpE velRadEvenPoly)) x *
          (x 0 * x 0 + x 1 * x 1) +
        4 * scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) x =
      scalarPolyField (-3) h T (radVecLapOpE velRadEvenPoly) x := by
    unfold scalarPolyField
    calc _ = h (x 2) ^ (-3 : ℤ) * (ρSq h x *
            evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
              (radDerivEvenOpE (radDerivEvenOpE velRadEvenPoly)) +
          4 * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
              (radDerivEvenOpE velRadEvenPoly)) := by
          rw [hr, mul_assoc (h (x 2) ^ (-5 : ℤ)), mul_comm _ (ρSq h x * h (x 2) ^ 2),
            ← mul_assoc (h (x 2) ^ (-5 : ℤ)),
            mul_left_comm (h (x 2) ^ (-5 : ℤ)) (ρSq h x) (h (x 2) ^ 2), hZPow3]
          ring
      _ = h (x 2) ^ (-3 : ℤ) *
            evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
              (radVecLapOpE velRadEvenPoly) := by
          rw [evalEvenSq_radVecLapOpE _ _ _ C5_even_parity.2.1]
  have hAxLap :
      scalarPolyField (-4) h T (radDerivEvenOpE (radDerivEvenOpE velAxPoly)) x *
          (x 0 * x 0 + x 1 * x 1) +
        2 * scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) x =
      scalarPolyField (-2) h T (axScalLapOpE velAxPoly) x := by
    unfold scalarPolyField
    calc _ = h (x 2) ^ (-2 : ℤ) * (ρSq h x *
            evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
              (radDerivEvenOpE (radDerivEvenOpE velAxPoly)) +
          2 * evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
              (radDerivEvenOpE velAxPoly)) := by
          rw [hr, mul_assoc (h (x 2) ^ (-4 : ℤ)), mul_comm _ (ρSq h x * h (x 2) ^ 2),
            ← mul_assoc (h (x 2) ^ (-4 : ℤ)),
            mul_left_comm (h (x 2) ^ (-4 : ℤ)) (ρSq h x) (h (x 2) ^ 2), hZPow2]
          ring
      _ = _ := by rw [evalEvenSq_axScalLapOpE _ _ _ C5_even_parity.2.2.1]
  have hURzz : scalarPolyField (-3) h T
        (axialRawE (-2) (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) x =
      scalarPolyField (-3) h T (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) x := by
    simp only [scalarPolyField]
    rw [evalEvenSq_axialRawE_eq_axialOpE C5_extra_even_parity.1 hNonneg _ _ _
      C5_extra_even_parity.2.1 C5_differential_identities.2.2.2.1]
  have hAxzz : scalarPolyField (-2) h T (axialRawE (-1) axialStrainPoly) x =
      scalarPolyField (-2) h T (axial (-1) axialStrainPoly) x := by
    simp only [scalarPolyField]
    rw [evalEvenSq_axialRawE_eq_axialOpE C5_even_parity.2.2.2.2.2.2.2.2.1 hNonneg _ _ _
      c5_even_axStrain C5_differential_identities.2.1]
  have hZ5 : (-3 - 2 : ℤ) = -5 := rfl
  have hZ4 : (-2 - 2 : ℤ) = -4 := rfl
  have hZ3 : (-2 - 1 : ℤ) = -3 := rfl
  have hZ2 : (-1 - 1 : ℤ) = -2 := rfl
  have hQ2 : ((-2 : ℤ) : ℚ) = -2 := rfl
  have hQ1 : ((-1 : ℤ) : ℚ) = -1 := rfl
  ext i
  fin_cases i
  · simp only [hZ5, hZ4, hZ3, hZ2, hQ2, hQ1, Int.reduceSub, add_apply, smul_apply, smul_eq_mul,
      perpProj_apply, perpVec, PiLp.add_apply, PiLp.smul_apply, basisVec, PiLp.single_apply,
      radialPolyField, p0, p1, coordProj_apply]
    norm_num [Fin.ext_iff]
    rw [hURzz]
    linear_combination hRadVec * x 0
  · simp only [hZ5, hZ4, hZ3, hZ2, hQ2, hQ1, Int.reduceSub, add_apply, smul_apply, smul_eq_mul,
      perpProj_apply, perpVec, PiLp.add_apply, PiLp.smul_apply, basisVec, PiLp.single_apply,
      radialPolyField, p0, p1, coordProj_apply]
    norm_num [Fin.ext_iff]
    rw [hURzz]
    linear_combination hRadVec * x 1
  · simp only [hZ5, hZ4, hZ3, hZ2, hQ2, hQ1, Int.reduceSub, add_apply, smul_apply, smul_eq_mul,
      perpProj_apply, perpVec, PiLp.add_apply, PiLp.smul_apply, basisVec, PiLp.single_apply,
      radialPolyField, p0, p1, coordProj_apply]
    norm_num [Fin.ext_iff]
    rw [hAxzz]
    linear_combination hAxLap

theorem hasFDerivAt_comparisonPressure {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hh : ContDiffOn ℝ 5 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    HasFDerivAt (comparisonPressure h T)
      (scalarPolyField (-3) h T (radialDivByRho (radialDerivative pressTaylorPoly)) x •
          ((x 0) • coordProj 0 +
            (x 1) • coordProj 1) +
        (scalarPolyField (-2) h T (axial (-1) pressTaylorPoly) x +
          2 * (h (x 2) ^ 2)⁻¹ *
            (normalTailD (jet h 1 (x 2)) (jet h 2 (x 2)) -
              jet h 1 (x 2) * normalTail (jet h 1 (x 2)))) •
          coordProj 2) x := by
  have hDiffZ (j : ℕ) (hj : j ≤ 4) : DifferentiableAt ℝ (iteratedDeriv j h) (x 2) :=
    differentiableAt_iteratedDeriv_of_contDiffOn hI hh (k := 5) (by omega) hx
  have hh0 : DifferentiableAt ℝ h (x 2) := by
    simpa only [iteratedDeriv_zero] using hDiffZ 0 (by decide)
  have hh1 : DifferentiableAt ℝ (deriv h) (x 2) := by
    simpa only [iteratedDeriv_one] using hDiffZ 1 (by decide)
  have hne : h (x 2) ≠ 0 := (hPosAll (x 2)).ne'
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  have hPoly := hasFDerivAt_scalarPolyField (T := T) C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2
    C5_allowedJets.2.2.2.2.2.2.2.2.2.2 hh0 hne (fun j _ hj => hDiffZ j (by omega)) (-1)
  have hNTdiff : DifferentiableAt ℝ (fun y => normalTail (jet h 1 y) / h y) (x 2) := by
    have hJet1 : DifferentiableAt ℝ (jet h 1) (x 2) := by
      rw [show jet h 1 = deriv h from funext (jet_one h)]
      exact hh1
    have hSqrt : DifferentiableAt ℝ (fun y => Real.sqrt (1 + jet h 1 y ^ 2)) (x 2) := by
      have hpos : 1 + jet h 1 (x 2) ^ 2 ≠ 0 := by positivity
      exact ((differentiableAt_const 1).add (hJet1.pow 2)).sqrt hpos
    have hFac : DifferentiableAt ℝ (fun y => normalFactor (jet h 1 y)) (x 2) :=
      hSqrt.inv (Real.sqrt_pos.2 (by positivity : 0 < 1 + jet h 1 (x 2) ^ 2)).ne'
    have hNPoly : DifferentiableAt ℝ (fun y => normalPolynomial (jet h 1 y)) (x 2) := by
      unfold normalPolynomial
      exact (((differentiableAt_const 1).sub ((hJet1.pow 2).div_const 2)).add
        (((hJet1.pow 4).const_mul 3).div_const 8))
    exact (hFac.sub hNPoly).div hh0 hne
  have hTailD : HasDerivAt (fun y => 2 * (normalTail (jet h 1 y) / h y))
      (2 * (h (x 2) ^ 2)⁻¹ *
        (normalTailD (jet h 1 (x 2)) (jet h 2 (x 2)) -
          jet h 1 (x 2) * normalTail (jet h 1 (x 2)))) (x 2) := by
    have hD := hNTdiff.hasDerivAt.const_mul 2
    have hEq := axial_normalTail_pressure hh0 hh1 hne
    refine hD.congr_deriv ?_
    have hSqNe : h (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    calc 2 * deriv (fun y => normalTail (jet h 1 y) / h y) (x 2)
        = 2 * (h (x 2) ^ 2)⁻¹ * (h (x 2) ^ 2 * deriv (fun y => normalTail (jet h 1 y) / h y) (x 2)) := by
          field_simp [hSqNe]
      _ = _ := by rw [hEq]
  have hTailF := hTailD.comp_hasFDerivAt x
    ((coordProj 2).hasFDerivAt (x := x))
  have hEqFun : comparisonPressure h T = fun y =>
      scalarPolyField (-1) h T pressTaylorPoly y + 2 * (normalTail (jet h 1 (y 2)) / h (y 2)) := by
    funext y
    simp only [comparisonPressure, scalarPolyField, zpow_neg_one]
    ring
  rw [hEqFun]
  refine (hPoly.add hTailF).congr_fderiv ?_
  have hRadP : scalarPolyField (-3) h T (radDerivEvenOpE pressTaylorPoly) x =
      scalarPolyField (-3) h T (radialDivByRho (radialDerivative pressTaylorPoly)) x := by
    simp only [scalarPolyField]
    rw [evalEvenSq_eq_of_subE_nil (isEvenRadial_radDerivEvenOpE C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2)
      C5_extra_even_parity.2.2.2.1 C5_differential_identities.2.2.2.2.2.2.2.1 hNonneg]
  have hAxP : scalarPolyField (-2) h T (axialRawE (-1) pressTaylorPoly) x =
      scalarPolyField (-2) h T (axial (-1) pressTaylorPoly) x := by
    simp only [scalarPolyField]
    rw [evalEvenSq_axialRawE_eq_axialOpE C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2 hNonneg _ _ _
      c5_even_axPress C5_differential_identities.2.2.2.2.1]
  have h3 : (-1 - 2 : ℤ) = -3 := by norm_num
  have h2 : (-1 - 1 : ℤ) = -2 := by norm_num
  have hM1q : ((-1 : ℤ) : ℚ) = -1 := rfl
  rw [h3, h2, hM1q, hRadP, hAxP]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply]
  ring

private theorem coord_eq_inner_basis (v : Cartesian) (i : Fin 3) :
    v.ofLp i = inner ℝ v (basisVec i) := by
  simp [PiLp.inner_apply, basisVec, PiLp.single_apply]

theorem gradient_comparisonPressure {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hh : ContDiffOn ℝ 5 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    gradient (comparisonPressure h T) x =
      WithLp.toLp 2 ![
        scalarPolyField (-3) h T (radialDivByRho (radialDerivative pressTaylorPoly)) x * x 0,
        scalarPolyField (-3) h T (radialDivByRho (radialDerivative pressTaylorPoly)) x * x 1,
        scalarPolyField (-2) h T (axial (-1) pressTaylorPoly) x +
          2 * (h (x 2) ^ 2)⁻¹ *
            (normalTailD (jet h 1 (x 2)) (jet h 2 (x 2)) -
              jet h 1 (x 2) * normalTail (jet h 1 (x 2)))] := by
  have hFD := hasFDerivAt_comparisonPressure hI hh hPosAll T hx
  ext i
  have hCoord : (gradient (comparisonPressure h T) x).ofLp i =
      fderiv ℝ (comparisonPressure h T) x (basisVec i) := by
    rw [coord_eq_inner_basis, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hCoord, hFD.fderiv]
  fin_cases i <;> simp

theorem neg_laplacian_add_gradient_comparison {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ 6 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) :
    -Laplacian.laplacian (comparisonVelocity h T) x + gradient (comparisonPressure h T) x =
      comparisonBodyForce h T x := by
  have hh5 : ContDiffOn ℝ 5 h I := hh.of_le (by norm_num)
  rw [laplacian_comparisonVelocity hI hhAll hh hPosAll T hx,
    gradient_comparisonPressure hI hh5 hPosAll T hx]
  have hNonneg : 0 ≤ ρSq h x := by unfold ρSq rSq; positivity
  have hRadMom :
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
          (radVecLapOpE velRadEvenPoly) +
        evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
          (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)))) -
        evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2))
          (radialDivByRho (radialDerivative pressTaylorPoly)) =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) radMomEvenPoly := by
    have hStep1 := evalEvenSq_eq_of_subE_nil (isEvenRadial_radVecLapOpE C5_even_parity.2.1)
      C5_extra_even_parity.2.2.1 C5_differential_identities.2.2.2.2.2.2.1 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    have hSumEv := evalEvenSq_eq_of_subE_nil
      (p := addE (radialDivByRho (radialLaplacian true (Prop01ComparisonRecursion.radialVelocity C5)))
        (addE (radialDivByRho (axial (-1) (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))))
          (scaleE (-1) (radialDivByRho (radialDerivative pressTaylorPoly)))))
      (q := radMomEvenPoly) c5_even_radMomSum C5_even_parity.2.2.2.2.2.2.2.2.2.2.1
      C5_differential_identities.2.2.2.2.2.2.2.2.2.1 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    rw [evalEvenSq_eq_evaluate_sqrt c5_even_radMomSum hNonneg, evaluate_addE, evaluate_addE,
      evaluate_scaleE,
      ← evalEvenSq_eq_evaluate_sqrt C5_extra_even_parity.2.2.1 hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt C5_extra_even_parity.2.1 hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt C5_extra_even_parity.2.2.2.1 hNonneg,
      ← hStep1] at hSumEv
    linear_combination hSumEv
  have hAxMom :
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axScalLapOpE velAxPoly) +
        evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axial (-1) axialStrainPoly) -
        evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) (axial (-1) pressTaylorPoly) =
      evalEvenSq (ρSq h x) (T / h (x 2)) (fun j => jet h j (x 2)) axMomPoly := by
    have hStep1 := evalEvenSq_eq_of_subE_nil (isEvenRadial_axScalLapOpE C5_even_parity.2.2.1)
      c5_even_radLapAx C5_differential_identities.2.2.2.2.2.2.2.2.1 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    have hSumEv := evalEvenSq_eq_of_subE_nil
      (p := addE (radialLaplacian false velAxPoly)
        (addE (axial (-1) axialStrainPoly) (scaleE (-1) (axial (-1) pressTaylorPoly))))
      (q := axMomPoly) c5_even_axMomSum C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.1
      C5_differential_identities.2.2.2.2.2.2.2.2.2.2.1 hNonneg
      (T / h (x 2)) (fun j => jet h j (x 2))
    rw [evalEvenSq_eq_evaluate_sqrt c5_even_axMomSum hNonneg, evaluate_addE, evaluate_addE,
      evaluate_scaleE,
      ← evalEvenSq_eq_evaluate_sqrt c5_even_radLapAx hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt c5_even_axStrain hNonneg,
      ← evalEvenSq_eq_evaluate_sqrt c5_even_axPress hNonneg,
      ← hStep1] at hSumEv
    linear_combination hSumEv
  have hPow3 : h (x 2) ^ (-3 : ℤ) = (h (x 2) ^ 3)⁻¹ := by simp [zpow_neg]
  have hPow2 : h (x 2) ^ (-2 : ℤ) = (h (x 2) ^ 2)⁻¹ := by simp [zpow_neg]
  ext i
  fin_cases i
  · simp [radialPolyField, scalarPolyField, perpVec, comparisonBodyForce, hPow3]
    linear_combination -((h (x 2) ^ 3)⁻¹ * x 0) * hRadMom
  · simp [radialPolyField, scalarPolyField, perpVec, comparisonBodyForce, hPow3]
    linear_combination -((h (x 2) ^ 3)⁻¹ * x 1) * hRadMom
  · simp [radialPolyField, scalarPolyField, perpVec, comparisonBodyForce, axialResidual, hPow2]
    rw [show axialMomentum C5 = axMomPoly from rfl,
      ← evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.1 hNonneg]
    linear_combination -(h (x 2) ^ 2)⁻¹ * hAxMom

def wallNormal (h : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  (AppC.Prop01GraphBoundary.normalFactor h (x 2))⁻¹ •
    WithLp.toLp 2 ![x 0 / h (x 2), x 1 / h (x 2), -deriv h (x 2)]

theorem wallNormal_liftCircle {L : ℝ} (hl : AddCircle L → ℝ) (x : Cartesian) :
    wallNormal (liftCircle L hl) x = outwardNormal hl (periodicProjection L x).1 (x 2) := by
  ext i
  fin_cases i <;>
    simp [wallNormal, outwardNormal, AppC.Prop01GraphBoundary.normalFactor, periodicProjection,
      div_eq_inv_mul, mul_comm]

theorem capillaryWallTraction_eq_neg_curvature_smul_wallNormal (h : ℝ → ℝ) (x : Cartesian) :
    AppC.Lemma06CapillaryExistence.capillaryWallTraction h x =
      (-AppC.Prop01GraphBoundary.graphCurvature h (x 2)) • wallNormal h x := by
  ext i
  fin_cases i <;>
    simp [AppC.Lemma06CapillaryExistence.capillaryWallTraction, wallNormal, smul_smul,
      div_eq_mul_inv, mul_comm, mul_assoc]

theorem traction_comparison {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hhAll : ContDiff ℝ 5 h) (hh : ContDiffOn ℝ 5 h I) (hPosAll : ∀ z, 0 < h z) (T : ℝ)
    {x : Cartesian} (hx : x 2 ∈ I) (hxWall : rSq x = h (x 2) ^ 2) :
    stress 1 (comparisonPressure h T x) (fderiv ℝ (comparisonVelocity h T) x)
        (wallNormal h x) -
      AppC.Lemma06CapillaryExistence.capillaryWallTraction h x =
      comparisonWallTraction h T x := by
  have hFD := hasFDerivAt_comparisonVelocity hI hhAll hh hPosAll T hx
  have hne : h (x 2) ≠ 0 := (hPosAll (x 2)).ne'
  have hRho1 : ρSq h x = 1 := by
    unfold ρSq
    rw [hxWall, div_self (pow_ne_zero 2 hne)]
  let R := scalarPolyField (-1) h T velRadEvenPoly x
  let Rr := scalarPolyField (-3) h T (radDerivEvenOpE velRadEvenPoly) x
  let Rz := scalarPolyField (-2) h T (radialDivByRho (axial 0 (Prop01ComparisonRecursion.radialVelocity C5))) x
  let Vr := scalarPolyField (-2) h T (radDerivEvenOpE velAxPoly) x
  let Vz := scalarPolyField (-1) h T axialStrainPoly x
  have hJ (v : Cartesian) :
      (fderiv ℝ (comparisonVelocity h T) x v).ofLp 0 =
        Rr * (x 0 * v 0 + x 1 * v 1) * x 0 + R * v 0 + Rz * v 2 * x 0 ∧
      (fderiv ℝ (comparisonVelocity h T) x v).ofLp 1 =
        Rr * (x 0 * v 0 + x 1 * v 1) * x 1 + R * v 1 + Rz * v 2 * x 1 ∧
      (fderiv ℝ (comparisonVelocity h T) x v).ofLp 2 =
        Vr * (x 0 * v 0 + x 1 * v 1) + Vz * v 2 := by
    rw [hFD.fderiv]
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [add_apply, smulRight_apply, coordProj_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, radialPolyField, perpVec,
          PiLp.single_apply, R, Rr, Rz, Vr, Vz]
        simp
        ring
  have hAdj (v : Cartesian) (i : Fin 3) :
      (ContinuousLinearMap.adjoint (fderiv ℝ (comparisonVelocity h T) x) v).ofLp i =
        ⟪v, fderiv ℝ (comparisonVelocity h T) x (basisVec i)⟫_ℝ := by
    rw [coord_eq_inner_basis, ContinuousLinearMap.adjoint_inner_left]
  have hrDiv : x 0 * (x 0 / h (x 2)) + x 1 * (x 1 / h (x 2)) = h (x 2) := by
    have hxx : x 0 * x 0 + x 1 * x 1 = h (x 2) ^ 2 := by
      unfold rSq at hxWall; linear_combination hxWall
    calc _ = (x 0 * x 0 + x 1 * x 1) / h (x 2) := by ring
      _ = h (x 2) := by rw [hxx]; field_simp [hne]
  have hPow2 : h (x 2) ^ (-2 : ℤ) = (h (x 2) ^ 2)⁻¹ := rfl
  have hPow3 : h (x 2) ^ (-3 : ℤ) = (h (x 2) ^ 3)⁻¹ := rfl
  have hPow1 : h (x 2) ^ (-1 : ℤ) = (h (x 2))⁻¹ := zpow_neg_one _
  have ha1 : deriv h (x 2) = jet h 1 (x 2) := (jet_one h (x 2)).symm
  have ha2 : deriv (deriv h) (x 2) = jet h 2 (x 2) / h (x 2) := by
    rw [jet_two]; field_simp [hne]
  have hIota : (AppC.Prop01GraphBoundary.normalFactor h (x 2))⁻¹ = inverseSlope h (x 2) := rfl
  have hNF : (AppC.Prop01GraphBoundary.normalFactor h (x 2))⁻¹ =
      Prop01ExactNormalResidual.normalFactor (jet h 1 (x 2)) := by
    simp [AppC.Prop01GraphBoundary.normalFactor, Prop01ExactNormalResidual.normalFactor, jet_one]
  let a := fun j => jet h j (x 2)
  let θ := T / h (x 2)
  have hWallRad :
      Rr * h (x 2) + R / h (x 2) =
        (h (x 2) ^ 2)⁻¹ * evaluate 1 θ a (radialDerivative (Prop01ComparisonRecursion.radialVelocity C5)) := by
    have hL : evalEvenSq 1 θ a velRadEvenPoly + evalEvenSq 1 θ a (radDerivEvenOpE velRadEvenPoly) =
        evaluate 1 θ a (radialDerivative (Prop01ComparisonRecursion.radialVelocity C5)) := by
      have hId := evaluate_eq_of_subE_nil C5_wall_identities.1 1 θ a
      rw [evaluate_wallE, evaluate_wallE, evaluate_addE,
        ← evalEvenSq_one C5_even_parity.2.1,
        ← evalEvenSq_one (isEvenRadial_radDerivEvenOpE C5_even_parity.2.1)] at hId
      exact hId
    dsimp [Rr, R, scalarPolyField]
    rw [hRho1, hPow3, hPow1]
    calc _ = (h (x 2) ^ 2)⁻¹ * (evalEvenSq 1 θ a velRadEvenPoly +
          evalEvenSq 1 θ a (radDerivEvenOpE velRadEvenPoly)) := by field_simp [hne]; ring
      _ = _ := by rw [hL]
  have hWallVz : Vr = (h (x 2) ^ 2)⁻¹ * evaluate 1 θ a (radialDerivative velAxPoly) := by
    have hId := evaluate_eq_of_subE_nil C5_wall_identities.2.1 1 θ a
    rw [evaluate_wallE, evaluate_wallE,
      ← evalEvenSq_one (isEvenRadial_radDerivEvenOpE C5_even_parity.2.2.1)] at hId
    dsimp [Vr, scalarPolyField]
    rw [hRho1, hPow2, hId]
  have hWallRz : Rz = (h (x 2) ^ 2)⁻¹ * evaluate 1 θ a (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) := by
    dsimp [Rz, scalarPolyField]
    rw [hRho1, hPow2, evalEvenSq_radialDivByRho_one C5_extra_even_parity.2.2.2.2.1]
  have hRadTraction :
      2 * evaluate 1 θ a (radialDerivative (Prop01ComparisonRecursion.radialVelocity C5)) -
          evaluate 1 θ a pressTaylorPoly -
          a 1 * (evaluate 1 θ a (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) +
            evaluate 1 θ a (radialDerivative velAxPoly)) =
        evaluate 1 θ a (radialTraction C5) -
          (normalPolynomial (a 1) - a 2 * normalCubePolynomial (a 1)) := by
    have hId := evaluate_eq_of_subE_nil C5_wall_identities.2.2.1 1 θ a
    rw [evaluate_wallE, evaluate_subE, evaluate_subE, evaluate_scaleE, evaluate_mulE,
      evaluate_addE, evaluate_subE, evaluate_subE, evaluate_iotaJet, evaluate_mulE,
      evaluate_iotaCubedJet] at hId
    have hj1 : evaluate 1 θ a [⟨⟨0, 0, [1]⟩, 1⟩] = a 1 := by
      simp [evaluate, Term.eval, Powers.eval]
    have hj2 : evaluate 1 θ a [⟨⟨0, 0, [2]⟩, 1⟩] = a 2 := by
      simp [evaluate, Term.eval, Powers.eval]
    rw [hj1, hj2] at hId
    linear_combination hId
  have hAxTraction :
      evaluate 1 θ a (axial 0 (Prop01ComparisonRecursion.radialVelocity C5)) +
          evaluate 1 θ a (radialDerivative velAxPoly) -
          a 1 * (2 * evaluate 1 θ a axialStrainPoly - evaluate 1 θ a pressTaylorPoly) =
        evaluate 1 θ a axialTractionPoly +
          a 1 * (normalPolynomial (a 1) - a 2 * normalCubePolynomial (a 1)) := by
    have hId := evaluate_eq_of_subE_nil C5_wall_identities.2.2.2 1 θ a
    rw [evaluate_wallE, evaluate_subE, evaluate_addE, evaluate_mulE, evaluate_subE,
      evaluate_scaleE, evaluate_addE, evaluate_mulE, evaluate_subE, evaluate_iotaJet,
      evaluate_mulE, evaluate_iotaCubedJet] at hId
    have hj1 : evaluate 1 θ a [⟨⟨0, 0, [1]⟩, 1⟩] = a 1 := by
      simp [evaluate, Term.eval, Powers.eval]
    have hj2 : evaluate 1 θ a [⟨⟨0, 0, [2]⟩, 1⟩] = a 2 := by
      simp [evaluate, Term.eval, Powers.eval]
    rw [hj1, hj2] at hId
    linear_combination hId
  have hPress : comparisonPressure h T x =
      (h (x 2))⁻¹ * (evaluate 1 θ a pressTaylorPoly + 2 * normalTail (a 1)) := by
    simp only [comparisonPressure, hRho1,
      evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2 zero_le_one,
      Real.sqrt_one]
    rfl
  have hCurv : AppC.Prop01GraphBoundary.graphCurvature h (x 2) =
      (h (x 2))⁻¹ * (Prop01ExactNormalResidual.normalFactor (a 1) -
        a 2 * Prop01ExactNormalResidual.normalFactor (a 1) ^ 3) := by
    rw [AppC.Prop01GraphBoundary.graphCurvature, ha2, ← hNF]
    field_simp [hne, (AppC.Prop01GraphBoundary.normalFactor_pos h (x 2)).ne']
    ring
  have hStressCoord (i : Fin 3) :
      (stress 1 (comparisonPressure h T x) (fderiv ℝ (comparisonVelocity h T) x) (wallNormal h x)).ofLp i =
        -comparisonPressure h T x * (wallNormal h x).ofLp i +
          ((fderiv ℝ (comparisonVelocity h T) x (wallNormal h x)).ofLp i +
            ⟪wallNormal h x, fderiv ℝ (comparisonVelocity h T) x (basisVec i)⟫_ℝ) := by
    simp only [stress, strain, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hAdj (wallNormal h x) i]
    ring
  have hJ0 := hJ (basisVec 0)
  have hJ1 := hJ (basisVec 1)
  have hJ2 := hJ (basisVec 2)
  have hJn0 := hJ (wallNormal h x)
  ext i
  have hCases : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → P i := fun P p0 p1 p2 => by
    fin_cases i <;> [exact p0; exact p1; exact p2]
  have hComb0 :
      -(comparisonPressure h T x / h (x 2)) +
          (2 * (Rr * h (x 2) + R / h (x 2)) - jet h 1 (x 2) * (Rz + Vr)) +
        AppC.Prop01GraphBoundary.graphCurvature h (x 2) / h (x 2) =
      (h (x 2) ^ 2)⁻¹ * wallResidual C5 (T / h (x 2)) (fun j => jet h j (x 2)) := by
    rw [hPress, hCurv, hWallRad, hWallVz, hWallRz]
    dsimp [a, θ] at hRadTraction ⊢
    rw [wallResidual, normalTail, normalCubeTail]
    field_simp [hne]
    linear_combination hRadTraction
  have hComb2 :
      jet h 1 (x 2) * (comparisonPressure h T x - AppC.Prop01GraphBoundary.graphCurvature h (x 2)) +
          ((Vr + Rz) * h (x 2) - 2 * jet h 1 (x 2) * Vz) =
        (h (x 2))⁻¹ * wallAxialResidual (T / h (x 2)) (fun j => jet h j (x 2)) := by
    have hWallVz' : Vz = (h (x 2))⁻¹ * evaluate 1 θ a axialStrainPoly := by
      dsimp [Vz, scalarPolyField]
      rw [hRho1, hPow1, evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.1 zero_le_one,
        Real.sqrt_one]
    rw [hPress, hCurv, hWallVz, hWallRz, hWallVz']
    dsimp [a, θ] at hAxTraction ⊢
    rw [wallAxialResidual, normalTail, normalCubeTail]
    field_simp [hne]
    linear_combination hAxTraction
  refine hCases (fun k : Fin 3 =>
    (stress 1 (comparisonPressure h T x) (fderiv ℝ (comparisonVelocity h T) x) (wallNormal h x) -
      AppC.Lemma06CapillaryExistence.capillaryWallTraction h x).ofLp k =
    (comparisonWallTraction h T x).ofLp k) ?_ ?_ ?_
  · rw [PiLp.sub_apply, hStressCoord 0, capillaryWallTraction_eq_neg_curvature_smul_wallNormal,
      PiLp.inner_apply, Fin.sum_univ_three, hJn0.1, hJ0.1, hJ0.2.1, hJ0.2.2]
    simp only [PiLp.smul_apply, smul_eq_mul, comparisonWallTraction, wallNormal, hIota, ha1,
      Real.inner_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, PiLp.single_apply]
    norm_num [Fin.ext_iff]
    linear_combination 2 * inverseSlope h (x 2) * Rr * x 0 * hrDiv + inverseSlope h (x 2) * x 0 * hComb0
  · rw [PiLp.sub_apply, hStressCoord 1, capillaryWallTraction_eq_neg_curvature_smul_wallNormal,
      PiLp.inner_apply, Fin.sum_univ_three, hJn0.2.1, hJ1.1, hJ1.2.1, hJ1.2.2]
    simp only [PiLp.smul_apply, smul_eq_mul, comparisonWallTraction, wallNormal, hIota, ha1,
      Real.inner_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, PiLp.single_apply]
    norm_num [Fin.ext_iff]
    linear_combination 2 * inverseSlope h (x 2) * Rr * x 1 * hrDiv + inverseSlope h (x 2) * x 1 * hComb0
  · rw [PiLp.sub_apply, hStressCoord 2, capillaryWallTraction_eq_neg_curvature_smul_wallNormal,
      PiLp.inner_apply, Fin.sum_univ_three, hJn0.2.2, hJ2.1, hJ2.2.1, hJ2.2.2]
    simp only [PiLp.smul_apply, smul_eq_mul, comparisonWallTraction, wallNormal, hIota, ha1,
      Real.inner_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, PiLp.single_apply]
    norm_num [Fin.ext_iff]
    linear_combination inverseSlope h (x 2) * (Vr + Rz) * hrDiv + inverseSlope h (x 2) * hComb2

theorem axialSectionIntegral_comparisonVelocity_ball {h : ℝ → ℝ} (hPosAll : ∀ z, 0 < h z)
    (T z : ℝ) :
    (∫ y : Transverse in Metric.ball 0 (h z),
        (comparisonVelocity h T (sectionPoint y z)).ofLp 2) =
      Real.pi * h z ^ 2 * comparisonAxialMean h T z := by
  have hz : 0 < h z := hPosAll z
  have hne : h z ≠ 0 := hz.ne'
  let a := fun j => jet h j z
  let θ := T / h z
  let F (r : ℝ) : ℝ := comparisonAxialMean h T z + evalEvenSq ((r / h z) ^ 2) θ a velAxPoly
  have hEq (y : Transverse) :
      (comparisonVelocity h T (sectionPoint y z)).ofLp 2 = F ‖y‖ := by
    have hNorm : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hRho : ρSq h (sectionPoint y z) = (‖y‖ / h z) ^ 2 := by
      dsimp [ρSq, rSq, sectionPoint]
      rw [← hNorm, div_pow]
    have hzpt : (sectionPoint y z).ofLp 2 = z := rfl
    change comparisonAxialMean h T ((sectionPoint y z).ofLp 2) +
        evalEvenSq (ρSq h (sectionPoint y z)) (T / h ((sectionPoint y z).ofLp 2))
          (fun j => jet h j ((sectionPoint y z).ofLp 2)) velAxPoly = F ‖y‖
    rw [hRho, hzpt]
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun y _ => hEq y),
    S02.Prop01Slab.integral_radialEuclideanDisc F hz.le]
  have hChange : (∫ r in (0 : ℝ)..h z, r * F r) =
      h z ^ 2 * ∫ ρ in (0 : ℝ)..1, ρ * (comparisonAxialMean h T z + evaluate ρ θ a velAxPoly) := by
    calc (∫ r in (0 : ℝ)..h z, r * F r)
        = h z * ∫ ρ in (0 : ℝ)..1, (h z * ρ) * F (h z * ρ) := by
          simpa only [smul_eq_mul, mul_zero, mul_one] using
            (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
              (fun r => r * F r) (h z)).symm
      _ = h z * (h z * ∫ ρ in (0 : ℝ)..1,
            ρ * (comparisonAxialMean h T z + evaluate ρ θ a velAxPoly)) := by
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ρ _ => ?_
          have hDiv : h z * ρ / h z = ρ := by field_simp [hne]
          simp only [F, hDiv, evalEvenSq_sq C5_even_parity.2.2.1]
          ring
      _ = h z ^ 2 * ∫ ρ in (0 : ℝ)..1,
            ρ * (comparisonAxialMean h T z + evaluate ρ θ a velAxPoly) := by ring
  rw [hChange]
  have hIntMean : IntervalIntegrable (fun ρ : ℝ => ρ * comparisonAxialMean h T z) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hContEv : Continuous (fun ρ : ℝ => evaluate ρ θ a velAxPoly) :=
    continuous_evaluate θ a velAxPoly
  have hIntVel : IntervalIntegrable (fun ρ : ℝ => ρ * evaluate ρ θ a velAxPoly) volume 0 1 :=
    (continuous_id.mul hContEv).intervalIntegrable 0 1
  have hSplit :
      (∫ ρ in (0 : ℝ)..1, ρ * (comparisonAxialMean h T z + evaluate ρ θ a velAxPoly)) =
        (∫ ρ in (0 : ℝ)..1, ρ * comparisonAxialMean h T z) +
          (∫ ρ in (0 : ℝ)..1, ρ * evaluate ρ θ a velAxPoly) := by
    have hFun : (fun ρ => ρ * (comparisonAxialMean h T z + evaluate ρ θ a velAxPoly)) =
        fun ρ => ρ * comparisonAxialMean h T z + ρ * evaluate ρ θ a velAxPoly := by
      funext ρ; ring
    rw [hFun, intervalIntegral.integral_add hIntMean hIntVel]
  rw [hSplit]
  have hZero := (quintic_zero_section_means θ a).1
  rw [show (comparison 5).v = velAxPoly from rfl] at hZero
  have hV0 : (∫ ρ in (0 : ℝ)..1, ρ * evaluate ρ θ a velAxPoly) = 0 := by linarith
  have hM : (∫ ρ in (0 : ℝ)..1, ρ * comparisonAxialMean h T z) =
      comparisonAxialMean h T z / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hRhoInt : (∫ ρ in (0 : ℝ)..1, ρ) = 1 / 2 := by simp
    rw [hRhoInt]; ring
  rw [hV0, hM, add_zero]
  ring

theorem axialForce_comparison_ball {h : ℝ → ℝ} (hhAll : ContDiff ℝ 5 h)
    (hPosAll : ∀ z, 0 < h z) (T z : ℝ) :
    (∫ y : Transverse in Metric.ball 0 (h z),
        ((stress 1 (comparisonPressure h T (sectionPoint y z))
            (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z)))
          (basisVec 2)).ofLp 2) +
      2 * Real.pi * (h z / Real.sqrt (1 + deriv h z ^ 2)) =
      Real.pi * T := by
  have hz : 0 < h z := hPosAll z
  have hne : h z ≠ 0 := hz.ne'
  let a := fun j => jet h j z
  let θ := T / h z
  let Sax := subE (scaleE 2 axialStrainPoly) pressTaylorPoly
  have hSaxEven : isEvenRadial Sax := c5_even_Sax
  let F (r : ℝ) : ℝ :=
    (h z)⁻¹ * (evalEvenSq ((r / h z) ^ 2) θ a Sax - 2 * normalTail (a 1))
  have hEq (y : Transverse) :
      ((stress 1 (comparisonPressure h T (sectionPoint y z))
          (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z)))
        (basisVec 2)).ofLp 2 = F ‖y‖ := by
    have hMem : (sectionPoint y z) 2 ∈ (Set.univ : Set ℝ) := Set.mem_univ _
    have hFD := hasFDerivAt_comparisonVelocity isOpen_univ hhAll hhAll.contDiffOn hPosAll T hMem
    have hAdj2 :
        (ContinuousLinearMap.adjoint (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z))
          (basisVec 2)).ofLp 2 =
        ((fderiv ℝ (comparisonVelocity h T) (sectionPoint y z))
          (basisVec 2)).ofLp 2 := by
      have h1 :
          (ContinuousLinearMap.adjoint (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z))
            (basisVec 2)).ofLp 2 =
          ⟪basisVec 2,
            ContinuousLinearMap.adjoint (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z))
              (basisVec 2)⟫_ℝ := by
        simp [PiLp.inner_apply, PiLp.single_apply]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
      simp [PiLp.inner_apply, PiLp.single_apply]
    have hJ22 :
        ((fderiv ℝ (comparisonVelocity h T) (sectionPoint y z))
          (basisVec 2)).ofLp 2 =
        scalarPolyField (-1) h T axialStrainPoly (sectionPoint y z) := by
      rw [hFD.fderiv]
      simp [radialPolyField, perpVec]
    have hStress2 :
        ((stress 1 (comparisonPressure h T (sectionPoint y z))
            (fderiv ℝ (comparisonVelocity h T) (sectionPoint y z)))
          (basisVec 2)).ofLp 2 =
        -comparisonPressure h T (sectionPoint y z) +
          2 * scalarPolyField (-1) h T axialStrainPoly (sectionPoint y z) := by
      simp only [stress, strain, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, mul_one, hAdj2, hJ22]
      norm_num
      ring
    have hNorm : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hRho : ρSq h (sectionPoint y z) = (‖y‖ / h z) ^ 2 := by
      dsimp [ρSq, rSq, sectionPoint]
      rw [← hNorm, div_pow]
    have hSaxEv :
        2 * evalEvenSq (ρSq h (sectionPoint y z)) θ a axialStrainPoly -
          evalEvenSq (ρSq h (sectionPoint y z)) θ a pressTaylorPoly =
        evalEvenSq (ρSq h (sectionPoint y z)) θ a Sax := by
      have hNonneg : 0 ≤ ρSq h (sectionPoint y z) := by unfold ρSq rSq; positivity
      rw [evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.1 hNonneg,
        evalEvenSq_eq_evaluate_sqrt C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.2 hNonneg,
        evalEvenSq_eq_evaluate_sqrt hSaxEven hNonneg]
      simp only [Sax, evaluate_subE, evaluate_scaleE]
      norm_num
    rw [hStress2]
    dsimp [comparisonPressure, scalarPolyField, F]
    rw [zpow_neg_one, ← hRho]
    have hzpt : (sectionPoint y z).ofLp 2 = z := rfl
    change -( (h ((sectionPoint y z).ofLp 2))⁻¹ *
        (evalEvenSq (ρSq h (sectionPoint y z)) (T / h ((sectionPoint y z).ofLp 2))
            (fun j => jet h j ((sectionPoint y z).ofLp 2)) pressTaylorPoly +
          2 * normalTail (jet h 1 ((sectionPoint y z).ofLp 2)))) +
      2 * ((h ((sectionPoint y z).ofLp 2))⁻¹ *
        evalEvenSq (ρSq h (sectionPoint y z)) (T / h ((sectionPoint y z).ofLp 2))
          (fun j => jet h j ((sectionPoint y z).ofLp 2)) axialStrainPoly) =
      (h z)⁻¹ * (evalEvenSq (ρSq h (sectionPoint y z)) θ a Sax - 2 * normalTail (a 1))
    rw [hzpt]
    linear_combination (h z)⁻¹ * hSaxEv
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun y _ => hEq y),
    S02.Prop01Slab.integral_radialEuclideanDisc F hz.le]
  have hChange : (∫ r in (0 : ℝ)..h z, r * F r) =
      h z * ∫ ρ in (0 : ℝ)..1, ρ * (evaluate ρ θ a Sax - 2 * normalTail (a 1)) := by
    calc (∫ r in (0 : ℝ)..h z, r * F r)
        = h z * ∫ ρ in (0 : ℝ)..1, (h z * ρ) * F (h z * ρ) := by
          simpa only [smul_eq_mul, mul_zero, mul_one] using
            (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
              (fun r => r * F r) (h z)).symm
      _ = h z * ∫ ρ in (0 : ℝ)..1, ρ * (evaluate ρ θ a Sax - 2 * normalTail (a 1)) := by
          congr 1
          refine intervalIntegral.integral_congr fun ρ _ => ?_
          have hDiv : h z * ρ / h z = ρ := by field_simp [hne]
          simp only [F, hDiv, evalEvenSq_sq hSaxEven]
          field_simp [hne]
  rw [hChange]
  have hPressId := c5_eq_pressTaylor
  have hDecomp (ρ : ℝ) :
      evaluate ρ θ a Sax - 2 * normalTail (a 1) =
        2 * (evaluate ρ θ a axialStrainPoly - evaluate 1 θ a pressMeanPoly) -
          evaluate ρ θ a pressCorrPoly +
          (θ - 2 * Prop01ExactNormalResidual.normalFactor (a 1)) := by
    have hMeanZero : evaluate ρ θ a pressMeanPoly = evaluate 1 θ a pressMeanPoly := by
      have hZeroEq : ∀ q : Expansion, isZeroRadial q → evaluate ρ θ a q = evaluate 1 θ a q := by
        intro q hq
        induction q with
        | nil => rfl
        | cons t q ih =>
          have ht0 : t.powers.radial = 0 := hq t List.mem_cons_self
          simp [evaluate, Term.eval, Powers.eval, ht0, ih fun u hu => hq u (List.mem_cons_of_mem _ hu)]
      exact hZeroEq pressMeanPoly C5_even_parity.2.2.2.2.2.2.1
    have hP := evaluate_eq_of_subE_nil hPressId ρ θ a
    rw [evaluate_addE, evaluate_subE, evaluate_addE, evaluate_scaleE, evaluate_scaleE,
      evaluate_iotaJet, hMeanZero] at hP
    have hF : evaluate ρ θ a [⟨⟨0, 1, []⟩, 1⟩] = θ := by
      simp [evaluate, Term.eval, Powers.eval]
    rw [hF] at hP
    simp only [Sax, evaluate_subE, evaluate_scaleE]
    unfold normalTail
    linear_combination -(hP)
  have hCont (p : Expansion) : Continuous (fun ρ : ℝ => evaluate ρ θ a p) :=
    continuous_evaluate θ a p
  have hIntAx : IntervalIntegrable (fun ρ : ℝ => ρ * (2 * evaluate ρ θ a axialStrainPoly)) volume 0 1 :=
    (continuous_id.mul (continuous_const.mul (hCont axialStrainPoly))).intervalIntegrable 0 1
  have hIntMean : IntervalIntegrable (fun ρ : ℝ => ρ * (2 * evaluate 1 θ a pressMeanPoly)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hIntCorr : IntervalIntegrable (fun ρ : ℝ => ρ * evaluate ρ θ a pressCorrPoly) volume 0 1 :=
    (continuous_id.mul (hCont pressCorrPoly)).intervalIntegrable 0 1
  have hIntConst : IntervalIntegrable (fun ρ : ℝ => ρ * (θ - 2 * Prop01ExactNormalResidual.normalFactor (a 1))) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hFunEq :
      (fun ρ : ℝ => ρ * (evaluate ρ θ a Sax - 2 * normalTail (a 1))) =
        fun ρ => (ρ * (2 * evaluate ρ θ a axialStrainPoly) - ρ * (2 * evaluate 1 θ a pressMeanPoly)) -
          ρ * evaluate ρ θ a pressCorrPoly +
          ρ * (θ - 2 * Prop01ExactNormalResidual.normalFactor (a 1)) := by
    funext ρ
    rw [hDecomp ρ]
    ring
  rw [hFunEq, intervalIntegral.integral_add ((hIntAx.sub hIntMean).sub hIntCorr) hIntConst,
    intervalIntegral.integral_sub (hIntAx.sub hIntMean) hIntCorr,
    intervalIntegral.integral_sub hIntAx hIntMean]
  have hMeanEv : 2 * ∫ ρ in (0 : ℝ)..1, ρ * evaluate ρ θ a axialStrainPoly =
      evaluate 1 θ a pressMeanPoly := by
    rw [show pressMeanPoly = sectionMean axialStrainPoly from rfl]
    exact (evaluate_sectionMean_integral θ a 1 axialStrainPoly).symm
  have hAxVal : (∫ ρ in (0 : ℝ)..1, ρ * (2 * evaluate ρ θ a axialStrainPoly)) =
      evaluate 1 θ a pressMeanPoly := by
    calc (∫ ρ in (0 : ℝ)..1, ρ * (2 * evaluate ρ θ a axialStrainPoly))
        = 2 * ∫ ρ in (0 : ℝ)..1, ρ * evaluate ρ θ a axialStrainPoly := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ρ _ => ?_
          ring
      _ = evaluate 1 θ a pressMeanPoly := hMeanEv
  have hMeanVal : (∫ ρ in (0 : ℝ)..1, ρ * (2 * evaluate 1 θ a pressMeanPoly)) =
      evaluate 1 θ a pressMeanPoly := by
    rw [intervalIntegral.integral_mul_const]
    have hRhoInt : (∫ ρ in (0 : ℝ)..1, ρ) = 1 / 2 := by simp
    rw [hRhoInt]; ring
  have hCorrVal : (∫ ρ in (0 : ℝ)..1, ρ * evaluate ρ θ a pressCorrPoly) = 0 := by
    have hQ := (quintic_zero_section_means θ a).2
    rw [show (comparison 5).pressureCorrection = pressCorrPoly from rfl] at hQ
    linarith
  have hConstVal : (∫ ρ in (0 : ℝ)..1, ρ * (θ - 2 * Prop01ExactNormalResidual.normalFactor (a 1))) =
      (θ - 2 * Prop01ExactNormalResidual.normalFactor (a 1)) / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hRhoInt : (∫ ρ in (0 : ℝ)..1, ρ) = 1 / 2 := by simp
    rw [hRhoInt]; ring
  rw [hAxVal, hMeanVal, hCorrVal, hConstVal, sub_self, zero_sub, neg_zero, zero_add]
  have hNFval : Prop01ExactNormalResidual.normalFactor (a 1) = (Real.sqrt (1 + deriv h z ^ 2))⁻¹ := by
    simp only [Prop01ExactNormalResidual.normalFactor, a, jet_one]
  rw [hNFval]
  dsimp [θ]
  field_simp [hne, (Real.sqrt_pos.2 (by positivity : 0 < 1 + deriv h z ^ 2)).ne']
  ring

end
end DropFormation.Manuscript.S05.Prop01ComparisonField
