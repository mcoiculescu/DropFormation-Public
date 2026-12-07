import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma04NaturalPullback
import DropFormation.Manuscript.S05.Prop01WeightedClosure
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The Eulerian closure estimates used in Lemma F.4

The weight-two part of the normalized closure is the explicit second-order
Stokes polynomial. The screened and local suprema in Proposition 5.1 are
kept in the remainder hypothesis.
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppF.Lemma04ClosureBounds

open S05.Prop01JetIdentities S05.Prop01JetScale S05.Prop01WeightedMonomials
open S05.Prop01WeightedEvaluation S05.Prop01WeightedClosure
open Lemma04NaturalPullback

/-- The weight-two polynomial in the normalized second-order closure. -/
def quadraticExpansion : Expansion :=
  [⟨3 / 4, 0, 0, [2]⟩, ⟨1 / 4, 1, 0, [2]⟩,
   ⟨1 / 4, 0, 0, [1, 1]⟩, ⟨-3 / 4, 1, 0, [1, 1]⟩]

theorem quadraticExpansion_valid : Valid 2 2 quadraticExpansion := by
  decide +kernel

/-- The actual normalized error `E/h`. -/
noncomputable def normalizedClosure (h E : ℝ → ℝ) (z : ℝ) : ℝ := E z / h z

/-- The evaluated normalized second-order error `E₂*/h`. -/
noncomputable def normalizedQuadratic (h : ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  physicalEval h T quadraticExpansion

/-- The normalized remainder `R/h`. -/
noncomputable def normalizedRemainder (h E : ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  normalizedClosure h E - normalizedQuadratic h T

theorem normalizedQuadratic_eq_jet_formula (h : ℝ → ℝ) (T z : ℝ) :
    normalizedQuadratic h T z = (1 / 4) *
      ((3 + forceRatio h T z) * jet h 2 z + (1 - 3 * forceRatio h T z) * jet h 1 z ^ 2) := by
  norm_num [normalizedQuadratic, physicalEval, quadraticExpansion, evaluate, Monomial.eval]
  ring

theorem normalizedQuadratic_eq_physical {h : ℝ → ℝ} {z : ℝ} (T : ℝ) (hz : h z ≠ 0) :
    normalizedQuadratic h T z =
      ((3 * h z + T) * h z * iteratedDeriv 2 h z + (h z - 3 * T) * deriv h z ^ 2) /
        (4 * h z) := by
  rw [normalizedQuadratic_eq_jet_formula,
    ← evaluate_secondOrder (forceRatio h T z) (fun j => jet h j z)]
  exact evaluate_secondOrder_physical T hz

theorem normalizedRemainder_eq_physical {h E : ℝ → ℝ} {z : ℝ} (T : ℝ) (hz : h z ≠ 0) :
    normalizedRemainder h E T z =
      (E z - ((3 * h z + T) * h z * iteratedDeriv 2 h z +
        (h z - 3 * T) * deriv h z ^ 2) / 4) / h z := by
  simp only [normalizedRemainder, Pi.sub_apply, normalizedClosure,
    normalizedQuadratic_eq_physical T hz, sub_div, div_div]

theorem normalizedClosure_eq_add (h E : ℝ → ℝ) (T : ℝ) :
    normalizedClosure h E = normalizedQuadratic h T + normalizedRemainder h E T := by
  funext z
  change normalizedClosure h E z = normalizedQuadratic h T z +
    (normalizedClosure h E z - normalizedQuadratic h T z)
  ring

theorem contDiffOn_normalizedQuadratic {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ 7 h U) (hpos : ∀ z ∈ U, h z ≠ 0) (T : ℝ) :
    ContDiffOn ℝ 4 (normalizedQuadratic h T) U := by
  have h₄ : ContDiffOn ℝ 4 h U := hh.of_le (by norm_num)
  have hd₅ : ContDiffOn ℝ 5 (deriv h) U := hh.deriv_of_isOpen hU (by norm_num)
  have hd₄ : ContDiffOn ℝ 4 (deriv h) U := hd₅.of_le (by norm_num)
  have hdd₄ : ContDiffOn ℝ 4 (deriv (deriv h)) U := hd₅.deriv_of_isOpen hU (by norm_num)
  have hA₁ : ContDiffOn ℝ 4 (jet h 1) U := by
    exact hd₄.congr (fun z _ => jet_one h z)
  have hA₂ : ContDiffOn ℝ 4 (jet h 2) U := by
    exact (h₄.mul hdd₄).congr (fun z _ => jet_two h z)
  have hθ : ContDiffOn ℝ 4 (forceRatio h T) U := contDiffOn_const.div h₄ hpos
  have hOne : ContDiffOn ℝ 4 (fun _ : ℝ => (1 : ℝ)) U := contDiffOn_const
  have hThree : ContDiffOn ℝ 4 (fun _ : ℝ => (3 : ℝ)) U := contDiffOn_const
  have hQuarter : ContDiffOn ℝ 4 (fun _ : ℝ => (1 / 4 : ℝ)) U := contDiffOn_const
  refine (hQuarter.mul (((hThree.add hθ).mul hA₂).add
    ((hOne.sub (hThree.mul hθ)).mul (hA₁.pow 2)))).congr ?_
  intro z _
  exact normalizedQuadratic_eq_jet_formula h T z

theorem differentiableAt_heightJet {h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 7 h U) {z : ℝ} (hz : z ∈ U)
    {k : ℕ} (hk : k ≤ 6) : DifferentiableAt ℝ (iteratedDeriv k h) z := by
  have hlt : (k : ℕ∞ω) < 7 := by
    exact_mod_cast Nat.lt_succ_of_le hk
  have hd := hh.differentiableOn_iteratedDerivWithin hlt hU.uniqueDiffOn
  apply ((hd z hz).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with x hx using
    (iteratedDerivWithin_of_isOpen hU hx).symm

/-- The exact screened supremum in the first term of Proposition 5.1. -/
noncomputable def screenedJetSup (h : ℝ → ℝ) (T μ ν z₀ : ℝ) : ℝ :=
  sSup (range fun z : ℝ => Real.exp (-μ * Lemma03.naturalDistance h z₀ z / 4) *
    ((1 + |forceRatio h T z|) * jetScale ν 6 (fun k => jet h k z) ^ ν))

/-- The exact local supremum in the second term of Proposition 5.1. -/
noncomputable def localJetSup (h : ℝ → ℝ) (T ν p z₀ : ℝ) : ℝ :=
  sSup ((fun z : ℝ => (1 + |forceRatio h T z|) * jetScale ν 10 (fun k => jet h k z) ^ p) ''
    Icc (z₀ - h z₀) (z₀ + h z₀))

/-- The pointwise remainder conclusion of Proposition 5.1 at one centre. -/
def RemainderPointwise (h E : ℝ → ℝ) (T μ ν C z₀ : ℝ) : Prop :=
  ∀ j ≤ 4, |iterateD h j (normalizedRemainder h E T) z₀| ≤ C *
    (μ ^ (-1 / 2 : ℝ) * screenedJetSup h T μ ν z₀ +
      localJetSup h T ν (min ((4 + j : ℕ) : ℝ) ν) z₀)

/-- Grading and screening for the jet suprema at a given centre. -/
structure ClosureJetEnvelope (h W : ℝ → ℝ) (T μ ν K F z₀ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ W x
  scale : 1 ≤ K
  small : K * W z₀ ≤ 1
  force_nonneg : 0 ≤ F
  force : ∀ x, 1 + |forceRatio h T x| ≤ F
  global_jets : ∀ x, jetScale ν 6 (fun k => jet h k x) ≤ K * W x
  local_jets : ∀ x ∈ Icc (z₀ - h z₀) (z₀ + h z₀),
    jetScale ν 10 (fun k => jet h k x) ≤ K * W z₀
  screened : ∀ x, Real.exp (-μ * Lemma03.naturalDistance h z₀ x / 4) * (W x) ^ ν ≤ (W z₀) ^ ν

private theorem center_mem_local {h : ℝ → ℝ} {z₀ : ℝ} (h₀ : 0 ≤ h z₀) :
    z₀ ∈ Icc (z₀ - h z₀) (z₀ + h z₀) :=
  ⟨sub_le_self _ h₀, le_add_of_nonneg_right h₀⟩

private theorem rescaled_power_le {K w ν p : ℝ} (hK : 1 ≤ K) (hw : 0 ≤ w)
    (hp : p ≤ ν) : (K * w) ^ p ≤ K ^ ν * w ^ p := by
  rw [Real.mul_rpow (zero_le_one.trans hK) hw]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK hp)
    (Real.rpow_nonneg hw _)

theorem screenedJetSup_le {h W : ℝ → ℝ} {T μ ν K F z₀ : ℝ}
    (hν : 0 ≤ ν) (env : ClosureJetEnvelope h W T μ ν K F z₀) :
    screenedJetSup h T μ ν z₀ ≤ F * K ^ ν * (W z₀) ^ ν := by
  apply csSup_le (range_nonempty _)
  rintro y ⟨x, rfl⟩
  have hK₀ : 0 ≤ K := zero_le_one.trans env.scale
  have hPow := Real.rpow_le_rpow (jetScale_nonneg ν 6 _) (env.global_jets x) hν
  calc
    _ ≤ Real.exp (-μ * Lemma03.naturalDistance h z₀ x / 4) * (F * (K * W x) ^ ν) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (env.force x) hPow (Real.rpow_nonneg (jetScale_nonneg ν 6 _) _)
          env.force_nonneg) (Real.exp_nonneg _)
    _ = (F * K ^ ν) * (Real.exp (-μ * Lemma03.naturalDistance h z₀ x / 4) * (W x) ^ ν) := by
      rw [Real.mul_rpow hK₀ (env.nonneg x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (env.screened x)
      (mul_nonneg env.force_nonneg (Real.rpow_nonneg hK₀ _))

theorem localJetSup_le {h W : ℝ → ℝ} {T μ ν p K F z₀ : ℝ}
    (h₀ : 0 ≤ h z₀) (hp : 0 ≤ p) (hpν : p ≤ ν)
    (env : ClosureJetEnvelope h W T μ ν K F z₀) :
    localJetSup h T ν p z₀ ≤ F * K ^ ν * (W z₀) ^ p := by
  apply csSup_le ((show (Icc (z₀ - h z₀) (z₀ + h z₀)).Nonempty from
    ⟨z₀, center_mem_local h₀⟩).image _)
  rintro y ⟨x, hx, rfl⟩
  have hPow := Real.rpow_le_rpow (jetScale_nonneg ν 10 _) (env.local_jets x hx) hp
  calc
    _ ≤ F * (K * W z₀) ^ p := mul_le_mul (env.force x) hPow
      (Real.rpow_nonneg (jetScale_nonneg ν 10 _) _) env.force_nonneg
    _ ≤ F * (K ^ ν * (W z₀) ^ p) :=
      mul_le_mul_of_nonneg_left (rescaled_power_le env.scale (env.nonneg z₀) hpν)
        env.force_nonneg
    _ = _ := by ring

/-- Coefficient mass for the quadratic contribution through order four. -/
noncomputable def quadraticConstant : ℝ := coefficientEnvelope quadraticExpansion 4

theorem quadraticConstant_pos : 0 < quadraticConstant :=
  coefficientEnvelope_pos quadraticExpansion 4

/-- The constant in the natural remainder estimate after screening. -/
noncomputable def remainderConstant (C F K μ ν : ℝ) : ℝ :=
  C * F * K ^ ν * (μ ^ (-1 / 2 : ℝ) + 1)

theorem remainderConstant_nonneg {C F K μ ν : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hK : 0 ≤ K) (hμ : 0 ≤ μ) :
    0 ≤ remainderConstant C F K μ ν :=
  mul_nonneg (mul_nonneg (mul_nonneg hC hF) (Real.rpow_nonneg hK _))
    (add_nonneg (Real.rpow_nonneg hμ _) zero_le_one)

/-- The natural remainder bound uses exactly the screened and local terms
of Proposition 5.1. -/
theorem abs_iterateD_remainder_le {h W E : ℝ → ℝ} {T μ ν K F C z₀ : ℝ}
    (h₀ : 0 ≤ h z₀) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (env : ClosureJetEnvelope h W T μ ν K F z₀)
    (input : RemainderPointwise h E T μ ν C z₀) {j : ℕ} (hj : j ≤ 4) :
    |iterateD h j (normalizedRemainder h E T) z₀| ≤
      remainderConstant C F K μ ν * (W z₀) ^ (min ((4 + j : ℕ) : ℝ) ν) := by
  let p := min ((4 + j : ℕ) : ℝ) ν
  have hp : 0 ≤ p := le_min (Nat.cast_nonneg _) hν
  have hpν : p ≤ ν := min_le_right _ _
  have hw : 0 ≤ W z₀ := env.nonneg z₀
  have hw₁ : W z₀ ≤ 1 := (le_mul_of_one_le_left hw env.scale).trans env.small
  have hS := screenedJetSup_le hν env
  have hB := localJetSup_le h₀ hp hpν env
  have hμPow : 0 ≤ μ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hμ _
  have hS' : screenedJetSup h T μ ν z₀ ≤ F * K ^ ν * (W z₀) ^ p :=
    hS.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hw hw₁ hp hpν)
      (mul_nonneg env.force_nonneg (Real.rpow_nonneg (zero_le_one.trans env.scale) _)))
  calc
    _ ≤ C * (μ ^ (-1 / 2 : ℝ) * screenedJetSup h T μ ν z₀ +
        localJetSup h T ν p z₀) := input j hj
    _ ≤ C * (μ ^ (-1 / 2 : ℝ) * (F * K ^ ν * (W z₀) ^ p) +
        F * K ^ ν * (W z₀) ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS' hμPow) hB) hC
    _ = _ := by unfold remainderConstant; ring

/-- The explicit quadratic closure has weight two even after natural
differentiation. -/
theorem abs_iterateD_quadratic_le {h W : ℝ → ℝ} {T μ ν K F z₀ : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hh : ContDiffOn ℝ 7 h U)
    (hpos : ∀ x ∈ U, 0 < h x) (hν : 0 < ν)
    (env : ClosureJetEnvelope h W T μ ν K F z₀) {j : ℕ} (hj : j ≤ 4) :
    |iterateD h j (normalizedQuadratic h T) z₀| ≤
      (quadraticConstant * F * K ^ ν) * (W z₀) ^ (min ((2 + j : ℕ) : ℝ) ν) := by
  let p := min ((2 + j : ℕ) : ℝ) ν
  let s := K * W z₀
  have hs : 0 ≤ s := mul_nonneg (zero_le_one.trans env.scale) (env.nonneg z₀)
  have hE := eqOn_iterateD hU T (by decide) quadraticExpansion_valid j
    (fun x hx => (hpos x hx).ne')
    (fun x hx k hk => differentiableAt_heightJet hU hh hx (by omega))
  change |iterateD h j (physicalEval h T quadraticExpansion) z₀| ≤ _
  rw [hE hz₀]
  have hScale := env.local_jets z₀ (center_mem_local (hpos z₀ hz₀).le)
  have hJets (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ 2 + j) :
      |jet h k z₀| ≤ s ^ (min (k : ℝ) ν) :=
    (abs_jet_le hν (k := 10) (a := fun i => jet h i z₀) hk (by omega)).trans
      (Real.rpow_le_rpow (jetScale_nonneg ν 10 _) hScale (le_min (Nat.cast_nonneg _) hν.le))
  have hPoly := abs_evaluate_le (θ := forceRatio h T z₀)
    (iterate_valid (by decide) quadraticExpansion_valid j)
    hν.le hs env.small (abs_inverseSlope_le_one h z₀) hJets
  have hMass := coefficientMass_le_envelope quadraticExpansion hj
  calc
    _ ≤ coefficientMass (iterateExpansion quadraticExpansion j) *
        ((1 + |forceRatio h T z₀|) * s ^ p) := hPoly
    _ ≤ quadraticConstant * (F * (K ^ ν * (W z₀) ^ p)) :=
      mul_le_mul hMass (mul_le_mul (env.force z₀)
        (rescaled_power_le env.scale (env.nonneg z₀) (min_le_right _ _))
        (Real.rpow_nonneg hs _) env.force_nonneg)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hs _)) quadraticConstant_pos.le
    _ = _ := by ring

/-- The constant after adding the weight-two polynomial and the remainder. -/
noncomputable def closureConstant (C F K μ ν : ℝ) : ℝ :=
  quadraticConstant * F * K ^ ν + remainderConstant C F K μ ν

/-- The full natural error bound follows from the actual second-order
closure and the Proposition 5.1 remainder estimate. -/
theorem abs_iterateD_closure_le {h W E : ℝ → ℝ} {T μ ν K F C z₀ : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hh : ContDiffOn ℝ 7 h U)
    (hpos : ∀ x ∈ U, 0 < h x) (hμ : 0 ≤ μ) (hν : 0 < ν) (hC : 0 ≤ C)
    (hR : ContDiffOn ℝ 4 (normalizedRemainder h E T) U)
    (env : ClosureJetEnvelope h W T μ ν K F z₀)
    (input : RemainderPointwise h E T μ ν C z₀) {j : ℕ} (hj : j ≤ 4) :
    |iterateD h j (normalizedClosure h E) z₀| ≤
      closureConstant C F K μ ν * (W z₀) ^ (min ((2 + j : ℕ) : ℝ) ν) := by
  have hQ : ContDiffOn ℝ 4 (normalizedQuadratic h T) U :=
    contDiffOn_normalizedQuadratic hU hh (fun x hx => (hpos x hx).ne') T
  have h₄ : ContDiffOn ℝ 4 h U := hh.of_le (by norm_num)
  rw [normalizedClosure_eq_add h E T,
    iterateD_add_eqOn hU hj h₄ hQ hR hz₀]
  change |iterateD h j (normalizedQuadratic h T) z₀ +
    iterateD h j (normalizedRemainder h E T) z₀| ≤ _
  have hBoundQ := abs_iterateD_quadratic_le hU hz₀ hh hpos hν env hj
  have hBoundR := abs_iterateD_remainder_le (hpos z₀ hz₀).le hμ hν.le hC env input hj
  have hw : 0 ≤ W z₀ := env.nonneg z₀
  have hw₁ : W z₀ ≤ 1 := (le_mul_of_one_le_left hw env.scale).trans env.small
  have hExp : min ((2 + j : ℕ) : ℝ) ν ≤ min ((4 + j : ℕ) : ℝ) ν :=
    min_le_min_right _ (by exact_mod_cast (show 2 + j ≤ 4 + j by omega))
  have hRnonneg := remainderConstant_nonneg (ν := ν) hC env.force_nonneg
    (zero_le_one.trans env.scale) hμ
  have hBoundR' := hBoundR.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hw hw₁ (le_min (Nat.cast_nonneg _) hν.le) hExp) hRnonneg)
  exact (abs_add_le _ _).trans ((add_le_add hBoundQ hBoundR').trans
    (le_of_eq (by unfold closureConstant; ring)))

end DropFormation.Manuscript.AppF.Lemma04ClosureBounds
