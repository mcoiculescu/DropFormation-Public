import DropFormation.Definitions.Geometry
import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppB.WindowEnergy
import DropFormation.Manuscript.AppF.Lemma03ComparisonField
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01Slab
import DropFormation.Manuscript.S05.Prop01ComparisonRecursion

/-!
# Pointwise residual, gradient, traction, and axial-force identities for `comparison 3`

Derives the exact momentum residual `Δu_a - ∇p_a`, wall traction residual
`σ(u_a, p_a) n + κ n`, disk axial stress flux `∫ (σ e_z)_z = π T - 2π b ι`,
uniform graded comparison bounds via `vanishesBelow` + `gradedSize`, and the
window gradient comparison bound for `AppB.WindowEnergy.comparisonGradient_le_of_scaled`.
-/

namespace DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities

open MeasureTheory Set
open scoped BigOperators InnerProductSpace
open DropFormation.Manuscript.AppB.WindowEnergy
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
  (gradedSize gradedSize_nonneg jet localSize windowDomain)
open DropFormation.Manuscript.AppF.Lemma03ComparisonField
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open DropFormation.Manuscript.S02.Prop01Slab (integral_radialEuclideanDisc)
open DropFormation.Manuscript.S05.Prop01ComparisonRecursion
open DropFormation.Manuscript.S05.Prop01JetIdentities (jet_one jet_two)

noncomputable section

/-! ### `vanishesBelow` and `hasJetRange` facts for `comparison 3` slices -/

def baseB : Expansion := [⟨⟨0, 1, []⟩, 1 / 3⟩, ⟨⟨0, 0, []⟩, -1 / 3⟩]
def baseL0 : Expansion := [⟨⟨0, 1, []⟩, -1 / 6⟩, ⟨⟨0, 0, []⟩, 1 / 6⟩]

theorem baseB_sub_vanishes : vanishesBelow 1 (subE compB baseB) := by decide +kernel
theorem baseB_sub_jetRange : hasJetRange 4 (subE compB baseB) := by decide +kernel
theorem baseL0_sub_vanishes : vanishesBelow 1 (subE compL0 baseL0) := by decide +kernel
theorem baseL0_sub_jetRange : hasJetRange 4 (subE compL0 baseL0) := by decide +kernel
theorem compL2_vanishes : vanishesBelow 1 compL2 := by decide +kernel
theorem compL2_jetRange4 : hasJetRange 4 compL2 := by decide +kernel
theorem compV0_vanishes : vanishesBelow 1 compV0 := by decide +kernel
theorem compV0_jetRange4 : hasJetRange 4 compV0 := by decide +kernel
theorem compV2_vanishes : vanishesBelow 1 compV2 := by decide +kernel
theorem compV2_jetRange4 : hasJetRange 4 compV2 := by decide +kernel
theorem compS0_sub_vanishes : vanishesBelow 1 (subE compS0 baseB) := by decide +kernel
theorem compS0_sub_jetRange : hasJetRange 4 (subE compS0 baseB) := by decide +kernel
theorem compS2_vanishes : vanishesBelow 1 compS2 := by decide +kernel
theorem compS2_jetRange4 : hasJetRange 4 compS2 := by decide +kernel
theorem compL0_ax_vanishes : vanishesBelow 1 (axial (-1) compL0) := by decide +kernel
theorem compL0_ax_jetRange4 : hasJetRange 4 (axial (-1) compL0) := by decide +kernel
theorem compL2_ax_vanishes : vanishesBelow 1 (axial (-3) compL2) := by decide +kernel
theorem compL2_ax_jetRange4 : hasJetRange 4 (axial (-3) compL2) := by decide +kernel

theorem radMom_slice1_vanishes : vanishesBelow 3 (coeffAt 1 (radialMomentum (comparison 3))) := by
  decide +kernel
theorem radMom_slice1_jetRange : hasJetRange 4 (coeffAt 1 (radialMomentum (comparison 3))) := by
  decide +kernel
theorem radMom_slice3_vanishes : vanishesBelow 3 (coeffAt 3 (radialMomentum (comparison 3))) := by
  decide +kernel
theorem radMom_slice3_jetRange : hasJetRange 4 (coeffAt 3 (radialMomentum (comparison 3))) := by
  decide +kernel

theorem axMom_slice0_vanishes : vanishesBelow 3 (coeffAt 0 (axialMomentum (comparison 3))) := by
  decide +kernel
theorem axMom_slice0_jetRange : hasJetRange 4 (coeffAt 0 (axialMomentum (comparison 3))) := by
  decide +kernel
theorem axMom_slice2_vanishes : vanishesBelow 3 (coeffAt 2 (axialMomentum (comparison 3))) := by
  decide +kernel
theorem axMom_slice2_jetRange : hasJetRange 4 (coeffAt 2 (axialMomentum (comparison 3))) := by
  decide +kernel

theorem radTract_slice0_vanishes : vanishesBelow 3 (coeffAt 0 (radialTraction (comparison 3))) := by
  decide +kernel
theorem radTract_slice0_jetRange : hasJetRange 4 (coeffAt 0 (radialTraction (comparison 3))) := by
  decide +kernel
theorem axTract_jetRange4 : hasJetRange 4 (axialTraction (comparison 3)) := by
  decide +kernel

/-! ### Generic `gradedSize` bounds on `evalZ` and algebraic `iota` remainder bounds -/

theorem abs_jet_le_gradedSize {b : ℝ → ℝ} {z : ℝ} {j : ℕ}
    (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (hg : gradedSize b z ≤ 1) :
    |jet b j z| ≤ gradedSize b z := by
  have hj_abs_sq : ∀ {r : ℝ}, √|r| ≤ gradedSize b z → |r| ≤ gradedSize b z ^ 2 := by
    intro r hr
    have hr0 : 0 ≤ √|r| := Real.sqrt_nonneg _
    have := mul_self_le_mul_self hr0 hr
    simpa [Real.mul_self_sqrt (abs_nonneg r), sq] using this
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
  · exact le_max_left _ _
  · have h2 : √|jet b 2 z| ≤ gradedSize b z :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (hj_abs_sq h2).trans (by nlinarith [gradedSize_nonneg b z])
  · have h3 : √|jet b 3 z| ≤ gradedSize b z :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hj_abs_sq h3).trans (by nlinarith [gradedSize_nonneg b z])
  · have h4 : √|jet b 4 z| ≤ gradedSize b z :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hj_abs_sq h4).trans (by nlinarith [gradedSize_nonneg b z])

theorem abs_jet_le_gradedSize_sq {b : ℝ → ℝ} {z : ℝ} {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    |jet b j z| ≤ gradedSize b z ^ 2 := by
  have hj_abs_sq : ∀ {r : ℝ}, √|r| ≤ gradedSize b z → |r| ≤ gradedSize b z ^ 2 := by
    intro r hr
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hr
    simpa [Real.mul_self_sqrt (abs_nonneg r), sq] using this
  rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl
  · exact hj_abs_sq ((le_max_left _ _).trans (le_max_right _ _))
  · exact hj_abs_sq ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact hj_abs_sq ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem abs_prod_jets_le_one {b : ℝ → ℝ} {z : ℝ} {js : List ℕ}
    (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ 4) (hg : gradedSize b z ≤ 1) :
    |(js.map (fun j => jet b j z)).prod| ≤ 1 := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hj := hjs j (by simp)
    have hjb := abs_jet_le_gradedSize hj.1 hj.2 hg
    have hrest := ih (fun k hk => hjs k (by simp [hk]))
    simp only [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_one₀ (hjb.trans hg) (abs_nonneg _) hrest

private theorem abs_prod_jets_le_of_sum_ge_one {b : ℝ → ℝ} {z : ℝ} {js : List ℕ}
    (hsum : 1 ≤ js.sum) (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ 4) (hg : gradedSize b z ≤ 1) :
    |(js.map (fun j => jet b j z)).prod| ≤ gradedSize b z := by
  cases js with
  | nil => simp at hsum
  | cons j js =>
    have hj := hjs j (by simp)
    have hjb := abs_jet_le_gradedSize hj.1 hj.2 hg
    have hrest := abs_prod_jets_le_one (js := js) (fun k hk => hjs k (by simp [hk])) hg
    simp only [List.map_cons, List.prod_cons, abs_mul]
    calc
      |jet b j z| * |(js.map (fun k => jet b k z)).prod|
          ≤ |jet b j z| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
      _ = |jet b j z| := mul_one _
      _ ≤ gradedSize b z := hjb

private theorem abs_prod_jets_le_of_sum_ge_three {b : ℝ → ℝ} {z : ℝ} {js : List ℕ}
    (hsum : 3 ≤ js.sum) (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ 4) (hg : gradedSize b z ≤ 1) :
    |(js.map (fun j => jet b j z)).prod| ≤ gradedSize b z ^ 2 := by
  cases js with
  | nil => simp at hsum
  | cons j js =>
    have hj := hjs j (by simp)
    cases js with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact abs_jet_le_gradedSize_sq (by omega) hj.2
    | cons k js' =>
      have hk := hjs k (by simp)
      have hjb := abs_jet_le_gradedSize hj.1 hj.2 hg
      have hkb := abs_jet_le_gradedSize hk.1 hk.2 hg
      have hrest := abs_prod_jets_le_one (js := js') (fun l hl => hjs l (by simp [hl])) hg
      simp only [List.map_cons, List.prod_cons, abs_mul]
      calc
        |jet b j z| * (|jet b k z| * |(js'.map (fun l => jet b l z)).prod|)
            ≤ gradedSize b z * (gradedSize b z * 1) := by
              refine mul_le_mul hjb ?_ (by positivity) (gradedSize_nonneg b z)
              exact mul_le_mul hkb hrest (abs_nonneg _) (gradedSize_nonneg b z)
        _ = gradedSize b z ^ 2 := by ring

private theorem abs_force_pow_le {x : ℝ} {f : ℕ} (hf : f ≤ 1) :
    |x ^ f| ≤ 1 + |x| := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl
  · simp
  · simp

private theorem vanishesBelow_cons {M : ℕ} {t : Term} {p : Expansion}
    (h : vanishesBelow M (t :: p)) : M ≤ t.powers.jets.sum ∧ vanishesBelow M p := by
  unfold vanishesBelow at h ⊢
  rw [List.filter_cons] at h
  by_cases hlt : t.powers.jets.sum < M
  · simp [hlt] at h
  · refine ⟨by omega, ?_⟩
    simpa [hlt] using h

theorem abs_evalZ_le_of_vanishesBelow_one (b : ℝ → ℝ) (T z : ℝ) {p : Expansion}
    (hv : vanishesBelow 1 p) (hr : hasJetRange 4 p) (hg : gradedSize b z ≤ 1) :
    |evalZ b T p z| ≤ coeffMass p * ((1 + |T / b z|) * gradedSize b z) := by
  induction p with
  | nil => simp [evalZ, evaluate, coeffMass]
  | cons t p ih =>
    have hvp := vanishesBelow_cons hv
    have htp := hr t (by simp)
    have hrp : hasJetRange 4 p := fun u hu => hr u (by simp [hu])
    have ih' := ih hvp.2 hrp
    have hJet : |(t.powers.jets.map (fun j => jet b j z)).prod| ≤ gradedSize b z :=
      abs_prod_jets_le_of_sum_ge_one hvp.1 htp.2 hg
    have hPow : |(0 : ℝ) ^ t.powers.radial| ≤ 1 := by
      cases t.powers.radial <;> simp
    have hForce : |(T / b z) ^ t.powers.force| ≤ 1 + |T / b z| := abs_force_pow_le htp.1
    have hTerm : |t.eval 0 (T / b z) (fun j => jet b j z)| ≤
        |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z) := by
      simp only [Term.eval, Powers.eval, abs_mul]
      calc
        |(t.coeff : ℝ)| * (|(0 : ℝ) ^ t.powers.radial| * |(T / b z) ^ t.powers.force| *
            |(t.powers.jets.map (fun j => jet b j z)).prod|)
            ≤ |(t.coeff : ℝ)| * (1 * (1 + |T / b z|) * gradedSize b z) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine mul_le_mul ?_ hJet (abs_nonneg _) (by positivity)
              exact mul_le_mul hPow hForce (abs_nonneg _) zero_le_one
        _ = |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z) := by ring
    change |t.eval 0 (T / b z) (fun j => jet b j z) + evalZ b T p z| ≤ _
    calc
      |t.eval 0 (T / b z) (fun j => jet b j z) + evalZ b T p z|
          ≤ |t.eval 0 (T / b z) (fun j => jet b j z)| + |evalZ b T p z| := abs_add_le _ _
      _ ≤ |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z) +
            coeffMass p * ((1 + |T / b z|) * gradedSize b z) := add_le_add hTerm ih'
      _ = coeffMass (t :: p) * ((1 + |T / b z|) * gradedSize b z) := by
            simp [coeffMass]; ring

theorem abs_evalZ_le_of_vanishesBelow_three (b : ℝ → ℝ) (T z : ℝ) {p : Expansion}
    (hv : vanishesBelow 3 p) (hr : hasJetRange 4 p) (hg : gradedSize b z ≤ 1) :
    |evalZ b T p z| ≤ coeffMass p * ((1 + |T / b z|) * gradedSize b z ^ 2) := by
  induction p with
  | nil => simp [evalZ, evaluate, coeffMass]
  | cons t p ih =>
    have hvp := vanishesBelow_cons hv
    have htp := hr t (by simp)
    have hrp : hasJetRange 4 p := fun u hu => hr u (by simp [hu])
    have ih' := ih hvp.2 hrp
    have hJet : |(t.powers.jets.map (fun j => jet b j z)).prod| ≤ gradedSize b z ^ 2 :=
      abs_prod_jets_le_of_sum_ge_three hvp.1 htp.2 hg
    have hPow : |(0 : ℝ) ^ t.powers.radial| ≤ 1 := by
      cases t.powers.radial <;> simp
    have hForce : |(T / b z) ^ t.powers.force| ≤ 1 + |T / b z| := abs_force_pow_le htp.1
    have hTerm : |t.eval 0 (T / b z) (fun j => jet b j z)| ≤
        |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z ^ 2) := by
      simp only [Term.eval, Powers.eval, abs_mul]
      calc
        |(t.coeff : ℝ)| * (|(0 : ℝ) ^ t.powers.radial| * |(T / b z) ^ t.powers.force| *
            |(t.powers.jets.map (fun j => jet b j z)).prod|)
            ≤ |(t.coeff : ℝ)| * (1 * (1 + |T / b z|) * gradedSize b z ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine mul_le_mul ?_ hJet (abs_nonneg _) (by positivity)
              exact mul_le_mul hPow hForce (abs_nonneg _) zero_le_one
        _ = |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z ^ 2) := by ring
    change |t.eval 0 (T / b z) (fun j => jet b j z) + evalZ b T p z| ≤ _
    calc
      |t.eval 0 (T / b z) (fun j => jet b j z) + evalZ b T p z|
          ≤ |t.eval 0 (T / b z) (fun j => jet b j z)| + |evalZ b T p z| := abs_add_le _ _
      _ ≤ |(t.coeff : ℝ)| * ((1 + |T / b z|) * gradedSize b z ^ 2) +
            coeffMass p * ((1 + |T / b z|) * gradedSize b z ^ 2) := add_le_add hTerm ih'
      _ = coeffMass (t :: p) * ((1 + |T / b z|) * gradedSize b z ^ 2) := by
            simp [coeffMass]; ring

theorem abs_iota_le_one (a₁ : ℝ) : |iota a₁| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + a₁ ^ 2) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg a₁] : (1 : ℝ) ≤ 1 + a₁ ^ 2)
  rw [iota, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ hs

theorem abs_iotaTail_le {a₁ : ℝ} (ha : |a₁| ≤ 1) :
    |iotaTail a₁| ≤ a₁ ^ 6 := by
  set u := a₁ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg a₁
  have hu1 : u ≤ 1 := by
    have := mul_self_le_mul_self (abs_nonneg a₁) ha
    simpa [u, sq, abs_mul_abs_self] using this
  set s := Real.sqrt (1 + u)
  have hs1 : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + u)
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  set Q := 1 - u / 2 + 3 * u ^ 2 / 8
  have hQ : 1 / 2 ≤ Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg u]
  have hpoly : 1 - s ^ 2 * Q ^ 2 = u ^ 3 * (-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64) := by
    rw [hs_sq]
    dsimp only [Q]
    ring
  have hnum : |1 - s ^ 2 * Q ^ 2| ≤ u ^ 3 := by
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    have hmid : |-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u]
    calc
      u ^ 3 * |-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64| ≤ u ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hmid (pow_nonneg hu0 3)
      _ = u ^ 3 := mul_one _
  have hden : 1 ≤ s * (1 + s * Q) := by
    have hsq0 : 0 ≤ s * Q := by positivity
    nlinarith
  have heq : iotaTail a₁ = (1 - s ^ 2 * Q ^ 2) / (s * (1 + s * Q)) := by
    rw [iotaTail, iota]
    have hsne : s ≠ 0 := by linarith
    have hpos1 : 0 < 1 + s * Q := by positivity
    have hs_eq : √(1 + a₁ ^ 2) = s := rfl
    have hQ_eq : 1 - a₁ ^ 2 / 2 + 3 * a₁ ^ 4 / 8 = Q := by
      dsimp only [Q, u]
      ring
    have h1 : 1 - s ^ 2 * Q ^ 2 = (1 - s * Q) * (1 + s * Q) := by ring
    rw [hs_eq, hQ_eq]
    rw [h1]
    field_simp [hsne, hpos1.ne']
  rw [heq, abs_div, abs_of_pos (by linarith : 0 < s * (1 + s * Q))]
  calc
    |1 - s ^ 2 * Q ^ 2| / (s * (1 + s * Q))
        ≤ u ^ 3 / (s * (1 + s * Q)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ u ^ 3 / 1 := div_le_div_of_nonneg_left (pow_nonneg hu0 3) zero_lt_one hden
    _ = a₁ ^ 6 := by simp only [u]; ring

theorem abs_iotaCubedTail_le {a₁ : ℝ} (ha : |a₁| ≤ 1) :
    |iotaCubedTail a₁| ≤ 10 * a₁ ^ 6 := by
  set u := a₁ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg a₁
  have hu1 : u ≤ 1 := by
    have := mul_self_le_mul_self (abs_nonneg a₁) ha
    simpa [u, sq, abs_mul_abs_self] using this
  set s := Real.sqrt (1 + u)
  have hs1 : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + u)
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  set R := 1 - 3 * u / 2 + 15 * u ^ 2 / 8
  have hR : 7 / 10 ≤ R := by
    have : 0 ≤ (u - 2 / 5) ^ 2 := sq_nonneg _
    dsimp only [R]
    linarith
  have hpoly : 1 - s ^ 6 * R ^ 2 = u ^ 3 * (-35 / 8 - 105 * u / 64 + 21 * u ^ 2 / 64 -
      315 * u ^ 3 / 64 - 225 * u ^ 4 / 64) := by
    have hs6 : s ^ 6 = (s ^ 2) ^ 3 := by ring
    rw [hs6, hs_sq]
    dsimp only [R]
    ring
  have hnum : |1 - s ^ 6 * R ^ 2| ≤ 15 * u ^ 3 := by
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    have hmid : |-35 / 8 - 105 * u / 64 + 21 * u ^ 2 / 64 - 315 * u ^ 3 / 64 - 225 * u ^ 4 / 64| ≤
        15 := by
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨pow_nonneg hu0 2, by nlinarith⟩
      have hu3 : 0 ≤ u ^ 3 ∧ u ^ 3 ≤ 1 := ⟨pow_nonneg hu0 3, by nlinarith⟩
      have hu4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 := ⟨pow_nonneg hu0 4, by nlinarith⟩
      rw [abs_le]
      constructor <;> linarith
    calc
      u ^ 3 * _ ≤ u ^ 3 * 15 := mul_le_mul_of_nonneg_left hmid (pow_nonneg hu0 3)
      _ = 15 * u ^ 3 := by ring
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have hden : 3 / 2 ≤ s ^ 3 * (1 + s ^ 3 * R) := by
    have hs3R : 7 / 10 ≤ s ^ 3 * R := by
      simpa using mul_le_mul hs3 hR (by norm_num) (by positivity)
    nlinarith
  have heq : iotaCubedTail a₁ = (1 - s ^ 6 * R ^ 2) / (s ^ 3 * (1 + s ^ 3 * R)) := by
    rw [iotaCubedTail, iota]
    have hsne : s ≠ 0 := by linarith
    have hs3R_nn : 0 ≤ s ^ 3 * R := by
      have : 0 ≤ R := by linarith
      positivity
    have hpos1 : 0 < 1 + s ^ 3 * R := by linarith
    have hs_eq : √(1 + a₁ ^ 2) = s := rfl
    have hR_eq : 1 - 3 * a₁ ^ 2 / 2 + 15 * a₁ ^ 4 / 8 = R := by
      dsimp only [R, u]
      ring
    have h1 : 1 - s ^ 6 * R ^ 2 = (1 - s ^ 3 * R) * (1 + s ^ 3 * R) := by ring
    rw [hs_eq, hR_eq]
    rw [h1]
    field_simp [hsne, hpos1.ne']
  rw [heq, abs_div, abs_of_pos (by linarith : 0 < s ^ 3 * (1 + s ^ 3 * R))]
  calc
    |1 - s ^ 6 * R ^ 2| / (s ^ 3 * (1 + s ^ 3 * R))
        ≤ (15 * u ^ 3) / (s ^ 3 * (1 + s ^ 3 * R)) :=
          div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ (15 * u ^ 3) / (3 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 10 * a₁ ^ 6 := by simp only [u]; ring

theorem abs_iotaTailD_le {a₁ a₂ : ℝ} (ha : |a₁| ≤ 1) :
    |iotaTailD a₁ a₂| ≤ 12 * |a₁| * |a₂| * a₁ ^ 4 := by
  have h1 : 1 - 3 * a₁ ^ 2 / 2 - iota a₁ ^ 3 = -15 * a₁ ^ 4 / 8 - iotaCubedTail a₁ := by
    rw [iotaCubedTail]
    ring
  have h2 : |-15 * a₁ ^ 4 / 8 - iotaCubedTail a₁| ≤ 12 * a₁ ^ 4 := by
    have hu1 : a₁ ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self (abs_nonneg a₁) ha
      simpa [sq, abs_mul_abs_self] using this
    have hc := abs_iotaCubedTail_le ha
    have ha6 : a₁ ^ 6 ≤ a₁ ^ 4 := by nlinarith [pow_nonneg (sq_nonneg a₁) 2]
    have hneg : |-15 * a₁ ^ 4 / 8| = 15 / 8 * a₁ ^ 4 := by
      rw [show -15 * a₁ ^ 4 / 8 = -(15 / 8 * a₁ ^ 4) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 15 / 8 * a₁ ^ 4)]
    have ha4 : 0 ≤ a₁ ^ 4 := by positivity
    calc
      |-15 * a₁ ^ 4 / 8 - iotaCubedTail a₁|
          ≤ |-15 * a₁ ^ 4 / 8| + |iotaCubedTail a₁| := abs_sub _ _
      _ ≤ 15 / 8 * a₁ ^ 4 + 10 * a₁ ^ 6 := add_le_add hneg.le hc
      _ ≤ 12 * a₁ ^ 4 := by linarith [ha4]
  rw [iotaTailD, h1, abs_mul, abs_mul]
  calc
    |a₁| * |a₂| * |-15 * a₁ ^ 4 / 8 - iotaCubedTail a₁|
        ≤ |a₁| * |a₂| * (12 * a₁ ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 12 * |a₁| * |a₂| * a₁ ^ 4 := by ring

/-! ### Window gradient comparison bound (`AppB.WindowEnergy.comparisonGradient_le_of_scaled`) -/

/-- Matrix representation of the Jacobian of `compVelocity b T`. -/
def compWindowMatrix (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : FrameMatrix :=
  fun j i => ((compVelocityDeriv b T x) (EuclideanSpace.single j 1)).ofLp i

theorem isOpen_windowDomain {b : ℝ → ℝ} (hb : Continuous b) (M : ℝ) :
    IsOpen (windowDomain b M) := by
  unfold windowDomain
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous)
      continuous_const
  · exact isOpen_lt
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.pow 2))
      ((hb.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).pow 2)

theorem windowGradient_compVelocity_eq {b : ℝ → ℝ} (T M : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) {x : Cartesian} (hx : x ∈ windowDomain b M) :
    windowGradient b (compVelocity b T) M x = compWindowMatrix b T x := by
  ext j i
  unfold windowGradient compWindowMatrix
  have hOpen := isOpen_windowDomain hb.continuous M
  rw [fderivWithin_eq_fderiv (hOpen.uniqueDiffWithinAt hx)
      ((hasFDerivAt_compVelocity T hb hpos x).differentiableAt),
    fderiv_compVelocity T hb hpos x]

theorem compWindowMatrix_sub_stretchMatrix {b : ℝ → ℝ} (T : ℝ) (x : Cartesian) :
    let z := x 2
    let bz := b z
    let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
    let dl0 := evalZ b T (subE compL0 baseL0) z / bz
    let dl2 := evalZ b T compL2 z / bz
    let da0 := evalZ b T (axial (-1) compL0) z / bz
    let da2 := evalZ b T (axial (-3) compL2) z / bz
    let dc0 := evalZ b T (subE compS0 baseB) z / bz
    let dc2 := evalZ b T compS2 z / bz
    let c2 := evalZ b T compV2 z / bz
    let A := compWindowMatrix b T x
    let S := stretchMatrix (axialStrain b T z)
    (A 0 0 - S 0 0 = dl0 + dl2 * ((3 * x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) ∧
    (A 1 1 - S 1 1 = dl0 + dl2 * ((x 0 ^ 2 + 3 * x 1 ^ 2) / bz ^ 2)) ∧
    (A 2 2 - S 2 2 = dc0 + dc2 * s) ∧
    (A 0 1 - S 0 1 = 2 * dl2 * (x 0 * x 1 / bz ^ 2)) ∧
    (A 1 0 - S 1 0 = 2 * dl2 * (x 0 * x 1 / bz ^ 2)) ∧
    (A 0 2 - S 0 2 = 2 * c2 * (x 0 / bz)) ∧
    (A 1 2 - S 1 2 = 2 * c2 * (x 1 / bz)) ∧
    (A 2 0 - S 2 0 = (x 0 / bz) * (da0 + da2 * s)) ∧
    (A 2 1 - S 2 1 = (x 1 / bz) * (da0 + da2 * s)) := by
  intro z bz s dl0 dl2 da0 da2 dc0 dc2 c2 A S
  have hBaseL0 : evalZ b T baseL0 z = (-1 / 6) * (T / bz) + (1 / 6) := by
    simp [baseL0, evalZ, evaluate, Term.eval, Powers.eval]
    ring
  have hBaseB : evalZ b T baseB z = (1 / 3) * (T / bz) - (1 / 3) := by
    simp [baseB, evalZ, evaluate, Term.eval, Powers.eval]
    ring
  have hL0eq : evalZ b T compL0 z = evalZ b T baseL0 z + evalZ b T (subE compL0 baseL0) z := by
    rw [evalZ_subE]
    ring
  have hS0eq : evalZ b T compS0 z = evalZ b T baseB z + evalZ b T (subE compS0 baseB) z := by
    rw [evalZ_subE]
    ring
  have hSingle : ∀ j k : Fin 3,
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : Cartesian →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ)) = if j = k then 1 else 0 := by
    intro j k
    change (EuclideanSpace.single j (1 : ℝ) : Cartesian).ofLp k = _
    simp [PiLp.single_apply, eq_comm]
  have hEval : ∀ (j i : Fin 3), A j i =
      match j with
      | 0 => ![evalZ b T compL0 z / bz + evalZ b T compL2 z / bz ^ 3 * (3 * x 0 ^ 2 + x 1 ^ 2),
               2 * (evalZ b T compL2 z / bz ^ 3) * x 0 * x 1,
               2 * (evalZ b T compV2 z / bz ^ 2) * x 0] i
      | 1 => ![2 * (evalZ b T compL2 z / bz ^ 3) * x 0 * x 1,
               evalZ b T compL0 z / bz + evalZ b T compL2 z / bz ^ 3 * (x 0 ^ 2 + 3 * x 1 ^ 2),
               2 * (evalZ b T compV2 z / bz ^ 2) * x 1] i
      | 2 => ![x 0 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 + evalZ b T (axial (-3) compL2) z / bz ^ 4 * (x 0 ^ 2 + x 1 ^ 2)),
               x 1 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 + evalZ b T (axial (-3) compL2) z / bz ^ 4 * (x 0 ^ 2 + x 1 ^ 2)),
               evalZ b T compS0 z / bz + evalZ b T compS2 z / bz ^ 3 * (x 0 ^ 2 + x 1 ^ 2)] i := by
    intro j i
    dsimp only [A, compWindowMatrix, compVelocityDeriv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSingle]
    fin_cases j <;> fin_cases i <;>
      dsimp [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hS : ∀ (j i : Fin 3), S j i =
      if i = j then if i = 2 then AppB.WindowEnergy.axialStrain b T z
        else -(AppB.WindowEnergy.axialStrain b T z / 2) else 0 :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hEval, hS, AppB.WindowEnergy.axialStrain]
    try rw [hL0eq, hBaseL0]
    try rw [hS0eq, hBaseB]
    dsimp only [z, bz, s, dl0, dl2, da0, da2, dc0, dc2, c2]
    simp
    try rw [Matrix.tail_cons, Matrix.head_cons]
    by_cases hbz0 : b (x 2) = 0
    · rw [hbz0]; norm_num
    · field_simp [hbz0]; all_goals ring

def compGradientConst : ℝ :=
  let m0 := coeffMass (subE compL0 baseL0)
  let m2 := coeffMass compL2
  let ms0 := coeffMass (subE compS0 baseB)
  let ms2 := coeffMass compS2
  let mv2 := coeffMass compV2
  let ma0 := coeffMass (axial (-1) compL0)
  let ma2 := coeffMass (axial (-3) compL2)
  (m0 + 4 * m2) ^ 2 * 2 + (ms0 + ms2) ^ 2 + 2 * (2 * m2) ^ 2 + 2 * (2 * mv2) ^ 2 + 2 * (ma0 + ma2) ^ 2

theorem compGradient_window_le {b : ℝ → ℝ} (T M : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z)
    (hBand : ∀ z : ℝ, |z| < M → b z ∈ Icc (1 / 2 : ℝ) 2)
    (hGrad : ∀ z : ℝ, gradedSize b z ≤ 1) :
    ∀ x ∈ windowDomain b M,
      matrixEnergy (windowGradient b (compVelocity b T) M x -
          stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2))) ≤
        4 * compGradientConst * localSize b T M ^ 2 := by
  intro x hx
  rw [windowGradient_compVelocity_eq T M hb hpos hx]
  refine comparisonGradient_le_of_scaled (A := compWindowMatrix b T) ?_ hBand hGrad ?_ x hx
  · unfold compGradientConst
    positivity
  · intro x hx
    have hbz_pos : 0 < b (x 2) := hpos (x 2)
    have hbne : b (x 2) ≠ 0 := hbz_pos.ne'
    have hrad : x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2 := hx.2
    have hx0b : |x 0 / b (x 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hbz_pos, div_le_one hbz_pos]
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 1)]) hbz_pos.le)
    have hx1b : |x 1 / b (x 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hbz_pos, div_le_one hbz_pos]
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 0)]) hbz_pos.le)
    have hs : |(x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact hrad.le
    have hxy : |x 0 * x 1 / b (x 2) ^ 2| ≤ 1 := by
      rw [show x 0 * x 1 / b (x 2) ^ 2 = (x 0 / b (x 2)) * (x 1 / b (x 2)) by ring, abs_mul]
      exact mul_le_one₀ hx0b (abs_nonneg _) hx1b
    have h3x0 : |(3 * x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3x1 : |(x 0 ^ 2 + 3 * x 1 ^ 2) / b (x 2) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    set F := (1 + |T / b (x 2)|) * gradedSize b (x 2)
    have hF : 0 ≤ F := mul_nonneg (by positivity) (gradedSize_nonneg b (x 2))
    have hg := hGrad (x 2)
    have hdl0 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) baseL0_sub_vanishes baseL0_sub_jetRange hg
    have hdl2 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compL2_vanishes compL2_jetRange4 hg
    have hdc0 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compS0_sub_vanishes compS0_sub_jetRange hg
    have hdc2 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compS2_vanishes compS2_jetRange4 hg
    have hdv2 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compV2_vanishes compV2_jetRange4 hg
    have hda0 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compL0_ax_vanishes compL0_ax_jetRange4 hg
    have hda2 := abs_evalZ_le_of_vanishesBelow_one b T (x 2) compL2_ax_vanishes compL2_ax_jetRange4 hg
    rcases compWindowMatrix_sub_stretchMatrix (b := b) T x with
      ⟨e00, e11, e22, e01, e10, e02, e12, e20, e21⟩
    have hm0 := coeffMass_nonneg (subE compL0 baseL0)
    have hm2 := coeffMass_nonneg compL2
    have hms0 := coeffMass_nonneg (subE compS0 baseB)
    have hms2 := coeffMass_nonneg compS2
    have hmv2 := coeffMass_nonneg compV2
    have hma0 := coeffMass_nonneg (axial (-1) compL0)
    have hma2 := coeffMass_nonneg (axial (-3) compL2)
    have h_entry : ∀ {v c : ℝ}, |b (x 2) * v| ≤ c * F → 0 ≤ c →
        b (x 2) ^ 2 * v ^ 2 ≤ c ^ 2 * F ^ 2 := by
      intro v c hvc hc
      rw [← mul_pow]
      have hsq : |b (x 2) * v| ^ 2 ≤ (c * F) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hvc
      rw [mul_pow, sq_abs] at hsq
      exact hsq
    have h_lin : ∀ {p₁ p₂ : ℝ} {f₁ f₂ m₁ m₂ k : ℝ},
        0 ≤ m₁ → 0 ≤ m₂ → 0 ≤ k →
        |p₁| ≤ m₁ * F → |p₂| ≤ m₂ * F → |f₁| ≤ 1 → |f₂| ≤ k →
        |p₁ * f₁ + p₂ * f₂| ≤ (m₁ + k * m₂) * F := by
      intro p₁ p₂ f₁ f₂ m₁ m₂ k hm₁ hm₂ hk hp₁ hp₂ hf₁ hf₂
      calc
        |p₁ * f₁ + p₂ * f₂| ≤ |p₁| * |f₁| + |p₂| * |f₂| := by
          simpa [abs_mul] using abs_add_le (p₁ * f₁) (p₂ * f₂)
        _ ≤ (m₁ * F) * 1 + (m₂ * F) * k :=
          add_le_add (mul_le_mul hp₁ hf₁ (abs_nonneg _) (by positivity))
            (mul_le_mul hp₂ hf₂ (abs_nonneg _) (by positivity))
        _ = (m₁ + k * m₂) * F := by ring
    have h0F : |(0 : ℝ)| ≤ 0 * F := by simp
    have h11 : |(1 : ℝ)| ≤ 1 := by norm_num
    have b00 : b (x 2) ^ 2 * (compWindowMatrix b T x 0 0 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 0 0) ^ 2 ≤
        (coeffMass (subE compL0 baseL0) + 4 * coeffMass compL2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e00, show b (x 2) * (evalZ b T (subE compL0 baseL0) (x 2) / b (x 2) +
          evalZ b T compL2 (x 2) / b (x 2) * ((3 * x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) =
          evalZ b T (subE compL0 baseL0) (x 2) * 1 +
            evalZ b T compL2 (x 2) * ((3 * x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2) by
          field_simp [hbne]]
      exact h_lin hm0 hm2 (by positivity) hdl0 hdl2 h11 h3x0
    have b11 : b (x 2) ^ 2 * (compWindowMatrix b T x 1 1 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 1 1) ^ 2 ≤
        (coeffMass (subE compL0 baseL0) + 4 * coeffMass compL2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e11, show b (x 2) * (evalZ b T (subE compL0 baseL0) (x 2) / b (x 2) +
          evalZ b T compL2 (x 2) / b (x 2) * ((x 0 ^ 2 + 3 * x 1 ^ 2) / b (x 2) ^ 2)) =
          evalZ b T (subE compL0 baseL0) (x 2) * 1 +
            evalZ b T compL2 (x 2) * ((x 0 ^ 2 + 3 * x 1 ^ 2) / b (x 2) ^ 2) by
          field_simp [hbne]]
      exact h_lin hm0 hm2 (by positivity) hdl0 hdl2 h11 h3x1
    have b22 : b (x 2) ^ 2 * (compWindowMatrix b T x 2 2 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 2 2) ^ 2 ≤
        (coeffMass (subE compS0 baseB) + coeffMass compS2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e22, show b (x 2) * (evalZ b T (subE compS0 baseB) (x 2) / b (x 2) +
          evalZ b T compS2 (x 2) / b (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) =
          evalZ b T (subE compS0 baseB) (x 2) * 1 +
            evalZ b T compS2 (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2) by
          field_simp [hbne]]
      simpa using h_lin hms0 hms2 zero_le_one hdc0 hdc2 h11 hs
    have b01 : b (x 2) ^ 2 * (compWindowMatrix b T x 0 1 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 0 1) ^ 2 ≤
        (2 * coeffMass compL2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e01, show b (x 2) * (2 * (evalZ b T compL2 (x 2) / b (x 2)) * (x 0 * x 1 / b (x 2) ^ 2)) =
          0 * 1 + (2 * evalZ b T compL2 (x 2)) * (x 0 * x 1 / b (x 2) ^ 2) by
          field_simp [hbne]; ring]
      have h2dl2 : |2 * evalZ b T compL2 (x 2)| ≤ (2 * coeffMass compL2) * F := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hdl2 (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using h_lin le_rfl (by positivity) zero_le_one h0F h2dl2 h11 hxy
    have b10 : b (x 2) ^ 2 * (compWindowMatrix b T x 1 0 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 1 0) ^ 2 ≤
        (2 * coeffMass compL2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e10, show b (x 2) * (2 * (evalZ b T compL2 (x 2) / b (x 2)) * (x 0 * x 1 / b (x 2) ^ 2)) =
          0 * 1 + (2 * evalZ b T compL2 (x 2)) * (x 0 * x 1 / b (x 2) ^ 2) by
          field_simp [hbne]; ring]
      have h2dl2 : |2 * evalZ b T compL2 (x 2)| ≤ (2 * coeffMass compL2) * F := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hdl2 (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using h_lin le_rfl (by positivity) zero_le_one h0F h2dl2 h11 hxy
    have b02 : b (x 2) ^ 2 * (compWindowMatrix b T x 0 2 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 0 2) ^ 2 ≤
        (2 * coeffMass compV2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e02, show b (x 2) * (2 * (evalZ b T compV2 (x 2) / b (x 2)) * (x 0 / b (x 2))) =
          0 * 1 + (2 * evalZ b T compV2 (x 2)) * (x 0 / b (x 2)) by
          field_simp [hbne]; ring]
      have h2dv2 : |2 * evalZ b T compV2 (x 2)| ≤ (2 * coeffMass compV2) * F := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hdv2 (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using h_lin le_rfl (by positivity) zero_le_one h0F h2dv2 h11 hx0b
    have b12 : b (x 2) ^ 2 * (compWindowMatrix b T x 1 2 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 1 2) ^ 2 ≤
        (2 * coeffMass compV2) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e12, show b (x 2) * (2 * (evalZ b T compV2 (x 2) / b (x 2)) * (x 1 / b (x 2))) =
          0 * 1 + (2 * evalZ b T compV2 (x 2)) * (x 1 / b (x 2)) by
          field_simp [hbne]; ring]
      have h2dv2 : |2 * evalZ b T compV2 (x 2)| ≤ (2 * coeffMass compV2) * F := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hdv2 (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using h_lin le_rfl (by positivity) zero_le_one h0F h2dv2 h11 hx1b
    have b20 : b (x 2) ^ 2 * (compWindowMatrix b T x 2 0 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 2 0) ^ 2 ≤
        (coeffMass (axial (-1) compL0) + coeffMass (axial (-3) compL2)) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e20, show b (x 2) * ((x 0 / b (x 2)) * (evalZ b T (axial (-1) compL0) (x 2) / b (x 2) +
          evalZ b T (axial (-3) compL2) (x 2) / b (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2))) =
          (evalZ b T (axial (-1) compL0) (x 2) * 1 +
            evalZ b T (axial (-3) compL2) (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) * (x 0 / b (x 2)) by
          field_simp [hbne]]
      calc
        |_ * (x 0 / b (x 2))| = |_| * |x 0 / b (x 2)| := abs_mul _ _
        _ ≤ ((coeffMass (axial (-1) compL0) + coeffMass (axial (-3) compL2)) * F) * 1 :=
          mul_le_mul (by simpa using h_lin hma0 hma2 zero_le_one hda0 hda2 h11 hs)
            hx0b (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have b21 : b (x 2) ^ 2 * (compWindowMatrix b T x 2 1 - stretchMatrix (AppB.WindowEnergy.axialStrain b T (x 2)) 2 1) ^ 2 ≤
        (coeffMass (axial (-1) compL0) + coeffMass (axial (-3) compL2)) ^ 2 * F ^ 2 := by
      refine h_entry ?_ (by positivity)
      rw [e21, show b (x 2) * ((x 1 / b (x 2)) * (evalZ b T (axial (-1) compL0) (x 2) / b (x 2) +
          evalZ b T (axial (-3) compL2) (x 2) / b (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2))) =
          (evalZ b T (axial (-1) compL0) (x 2) * 1 +
            evalZ b T (axial (-3) compL2) (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) * (x 1 / b (x 2)) by
          field_simp [hbne]]
      calc
        |_ * (x 1 / b (x 2))| = |_| * |x 1 / b (x 2)| := abs_mul _ _
        _ ≤ ((coeffMass (axial (-1) compL0) + coeffMass (axial (-3) compL2)) * F) * 1 :=
          mul_le_mul (by simpa using h_lin hma0 hma2 zero_le_one hda0 hda2 h11 hs)
            hx1b (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    simp only [matrixEnergy, Fin.sum_univ_three, Pi.sub_apply, mul_add]
    unfold compGradientConst
    linarith

/-! ### Exact momentum and wall-traction residuals -/

/-- Comparison momentum residual `Δu_a - ∇p_a`. -/
def compMomentumResidual (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  Laplacian.laplacian (compVelocity b T) x - gradient (compPressure b T) x

private theorem hasDerivAt_translate_fderiv_eval {f : Cartesian → Cartesian}
    (hf : ContDiff ℝ 2 f) (w : Cartesian) (x : Cartesian) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • w) w)
      ((iteratedFDeriv ℝ 2 f x) ![w, w]) 0 := by
  have hDiff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hEval : HasFDerivAt (fun y => (fderiv ℝ f y) w)
      ((ContinuousLinearMap.apply ℝ Cartesian w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ Cartesian w).hasFDerivAt.comp x hDiff_fderiv.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    exact h1.congr_deriv (one_smul ℝ w)
  have hEval0 : HasFDerivAt (fun y => (fderiv ℝ f y) w)
      ((ContinuousLinearMap.apply ℝ Cartesian w).comp (fderiv ℝ (fderiv ℝ f) x)) (x + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hEval
  have hComp := hEval0.comp_hasDerivAt 0 hLine
  refine hComp.congr_deriv ?_
  change (fderiv ℝ (fderiv ℝ f) x w) w = (iteratedFDeriv ℝ 2 f x) ![w, w]
  exact (iteratedFDeriv_two_apply f x ![w, w]).symm

private theorem deriv_compPressure_coord {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) (x : Cartesian) :
    let z := x 2
    let bz := b z
    let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
    let p2 := evalZ b T compP2 z / bz ^ 3
    let pz := evalZ b T (axial (-1) compP0) z / bz ^ 2 +
      2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z)) / bz ^ 2 +
      (evalZ b T (axial (-3) compP2) z / bz ^ 2) * s
    (gradient (compPressure b T) x 0 = 2 * p2 * x 0) ∧
    (gradient (compPressure b T) x 1 = 2 * p2 * x 1) ∧
    (gradient (compPressure b T) x 2 = pz) := by
  intro z bz s p2 pz
  have hP := contDiff_compPressure T hb hpos
  have hDiffP : DifferentiableAt ℝ (compPressure b T) x :=
    (hP.differentiable (by norm_num)) x
  have hGrad : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => compPressure b T (x + t • (EuclideanSpace.single i 1 : Cartesian)))
        (gradient (compPressure b T) x i) 0 := by
    intro i
    have hLine : HasDerivAt (fun t : ℝ => x + t • (EuclideanSpace.single i 1 : Cartesian))
        (EuclideanSpace.single i (1 : ℝ) : Cartesian) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ) : Cartesian)).const_add x
      exact h1.congr_deriv (one_smul ℝ _)
    have hDiffP0 : HasFDerivAt (compPressure b T) (fderiv ℝ (compPressure b T) x)
        (x + (0 : ℝ) • (EuclideanSpace.single i 1 : Cartesian)) := by
      simpa only [zero_smul, add_zero] using hDiffP.hasFDerivAt
    have hC := hDiffP0.comp_hasDerivAt 0 hLine
    refine hC.congr_deriv ?_
    change fderiv ℝ (compPressure b T) x (EuclideanSpace.single i 1) =
      ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (compPressure b T) x)).ofLp i
    calc
      (fderiv ℝ (compPressure b T) x) (EuclideanSpace.single i 1)
          = inner ℝ ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (compPressure b T) x))
              (EuclideanSpace.single i 1) :=
            (InnerProductSpace.toDual_symm_apply).symm
      _ = ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (compPressure b T) x)).ofLp i := by
            rw [EuclideanSpace.inner_single_right]
            simp
  have hPres_eq : ∀ y : Cartesian,
      compPressure b T y =
        (evalZ b T compP0 (y 2) / b (y 2) + 2 * iotaTail (deriv b (y 2)) / b (y 2)) +
          (evalZ b T compP2 (y 2) / b (y 2) ^ 3) * (y 0 ^ 2 + y 1 ^ 2) := by
    intro y
    dsimp only [compPressure]
    rw [← compPressure_coeff0_eq b T (y 2), evalZ_congr_diff compP2_eq b T (y 2)]
    have hby : b (y 2) ≠ 0 := (hpos (y 2)).ne'
    field_simp [hby]
  have h0 : HasDerivAt (fun t : ℝ => compPressure b T (x + t • (EuclideanSpace.single 0 1 : Cartesian)))
      (2 * p2 * x 0) 0 := by
    have ht : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 :=
      (hasDerivAt_id 0).const_add (x 0)
    have hq := (hasDerivAt_const (0 : ℝ) (evalZ b T compP0 z / bz + 2 * iotaTail (deriv b z) / bz)).add
      ((hasDerivAt_const (0 : ℝ) p2).mul ((ht.pow 2).add (hasDerivAt_const (0 : ℝ) (x 1 ^ 2))))
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hPres_eq]
      simp [z, bz, p2]
    · simp [Nat.add_one_sub_one]
      ring
  have h1 : HasDerivAt (fun t : ℝ => compPressure b T (x + t • (EuclideanSpace.single 1 1 : Cartesian)))
      (2 * p2 * x 1) 0 := by
    have ht : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 :=
      (hasDerivAt_id 0).const_add (x 1)
    have hq := (hasDerivAt_const (0 : ℝ) (evalZ b T compP0 z / bz + 2 * iotaTail (deriv b z) / bz)).add
      ((hasDerivAt_const (0 : ℝ) p2).mul ((hasDerivAt_const (0 : ℝ) (x 0 ^ 2)).add (ht.pow 2)))
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hPres_eq]
      simp [z, bz, p2]
    · simp [Nat.add_one_sub_one]
      ring
  have h2 : HasDerivAt (fun t : ℝ => compPressure b T (x + t • (EuclideanSpace.single 2 1 : Cartesian)))
      pz 0 := by
    have ht : HasDerivAt (fun t : ℝ => z + t) 1 0 :=
      (hasDerivAt_id 0).const_add z
    have hp0' := (compP0_hasDeriv T hb hpos (z + 0)).comp 0 ht
    have htail' := ((hasDerivAt_iotaTail_div hb hpos (z + 0)).const_mul 2).comp 0 ht
    have hp2' := ((compP2_hasDeriv T hb hpos (z + 0)).mul_const (x 0 ^ 2 + x 1 ^ 2)).comp 0 ht
    refine (((hp0'.add htail').add hp2').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hPres_eq]
      simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one,
        ite_true, Pi.add_apply, z]
      ring
    · have hbz : b z ≠ 0 := (hpos z).ne'
      simp only [add_zero, mul_one, mul_div_assoc', pz, z, bz, s]
      field_simp [hbz]
  exact ⟨(hGrad 0).unique h0, (hGrad 1).unique h1, (hGrad 2).unique h2⟩

theorem laplacian_compVelocity_eq {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) (x : Cartesian) :
    let z := x 2
    let bz := b z
    let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
    let rad := (8 * evalZ b T compL2 z + evalZ b T (axial (-2) (axial (-1) compL0)) z +
      evalZ b T (axial (-4) (axial (-3) compL2)) z * s) / bz ^ 3
    let ax := (4 * evalZ b T compV2 z + evalZ b T (axial (-1) compS0) z +
      evalZ b T (axial (-3) compS2) z * s) / bz ^ 2
    Laplacian.laplacian (compVelocity b T) x = WithLp.toLp 2 ![x 0 * rad, x 1 * rad, ax] := by
  intro z bz s rad ax
  have hU := contDiff_compVelocity T hb hpos
  have hBasis := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (compVelocity b T)
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hbApply : ∀ i : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (EuclideanSpace.single i (1 : ℝ) : Cartesian) := by
    intro i
    ext j
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hCol : ∀ (i : Fin 3) (y : Cartesian),
      fderiv ℝ (compVelocity b T) y (EuclideanSpace.single i (1 : ℝ) : Cartesian) =
        match i with
        | 0 => WithLp.toLp 2 ![evalZ b T compL0 (y 2) / b (y 2) +
            evalZ b T compL2 (y 2) / b (y 2) ^ 3 * (3 * y 0 ^ 2 + y 1 ^ 2),
            2 * (evalZ b T compL2 (y 2) / b (y 2) ^ 3) * y 0 * y 1,
            2 * (evalZ b T compV2 (y 2) / b (y 2) ^ 2) * y 0]
        | 1 => WithLp.toLp 2 ![2 * (evalZ b T compL2 (y 2) / b (y 2) ^ 3) * y 0 * y 1,
            evalZ b T compL0 (y 2) / b (y 2) +
              evalZ b T compL2 (y 2) / b (y 2) ^ 3 * (y 0 ^ 2 + 3 * y 1 ^ 2),
            2 * (evalZ b T compV2 (y 2) / b (y 2) ^ 2) * y 1]
        | 2 => WithLp.toLp 2 ![y 0 * (evalZ b T (axial (-1) compL0) (y 2) / b (y 2) ^ 2 +
              evalZ b T (axial (-3) compL2) (y 2) / b (y 2) ^ 4 * (y 0 ^ 2 + y 1 ^ 2)),
            y 1 * (evalZ b T (axial (-1) compL0) (y 2) / b (y 2) ^ 2 +
              evalZ b T (axial (-3) compL2) (y 2) / b (y 2) ^ 4 * (y 0 ^ 2 + y 1 ^ 2)),
            evalZ b T compS0 (y 2) / b (y 2) +
              evalZ b T compS2 (y 2) / b (y 2) ^ 3 * (y 0 ^ 2 + y 1 ^ 2)] := by
    intro i y
    rw [fderiv_compVelocity T hb hpos y]
    dsimp only [compVelocityDeriv]
    have hSingle : ∀ j k : Fin 3,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : Cartesian →L[ℝ] ℝ)
          (EuclideanSpace.single j (1 : ℝ)) = if j = k then 1 else 0 := by
      intro j k
      change (EuclideanSpace.single j (1 : ℝ) : Cartesian).ofLp k = _
      simp [PiLp.single_apply, eq_comm]
    ext k
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSingle]
    fin_cases i <;> fin_cases k <;>
      dsimp [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hd0 : HasDerivAt (fun t : ℝ => fderiv ℝ (compVelocity b T)
        (x + t • (EuclideanSpace.single 0 1 : Cartesian)) (EuclideanSpace.single 0 1 : Cartesian))
      (WithLp.toLp 2 ![6 * (evalZ b T compL2 z / bz ^ 3) * x 0,
        2 * (evalZ b T compL2 z / bz ^ 3) * x 1,
        2 * (evalZ b T compV2 z / bz ^ 2)]) 0 := by
    have ht : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 :=
      (hasDerivAt_id 0).const_add (x 0)
    have hc0 := ((hasDerivAt_const (0 : ℝ) (evalZ b T compL0 z / bz)).add
      ((hasDerivAt_const (0 : ℝ) (evalZ b T compL2 z / bz ^ 3)).mul
        (((ht.pow 2).const_mul 3).add (hasDerivAt_const 0 (x 1 ^ 2))))).smul_const
      (WithLp.toLp 2 ![1, 0, 0] : Cartesian)
    have hc1 := (((hasDerivAt_const (0 : ℝ) (2 * (evalZ b T compL2 z / bz ^ 3))).mul ht).mul_const
      (x 1)).smul_const (WithLp.toLp 2 ![0, 1, 0] : Cartesian)
    have hc2 := ((hasDerivAt_const (0 : ℝ) (2 * (evalZ b T compV2 z / bz ^ 2))).mul ht).smul_const
      (WithLp.toLp 2 ![0, 0, 1] : Cartesian)
    refine (((hc0.add hc1).add hc2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hCol 0]
      ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [z, bz, smul_eq_mul]
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [Nat.add_one_sub_one]; try ring
  have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ (compVelocity b T)
        (x + t • (EuclideanSpace.single 1 1 : Cartesian)) (EuclideanSpace.single 1 1 : Cartesian))
      (WithLp.toLp 2 ![2 * (evalZ b T compL2 z / bz ^ 3) * x 0,
        6 * (evalZ b T compL2 z / bz ^ 3) * x 1,
        2 * (evalZ b T compV2 z / bz ^ 2)]) 0 := by
    have ht : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 :=
      (hasDerivAt_id 0).const_add (x 1)
    have hc0 := ((hasDerivAt_const (0 : ℝ) (2 * (evalZ b T compL2 z / bz ^ 3) * x 0)).mul ht).smul_const
      (WithLp.toLp 2 ![1, 0, 0] : Cartesian)
    have hc1 := ((hasDerivAt_const (0 : ℝ) (evalZ b T compL0 z / bz)).add
      ((hasDerivAt_const (0 : ℝ) (evalZ b T compL2 z / bz ^ 3)).mul
        ((hasDerivAt_const 0 (x 0 ^ 2)).add ((ht.pow 2).const_mul 3)))).smul_const
      (WithLp.toLp 2 ![0, 1, 0] : Cartesian)
    have hc2 := ((hasDerivAt_const (0 : ℝ) (2 * (evalZ b T compV2 z / bz ^ 2))).mul ht).smul_const
      (WithLp.toLp 2 ![0, 0, 1] : Cartesian)
    refine (((hc0.add hc1).add hc2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hCol 1]
      ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [z, bz, smul_eq_mul]
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [Nat.add_one_sub_one]; try ring
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ (compVelocity b T)
        (x + t • (EuclideanSpace.single 2 1 : Cartesian)) (EuclideanSpace.single 2 1 : Cartesian))
      (WithLp.toLp 2 ![x 0 * (evalZ b T (axial (-2) (axial (-1) compL0)) z / bz ^ 3 +
          evalZ b T (axial (-4) (axial (-3) compL2)) z / bz ^ 5 * (x 0 ^ 2 + x 1 ^ 2)),
        x 1 * (evalZ b T (axial (-2) (axial (-1) compL0)) z / bz ^ 3 +
          evalZ b T (axial (-4) (axial (-3) compL2)) z / bz ^ 5 * (x 0 ^ 2 + x 1 ^ 2)),
        evalZ b T (axial (-1) compS0) z / bz ^ 2 +
          evalZ b T (axial (-3) compS2) z / bz ^ 4 * (x 0 ^ 2 + x 1 ^ 2)]) 0 := by
    have ht : HasDerivAt (fun t : ℝ => z + t) 1 0 :=
      (hasDerivAt_id 0).const_add z
    have hla0 := ((compL0_ax_hasDeriv T hb hpos (z + 0)).comp 0 ht)
    have hla2 := (((compL2_ax_hasDeriv T hb hpos (z + 0)).mul_const (x 0 ^ 2 + x 1 ^ 2)).comp 0 ht)
    have hrad : HasDerivAt (fun t : ℝ => evalZ b T (axial (-1) compL0) (z + t) / b (z + t) ^ 2 +
          evalZ b T (axial (-3) compL2) (z + t) / b (z + t) ^ 4 * (x 0 ^ 2 + x 1 ^ 2))
        (evalZ b T (axial (-2) (axial (-1) compL0)) z / bz ^ 3 +
          evalZ b T (axial (-4) (axial (-3) compL2)) z / bz ^ 5 * (x 0 ^ 2 + x 1 ^ 2)) 0 := by
      refine (hla0.add hla2).congr_deriv ?_
      simp [z, bz]
    have hcs0 := ((compS0_hasDeriv T hb hpos (z + 0)).comp 0 ht)
    have hcs2 := (((compS2_hasDeriv T hb hpos (z + 0)).mul_const (x 0 ^ 2 + x 1 ^ 2)).comp 0 ht)
    have hc0 := ((hasDerivAt_const (0 : ℝ) (x 0)).mul hrad).smul_const (WithLp.toLp 2 ![1, 0, 0] : Cartesian)
    have hc1 := ((hasDerivAt_const (0 : ℝ) (x 1)).mul hrad).smul_const (WithLp.toLp 2 ![0, 1, 0] : Cartesian)
    have hc2 := (hcs0.add hcs2).smul_const (WithLp.toLp 2 ![0, 0, 1] : Cartesian)
    refine (((hc0.add hc1).add hc2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [hCol 2]
      ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [z, smul_eq_mul]
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      · simp [z, bz]
  have hi0 := (hasDerivAt_translate_fderiv_eval hU (EuclideanSpace.single 0 1 : Cartesian) x).unique hd0
  have hi1 := (hasDerivAt_translate_fderiv_eval hU (EuclideanSpace.single 1 1 : Cartesian) x).unique hd1
  have hi2 := (hasDerivAt_translate_fderiv_eval hU (EuclideanSpace.single 2 1 : Cartesian) x).unique hd2
  have hLap : Laplacian.laplacian (compVelocity b T) x =
      (iteratedFDeriv ℝ 2 (compVelocity b T) x) ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] +
      (iteratedFDeriv ℝ 2 (compVelocity b T) x) ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] +
      (iteratedFDeriv ℝ 2 (compVelocity b T) x) ![EuclideanSpace.single 2 1, EuclideanSpace.single 2 1] := by
    rw [congrFun hBasis x, Fin.sum_univ_three]
    simp only [hbApply, add_assoc]
  rw [hLap, hi0, hi1, hi2]
  have hbz' : b (x 2) ≠ 0 := (hpos (x 2)).ne'
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · dsimp only [rad, z, bz, s]
    simp only [PiLp.add_apply, Matrix.cons_val_zero]
    field_simp [hbz']
    ring
  · dsimp only [rad, z, bz, s]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hbz']
    ring
  · dsimp only [ax, z, bz, s]
    simp only [PiLp.add_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hbz']
    ring

theorem compMomentumResidual_eq {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) (x : Cartesian) :
    let z := x 2
    let bz := b z
    let s := (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2
    let rm1 := evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z
    let rm3 := evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z
    let am0 := evalZ b T (coeffAt 0 (axialMomentum (comparison 3))) z
    let am2 := evalZ b T (coeffAt 2 (axialMomentum (comparison 3))) z
    let tail := 2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z))
    compMomentumResidual b T x = WithLp.toLp 2 ![
      (x 0 / bz) * (rm1 + rm3 * s) / bz ^ 2,
      (x 1 / bz) * (rm1 + rm3 * s) / bz ^ 2,
      (am0 + am2 * s - tail) / bz ^ 2] := by
  intro z bz s rm1 rm3 am0 am2 tail
  rcases deriv_compPressure_coord T hb hpos x with ⟨gp0, gp1, gp2⟩
  have hLap := laplacian_compVelocity_eq T hb hpos x
  have hrm1 : rm1 = 8 * evalZ b T compL2 z +
      evalZ b T (axial (-2) (axial (-1) compL0)) z - 2 * evalZ b T compP2 z := by
    dsimp only [rm1, z]
    rw [evalZ_congr_diff radMom_slice1 b T (x 2), evalZ_subE, evalZ_addE, evalZ_scaleE, evalZ_scaleE]
    norm_num
  have hrm3 : rm3 = evalZ b T (axial (-4) (axial (-3) compL2)) z := by
    simpa [rm3, z] using evalZ_congr_diff radMom_slice3 b T z
  have ham0 : am0 = 4 * evalZ b T compV2 z +
      (evalZ b T (axial (-1) compS0) z - evalZ b T (axial (-1) compP0) z) := by
    dsimp only [am0, z]
    rw [evalZ_congr_diff axMom_slice0 b T (x 2), evalZ_addE, evalZ_scaleE]
    have hax : evalZ b T (axial (-1) (subE compS0 compP0)) (x 2) =
        evalZ b T (axial (-1) compS0) (x 2) - evalZ b T (axial (-1) compP0) (x 2) := by
      have h : subE (axial (-1) (subE compS0 compP0))
          (subE (axial (-1) compS0) (axial (-1) compP0)) = [] := by decide +kernel
      rw [evalZ_congr_diff h b T (x 2), evalZ_subE]
    rw [hax]
    norm_num
  have ham2 : am2 = evalZ b T (axial (-3) compS2) z - evalZ b T (axial (-3) compP2) z := by
    dsimp only [am2, z]
    rw [evalZ_congr_diff axMom_slice2 b T (x 2)]
    have h : subE (axial (-3) (subE compS2 compP2))
        (subE (axial (-3) compS2) (axial (-3) compP2)) = [] := by decide +kernel
    rw [evalZ_congr_diff h b T (x 2), evalZ_subE]
  have hbz : bz ≠ 0 := (hpos z).ne'
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [compMomentumResidual, PiLp.sub_apply, hLap, gp0]
    rw [hrm1, hrm3]
    dsimp [z, bz, s]
    field_simp [hbz]
    ring
  · simp only [compMomentumResidual, PiLp.sub_apply, hLap, gp1]
    rw [hrm1, hrm3]
    dsimp [z, bz, s]
    field_simp [hbz]
    ring
  · simp only [compMomentumResidual, PiLp.sub_apply, hLap, gp2]
    rw [ham0, ham2]
    dsimp [z, bz, s, tail]
    have hbz' : b (x 2) ≠ 0 := hbz
    field_simp [hbz']
    ring

def compMomentumConst : ℝ :=
  coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
  coeffMass (coeffAt 3 (radialMomentum (comparison 3))) +
  coeffMass (coeffAt 0 (axialMomentum (comparison 3))) +
  coeffMass (coeffAt 2 (axialMomentum (comparison 3))) + 26

theorem norm_compMomentumResidual_le {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) (x : Cartesian)
    (hTube : x 0 ^ 2 + x 1 ^ 2 ≤ b (x 2) ^ 2)
    (hg : gradedSize b (x 2) ≤ 1) :
    ‖compMomentumResidual b T x‖ ≤
      compMomentumConst * ((1 + |T / b (x 2)|) * gradedSize b (x 2) ^ 2) / b (x 2) ^ 2 := by
  set z := x 2
  set bz := b z
  have hbz_pos : 0 < bz := hpos z
  have hbne : bz ≠ 0 := hbz_pos.ne'
  have hx0b : |x 0 / bz| ≤ 1 := by
    rw [abs_div, abs_of_pos hbz_pos, div_le_one hbz_pos]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 1)]) hbz_pos.le)
  have hx1b : |x 1 / bz| ≤ 1 := by
    rw [abs_div, abs_of_pos hbz_pos, div_le_one hbz_pos]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 0)]) hbz_pos.le)
  have hs : |(x 0 ^ 2 + x 1 ^ 2) / bz ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact hTube
  set G2 := (1 + |T / bz|) * gradedSize b z ^ 2
  have hG2 : 0 ≤ G2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hg1 : |jet b 1 z| ≤ gradedSize b z := abs_jet_le_gradedSize (by decide) (by decide) hg
  have ha1_1 : |jet b 1 z| ≤ 1 := hg1.trans hg
  have hg2 : |jet b 2 z| ≤ gradedSize b z ^ 2 := abs_jet_le_gradedSize_sq (by decide) (by decide)
  have hrm1 := abs_evalZ_le_of_vanishesBelow_three b T z radMom_slice1_vanishes radMom_slice1_jetRange hg
  have hrm3 := abs_evalZ_le_of_vanishesBelow_three b T z radMom_slice3_vanishes radMom_slice3_jetRange hg
  have ham0 := abs_evalZ_le_of_vanishesBelow_three b T z axMom_slice0_vanishes axMom_slice0_jetRange hg
  have ham2 := abs_evalZ_le_of_vanishesBelow_three b T z axMom_slice2_vanishes axMom_slice2_jetRange hg
  have hTail : |iotaTail (jet b 1 z)| ≤ (jet b 1 z) ^ 6 := abs_iotaTail_le ha1_1
  have hTailD : |iotaTailD (jet b 1 z) (jet b 2 z)| ≤
      12 * |jet b 1 z| * |jet b 2 z| * (jet b 1 z) ^ 4 := abs_iotaTailD_le ha1_1
  have h1le : 1 ≤ 1 + |T / bz| := by linarith [abs_nonneg (T / bz)]
  have hj1sq : (jet b 1 z) ^ 2 ≤ gradedSize b z ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hg1
    simpa [sq, abs_mul_abs_self] using this
  have hsq1 : (jet b 1 z) ^ 2 ≤ 1 := by
    simpa only [sq, abs_mul_abs_self, mul_one] using mul_self_le_mul_self (abs_nonneg (jet b 1 z)) ha1_1
  have hj1_4 : (jet b 1 z) ^ 4 ≤ 1 := by
    simpa only [show (jet b 1 z) ^ 4 = ((jet b 1 z) ^ 2) ^ 2 by ring] using
      pow_le_one₀ (sq_nonneg _) hsq1
  have hj1_6 : (jet b 1 z) ^ 6 ≤ gradedSize b z ^ 2 := by
    calc
      (jet b 1 z) ^ 6 = (jet b 1 z) ^ 2 * (jet b 1 z) ^ 4 := by ring
      _ ≤ gradedSize b z ^ 2 * 1 :=
          mul_le_mul hj1sq hj1_4 (by positivity : 0 ≤ (jet b 1 z) ^ 4) (sq_nonneg _)
      _ = gradedSize b z ^ 2 := mul_one _
  have hTail2 : |2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z))| ≤
      26 * G2 := by
    have hD : |iotaTailD (jet b 1 z) (jet b 2 z)| ≤ 12 * gradedSize b z ^ 2 := by
      calc
        |iotaTailD (jet b 1 z) (jet b 2 z)|
            ≤ 12 * |jet b 1 z| * |jet b 2 z| * (jet b 1 z) ^ 4 := hTailD
        _ ≤ 12 * 1 * (gradedSize b z ^ 2) * 1 := by
              refine mul_le_mul ?_ hj1_4 (by positivity) (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left ha1_1 (by positivity)) hg2 (abs_nonneg _) (by positivity)
        _ = 12 * gradedSize b z ^ 2 := by ring
    have hJ : |jet b 1 z * iotaTail (jet b 1 z)| ≤ gradedSize b z ^ 2 := by
      rw [abs_mul]
      calc
        |jet b 1 z| * |iotaTail (jet b 1 z)| ≤ 1 * (jet b 1 z) ^ 6 :=
          mul_le_mul ha1_1 hTail (abs_nonneg _) zero_le_one
        _ ≤ 1 * gradedSize b z ^ 2 := mul_le_mul_of_nonneg_left hj1_6 zero_le_one
        _ = gradedSize b z ^ 2 := one_mul _
    have hG2_le : gradedSize b z ^ 2 ≤ G2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le (sq_nonneg (gradedSize b z))
    calc
      |2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z))|
          = 2 * |iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z)| := by
              rw [abs_mul]; norm_num
      _ ≤ 2 * (|iotaTailD (jet b 1 z) (jet b 2 z)| + |jet b 1 z * iotaTail (jet b 1 z)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two
      _ ≤ 2 * (12 * gradedSize b z ^ 2 + gradedSize b z ^ 2) := by linarith
      _ = 26 * gradedSize b z ^ 2 := by ring
      _ ≤ 26 * G2 := mul_le_mul_of_nonneg_left hG2_le (by norm_num)
  have hRes := compMomentumResidual_eq T hb hpos x
  rw [hRes]
  set r0 := (x 0 / bz) * (evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
      evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2
  set r1 := (x 1 / bz) * (evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
      evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2
  set r2 := (evalZ b T (coeffAt 0 (axialMomentum (comparison 3))) z +
      evalZ b T (coeffAt 2 (axialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2) -
      2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z))) / bz ^ 2
  have hSum_rad : |evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
      evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)| ≤
      (coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
        coeffMass (coeffAt 3 (radialMomentum (comparison 3)))) * G2 := by
    calc
      |_ + _| ≤ |evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z| +
          |evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z| * |(x 0 ^ 2 + x 1 ^ 2) / bz ^ 2| := by
            have ha := abs_add_le (evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z)
              (evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2))
            simpa only [abs_mul] using ha
      _ ≤ coeffMass (coeffAt 1 (radialMomentum (comparison 3))) * G2 +
            (coeffMass (coeffAt 3 (radialMomentum (comparison 3))) * G2) * 1 :=
          add_le_add hrm1 (mul_le_mul hrm3 hs (abs_nonneg _)
            (mul_nonneg (coeffMass_nonneg _) hG2))
      _ = _ := by ring
  have hr01_sq : r0 ^ 2 + r1 ^ 2 ≤ ((coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
      coeffMass (coeffAt 3 (radialMomentum (comparison 3)))) * G2 / bz ^ 2) ^ 2 := by
    have hFactor : r0 ^ 2 + r1 ^ 2 = ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2) *
        ((evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
          evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2) ^ 2 := by
      dsimp only [r0, r1]
      ring
    rw [hFactor]
    have hs0 : (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2 ≤ 1 := by rwa [abs_of_nonneg (by positivity)] at hs
    have hsq : ((evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
        evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2) ^ 2 ≤
        ((coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
          coeffMass (coeffAt 3 (radialMomentum (comparison 3)))) * G2 / bz ^ 2) ^ 2 := by
      have hd : |(evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
          evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2| ≤
          (coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
            coeffMass (coeffAt 3 (radialMomentum (comparison 3)))) * G2 / bz ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < bz ^ 2)]
        exact div_le_div_of_nonneg_right hSum_rad (sq_nonneg bz)
      have := mul_self_le_mul_self (abs_nonneg _) hd
      simpa [sq, abs_mul_abs_self] using this
    calc
      ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2) *
          ((evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
            evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2) ^ 2
        ≤ 1 *
          ((evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
            evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hs0 (sq_nonneg _)
      _ = ((evalZ b T (coeffAt 1 (radialMomentum (comparison 3))) z +
            evalZ b T (coeffAt 3 (radialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)) / bz ^ 2) ^ 2 :=
          one_mul _
      _ ≤ ((coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
            coeffMass (coeffAt 3 (radialMomentum (comparison 3)))) * G2 / bz ^ 2) ^ 2 := hsq
  have hr2_abs : |r2| ≤ (coeffMass (coeffAt 0 (axialMomentum (comparison 3))) +
      coeffMass (coeffAt 2 (axialMomentum (comparison 3))) + 26) * G2 / bz ^ 2 := by
    rw [show r2 = _ from rfl, abs_div, abs_of_pos (by positivity : 0 < bz ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg bz)
    calc
      |_ - _| ≤ |evalZ b T (coeffAt 0 (axialMomentum (comparison 3))) z +
          evalZ b T (coeffAt 2 (axialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2)| +
          |2 * (iotaTailD (jet b 1 z) (jet b 2 z) - jet b 1 z * iotaTail (jet b 1 z))| := abs_sub _ _
      _ ≤ (|evalZ b T (coeffAt 0 (axialMomentum (comparison 3))) z| +
          |evalZ b T (coeffAt 2 (axialMomentum (comparison 3))) z| * |(x 0 ^ 2 + x 1 ^ 2) / bz ^ 2|) +
          26 * G2 := by
            have ha := abs_add_le (evalZ b T (coeffAt 0 (axialMomentum (comparison 3))) z)
              (evalZ b T (coeffAt 2 (axialMomentum (comparison 3))) z * ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2))
            rw [abs_mul] at ha
            exact add_le_add ha hTail2
      _ ≤ (coeffMass (coeffAt 0 (axialMomentum (comparison 3))) * G2 +
          coeffMass (coeffAt 2 (axialMomentum (comparison 3))) * G2 * 1) + 26 * G2 :=
          add_le_add (add_le_add ham0 (mul_le_mul ham2 hs (abs_nonneg _)
            (mul_nonneg (coeffMass_nonneg _) hG2))) le_rfl
      _ = _ := by ring
  set Ar := coeffMass (coeffAt 1 (radialMomentum (comparison 3))) +
    coeffMass (coeffAt 3 (radialMomentum (comparison 3)))
  set Az := coeffMass (coeffAt 0 (axialMomentum (comparison 3))) +
    coeffMass (coeffAt 2 (axialMomentum (comparison 3))) + 26
  have hAr : 0 ≤ Ar := add_nonneg (coeffMass_nonneg _) (coeffMass_nonneg _)
  have hAz : 0 ≤ Az := by
    dsimp only [Az]
    linarith [coeffMass_nonneg (coeffAt 0 (axialMomentum (comparison 3))),
      coeffMass_nonneg (coeffAt 2 (axialMomentum (comparison 3)))]
  have hnorm_sq : ‖(WithLp.toLp 2 ![r0, r1, r2] : Cartesian)‖ ^ 2 = r0 ^ 2 + r1 ^ 2 + r2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hr2_sq : r2 ^ 2 ≤ (Az * G2 / bz ^ 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hr2_abs
    simpa [sq, abs_mul_abs_self] using this
  have hSplit : compMomentumConst = Ar + Az := by
    dsimp only [compMomentumConst, Ar, Az]
    ring
  have hMC : 0 ≤ compMomentumConst := hSplit ▸ add_nonneg hAr hAz
  have hTot_sq : ‖(WithLp.toLp 2 ![r0, r1, r2] : Cartesian)‖ ^ 2 ≤
      (compMomentumConst * G2 / bz ^ 2) ^ 2 := by
    rw [hnorm_sq, hSplit]
    have h2 : 0 ≤ 2 * (Ar * G2 / bz ^ 2) * (Az * G2 / bz ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (mul_nonneg hAr hG2) (sq_nonneg bz)))
        (div_nonneg (mul_nonneg hAz hG2) (sq_nonneg bz))
    calc
      r0 ^ 2 + r1 ^ 2 + r2 ^ 2
          ≤ (Ar * G2 / bz ^ 2) ^ 2 + (Az * G2 / bz ^ 2) ^ 2 := add_le_add hr01_sq hr2_sq
      _ ≤ (Ar * G2 / bz ^ 2) ^ 2 + 2 * (Ar * G2 / bz ^ 2) * (Az * G2 / bz ^ 2) +
            (Az * G2 / bz ^ 2) ^ 2 := by linarith
      _ = ((Ar + Az) * G2 / bz ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq hTot_sq (div_nonneg (mul_nonneg hMC hG2) (sq_nonneg bz))

/-! ### Wall normal, curvature, and wall-traction residual -/

/-- Wall normal vector on `r = b z` for a profile `b : ℝ → ℝ`. -/
def wallNormal (b : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  iota (deriv b (x 2)) • WithLp.toLp 2 ![x 0 / b (x 2), x 1 / b (x 2), -deriv b (x 2)]

/-- Mean curvature scalar of the axisymmetric surface `r = b z`. -/
def curvatureReal (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  iota (deriv b z) / b z - deriv (deriv b) z * iota (deriv b z) ^ 3

/-- Wall traction residual `σ(u_a, p_a) n + κ n` at the surface `r = b z`. -/
def compTractionResidual (b : ℝ → ℝ) (T : ℝ) (x : Cartesian) : Cartesian :=
  stress 1 (compPressure b T x) (fderiv ℝ (compVelocity b T) x) (wallNormal b x) +
    curvatureReal b (x 2) • wallNormal b x

private theorem evalZ_iotaCubedJet_eq (b : ℝ → ℝ) (T z : ℝ) :
    evalZ b T iotaCubedJet z = 1 - 3 * deriv b z ^ 2 / 2 + 15 * deriv b z ^ 4 / 8 := by
  have hsub : subE iotaCubedJet
      [⟨⟨0, 0, [1, 1, 1, 1]⟩, 15 / 8⟩, ⟨⟨0, 0, []⟩, 1⟩, ⟨⟨0, 0, [1, 1]⟩, -3 / 2⟩] = [] := by
    decide +kernel
  rw [evalZ_congr_diff hsub b T z]
  norm_num [evalZ, evaluate, Term.eval, Powers.eval,
    show jet b 1 z = deriv b z by simp [jet]]
  ring

private theorem adjoint_apply_coord (A : Cartesian →L[ℝ] Cartesian) (v : Cartesian) (k : Fin 3) :
    ((ContinuousLinearMap.adjoint A) v).ofLp k =
      v 0 * (A (EuclideanSpace.single k 1)).ofLp 0 +
      v 1 * (A (EuclideanSpace.single k 1)).ofLp 1 +
      v 2 * (A (EuclideanSpace.single k 1)).ofLp 2 := by
  calc
    ((ContinuousLinearMap.adjoint A) v).ofLp k
        = inner ℝ ((ContinuousLinearMap.adjoint A) v) (EuclideanSpace.single k (1 : ℝ)) := by
            rw [EuclideanSpace.inner_single_right]; simp
    _ = inner ℝ v (A (EuclideanSpace.single k (1 : ℝ))) :=
          ContinuousLinearMap.adjoint_inner_left A _ _
    _ = ∑ i : Fin 3, v i * (A (EuclideanSpace.single k (1 : ℝ))).ofLp i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_three, mul_comm]
    _ = _ := by rw [Fin.sum_univ_three]

private def insertJet'' (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | j :: js => if n ≤ j then n :: j :: js else j :: insertJet'' n js

private theorem prod_insertJet'' (f : ℕ → ℝ) (n : ℕ) (js : List ℕ) :
    ((insertJet'' n js).map f).prod = f n * (js.map f).prod := by
  induction js with
  | nil => simp [insertJet'']
  | cons j js ih =>
    by_cases h : n ≤ j
    · simp [insertJet'', h]
    · simp only [insertJet'', ite_eq_right h, List.map_cons, List.prod_cons, ih]
      ring

private def scaleJet (n : ℕ) (p : Expansion) : Expansion :=
  p.map fun u => ⟨{ u.powers with jets := insertJet'' n u.powers.jets }, u.coeff⟩

private theorem evalZ_scaleJet (b : ℝ → ℝ) (T z : ℝ) (n : ℕ) (p : Expansion)
    (hr : ∀ t ∈ p, t.powers.radial = 0) :
    evalZ b T (scaleJet n p) z = jet b n z * evalZ b T p z := by
  unfold evalZ scaleJet
  induction p with
  | nil => simp [evaluate]
  | cons t p ih =>
    have htr := hr t (by simp)
    have ih' := ih (fun u hu => hr u (by simp [hu]))
    simp only [List.map_cons, evaluate, Term.eval, Powers.eval, htr, pow_zero, one_mul,
      prod_insertJet''] at ih' ⊢
    rw [ih']
    ring

theorem compTractionResidual_eq {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) {x : Cartesian} (hWall : x 0 ^ 2 + x 1 ^ 2 = b (x 2) ^ 2) :
    let z := x 2
    let bz := b z
    let i := iota (deriv b z)
    let rRad := evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z -
      iotaTail (deriv b z) - jet b 2 z * iotaCubedTail (deriv b z)
    let rAx := evalZ b T (axialTraction (comparison 3)) z +
      jet b 1 z * iotaTail (deriv b z) + jet b 1 z * jet b 2 z * iotaCubedTail (deriv b z)
    compTractionResidual b T x = WithLp.toLp 2 ![
      (x 0 / bz) * (i / bz) * rRad,
      (x 1 / bz) * (i / bz) * rRad,
      (i / bz) * rAx] := by
  intro z bz i rRad rAx
  have hbz : bz ≠ 0 := (hpos z).ne'
  have hs1 : (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2 = 1 := by
    rw [hWall, div_self (pow_ne_zero 2 hbz)]
  have hPres : compPressure b T x =
      (evalZ b T compP0 z + evalZ b T compP2 z + 2 * iotaTail (deriv b z)) / bz := by
    have hP0 := compPressure_coeff0_eq b T (x 2)
    have hP2 := evalZ_congr_diff compP2_eq b T (x 2)
    have hbz0 : b (x 2) ≠ 0 := hbz
    have hs1' : (x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2 = 1 := hs1
    dsimp only [compPressure, z, bz]
    rw [show (2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) (x 2) +
          2 * iota (deriv b (x 2)) - T / b (x 2) + evalZ b T compPC0 (x 2) +
          evalZ b T compPC2 (x 2) * ((x 0 ^ 2 + x 1 ^ 2) / b (x 2) ^ 2)) / b (x 2) =
        ((2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) (x 2) +
          2 * iota (deriv b (x 2)) - T / b (x 2) + evalZ b T compPC0 (x 2)) / b (x 2)) +
        evalZ b T compPC2 (x 2) / b (x 2) by rw [hs1']; ring]
    rw [hP0, hP2]
    field_simp [hbz0]
    ring
  have hCurv : curvatureReal b z =
      (evalZ b T iotaJet z + iotaTail (deriv b z) -
        jet b 2 z * (evalZ b T iotaCubedJet z + iotaCubedTail (deriv b z))) / bz := by
    rw [curvatureReal, evalZ_iotaJet_eq, iotaTail, evalZ_iotaCubedJet_eq, iotaCubedTail]
    have hj2 : jet b 2 z = bz * deriv (deriv b) z := by
      simp [jet, bz, z, iteratedDeriv_succ]
    rw [hj2]
    have hbz' : b z ≠ 0 := hbz
    dsimp only [bz] at hbz' ⊢
    field_simp [hbz']
    ring
  have hSingle : ∀ j k : Fin 3,
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : Cartesian →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ)) = if j = k then 1 else 0 := by
    intro j k
    change (EuclideanSpace.single j (1 : ℝ) : Cartesian).ofLp k = _
    simp [PiLp.single_apply, eq_comm]
  have hA : ∀ j k : Fin 3,
      (fderiv ℝ (compVelocity b T) x (EuclideanSpace.single j (1 : ℝ))).ofLp k =
        match j with
        | 0 => ![evalZ b T compL0 z / bz + evalZ b T compL2 z / bz ^ 3 * (3 * x 0 ^ 2 + x 1 ^ 2),
                 2 * (evalZ b T compL2 z / bz ^ 3) * x 0 * x 1,
                 2 * (evalZ b T compV2 z / bz ^ 2) * x 0] k
        | 1 => ![2 * (evalZ b T compL2 z / bz ^ 3) * x 0 * x 1,
                 evalZ b T compL0 z / bz + evalZ b T compL2 z / bz ^ 3 * (x 0 ^ 2 + 3 * x 1 ^ 2),
                 2 * (evalZ b T compV2 z / bz ^ 2) * x 1] k
        | 2 => ![x 0 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 +
                   evalZ b T (axial (-3) compL2) z / bz ^ 4 * (x 0 ^ 2 + x 1 ^ 2)),
                 x 1 * (evalZ b T (axial (-1) compL0) z / bz ^ 2 +
                   evalZ b T (axial (-3) compL2) z / bz ^ 4 * (x 0 ^ 2 + x 1 ^ 2)),
                 evalZ b T compS0 z / bz + evalZ b T compS2 z / bz ^ 3 * (x 0 ^ 2 + x 1 ^ 2)] k := by
    intro j k
    rw [fderiv_compVelocity T hb hpos x]
    dsimp only [compVelocityDeriv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSingle]
    fin_cases j <;> fin_cases k <;>
      dsimp [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hAn : ∀ k : Fin 3,
      (fderiv ℝ (compVelocity b T) x (wallNormal b x)).ofLp k =
        (wallNormal b x).ofLp 0 * (fderiv ℝ (compVelocity b T) x (EuclideanSpace.single 0 1)).ofLp k +
        (wallNormal b x).ofLp 1 * (fderiv ℝ (compVelocity b T) x (EuclideanSpace.single 1 1)).ofLp k +
        (wallNormal b x).ofLp 2 * (fderiv ℝ (compVelocity b T) x (EuclideanSpace.single 2 1)).ofLp k := by
    intro k
    have hVec : wallNormal b x =
        (wallNormal b x).ofLp 0 • (EuclideanSpace.single 0 1 : Cartesian) +
        (wallNormal b x).ofLp 1 • (EuclideanSpace.single 1 1 : Cartesian) +
        (wallNormal b x).ofLp 2 • (EuclideanSpace.single 2 1 : Cartesian) := by
      ext m
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      · simp
    conv_lhs => rw [hVec]
    simp [map_add, map_smul, smul_eq_mul, add_assoc]
  have hRadTr : evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z =
      (2 * evalZ b T compL0 z + 6 * evalZ b T compL2 z -
        (evalZ b T compP0 z + evalZ b T compP2 z) -
        jet b 1 z * (evalZ b T (axial (-1) compL0) z + evalZ b T (axial (-3) compL2) z +
          2 * evalZ b T compV2 z)) +
        (evalZ b T iotaJet z - jet b 2 z * evalZ b T iotaCubedJet z) := by
    have hs1_eq : subE (coeffAt 0 (radialTraction (comparison 3)))
        (addE (subE (subE (addE (scaleE 2 compL0) (scaleE 6 compL2)) (addE compP0 compP2))
                (scaleJet 1 (addE (addE (axial (-1) compL0) (axial (-3) compL2)) (scaleE 2 compV2))))
          (subE iotaJet (scaleJet 2 iotaCubedJet))) = [] := by
      decide +kernel
    have hr_v1 : ∀ t ∈ addE (addE (axial (-1) compL0) (axial (-3) compL2)) (scaleE 2 compV2),
        t.powers.radial = 0 := by decide +kernel
    have hr_ic : ∀ t ∈ iotaCubedJet, t.powers.radial = 0 := by decide +kernel
    rw [evalZ_congr_diff hs1_eq b T z, evalZ_addE, evalZ_subE, evalZ_subE, evalZ_addE, evalZ_addE,
      evalZ_scaleE, evalZ_scaleE, evalZ_scaleJet b T z 1 _ hr_v1,
      evalZ_addE, evalZ_addE, evalZ_scaleE, evalZ_subE, evalZ_scaleJet b T z 2 _ hr_ic]
    norm_num
  have hAxTr : evalZ b T (axialTraction (comparison 3)) z =
      (evalZ b T (axial (-1) compL0) z + evalZ b T (axial (-3) compL2) z + 2 * evalZ b T compV2 z) -
        jet b 1 z * (2 * (evalZ b T compS0 z + evalZ b T compS2 z) -
          (evalZ b T compP0 z + evalZ b T compP2 z)) -
        jet b 1 z * (evalZ b T iotaJet z - jet b 2 z * evalZ b T iotaCubedJet z) := by
    have hs_ax : subE (axialTraction (comparison 3))
        (subE (subE (addE (addE (axial (-1) compL0) (axial (-3) compL2)) (scaleE 2 compV2))
                (scaleJet 1 (subE (scaleE 2 (addE compS0 compS2)) (addE compP0 compP2))))
          (scaleJet 1 (subE iotaJet (scaleJet 2 iotaCubedJet)))) = [] := by
      decide +kernel
    have hr_1 : ∀ t ∈ subE (scaleE 2 (addE compS0 compS2)) (addE compP0 compP2),
        t.powers.radial = 0 := by decide +kernel
    have hr_2 : ∀ t ∈ subE iotaJet (scaleJet 2 iotaCubedJet), t.powers.radial = 0 := by
      decide +kernel
    have hr_ic : ∀ t ∈ iotaCubedJet, t.powers.radial = 0 := by decide +kernel
    rw [evalZ_congr_diff hs_ax b T z, evalZ_subE, evalZ_subE, evalZ_addE, evalZ_addE,
      evalZ_scaleE, evalZ_scaleJet b T z 1 _ hr_1, evalZ_subE, evalZ_scaleE, evalZ_addE,
      evalZ_addE, evalZ_scaleJet b T z 1 _ hr_2, evalZ_subE, evalZ_scaleJet b T z 2 _ hr_ic]
    norm_num
  have hj1 : jet b 1 z = deriv b z := by simp [jet]
  have hNorm_eval : ∀ k : Fin 3, (wallNormal b x).ofLp k =
      i * ![x 0 / bz, x 1 / bz, -deriv b z] k := by
    intro k
    dsimp only [wallNormal, i, bz, z]
    rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  dsimp only [z, bz, i] at hPres hCurv hA hAn hRadTr hAxTr hj1 hNorm_eval
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [compTractionResidual, stress, strain, PiLp.add_apply, PiLp.smul_apply,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hAn 0,
      adjoint_apply_coord (fderiv ℝ (compVelocity b T) x) (wallNormal b x) 0,
      hA 0 0, hA 0 1, hA 0 2, hA 1 0, hA 2 0, hNorm_eval, hPres, hCurv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rRad, z, bz, i]
    rw [hRadTr, hj1]
    have hx_split : 2 * x 0 * x 1 ^ 2 + x 0 * (2 * x 0 ^ 2 + (x 0 ^ 2 + x 1 ^ 2)) =
        3 * x 0 * b (x 2) ^ 2 := by linear_combination (3 * x 0) * hWall
    have hbz' : b (x 2) ≠ 0 := hbz
    field_simp [hbz']
    linear_combination (2 * iota (deriv b (x 2)) * evalZ b T compL2 (x 2)) * hx_split -
      (iota (deriv b (x 2)) * x 0 * deriv b (x 2) * evalZ b T (axial (-3) compL2) (x 2)) * hWall
  · simp only [compTractionResidual, stress, strain, PiLp.add_apply, PiLp.smul_apply,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hAn 1,
      adjoint_apply_coord (fderiv ℝ (compVelocity b T) x) (wallNormal b x) 1,
      hA 1 0, hA 1 1, hA 1 2, hA 0 1, hA 2 1, hNorm_eval, hPres, hCurv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rRad, z, bz, i]
    rw [hRadTr, hj1]
    have hy_split : 2 * x 1 * x 0 ^ 2 + x 1 * (2 * x 1 ^ 2 + (x 0 ^ 2 + x 1 ^ 2)) =
        3 * x 1 * b (x 2) ^ 2 := by linear_combination (3 * x 1) * hWall
    have hbz' : b (x 2) ≠ 0 := hbz
    field_simp [hbz']
    linear_combination (2 * iota (deriv b (x 2)) * evalZ b T compL2 (x 2)) * hy_split -
      (iota (deriv b (x 2)) * x 1 * deriv b (x 2) * evalZ b T (axial (-3) compL2) (x 2)) * hWall
  · simp only [compTractionResidual, stress, strain, PiLp.add_apply, PiLp.smul_apply,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hAn 2,
      adjoint_apply_coord (fderiv ℝ (compVelocity b T) x) (wallNormal b x) 2,
      hA 2 0, hA 2 1, hA 2 2, hA 0 2, hA 1 2, hNorm_eval, hPres, hCurv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rAx, z, bz, i]
    rw [hAxTr, hj1]
    have hx_wall : x 0 ^ 2 + x 1 ^ 2 = b (x 2) ^ 2 := hWall
    have hx4 : x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4 = b (x 2) ^ 4 := by
      linear_combination (x 0 ^ 2 + x 1 ^ 2 + b (x 2) ^ 2) * hWall
    have hbz' : b (x 2) ≠ 0 := hbz
    field_simp [hbz']
    linear_combination (iota (deriv b (x 2)) * b (x 2) ^ 2 *
      (evalZ b T (axial (-1) compL0) (x 2) + 2 * evalZ b T compV2 (x 2) -
        2 * deriv b (x 2) * evalZ b T compS2 (x 2))) * hx_wall +
      (iota (deriv b (x 2)) * evalZ b T (axial (-3) compL2) (x 2)) * hx4

def compTractionConst : ℝ :=
  coeffMass (coeffAt 0 (radialTraction (comparison 3))) +
  coeffMass (axialTraction (comparison 3)) + 22

theorem norm_compTractionResidual_le {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) {x : Cartesian} (hWall : x 0 ^ 2 + x 1 ^ 2 = b (x 2) ^ 2)
    (hg : gradedSize b (x 2) ≤ 1) :
    ‖compTractionResidual b T x‖ ≤
      compTractionConst * ((1 + |T / b (x 2)|) * gradedSize b (x 2) ^ 2) / b (x 2) := by
  set z := x 2
  set bz := b z
  have hbz_pos : 0 < bz := hpos z
  set G2 := (1 + |T / bz|) * gradedSize b z ^ 2
  have hG2 : 0 ≤ G2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hg1 : |jet b 1 z| ≤ gradedSize b z := abs_jet_le_gradedSize (by decide) (by decide) hg
  have ha1_1 : |jet b 1 z| ≤ 1 := hg1.trans hg
  have hg2 : |jet b 2 z| ≤ gradedSize b z ^ 2 := abs_jet_le_gradedSize_sq (by decide) (by decide)
  have hrad := abs_evalZ_le_of_vanishesBelow_three b T z radTract_slice0_vanishes radTract_slice0_jetRange hg
  have hax := abs_evalZ_le_of_vanishesBelow_three b T z (axialTraction_cubic) axTract_jetRange4 hg
  have hiota : |iota (deriv b z)| ≤ 1 := abs_iota_le_one _
  have hTail : |iotaTail (jet b 1 z)| ≤ (jet b 1 z) ^ 6 := abs_iotaTail_le ha1_1
  have hCubed : |iotaCubedTail (jet b 1 z)| ≤ 10 * (jet b 1 z) ^ 6 := abs_iotaCubedTail_le ha1_1
  have hj1sq : (jet b 1 z) ^ 2 ≤ gradedSize b z ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hg1
    simpa [sq, abs_mul_abs_self] using this
  have hsq1 : (jet b 1 z) ^ 2 ≤ 1 := by
    simpa only [sq, abs_mul_abs_self, mul_one] using mul_self_le_mul_self (abs_nonneg (jet b 1 z)) ha1_1
  have hj1_4 : (jet b 1 z) ^ 4 ≤ 1 := by
    simpa only [show (jet b 1 z) ^ 4 = ((jet b 1 z) ^ 2) ^ 2 by ring] using
      pow_le_one₀ (sq_nonneg _) hsq1
  have hj1_6 : (jet b 1 z) ^ 6 ≤ gradedSize b z ^ 2 := by
    calc
      (jet b 1 z) ^ 6 = (jet b 1 z) ^ 2 * (jet b 1 z) ^ 4 := by ring
      _ ≤ gradedSize b z ^ 2 * 1 :=
          mul_le_mul hj1sq hj1_4 (by positivity : 0 ≤ (jet b 1 z) ^ 4) (sq_nonneg _)
      _ = gradedSize b z ^ 2 := mul_one _
  have h1le : 1 ≤ 1 + |T / bz| := by linarith [abs_nonneg (T / bz)]
  have hj1_6_le_one : (jet b 1 z) ^ 6 ≤ 1 := by
    have : (jet b 1 z) ^ 6 = ((jet b 1 z) ^ 2) ^ 3 := by ring
    rw [this]
    exact pow_le_one₀ (sq_nonneg _) hsq1
  have hG2_le : gradedSize b z ^ 2 ≤ G2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le (sq_nonneg (gradedSize b z))
  have hRad_bound : |evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z -
      iotaTail (deriv b z) - jet b 2 z * iotaCubedTail (deriv b z)| ≤
      (coeffMass (coeffAt 0 (radialTraction (comparison 3))) + 11) * G2 := by
    have hj : deriv b z = jet b 1 z := by simp [jet]
    rw [hj]
    have hT1 : |iotaTail (jet b 1 z)| ≤ G2 := hTail.trans (hj1_6.trans hG2_le)
    have hT2 : |jet b 2 z * iotaCubedTail (jet b 1 z)| ≤ 10 * G2 := by
      rw [abs_mul]
      calc
        |jet b 2 z| * |iotaCubedTail (jet b 1 z)|
            ≤ (gradedSize b z ^ 2) * (10 * (jet b 1 z) ^ 6) :=
              mul_le_mul hg2 hCubed (abs_nonneg _) (by positivity)
        _ ≤ (gradedSize b z ^ 2) * (10 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj1_6_le_one (by positivity))
                (sq_nonneg _)
        _ = 10 * gradedSize b z ^ 2 := by ring
        _ ≤ 10 * G2 := mul_le_mul_of_nonneg_left hG2_le (by positivity)
    calc
      |_ - _ - _| ≤ |evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z - iotaTail (jet b 1 z)| +
          |jet b 2 z * iotaCubedTail (jet b 1 z)| := abs_sub _ _
      _ ≤ (|evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z| + |iotaTail (jet b 1 z)|) +
            10 * G2 := add_le_add (abs_sub _ _) hT2
      _ ≤ (coeffMass (coeffAt 0 (radialTraction (comparison 3))) * G2 + G2) + 10 * G2 :=
            add_le_add (add_le_add hrad hT1) le_rfl
      _ = _ := by ring
  have hAx_bound : |evalZ b T (axialTraction (comparison 3)) z +
      jet b 1 z * iotaTail (deriv b z) + jet b 1 z * jet b 2 z * iotaCubedTail (deriv b z)| ≤
      (coeffMass (axialTraction (comparison 3)) + 11) * G2 := by
    have hj : deriv b z = jet b 1 z := by simp [jet]
    rw [hj]
    have hT1 : |jet b 1 z * iotaTail (jet b 1 z)| ≤ G2 := by
      rw [abs_mul]
      exact (mul_le_mul ha1_1 (hTail.trans hj1_6) (abs_nonneg _) zero_le_one).trans
        (by simpa using hG2_le)
    have hT2 : |jet b 1 z * jet b 2 z * iotaCubedTail (jet b 1 z)| ≤ 10 * G2 := by
      rw [abs_mul, abs_mul]
      calc
        |jet b 1 z| * |jet b 2 z| * |iotaCubedTail (jet b 1 z)|
            ≤ 1 * (gradedSize b z ^ 2) * (10 * 1) :=
              mul_le_mul (mul_le_mul ha1_1 hg2 (abs_nonneg _) zero_le_one)
                (hCubed.trans (mul_le_mul_of_nonneg_left hj1_6_le_one (by positivity)))
                (abs_nonneg _) (by positivity)
        _ = 10 * gradedSize b z ^ 2 := by ring
        _ ≤ 10 * G2 := mul_le_mul_of_nonneg_left hG2_le (by positivity)
    calc
      |_ + _ + _| ≤ |evalZ b T (axialTraction (comparison 3)) z + jet b 1 z * iotaTail (jet b 1 z)| +
          |jet b 1 z * jet b 2 z * iotaCubedTail (jet b 1 z)| := abs_add_le _ _
      _ ≤ (|evalZ b T (axialTraction (comparison 3)) z| + |jet b 1 z * iotaTail (jet b 1 z)|) +
            10 * G2 := add_le_add (abs_add_le _ _) hT2
      _ ≤ (coeffMass (axialTraction (comparison 3)) * G2 + G2) + 10 * G2 :=
            add_le_add (add_le_add hax hT1) le_rfl
      _ = _ := by ring
  rw [compTractionResidual_eq T hb hpos hWall]
  set rRad := evalZ b T (coeffAt 0 (radialTraction (comparison 3))) z -
    iotaTail (deriv b z) - jet b 2 z * iotaCubedTail (deriv b z)
  set rAx := evalZ b T (axialTraction (comparison 3)) z +
    jet b 1 z * iotaTail (deriv b z) + jet b 1 z * jet b 2 z * iotaCubedTail (deriv b z)
  set i := iota (deriv b z)
  set C1 := coeffMass (coeffAt 0 (radialTraction (comparison 3))) + 11
  set C2 := coeffMass (axialTraction (comparison 3)) + 11
  have hC1 : 0 ≤ C1 := add_nonneg (coeffMass_nonneg _) (by norm_num)
  have hC2 : 0 ≤ C2 := add_nonneg (coeffMass_nonneg _) (by norm_num)
  have hi_sq : i ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self (abs_nonneg i) hiota
    simpa [sq, abs_mul_abs_self] using this
  have hnorm_sq : ‖(WithLp.toLp 2 ![(x 0 / bz) * (i / bz) * rRad,
      (x 1 / bz) * (i / bz) * rRad, (i / bz) * rAx] : Cartesian)‖ ^ 2 =
      ((x 0 ^ 2 + x 1 ^ 2) / bz ^ 2) * (i ^ 2 * (rRad / bz) ^ 2) + i ^ 2 * (rAx / bz) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    ring
  have hs1 : (x 0 ^ 2 + x 1 ^ 2) / bz ^ 2 = 1 := by
    rw [hWall, div_self (pow_ne_zero 2 hbz_pos.ne')]
  have hr1_sq : (rRad / bz) ^ 2 ≤ (C1 * G2 / bz) ^ 2 := by
    have hd : |rRad / bz| ≤ C1 * G2 / bz := by
      rw [abs_div, abs_of_pos hbz_pos]
      exact div_le_div_of_nonneg_right hRad_bound hbz_pos.le
    have := mul_self_le_mul_self (abs_nonneg _) hd
    simpa [sq, abs_mul_abs_self] using this
  have hr2_sq : (rAx / bz) ^ 2 ≤ (C2 * G2 / bz) ^ 2 := by
    have hd : |rAx / bz| ≤ C2 * G2 / bz := by
      rw [abs_div, abs_of_pos hbz_pos]
      exact div_le_div_of_nonneg_right hAx_bound hbz_pos.le
    have := mul_self_le_mul_self (abs_nonneg _) hd
    simpa [sq, abs_mul_abs_self] using this
  have hSplit : compTractionConst = C1 + C2 := by
    dsimp only [compTractionConst, C1, C2]
    ring
  have hTC : 0 ≤ compTractionConst := hSplit ▸ add_nonneg hC1 hC2
  have hTot_sq : ‖(WithLp.toLp 2 ![(x 0 / bz) * (i / bz) * rRad,
      (x 1 / bz) * (i / bz) * rRad, (i / bz) * rAx] : Cartesian)‖ ^ 2 ≤
      (compTractionConst * G2 / bz) ^ 2 := by
    rw [hnorm_sq, hs1, one_mul, hSplit]
    have hi1 : i ^ 2 * (rRad / bz) ^ 2 ≤ (C1 * G2 / bz) ^ 2 :=
      (mul_le_mul_of_nonneg_left hr1_sq (sq_nonneg i)).trans
        ((mul_le_mul_of_nonneg_right hi_sq (sq_nonneg _)).trans (by rw [one_mul]))
    have hi2 : i ^ 2 * (rAx / bz) ^ 2 ≤ (C2 * G2 / bz) ^ 2 :=
      (mul_le_mul_of_nonneg_left hr2_sq (sq_nonneg i)).trans
        ((mul_le_mul_of_nonneg_right hi_sq (sq_nonneg _)).trans (by rw [one_mul]))
    have h2 : 0 ≤ 2 * (C1 * G2 / bz) * (C2 * G2 / bz) := by positivity
    calc
      i ^ 2 * (rRad / bz) ^ 2 + i ^ 2 * (rAx / bz) ^ 2
          ≤ (C1 * G2 / bz) ^ 2 + (C2 * G2 / bz) ^ 2 := add_le_add hi1 hi2
      _ ≤ (C1 * G2 / bz) ^ 2 + 2 * (C1 * G2 / bz) * (C2 * G2 / bz) + (C2 * G2 / bz) ^ 2 := by linarith
      _ = ((C1 + C2) * G2 / bz) ^ 2 := by ring
  exact le_of_sq_le_sq hTot_sq (div_nonneg (mul_nonneg hTC hG2) hbz_pos.le)

/-! ### Exact axial stress disk integral of `comparison 3` -/

theorem axialStressColumn_comp_disc {b : ℝ → ℝ} (T : ℝ) (hb : ContDiff ℝ 4 b)
    (hpos : ∀ z, 0 < b z) (z : ℝ) :
    ∫ y in Metric.ball (0 : Transverse) (b z),
        ((stress 1 (compPressure b T (sectionPoint y z))
          (fderiv ℝ (compVelocity b T) (sectionPoint y z)))
          (EuclideanSpace.single 2 1)).ofLp 2 =
      Real.pi * T - 2 * Real.pi * b z * iota (deriv b z) := by
  have hbz_pos : 0 < b z := hpos z
  have hbz : b z ≠ 0 := hbz_pos.ne'
  let α₀ := (2 * evalZ b T compS0 z -
      2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z -
      evalZ b T compPC0 z - 2 * iota (deriv b z) + T / b z) / b z
  let α₂ := (2 * evalZ b T compS2 z - evalZ b T compPC2 z) / b z
  have hIntegrand : ∀ y : Transverse,
      ((stress 1 (compPressure b T (sectionPoint y z))
        (fderiv ℝ (compVelocity b T) (sectionPoint y z)))
        (EuclideanSpace.single 2 1)).ofLp 2 =
        α₀ + α₂ * (‖y‖ ^ 2 / b z ^ 2) := by
    intro y
    have hy2 : sectionPoint y z 0 ^ 2 + sectionPoint y z 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sectionPoint, Real.norm_eq_abs, sq_abs]
    have hAxz : sectionPoint y z 2 = z := by simp [sectionPoint]
    have hSingle : ∀ j k : Fin 3,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : Cartesian →L[ℝ] ℝ)
          (EuclideanSpace.single j (1 : ℝ)) = if j = k then 1 else 0 := by
      intro j k
      change (EuclideanSpace.single j (1 : ℝ) : Cartesian).ofLp k = _
      simp [PiLp.single_apply, eq_comm]
    have hA22 : (fderiv ℝ (compVelocity b T) (sectionPoint y z) (EuclideanSpace.single 2 1)).ofLp 2 =
        evalZ b T compS0 z / b z + evalZ b T compS2 z / b z ^ 3 * ‖y‖ ^ 2 := by
      rw [fderiv_compVelocity T hb hpos (sectionPoint y z)]
      dsimp only [compVelocityDeriv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSingle, hAxz, hy2,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp [WithLp.ofLp_toLp]
      ring
    have hAdj : ((ContinuousLinearMap.adjoint (fderiv ℝ (compVelocity b T) (sectionPoint y z)))
        (EuclideanSpace.single 2 1)).ofLp 2 =
        (fderiv ℝ (compVelocity b T) (sectionPoint y z) (EuclideanSpace.single 2 1)).ofLp 2 := by
      rw [adjoint_apply_coord]
      simp
    simp only [stress, strain, PiLp.add_apply, PiLp.smul_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, hAdj, hA22]
    have hSing : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian).ofLp 2 = 1 := by simp
    rw [hSing]
    dsimp only [compPressure, α₀, α₂]
    rw [hAxz, hy2]
    field_simp [hbz]
    ring
  simp_rw [hIntegrand]
  rw [integral_radialEuclideanDisc (fun r => α₀ + α₂ * (r ^ 2 / b z ^ 2)) hbz_pos.le]
  have hInt : ∫ r in (0 : ℝ)..b z, r * (α₀ + α₂ * (r ^ 2 / b z ^ 2)) =
      b z ^ 2 * (α₀ / 2 + α₂ / 4) := by
    have hLin : (fun r : ℝ => r * (α₀ + α₂ * (r ^ 2 / b z ^ 2))) =
        fun r => α₀ * r ^ 1 + (α₂ / b z ^ 2) * r ^ 3 := by
      funext r
      ring
    rw [hLin, intervalIntegral.integral_add
      (((continuous_pow 1).intervalIntegrable _ _).const_mul _)
      (((continuous_pow 3).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    field_simp [hbz]
    ring
  rw [hInt]
  have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hS : evalZ b T compS0 z + (1 / 2) * evalZ b T compS2 z =
      evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z := by
    rw [← hhalf, ← evalZ_scaleE b T z (1 / 2 : ℚ) compS2, ← evalZ_addE]
    exact evalZ_congr_diff compS0_add_half_compS2 b T z
  have hPC : evalZ b T compPC0 z + (1 / 2) * evalZ b T compPC2 z = 0 := by
    rw [← hhalf, ← evalZ_scaleE b T z (1 / 2 : ℚ) compPC2, ← evalZ_addE]
    have heq := congrArg (fun p => evalZ b T p z) compPC0_add_half_compPC2
    simpa [evalZ, evaluate] using heq
  dsimp only [α₀, α₂]
  have hComb : (2 * evalZ b T compS0 z -
      2 * evalZ b T (sectionMean (S05.Prop01ComparisonRecursion.axialStrain (comparison 3))) z -
      evalZ b T compPC0 z - 2 * iota (deriv b z) + T / b z) / b z / 2 +
      (2 * evalZ b T compS2 z - evalZ b T compPC2 z) / b z / 4 =
      (T / b z - 2 * iota (deriv b z)) / (2 * b z) := by
    linear_combination (1 / b z) * hS - (1 / (2 * b z)) * hPC
  calc
    2 * Real.pi * (b z ^ 2 * _)
        = 2 * Real.pi * (b z ^ 2 * ((T / b z - 2 * iota (deriv b z)) / (2 * b z))) := by
            rw [hComb]
    _ = Real.pi * T - 2 * Real.pi * b z * iota (deriv b z) := by
            field_simp [hbz]

end

end DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities