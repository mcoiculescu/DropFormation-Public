import DropFormation.Manuscript.S05.Prop01ComparisonRecursion
import DropFormation.Manuscript.S05.Prop01WeightedMonomials
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted jet identities for Proposition 5.1

The variables in the comparison polynomial are the dimensionless axial jets,
the force ratio, and the reciprocal graph metric factor. Their derivatives
under the radius-weighted axial derivative are `red:jet` in the manuscript.
-/

namespace DropFormation.Manuscript.S05.Prop01JetIdentities

/-- The dimensionless axial jet of order `j`. -/
noncomputable def jet (h : ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  h z ^ (j - 1) * iteratedDeriv j h z

/-- The section force divided by the radius. -/
noncomputable def forceRatio (h : ℝ → ℝ) (T : ℝ) (z : ℝ) : ℝ :=
  T / h z

/-- The reciprocal graph metric factor. -/
noncomputable def inverseSlope (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Real.sqrt (1 + (deriv h z) ^ 2))⁻¹

/-- The radius-weighted axial derivative. -/
noncomputable def D (h f : ℝ → ℝ) (z : ℝ) : ℝ :=
  h z * deriv f z

theorem jet_one (h : ℝ → ℝ) (z : ℝ) : jet h 1 z = deriv h z := by
  simp [jet, iteratedDeriv_one]

theorem jet_two (h : ℝ → ℝ) (z : ℝ) : jet h 2 z = h z * deriv (deriv h) z := by
  calc
    jet h 2 z = h z * iteratedDeriv 2 h z := by simp [jet]
    _ = _ := by rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]

/-- Differentiating an axial jet uses one further derivative of the height. -/
theorem differentiableAt_jet {h : ℝ → ℝ} {z : ℝ} {j : ℕ}
    (hh : DifferentiableAt ℝ h z) (hd : DifferentiableAt ℝ (iteratedDeriv j h) z) :
    DifferentiableAt ℝ (jet h j) z := by
  exact ((hh.hasDerivAt.fun_pow (j - 1)).fun_mul hd.hasDerivAt).differentiableAt

/-- The radius-weighted derivative of an axial jet. -/
theorem D_jet {h : ℝ → ℝ} {z : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hh : DifferentiableAt ℝ h z) (hd : DifferentiableAt ℝ (iteratedDeriv j h) z) :
    D h (jet h j) z =
      ((j - 1 : ℕ) : ℝ) * jet h 1 z * jet h j z + jet h (j + 1) z := by
  cases j with
  | zero => exact (by norm_num at hj : False).elim
  | succ n =>
    have hNext : HasDerivAt (iteratedDeriv (n + 1) h) (iteratedDeriv (n + 1 + 1) h z) z :=
      hd.hasDerivAt.congr_deriv (congrFun (iteratedDeriv_succ (n := n + 1) (f := h)) z).symm
    have hJet : HasDerivAt (jet h (n + 1))
        ((n : ℝ) * h z ^ (n - 1) * deriv h z * iteratedDeriv (n + 1) h z +
          h z ^ n * iteratedDeriv (n + 1 + 1) h z) z :=
      (hh.hasDerivAt.fun_pow n).fun_mul hNext
    rw [D, hJet.deriv, jet_one]
    change
      h z * ((n : ℝ) * h z ^ (n - 1) * deriv h z * iteratedDeriv (n + 1) h z +
        h z ^ n * iteratedDeriv (n + 1 + 1) h z) =
      (n : ℝ) * deriv h z * (h z ^ n * iteratedDeriv (n + 1) h z) +
        h z ^ (n + 1) * iteratedDeriv (n + 1 + 1) h z
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

theorem hasDerivAt_forceRatio {h : ℝ → ℝ} {z : ℝ} (T : ℝ)
    (hh : DifferentiableAt ℝ h z) (hne : h z ≠ 0) :
    HasDerivAt (forceRatio h T) (-(T * deriv h z) / (h z) ^ 2) z := by
  change HasDerivAt (fun y => T / h y) (-(T * deriv h z) / (h z) ^ 2) z
  simpa only [zero_mul, zero_sub] using!
    (hasDerivAt_const z T).fun_div hh.hasDerivAt hne

theorem differentiableAt_forceRatio {h : ℝ → ℝ} {z : ℝ} (T : ℝ)
    (hh : DifferentiableAt ℝ h z) (hne : h z ≠ 0) :
    DifferentiableAt ℝ (forceRatio h T) z :=
  (hasDerivAt_forceRatio T hh hne).differentiableAt

/-- The section force is constant in the axial variable. -/
theorem D_forceRatio {h : ℝ → ℝ} {z : ℝ} (T : ℝ)
    (hh : DifferentiableAt ℝ h z) (hne : h z ≠ 0) :
    D h (forceRatio h T) z = -jet h 1 z * forceRatio h T z := by
  rw [D, (hasDerivAt_forceRatio T hh hne).deriv, jet_one, forceRatio]
  field_simp [hne]

theorem hasDerivAt_inverseSlope {h : ℝ → ℝ} {z : ℝ}
    (hh : DifferentiableAt ℝ (deriv h) z) :
    HasDerivAt (inverseSlope h)
      (-(deriv h z * deriv (deriv h) z) * inverseSlope h z ^ 3) z := by
  let w := fun x => Real.sqrt (1 + (deriv h x) ^ 2)
  have hs : 0 < 1 + (deriv h z) ^ 2 := by positivity
  have hw : w z ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsD : HasDerivAt (fun x => 1 + (deriv h x) ^ 2)
      (2 * deriv h z * deriv (deriv h) z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hh.hasDerivAt.fun_pow 2).const_add 1
  have hwD : HasDerivAt w (deriv h z * deriv (deriv h) z / w z) z := by
    refine (hsD.sqrt hs.ne').congr_deriv ?_
    change (2 * deriv h z * deriv (deriv h) z) / (2 * w z) =
      deriv h z * deriv (deriv h) z / w z
    field_simp [hw]
  refine (hwD.fun_inv hw).congr_deriv ?_
  change -(deriv h z * deriv (deriv h) z / w z) / (w z) ^ 2 =
    -(deriv h z * deriv (deriv h) z) * (w z)⁻¹ ^ 3
  field_simp [hw]

theorem differentiableAt_inverseSlope {h : ℝ → ℝ} {z : ℝ}
    (hh : DifferentiableAt ℝ (deriv h) z) :
    DifferentiableAt ℝ (inverseSlope h) z :=
  (hasDerivAt_inverseSlope hh).differentiableAt

/-- The radius-weighted derivative of the reciprocal graph metric factor. -/
theorem D_inverseSlope {h : ℝ → ℝ} {z : ℝ}
    (hh : DifferentiableAt ℝ (deriv h) z) :
    D h (inverseSlope h) z = -jet h 1 z * jet h 2 z * inverseSlope h z ^ 3 := by
  rw [D, (hasDerivAt_inverseSlope hh).deriv, jet_one, jet_two]
  ring

theorem abs_inverseSlope_le_one (h : ℝ → ℝ) (z : ℝ) : |inverseSlope h z| ≤ 1 := by
  have hw : (1 : ℝ) ≤ Real.sqrt (1 + (deriv h z) ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (deriv h z)))
  rw [inverseSlope, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ hw

end DropFormation.Manuscript.S05.Prop01JetIdentities

/-!
# Graded products and local increments in Proposition 5.1

Products of jet factors retain their total weight up to the saturation
exponent. A bound on one further radius-weighted derivative gives the
Hölder increment on the concentric half-interval.
-/

open Set

namespace DropFormation.Manuscript.S05.Prop01GradedProducts

private theorem min_add_le_min_add_min {u v ν : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hν : 0 ≤ ν) :
    min (u + v) ν ≤ min u ν + min v ν := by
  rcases le_total u ν with huν | hνu
  · rw [min_eq_left huν]
    rcases le_total v ν with hvν | hνv
    · rw [min_eq_left hvν]
      exact min_le_left _ _
    · rw [min_eq_right hνv]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hu)
  · rw [min_eq_right hνu]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hν))

/-- A jet monomial of total weight `L.sum` has the saturated pointwise bound. -/
theorem abs_jet_product_le {ν s : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {a : ℕ → ℝ} {L : List ℕ} (hA : ∀ j ∈ L, |a j| ≤ s ^ (min (j : ℝ) ν)) :
    |(L.map a).prod| ≤ s ^ (min (L.sum : ℝ) ν) := by
  induction L with
  | nil =>
      simp [min_eq_left hν]
  | cons j L ih =>
      have hj := hA j List.mem_cons_self
      have hL := ih (fun k hk => hA k (List.mem_cons_of_mem _ hk))
      rw [List.map_cons, List.prod_cons, abs_mul, List.sum_cons, Nat.cast_add]
      calc
        |a j| * |(L.map a).prod| ≤ s ^ (min (j : ℝ) ν) * s ^ (min (L.sum : ℝ) ν) :=
          mul_le_mul hj hL (abs_nonneg _) (Real.rpow_nonneg hs _)
        _ = s ^ (min (j : ℝ) ν + min (L.sum : ℝ) ν) :=
          (Real.rpow_add_of_nonneg hs (le_min (Nat.cast_nonneg _) hν)
            (le_min (Nat.cast_nonneg _) hν)).symm
        _ ≤ s ^ (min ((j : ℝ) + (L.sum : ℝ)) ν) :=
          Real.rpow_le_rpow_of_exponent_ge' hs hs1 (le_min (by positivity) hν)
            (min_add_le_min_add_min (Nat.cast_nonneg _) (Nat.cast_nonneg _) hν)

/-- One further radius-weighted derivative controls the Hölder modulus on
the concentric half-interval. The full interval contains the entire segment
joining both evaluation points. -/
theorem abs_increment_le_rpow {f g h : ℝ → ℝ} {z₀ h₀ M α x y : ℝ}
    (hh₀ : 0 < h₀) (hM : 0 ≤ M) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : x ∈ Icc (z₀ - h₀ / 2) (z₀ + h₀ / 2))
    (hy : y ∈ Icc (z₀ - h₀ / 2) (z₀ + h₀ / 2))
    (hDeriv : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), HasDerivAt f (g z / h z) z)
    (hRadius : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), h₀ / 2 ≤ h z)
    (hBound : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), |g z| ≤ M) :
    |f x - f y| ≤ 2 * M * (|x - y| / h₀) ^ α := by
  let I := Icc (z₀ - h₀ / 2) (z₀ + h₀ / 2)
  have hSub : I ⊆ Ioo (z₀ - h₀) (z₀ + h₀) := by
    intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hD (z : ℝ) (hz : z ∈ I) : HasDerivWithinAt f (g z / h z) I z :=
    (hDeriv z (hSub hz)).hasDerivWithinAt
  have hSlope (z : ℝ) (hz : z ∈ I) : ‖g z / h z‖ ≤ 2 * M / h₀ := by
    have hHalf := half_pos hh₀
    have hh := hRadius z (hSub hz)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hHalf.trans_le hh)]
    calc
      |g z| / h z ≤ M / h z :=
        div_le_div_of_nonneg_right (hBound z (hSub hz)) (hHalf.trans_le hh).le
      _ ≤ M / (h₀ / 2) := div_le_div_of_nonneg_left hM hHalf hh
      _ = 2 * M / h₀ := by ring
  have hConvex : Convex ℝ I := convex_Icc _ _
  have hLip := hConvex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hSlope hy hx
  have habs : |x - y| ≤ h₀ :=
    abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hGap : |x - y| / h₀ ≤ 1 :=
    (div_le_iff₀ hh₀).2 (by simpa only [one_mul] using habs)
  have hPower : |x - y| / h₀ ≤ (|x - y| / h₀) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hh₀.le) hGap hα hα1
  calc
    |f x - f y| ≤ (2 * M / h₀) * |x - y| := by
      simpa only [Real.norm_eq_abs] using hLip
    _ = 2 * M * (|x - y| / h₀) := by ring
    _ ≤ 2 * M * (|x - y| / h₀) ^ α :=
      mul_le_mul_of_nonneg_left hPower (mul_nonneg (by norm_num) hM)

end DropFormation.Manuscript.S05.Prop01GradedProducts

/-!
# The finite jet scale in Proposition 5.1

The scale is the largest of the normalized jet powers with indices
between one and the stated derivative order. The slope bound also makes
the radius at the centre a valid lower scale throughout its interval.
-/

open Set

namespace DropFormation.Manuscript.S05.Prop01JetScale

/-- The scale `s_{ν,k}` of the manuscript, with value zero at order zero. -/
noncomputable def jetScale (ν : ℝ) (k : ℕ) (a : ℕ → ℝ) : ℝ :=
  ↑((Finset.Icc 1 k).sup fun j => Real.toNNReal (|a j| ^ (1 / min (j : ℝ) ν)))

theorem jetScale_nonneg (ν : ℝ) (k : ℕ) (a : ℕ → ℝ) : 0 ≤ jetScale ν k a :=
  NNReal.coe_nonneg _

theorem jetScale_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (ν : ℝ) (a : ℕ → ℝ) :
    jetScale ν k₁ a ≤ jetScale ν k₂ a := by
  have hsubset : Finset.Icc 1 k₁ ⊆ Finset.Icc 1 k₂ := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁, hj₂.trans hk⟩
  unfold jetScale
  exact NNReal.coe_le_coe.2 (Finset.sup_mono hsubset)

theorem jet_root_le_jetScale {ν : ℝ} {k j : ℕ} {a : ℕ → ℝ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    |a j| ^ (1 / min (j : ℝ) ν) ≤ jetScale ν k a := by
  have hs := Finset.le_sup (s := Finset.Icc 1 k)
    (f := fun i => Real.toNNReal (|a i| ^ (1 / min (i : ℝ) ν)))
    (Finset.mem_Icc.mpr ⟨hj, hjk⟩)
  simpa only [jetScale, Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)] using
    (NNReal.coe_le_coe.2 hs)

/-- At positive derivative order the maximum is attained by one jet. -/
theorem exists_eq_jet_root (ν : ℝ) {k : ℕ} (hk : 1 ≤ k) (a : ℕ → ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ jetScale ν k a = |a j| ^ (1 / min (j : ℝ) ν) := by
  let F (j : ℕ) := Real.toNNReal (|a j| ^ (1 / min (j : ℝ) ν))
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨j, hj, heq⟩ := Finset.sup_mem_of_nonempty (f := F) hne
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  have hval := congrArg (fun r : NNReal => (r : ℝ)) heq
  change ((|a j| ^ (1 / min (j : ℝ) ν)).toNNReal : ℝ) = jetScale ν k a at hval
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)] at hval
  exact ⟨j, hj₁, hj₂, hval.symm⟩

/-- The finite jet maximum bounds each jet by its saturated power. -/
theorem abs_jet_le {ν : ℝ} (hν : 0 < ν) {k j : ℕ} {a : ℕ → ℝ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    |a j| ≤ (jetScale ν k a) ^ (min (j : ℝ) ν) := by
  let q := min (j : ℝ) ν
  have hj₀ : 0 < j := Nat.zero_lt_one.trans_le hj
  have hq : 0 < q := lt_min (by exact_mod_cast hj₀) hν
  change |a j| ≤ (jetScale ν k a) ^ q
  calc
    |a j| = (|a j| ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hq.ne', Real.rpow_one]
    _ ≤ (jetScale ν k a) ^ q :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (jet_root_le_jetScale hj hjk) hq.le

/-- A slope bounded by one half keeps the radius above half its central
value on the interval of one central radius. -/
theorem half_center_le_of_slope {h : ℝ → ℝ} {z₀ h₀ z : ℝ}
    (hh₀ : 0 < h₀) (hCenter : h z₀ = h₀)
    (hz : z ∈ Ioo (z₀ - h₀) (z₀ + h₀))
    (hDeriv : ∀ x ∈ Ioo (z₀ - h₀) (z₀ + h₀), DifferentiableAt ℝ h x)
    (hSlope : ∀ x ∈ Ioo (z₀ - h₀) (z₀ + h₀), |deriv h x| ≤ 1 / 2) :
    h₀ / 2 ≤ h z := by
  have hMid : z₀ ∈ Ioo (z₀ - h₀) (z₀ + h₀) := ⟨by linarith, by linarith⟩
  have hLip := (convex_Ioo (z₀ - h₀) (z₀ + h₀)).norm_image_sub_le_of_norm_deriv_le
    hDeriv (fun x hx => by simpa only [Real.norm_eq_abs] using hSlope x hx) hMid hz
  have habs : |z - z₀| ≤ h₀ :=
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hDiff : |h z - h₀| ≤ (1 / 2 : ℝ) * |z - z₀| := by
    simpa only [Real.norm_eq_abs, hCenter] using hLip
  have hHalf : (0 : ℝ) ≤ 1 / 2 := by linarith
  have hBound := hDiff.trans (mul_le_mul_of_nonneg_left habs hHalf)
  linarith [(abs_le.mp hBound).1]

end DropFormation.Manuscript.S05.Prop01JetScale

/-!
# Iterated weighted differentiation and pointwise bounds

The formal monomial derivative realizes the operator `h ∂z` on physical jets.
The saturated jet bounds control the resulting finite expansion term by term.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S05.Prop01WeightedEvaluation

open Prop01GradedProducts Prop01JetIdentities Prop01WeightedMonomials

/-- Interpret a weighted expansion on the radius and the fixed section force. -/
noncomputable def physicalEval (h : ℝ → ℝ) (T : ℝ) (p : Expansion) (z : ℝ) : ℝ :=
  evaluate (forceRatio h T z) (inverseSlope h z) (fun j => jet h j z) p

/-- The radius-weighted axial derivative iterated on a scalar field. -/
noncomputable def iterateD (h : ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | k + 1, f => D h (iterateD h k f)

/-- The formal expansion after repeated weighted differentiation. -/
def iterateExpansion (p : Expansion) : ℕ → Expansion
  | 0 => p
  | k + 1 => differentiate (iterateExpansion p k)

theorem iterate_valid {n m : ℕ} {p : Expansion} (hm : 1 ≤ m) (hp : Valid n m p) (k : ℕ) :
    Valid (n + k) (m + k) (iterateExpansion p k) := by
  induction k with
  | zero => simpa [iterateExpansion] using hp
  | succ k hk =>
    have hmK : 1 ≤ m + k := by omega
    exact differentiate_valid hmK hk

theorem iterate_exact_weight {n m : ℕ} {p : Expansion} (hm : 1 ≤ m) (hp : Valid n m p)
    (hWeight : ∀ t ∈ p, t.normalPower = 0 ∧ t.jets.sum = n) (k : ℕ) :
    ∀ t ∈ iterateExpansion p k, t.normalPower = 0 ∧ t.jets.sum = n + k := by
  induction k with
  | zero => exact hWeight
  | succ k hk =>
    have hmK : 1 ≤ m + k := by omega
    exact differentiate_exact_weight hmK (iterate_valid hm hp k) hk

/-- The evaluation of a formal derivative is the radius times the ordinary
derivative of the evaluated polynomial. -/
theorem hasDerivAt_physicalEval {n m : ℕ} {h : ℝ → ℝ} {z : ℝ} {p : Expansion}
    (T : ℝ) (hm : 1 ≤ m) (hp : Valid n m p) (hr : h z ≠ 0)
    (hh : ∀ j ≤ m, DifferentiableAt ℝ (iteratedDeriv j h) z) :
    HasDerivAt (physicalEval h T p) (physicalEval h T (differentiate p) z / h z) z := by
  have hh₀ : DifferentiableAt ℝ h z := by
    simpa only [iteratedDeriv_zero] using hh 0 (Nat.zero_le _)
  have hh₁ : DifferentiableAt ℝ (deriv h) z := by
    simpa only [iteratedDeriv_one] using hh 1 hm
  have hθ : HasDerivAt (forceRatio h T) (-jet h 1 z * forceRatio h T z / h z) z := by
    apply (differentiableAt_forceRatio T hh₀ hr).hasDerivAt.congr_deriv
    have he := D_forceRatio T hh₀ hr
    exact (eq_div_iff hr).2 (by simpa [D, mul_comm] using he)
  have hq : HasDerivAt (inverseSlope h)
      (-(jet h 1 z * jet h 2 z) * inverseSlope h z ^ 3 / h z) z := by
    apply (differentiableAt_inverseSlope hh₁).hasDerivAt.congr_deriv
    have he := D_inverseSlope hh₁
    exact (eq_div_iff hr).2 (by simpa [D, mul_comm, neg_mul] using he)
  exact hasDerivAt_evaluate (forceRatio h T) (inverseSlope h) (jet h) hp hθ hq (by
    intro j hj hjm
    apply (differentiableAt_jet hh₀ (hh j hjm)).hasDerivAt.congr_deriv
    have he := D_jet hj hh₀ (hh j hjm)
    exact (eq_div_iff hr).2 (by simpa [D, mul_comm] using he))

/-- The (k)-fold formal derivative represents `iterateD` on the open
interval where the height stays positive and the required jets are smooth. -/
theorem eqOn_iterateD {n m : ℕ} {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {p : Expansion} (T : ℝ) (hm : 1 ≤ m) (hp : Valid n m p) (k : ℕ)
    (hpos : ∀ z ∈ I, h z ≠ 0)
    (hh : ∀ z ∈ I, ∀ j ≤ m + k, DifferentiableAt ℝ (iteratedDeriv j h) z) :
    EqOn (iterateD h k (physicalEval h T p)) (physicalEval h T (iterateExpansion p k)) I := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have hPrev := ih (fun z hz j hj => hh z hz j (by omega))
    intro z hz
    have hHere : iterateD h k (physicalEval h T p) =ᶠ[𝓝 z]
        physicalEval h T (iterateExpansion p k) := by
      filter_upwards [hI.mem_nhds hz] with y hy using hPrev hy
    have hd := hasDerivAt_physicalEval T (by omega) (iterate_valid hm hp k) (hpos z hz)
      (fun j hj => hh z hz j (by omega))
    change h z * deriv (iterateD h k (physicalEval h T p)) z =
      physicalEval h T (differentiate (iterateExpansion p k)) z
    rw [hHere.deriv_eq, hd.deriv, ← mul_div_assoc, mul_div_cancel_left₀ _ (hpos z hz)]

/-- One additional ordinary derivative is realized by the next weighted
expansion after dividing by the height. -/
theorem hasDerivAt_iterateD {n m : ℕ} {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {p : Expansion} (T : ℝ) (hm : 1 ≤ m) (hp : Valid n m p) (k : ℕ)
    (hpos : ∀ z ∈ I, h z ≠ 0)
    (hh : ∀ z ∈ I, ∀ j ≤ m + k, DifferentiableAt ℝ (iteratedDeriv j h) z) {z : ℝ} (hz : z ∈ I) :
    HasDerivAt (iterateD h k (physicalEval h T p))
      (physicalEval h T (iterateExpansion p (k + 1)) z / h z) z := by
  have he := eqOn_iterateD hI T hm hp k hpos hh
  have hx : iterateD h k (physicalEval h T p) =ᶠ[𝓝 z]
      physicalEval h T (iterateExpansion p k) := by
    filter_upwards [hI.mem_nhds hz] with y hy using he hy
  exact (hasDerivAt_physicalEval T (by omega) (iterate_valid hm hp k) (hpos z hz)
    (hh z hz)).congr_of_eventuallyEq hx

/-- Sum of absolute values of the rational polynomial coefficients. -/
noncomputable def coefficientMass (p : Expansion) : ℝ :=
  (p.map fun t => |(t.coeff : ℝ)|).sum

private theorem coefficientMass_nonneg (p : Expansion) : 0 ≤ coefficientMass p := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih => exact add_nonneg (abs_nonneg _) ih

private theorem abs_eval_monomial_le {n m : ℕ} {ν s θ q : ℝ} {a : ℕ → ℝ}
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : |q| ≤ 1)
    (hA : ∀ j, 1 ≤ j → j ≤ m → |a j| ≤ s ^ (min (j : ℝ) ν)) (t : Monomial)
    (hweight : n ≤ t.jets.sum) (hforce : t.forcePower ≤ 1)
    (hj : ∀ j ∈ t.jets, 1 ≤ j ∧ j ≤ m) :
    |t.eval θ q a| ≤ |(t.coeff : ℝ)| * ((1 + |θ|) * s ^ (min (n : ℝ) ν)) := by
  have hθ : |θ ^ t.forcePower| ≤ 1 + |θ| := by
    have h01 : t.forcePower = 0 ∨ t.forcePower = 1 := by omega
    rcases h01 with h | h
    · simpa only [h, pow_zero, abs_one] using le_add_of_nonneg_right (abs_nonneg θ)
    · simpa only [h, pow_one] using le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
  have hq' : |q ^ t.normalPower| ≤ 1 := by
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg q) hq t.normalPower
  have hJets := abs_jet_product_le hν hs hs1 (a := a) (L := t.jets)
    (fun j hmem => hA j (hj j hmem).1 (hj j hmem).2)
  have hPower : s ^ (min (t.jets.sum : ℝ) ν) ≤ s ^ (min (n : ℝ) ν) :=
    Real.rpow_le_rpow_of_exponent_ge' hs hs1 (le_min (Nat.cast_nonneg _) hν)
      (min_le_min_right _ (Nat.cast_le.mpr hweight))
  rw [Monomial.eval, abs_mul, abs_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul hθ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_nonneg zero_le_one (abs_nonneg _))
  calc
    |q ^ t.normalPower| * |(t.jets.map a).prod| ≤ 1 * s ^ (min (n : ℝ) ν) :=
      mul_le_mul hq' (hJets.trans hPower) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The saturated pointwise bound for any valid polynomial evaluated on
graded jets. It is uniform over the force ratio and inverse normal factor. -/
theorem abs_evaluate_le {n m : ℕ} {ν s θ q : ℝ} {a : ℕ → ℝ} {p : Expansion}
    (hp : Valid n m p) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : |q| ≤ 1)
    (hA : ∀ j, 1 ≤ j → j ≤ m → |a j| ≤ s ^ (min (j : ℝ) ν)) :
    |evaluate θ q a p| ≤ coefficientMass p * ((1 + |θ|) * s ^ (min (n : ℝ) ν)) := by
  induction p with
  | nil => simp [evaluate, coefficientMass]
  | cons t p ih =>
    obtain ⟨hw, hf, hj⟩ := hp t (by simp)
    have hTail := ih (fun u hu => hp u (by simp [hu]))
    have hHead := abs_eval_monomial_le (θ := θ) hν hs hs1 hq hA t hw hf hj
    change |t.eval θ q a + evaluate θ q a p| ≤
      (|(t.coeff : ℝ)| + coefficientMass p) * ((1 + |θ|) * s ^ (min (n : ℝ) ν))
    exact (abs_add_le _ _).trans ((add_le_add hHead hTail).trans (le_of_eq (add_mul _ _ _).symm))

/-- A single positive coefficient bound for all derivatives up to a fixed order. -/
noncomputable def coefficientEnvelope (p : Expansion) : ℕ → ℝ
  | 0 => 1 + coefficientMass p
  | k + 1 => max (coefficientEnvelope p k) (coefficientMass (iterateExpansion p (k + 1)))

theorem coefficientEnvelope_pos (p : Expansion) (k : ℕ) : 0 < coefficientEnvelope p k := by
  induction k with
  | zero => exact add_pos_of_pos_of_nonneg zero_lt_one (coefficientMass_nonneg p)
  | succ k hk => exact hk.trans_le (le_max_left _ _)

theorem coefficientMass_le_envelope (p : Expansion) {j k : ℕ} (hj : j ≤ k) :
    coefficientMass (iterateExpansion p j) ≤ coefficientEnvelope p k := by
  induction k with
  | zero =>
    have h : j = 0 := by omega
    subst j
    exact le_add_of_nonneg_left zero_le_one
  | succ k hk =>
    by_cases hs : j = k + 1
    · subst j
      exact le_max_right _ _
    · exact (hk (by omega)).trans (le_max_left _ _)

end DropFormation.Manuscript.S05.Prop01WeightedEvaluation

/-!
# The weight-four correction in Proposition 5.1

The quintic comparison supplies a specific affine-in-force polynomial.
These estimates cover its contribution to the closure and its fourth
weighted derivative's local Hölder increment.
-/

open Set

namespace DropFormation.Manuscript.S05.Prop01WeightedClosure

open Prop01GradedProducts Prop01JetIdentities Prop01JetScale
  Prop01WeightedMonomials Prop01WeightedEvaluation

private def ofComparison (t : Prop01ComparisonRecursion.Term) : Monomial :=
  ⟨t.coeff, t.powers.force, 0, t.powers.jets⟩

/-- The exact weight-four correction from the quintic comparison recurrence. -/
def correctionExpansion : Expansion :=
  (Prop01ComparisonRecursion.homogeneous 4 (Prop01ComparisonRecursion.closure 5)).map ofComparison

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem correctionExpansion_valid : Valid 4 4 correctionExpansion := by
  decide +kernel

theorem correctionExpansion_exact_weight :
    ∀ t ∈ correctionExpansion, t.normalPower = 0 ∧ t.jets.sum = 4 := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  change u ∈ (Prop01ComparisonRecursion.closure 5).filter
    (fun v => v.powers.jets.sum == 4) at hu
  refine ⟨rfl, ?_⟩
  change u.powers.jets.sum = 4
  simpa using (List.mem_filter.mp hu).2

private theorem evaluate_ofComparison (θ q : ℝ) (a : ℕ → ℝ)
    (p : Prop01ComparisonRecursion.Expansion) :
    evaluate θ q a (p.map ofComparison) = Prop01ComparisonRecursion.evaluate 1 θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change (ofComparison t).eval θ q a + evaluate θ q a (p.map ofComparison) =
      t.eval 1 θ a + Prop01ComparisonRecursion.evaluate 1 θ a p
    rw [ih]
    simp [ofComparison, Monomial.eval, Prop01ComparisonRecursion.Term.eval,
      Prop01ComparisonRecursion.Powers.eval]

private theorem secondOrder_expansion :
    Prop01ComparisonRecursion.expectedError₂ =
      [⟨⟨0, 0, [2]⟩, 3 / 4⟩, ⟨⟨0, 1, [2]⟩, 1 / 4⟩,
        ⟨⟨0, 0, [1, 1]⟩, 1 / 4⟩, ⟨⟨0, 1, [1, 1]⟩, -3 / 4⟩] := by
  decide +kernel

/-- The normalized second-order closure printed in the manuscript. -/
theorem evaluate_secondOrder (θ : ℝ) (a : ℕ → ℝ) :
    Prop01ComparisonRecursion.evaluate 1 θ a Prop01ComparisonRecursion.expectedError₂ =
      (1 / 4) * ((3 + θ) * a 2 + (1 - 3 * θ) * a 1 ^ 2) := by
  rw [secondOrder_expansion]
  norm_num [Prop01ComparisonRecursion.evaluate, Prop01ComparisonRecursion.Term.eval,
    Prop01ComparisonRecursion.Powers.eval]
  ring

/-- The evaluated quadratic jet polynomial is `E₂*/h` in physical axial
coordinates. -/
theorem evaluate_secondOrder_physical {h : ℝ → ℝ} {z : ℝ} (T : ℝ) (hz : h z ≠ 0) :
    Prop01ComparisonRecursion.evaluate 1 (forceRatio h T z) (fun j => jet h j z)
        Prop01ComparisonRecursion.expectedError₂ =
      ((3 * h z + T) * h z * iteratedDeriv 2 h z + (h z - 3 * T) * deriv h z ^ 2) /
        (4 * h z) := by
  rw [evaluate_secondOrder, jet_one]
  simp only [jet, Nat.reduceSub, pow_one, forceRatio]
  field_simp [hz]

/-- The normalized quintic comparison closure is the normalized explicit
second-order closure plus the correction expansion. -/
theorem comparison_closure_eq (h : ℝ → ℝ) (T z : ℝ) :
    Prop01ComparisonRecursion.evaluate 1 (forceRatio h T z) (fun j => jet h j z)
        (Prop01ComparisonRecursion.closure 5) =
      (1 / 4) * ((3 + forceRatio h T z) * jet h 2 z +
        (1 - 3 * forceRatio h T z) * jet h 1 z ^ 2) +
      physicalEval h T correctionExpansion z := by
  rw [physicalEval, correctionExpansion, evaluate_ofComparison,
    ← evaluate_secondOrder (forceRatio h T z) (fun j => jet h j z)]
  have he := Prop01ComparisonRecursion.evaluate_quintic_closure
    1 (forceRatio h T z) (fun j => jet h j z)
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- One absolute constant controls the finitely many differentiated
correction polynomials used by the pointwise and increment bounds. -/
noncomputable def correctionConstant : ℝ := coefficientEnvelope correctionExpansion 5

theorem correctionConstant_pos : 0 < correctionConstant :=
  coefficientEnvelope_pos correctionExpansion 5

private theorem abs_expanded_correction_le {h : ℝ → ℝ} {T ν z : ℝ} {j : ℕ}
    (hν : 0 < ν) (hj : j ≤ 5) (hs : jetScale ν 10 (fun k => jet h k z) ≤ 1) :
    |physicalEval h T (iterateExpansion correctionExpansion j) z| ≤
      correctionConstant * ((1 + |forceRatio h T z|) *
        (jetScale ν 10 (fun k => jet h k z)) ^ (min ((4 + j : ℕ) : ℝ) ν)) := by
  let s := jetScale ν 10 (fun k => jet h k z)
  have hs₀ : 0 ≤ s := jetScale_nonneg ν 10 _
  have hP : Valid (4 + j) (4 + j) (iterateExpansion correctionExpansion j) :=
    iterate_valid (by decide) correctionExpansion_valid j
  have hGrade (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ 4 + j) :
      |jet h k z| ≤ s ^ (min (k : ℝ) ν) :=
    abs_jet_le (k := 10) (a := fun i => jet h i z) hν hk (by omega)
  have hBound := abs_evaluate_le (θ := forceRatio h T z)
    hP hν.le hs₀ hs (abs_inverseSlope_le_one h z) hGrade
  exact hBound.trans (mul_le_mul_of_nonneg_right (coefficientMass_le_envelope _ hj)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hs₀ _)))

/-- The polynomial contribution to the pointwise conclusion of Proposition
5.1, including the fifth derivative used for the local increment. -/
theorem abs_weighted_correction_le {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {T ν z : ℝ} {j : ℕ} (hν : 0 < ν) (hj : j ≤ 5) (hz : z ∈ I)
    (hpos : ∀ x ∈ I, h x ≠ 0)
    (hh : ∀ x ∈ I, ∀ k ≤ 9, DifferentiableAt ℝ (iteratedDeriv k h) x)
    (hs : jetScale ν 10 (fun k => jet h k z) ≤ 1) :
    |iterateD h j (physicalEval h T correctionExpansion) z| ≤
      correctionConstant * ((1 + |forceRatio h T z|) *
        (jetScale ν 10 (fun k => jet h k z)) ^ (min ((4 + j : ℕ) : ℝ) ν)) := by
  have he := eqOn_iterateD hI T (by decide) correctionExpansion_valid j hpos
    (fun x hx k hk => hh x hx k (by omega))
  rw [he hz]
  exact abs_expanded_correction_le hν hj hs

/-- The local increment of the fourth weighted derivative of the correction.
`B` is any upper bound for the slab's quantity `(1+|T/h|) s_{ν,10}^ν`. -/
theorem abs_weighted_correction_increment {h : ℝ → ℝ} {T ν α z₀ h₀ x y B : ℝ}
    (hν₄ : 4 < ν) (hν₅ : ν < 5) (hα : 0 < α) (hα₁ : α < 1)
    (hh₀ : 0 < h₀) (hCenter : h z₀ = h₀) (hB₀ : 0 ≤ B)
    (hx : x ∈ Icc (z₀ - h₀ / 2) (z₀ + h₀ / 2))
    (hy : y ∈ Icc (z₀ - h₀ / 2) (z₀ + h₀ / 2))
    (hh : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), ∀ k ≤ 9,
      DifferentiableAt ℝ (iteratedDeriv k h) z)
    (hs : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀),
      jetScale ν 10 (fun k => jet h k z) ≤ 1 / 2)
    (hB : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), (1 + |forceRatio h T z|) *
      (jetScale ν 10 (fun k => jet h k z)) ^ ν ≤ B) :
    |iterateD h 4 (physicalEval h T correctionExpansion) x -
      iterateD h 4 (physicalEval h T correctionExpansion) y| ≤
        2 * correctionConstant * B * (|x - y| / h₀) ^ α := by
  let I := Ioo (z₀ - h₀) (z₀ + h₀)
  have hν : 0 < ν := by linarith
  have hRadius (z : ℝ) (hz : z ∈ I) : h₀ / 2 ≤ h z := by
    apply half_center_le_of_slope hh₀ hCenter hz
    · intro y hy
      simpa only [iteratedDeriv_zero] using hh y hy 0 (by decide)
    · intro y hy
      have hSlope : |jet h 1 y| ≤ jetScale ν 10 (fun k => jet h k y) := by
        simpa [min_eq_left (show (1 : ℝ) ≤ ν by linarith), Real.rpow_one] using
          (abs_jet_le hν (a := fun k => jet h k y) (j := 1) (k := 10) (by decide) (by decide))
      rw [← jet_one]
      exact hSlope.trans (hs y hy)
  have hpos (z : ℝ) (hz : z ∈ I) : h z ≠ 0 :=
    ((half_pos hh₀).trans_le (hRadius z hz)).ne'
  have hDeriv (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (iterateD h 4 (physicalEval h T correctionExpansion))
        (physicalEval h T (iterateExpansion correctionExpansion 5) z / h z) z :=
    hasDerivAt_iterateD isOpen_Ioo T (by decide) correctionExpansion_valid 4 hpos
      (fun x hx k hk => hh x hx k (by omega)) hz
  have hBound (z : ℝ) (hz : z ∈ I) :
      |physicalEval h T (iterateExpansion correctionExpansion 5) z| ≤ correctionConstant * B := by
    have hMax : min ((4 + 5 : ℕ) : ℝ) ν = ν := min_eq_right (by norm_num; linarith)
    have hW := abs_expanded_correction_le hν (j := 5) (T := T) (by decide)
      ((hs z hz).trans (by norm_num))
    rw [hMax] at hW
    exact hW.trans (mul_le_mul_of_nonneg_left (hB z hz) correctionConstant_pos.le)
  have hInc := abs_increment_le_rpow hh₀ (mul_nonneg correctionConstant_pos.le hB₀)
    hα.le hα₁.le hx hy hDeriv hRadius hBound
  calc
    _ ≤ 2 * (correctionConstant * B) * (|x - y| / h₀) ^ α := hInc
    _ = _ := by ring

end DropFormation.Manuscript.S05.Prop01WeightedClosure
