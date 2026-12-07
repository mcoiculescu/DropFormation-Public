import DropFormation.Manuscript.AppE.Lemma01ExteriorMaterial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Pointwise exterior material rates

Each weight-`j` material equation has a fixed bound on a box of normalized
jets. The closure estimates up to order four imply bounds on that box
uniformly in the small parameter and the initial minimum height.
-/

namespace DropFormation.Manuscript.AppE.Lemma01ExteriorJetBound

open Set Lemma01ExteriorMaterial

private def readJet (v : Fin 5 → ℝ) (i : ℕ) : ℝ :=
  v ⟨i % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def materialSize (v : (Fin 5 → ℝ) × (Fin 5 → ℝ)) : ℝ :=
  let q := materialJet (v.1 0) (readJet v.2) (readJet v.1)
  |q 1| + |q 2| + |q 3| + |q 4|

private theorem continuous_materialSize : Continuous materialSize := by
  unfold materialSize
  simp only [materialJet, Lemma01Material.remainder, readJet]
  fun_prop

private theorem abs_materialJet_le_size (v : (Fin 5 → ℝ) × (Fin 5 → ℝ))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    |materialJet (v.1 0) (readJet v.2) (readJet v.1) j| ≤ materialSize v := by
  let q := materialJet (v.1 0) (readJet v.2) (readJet v.1)
  change |q j| ≤ |q 1| + |q 2| + |q 3| + |q 4|
  interval_cases j <;> linarith only [abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 3), abs_nonneg (q 4)]

private theorem abs_div_pow_le {x ε U : ℝ} (hε : 0 < ε) (i : ℕ)
    (h : |x| ≤ U * ε ^ i) : |x / ε ^ i| ≤ U := by
  rw [abs_div, abs_of_nonneg (pow_nonneg hε.le i)]
  exact (div_le_iff₀ (pow_pos hε i)).mpr h

private theorem exists_materialJet_bound {U : ℝ} (hU : (3 / 2 : ℝ) ≤ U) :
    ∃ P > (0 : ℝ), ∀ (ε θ : ℝ) (E a : ℕ → ℝ), 0 < ε → |θ| ≤ 3 / 2 →
      (∀ i : ℕ, i ≤ 4 → |E i| ≤ U * ε ^ i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 → |a i| ≤ U * ε ^ i) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |materialJet θ E a j| ≤ P * ε ^ j := by
  let J : Set (Fin 5 → ℝ) := Set.pi univ (fun _ => Icc (-U) U)
  have hJ : IsCompact J := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := (hJ.prod hJ).bddAbove_image continuous_materialSize.continuousOn
  let P := max B 1
  refine ⟨P, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro ε θ E a hε hθ hE ha j hj₁ hj₄
  let x : Fin 5 → ℝ := fun i => if i.val = 0 then θ else a i.val / ε ^ i.val
  let y : Fin 5 → ℝ := fun i => E i.val / ε ^ i.val
  have hx : x ∈ J := by
    intro i _
    apply abs_le.mp
    by_cases hi : i.val = 0
    · simpa only [x, hi, ite_true] using hθ.trans hU
    · have hi₁ : 1 ≤ i.val := by omega
      have hi₄ : i.val ≤ 4 := Nat.le_of_lt_succ i.isLt
      simpa only [x, hi, ite_false] using abs_div_pow_le hε i.val (ha i.val hi₁ hi₄)
  have hy : y ∈ J := by
    intro i _
    apply abs_le.mp
    have hi₄ : i.val ≤ 4 := Nat.le_of_lt_succ i.isLt
    exact abs_div_pow_le hε i.val (hE i.val hi₄)
  have hθx : x 0 = θ := by simp [x]
  have hEy (i : ℕ) (hi : i ≤ 4) : ε ^ i * readJet y i = E i := by
    have hi₅ : i < 5 := by omega
    simp only [readJet, y, Nat.mod_eq_of_lt hi₅, mul_div_cancel₀ _ (pow_ne_zero _ hε.ne')]
  have hax (i : ℕ) (hi₁ : 1 ≤ i) (hi₄ : i ≤ 4) : ε ^ i * readJet x i = a i := by
    have hi₅ : i < 5 := by omega
    have hi₀ : i ≠ 0 := by omega
    simp only [readJet, x, Nat.mod_eq_of_lt hi₅, hi₀, ite_false,
      mul_div_cancel₀ _ (pow_ne_zero _ hε.ne')]
  have hSize : materialSize (x, y) ≤ B :=
    hB (mem_image_of_mem materialSize (show (x, y) ∈ J ×ˢ J from ⟨hx, hy⟩))
  have hNorm : |materialJet θ (readJet y) (readJet x) j| ≤ P := by
    have h := (abs_materialJet_le_size (x, y) hj₁ hj₄).trans (hSize.trans (le_max_left B (1 : ℝ)))
    change |materialJet (x 0) (readJet y) (readJet x) j| ≤ P at h
    rwa [hθx] at h
  have hWeight := materialJet_weight ε θ (readJet y) (readJet x) j hj₁ hj₄
  have hScaled :
      materialJet θ (fun i => ε ^ i * readJet y i) (fun i => ε ^ i * readJet x i) j =
        materialJet θ E a j :=
    materialJet_congr θ j hj₁ hj₄ hEy hax
  rw [hScaled] at hWeight
  rw [hWeight, abs_mul, abs_of_nonneg (pow_nonneg hε.le j), mul_comm (ε ^ j)]
  exact mul_le_mul_of_nonneg_right hNorm (pow_nonneg hε.le j)

private theorem forcing_le_power {C Cσ w ε α E : ℝ} {j : ℕ}
    (hC : 0 ≤ C) (hCσ : 1 ≤ Cσ) (hε : 0 < ε) (hw : 0 ≤ w)
    (hw₁ : w ≤ 1) (hwε : w ≤ Cσ * ε) (hα : 0 ≤ α) (hj : j ≤ 4)
    (hE : |E| ≤ C * w ^ min (2 + (j : ℝ)) (4 + α)) :
    |E| ≤ (C * Cσ ^ 4) * ε ^ j := by
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hGrade : (j : ℝ) ≤ min (2 + (j : ℝ)) (4 + α) :=
    le_min (by linarith) (by linarith only [hα, hj'])
  have hPow : w ^ min (2 + (j : ℝ)) (4 + α) ≤ w ^ j := by
    rw [← Real.rpow_natCast w j]
    exact Real.rpow_le_rpow_of_exponent_ge' hw hw₁ (by positivity) hGrade
  have hScaled : w ^ j ≤ Cσ ^ 4 * ε ^ j := by
    calc
      _ ≤ (Cσ * ε) ^ j := pow_le_pow_left₀ hw hwε j
      _ = Cσ ^ j * ε ^ j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCσ hj) (pow_nonneg hε.le _)
  calc
    |E| ≤ C * w ^ min (2 + (j : ℝ)) (4 + α) := hE
    _ ≤ C * (Cσ ^ 4 * ε ^ j) := mul_le_mul_of_nonneg_left (hPow.trans hScaled) hC
    _ = (C * Cσ ^ 4) * ε ^ j := by rw [mul_assoc]

/-- The exterior material-rate constant uses the provisional global jet
target and the graded closure coefficient from F.4. -/
theorem exists_exterior_material_bound {B C Cσ α : ℝ} (hC : 0 ≤ C) (hCσ : 1 ≤ Cσ)
    (hα : 0 ≤ α) : ∃ P > (0 : ℝ), ∀ (ε w θ : ℝ) (E a : ℕ → ℝ),
      0 < ε → 0 ≤ w → w ≤ 1 → w ≤ Cσ * ε → |θ| ≤ 3 / 2 →
      (∀ i : ℕ, i ≤ 4 → |E i| ≤ C * w ^ min (2 + (i : ℝ)) (4 + α)) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 → |a i| ≤ 2 * B * ε ^ i) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |materialJet θ E a j| ≤ P * ε ^ j := by
  let U := max (3 / 2 : ℝ) (max (2 * B) (C * Cσ ^ 4))
  have hU : (3 / 2 : ℝ) ≤ U := le_max_left _ _
  have hUB : 2 * B ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hUC : C * Cσ ^ 4 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨P, hP, hBound⟩ := exists_materialJet_bound hU
  refine ⟨P, hP, ?_⟩
  intro ε w θ E a hε hw hw₁ hwε hθ hE ha
  apply hBound ε θ E a hε hθ
  · intro i hi
    exact (forcing_le_power hC hCσ hε hw hw₁ hwε hα hi (hE i hi)).trans
      (mul_le_mul_of_nonneg_right hUC (pow_nonneg hε.le _))
  · intro i hi₁ hi₄
    exact (ha i hi₁ hi₄).trans (mul_le_mul_of_nonneg_right hUB (pow_nonneg hε.le _))

end DropFormation.Manuscript.AppE.Lemma01ExteriorJetBound
