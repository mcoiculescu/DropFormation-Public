import DropFormation.Definitions.LittleHolderLinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Comparing the little Hölder norm with uniform derivative bounds
-/

open scoped ENNReal

namespace DropFormation

variable {L α M : ℝ} {k : ℕ} {f g : AddCircle L → ℝ}

/-- The nearest representative of the second circle point to the first, in the real lift. -/
private theorem nearest_lift_distance (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) =
      ‖x - (y + round (L⁻¹ * (x - y)) • L)‖ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.norm_eq_abs]
  rw [zsmul_eq_mul, sub_add_eq_sub_sub]

private theorem jet_difference_increment_le
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f))
    (hg : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g))
    (hjet : ∀ j ≤ k + 1, ∀ x, |circleJet L j f x - circleJet L j g x| ≤ M)
    (x y : ℝ) :
    ‖(circleJet L k f x - circleJet L k g x) -
      (circleJet L k f y - circleJet L k g y)‖ ≤
        M * dist (x : AddCircle L) (y : AddCircle L) := by
  let u := fun z => circleJet L k f z - circleJet L k g z
  have hu : Function.Periodic u L := by
    intro z
    dsimp only [u]
    rw [circleJet_periodic, circleJet_periodic]
  have hn : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
  have hfk : Differentiable ℝ (circleJet L k f) :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast hn)
  have hgk : Differentiable ℝ (circleJet L k g) :=
    hg.differentiable_iteratedDeriv k (by exact_mod_cast hn)
  have hdu : ∀ z, ‖deriv u z‖ ≤ M := by
    intro z
    dsimp only [u]
    rw [deriv_fun_sub (hfk z) (hgk z)]
    change ‖deriv (iteratedDeriv k (liftCircle L f)) z -
      deriv (iteratedDeriv k (liftCircle L g)) z‖ ≤ M
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hjet (k + 1) le_rfl z
  let n := round (L⁻¹ * (x - y))
  have hshift : u (y + n • L) = u y := hu.zsmul n y
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := u)
    (fun z _ => (hfk z).sub (hgk z)) (fun z _ => hdu z)
    (convex_univ) (Set.mem_univ (y + n • L)) (Set.mem_univ x)
  rw [hshift, ← nearest_lift_distance L x y] at hmv
  exact hmv

/-- Uniform bounds on the differences of the derivatives through order \(k+1\)
bound the \(C^{k,\alpha}\) distance. This estimate is uniform in the period. -/
theorem holderEDist_le_of_jet_bounds
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f))
    (hg : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g))
    (hM : 0 ≤ M)
    (hjet : ∀ j ≤ k + 1, ∀ x, |circleJet L j f x - circleJet L j g x| ≤ M) :
    holderEDist L k α f g ≤ ENNReal.ofReal (((k : ℝ) + 3) * M) := by
  have hsup : holderJetEDist L k f g ≤ ENNReal.ofReal (((k : ℝ) + 1) * M) := by
    unfold holderJetEDist
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal M := by
        apply Finset.sum_le_sum
        intro j hj
        apply iSup_le
        intro z
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hjet j (Finset.mem_range.mp hj).le z)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM)]
        simp [nsmul_eq_mul]
  have hseminorm : holderIncrementEDist L k α f g ≤ ENNReal.ofReal (2 * M) := by
    unfold holderIncrementEDist
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    let d := dist (x : AddCircle L) (y : AddCircle L)
    have hd : 0 < d := dist_pos.mpr hxy
    have hpow : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hpow]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hpow).2
    change |(circleJet L k f x - circleJet L k f y) -
      (circleJet L k g x - circleJet L k g y)| ≤ (2 * M) * d ^ α
    rw [show (circleJet L k f x - circleJet L k f y) -
      (circleJet L k g x - circleJet L k g y) =
      (circleJet L k f x - circleJet L k g x) -
        (circleJet L k f y - circleJet L k g y) by abel]
    by_cases hsmall : d ≤ 1
    · have hle : d ≤ d ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hsmall hα₁
      have hmv := jet_difference_increment_le hf hg hjet x y
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans ((mul_le_mul_of_nonneg_left hle hM).trans
        (mul_le_mul_of_nonneg_right (by linarith) hpow.le))
    · have hlarge : 1 ≤ d ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) hα₀
      calc
        _ ≤ |circleJet L k f x - circleJet L k g x| +
            |circleJet L k f y - circleJet L k g y| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le
            (circleJet L k f x - circleJet L k g x)
            (circleJet L k f y - circleJet L k g y)
        _ ≤ M + M := add_le_add (hjet k (Nat.le_succ k) x) (hjet k (Nat.le_succ k) y)
        _ = (2 * M) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
  calc
    holderEDist L k α f g ≤
        ENNReal.ofReal (((k : ℝ) + 1) * M) + ENNReal.ofReal (2 * M) :=
      add_le_add hsup hseminorm
    _ = ENNReal.ofReal (((k : ℝ) + 3) * M) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A periodic profile with one extra continuous derivative is in the classical
Hölder space. -/
noncomputable def HolderProfile.ofContDiffSucc (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f)) :
    HolderProfile L k α := by
  classical
  refine ⟨f, hf.of_le (by exact_mod_cast Nat.le_succ k), ?_⟩
  have hbounds (j : Fin (k + 2)) : ∃ C : ℝ, ∀ z, ‖circleJet L (j : ℕ) f z‖ ≤ C := by
    have hj : (j : ℕ) ≤ k + 1 := Nat.lt_succ_iff.mp j.isLt
    have hcont : Continuous (circleJet L (j : ℕ) f) :=
      hf.continuous_iteratedDeriv (j : ℕ) (by exact_mod_cast hj)
    obtain ⟨C, hC⟩ :=
      ((circleJet_periodic L (j : ℕ) f).isBounded_of_continuous hL.ne' hcont).exists_norm_le
    exact ⟨C, fun z => hC _ (Set.mem_range_self z)⟩
  choose C hC using hbounds
  let B := ∑ j, max 0 (C j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hjet : ∀ j ≤ k + 1, ∀ z, |circleJet L j f z - circleJet L j 0 z| ≤ B := by
    intro j hj z
    let i : Fin (k + 2) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
    calc
      _ = ‖circleJet L j f z‖ := by simp [Real.norm_eq_abs]
      _ ≤ C i := hC i z
      _ ≤ max 0 (C i) := le_max_right _ _
      _ ≤ B := Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i)
  have hz : ContDiff ℝ (k + 1 : ℕ) (liftCircle L (0 : AddCircle L → ℝ)) :=
    contDiff_const
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (holderEDist_le_of_jet_bounds hα₀ hα₁ hf hz hB hjet)

@[simp] theorem HolderProfile.ofContDiffSucc_val (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f)) :
    (HolderProfile.ofContDiffSucc hL hα₀ hα₁ hf).val = f := rfl

end DropFormation
