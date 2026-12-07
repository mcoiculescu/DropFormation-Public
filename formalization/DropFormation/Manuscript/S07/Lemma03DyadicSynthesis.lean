import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S07.Lemma03DyadicSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reconstructing Hölder profiles from summable dyadic jets

Geometric majorants give uniform convergence of derivatives. The scale-dependent
increment estimate gives the highest derivative its fractional Hölder bound.
-/

open Filter
open scoped BigOperators ENNReal ContDiff

namespace DropFormation.Manuscript.S07.Lemma03DyadicSynthesis

open Lemma03DyadicSum

/-- An absolutely summable dyadic reconstruction inherits the Hölder
increment bound from its scale-dependent block increments. -/
theorem norm_tsum_sub_le_of_dyadic_increment {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {u v : ℕ → E} {α d B : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hu : Summable (fun n => ‖u n‖))
    (hv : Summable (fun n => ‖v n‖))
    (hinc : ∀ n, ‖u n - v n‖ ≤ B * (((2 : ℝ) ^ (-α)) ^ n *
      min 1 ((2 : ℝ) ^ n * d))) :
    ‖(∑' n, u n) - (∑' n, v n)‖ ≤
      B * (((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) +
        (1 - (2 : ℝ) ^ (-α))⁻¹) * d ^ α := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  let H : ℕ → ℝ := fun n => q ^ n * min 1 ((2 : ℝ) ^ n * d)
  have hH : Summable H := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_geometric_of_lt_one hq₀ hq₁)
    · exact mul_nonneg (pow_nonneg hq₀ n) (le_min zero_le_one (mul_nonneg (by positivity) hd))
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (min_le_left 1 ((2 : ℝ) ^ n * d)) (pow_nonneg hq₀ n)
  have hBH : Summable (fun n => B * H n) := hH.mul_left B
  have hdiff : Summable (fun n => ‖u n - v n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hinc hBH
  rw [← hu.of_norm.tsum_sub hv.of_norm]
  calc
    _ ≤ ∑' n, ‖u n - v n‖ := norm_tsum_le_tsum_norm hdiff
    _ ≤ ∑' n, B * H n := hdiff.tsum_le_tsum hinc hBH
    _ = B * (∑' n, H n) := tsum_mul_left
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tsum_dyadic_min_le_rpow hα hα₁ hd) hB

/-- Uniform summable majorants on the derivatives permit termwise
differentiation through order `k`. -/
theorem contDiff_tsum_iteratedDeriv_of_uniform_majorants {k : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ k (f n))
    {W : ℕ → ℕ → ℝ} (hW : ∀ j ≤ k, Summable (W j))
    (hjet : ∀ j ≤ k, ∀ n x, ‖iteratedDeriv j (f n) x‖ ≤ W j n) :
    ContDiff ℝ k (fun x => ∑' n, f n x) ∧
      ∀ j ≤ k, iteratedDeriv j (fun x => ∑' n, f n x) =
        fun x => ∑' n, iteratedDeriv j (f n) x := by
  let S (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, f n x
  let J (j : ℕ) (x : ℝ) : ℝ := ∑' n, iteratedDeriv j (f n) x
  have hS (N : ℕ) : ContDiff ℝ k (S N) :=
    ContDiff.sum (s := Finset.range N) (fun n _ => hf n)
  have hSJ (j : ℕ) (hj : j ≤ k) (N : ℕ) (x : ℝ) :
      iteratedDeriv j (S N) x = ∑ n ∈ Finset.range N, iteratedDeriv j (f n) x := by
    apply iteratedDeriv_fun_sum
    exact fun n _ => ((hf n).of_le (by exact_mod_cast hj)).contDiffAt
  have hlim (j : ℕ) (hj : j ≤ k) :
      TendstoUniformly (fun N => iteratedDeriv j (S N)) (J j) atTop := by
    have hfunctions : (fun N => iteratedDeriv j (S N)) =
        fun N x => ∑ n ∈ Finset.range N, iteratedDeriv j (f n) x :=
      funext fun N => funext (hSJ j hj N)
    rw [hfunctions]
    exact tendstoUniformly_tsum_nat (hW j hj) (hjet j hj)
  obtain ⟨hcont, hJ⟩ := contDiff_iteratedDeriv_of_tendstoUniformly_jets hS hlim
  have hzero : J 0 = fun x => ∑' n, f n x := by simp only [J, iteratedDeriv_zero]
  rw [hzero] at hcont hJ
  exact ⟨hcont, hJ⟩

/-- Absolute dyadic jet bounds and the two-scale increment bound make the
reconstructed profile Hölder, with a norm proportional to the block bound. -/
theorem holderEDist_tsum_le_of_dyadic_jets {L α B : ℝ} {k : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) (hB : 0 ≤ B) (u : ℕ → AddCircle L → ℝ)
    (hu : ∀ n, ContDiff ℝ k (liftCircle L (u n)))
    (hjet : ∀ j ≤ k, ∀ n x, ‖circleJet L j (u n) x‖ ≤ B * ((2 : ℝ) ^ (-α)) ^ n)
    (hinc : ∀ n x y, ‖circleJet L k (u n) x - circleJet L k (u n) y‖ ≤
      B * (((2 : ℝ) ^ (-α)) ^ n * min 1 ((2 : ℝ) ^ n *
        dist (x : AddCircle L) (y : AddCircle L)))) :
    ContDiff ℝ k (liftCircle L (fun x => ∑' n, u n x)) ∧
      holderEDist L k α (fun x => ∑' n, u n x) 0 ≤ ENNReal.ofReal
        (B * (((k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-α))⁻¹ +
          ((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) +
          (1 - (2 : ℝ) ^ (-α))⁻¹)) := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  let r : ℝ := (2 : ℝ) ^ (1 - α)
  let G : ℝ := (1 - q)⁻¹
  let H : ℝ := r / (r - 1) + G
  let J (j : ℕ) (x : ℝ) := ∑' n, circleJet L j (u n) x
  let f : AddCircle L → ℝ := fun x => ∑' n, u n x
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα₁)
  have hG : 0 ≤ G := inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)
  have hH : 0 ≤ H := add_nonneg
    (div_nonneg (zero_le_one.trans hr.le) (sub_nonneg.mpr hr.le)) hG
  have hgeom : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left B
  have hnorm (j : ℕ) (hj : j ≤ k) (x : ℝ) : Summable (fun n => ‖circleJet L j (u n) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hjet j hj n x) hgeom
  have hu' : ContDiff ℝ k (fun x => ∑' n, liftCircle L (u n) x) ∧
      ∀ j ≤ k, iteratedDeriv j (fun x => ∑' n, liftCircle L (u n) x) = J j :=
    contDiff_tsum_iteratedDeriv_of_uniform_majorants hu
      (W := fun _ n => B * q ^ n) (fun _ _ => hgeom) hjet
  have hcont : ContDiff ℝ k (liftCircle L f) := hu'.1
  have hJs (j : ℕ) (hj : j ≤ k) : iteratedDeriv j (liftCircle L f) = J j := hu'.2 j hj
  have hJets (j : ℕ) (hj : j ≤ k) (x : ℝ) : circleJet L j f x = J j x :=
    congrFun (hJs j hj) x
  have hsup (j : ℕ) (hj : j ≤ k) (x : ℝ) : ‖circleJet L j f x‖ ≤ B * G := by
    rw [hJets j hj]
    calc
      _ ≤ ∑' n, ‖circleJet L j (u n) x‖ := norm_tsum_le_tsum_norm (hnorm j hj x)
      _ ≤ ∑' n, B * q ^ n := (hnorm j hj x).tsum_le_tsum (fun n => hjet j hj n x) hgeom
      _ = _ := by simp only [tsum_mul_left, G, tsum_geometric_of_lt_one hq₀ hq₁]
  have hinc' (x y : ℝ) : ‖circleJet L k f x - circleJet L k f y‖ ≤
      B * H * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    rw [hJets k le_rfl, hJets k le_rfl]
    exact norm_tsum_sub_le_of_dyadic_increment hα hα₁ dist_nonneg hB
      (hnorm k le_rfl x) (hnorm k le_rfl y) (fun n => hinc n x y)
  refine ⟨hcont, ?_⟩
  have hsupEDist : holderJetEDist L k f 0 ≤ ENNReal.ofReal (((k : ℝ) + 1) * (B * G)) := by
    unfold holderJetEDist
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal (B * G) := by
        apply Finset.sum_le_sum
        intro j hj
        apply iSup_le
        intro x
        rw [circleJet_zero, edist_dist, dist_zero_right]
        exact ENNReal.ofReal_le_ofReal (hsup j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hB hG)]
        simp [nsmul_eq_mul]
  have hincEDist : holderIncrementEDist L k α f 0 ≤ ENNReal.ofReal (B * H) := by
    unfold holderIncrementEDist
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α :=
      Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    change edist (circleJet L k f x - circleJet L k f y)
      (circleJet L k 0 x - circleJet L k 0 y) /
      ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤ _
    rw [circleJet_zero, circleJet_zero, sub_zero, edist_dist, dist_zero_right,
      ← ENNReal.ofReal_div_of_pos hd]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd).mpr (hinc' x y))
  calc
    _ ≤ ENNReal.ofReal (((k : ℝ) + 1) * (B * G)) + ENNReal.ofReal (B * H) :=
      add_le_add hsupEDist hincEDist
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hB hH)]
      congr 1
      dsimp [G, H, q, r]
      ring

/-- Uniform derivative and increment estimates on the dyadic pieces give
the classical Hölder estimates of their sum on the real line. -/
theorem line_holder_tsum_of_dyadic_jets {α B : ℝ} {k : ℕ} (hα : 0 < α) (hα₁ : α < 1)
    (hB : 0 ≤ B) (u : ℕ → ℝ → ℝ) (hu : ∀ n, ContDiff ℝ k (u n))
    (hjet : ∀ j ≤ k, ∀ n x, ‖iteratedDeriv j (u n) x‖ ≤ B * ((2 : ℝ) ^ (-α)) ^ n)
    (hinc : ∀ n x y, ‖iteratedDeriv k (u n) x - iteratedDeriv k (u n) y‖ ≤
      B * (((2 : ℝ) ^ (-α)) ^ n * min 1 ((2 : ℝ) ^ n * |x - y|))) :
    ContDiff ℝ k (fun x => ∑' n, u n x) ∧
      (∀ j ≤ k, ∀ x : ℝ, ‖iteratedDeriv j (fun y => ∑' n, u n y) x‖ ≤
        B * (1 - (2 : ℝ) ^ (-α))⁻¹) ∧
      ∀ x y : ℝ, ‖iteratedDeriv k (fun z => ∑' n, u n z) x -
          iteratedDeriv k (fun z => ∑' n, u n z) y‖ ≤
        B * (((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) +
          (1 - (2 : ℝ) ^ (-α))⁻¹) * |x - y| ^ α := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hgeom : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left B
  have hnorm (j : ℕ) (hj : j ≤ k) (x : ℝ) : Summable (fun n => ‖iteratedDeriv j (u n) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hjet j hj n x) hgeom
  obtain ⟨hcont, hs⟩ := contDiff_tsum_iteratedDeriv_of_uniform_majorants hu
    (W := fun _ n => B * q ^ n) (fun _ _ => hgeom) hjet
  refine ⟨hcont, ?_, ?_⟩
  · intro j hj x
    rw [hs j hj]
    calc
      _ ≤ ∑' n, ‖iteratedDeriv j (u n) x‖ := norm_tsum_le_tsum_norm (hnorm j hj x)
      _ ≤ ∑' n, B * q ^ n := (hnorm j hj x).tsum_le_tsum (fun n => hjet j hj n x) hgeom
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  · intro x y
    rw [hs k le_rfl]
    exact norm_tsum_sub_le_of_dyadic_increment hα hα₁ (abs_nonneg _) hB
      (hnorm k le_rfl x) (hnorm k le_rfl y) (fun n => hinc n x y)

/-- On a circle the increment of a periodic differentiable function has both
its uniform bound and its mean-value bound at the quotient distance. -/
theorem norm_sub_le_min_of_periodic_deriv {L A D : ℝ} {u : ℝ → ℝ}
    (hu : Function.Periodic u L) (hdu : Differentiable ℝ u)
    (hA : ∀ z, ‖u z‖ ≤ A) (hD : ∀ z, ‖deriv u z‖ ≤ D) (x y : ℝ) :
    ‖u x - u y‖ ≤
      min (2 * A) (D * dist (x : AddCircle L) (y : AddCircle L)) := by
  apply le_min
  · calc
      _ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ A + A := add_le_add (hA _) (hA _)
      _ = _ := by ring
  · let n := round (L⁻¹ * (x - y))
    have hdist : dist (x : AddCircle L) (y : AddCircle L) = ‖x - (y + n • L)‖ := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.norm_eq_abs]
      rw [zsmul_eq_mul, sub_add_eq_sub_sub]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := u) (fun z _ => hdu z) (fun z _ => hD z)
      convex_univ (Set.mem_univ (y + n • L)) (Set.mem_univ x)
    rw [hu.zsmul n y, ← hdist] at hmv
    exact hmv

end DropFormation.Manuscript.S07.Lemma03DyadicSynthesis
