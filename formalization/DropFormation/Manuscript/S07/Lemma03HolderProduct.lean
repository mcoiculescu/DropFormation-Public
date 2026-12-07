import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Basic

/-!
# Pointwise multiplication, interpolation, and periodic partitions of unity

Provides:
1. Jet bounds from `HolderProfile` and `LittleHolder` norms;
2. Continuous bilinear pointwise multiplication on `HolderProfile` and `LittleHolder`,
   with the sharp Leibniz norm bound isolating the top derivative of the second factor;
3. Three-line MVT interpolation bounding `‖∂^{k+1} u‖_{C^0}` by `ε ‖u‖_{k+1,α} + C_ε ‖u‖_{k,α}`;
4. Smooth periodic partitions of unity on `AddCircle L` with arbitrarily small support diameter.
-/

open Filter Set
open scoped BigOperators ENNReal ContDiff Topology

namespace DropFormation.Manuscript.S07.Lemma03HolderProduct

open Prop01AxialDerivative

noncomputable section

variable {L α : ℝ} {k : ℕ}

/-! ### Jet bounds from `HolderProfile` norms -/

theorem holderEDist_toReal_eq_norm (f : HolderProfile L k α) :
    (holderEDist L k α f.val 0).toReal = ‖f‖ := rfl

theorem abs_circleJet_le_norm (f : HolderProfile L k α) {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    |circleJet L j f.val z| ≤ ‖f‖ := by
  have h1 : edist (circleJet L j f.val z) 0 ≤ holderEDist L k α f.val 0 := by
    calc
      edist (circleJet L j f.val z) 0
          = edist (circleJet L j f.val z) (circleJet L j 0 z) := by rw [circleJet_zero]
      _ ≤ ⨆ w : ℝ, edist (circleJet L j f.val w) (circleJet L j 0 w) :=
          le_iSup (fun w : ℝ ↦ edist (circleJet L j f.val w) (circleJet L j 0 w)) z
      _ ≤ holderJetEDist L k f.val 0 := by
          unfold holderJetEDist
          exact Finset.single_le_sum
            (f := fun i ↦ ⨆ w : ℝ, edist (circleJet L i f.val w) (circleJet L i 0 w))
            (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ holderEDist L k α f.val 0 := le_self_add
  have h2 := ENNReal.toReal_mono f.property.2 h1
  rwa [edist_zero_right, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2

theorem abs_circleJet_sub_le_norm (f : HolderProfile L k α) (x y : ℝ) :
    |circleJet L k f.val x - circleJet L k f.val y| ≤
      ‖f‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  by_cases hxy : (x : AddCircle L) = (y : AddCircle L)
  · have hq : ∃ m : ℤ, x = y + m • L := by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (QuotientAddGroup.eq_iff_sub_mem.mp hxy)
      exact ⟨m, by rw [hm, add_sub_cancel]⟩
    obtain ⟨m, rfl⟩ := hq
    have hper := (circleJet_periodic L k f.val).zsmul m y
    rw [hper, sub_self, abs_zero]
    positivity
  · have hdist : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
    have h1 : edist (circleJet L k f.val x - circleJet L k f.val y) 0 /
        ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
        holderEDist L k α f.val 0 := by
      have hinc : edist (circleJet L k f.val x - circleJet L k f.val y) 0 /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
          holderIncrementEDist L k α f.val 0 := by
        unfold holderIncrementEDist
        refine le_trans ?_ (le_iSup₂_of_le x y le_rfl)
        rw [ite_eq_right hxy]
        change edist (circleJet L k f.val x - circleJet L k f.val y) 0 / _ ≤
          edist (circleJet L k f.val x - circleJet L k f.val y)
            (circleJet L k 0 x - circleJet L k 0 y) / _
        simp only [circleJet_zero, sub_zero, le_rfl]
      exact hinc.trans le_add_self
    have h2 := ENNReal.toReal_mono f.property.2 h1
    have hpowPos : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hdist _
    rw [edist_zero_right, Real.enorm_eq_ofReal_abs, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hpowPos.le] at h2
    exact (div_le_iff₀ hpowPos).mp h2

theorem holderJetEDist_zero_le_of_bounds {f : AddCircle L → ℝ} {M : ℕ → ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hf : ∀ j ≤ k, ∀ z, |circleJet L j f z| ≤ M j) :
    holderJetEDist L k f 0 ≤ ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), M j) := by
  unfold holderJetEDist
  rw [ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ hM j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine iSup_le fun z ↦ ?_
  rw [circleJet_zero, edist_zero_right, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hf j hjk z)

theorem holderIncrementEDist_zero_le_of_bound {f : AddCircle L → ℝ} {H : ℝ}
    (hH : 0 ≤ H)
    (hf : ∀ x y : ℝ, |circleJet L k f x - circleJet L k f y| ≤
      H * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    holderIncrementEDist L k α f 0 ≤ ENNReal.ofReal H := by
  unfold holderIncrementEDist
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  split_ifs with hxy
  · exact zero_le
  · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
    have hpow : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd _
    change edist (circleJet L k f x - circleJet L k f y)
        (circleJet L k 0 x - circleJet L k 0 y) /
        ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤ ENNReal.ofReal H
    simp only [circleJet_zero, sub_zero, edist_zero_right, Real.enorm_eq_ofReal_abs]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpow).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hf x y)

theorem holderEDist_zero_le_of_bounds {f : AddCircle L → ℝ} {M : ℕ → ℝ} {H : ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H)
    (hjet : ∀ j ≤ k, ∀ z, |circleJet L j f z| ≤ M j)
    (hinc : ∀ x y : ℝ, |circleJet L k f x - circleJet L k f y| ≤
      H * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    holderEDist L k α f 0 ≤ ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), M j) + H) := by
  have hS : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
    Finset.sum_nonneg fun j hj ↦ hM j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [ENNReal.ofReal_add hS hH]
  exact add_le_add (holderJetEDist_zero_le_of_bounds hM hjet)
    (holderIncrementEDist_zero_le_of_bound hH hinc)

theorem holderProfile_norm_le_of_bounds {f : HolderProfile L k α} {M : ℕ → ℝ} {H : ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H)
    (hjet : ∀ j ≤ k, ∀ z, |circleJet L j f.val z| ≤ M j)
    (hinc : ∀ x y : ℝ, |circleJet L k f.val x - circleJet L k f.val y| ≤
      H * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    ‖f‖ ≤ (∑ j ∈ Finset.range (k + 1), M j) + H := by
  have hS : 0 ≤ (∑ j ∈ Finset.range (k + 1), M j) + H :=
    add_nonneg (Finset.sum_nonneg fun j hj ↦ hM j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hH
  rw [← holderEDist_toReal_eq_norm, ← ENNReal.toReal_ofReal hS]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (holderEDist_zero_le_of_bounds hM hH hjet hinc)

/-! ### Mean-value difference and interpolation on `AddCircle L` -/

private theorem dist_addCircle_le_abs_sub_zsmul (x y : ℝ) (m : ℤ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y - (m : ℝ) * L| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  have hmem : (m • L : ℝ) ∈ (AddSubgroup.zmultiples L : Set ℝ) :=
    AddSubgroup.zsmul_mem_zmultiples L m
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [Real.dist_eq, zsmul_eq_mul, sub_sub]

private theorem abs_circleJet_sub_le_dist {f : AddCircle L → ℝ}
    {j : ℕ} (hf : ContDiff ℝ (j + 1 : ℕ) (liftCircle L f))
    {M : ℝ} (hM : ∀ z, |circleJet L (j + 1) f z| ≤ M) (x y : ℝ) :
    |circleJet L j f x - circleJet L j f y| ≤ M * dist (x : AddCircle L) (y : AddCircle L) := by
  let u := fun z ↦ circleJet L j f z
  have hu : Function.Periodic u L := circleJet_periodic L j f
  have hdiff : Differentiable ℝ u :=
    hf.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
  have hdu : ∀ z, ‖deriv u z‖ ≤ M := fun z ↦ by
    change ‖deriv (iteratedDeriv j (liftCircle L f)) z‖ ≤ M
    rw [← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hM z
  let n : ℤ := round (L⁻¹ * (x - y))
  have hshift : u (y + n • L) = u y := hu.zsmul n y
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := u)
    (fun z _ ↦ hdiff z) (fun z _ ↦ hdu z) convex_univ (mem_univ (y + n • L)) (mem_univ x)
  have hdist : dist (x : AddCircle L) (y : AddCircle L) = ‖x - (y + n • L)‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.norm_eq_abs,
      zsmul_eq_mul, sub_add_eq_sub_sub]
  rw [hshift, Real.norm_eq_abs, ← hdist] at hmv
  exact hmv

private theorem abs_circleJet_sub_le_rpow_of_lt (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : AddCircle L → ℝ} {j : ℕ} (hj : j < k) (hf : ContDiff ℝ k (liftCircle L f))
    {M₀ M₁ : ℝ} (hM₀nn : 0 ≤ M₀) (hM₁nn : 0 ≤ M₁)
    (hM₀ : ∀ z, |circleJet L j f z| ≤ M₀) (hM₁ : ∀ z, |circleJet L (j + 1) f z| ≤ M₁)
    (x y : ℝ) :
    |circleJet L j f x - circleJet L j f y| ≤
      (2 * M₀ + M₁) * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  let d := dist (x : AddCircle L) (y : AddCircle L)
  have hd : 0 ≤ d := dist_nonneg
  by_cases hd1 : d ≤ 1
  · have hmv := abs_circleJet_sub_le_dist (hf.of_le (by exact_mod_cast hj)) hM₁ x y
    have hpow : d ≤ d ^ α := by
      rcases eq_or_lt_of_le hd with hd0 | hpos
      · rw [← hd0]
        exact Real.rpow_nonneg le_rfl _
      · have hle := Real.rpow_le_rpow_of_exponent_ge hpos hd1 hα₁
        simpa only [Real.rpow_one] using hle
    calc
      |circleJet L j f x - circleJet L j f y| ≤ M₁ * d := hmv
      _ ≤ M₁ * d ^ α := mul_le_mul_of_nonneg_left hpow hM₁nn
      _ ≤ (2 * M₀ + M₁) * d ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd _)
  · push Not at hd1
    have hpow : 1 ≤ d ^ α := Real.one_le_rpow hd1.le hα₀
    calc
      |circleJet L j f x - circleJet L j f y|
          ≤ |circleJet L j f x| + |circleJet L j f y| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hM₀ x) (hM₀ y)
      _ = (2 * M₀) * 1 := by ring
      _ ≤ (2 * M₀) * d ^ α := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ (2 * M₀ + M₁) * d ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd _)

/-- **Three-line MVT interpolation**: on `HolderProfile L (k + 1) α`, the sup norm of the
`(k + 1)`-th derivative is bounded by `r^α ‖u‖ + (2/r) sup |∂^k u|`. -/
theorem abs_top_circleJet_le_interp (hα₀ : 0 ≤ α)
    (u : HolderProfile L (k + 1) α) {r : ℝ} (hr : 0 < r)
    {M : ℝ} (hM : ∀ z, |circleJet L k u.val z| ≤ M) (z : ℝ) :
    |circleJet L (k + 1) u.val z| ≤ r ^ α * ‖u‖ + (2 / r) * M := by
  have hDiff : ∀ x ∈ Set.Ioo z (z + r),
      HasDerivAt (circleJet L k u.val) (circleJet L (k + 1) u.val x) x := by
    intro x _
    have hD : DifferentiableAt ℝ (circleJet L k u.val) x :=
      u.property.1.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) x
    change HasDerivAt (iteratedDeriv k (liftCircle L u.val))
      (iteratedDeriv (k + 1) (liftCircle L u.val) x) x
    rw [iteratedDeriv_succ]
    exact hD.hasDerivAt
  have hCont : ContinuousOn (circleJet L k u.val) (Set.Icc z (z + r)) :=
    ((u.property.1.of_le (by exact_mod_cast Nat.le_succ k)).continuous_iteratedDeriv' k).continuousOn
  obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope (circleJet L k u.val)
    (circleJet L (k + 1) u.val) (by linarith : z < z + r) hCont hDiff
  have hξ_bd : |circleJet L (k + 1) u.val ξ| ≤ (2 / r) * M := by
    rw [hMVT, abs_div, show z + r - z = r by ring, abs_of_pos hr]
    calc
      |circleJet L k u.val (z + r) - circleJet L k u.val z| / r
          ≤ (|circleJet L k u.val (z + r)| + |circleJet L k u.val z|) / r := by
            gcongr; exact abs_sub _ _
      _ ≤ (M + M) / r := by gcongr <;> exact hM _
      _ = (2 / r) * M := by ring
  have hInc : |circleJet L (k + 1) u.val z - circleJet L (k + 1) u.val ξ| ≤ r ^ α * ‖u‖ := by
    have hd : dist (z : AddCircle L) (ξ : AddCircle L) ≤ r := by
      refine (dist_addCircle_le_abs_sub_zsmul z ξ 0).trans ?_
      simp only [Int.cast_zero, zero_mul, sub_zero]
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2]
    have hpow : dist (z : AddCircle L) (ξ : AddCircle L) ^ α ≤ r ^ α :=
      Real.rpow_le_rpow dist_nonneg hd hα₀
    have hsub := abs_circleJet_sub_le_norm u z ξ
    calc
      |circleJet L (k + 1) u.val z - circleJet L (k + 1) u.val ξ|
          ≤ ‖u‖ * dist (z : AddCircle L) (ξ : AddCircle L) ^ α := hsub
      _ ≤ ‖u‖ * r ^ α := mul_le_mul_of_nonneg_left hpow (norm_nonneg u)
      _ = r ^ α * ‖u‖ := mul_comm _ _
  calc
    |circleJet L (k + 1) u.val z|
        = |(circleJet L (k + 1) u.val z - circleJet L (k + 1) u.val ξ) +
            circleJet L (k + 1) u.val ξ| := by ring_nf
    _ ≤ |circleJet L (k + 1) u.val z - circleJet L (k + 1) u.val ξ| +
          |circleJet L (k + 1) u.val ξ| := abs_add_le _ _
    _ ≤ r ^ α * ‖u‖ + (2 / r) * M := add_le_add hInc hξ_bd

theorem exists_interp_top_circleJet_le (hL : 0 < L) (hα : 0 < α) (hα₁ : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (u : LittleHolder L (k + 1) α) (z : ℝ),
      |circleJet L (k + 1) u.val.val z| ≤ ε * ‖u‖ + C * ‖lowerAxialOrder hL hα.le hα₁ u‖ := by
  let r : ℝ := ε ^ (1 / α)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  have hrα : r ^ α = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  refine ⟨2 / r, by positivity, fun u z ↦ ?_⟩
  have hM : ∀ w, |circleJet L k u.val.val w| ≤ ‖lowerAxialOrder hL hα.le hα₁ u‖ := fun w ↦ by
    change |circleJet L k (lowerAxialOrder hL hα.le hα₁ u).val.val w| ≤ _
    exact abs_circleJet_le_norm (lowerAxialOrder hL hα.le hα₁ u).val le_rfl w
  have hu_norm : ‖u.val‖ = ‖u‖ := rfl
  have hres := abs_top_circleJet_le_interp hα.le u.val hr hM z
  rwa [hrα, hu_norm] at hres

/-! ### Pointwise multiplication on `HolderProfile` and `LittleHolder` -/

theorem circleJet_mul {f g : AddCircle L → ℝ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g))
    {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    circleJet L j (f * g) z =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * circleJet L i f z * circleJet L (j - i) g z := by
  change iteratedDeriv j (liftCircle L f * liftCircle L g) z = _
  have hfj : ContDiffAt ℝ j (liftCircle L f) z := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have hgj : ContDiffAt ℝ j (liftCircle L g) z := (hg.of_le (by exact_mod_cast hj)).contDiffAt
  exact iteratedDeriv_mul hfj hgj

private theorem product_holder_inc_le {f g : ℝ → ℝ} {Mf Mg Hf Hg : ℝ}
    (hMf : 0 ≤ Mf) (hHf : 0 ≤ Hf)
    (hf_bd : ∀ z, |f z| ≤ Mf) (hg_bd : ∀ z, |g z| ≤ Mg)
    (hf_inc : ∀ x y : ℝ, |f x - f y| ≤ Hf * dist (x : AddCircle L) (y : AddCircle L) ^ α)
    (hg_inc : ∀ x y : ℝ, |g x - g y| ≤ Hg * dist (x : AddCircle L) (y : AddCircle L) ^ α)
    (x y : ℝ) :
    |f x * g x - f y * g y| ≤
      (Mf * Hg + Hf * Mg) * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hsplit]
  calc
    |f x * (g x - g y) + (f x - f y) * g y|
        ≤ |f x| * |g x - g y| + |f x - f y| * |g y| :=
          (abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ Mf * (Hg * dist (x : AddCircle L) (y : AddCircle L) ^ α) +
          (Hf * dist (x : AddCircle L) (y : AddCircle L) ^ α) * Mg := by
          gcongr
          · exact hf_bd x
          · exact hg_inc x y
          · exact hf_inc x y
          · exact hg_bd y
    _ = (Mf * Hg + Hf * Mg) * dist (x : AddCircle L) (y : AddCircle L) ^ α := by ring

private def incBound {k : ℕ} (M : ℕ → ℝ) (H : ℝ) (i : ℕ) : ℝ :=
  if i < k then 2 * M i + M (i + 1) else H

private theorem incBound_nonneg {k : ℕ} {M : ℕ → ℝ} {H : ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H) {i : ℕ} (hi : i ≤ k) :
    0 ≤ incBound (k := k) M H i := by
  unfold incBound
  split_ifs with h
  · have h1 : 0 ≤ M i := hM i hi
    have h2 : 0 ≤ M (i + 1) := hM (i + 1) h
    exact add_nonneg (mul_nonneg zero_le_two h1) h2
  · exact hH

theorem holderEDist_mul_le (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f g : AddCircle L → ℝ}
    (hf : ContDiff ℝ k (liftCircle L f)) (hg : ContDiff ℝ k (liftCircle L g))
    {Mf Mg : ℕ → ℝ} {Hf Hg : ℝ}
    (hMf_nn : ∀ j ≤ k, 0 ≤ Mf j) (hMg_nn : ∀ j ≤ k, 0 ≤ Mg j)
    (hHf_nn : 0 ≤ Hf) (hHg_nn : 0 ≤ Hg)
    (hMf : ∀ j ≤ k, ∀ z, |circleJet L j f z| ≤ Mf j)
    (hMg : ∀ j ≤ k, ∀ z, |circleJet L j g z| ≤ Mg j)
    (hHf : ∀ x y : ℝ, |circleJet L k f x - circleJet L k f y| ≤
      Hf * dist (x : AddCircle L) (y : AddCircle L) ^ α)
    (hHg : ∀ x y : ℝ, |circleJet L k g x - circleJet L k g y| ≤
      Hg * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    holderEDist L k α (f * g) 0 ≤ ENNReal.ofReal
      ((∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Mg (j - i)) +
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (Mf i * incBound (k := k) Mg Hg (k - i) + incBound (k := k) Mf Hf i * Mg (k - i))) := by
  let M : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Mg (j - i)
  let H : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
    (Mf i * incBound (k := k) Mg Hg (k - i) + incBound (k := k) Mf Hf i * Mg (k - i))
  have hM_nn : ∀ j ≤ k, 0 ≤ M j := fun j hj ↦ Finset.sum_nonneg fun i hi ↦ by
    have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
    have hjk : j - i ≤ k := (Nat.sub_le j i).trans hj
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf_nn i hik)) (hMg_nn (j - i) hjk)
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : k - i ≤ k := Nat.sub_le k i
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (mul_nonneg (hMf_nn i hik) (incBound_nonneg hMg_nn hHg_nn hki))
      (mul_nonneg (incBound_nonneg hMf_nn hHf_nn hik) (hMg_nn (k - i) hki)))
  have hjet : ∀ j ≤ k, ∀ z, |circleJet L j (f * g) z| ≤ M j := by
    intro j hj z
    rw [circleJet_mul hf hg hj z]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
    have hjk : j - i ≤ k := (Nat.sub_le j i).trans hj
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf i hik z) (Nat.cast_nonneg _))
      (hMg (j - i) hjk z) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMf_nn i hik))
  have hinc_f : ∀ i ≤ k, ∀ x y : ℝ,
      |circleJet L i f x - circleJet L i f y| ≤
        incBound (k := k) Mf Hf i * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    intro i hi x y
    unfold incBound
    rcases lt_or_eq_of_le hi with hlt | heq
    · rw [ite_eq_left hlt]
      exact abs_circleJet_sub_le_rpow_of_lt hα₀ hα₁ hlt hf (hMf_nn i hi) (hMf_nn (i + 1) hlt)
        (hMf i hi) (hMf (i + 1) hlt) x y
    · subst heq
      rw [ite_eq_right (lt_irrefl i)]
      exact hHf x y
  have hinc_g : ∀ m ≤ k, ∀ x y : ℝ,
      |circleJet L m g x - circleJet L m g y| ≤
        incBound (k := k) Mg Hg m * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    intro m hm x y
    unfold incBound
    rcases lt_or_eq_of_le hm with hlt | heq
    · rw [ite_eq_left hlt]
      exact abs_circleJet_sub_le_rpow_of_lt hα₀ hα₁ hlt hg (hMg_nn m hm) (hMg_nn (m + 1) hlt)
        (hMg m hm) (hMg (m + 1) hlt) x y
    · subst heq
      rw [ite_eq_right (lt_irrefl m)]
      exact hHg x y
  have hinc : ∀ x y : ℝ, |circleJet L k (f * g) x - circleJet L k (f * g) y| ≤
      H * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    intro x y
    rw [circleJet_mul hf hg le_rfl x, circleJet_mul hf hg le_rfl y, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : k - i ≤ k := Nat.sub_le k i
    have hrw : (k.choose i : ℝ) * circleJet L i f x * circleJet L (k - i) g x -
        (k.choose i : ℝ) * circleJet L i f y * circleJet L (k - i) g y =
        (k.choose i : ℝ) * (circleJet L i f x * circleJet L (k - i) g x -
          circleJet L i f y * circleJet L (k - i) g y) := by ring
    rw [hrw, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact product_holder_inc_le (L := L) (α := α) (hMf_nn i hik)
      (incBound_nonneg hMf_nn hHf_nn hik)
      (hMf i hik) (hMg (k - i) hki) (hinc_f i hik) (hinc_g (k - i) hki) x y
  exact holderEDist_zero_le_of_bounds hM_nn hH_nn hjet hinc

/-- Uniform constant for bounded multiplication in `HolderProfile L k α`. -/
def mulBoundConst (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) +
    6 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)

theorem mulBoundConst_nonneg (k : ℕ) : 0 ≤ mulBoundConst k := by
  unfold mulBoundConst
  positivity

private theorem holderProfileMul_norm_le (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f g : HolderProfile L k α) :
    (holderEDist L k α (f.val * g.val) 0).toReal ≤ mulBoundConst k * ‖f‖ * ‖g‖ := by
  have hb := holderEDist_mul_le (k := k) (α := α) hα₀ hα₁ f.property.1 g.property.1
    (fun _ _ ↦ norm_nonneg f) (fun _ _ ↦ norm_nonneg g) (norm_nonneg f) (norm_nonneg g)
    (fun j hj ↦ abs_circleJet_le_norm f hj) (fun j hj ↦ abs_circleJet_le_norm g hj)
    (abs_circleJet_sub_le_norm f) (abs_circleJet_sub_le_norm g)
  have hinc_le : ∀ i, incBound (k := k) (fun _ ↦ ‖f‖) ‖f‖ i ≤ 3 * ‖f‖ := fun i ↦ by
    unfold incBound; split_ifs <;> linarith [norm_nonneg f]
  have hinc_le_g : ∀ i, incBound (k := k) (fun _ ↦ ‖g‖) ‖g‖ i ≤ 3 * ‖g‖ := fun i ↦ by
    unfold incBound; split_ifs <;> linarith [norm_nonneg g]
  have hRhs : 0 ≤ (∑ j ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖f‖ * ‖g‖) +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (‖f‖ * incBound (k := k) (fun _ ↦ ‖g‖) ‖g‖ (k - i) +
          incBound (k := k) (fun _ ↦ ‖f‖) ‖f‖ i * ‖g‖) := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun i hi ↦ ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (mul_nonneg (norm_nonneg f) (incBound_nonneg (fun _ _ ↦ norm_nonneg g) (norm_nonneg g) (Nat.sub_le k i)))
      (mul_nonneg (incBound_nonneg (fun _ _ ↦ norm_nonneg f) (norm_nonneg f) hik) (norm_nonneg g)))
  calc
    (holderEDist L k α (f.val * g.val) 0).toReal
        ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
          (ENNReal.toReal_ofReal hRhs)
    _ ≤ (∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (‖f‖ * ‖g‖)) +
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (6 * (‖f‖ * ‖g‖)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
          · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_assoc]
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left (hinc_le_g (k - i)) (norm_nonneg f)
            have h2 := mul_le_mul_of_nonneg_right (hinc_le i) (norm_nonneg g)
            linarith
    _ = mulBoundConst k * ‖f‖ * ‖g‖ := by
          simp only [← Finset.sum_mul, mulBoundConst]
          ring

def holderProfileMul (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L k α →L[ℝ] HolderProfile L k α →L[ℝ] HolderProfile L k α :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦
            ⟨f.val * g.val, f.property.1.mul g.property.1, by
              have hb := holderEDist_mul_le (k := k) (α := α) hα₀ hα₁ f.property.1 g.property.1
                (fun _ _ ↦ norm_nonneg f) (fun _ _ ↦ norm_nonneg g) (norm_nonneg f) (norm_nonneg g)
                (fun j hj ↦ abs_circleJet_le_norm f hj) (fun j hj ↦ abs_circleJet_le_norm g hj)
                (abs_circleJet_sub_le_norm f) (abs_circleJet_sub_le_norm g)
              exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb⟩
          map_add' := fun g₁ g₂ ↦ Subtype.ext (funext fun z ↦ mul_add (f.val z) (g₁.val z) (g₂.val z))
          map_smul' := fun c g ↦ Subtype.ext (funext fun z ↦ mul_smul_comm c (f.val z) (g.val z)) }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; funext z
        exact add_mul (f₁.val z) (f₂.val z) (g.val z)
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; funext z
        exact smul_mul_assoc c (f.val z) (g.val z) }
    (mulBoundConst k)
    (fun f g ↦ holderProfileMul_norm_le hα₀ hα₁ f g)

@[simp] theorem holderProfileMul_apply (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f g : HolderProfile L k α) (z : AddCircle L) :
    holderProfileMul hα₀ hα₁ f g z = f z * g z := rfl

/-- Pointwise multiplication as a continuous bilinear map on `LittleHolder L k α`. -/
def littleHolderMul (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LittleHolder L k α →L[ℝ] LittleHolder L k α →L[ℝ] LittleHolder L k α :=
  let prodMap : HolderProfile L k α × HolderProfile L k α → HolderProfile L k α :=
    fun p ↦ holderProfileMul hα₀ hα₁ p.1 p.2
  have hCont : Continuous prodMap := (holderProfileMul hα₀ hα₁).continuous₂
  have hSmooth : MapsTo prodMap (smoothHolderProfiles L k α ×ˢ smoothHolderProfiles L k α)
      (smoothHolderProfiles L k α) := by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val) at hf
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L g.val) at hg
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val * liftCircle L g.val)
    exact hf.mul hg
  have hClos : ∀ (f g : LittleHolder L k α),
      holderProfileMul hα₀ hα₁ f.val g.val ∈ closure (smoothHolderProfiles L k α) := by
    intro f g
    have hp : (f.val, g.val) ∈ closure (smoothHolderProfiles L k α ×ˢ smoothHolderProfiles L k α) := by
      rw [closure_prod_eq]
      exact ⟨f.property, g.property⟩
    exact hSmooth.closure hCont hp
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ⟨holderProfileMul hα₀ hα₁ f.val g.val, hClos f g⟩
          map_add' := fun g₁ g₂ ↦
            Subtype.ext ((holderProfileMul hα₀ hα₁ f.val).map_add g₁.val g₂.val)
          map_smul' := fun c g ↦
            Subtype.ext ((holderProfileMul hα₀ hα₁ f.val).map_smul c g.val) }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; apply Subtype.ext; funext z
        change (f₁ z + f₂ z) * g z = f₁ z * g z + f₂ z * g z
        exact add_mul _ _ _
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; apply Subtype.ext; funext z
        change (c * f z) * g z = c * (f z * g z)
        exact mul_assoc _ _ _ }
    (mulBoundConst k)
    (fun f g ↦ holderProfileMul_norm_le hα₀ hα₁ f.val g.val)

@[simp] theorem littleHolderMul_apply (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f g : LittleHolder L k α) (z : AddCircle L) :
    littleHolderMul hα₀ hα₁ f g z = f z * g z := rfl

/-- Sharp Leibniz norm bound isolating the sup norm of `φ` on the top order of `u`. -/
theorem norm_littleHolderMul_le_sharp (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (φ u : LittleHolder L (k + 1) α) {Mf₀ Mu_top : ℝ}
    (hMf₀nn : 0 ≤ Mf₀) (hMu_top_nn : 0 ≤ Mu_top)
    (hMf₀ : ∀ z, |liftCircle L φ.val.val z| ≤ Mf₀)
    (hMu_top : ∀ z, |circleJet L (k + 1) u.val.val z| ≤ Mu_top) :
    ‖littleHolderMul hα₀ hα₁ φ u‖ ≤
      (2 : ℝ) * Mf₀ * ‖u‖ +
        mulBoundConst (k + 1) * ‖φ‖ * (Mu_top + ‖lowerAxialOrder hL hα₀ hα₁ u‖) := by
  let lo := ‖lowerAxialOrder hL hα₀ hα₁ u‖
  let m₀ := min Mf₀ ‖φ‖
  have hm₀_nn : 0 ≤ m₀ := le_min hMf₀nn (norm_nonneg φ)
  have hlo_nn : 0 ≤ lo := norm_nonneg _
  let Mf : ℕ → ℝ := fun j ↦ if j = 0 then m₀ else ‖φ‖
  let Mg : ℕ → ℝ := fun j ↦ if j ≤ k then lo else Mu_top
  have hMf_nn : ∀ j ≤ k + 1, 0 ≤ Mf j := fun j _ ↦ by
    dsimp [Mf]; split_ifs
    · exact hm₀_nn
    · exact norm_nonneg φ
  have hMg_nn : ∀ j ≤ k + 1, 0 ≤ Mg j := fun j _ ↦ by
    dsimp [Mg]; split_ifs
    · exact hlo_nn
    · exact hMu_top_nn
  have hMf_bd : ∀ j ≤ k + 1, ∀ z, |circleJet L j φ.val.val z| ≤ Mf j := fun j hj z ↦ by
    dsimp [Mf]
    split_ifs with h0
    · subst h0
      refine le_min ?_ (abs_circleJet_le_norm φ.val hj z)
      simpa [circleJet, iteratedDeriv_zero] using hMf₀ z
    · exact abs_circleJet_le_norm φ.val hj z
  have hMg_bd : ∀ j ≤ k + 1, ∀ z, |circleJet L j u.val.val z| ≤ Mg j := fun j hj z ↦ by
    dsimp [Mg]
    split_ifs with hle
    · exact abs_circleJet_le_norm (lowerAxialOrder hL hα₀ hα₁ u).val hle z
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq; exact hMu_top z
  have hb := holderEDist_mul_le (k := k + 1) (α := α) hα₀ hα₁
    φ.val.property.1 u.val.property.1 hMf_nn hMg_nn (norm_nonneg φ) (norm_nonneg u)
    hMf_bd hMg_bd (abs_circleJet_sub_le_norm φ.val) (abs_circleJet_sub_le_norm u.val)
  have hMf_le : ∀ j, Mf j ≤ ‖φ‖ := fun j ↦ by
    dsimp [Mf]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hMg_le : ∀ m, Mg m ≤ Mu_top + lo := fun m ↦ by
    dsimp [Mg]; split_ifs <;> linarith
  have hinc_f_le : ∀ i, incBound (k := k + 1) Mf ‖φ‖ i ≤ 3 * ‖φ‖ := fun i ↦ by
    unfold incBound; split_ifs
    · linarith [hMf_le i, hMf_le (i + 1)]
    · linarith [norm_nonneg φ]
  have hinc_g_le : ∀ m ≤ k + 1, incBound (k := k + 1) Mg ‖u‖ m ≤
      if m = k + 1 then ‖u‖ else 3 * (Mu_top + lo) := fun m hm ↦ by
    unfold incBound
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [ite_eq_left hlt, ite_eq_right (ne_of_lt hlt)]
      have h1 := hMg_le m
      have h2 := hMg_le (m + 1)
      linarith
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hRhs_nn : 0 ≤ (∑ j ∈ Finset.range (k + 2),
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Mg (j - i)) +
      ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) *
        (Mf i * incBound (k := k + 1) Mg ‖u‖ (k + 1 - i) +
          incBound (k := k + 1) Mf ‖φ‖ i * Mg (k + 1 - i)) := by
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun i hi ↦ ?_)
      (Finset.sum_nonneg fun i hi ↦ ?_)
    · have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hile : i ≤ k + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hjle
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMf_nn i hile))
        (hMg_nn (j - i) ((Nat.sub_le j i).trans hjle))
    · have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki : k + 1 - i ≤ k + 1 := Nat.sub_le (k + 1) i
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (mul_nonneg (hMf_nn i hik) (incBound_nonneg hMg_nn (norm_nonneg u) hki))
        (mul_nonneg (incBound_nonneg hMf_nn (norm_nonneg φ) hik) (hMg_nn (k + 1 - i) hki)))
  change (holderEDist L (k + 1) α (φ.val.val * u.val.val) 0).toReal ≤ _
  have h1 : (holderEDist L (k + 1) α (φ.val.val * u.val.val) 0).toReal ≤
      (∑ j ∈ Finset.range (k + 2),
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Mg (j - i)) +
        ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) *
          (Mf i * incBound (k := k + 1) Mg ‖u‖ (k + 1 - i) +
            incBound (k := k + 1) Mf ‖φ‖ i * Mg (k + 1 - i)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hRhs_nn)
  refine h1.trans ?_
  have hSum1 : (∑ j ∈ Finset.range (k + 2),
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf i * Mg (j - i)) ≤
      (∑ j ∈ Finset.range (k + 2), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
        ‖φ‖ * (Mu_top + lo) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (hMf_le i) (hMg_le (j - i)) (hMg_nn _ ((Nat.sub_le j i).trans hjle))
      (norm_nonneg φ)
  have hSum2 : (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) *
        (Mf i * incBound (k := k + 1) Mg ‖u‖ (k + 1 - i) +
          incBound (k := k + 1) Mf ‖φ‖ i * Mg (k + 1 - i))) ≤
      2 * Mf₀ * ‖u‖ +
        (6 * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) *
          ‖φ‖ * (Mu_top + lo) := by
    have hTerm : ∀ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) *
        (Mf i * incBound (k := k + 1) Mg ‖u‖ (k + 1 - i) +
          incBound (k := k + 1) Mf ‖φ‖ i * Mg (k + 1 - i)) ≤
        (if i = 0 then Mf₀ * ‖u‖ else 0) +
          ((k + 1).choose i : ℝ) * (6 * ‖φ‖ * (Mu_top + lo)) := by
      intro i hi
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hinc_g0 : incBound (k := k + 1) Mg ‖u‖ (k + 1) ≤ ‖u‖ := by
          simpa using hinc_g_le (k + 1) le_rfl
        have hMf0 : Mf 0 ≤ Mf₀ := min_le_left _ _
        have hMg0 : Mg (k + 1) ≤ Mu_top + lo := hMg_le (k + 1)
        calc
          Mf 0 * incBound (k := k + 1) Mg ‖u‖ (k + 1) +
              incBound (k := k + 1) Mf ‖φ‖ 0 * Mg (k + 1)
              ≤ Mf₀ * ‖u‖ + (3 * ‖φ‖) * (Mu_top + lo) :=
                add_le_add
                  (mul_le_mul hMf0 hinc_g0 (incBound_nonneg hMg_nn (norm_nonneg u) le_rfl) hMf₀nn)
                  (mul_le_mul (hinc_f_le 0) hMg0 (hMg_nn (k + 1) le_rfl) (by positivity))
          _ ≤ Mf₀ * ‖u‖ + 6 * ‖φ‖ * (Mu_top + lo) := by
              have : 0 ≤ ‖φ‖ * (Mu_top + lo) := mul_nonneg (norm_nonneg φ) (by positivity)
              linarith
      · simp only [ite_eq_right hi0, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hne : k + 1 - i ≠ k + 1 := by omega
        have hinc_gi : incBound (k := k + 1) Mg ‖u‖ (k + 1 - i) ≤ 3 * (Mu_top + lo) := by
          have := hinc_g_le (k + 1 - i) (Nat.sub_le (k + 1) i)
          rwa [ite_eq_right hne] at this
        have h1' := mul_le_mul (hMf_le i) hinc_gi
          (incBound_nonneg hMg_nn (norm_nonneg u) (Nat.sub_le (k + 1) i)) (norm_nonneg φ)
        have h2' := mul_le_mul (hinc_f_le i) (hMg_le (k + 1 - i))
          (hMg_nn (k + 1 - i) (Nat.sub_le (k + 1) i)) (by positivity)
        linarith
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 2),
            ((if i = 0 then Mf₀ * ‖u‖ else 0) +
              ((k + 1).choose i : ℝ) * (6 * ‖φ‖ * (Mu_top + lo))) := Finset.sum_le_sum hTerm
      _ = (∑ i ∈ Finset.range (k + 2), if i = 0 then Mf₀ * ‖u‖ else 0) +
            ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * (6 * ‖φ‖ * (Mu_top + lo)) :=
          Finset.sum_add_distrib
      _ = Mf₀ * ‖u‖ +
            (6 * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * ‖φ‖ * (Mu_top + lo) := by
          rw [Finset.sum_ite_eq' (Finset.range (k + 2)) 0 (fun _ ↦ Mf₀ * ‖u‖),
            ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos _)), ← Finset.sum_mul,
            show (6 * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * ‖φ‖ * (Mu_top + lo) =
              (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * (6 * ‖φ‖ * (Mu_top + lo)) by ring]
      _ ≤ 2 * Mf₀ * ‖u‖ +
            (6 * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * ‖φ‖ * (Mu_top + lo) := by
          nlinarith [norm_nonneg u]
  calc
    _ ≤ (∑ j ∈ Finset.range (k + 2), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
          ‖φ‖ * (Mu_top + lo) +
        (2 * Mf₀ * ‖u‖ +
          (6 * ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * ‖φ‖ * (Mu_top + lo)) :=
        add_le_add hSum1 hSum2
    _ = 2 * Mf₀ * ‖u‖ + mulBoundConst (k + 1) * ‖φ‖ * (Mu_top + lo) := by
        unfold mulBoundConst; ring

/-! ### Smooth periodic partition of unity on `AddCircle L` -/

private noncomputable def unitBump (s x : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - (x / s) ^ 2))

private theorem unitBump_contDiff (s : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (unitBump s) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const s).pow 2)))

private theorem unitBump_nonneg (s x : ℝ) : 0 ≤ unitBump s x :=
  Real.smoothTransition.nonneg _

private theorem unitBump_one_of_le {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s / 2) :
    unitBump s x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : |x / s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith
  have h2 : (x / s) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (x / s)]
    exact sq_le_sq' (by linarith [abs_nonneg (x / s)]) h1
  linarith

private theorem unitBump_zero_of_le {s x : ℝ} (hs : 0 < s) (hx : s ≤ |x|) :
    unitBump s x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ |x / s| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, one_mul]
    exact hx
  have h2 : (1 : ℝ) ^ 2 ≤ (x / s) ^ 2 := by
    rw [← sq_abs (x / s)]
    exact sq_le_sq' (by linarith) h1
  linarith

private noncomputable def periodicBumpSum (L s c x : ℝ) : ℝ :=
  ∑' m : ℤ, unitBump s (x - c - m * L)

private theorem bump_eq_zero_of_large_int (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c R x : ℝ)
    (hx : x ∈ Ioo (-R) R) {m : ℤ}
    (hm : m ∉ Finset.Icc (-(Int.ceil ((|R| + |c| + s) / L) + 1))
      (Int.ceil ((|R| + |c| + s) / L) + 1)) :
    unitBump s (x - c - m * L) = 0 := by
  let M : ℤ := Int.ceil ((|R| + |c| + s) / L) + 1
  have hm_abs : M < |m| := by
    rw [Finset.mem_Icc] at hm
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, hle⟩
    · rw [abs_of_neg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, by linarith⟩
  have hM_real : (|R| + |c| + s) / L < (M : ℝ) := by
    have hceil := Int.le_ceil ((|R| + |c| + s) / L)
    push_cast [M]
    linarith
  have hm_real : |R| + |c| + s < |(m : ℝ)| * L := by
    have hm1 : (M : ℝ) < |(m : ℝ)| := by exact_mod_cast hm_abs
    exact (div_lt_iff₀ hL).mp (hM_real.trans hm1)
  have hx_abs : |x| < |R| :=
    abs_lt.mpr ⟨by linarith [le_abs_self R, hx.1], hx.2.trans_le (le_abs_self R)⟩
  have hdist : s ≤ |x - c - (m : ℝ) * L| := by
    have h1 : |(m : ℝ) * L| - |x - c| ≤ |(x - c) - (m : ℝ) * L| :=
      (abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_sub_comm])
    have h2 : |x - c| ≤ |x| + |c| := abs_sub _ _
    have h3 : |(m : ℝ) * L| = |(m : ℝ)| * L := by rw [abs_mul, abs_of_pos hL]
    linarith
  exact unitBump_zero_of_le hs hdist

private theorem periodicBumpSum_eq_finset (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ x ∈ Ioo (-R) R,
      periodicBumpSum L s c x = ∑ m ∈ Finset.Icc (-M) M, unitBump s (x - c - m * L) := by
  let M : ℤ := Int.ceil ((|R| + |c| + s) / L) + 1
  have hMnn : 0 ≤ M := by
    have h1 : 0 ≤ (|R| + |c| + s) / L := div_nonneg (by positivity) hL.le
    have h2 : (0 : ℤ) ≤ Int.ceil ((|R| + |c| + s) / L) := Int.ceil_nonneg h1
    omega
  exact ⟨M, hMnn, fun x hx ↦
    tsum_eq_sum fun m hm ↦ bump_eq_zero_of_large_int hL hs c R x hx hm⟩

private theorem periodicBumpSum_periodic (L s c : ℝ) :
    Function.Periodic (periodicBumpSum L s c) L := by
  intro x
  unfold periodicBumpSum
  refine ((Equiv.addRight (1 : ℤ)).tsum_eq
    (fun m : ℤ ↦ unitBump s (x + L - c - (m : ℝ) * L))).symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring

private theorem periodicBumpSum_contDiff (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicBumpSum L s c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨M, _, hEq⟩ := periodicBumpSum_eq_finset hL hs c (|x| + 1)
  have hx_mem : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hEv : periodicBumpSum L s c =ᶠ[𝓝 x]
      fun y ↦ ∑ m ∈ Finset.Icc (-M) M, unitBump s (y - c - (m : ℝ) * L) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact hEq y hy
  have hSum : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y ↦ ∑ m ∈ Finset.Icc (-M) M, unitBump s (y - c - (m : ℝ) * L)) :=
    ContDiff.sum fun m _ ↦ (unitBump_contDiff s).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  exact hSum.contDiffAt.congr_of_eventuallyEq hEv

private theorem periodicBumpSum_nonneg (s c x : ℝ) :
    0 ≤ periodicBumpSum L s c x :=
  tsum_nonneg fun _ ↦ unitBump_nonneg _ _

private theorem periodicBumpSum_ge_term (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c x : ℝ) (m : ℤ) :
    unitBump s (x - c - m * L) ≤ periodicBumpSum L s c x := by
  let M : ℤ := Int.ceil ((|(|x| + 1)| + |c| + s) / L) + 1
  have hx_mem : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hEq : periodicBumpSum L s c x = ∑ n ∈ Finset.Icc (-M) M, unitBump s (x - c - n * L) :=
    tsum_eq_sum fun n hn ↦ bump_eq_zero_of_large_int hL hs c (|x| + 1) x hx_mem hn
  rw [hEq]
  by_cases hm : m ∈ Finset.Icc (-M) M
  · exact Finset.single_le_sum (f := fun n : ℤ ↦ unitBump s (x - c - (n : ℝ) * L))
      (fun _ _ ↦ unitBump_nonneg _ _) hm
  · rw [bump_eq_zero_of_large_int hL hs c (|x| + 1) x hx_mem hm]
    exact Finset.sum_nonneg fun _ _ ↦ unitBump_nonneg _ _

/-- Smooth periodic partition of unity on `AddCircle L` with cell diameter `< δ`. -/
theorem exists_smooth_periodic_partition (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (_ : 0 < N) (center : Fin N → ℝ) (χ : Fin N → LittleHolder L k α),
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (χ i).val.val)) ∧
      (∀ i (x : AddCircle L), 0 ≤ χ i x) ∧
      (∀ (x : AddCircle L), (∑ i, χ i x) = 1) ∧
      (∀ i (x : AddCircle L), χ i x ≠ 0 → dist x (center i : AddCircle L) < δ) := by
  let N : ℕ := Nat.ceil (L / (δ / 2)) + 2
  have hNpos : 0 < N := by positivity
  let s : ℝ := L / (N : ℝ)
  have hs_pos : 0 < s := div_pos hL (Nat.cast_pos.mpr hNpos)
  have hs_lt : s < δ / 2 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have hceil := Nat.le_ceil (L / (δ / 2))
    have h1 : L / (δ / 2) < (N : ℝ) := by
      have : (Nat.ceil (L / (δ / 2)) : ℝ) + 2 = N := by push_cast [N]; rfl
      linarith
    rwa [div_lt_iff₀ (half_pos hδ), mul_comm] at h1
  let center : Fin N → ℝ := fun i ↦ (i : ℝ) * s
  let ψ : Fin N → ℝ → ℝ := fun i x ↦ periodicBumpSum L s (center i) x
  let denom : ℝ → ℝ := fun x ↦ ∑ i : Fin N, ψ i x
  have hdenom_ge_one : ∀ x : ℝ, 1 ≤ denom x := by
    intro x
    let m : ℤ := Int.floor (x / L)
    let y : ℝ := x - (m : ℝ) * L
    have hy₀ : 0 ≤ y := by
      dsimp [y, m]
      have h1 : (m : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
      linarith
    have hyL : y < L := by
      dsimp [y, m]
      have h1 : x < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
      linarith
    let j : ℕ := Nat.floor (y / s)
    have hj_lt : j < N := by
      refine (Nat.floor_lt (div_nonneg hy₀ hs_pos.le)).mpr ?_
      rw [div_lt_iff₀ hs_pos]
      have hNs : (N : ℝ) * s = L := mul_div_cancel₀ L (Nat.cast_pos.mpr hNpos).ne'
      linarith
    have hj_lo : (j : ℝ) * s ≤ y :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg hy₀ hs_pos.le))
    have hj_hi : y < ((j : ℝ) + 1) * s :=
      (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one (y / s))
    by_cases hhalf : y - (j : ℝ) * s ≤ s / 2
    · let i0 : Fin N := ⟨j, hj_lt⟩
      have hb1 : unitBump s (x - center i0 - (m : ℝ) * L) = 1 := by
        refine unitBump_one_of_le hs_pos ?_
        have heq : x - center i0 - (m : ℝ) * L = y - (j : ℝ) * s := by
          dsimp [center, i0, y]; ring
        rw [heq, abs_of_nonneg (sub_nonneg.mpr hj_lo)]
        exact hhalf
      have hψ1 : 1 ≤ ψ i0 x := by
        rw [← hb1]
        exact periodicBumpSum_ge_term hL hs_pos (center i0) x m
      exact hψ1.trans (Finset.single_le_sum (fun i _ ↦ periodicBumpSum_nonneg s (center i) x) (Finset.mem_univ i0))
    · push Not at hhalf
      have hhalf' : ((j : ℝ) + 1) * s - y ≤ s / 2 := by linarith
      by_cases hsucc : j + 1 < N
      · let i1 : Fin N := ⟨j + 1, hsucc⟩
        have hb1 : unitBump s (x - center i1 - (m : ℝ) * L) = 1 := by
          refine unitBump_one_of_le hs_pos ?_
          have heq : x - center i1 - (m : ℝ) * L = -(((j : ℝ) + 1) * s - y) := by
            dsimp [center, i1, y]; push_cast; ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith)]
          exact hhalf'
        have hψ1 : 1 ≤ ψ i1 x := by
          rw [← hb1]; exact periodicBumpSum_ge_term hL hs_pos (center i1) x m
        exact hψ1.trans (Finset.single_le_sum (fun i _ ↦ periodicBumpSum_nonneg s (center i) x) (Finset.mem_univ i1))
      · have hj_eq : j + 1 = N := by omega
        let i0 : Fin N := ⟨0, hNpos⟩
        have hb1 : unitBump s (x - center i0 - ((m + 1 : ℤ) : ℝ) * L) = 1 := by
          refine unitBump_one_of_le hs_pos ?_
          have hNL : (N : ℝ) * s = L := mul_div_cancel₀ L (Nat.cast_pos.mpr hNpos).ne'
          have heq : x - center i0 - ((m + 1 : ℤ) : ℝ) * L = -(((j : ℝ) + 1) * s - y) := by
            have hjN : (j : ℝ) + 1 = N := by exact_mod_cast hj_eq
            dsimp [center, i0, y]; push_cast; rw [hjN, hNL]; ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith)]
          exact hhalf'
        have hψ1 : 1 ≤ ψ i0 x := by
          rw [← hb1]; exact periodicBumpSum_ge_term hL hs_pos (center i0) x (m + 1)
        exact hψ1.trans (Finset.single_le_sum (fun i _ ↦ periodicBumpSum_nonneg s (center i) x) (Finset.mem_univ i0))
  let χ_lift : Fin N → ℝ → ℝ := fun i x ↦ ψ i x / denom x
  have hχ_per : ∀ i, Function.Periodic (χ_lift i) L := fun i x ↦ by
    dsimp [χ_lift, denom, ψ]
    rw [periodicBumpSum_periodic L s (center i) x]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ periodicBumpSum_periodic L s (center j) x
  have hχ_cd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (χ_lift i) := fun i ↦ by
    refine (periodicBumpSum_contDiff hL hs_pos (center i)).div
      (ContDiff.sum fun j _ ↦ periodicBumpSum_contDiff hL hs_pos (center j))
      fun x ↦ (zero_lt_one.trans_le (hdenom_ge_one x)).ne'
  let χ_circle : Fin N → AddCircle L → ℝ := fun i ↦ (hχ_per i).lift
  have hχ_lift_eq : ∀ i, liftCircle L (χ_circle i) = χ_lift i := fun i ↦ by
    funext x; exact (hχ_per i).lift_coe x
  have hχ_circle_cd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (χ_circle i)) := fun i ↦ by
    rw [hχ_lift_eq i]; exact hχ_cd i
  let H : Fin N → HolderProfile L k α := fun i ↦
    HolderProfile.ofContDiffSucc hL hα₀ hα₁ ((hχ_circle_cd i).of_le (by simp))
  have hH_smooth : ∀ i, H i ∈ smoothHolderProfiles L k α := fun i ↦ hχ_circle_cd i
  let χ : Fin N → LittleHolder L k α := fun i ↦ ⟨H i, subset_closure (hH_smooth i)⟩
  have hχ_eval : ∀ i (x : AddCircle L), χ i x = χ_circle i x := fun _ _ ↦ rfl
  refine ⟨N, hNpos, center, χ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hχ_circle_cd i
  · intro i x
    refine Quotient.inductionOn x fun r ↦ ?_
    rw [hχ_eval]
    change 0 ≤ liftCircle L (χ_circle i) r
    rw [hχ_lift_eq i]
    exact div_nonneg (periodicBumpSum_nonneg s (center i) r)
      (zero_le_one.trans (hdenom_ge_one r))
  · intro x
    refine Quotient.inductionOn x fun r ↦ ?_
    simp_rw [hχ_eval]
    change (∑ i : Fin N, liftCircle L (χ_circle i) r) = 1
    simp_rw [hχ_lift_eq]
    dsimp [χ_lift, denom]
    rw [← Finset.sum_div, div_self (zero_lt_one.trans_le (hdenom_ge_one r)).ne']
  · intro i x
    refine Quotient.inductionOn x fun r hr ↦ ?_
    have hr' : χ_lift i r ≠ 0 := by
      rw [hχ_eval] at hr
      change liftCircle L (χ_circle i) r ≠ 0 at hr
      rwa [hχ_lift_eq i] at hr
    have hψ_ne : ψ i r ≠ 0 := by
      intro hz; apply hr'; simp [χ_lift, hz]
    obtain ⟨M, _, hEq⟩ := periodicBumpSum_eq_finset hL hs_pos (center i) (|r| + 1)
    have hr_mem : r ∈ Ioo (-(|r| + 1)) (|r| + 1) := by
      constructor <;> linarith [neg_abs_le r, le_abs_self r]
    have hsum_ne : (∑ m ∈ Finset.Icc (-M) M, unitBump s (r - center i - (m : ℝ) * L)) ≠ 0 := by
      rwa [← hEq r hr_mem]
    obtain ⟨m, _, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hm_lt : |r - center i - (m : ℝ) * L| < s := by
      by_contra hge; push Not at hge
      exact hm_ne (unitBump_zero_of_le hs_pos hge)
    exact (dist_addCircle_le_abs_sub_zsmul r (center i) m).trans_lt (hm_lt.trans (by linarith [hs_lt, hδ]))

end

end DropFormation.Manuscript.S07.Lemma03HolderProduct
