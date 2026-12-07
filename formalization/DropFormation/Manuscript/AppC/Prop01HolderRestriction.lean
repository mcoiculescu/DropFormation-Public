import DropFormation.Definitions.LineHolder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hölder restriction to the interval in Proposition C.1(c)

Constant extension at the endpoints realizes the interval Hölder norm
inside the line space. The projection onto a closed interval preserves
the supremum and cannot increase the Hölder seminorm.
-/

set_option autoImplicit false

open Set
open scoped BigOperators ContDiff ENNReal

namespace DropFormation.Manuscript.AppC.Prop01HolderRestriction

noncomputable section

/-- The supremum norm and Hölder seminorm over the closed interval. -/
def intervalHolderENorm (a b σ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ x : Icc a b, ENNReal.ofReal |f x|) +
    ⨆ (x : Icc a b) (y : Icc a b),
      if (x : ℝ) = (y : ℝ) then 0 else ENNReal.ofReal (|f x - f y| / |(x : ℝ) - y| ^ σ)

/-- Extend the restriction by its endpoint values. -/
def clampProfile {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => f (projIcc a b hab x)

private theorem abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - projIcc a b hab y| ≤ |x - y| := by
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc hab).dist_le_mul x y

/-- The endpoint extension has exactly the norm of the profile on the interval. -/
theorem lineHolderENorm_clamp {a b σ : ℝ} (hab : a ≤ b) (hσ : 0 ≤ σ) (f : ℝ → ℝ) :
    lineHolderENorm 0 σ (clampProfile hab f) = intervalHolderENorm a b σ f := by
  change ((∑ j ∈ Finset.range 1, lineJetESup j (clampProfile hab f)) +
    lineHolderIncrementESup 0 σ (clampProfile hab f)) = intervalHolderENorm a b σ f
  simp only [lineJetESup, lineHolderIncrementESup, Finset.sum_range_one,
    iteratedDeriv_zero, intervalHolderENorm, clampProfile]
  congr 1
  · apply le_antisymm
    · exact iSup_le fun x : ℝ => le_iSup (fun z : Icc a b => ENNReal.ofReal |f z|) (projIcc a b hab x)
    · apply iSup_le
      intro z
      exact le_iSup_of_le (z : ℝ) (by simp only [projIcc_val, le_refl])
  · apply le_antisymm
    · apply iSup_le
      intro x
      apply iSup_le
      intro y
      by_cases hxy : x = y
      · simp [hxy]
      let p := projIcc a b hab x
      let q := projIcc a b hab y
      refine le_trans ?_ (le_iSup₂_of_le p q le_rfl)
      change (if x = y then 0 else ENNReal.ofReal (|f p - f q| / |x - y| ^ σ)) ≤
        if (p : ℝ) = (q : ℝ) then 0 else ENNReal.ofReal (|f p - f q| / |(p : ℝ) - q| ^ σ)
      by_cases hpq : (p : ℝ) = (q : ℝ)
      · simp [hxy, hpq]
      have hpos : 0 < |(p : ℝ) - q| ^ σ :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hpq)) _
      have hpow : |(p : ℝ) - q| ^ σ ≤ |x - y| ^ σ :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_projIcc_sub_le hab x y) hσ
      simp only [ite_eq_right hxy, ite_eq_right hpq]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (abs_nonneg _) hpos hpow)
    · apply iSup_le
      intro x
      apply iSup_le
      intro y
      exact le_iSup₂_of_le (x : ℝ) (y : ℝ) (by simp only [projIcc_val, le_refl])

private theorem abs_sub_le_of_oneHolder {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : LineHolderProfile 1 σ) (x y : ℝ) :
    |f.onReal x - f.onReal y| ≤ (2 * ‖f‖) * |x - y| ^ σ := by
  have hB : 0 ≤ ‖f‖ := norm_nonneg _
  have h2B : 0 ≤ 2 * ‖f‖ := mul_nonneg (by norm_num) hB
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    exact mul_nonneg h2B (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) _)
  by_cases hsmall : |x - y| ≤ 1
  · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hpow : |x - y| ≤ |x - y| ^ σ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos hsmall hσ₁
    have hf : Differentiable ℝ f.onReal := f.contDiff.differentiable (by simp)
    have hder (z : ℝ) : ‖deriv f.onReal z‖ ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs, iteratedDeriv_one] using
        f.abs_iteratedDeriv_le (j := 1) le_rfl z
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := f.onReal)
      (fun z _ => hf z) (fun z _ => hder z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    have hB' : ‖f‖ ≤ 2 * ‖f‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hB
    calc
      _ ≤ ‖f‖ * |x - y| := by simpa only [Real.norm_eq_abs] using hmv
      _ ≤ ‖f‖ * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ _ := mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg (abs_nonneg _) _)
  · have hpow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) hσ₀
    calc
      _ ≤ |f.onReal x| + |f.onReal y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (f.onReal x) (f.onReal y)
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.abs_apply_le x) (f.abs_apply_le y)
      _ = (2 * ‖f‖) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow h2B

private theorem contDiff_clampProfile_zero {a b σ : ℝ} (hab : a ≤ b)
    (f : LineHolderProfile 1 σ) : ContDiff ℝ 0 (clampProfile hab f.onReal) :=
  contDiff_zero.mpr (f.contDiff.continuous.comp
    (continuous_subtype_val.comp (LipschitzWith.projIcc hab).continuous))

private theorem abs_jet_clampProfile_le {a b σ : ℝ} (hab : a ≤ b)
    (f : LineHolderProfile 1 σ) (j : ℕ) (hj : j ≤ 0) (x : ℝ) :
    |iteratedDeriv j (clampProfile hab f.onReal) x| ≤ ‖f‖ := by
  have hj' := Nat.eq_zero_of_le_zero hj
  subst j
  simpa only [iteratedDeriv_zero, clampProfile] using f.abs_apply_le (projIcc a b hab x)

private theorem abs_jet_clampProfile_sub_le {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) (x y : ℝ) :
    |iteratedDeriv 0 (clampProfile hab f.onReal) x -
      iteratedDeriv 0 (clampProfile hab f.onReal) y| ≤ (2 * ‖f‖) * |x - y| ^ σ := by
  have h := abs_sub_le_of_oneHolder hσ₀ hσ₁ f (projIcc a b hab x) (projIcc a b hab y)
  have hpow : |(projIcc a b hab x : ℝ) - projIcc a b hab y| ^ σ ≤ |x - y| ^ σ :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_projIcc_sub_le hab x y) hσ₀
  simpa only [iteratedDeriv_zero, clampProfile] using
    h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (norm_nonneg f)))

private def restrictProfile {a b σ : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : LineHolderProfile 1 σ) : LineHolderProfile 0 σ :=
  LineHolderProfile.ofBounds (B := fun _ => ‖f‖) (H := 2 * ‖f‖)
    (contDiff_clampProfile_zero hab f) (mul_nonneg (by norm_num) (norm_nonneg _))
    (abs_jet_clampProfile_le hab f) (abs_jet_clampProfile_sub_le hab hσ₀ hσ₁ f)

private theorem restrictProfile_onReal {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    (restrictProfile hab hσ₀ hσ₁ f).onReal = clampProfile hab f.onReal := rfl

private theorem restrictProfile_norm_le {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    ‖restrictProfile hab hσ₀ hσ₁ f‖ ≤ 3 * ‖f‖ := by
  unfold restrictProfile
  calc
    _ ≤ (∑ _j ∈ Finset.range 1, ‖f‖) + 2 * ‖f‖ :=
      LineHolderProfile.norm_ofBounds_le (B := fun _ => ‖f‖) (H := 2 * ‖f‖)
        (contDiff_clampProfile_zero hab f) (mul_nonneg (by norm_num) (norm_nonneg _))
        (abs_jet_clampProfile_le hab f) (abs_jet_clampProfile_sub_le hab hσ₀ hσ₁ f)
    _ = _ := by rw [Finset.sum_range_one]; ring

private theorem lineHolder_eq_of_onReal {k : ℕ} {σ : ℝ} {f g : LineHolderProfile k σ}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun x => ?_
  exact congrFun h x

private def restrictLineHolderLinear {a b σ : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    LineHolderProfile 1 σ →ₗ[ℝ] LineHolderProfile 0 σ where
  toFun := restrictProfile hab hσ₀ hσ₁
  map_add' f g := by
    apply lineHolder_eq_of_onReal
    funext x
    simp only [restrictProfile_onReal, LineHolderProfile.add_onReal, clampProfile, Pi.add_apply]
  map_smul' c f := by
    change restrictProfile hab hσ₀ hσ₁ (c • f) = c • restrictProfile hab hσ₀ hσ₁ f
    apply lineHolder_eq_of_onReal
    funext x
    simp only [restrictProfile_onReal, LineHolderProfile.smul_onReal, clampProfile, Pi.smul_apply]

/-- Restriction in the (C^sigma) norm from the bounded (C^{1,sigma}) space. -/
def restrictLineHolder {a b σ : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ :=
  (restrictLineHolderLinear hab hσ₀ hσ₁).mkContinuous 3 (restrictProfile_norm_le hab hσ₀ hσ₁)

theorem norm_restrictLineHolder_le {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) : ‖restrictLineHolder hab hσ₀ hσ₁‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le (restrictLineHolderLinear hab hσ₀ hσ₁)
    (by norm_num) (restrictProfile_norm_le hab hσ₀ hσ₁)

theorem restrictLineHolder_onReal {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    (restrictLineHolder hab hσ₀ hσ₁ f).onReal = clampProfile hab f.onReal :=
  restrictProfile_onReal hab hσ₀ hσ₁ f

theorem restrictLineHolder_apply_of_mem {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) {x : ℝ} (hx : x ∈ Icc a b) :
    (restrictLineHolder hab hσ₀ hσ₁ f).onReal x = f.onReal x := by
  rw [restrictLineHolder_onReal]
  simp only [clampProfile, projIcc_of_mem hab hx]

/-- The output norm equals the ordinary Hölder norm on the interval. -/
theorem norm_restrictLineHolder_apply_eq {a b σ : ℝ} (hab : a ≤ b)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    ‖restrictLineHolder hab hσ₀ hσ₁ f‖ = (intervalHolderENorm a b σ f.onReal).toReal := by
  rw [LineHolderProfile.norm_eq, restrictLineHolder_onReal, lineHolderENorm_clamp hab hσ₀]

end

end DropFormation.Manuscript.AppC.Prop01HolderRestriction
