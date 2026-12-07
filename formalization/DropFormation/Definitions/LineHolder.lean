import DropFormation.Definitions.LittleHolderComplete
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded Hölder profiles on the line

The additive circle at period zero is the real line. Its classical Hölder
space supplies the normed linear structure. The norm formula below uses
the real distance and ordinary real derivatives.
-/

open Set
open scoped BigOperators ENNReal

namespace DropFormation

noncomputable section

/-- The real-line classical bounded Hölder space. -/
abbrev LineHolderProfile (k : ℕ) (α : ℝ) := HolderProfile (0 : ℝ) k α

/-- Evaluation of a bounded Hölder profile at a real point. -/
def LineHolderProfile.onReal {k : ℕ} {α : ℝ} (f : LineHolderProfile k α) : ℝ → ℝ :=
  liftCircle 0 f.val

/-- The extended sup norm of the j-th real derivative. -/
def lineJetESup (j : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ENNReal.ofReal |iteratedDeriv j f x|

/-- The extended Hölder seminorm of the k-th real derivative. -/
def lineHolderIncrementESup (k : ℕ) (α : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (y : ℝ), if x = y then 0 else
    ENNReal.ofReal (|iteratedDeriv k f x - iteratedDeriv k f y| / |x - y| ^ α)

/-- The sum of the derivative sup norms and highest derivative seminorm. -/
def lineHolderENorm (k : ℕ) (α : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), lineJetESup j f) + lineHolderIncrementESup k α f

private theorem dist_zero_period (x y : ℝ) :
    dist (x : AddCircle (0 : ℝ)) (y : AddCircle (0 : ℝ)) = |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq_of_zero]

private theorem coe_zero_period_eq_iff (x y : ℝ) :
    (x : AddCircle (0 : ℝ)) = (y : AddCircle (0 : ℝ)) ↔ x = y := by
  calc
    _ ↔ dist (x : AddCircle (0 : ℝ)) (y : AddCircle (0 : ℝ)) = 0 := dist_eq_zero.symm
    _ ↔ _ := by rw [dist_zero_period, abs_eq_zero, sub_eq_zero]

/-- The inherited norm has exactly the real-line distances in its seminorm. -/
theorem holderEDist_zero_period (k : ℕ) (α : ℝ) (f : AddCircle (0 : ℝ) → ℝ) :
    holderEDist 0 k α f 0 = lineHolderENorm k α (liftCircle 0 f) := by
  classical
  unfold holderEDist holderJetEDist holderIncrementEDist lineHolderENorm
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    unfold lineJetESup
    apply iSup_congr
    intro x
    change edist (iteratedDeriv j (liftCircle 0 f) x) (circleJet 0 j 0 x) = _
    rw [circleJet_zero, edist_dist, Real.dist_eq, sub_zero]
  · unfold lineHolderIncrementESup
    apply iSup_congr
    intro x
    apply iSup_congr
    intro y
    by_cases hxy : x = y
    · subst y
      simp
    · have hq : (x : AddCircle (0 : ℝ)) ≠ (y : AddCircle (0 : ℝ)) :=
        fun h => hxy ((coe_zero_period_eq_iff x y).mp h)
      rw [ite_eq_right hq, ite_eq_right hxy, dist_zero_period]
      have hpow : 0 < |x - y| ^ α :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
      change edist (iteratedDeriv k (liftCircle 0 f) x - iteratedDeriv k (liftCircle 0 f) y)
        (circleJet 0 k 0 x - circleJet 0 k 0 y) / ENNReal.ofReal (|x - y| ^ α) = _
      rw [circleJet_zero, circleJet_zero, sub_zero, edist_dist, Real.dist_eq, sub_zero,
        ← ENNReal.ofReal_div_of_pos hpow]

namespace LineHolderProfile

variable {k : ℕ} {α : ℝ}

@[simp] theorem zero_onReal : (0 : LineHolderProfile k α).onReal = 0 := rfl

@[simp] theorem add_onReal (f g : LineHolderProfile k α) :
    (f + g).onReal = f.onReal + g.onReal := rfl

@[simp] theorem smul_onReal (a : ℝ) (f : LineHolderProfile k α) :
    (a • f).onReal = a • f.onReal := rfl

theorem contDiff (f : LineHolderProfile k α) : ContDiff ℝ k f.onReal := f.property.1

theorem enorm_ne_top (f : LineHolderProfile k α) : lineHolderENorm k α f.onReal ≠ ⊤ := by
  rw [onReal, ← holderEDist_zero_period]
  exact f.property.2

theorem norm_eq (f : LineHolderProfile k α) : ‖f‖ = (lineHolderENorm k α f.onReal).toReal := by
  exact congrArg ENNReal.toReal (holderEDist_zero_period k α f.val)

theorem norm_eq_sum (f : LineHolderProfile k α) :
    ‖f‖ = (∑ j ∈ Finset.range (k + 1), (lineJetESup j f.onReal).toReal) +
      (lineHolderIncrementESup k α f.onReal).toReal := by
  have hf := f.enorm_ne_top
  unfold lineHolderENorm at hf
  obtain ⟨hJet, hInc⟩ := ENNReal.add_ne_top.mp hf
  rw [f.norm_eq, lineHolderENorm, ENNReal.toReal_add hJet hInc,
    ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hJet)]

theorem abs_iteratedDeriv_le (f : LineHolderProfile k α) {j : ℕ} (hj : j ≤ k) (x : ℝ) :
    |iteratedDeriv j f.onReal x| ≤ ‖f‖ := by
  have h := dist_circleJet_le_dist_holderProfile hj f 0 x
  change dist (circleJet 0 j f.val x) (circleJet 0 j (0 : AddCircle (0 : ℝ) → ℝ) x) ≤
    dist f 0 at h
  rw [circleJet_zero, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at h
  exact h

theorem abs_apply_le (f : LineHolderProfile k α) (x : ℝ) : |f.onReal x| ≤ ‖f‖ := by
  simpa only [iteratedDeriv_zero] using f.abs_iteratedDeriv_le (Nat.zero_le k) x

theorem abs_topJet_sub_le (f : LineHolderProfile k α) (x y : ℝ) :
    |iteratedDeriv k f.onReal x - iteratedDeriv k f.onReal y| ≤ ‖f‖ * |x - y| ^ α := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hpow : 0 < |x - y| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
    have hquot : ENNReal.ofReal
        (|iteratedDeriv k f.onReal x - iteratedDeriv k f.onReal y| / |x - y| ^ α) ≤
        lineHolderIncrementESup k α f.onReal := by
      unfold lineHolderIncrementESup
      exact le_iSup₂_of_le x y (by simp only [ite_eq_right hxy, le_refl])
    have hle := hquot.trans (le_add_of_nonneg_left (show 0 ≤
      ∑ j ∈ Finset.range (k + 1), lineJetESup j f.onReal from zero_le))
    rw [f.norm_eq]
    exact (div_le_iff₀ hpow).mp ((ENNReal.ofReal_le_iff_le_toReal f.enorm_ne_top).mp hle)

/-- Evaluating a profile at a real point is continuous and linear. -/
def eval (x : ℝ) : LineHolderProfile k α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f.onReal x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      change |f.onReal x| ≤ 1 * ‖f‖
      simpa only [one_mul] using f.abs_apply_le x)

@[simp] theorem eval_apply (x : ℝ) (f : LineHolderProfile k α) : eval x f = f.onReal x := rfl

private theorem enorm_le_of_bounds {f : ℝ → ℝ} {B : ℕ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hB : ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B j)
    (hInc : ∀ x y : ℝ, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α) :
    lineHolderENorm k α f ≤ ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), B j) + H) := by
  classical
  have hB₀ : ∀ j ∈ Finset.range (k + 1), 0 ≤ B j := fun j hj =>
    (abs_nonneg _).trans (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) 0)
  rw [lineHolderENorm, ENNReal.ofReal_add (Finset.sum_nonneg hB₀) hH,
    ENNReal.ofReal_sum_of_nonneg hB₀]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    unfold lineJetESup
    exact iSup_le fun x => ENNReal.ofReal_le_ofReal (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x)
  · unfold lineHolderIncrementESup
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    have hpow : 0 < |x - y| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpow).mpr (hInc x y))

/-- Build a real-line Hölder profile from bounded jets and a Hölder increment. -/
def ofBounds {f : ℝ → ℝ} {B : ℕ → ℝ} {H : ℝ} (hf : ContDiff ℝ k f) (hH : 0 ≤ H)
    (hB : ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B j)
    (hInc : ∀ x y : ℝ, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α) :
    LineHolderProfile k α := by
  have hp : Function.Periodic f (0 : ℝ) := fun x => by rw [add_zero]
  refine ⟨profileOfPeriodic f hp, ?_, ?_⟩
  · rwa [liftCircle_profileOfPeriodic]
  · rw [holderEDist_zero_period, liftCircle_profileOfPeriodic]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (enorm_le_of_bounds hH hB hInc)

@[simp] theorem ofBounds_onReal {f : ℝ → ℝ} {B : ℕ → ℝ} {H : ℝ}
    (hf : ContDiff ℝ k f) (hH : 0 ≤ H)
    (hB : ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B j)
    (hInc : ∀ x y : ℝ, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α) :
    (ofBounds hf hH hB hInc).onReal = f := rfl

theorem norm_ofBounds_le {f : ℝ → ℝ} {B : ℕ → ℝ} {H : ℝ}
    (hf : ContDiff ℝ k f) (hH : 0 ≤ H)
    (hB : ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B j)
    (hInc : ∀ x y : ℝ, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α) :
    ‖ofBounds hf hH hB hInc‖ ≤ (∑ j ∈ Finset.range (k + 1), B j) + H := by
  have hB₀ : ∀ j ∈ Finset.range (k + 1), 0 ≤ B j := fun j hj =>
    (abs_nonneg _).trans (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) 0)
  rw [norm_eq, ofBounds_onReal]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (enorm_le_of_bounds hH hB hInc)).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg (Finset.sum_nonneg hB₀) hH))

end LineHolderProfile

/-- Profiles vanishing outside the specified closed interval. -/
def lineSupportedHolderSubmodule (k : ℕ) (α M : ℝ) : Submodule ℝ (LineHolderProfile k α) where
  carrier := {f | ∀ x ∉ Icc (-M) M, f.onReal x = 0}
  zero_mem' := fun x _ => by simp
  add_mem' hf hg := fun x hx => by simp [hf x hx, hg x hx]
  smul_mem' a f hf := fun x hx => by simp [hf x hx]

/-- The supported profiles inherit the full real-line Hölder norm. -/
abbrev LineSupportedHolderProfile (k : ℕ) (α M : ℝ) := ↥(lineSupportedHolderSubmodule k α M)

theorem isClosed_lineSupportedHolderSubmodule (k : ℕ) (α M : ℝ) :
    IsClosed (lineSupportedHolderSubmodule k α M : Set (LineHolderProfile k α)) := by
  have heq : (lineSupportedHolderSubmodule k α M : Set (LineHolderProfile k α)) =
      ⋂ x : {x : ℝ // x ∉ Icc (-M) M}, {f | f.onReal x.val = 0} := by
    ext f
    rw [Set.mem_iInter]
    change (∀ x ∉ Icc (-M) M, f.onReal x = 0) ↔
      ∀ x : {x : ℝ // x ∉ Icc (-M) M}, f.onReal x.val = 0
    exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [heq]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun f : LineHolderProfile k α => f.onReal x.val) :=
    (LineHolderProfile.eval x.val).continuous
  exact isClosed_eq hc continuous_const

namespace LineSupportedHolderProfile

variable {k : ℕ} {α M : ℝ}

/-- Real evaluation of a profile in the fixed-support subspace. -/
def onReal (f : LineSupportedHolderProfile k α M) : ℝ → ℝ := f.val.onReal

theorem zero_of_not_mem (f : LineSupportedHolderProfile k α M) {x : ℝ}
    (hx : x ∉ Icc (-M) M) : f.onReal x = 0 := f.property x hx

@[simp] theorem norm_val (f : LineSupportedHolderProfile k α M) : ‖f.val‖ = ‖f‖ := rfl

theorem tsupport_subset (f : LineSupportedHolderProfile k α M) :
    tsupport f.onReal ⊆ Icc (-M) M := by
  change closure (Function.support f.onReal) ⊆ Icc (-M) M
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hx'
  exact (Function.mem_support.mp hx) (f.zero_of_not_mem hx')

end LineSupportedHolderProfile

end

end DropFormation
