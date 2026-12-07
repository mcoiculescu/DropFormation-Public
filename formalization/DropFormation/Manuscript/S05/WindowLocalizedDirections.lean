import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.S06.Prop01ClosureJets
import DropFormation.Manuscript.S06.Prop01HolderCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Localized directions in the moving-window shape expansion

Cutting off the lower derivatives of the common graph preserves their
graded bounds in the bounded line `C^{2+σ}` norm. Orders one through
eight use bounds on the original jets through order ten.
-/

namespace DropFormation.Manuscript.S05.WindowLocalizedDirections

open Filter Set
open scoped BigOperators ContDiff NNReal Topology
open AppC.Lemma06Cutoff
open S06.Prop01ClosureJets (JetBounds hasDerivAt_jet)
open S06.Prop01HolderCalculus (HolderBound abs_sub_le_of_derivative_bound)

/-- The inner cutoff equals one through `M/8` and vanishes before `M/4`. -/
noncomputable def screeningCutoff (M : ℝ) : ℝ → ℝ := windowCutoff (M / 4)

theorem screeningCutoff_eq_one {M z : ℝ} (hM : 0 < M)
    (hz : z ∈ Icc (-(M / 8)) (M / 8)) : screeningCutoff M z = 1 := by
  unfold screeningCutoff
  apply windowCutoff_eq_one (M := M / 4) (by positivity)
  have h := abs_le.mpr hz
  linarith only [h]

theorem screeningCutoff_eq_zero {M z : ℝ} (hM : 0 < M)
    (hz : 3 * M / 16 ≤ |z|) : screeningCutoff M z = 0 := by
  unfold screeningCutoff
  apply windowCutoff_eq_zero (M := M / 4) (by positivity)
  linarith only [hz]

/-- The direction of order `l` after applying the inner cutoff to the
actual cutoff graph in the shape derivative. -/
noncomputable def localizedShapeDirection (M : ℝ) (b : ℝ → ℝ) (l : ℕ) (z : ℝ) : ℝ :=
  screeningCutoff M z * iteratedDeriv l (localizedRadius M b) z

private theorem holderBound_univ_of_bound_and_deriv_le {f f' : ℝ → ℝ} {σ A : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hA : 0 ≤ A) (hSup : ∀ z, |f z| ≤ A)
    (hDeriv : ∀ z, HasDerivAt f (f' z) z) (hSlope : ∀ z, |f' z| ≤ A) :
    HolderBound univ σ (2 * A) (2 * A) f := by
  have hA' : A ≤ 2 * A := by linarith only [hA]
  refine ⟨by positivity, by positivity, fun z _ => (hSup z).trans hA', ?_⟩
  intro x _ y _
  by_cases hDist : |y - x| ≤ 1
  · have hL : |f y - f x| ≤ A * |y - x| :=
      abs_sub_le_of_derivative_bound (D := Set.univ) convex_univ
        (fun z _ => (hDeriv z).hasDerivWithinAt) (fun z _ => hSlope z)
        x (mem_univ x) y (mem_univ y)
    calc
      _ ≤ A * |y - x| := hL
      _ ≤ A * |y - x| ^ σ :=
        mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hDist hσ₁) hA
      _ ≤ _ := mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg (abs_nonneg _) _)
  · calc
      _ ≤ |f y| + |f x| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f y) (f x)
      _ ≤ A + A := add_le_add (hSup y) (hSup x)
      _ = 2 * A * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (lt_of_not_ge hDist).le hσ₀) (by positivity)

/-- The line `C^{1+σ}` norm controls its restriction to `C^σ`. -/
theorem lineHolder_one_holderBound {I : Set ℝ} {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (v : LineHolderProfile 1 σ) :
    HolderBound I σ (2 * ‖v‖) (2 * ‖v‖) (fun z => LineHolderProfile.eval z v) := by
  have hDeriv (z : ℝ) : HasDerivAt v.onReal (deriv v.onReal z) z :=
    (v.contDiff.differentiable (by decide) z).hasDerivAt
  have hSlope (z : ℝ) : |deriv v.onReal z| ≤ ‖v‖ := by
    simpa only [iteratedDeriv_one] using v.abs_iteratedDeriv_le (show 1 ≤ 1 by decide) z
  exact (holderBound_univ_of_bound_and_deriv_le hσ₀ hσ₁ (norm_nonneg v)
    v.abs_apply_le hDeriv hSlope).mono (subset_univ I)

private theorem cutoffJetBounds {M σ A : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hA : 0 ≤ A)
    (hJet : ∀ j ≤ 3, ∀ z, |iteratedDeriv j (screeningCutoff M) z| ≤ A) :
    JetBounds univ 2 σ (2 * A) (screeningCutoff M) := by
  have hc : ContDiff ℝ 3 (screeningCutoff M) := contDiff_windowCutoff (M / 4)
  have h (j : ℕ) (hj : j ≤ 2) :
      HolderBound univ σ (2 * A) (2 * A) (iteratedDeriv j (screeningCutoff M)) :=
    holderBound_univ_of_bound_and_deriv_le hσ₀ hσ₁ hA (hJet j (by omega))
      (fun z => hasDerivAt_jet (f := screeningCutoff M) (j := j) (n := 3) (x := z)
        hc.contDiffAt (by omega)) (hJet (j + 1) (by omega))
  exact ⟨by positivity, fun _ _ => (hc.of_le (by decide)).contDiffAt,
    fun j hj => (h j hj).abs_le, fun j hj => (h j hj).abs_sub_le⟩

private theorem globalJetBounds_of_zero_outside {a b σ C : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hσ : 0 ≤ σ) (hf : ContDiff ℝ k f)
    (hLocal : JetBounds (Icc a b) k σ C f)
    (hZero : ∀ j ≤ k, ∀ z, z ≤ a ∨ b ≤ z → iteratedDeriv j f z = 0) :
    JetBounds univ k σ C f := by
  let p (z : ℝ) : ℝ := projIcc a b hab z
  have hp (z : ℝ) : p z ∈ Icc a b := (projIcc a b hab z).property
  have hProjection (j : ℕ) (hj : j ≤ k) (z : ℝ) :
      iteratedDeriv j f z = iteratedDeriv j f (p z) := by
    by_cases hza : z ≤ a
    · have hz : p z = a := by simp only [p, projIcc_of_le_left hab hza, Subtype.coe_mk]
      rw [hz, hZero j hj z (Or.inl hza), hZero j hj a (Or.inl le_rfl)]
    by_cases hzb : b ≤ z
    · have hz : p z = b := by simp only [p, projIcc_of_right_le hab hzb, Subtype.coe_mk]
      rw [hz, hZero j hj z (Or.inr hzb), hZero j hj b (Or.inr le_rfl)]
    have hz : z ∈ Icc a b := ⟨(lt_of_not_ge hza).le, (lt_of_not_ge hzb).le⟩
    simp only [p, projIcc_of_mem hab hz, Subtype.coe_mk]
  refine ⟨hLocal.nonneg, fun _ _ => hf.contDiffAt, ?_, ?_⟩
  · intro j hj x _
    rw [hProjection j hj x]
    exact hLocal.pointwise j hj (p x) (hp x)
  · intro j hj x _ y _
    have hDist := (LipschitzWith.projIcc hab).dist_le_mul y x
    change dist (p y) (p x) ≤ (↑(1 : ℝ≥0) : ℝ) * dist y x at hDist
    have hAbs : |p y - p x| ≤ |y - x| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hDist
    rw [hProjection j hj y, hProjection j hj x]
    exact (hLocal.increment j hj (p x) (hp x) (p y) (hp y)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hAbs hσ) hLocal.nonneg)

private theorem contDiff_derivative_order {k l n : ℕ} {b : ℝ → ℝ}
    (hb : ContDiff ℝ n b) (hkl : k + l ≤ n) : ContDiff ℝ k (iteratedDeriv l b) := by
  let e := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin l) ℝ).symm).toContinuousLinearEquiv
  rw [iteratedDeriv_eq_equiv_comp]
  change ContDiff ℝ k (e ∘ iteratedFDeriv ℝ l b)
  have hCast : (k : ℕ∞ω) + (l : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hkl
  exact e.toContinuousLinearMap.contDiff.comp (hb.iteratedFDeriv_right hCast)

private theorem iteratedDeriv_of_jet (i l : ℕ) (b : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv l b) = iteratedDeriv (i + l) b := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add, Function.comp_apply]

/-- The Hölder estimates at orders (l,l+1,l+2) in the window give the
graded (C^{2+sigma}) jet estimate for each inner direction on the line.
The fixed cutoff jet bound is the dilation estimate used in Lemma C.6. -/
theorem localizedShapeDirection_jetBounds {M σ κ u A B : ℝ} {b : ℝ → ℝ} {l : ℕ}
    (hM : 0 < M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hu : 0 < u) (huOne : u ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 < l) (hl₈ : l ≤ 8) (hb : ContDiff ℝ 10 b)
    (hCut : ∀ j ≤ 3, ∀ z, |iteratedDeriv j (screeningCutoff M) z| ≤ A)
    (hJet : ∀ (j : ℕ), 0 < j → j ≤ 10 →
      HolderBound (Icc (-M) M) σ (B * u ^ min (j : ℝ) κ) (B * u ^ min (j : ℝ) κ)
        (iteratedDeriv j b)) :
    JetBounds univ 2 σ (16 * A * B * u ^ min (l : ℝ) κ) (localizedShapeDirection M b l) := by
  let J := Icc (-(M / 4)) (M / 4)
  let v := iteratedDeriv l (localizedRadius M b)
  have hJ₀ : -(M / 4) ≤ M / 4 := by linarith only [hM]
  have hJ : J ⊆ Icc (-M) M := by
    intro z hz
    exact ⟨by linarith only [hM, hz.1], by linarith only [hM, hz.2]⟩
  have hSharp : ContDiff ℝ 10 (localizedRadius M b) :=
    contDiff_const.add ((contDiff_windowCutoff M).mul (hb.sub contDiff_const))
  have hv : ContDiff ℝ 2 v :=
    contDiff_derivative_order (k := 2) (l := l) (n := 10) hSharp (by omega)
  have hχ : ContDiff ℝ 2 (screeningCutoff M) := contDiff_windowCutoff (M / 4)
  have hSmooth : ContDiff ℝ 2 (localizedShapeDirection M b l) := hχ.mul hv
  have hOn (i : ℕ) (z : ℝ) (hz : z ∈ J) :
      iteratedDeriv i v z = iteratedDeriv (i + l) b z := by
    have hAbs : |z| < M / 2 := by
      have hz' : |z| ≤ M / 4 := abs_le.mpr hz
      linarith only [hz', hM]
    rw [show v = iteratedDeriv l (localizedRadius M b) from rfl, iteratedDeriv_of_jet]
    exact Filter.EventuallyEq.iteratedDeriv_eq _ (localizedRadius_eventuallyEq hM b hAbs)
  have hLower (i : ℕ) (hi : i ≤ 2) :
      HolderBound J σ (B * u ^ min (l : ℝ) κ) (B * u ^ min (l : ℝ) κ)
        (iteratedDeriv i v) := by
    have hWeight : min (l : ℝ) κ ≤ min ((i + l : ℕ) : ℝ) κ :=
      min_le_min_right κ (by exact_mod_cast (show l ≤ i + l by omega))
    have hPower := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu huOne hWeight) hB
    exact (((hJet (i + l) (by omega) (by omega)).mono hJ).weaken hPower hPower).congr
      (fun z hz => (hOn i z hz).symm)
  have hLocalV : JetBounds J 2 σ (B * u ^ min (l : ℝ) κ) v :=
    ⟨mul_nonneg hB (Real.rpow_nonneg hu.le _), fun _ _ => hv.contDiffAt,
      fun i hi => (hLower i hi).abs_le, fun i hi => (hLower i hi).abs_sub_le⟩
  have hAllCut := cutoffJetBounds hσ₀ hσ₁ hA hCut
  have hLocalCut : JetBounds J 2 σ (2 * A) (screeningCutoff M) :=
    ⟨hAllCut.nonneg, fun z _ => hAllCut.smooth z (mem_univ z),
      fun i hi z _ => hAllCut.pointwise i hi z (mem_univ z),
      fun i hi x _ y _ => hAllCut.increment i hi x (mem_univ x) y (mem_univ y)⟩
  have hLocal : JetBounds J 2 σ (16 * A * B * u ^ min (l : ℝ) κ)
      (localizedShapeDirection M b l) := by
    have he : (2 : ℝ) ^ ((2 : ℕ) + 1) * (2 * A) * (B * u ^ min (l : ℝ) κ) =
        16 * A * B * u ^ min (l : ℝ) κ := by ring
    change JetBounds J 2 σ (16 * A * B * u ^ min (l : ℝ) κ)
      (fun x => screeningCutoff M x * iteratedDeriv l (localizedRadius M b) x)
    simpa only [he, v] using hLocalCut.mul hLocalV
  refine globalJetBounds_of_zero_outside hJ₀ hσ₀ hSmooth hLocal ?_
  intro j _ z hz
  have hAbs : M / 4 ≤ |z| := by
    rcases hz with hz | hz
    · exact (by linarith only [hz] : M / 4 ≤ -z).trans (neg_le_abs z)
    · exact hz.trans (le_abs_self z)
  have hOpen : IsOpen {x : ℝ | 3 * M / 16 < |x|} := isOpen_lt continuous_const continuous_abs
  have hMem : z ∈ {x : ℝ | 3 * M / 16 < |x|} := by
    change 3 * M / 16 < |z|
    linarith only [hAbs, hM]
  have hNear := hOpen.mem_nhds hMem
  have hZero : localizedShapeDirection M b l =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hNear] with x hx
    change 3 * M / 16 < |x| at hx
    simp only [localizedShapeDirection, screeningCutoff_eq_zero hM hx.le, zero_mul]
  simpa only [iteratedDeriv_fun_const_zero] using Filter.EventuallyEq.iteratedDeriv_eq j hZero

/-- Realize each inner direction as an element of the supported
line Hölder space used by the shape map. -/
theorem exists_supported_localizedShapeDirection {M σ κ u A B : ℝ} {b : ℝ → ℝ} {l : ℕ}
    (hM : 0 < M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hu : 0 < u) (huOne : u ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 < l) (hl₈ : l ≤ 8) (hb : ContDiff ℝ 10 b)
    (hCut : ∀ j ≤ 3, ∀ z, |iteratedDeriv j (screeningCutoff M) z| ≤ A)
    (hJet : ∀ (j : ℕ), 0 < j → j ≤ 10 →
      HolderBound (Icc (-M) M) σ (B * u ^ min (j : ℝ) κ) (B * u ^ min (j : ℝ) κ)
        (iteratedDeriv j b)) :
    ∃ v : LineSupportedHolderProfile 2 σ M,
      v.val.onReal = localizedShapeDirection M b l ∧ ‖v‖ ≤ 64 * A * B * u ^ min (l : ℝ) κ := by
  let f := localizedShapeDirection M b l
  let D := 16 * A * B * u ^ min (l : ℝ) κ
  have h := localizedShapeDirection_jetBounds hM hσ₀ hσ₁ hu huOne hA hB hl hl₈ hb hCut hJet
  have hf : ContDiff ℝ 2 f :=
    contDiff_iff_contDiffAt.mpr (fun z => h.smooth z (mem_univ z))
  have hSup (j : ℕ) (hj : j ≤ 2) (z : ℝ) : |iteratedDeriv j f z| ≤ D :=
    h.pointwise j hj z (mem_univ z)
  have hInc (x y : ℝ) : |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ D * |x - y| ^ σ :=
    h.increment 2 le_rfl y (mem_univ y) x (mem_univ x)
  let v := LineHolderProfile.ofBounds (B := fun _ => D) hf h.nonneg hSup hInc
  have hv : v.onReal = f := rfl
  have hNorm : ‖v‖ ≤ 64 * A * B * u ^ min (l : ℝ) κ := by
    calc
      _ ≤ (∑ _j ∈ Finset.range (2 + 1), D) + D :=
        LineHolderProfile.norm_ofBounds_le hf h.nonneg hSup hInc
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, D]; ring
  refine ⟨⟨v, ?_⟩, hv, hNorm⟩
  intro z hz
  have hz' : M < |z| := lt_of_not_ge (fun hm => hz (abs_le.mp hm))
  rw [hv]
  simp only [f, localizedShapeDirection,
    screeningCutoff_eq_zero (z := z) hM (by linarith only [hz', hM]), zero_mul]

end DropFormation.Manuscript.S05.WindowLocalizedDirections
