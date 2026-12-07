import DropFormation.Manuscript.AppD.Lemma02FrameCutoffProfiles
import DropFormation.Manuscript.S07.Prop01AxialTranslation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The strong translation orbit on the frozen frame

A smooth perturbation supported in `[-M,M]` can be translated by any
parameter of absolute value less than one in the supported Hölder space
on `[-M-1,M+1]`. Its parameter derivatives are the translated spatial jets.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LineTranslation

open Filter Metric Set
open scoped ContDiff Topology
open AppC.Lemma06Cutoff AppD.Lemma02FrameCutoff
open S07.Prop01AxialTranslation

private theorem onReal_injective {k : ℕ} {α : ℝ} :
    Function.Injective (LineHolderProfile.onReal (k := k) (α := α)) := by
  intro f g h
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun x => ?_
  exact congrFun h x

private theorem supported_eq_of_onReal_eq {α M : ℝ} {f g : LineSupportedHolderProfile 2 α M}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  exact onReal_injective h

private theorem norm_le_of_three_jets {α M B : ℝ} {f : LineSupportedHolderProfile 2 α M}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hf : ContDiff ℝ (3 : ℕ) f.onReal)
    (hJet : ∀ j ≤ 3, ∀ x, |iteratedDeriv j f.onReal x| ≤ B) : ‖f‖ ≤ 8 * B := by
  let h := holderBounds_of_three_jets hα₀ hα₁ hB hf hJet
  have hs (x : ℝ) (hx : x ∉ Icc (-M) M) : f.onReal x = 0 := f.zero_of_not_mem hx
  have he : h.toSupported hs = f := supported_eq_of_onReal_eq rfl
  have hb := h.norm_toSupported_le hs
  rw [he] at hb
  exact hb.trans_eq (by ring)

private theorem iteratedDeriv_add_order (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem contDiff_infty_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_abs_bounded {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hSupport : HasCompactSupport f) (j : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ x, |iteratedDeriv j f x| ≤ B := by
  let g := iteratedDeriv j f
  have hCompact : HasCompactSupport g := by
    change HasCompactSupport (iteratedDeriv j f)
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hSupport
    | succ j ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  have hg : Continuous g := (contDiff_infty_iteratedDeriv hf j).continuous
  have hCompactSet : IsCompact (tsupport g) := hCompact
  obtain ⟨B, hB⟩ := (hCompactSet.image hg).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
  change |g x| ≤ max 0 B
  by_cases hx : x ∈ tsupport g
  · rw [← Real.norm_eq_abs]
    exact (hB _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_left _ _

private theorem jet_zero_of_outside {M : ℝ} {f : ℝ → ℝ}
    (hs : ∀ x, M < |x| → f x = 0) (j : ℕ) {x : ℝ} (hx : M < |x|) :
    iteratedDeriv j f x = 0 := by
  have hOpen : IsOpen {z : ℝ | M < |z|} := isOpen_lt continuous_const continuous_abs
  have he : f =ᶠ[𝓝 x] (fun _ : ℝ => 0) :=
    Filter.eventually_of_mem (hOpen.mem_nhds hx) fun z hz => hs z hz
  rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero]

private theorem abs_taylor_remainder_le {g : ℝ → ℝ} {B : ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (hB : 0 ≤ B) (hSecond : ∀ z, |iteratedDeriv 2 g z| ≤ B) (x d : ℝ) :
    |g (x + d) - g x - d * deriv g x| ≤ B * |d| ^ (2 : ℕ) := by
  have hDerDiff : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hDerBound (z : ℝ) : ‖deriv (deriv g) z‖ ≤ B := by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one (f := g), ← iteratedDeriv_succ]
    exact hSecond z
  have hLipschitz (s : ℝ) : |deriv g (x + s) - deriv g x| ≤ B * |s| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun _ _ => hDerDiff _) (fun z _ => hDerBound z) convex_univ
      (mem_univ x) (mem_univ (x + s))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h
  let R (s : ℝ) := g (x + s) - g x - s * deriv g x
  have hDer (s : ℝ) : HasDerivAt R (deriv g (x + s) - deriv g x) s := by
    have hShift := ((hg.differentiable (by norm_num) (x + s)).hasDerivAt).comp_const_add x s
    have hLinear : HasDerivAt (fun t : ℝ => t * deriv g x) (deriv g x) s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (deriv g x)
    exact (hShift.sub_const (g x)).fun_sub hLinear
  have hSlope (s : ℝ) (hs : s ∈ uIcc 0 d) : ‖deriv R s‖ ≤ B * |d| := by
    have hs₁ : |s| ≤ |d| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg d)) (neg_abs_le d)).trans hs.1,
        hs.2.trans (max_le (abs_nonneg d) (le_abs_self d))⟩
    rw [(hDer s).deriv, Real.norm_eq_abs]
    exact (hLipschitz s).trans (mul_le_mul_of_nonneg_left hs₁ hB)
  have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hDer s).differentiableAt) hSlope (convex_uIcc (𝕜 := ℝ) 0 d)
    left_mem_uIcc right_mem_uIcc
  simpa only [R, Real.norm_eq_abs, add_zero, sub_self, zero_mul, sub_zero, pow_two, mul_assoc] using hMVT

private theorem translateJet_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (a : ℝ) :
    ContDiff ℝ (3 : ℕ) (fun x => iteratedDeriv j f (x + a)) :=
  ((contDiff_infty_iteratedDeriv hf j).of_le (by simp)).comp (contDiff_id.add contDiff_const)

/-- The derivatives of the translation orbit exist in the full Hölder norm
on the open parameter interval. The support margin is uniform in the order
of the spatial derivative. -/
theorem exists_line_jet_translation_orbit {α M : ℝ} {f : ℝ → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z, M < |z| → f z = 0) :
    ∃ Γ : ℕ → ℝ → LineSupportedHolderProfile 2 α (M + 1),
      (∀ j a, |a| < 1 → (Γ j a).onReal = fun x => iteratedDeriv j f (x + a)) ∧
      (∀ j a, |a| < 1 → HasDerivAt (Γ j) (Γ (j + 1) a) a) ∧
      (∀ i j a, |a| < 1 → ContDiffAt ℝ (i : ℕ) (Γ j) a) ∧
      (∀ i j a, |a| < 1 → iteratedDeriv i (Γ j) a = Γ (i + j) a) := by
  classical
  let P := LineSupportedHolderProfile 2 α (M + 1)
  have hSupport : HasCompactSupport f := by
    show IsCompact (tsupport f)
    apply (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro z hz
    by_contra hz'
    exact (Function.mem_support.mp hz) (hs z (lt_of_not_ge fun h => hz' (abs_le.mp h)))
  choose B hB hBound using fun j => iteratedDeriv_abs_bounded hf hSupport j
  let jet (j : ℕ) (a : ℝ) : ℝ → ℝ := fun x => iteratedDeriv j f (x + a)
  let L (j : ℕ) := ∑ k ∈ Finset.range 4, B (k + j)
  have hL₀ (j : ℕ) : 0 ≤ L j := Finset.sum_nonneg fun k _ => hB (k + j)
  have hL (j : ℕ) (a : ℝ) : HolderBounds α (2 * L j) (jet j a) := by
    apply holderBounds_of_three_jets hα₀ hα₁ (hL₀ j) (translateJet_contDiff hf j a)
    intro k hk x
    change |iteratedDeriv k (fun y => iteratedDeriv j f (y + a)) x| ≤ L j
    rw [iteratedDeriv_comp_add_const, iteratedDeriv_add_order]
    exact (hBound (k + j) (x + a)).trans
      (Finset.single_le_sum (fun l _ => hB (l + j)) (Finset.mem_range.mpr (by omega : k < 4)))
  have hJetSupport (j : ℕ) (a : ℝ) (ha : |a| < 1) (x : ℝ)
      (hx : x ∉ Icc (-(M + 1)) (M + 1)) : jet j a x = 0 := by
    have hAbs : M + 1 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    have hTriangle : |x| ≤ |x + a| + |a| := by
      simpa only [← sub_eq_add_neg, add_sub_cancel_right, abs_neg] using abs_add_le (x + a) (-a)
    exact jet_zero_of_outside hs j (by linarith only [hAbs, ha, hTriangle])
  let Γ (j : ℕ) (a : ℝ) : P := if ha : |a| < 1 then
    (hL j a).toSupported (hJetSupport j a ha) else 0
  have hEval (j : ℕ) (a : ℝ) (ha : |a| < 1) : (Γ j a).onReal = jet j a := by
    simp only [Γ, dite_eq_left_of_eq_true (eq_true ha), HolderBounds.toSupported_onReal]
  have hDeriv (j : ℕ) (a : ℝ) (ha : |a| < 1) : HasDerivAt (Γ j) (Γ (j + 1) a) a := by
    let A := ∑ k ∈ Finset.range 4, B (k + j + 2)
    have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => hB (k + j + 2)
    have hRem (d : ℝ) (hd : |a + d| < 1) :
        ‖Γ j (a + d) - Γ j a - d • Γ (j + 1) a‖ ≤ 8 * (A * |d| ^ (2 : ℕ)) := by
      let R : P := Γ j (a + d) - Γ j a - d • Γ (j + 1) a
      have hRaw : R.onReal = fun x => jet j (a + d) x - jet j a x - d * jet (j + 1) a x := by
        funext x
        have hValue (i : ℕ) (s : ℝ) (hS : |s| < 1) :
            LineHolderProfile.eval x (Γ i s).val = jet i s x := congrFun (hEval i s hS) x
        change LineHolderProfile.eval x ((Γ j (a + d)).val - (Γ j a).val - d • (Γ (j + 1) a).val) = _
        rw [map_sub, map_sub, map_smul, hValue j (a + d) hd, hValue j a ha, hValue (j + 1) a ha,
          smul_eq_mul]
      have hFirst : ContDiff ℝ (3 : ℕ) (jet j (a + d)) := translateJet_contDiff hf j (a + d)
      have hBase : ContDiff ℝ (3 : ℕ) (jet j a) := translateJet_contDiff hf j a
      have hNext : ContDiff ℝ (3 : ℕ) (jet (j + 1) a) := translateJet_contDiff hf (j + 1) a
      have hLin : ContDiff ℝ (3 : ℕ) (fun x => d * jet (j + 1) a x) := contDiff_const.mul hNext
      have hRC : ContDiff ℝ (3 : ℕ) R.onReal := by
        rw [hRaw]
        exact (hFirst.sub hBase).sub hLin
      refine norm_le_of_three_jets hα₀ hα₁ (by positivity : 0 ≤ A * |d| ^ (2 : ℕ)) hRC ?_
      intro k hk x
      have hk' : (k : ℕ∞ω) ≤ (3 : ℕ∞ω) := by exact_mod_cast hk
      rw [hRaw, iteratedDeriv_fun_sub ((hFirst.sub hBase).of_le hk').contDiffAt (hLin.of_le hk').contDiffAt,
        iteratedDeriv_fun_sub (hFirst.of_le hk').contDiffAt (hBase.of_le hk').contDiffAt,
        iteratedDeriv_const_mul_field]
      dsimp only [jet]
      simp only [iteratedDeriv_comp_add_const, iteratedDeriv_add_order]
      rw [show x + (a + d) = x + a + d by ring]
      let g := iteratedDeriv (k + j) f
      have hg : ContDiff ℝ (2 : ℕ) g := (contDiff_infty_iteratedDeriv hf (k + j)).of_le (by simp)
      have hSecond (z : ℝ) : |iteratedDeriv 2 g z| ≤ A := by
        change |iteratedDeriv 2 (iteratedDeriv (k + j) f) z| ≤ A
        rw [iteratedDeriv_add_order, show 2 + (k + j) = k + j + 2 by omega]
        exact (hBound (k + j + 2) z).trans
          (Finset.single_le_sum (fun l _ => hB (l + j + 2)) (Finset.mem_range.mpr (by omega : k < 4)))
      have hNextEq : deriv g = iteratedDeriv (k + (j + 1)) f := by
        change deriv (iteratedDeriv (k + j) f) = _
        rw [← iteratedDeriv_succ, Nat.add_assoc]
      have htaylor := abs_taylor_remainder_le hg hA hSecond (x + a) d
      rw [hNextEq] at htaylor
      exact htaylor
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hShift : Tendsto (fun d : ℝ => a + d) (𝓝 0) (𝓝 a) := by
      simpa only [add_zero] using ((continuous_const_add a).continuousAt (x := (0 : ℝ))).tendsto
    have hNear : ∀ᶠ d in 𝓝 (0 : ℝ), |a + d| < 1 :=
      hShift.eventually (Filter.eventually_of_mem
        ((isOpen_lt continuous_abs continuous_const).mem_nhds ha) fun _ hz => hz)
    have hDen : 0 < 8 * A + 1 := by positivity
    filter_upwards [hNear, ball_mem_nhds (0 : ℝ) (div_pos hc hDen)] with d hd hBall
    have hd' : |d| < c / (8 * A + 1) := by
      simpa only [mem_ball, Real.dist_eq, sub_zero] using hBall
    have hSmall : 8 * A * |d| ≤ c := by
      have hMul := (lt_div_iff₀ hDen).mp hd'
      linarith only [hMul, abs_nonneg d]
    calc
      _ ≤ 8 * (A * |d| ^ (2 : ℕ)) := hRem d hd
      _ = (8 * A * |d|) * ‖d‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  let I := Ioo (-1 : ℝ) 1
  have hSmooth (i j : ℕ) : ContDiffOn ℝ i (Γ j) I := by
    induction i generalizing j with
    | zero =>
        rw [Nat.cast_zero, contDiffOn_zero]
        exact fun a ha => (hDeriv j a (abs_lt.mpr ha)).continuousAt.continuousWithinAt
    | succ i ih =>
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen I from isOpen_Ioo)]
        refine ⟨fun a ha => (hDeriv j a (abs_lt.mpr ha)).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        exact (ih (j + 1)).congr fun a ha => (hDeriv j a (abs_lt.mpr ha)).deriv
  have hIter (i j : ℕ) (a : ℝ) (ha : |a| < 1) :
      iteratedDeriv i (Γ j) a = Γ (i + j) a := by
    induction i generalizing a with
    | zero => simp only [iteratedDeriv_zero, zero_add]
    | succ i ih =>
        have he : iteratedDeriv i (Γ j) =ᶠ[𝓝 a] Γ (i + j) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds ha)
            fun z hz => ih z hz
        rw [iteratedDeriv_succ, he.deriv_eq, (hDeriv (i + j) a ha).deriv,
          show i + j + 1 = i + 1 + j by omega]
  refine ⟨Γ, hEval, hDeriv, ?_, hIter⟩
  exact fun i j a ha => (hSmooth i j).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp ha))

/-- The orbit starts at the given cutoff defect, has every finite order in
the strong norm, and its positive-order parameter jets are the spatial jets
of the localized radius. Translation preserves the full Hölder norm. -/
theorem exists_localized_defect_translation_orbit {α M : ℝ} {h : ℝ → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 < M) (hh : ContDiff ℝ ∞ h)
    (w : LineSupportedHolderProfile 2 α (M + 1))
    (hw : w.onReal = fun x => localizedRadius M h x - h 0) :
    ∃ orbit : ℝ → LineSupportedHolderProfile 2 α (M + 1), orbit 0 = w ∧
      (∀ i a, |a| < 1 → ContDiffAt ℝ (i : ℕ) orbit a) ∧
      (∀ a, |a| < 1 → (orbit a).onReal = (fun x => localizedRadius M h (x + a) - h 0)) ∧
      (∀ a, |a| < 1 → ‖orbit a‖ = ‖w‖) ∧
      (∀ i a, 0 < i → |a| < 1 →
        (iteratedDeriv i orbit a).onReal = fun x => iteratedDeriv i (localizedRadius M h) (x + a)) := by
  let f := fun x => localizedRadius M h x - h 0
  have hf : ContDiff ℝ ∞ f := by
    have he : f = fun x => windowCutoff M x * (h x - h 0) := by
      funext x
      simp only [f, localizedRadius, add_sub_cancel_left]
    rw [he]
    exact (contDiff_windowCutoff M).mul (hh.sub contDiff_const)
  have hSupport (x : ℝ) (hx : M < |x|) : f x = 0 := by
    change localizedRadius M h x - h 0 = 0
    rw [localizedRadius_eq_center hM h (by linarith only [hM, hx]), sub_self]
  obtain ⟨Γ, hEval, _, hSmooth, hIter⟩ := exists_line_jet_translation_orbit hα₀ hα₁ hf hSupport
  have hValues (a : ℝ) (ha : |a| < 1) : (Γ 0 a).onReal = fun x => f (x + a) := by
    simpa only [iteratedDeriv_zero] using hEval 0 a ha
  have hInitial : Γ 0 0 = w := by
    apply supported_eq_of_onReal_eq
    simpa only [add_zero, hw] using hValues 0 (by norm_num)
  refine ⟨Γ 0, hInitial, fun i a ha => hSmooth i 0 a ha, hValues, ?_, ?_⟩
  · intro a ha
    have he : (Γ 0 a).val = translateHolderProfile a w.val := by
      apply onReal_injective
      funext x
      change (Γ 0 a).onReal x = liftCircle 0 (axialTranslate a w.val.val) x
      rw [hValues a ha, liftCircle_axialTranslate, ← show w.onReal = liftCircle 0 w.val.val from rfl,
        hw]
    have hZero : translateHolderProfile a (0 : HolderProfile 0 2 α) = 0 := by
      apply Subtype.ext
      exact axialTranslate_zero a
    change ‖(Γ 0 a).val‖ = ‖w.val‖
    rw [he]
    simpa only [hZero, dist_zero_right] using translateHolderProfile_dist a w.val 0
  · intro i a hi ha
    rw [hIter i 0 a ha, add_zero, hEval i a ha]
    have hConst : f = fun x => -h 0 + localizedRadius M h x := by
      funext x
      exact sub_eq_neg_add _ _
    funext x
    rw [hConst, iteratedDeriv_const_add hi]

/-- The strong translation derivatives are exactly the supported cutoff
directions used in the graded partition estimates. -/
theorem exists_graded_localized_translation (C : ℝ) (hC : 0 ≤ C) :
    ∃ K > (0 : ℝ), ∀ {M u α D : ℝ} {h : ℝ → ℝ},
      16 ≤ M → 0 < u → u ≤ 1 → 0 ≤ α → α ≤ 1 → D * u ^ α ≤ 1 → h 0 = 1 →
      ContDiff ℝ ∞ h →
      (∀ x, |x| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j h x| ≤ C * u ^ j) →
      (∀ x, |x| ≤ M → ∀ j, 5 ≤ j → j ≤ 7 → |iteratedDeriv j h x| ≤ C * D * u ^ (4 + α)) →
      let b := localizedRadius M h
      let N := M / 16
      let P := LineSupportedHolderProfile 2 α (M + 1)
      ∃ (w : P) (orbit : ℝ → P), w.onReal = (fun x => b x - 1) ∧ ‖w‖ ≤ K * (M * u) ∧
        orbit 0 = w ∧ (∀ i a, |a| < 1 → ContDiffAt ℝ (i : ℕ) orbit a) ∧
        (∀ a, |a| < 1 → (orbit a).onReal = (fun x => b (x + a) - 1)) ∧
        (∀ a, |a| < 1 → ‖orbit a‖ = ‖w‖) ∧
        (∀ i a, 0 < i → |a| < 1 →
          (iteratedDeriv i orbit a).onReal = fun x => iteratedDeriv i b (x + a)) ∧
        ∀ i, 1 ≤ i → i ≤ 4 → ∃ inner outer : P,
          inner.onReal = (fun x => windowCutoff N x * iteratedDeriv i h x) ∧
          outer.onReal = (fun x => (1 - windowCutoff N x) * iteratedDeriv i b x) ∧
          iteratedDeriv i orbit 0 = inner + outer ∧
          ‖inner‖ ≤ K * u ^ i ∧ ‖outer‖ ≤ K * (M * u) ∧
          (∀ x, |x| ≤ N / 2 → outer.onReal x = 0) := by
  obtain ⟨K, hK, hCutoff⟩ := exists_graded_frame_cutoff_profiles C hC
  refine ⟨K, hK, ?_⟩
  intro M u α D h hM hu₀ hu₁ hα₀ hα₁ hSmall hZero hh hLow hHigh
  obtain ⟨w, hw, hW, hDirections⟩ := hCutoff hM hu₀ hu₁ hα₀ hα₁ hSmall hZero
    (hh.of_le (by norm_num)) hLow hHigh
  have hw' : w.onReal = (fun x => localizedRadius M h x - h 0) := by
    simpa only [hZero] using hw
  obtain ⟨orbit, hOrbit, hSmooth, hValue, hNorm, hJets⟩ :=
    exists_localized_defect_translation_orbit hα₀ hα₁ (by linarith only [hM]) hh w hw'
  refine ⟨w, orbit, hw, hW, hOrbit, hSmooth, ?_, hNorm, hJets, ?_⟩
  · intro a ha
    simpa only [hZero] using hValue a ha
  · intro i hi hi₄
    obtain ⟨v, inner, outer, hv, hInner, hOuter, hSplit, _, hINorm, hONorm, hOZero⟩ := hDirections i hi hi₄
    have hDirection : iteratedDeriv i orbit 0 = v := by
      apply supported_eq_of_onReal_eq
      simpa only [hv, add_zero] using hJets i 0 (by omega) (by norm_num)
    exact ⟨inner, outer, hInner, hOuter, hDirection.trans hSplit, hINorm, hONorm, hOZero⟩

end DropFormation.Manuscript.AppD.Lemma02LineTranslation
