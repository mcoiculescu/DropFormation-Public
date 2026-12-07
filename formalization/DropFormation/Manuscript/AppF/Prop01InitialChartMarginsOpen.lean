import DropFormation.Manuscript.AppF.Lemma06Stationary
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import DropFormation.Manuscript.S06.Prop01Tension

/-!
# Open initial signed-chart margins

Continuity of inverse jets preserves the strict derivative bounds on
a fixed interval containing the nearby moving necks.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set Filter Similarity
open scoped Topology
open Lemma06ChartLimit (signedChart signedChart_at_minimum hasDerivAt_signedChart_normalized_at_minimum)
open DropFormation.Manuscript.S06.Prop01Tension (labelBracket)

theorem eventually_forall_compact {A : Type*} [TopologicalSpace A]
    {a₀ : A} {K : Set ℝ} {U : Set (A × ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (h : ∀ x ∈ K, (a₀, x) ∈ U) : ∀ᶠ a in 𝓝 a₀, ∀ x ∈ K, (a, x) ∈ U := by
  have hProd : ({a₀} : Set A) ×ˢ K ⊆ U := by
    rintro ⟨a, x⟩ hx
    have ha : a = a₀ := mem_singleton_iff.mp hx.1
    subst a
    exact h x hx.2
  obtain ⟨V, W, hV, _, hAV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hProd
  exact Filter.Eventually.mono (hV.mem_nhds (hAV (mem_singleton a₀))) fun a ha x hx =>
    hVW ⟨ha, hKW hx⟩

/-- If the model inverse is the identity on a collar of the common
interval, the manuscript's strict initial margins hold on every nearby
moving closed interval. -/
theorem eventually_initial_signed_inverse_margins {A : Type*} [TopologicalSpace A]
    {a₀ : A} {S : A → ℝ → ℝ} {L : A → ℝ} {R R₁ : ℝ}
    (hS : JointSpatialJets 4 S) (hL : ContinuousAt L a₀) (hL₀ : 0 < L a₀)
    (hR : L a₀ < R) (hR₁ : R < R₁)
    (hModel : ∀ y, |y| < R₁ → S a₀ y = y) :
    ∀ᶠ a in 𝓝 a₀, 0 < L a ∧ ∀ y ∈ Icc (-L a) (L a),
      2 / 3 < deriv (S a) y ∧ deriv (S a) y < 3 / 2 ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 4 → labelBracket y ^ (j - 1) * |iteratedDeriv j (S a) y| < 1 / 2 := by
  let K := Icc (-R) R
  have hK : IsCompact K := isCompact_Icc
  have hGerm (y : ℝ) (hy : y ∈ K) : S a₀ =ᶠ[𝓝 y] fun x => x := by
    have hNear : {x : ℝ | |x| < R₁} ∈ 𝓝 y :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds ((abs_le.mpr hy).trans_lt hR₁)
    exact Filter.Eventually.mono hNear hModel
  have hOne (y : ℝ) (hy : y ∈ K) : deriv (S a₀) y = 1 := by
    have h := Filter.EventuallyEq.iteratedDeriv_eq 1 (hGerm y hy)
    rw [iteratedDeriv_fun_id] at h
    norm_num [iteratedDeriv_one] at h
    exact h
  have hZero (j : ℕ) (hj : 2 ≤ j) (y : ℝ) (hy : y ∈ K) : iteratedDeriv j (S a₀) y = 0 := by
    have h := (hGerm y hy).iteratedDeriv_eq (n := j)
    have hj₀ : j ≠ 0 := by omega
    have hj₁ : j ≠ 1 := by omega
    simpa only [iteratedDeriv_fun_id, hj₀, hj₁, ite_false] using h
  have hSlope : Continuous (fun p : A × ℝ => deriv (S p.1) p.2) := by
    simpa only [iteratedDeriv_one] using hS.joint 1 (by norm_num)
  have hSlopeNear : ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, 2 / 3 < deriv (S a) y ∧ deriv (S a) y < 3 / 2 := by
    apply eventually_forall_compact hK ((isOpen_lt continuous_const hSlope).inter
      (isOpen_lt hSlope continuous_const))
    intro y hy
    change (2 / 3 < deriv (S a₀) y) ∧ deriv (S a₀) y < 3 / 2
    rw [hOne y hy]
    norm_num
  have hSmall (j : ℕ) (hj₀ : 2 ≤ j) (hj₁ : j ≤ 4) :
      ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, labelBracket y ^ (j - 1) * |iteratedDeriv j (S a) y| < 1 / 2 := by
    have hWeight : Continuous (fun p : A × ℝ => labelBracket p.2 ^ (j - 1)) :=
      (((continuous_const.add (continuous_snd.pow 2)).sqrt).pow _)
    apply eventually_forall_compact hK (isOpen_lt (hWeight.mul (hS.joint j hj₁).abs) continuous_const)
    intro y hy
    change labelBracket y ^ (j - 1) * |iteratedDeriv j (S a₀) y| < 1 / 2
    rw [hZero j hj₀ y hy]
    norm_num
  have hLpos := continuousAt_const.eventually_lt hL hL₀
  have hLupper := hL.tendsto.eventually_lt_const hR
  filter_upwards [hLpos, hLupper, hSlopeNear, hSmall 2 (by norm_num) (by norm_num),
    hSmall 3 (by norm_num) (by norm_num), hSmall 4 (by norm_num) (by norm_num)] with a ha hRa hSl h₂ h₃ h₄
  refine ⟨ha, fun y hy => ?_⟩
  have hyK : y ∈ K := ⟨(neg_le_neg hRa.le).trans hy.1, hy.2.trans hRa.le⟩
  refine ⟨(hSl y hyK).1, (hSl y hyK).2, ?_⟩
  intro j hj₂ hj₄
  interval_cases j
  · exact h₂ y hyK
  · exact h₃ y hyK
  · exact h₄ y hyK

/-- An increasing extension of the actual forward signed coordinate
recovers the exact distinguished height on the full signed interval. -/
theorem signed_inverse_recovers_height {δ a b : ℝ} (hδ : 2 < δ)
    (X : ℝ → ℝ) (e : ℝ ≃o ℝ) (hHeight : ∀ x ∈ Icc a b, 1 ≤ X x)
    (hChart : EqOn e (fun x => signedChart δ 0 (X x) x) (Icc a b)) :
    e.symm '' Icc (e a) (e b) = Icc a b ∧
      ∀ y ∈ Icc (e a) (e b), X (e.symm y) = profile δ hδ y := by
  have hRange : e.symm '' Icc (e a) (e b) = Icc a b := by
    rw [e.symm.image_Icc, e.symm_apply_apply, e.symm_apply_apply]
  refine ⟨hRange, fun y hy => ?_⟩
  have hx : e.symm y ∈ Icc a b := hRange ▸ mem_image_of_mem e.symm hy
  have hSigned := hChart hx
  rw [e.apply_symm_apply] at hSigned
  have hAbs : |signedChart δ 0 (X (e.symm y)) (e.symm y)| =
      heightCoordinate δ (X (e.symm y)) := by
    have hNonneg := heightCoordinate_nonneg hδ (hHeight _ hx)
    unfold signedChart
    split_ifs
    · rw [abs_neg, abs_of_nonneg hNonneg]
    · exact abs_of_nonneg hNonneg
  apply (strictMonoOn_heightCoordinate hδ).injOn (hHeight _ hx) (one_le_profile δ hδ y)
  calc
    _ = |signedChart δ 0 (X (e.symm y)) (e.symm y)| := hAbs.symm
    _ = |y| := congrArg abs hSigned.symm
    _ = heightCoordinate δ (profile δ hδ y) := (heightCoordinate_profile δ hδ y).symm

/-- The curvature normalization fixes the center and sets the derivative
of the signed inverse there equal to one. -/
theorem signed_inverse_at_center {δ a b : ℝ} (hδ : 2 < δ) (ha : a < 0) (hb : 0 < b)
    (X : ℝ → ℝ) (e : ℝ ≃o ℝ) (hX : ContDiff ℝ 2 X) (hMin : X 0 = 1)
    (hCritical : deriv X 0 = 0)
    (hCurvature : deriv (deriv X) 0 = deriv (deriv (profile δ hδ)) 0)
    (hChart : EqOn e (fun x => signedChart δ 0 (X x) x) (Icc a b)) :
    e.symm 0 = 0 ∧ HasDerivAt e.symm 1 0 := by
  have hZero : e 0 = 0 := by
    calc
      e 0 = signedChart δ 0 (X 0) 0 := hChart ⟨ha.le, hb.le⟩
      _ = 0 := by rw [hMin, signedChart_at_minimum]
  have hSymmZero : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, hZero]
  have hForward : HasDerivAt (fun x => signedChart δ 0 (X x) x) 1 0 := by
    have h := hasDerivAt_signedChart_normalized_at_minimum hδ hX hMin hCritical
      zero_lt_one (by simpa only [one_pow, div_one] using hCurvature)
    simpa only [inv_one] using h
  have hGerm : (e : ℝ → ℝ) =ᶠ[𝓝 0] fun x => signedChart δ 0 (X x) x :=
    Filter.Eventually.mono (Icc_mem_nhds ha hb) hChart
  have hDerivative := hForward.congr_of_eventuallyEq hGerm
  have hInverse := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (show HasDerivAt e (1 : ℝ) (e.symm 0) from hSymmZero.symm ▸ hDerivative)
    one_ne_zero (Eventually.of_forall e.apply_symm_apply)
  exact ⟨hSymmZero, by simpa only [inv_one] using hInverse⟩

/-- The supremum of the absolute spatial jet on the fixed core. -/
def initialCoreJetSup (X : ℝ → ℝ) (j : ℕ) : ℝ :=
  sSup ((fun x => |iteratedDeriv j X x|) '' Icc (-1 : ℝ) 1)

theorem continuous_initialCoreJetSup {A : Type*} [TopologicalSpace A] {X : A → ℝ → ℝ}
    {n j : ℕ} (hX : JointSpatialJets n X) (hj : j ≤ n) :
    Continuous (fun a => initialCoreJetSup (X a) j) :=
  (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).continuous_sSup ((hX.joint j hj).abs)

/-- Any fixed positive core-jet margin about the model persists. In
particular this gives the two half-unit margins of Proposition F.1. -/
theorem eventually_initial_core_jet_margin {A : Type*} [TopologicalSpace A] {X : A → ℝ → ℝ}
    {a₀ : A} {n j : ℕ} (hX : JointSpatialJets n X) (hj : j ≤ n) {R η : ℝ}
    (hR : 1 < R) (hη : 0 < η) (f : ℝ → ℝ)
    (hModel : EqOn (X a₀) f (Ioo (-R) R)) :
    ∀ᶠ a in 𝓝 a₀, initialCoreJetSup (X a) j < initialCoreJetSup f j + η := by
  have hEq : initialCoreJetSup (X a₀) j = initialCoreJetSup f j := by
    unfold initialCoreJetSup
    congr 1
    apply image_congr
    intro x hx
    have hxR : x ∈ Ioo (-R) R :=
      ⟨(neg_lt_neg hR).trans_le hx.1, hx.2.trans_lt hR⟩
    have hGerm : X a₀ =ᶠ[𝓝 x] f :=
      Filter.Eventually.mono (Ioo_mem_nhds hxR.1 hxR.2) hModel
    exact congrArg abs (Filter.EventuallyEq.iteratedDeriv_eq j hGerm)
  have hAt := (continuous_initialCoreJetSup hX hj).continuousAt (x := a₀)
  exact hAt.tendsto.eventually_lt_const (by rw [hEq]; linarith)

end DropFormation.Manuscript.AppF
