import DropFormation.Manuscript.AppF.Lemma02ShapeComp
import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.AppF.Lemma05SpatialJets
import DropFormation.Manuscript.S04.Prop02SignedLaw
import DropFormation.Manuscript.S06.Prop01Tension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases

/-!
The weighted inverse-chart jet equation on the signed branches. Spatial
differentiation is carried out in a fixed physical volume-label neighborhood.
Four derivatives suffice because the speed is differentiated in those labels
before the inverse chart is recovered.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapSignedWeightedEquation

open Function Filter Metric Set
open scoped BigOperators ContDiff Topology
open AppF (JointSpatialJets)
open AppF.Lemma05SpatialJets (ContinuousSpatialJetsOn)
open AppF.Lemma05MixedTime (hasDerivWithinAt_iteratedDeriv_of_timeDerivative)
open S06.Prop01Tension (labelBracket)

private theorem exists_spatial_compression (s r : ℝ) (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, ψ y ∈ ball s r) ∧ ψ =ᶠ[𝓝 s] id := by
  let χ : ContDiffBump s := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ (y : ℝ) := s + (y - s) * χ y
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul χ.contDiff)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro y
    have hAbs : |ψ y - s| = |y - s| * χ y := by
      rw [show ψ y - s = (y - s) * χ y by dsimp [ψ]; ring, abs_mul,
        abs_of_nonneg (χ.nonneg' y)]
    rw [mem_ball, Real.dist_eq, hAbs]
    by_cases h : |y - s| < r
    · exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans_lt h
    · have hχ : χ y = 0 := χ.zero_of_le_dist (by
        simpa only [Real.dist_eq] using not_lt.mp h)
      simpa only [hχ, mul_zero] using hr
  · filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y = 1 at hy
    change s + (y - s) * χ y = y
    rw [hy, mul_one]
    ring

private theorem jointSpatialJets_comp_spatial {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : T → ℝ → ℝ} {I : Set ℝ} {ψ : ℝ → ℝ}
    (hF : ContinuousSpatialJetsOn n F (univ ×ˢ I))
    (hψ : ContDiff ℝ n ψ) (hI : ∀ y, ψ y ∈ I) :
    JointSpatialJets n (fun t y => F t (ψ y)) := by
  let A (p : T × ℝ) := (p.1, ψ p.2)
  have hA : Continuous A := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  have hMem (p : T × ℝ) : A p ∈ univ ×ˢ I := ⟨mem_univ _, hI _⟩
  have hAt (t : T) (y : ℝ) : ContDiffAt ℝ n (F t) (ψ y) :=
    hF.1 (A (t, y)) (hMem (t, y))
  refine ⟨fun t => contDiff_iff_contDiffAt.mpr fun y => (hAt t y).comp y hψ.contDiffAt, ?_⟩
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  have hOuter (i : ℕ) (hi : i ≤ n) :
      Continuous (fun p : T × ℝ => iteratedDeriv i (F p.1) (ψ p.2)) :=
    (hF.2 i hi).comp_continuous hA hMem
  have hInner (i : ℕ) (hi : i ≤ n) :
      Continuous (fun p : T × ℝ => iteratedDeriv i ψ p.2) :=
    (hψ.continuous_iteratedDeriv i (by exact_mod_cast hi)).comp continuous_snd
  have hTerm (c : OrderedFinpartition j) (_ : c ∈ Finset.univ) :
      Continuous (fun p : T × ℝ => iteratedDeriv c.length (F p.1) (ψ p.2) *
        ∏ i, iteratedDeriv (c.partSize i) ψ p.2) :=
    (hOuter c.length (c.length_le.trans hj)).mul
      (continuous_finsetProd _ fun i _ => hInner (c.partSize i) ((c.partSize_le i).trans hj))
  have hEq : (fun p : T × ℝ => iteratedDeriv j (fun y => F p.1 (ψ y)) p.2) =
      fun p => ∑ c : OrderedFinpartition j, iteratedDeriv c.length (F p.1) (ψ p.2) *
        ∏ i, iteratedDeriv (c.partSize i) ψ p.2 := by
    funext p
    exact iteratedDeriv_comp_eq_sum_orderedFinpartition (hAt p.1 p.2) hψ.contDiffAt hj'
  rw [hEq]
  exact continuous_finsetSum _ hTerm

/-- Time differentiation commutes with spatial jets on a fixed local label
interval. A smooth compression equal to the identity near the evaluation point
reduces the assertion to the mixed-time lemma in Appendix F. -/
theorem hasDerivWithinAt_local_spatialJet {times : Set ℝ} (hTimes : OrdConnected times)
    {F G : ℝ → ℝ → ℝ} {s r : ℝ} (hr : 0 < r) {n : ℕ}
    (hF : ContinuousSpatialJetsOn n (fun (t : times) => F t) (univ ×ˢ ball s r))
    (hG : ContinuousSpatialJetsOn n (fun (t : times) => G t) (univ ×ˢ ball s r))
    (hTime : ∀ t ∈ times, ∀ y ∈ ball s r,
      HasDerivWithinAt (fun τ => F τ y) (G t y) times t)
    {t : ℝ} (ht : t ∈ times) :
    HasDerivWithinAt (fun τ => iteratedDeriv n (F τ) s) (iteratedDeriv n (G t) s) times t := by
  obtain ⟨ψ, hψ, hRange, hEq⟩ := exists_spatial_compression s r hr
  have hψn : ContDiff ℝ n ψ := hψ.of_le (by simp)
  have hF' := jointSpatialJets_comp_spatial hF hψn hRange
  have hG' := jointSpatialJets_comp_spatial hG hψn hRange
  have hDiff (τ : ℝ) (hτ : τ ∈ times) (y : ℝ) :
      HasDerivWithinAt (fun v => F v (ψ y)) (G τ (ψ y)) times τ :=
    hTime τ hτ (ψ y) (hRange y)
  have hMixed := hasDerivWithinAt_iteratedDeriv_of_timeDerivative hTimes hF' hG' hDiff ⟨t, ht⟩ s
  have hEqJet (H : ℝ → ℝ) :
      iteratedDeriv n (fun y => H (ψ y)) s = iteratedDeriv n H s := by
    apply Filter.EventuallyEq.iteratedDeriv_eq n
    filter_upwards [hEq] with y hy
    exact congrArg H hy
  exact (hMixed.congr_of_mem (fun τ _ => (hEqJet (F τ)).symm) ht).congr_deriv (hEqJet (G t))

private theorem iteratedDeriv_comp_one {F L : ℝ → ℝ} {s : ℝ}
    (hF : ContDiffAt ℝ 4 F (L s)) (hL : ContDiffAt ℝ 4 L s) :
    iteratedDeriv 1 (F ∘ L) s = iteratedDeriv 1 F (L s) * iteratedDeriv 1 L s := by
  simp only [iteratedDeriv_one]
  exact ((hF.differentiableAt (by norm_num)).hasDerivAt.comp s
    (hL.differentiableAt (by norm_num)).hasDerivAt).deriv

private theorem iteratedDeriv_comp_two' {F L : ℝ → ℝ} {s : ℝ}
    (hF : ContDiffAt ℝ 4 F (L s)) (hL : ContDiffAt ℝ 4 L s) :
    iteratedDeriv 2 (F ∘ L) s =
      iteratedDeriv 2 F (L s) * (iteratedDeriv 1 L s)^2 +
        iteratedDeriv 1 F (L s) * iteratedDeriv 2 L s := by
  simpa only [iteratedDeriv_one] using
    iteratedDeriv_comp_two (hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
      (hL.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))

private theorem iteratedDeriv_comp_three' {F L : ℝ → ℝ} {s : ℝ}
    (hF : ContDiffAt ℝ 4 F (L s)) (hL : ContDiffAt ℝ 4 L s) :
    iteratedDeriv 3 (F ∘ L) s =
      iteratedDeriv 3 F (L s) * (iteratedDeriv 1 L s)^3 +
        3 * iteratedDeriv 2 F (L s) * iteratedDeriv 1 L s * iteratedDeriv 2 L s +
        iteratedDeriv 1 F (L s) * iteratedDeriv 3 L s := by
  simp only [iteratedDeriv_one]
  rw [iteratedDeriv_comp_three (hF.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
    (hL.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))]
  ring

/-- A spatial derivative of the inverse chart evaluated at a fixed label. -/
def chartJet (k : ℕ) (S L : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  iteratedDeriv k (S t) (L t s)

/-- The manuscript's Japanese-bracket weighted inverse-chart derivative. -/
def weightedJet (k : ℕ) (S L : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  labelBracket (L t s) ^ (k - 1) * chartJet k S L s t

/-- The first weighted jet is the spatial slope used in Proposition 4.2. -/
theorem weightedJet_one_eq_slope {S L : ℝ → ℝ → ℝ} {s t slope : ℝ}
    (hSlope : HasDerivAt (S t) slope (L t s)) : weightedJet 1 S L s t = slope := by
  simp [weightedJet, chartJet, iteratedDeriv_one, hSlope.deriv]

/-- The log-length modulation makes the affine slope in physical labels
solve the scalar length-inverse equation. -/
theorem hasDerivWithinAt_inverseScale {I : Set ℝ} {l : ℝ → ℝ} {a t : ℝ}
    (h₀ : l t ≠ 0) (hl : HasDerivWithinAt l (-a * l t) I t) :
    HasDerivWithinAt (fun v => (l v)⁻¹) (a * (l t)⁻¹) I t := by
  refine (hl.fun_inv h₀).congr_deriv ?_
  field_simp [h₀]

/-- Away from the centre the checked normalized height law gives the actual
fixed-label velocity, including the unmodulated closure quotient. -/
theorem hasDerivAt_fixedLabelFlow {δ t p m R : ℝ} (hδ : 2 < δ) (hm : 0 < m)
    {L : ℝ → ℝ} (hL₀ : L t ≠ 0) (hL : DifferentiableAt ℝ L t)
    (hH : let x := Similarity.profile δ hδ (L t)
      let q := Similarity.qOfDelta δ + p
      HasDerivAt (fun v => Similarity.profile δ hδ (L v))
        ((q - 1) * x + 1 - q / x + R / (m * x)) t) :
    HasDerivAt L
      (Similarity.responseRate δ * L t + p * L t * (1 + Similarity.responseModulation δ hδ (L t)) +
        R / (m * Similarity.profile δ hδ (L t) * deriv (Similarity.profile δ hδ) (L t))) t :=
  hL.hasDerivAt.congr_deriv
    (S04.Prop02SignedLaw.signedLabel_derivative_eq_velocity hδ hm hL₀ hL.hasDerivAt hH)

private def inverseOne (b P : ℝ) : ℝ := b / P

private def inverseTwo (b P Q : ℝ) : ℝ := -(b * Q) / P ^ 3

private def inverseThree (b P Q R : ℝ) : ℝ :=
  b * (3 * Q ^ 2 - P * R) / P ^ 5

private def inverseFour (b P Q R T : ℝ) : ℝ :=
  b * (-(15 * Q ^ 3) + 10 * P * Q * R - P ^ 2 * T) / P ^ 7

private theorem iteratedDeriv_affine (b d s : ℝ) {k : ℕ} (hk : 0 < k) :
    iteratedDeriv k (fun y : ℝ => b * y + d) s = if k = 1 then b else 0 := by
  have heq : (fun y : ℝ => b * y + d) = fun y => d + b * id y := by
    funext y
    exact add_comm _ _
  rw [heq, iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field, iteratedDeriv_id]
  have hne : k ≠ 0 := Nat.ne_of_gt hk
  by_cases h : k = 1 <;> simp [hne, h]

set_option maxHeartbeats 1000000 in
private theorem inverse_chart_jets_of_affine_germ {S L : ℝ → ℝ} {s b d : ℝ}
    (hS : ContDiffAt ℝ 4 S (L s)) (hL : ContDiffAt ℝ 4 L s)
    (hInv : S ∘ L =ᶠ[𝓝 s] fun y => b * y + d)
    (hP : iteratedDeriv 1 L s ≠ 0) :
    let P := iteratedDeriv 1 L s
    let Q := iteratedDeriv 2 L s
    let R := iteratedDeriv 3 L s
    let T := iteratedDeriv 4 L s
    iteratedDeriv 1 S (L s) = inverseOne b P ∧
    iteratedDeriv 2 S (L s) = inverseTwo b P Q ∧
    iteratedDeriv 3 S (L s) = inverseThree b P Q R ∧
    iteratedDeriv 4 S (L s) = inverseFour b P Q R T := by
  let P := iteratedDeriv 1 L s
  let Q := iteratedDeriv 2 L s
  let R := iteratedDeriv 3 L s
  let T := iteratedDeriv 4 L s
  let J (j : ℕ) := iteratedDeriv j S (L s)
  have hN (k : ℕ) (hk : 0 < k) :
      iteratedDeriv k (S ∘ L) s = if k = 1 then b else 0 :=
    (hInv.iteratedDeriv_eq k).trans (iteratedDeriv_affine b d s hk)
  have h₁ : J 1 * P = b := (iteratedDeriv_comp_one hS hL).symm.trans
    (by simpa using hN 1 (by norm_num))
  have h₂ : J 2 * P ^ 2 + J 1 * Q = 0 :=
    (iteratedDeriv_comp_two' hS hL).symm.trans (by simpa using hN 2 (by norm_num))
  have h₃ : J 3 * P ^ 3 + 3 * J 2 * P * Q + J 1 * R = 0 :=
    (iteratedDeriv_comp_three' hS hL).symm.trans (by simpa using hN 3 (by norm_num))
  have h₄ : J 4 * P ^ 4 + 6 * J 3 * P ^ 2 * Q + J 2 * (3 * Q ^ 2 + 4 * P * R) +
      J 1 * T = 0 :=
    (AppF.Lemma02ShapeComp.iteratedDeriv_comp_four hS hL).symm.trans
      (by simpa using hN 4 (by norm_num))
  have hJ₁ : J 1 = inverseOne b P := (eq_div_iff hP).mpr h₁
  have hJ₂ : J 2 = inverseTwo b P Q := by
    calc
      J 2 = -(J 1 * Q) / P ^ 2 := (eq_div_iff (pow_ne_zero _ hP)).mpr (by linarith only [h₂])
      _ = inverseTwo b P Q := by
        rw [hJ₁]
        unfold inverseOne inverseTwo
        field_simp [hP]
  have hJ₃ : J 3 = inverseThree b P Q R := by
    calc
      J 3 = -(3 * J 2 * P * Q + J 1 * R) / P ^ 3 :=
        (eq_div_iff (pow_ne_zero _ hP)).mpr (by linarith only [h₃])
      _ = inverseThree b P Q R := by
        rw [hJ₁, hJ₂]
        unfold inverseOne inverseTwo inverseThree
        field_simp [hP]
        ring
  have hJ₄ : J 4 = inverseFour b P Q R T := by
    calc
      J 4 = -(6 * J 3 * P ^ 2 * Q + J 2 * (3 * Q ^ 2 + 4 * P * R) + J 1 * T) / P ^ 4 :=
        (eq_div_iff (pow_ne_zero _ hP)).mpr (by linarith only [h₄])
      _ = inverseFour b P Q R T := by
        rw [hJ₁, hJ₂, hJ₃]
        unfold inverseOne inverseTwo inverseThree inverseFour
        field_simp [hP]
        ring
  exact ⟨hJ₁, hJ₂, hJ₃, hJ₄⟩

set_option maxHeartbeats 1500000 in
private theorem hasDerivWithinAt_inverse_jet_formulas {I : Set ℝ} {t a u₁ u₂ u₃ u₄ : ℝ}
    {b P Q R T : ℝ → ℝ} (hP₀ : P t ≠ 0)
    (hb : HasDerivWithinAt b (a * b t) I t)
    (hP : HasDerivWithinAt P (u₁ * P t) I t)
    (hQ : HasDerivWithinAt Q (u₂ * P t ^ 2 + u₁ * Q t) I t)
    (hR : HasDerivWithinAt R (u₃ * P t ^ 3 + 3 * u₂ * P t * Q t + u₁ * R t) I t)
    (hT : HasDerivWithinAt T
      (u₄ * P t ^ 4 + 6 * u₃ * P t ^ 2 * Q t +
        u₂ * (3 * Q t ^ 2 + 4 * P t * R t) + u₁ * T t) I t) :
    let J₁ := fun v => inverseOne (b v) (P v)
    let J₂ := fun v => inverseTwo (b v) (P v) (Q v)
    let J₃ := fun v => inverseThree (b v) (P v) (Q v) (R v)
    let J₄ := fun v => inverseFour (b v) (P v) (Q v) (R v) (T v)
    HasDerivWithinAt J₁ ((a - u₁) * J₁ t) I t ∧
    HasDerivWithinAt J₂ ((a - 2 * u₁) * J₂ t - u₂ * J₁ t) I t ∧
    HasDerivWithinAt J₃ ((a - 3 * u₁) * J₃ t - 3 * u₂ * J₂ t - u₃ * J₁ t) I t ∧
    HasDerivWithinAt J₄ ((a - 4 * u₁) * J₄ t - 6 * u₂ * J₃ t - 4 * u₃ * J₂ t - u₄ * J₁ t) I t := by
  have hD₁ := hb.fun_div hP hP₀
  have hD₂ := (hb.fun_mul hQ).neg.fun_div (hP.fun_pow 3) (pow_ne_zero _ hP₀)
  have hN₃ := ((hQ.fun_pow 2).const_mul 3).sub (hP.fun_mul hR)
  have hD₃ := (hb.fun_mul hN₃).fun_div (hP.fun_pow 5) (pow_ne_zero _ hP₀)
  have hN₄ := (((hQ.fun_pow 3).const_mul 15).neg.add
    (((hP.const_mul 10).fun_mul hQ).fun_mul hR)).sub ((hP.fun_pow 2).fun_mul hT)
  have hD₄ := (hb.fun_mul hN₄).fun_div (hP.fun_pow 7) (pow_ne_zero _ hP₀)
  refine ⟨hD₁.congr_deriv ?_, hD₂.congr_deriv ?_, hD₃.congr_deriv ?_, hD₄.congr_deriv ?_⟩
  all_goals
    dsimp only [inverseOne, inverseTwo, inverseThree, inverseFour]
    norm_num
    field_simp [hP₀] <;> ring

/-- A spatial velocity derivative evaluated along the fixed-label curve. -/
def velocityJet (j : ℕ) (U L : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  iteratedDeriv j (U t) (L t s)

set_option maxHeartbeats 1500000 in
/-- The four unweighted material equations for the inverse chart. The local
identity between the chart and the fixed physical label is affine, with
slope whose derivative is its product with the coordinate dilation rate. -/
theorem hasDerivWithinAt_chartJets {times : Set ℝ} (hTimes : OrdConnected times)
    {S L U : ℝ → ℝ → ℝ} {a b d : ℝ → ℝ} {s r : ℝ} (hr : 0 < r)
    (hL : ContinuousSpatialJetsOn 4 (fun (t : times) => L t) (univ ×ˢ ball s r))
    (hFlux : ContinuousSpatialJetsOn 4 (fun (t : times) y => U t (L t y)) (univ ×ˢ ball s r))
    (hS : ∀ t ∈ times, ContDiffAt ℝ 4 (S t) (L t s))
    (hFlow : ∀ t ∈ times, ∀ y ∈ ball s r,
      HasDerivWithinAt (fun τ => L τ y) (U t (L t y)) times t)
    (hAffine : ∀ t ∈ times, S t ∘ L t =ᶠ[𝓝 s] fun y => b t * y + d t)
    (hB₀ : ∀ t ∈ times, b t ≠ 0)
    {t : ℝ} (ht : t ∈ times) (hU : ContDiffAt ℝ 4 (U t) (L t s))
    (hb : HasDerivWithinAt b (a t * b t) times t) :
    let J (k : ℕ) := chartJet k S L s
    let Uj (j : ℕ) := velocityJet j U L s t
    HasDerivWithinAt (J 1) ((a t - Uj 1) * J 1 t) times t ∧
    HasDerivWithinAt (J 2) ((a t - 2 * Uj 1) * J 2 t - Uj 2 * J 1 t) times t ∧
    HasDerivWithinAt (J 3) ((a t - 3 * Uj 1) * J 3 t - 3 * Uj 2 * J 2 t - Uj 3 * J 1 t)
      times t ∧
    HasDerivWithinAt (J 4) ((a t - 4 * Uj 1) * J 4 t - 6 * Uj 2 * J 3 t - 4 * Uj 3 * J 2 t -
      Uj 4 * J 1 t) times t := by
  let P (k : ℕ) (v : ℝ) := iteratedDeriv k (L v) s
  let J (k : ℕ) := chartJet k S L s
  let Uj (j : ℕ) := velocityJet j U L s t
  have hLocal (v : ℝ) (hv : v ∈ times) : ContDiffAt ℝ 4 (L v) s :=
    hL.1 (⟨v, hv⟩, s) ⟨mem_univ _, mem_ball_self hr⟩
  have hP₀ (v : ℝ) (hv : v ∈ times) : P 1 v ≠ 0 := by
    intro hp
    have hv' := ((iteratedDeriv_comp_one (hS v hv) (hLocal v hv)).symm.trans
      ((hAffine v hv).iteratedDeriv_eq 1)).trans (iteratedDeriv_affine (b v) (d v) s (by norm_num))
    change J 1 v * P 1 v = (if (1 : ℕ) = 1 then b v else 0) at hv'
    have hz : 0 = b v := by simpa [hp] using hv'
    exact hB₀ v hv hz.symm
  have hMixed (k : ℕ) (hk : k ≤ 4) :
      HasDerivWithinAt (P k) (iteratedDeriv k (U t ∘ L t) s) times t :=
    hasDerivWithinAt_local_spatialJet hTimes hr (hL.of_le hk) (hFlux.of_le hk) hFlow ht
  have hD₁ : HasDerivWithinAt (P 1) (Uj 1 * P 1 t) times t :=
    (hMixed 1 (by norm_num)).congr_deriv (iteratedDeriv_comp_one hU (hLocal t ht))
  have hD₂ : HasDerivWithinAt (P 2) (Uj 2 * P 1 t ^ 2 + Uj 1 * P 2 t) times t :=
    (hMixed 2 (by norm_num)).congr_deriv (iteratedDeriv_comp_two' hU (hLocal t ht))
  have hD₃ : HasDerivWithinAt (P 3) (Uj 3 * P 1 t ^ 3 + 3 * Uj 2 * P 1 t * P 2 t + Uj 1 * P 3 t)
      times t :=
    (hMixed 3 (by norm_num)).congr_deriv (iteratedDeriv_comp_three' hU (hLocal t ht))
  have hD₄ : HasDerivWithinAt (P 4)
      (Uj 4 * P 1 t ^ 4 + 6 * Uj 3 * P 1 t ^ 2 * P 2 t +
        Uj 2 * (3 * P 2 t ^ 2 + 4 * P 1 t * P 3 t) + Uj 1 * P 4 t) times t :=
    (hMixed 4 (by norm_num)).congr_deriv (AppF.Lemma02ShapeComp.iteratedDeriv_comp_four hU (hLocal t ht))
  have hValues (v : ℝ) (hv : v ∈ times) :=
    inverse_chart_jets_of_affine_germ (hS v hv) (hLocal v hv) (hAffine v hv) (hP₀ v hv)
  have hJ₁ (v : ℝ) (hv : v ∈ times) : J 1 v = inverseOne (b v) (P 1 v) := (hValues v hv).1
  have hJ₂ (v : ℝ) (hv : v ∈ times) : J 2 v = inverseTwo (b v) (P 1 v) (P 2 v) := (hValues v hv).2.1
  have hJ₃ (v : ℝ) (hv : v ∈ times) : J 3 v = inverseThree (b v) (P 1 v) (P 2 v) (P 3 v) :=
    (hValues v hv).2.2.1
  have hJ₄ (v : ℝ) (hv : v ∈ times) : J 4 v = inverseFour (b v) (P 1 v) (P 2 v) (P 3 v) (P 4 v) :=
    (hValues v hv).2.2.2
  obtain ⟨hI₁, hI₂, hI₃, hI₄⟩ :=
    hasDerivWithinAt_inverse_jet_formulas (hP₀ t ht) hb hD₁ hD₂ hD₃ hD₄
  change HasDerivWithinAt (J 1) ((a t - Uj 1) * J 1 t) times t ∧
    HasDerivWithinAt (J 2) ((a t - 2 * Uj 1) * J 2 t - Uj 2 * J 1 t) times t ∧
    HasDerivWithinAt (J 3) ((a t - 3 * Uj 1) * J 3 t - 3 * Uj 2 * J 2 t - Uj 3 * J 1 t) times t ∧
    HasDerivWithinAt (J 4) ((a t - 4 * Uj 1) * J 4 t - 6 * Uj 2 * J 3 t - 4 * Uj 3 * J 2 t -
      Uj 4 * J 1 t) times t
  refine ⟨(hI₁.congr_of_mem hJ₁ ht).congr_deriv ?_, (hI₂.congr_of_mem hJ₂ ht).congr_deriv ?_,
    (hI₃.congr_of_mem hJ₃ ht).congr_deriv ?_, (hI₄.congr_of_mem hJ₄ ht).congr_deriv ?_⟩
  · rw [hJ₁ t ht]
  · rw [hJ₁ t ht, hJ₂ t ht]
  · rw [hJ₁ t ht, hJ₂ t ht, hJ₃ t ht]
  · rw [hJ₁ t ht, hJ₂ t ht, hJ₃ t ht, hJ₄ t ht]

private theorem hasDerivWithinAt_labelBracket_pow {I : Set ℝ} {x : ℝ → ℝ} {t v : ℝ}
    (hx : HasDerivWithinAt x v I t) (n : ℕ) :
    HasDerivWithinAt (fun τ => labelBracket (x τ) ^ n)
      ((n : ℝ) * x t * v / labelBracket (x t) ^ 2 * labelBracket (x t) ^ n) I t := by
  have hArg : 0 < 1 + x t ^ 2 := by positivity
  have hPos : 0 < labelBracket (x t) := Real.sqrt_pos.mpr hArg
  have hh : HasDerivWithinAt (fun τ => labelBracket (x τ)) (x t * v / labelBracket (x t)) I t := by
    have h := ((hx.fun_pow 2).const_add 1).sqrt hArg.ne'
    refine h.congr_deriv ?_
    change ((2 : ℝ) * x t ^ (2 - 1) * v) / (2 * labelBracket (x t)) =
      x t * v / labelBracket (x t)
    norm_num
    field_simp [hPos.ne']
  refine (hh.fun_pow n).congr_deriv ?_
  cases n with
  | zero => norm_num
  | succ n =>
    simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    field_simp [hPos.ne']

/-- The diagonal coefficient in the weighted material equation. -/
def weightedDiagonal (k : ℕ) (a x u u₁ : ℝ) : ℝ :=
  a - (k : ℝ) * u₁ + ((k : ℝ) - 1) * x * u / labelBracket x ^ 2

set_option maxHeartbeats 1000000 in
/-- The triangular weighted equation for orders one through four in the
signed-branch argument. It holds on the closed time interval when the
fixed-label laws there are taken as within derivatives. -/
theorem hasDerivWithinAt_weightedJet {times : Set ℝ} (hTimes : OrdConnected times)
    {S L U : ℝ → ℝ → ℝ} {a b d : ℝ → ℝ} {s r : ℝ} (hr : 0 < r)
    (hL : ContinuousSpatialJetsOn 4 (fun (t : times) => L t) (univ ×ˢ ball s r))
    (hFlux : ContinuousSpatialJetsOn 4 (fun (t : times) y => U t (L t y)) (univ ×ˢ ball s r))
    (hS : ∀ t ∈ times, ContDiffAt ℝ 4 (S t) (L t s))
    (hFlow : ∀ t ∈ times, ∀ y ∈ ball s r,
      HasDerivWithinAt (fun τ => L τ y) (U t (L t y)) times t)
    (hAffine : ∀ t ∈ times, S t ∘ L t =ᶠ[𝓝 s] fun y => b t * y + d t)
    (hB₀ : ∀ t ∈ times, b t ≠ 0)
    {t : ℝ} (ht : t ∈ times) (hU : ContDiffAt ℝ 4 (U t) (L t s))
    (hb : HasDerivWithinAt b (a t * b t) times t)
    {k : ℕ} (hk : 1 ≤ k) (hk₄ : k ≤ 4) :
    HasDerivWithinAt (weightedJet k S L s)
      (weightedDiagonal k (a t) (L t s) (U t (L t s)) (deriv (U t) (L t s)) *
        weightedJet k S L s t -
        ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * labelBracket (L t s) ^ (j - 1) *
          iteratedDeriv j (U t) (L t s) * weightedJet (k + 1 - j) S L s t) times t := by
  let J (k : ℕ) := chartJet k S L s
  let V (k : ℕ) := weightedJet k S L s
  let Uj (j : ℕ) := velocityJet j U L s t
  let H := labelBracket (L t s)
  have hRows := hasDerivWithinAt_chartJets hTimes hr hL hFlux hS hFlow hAffine hB₀ ht hU hb
  have hJet : HasDerivWithinAt (J k)
      ((a t - (k : ℝ) * Uj 1) * J k t -
        ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * Uj j * J (k + 1 - j) t) times t := by
    interval_cases k
    · refine hRows.1.congr_deriv ?_
      norm_num [J, Uj, show Finset.Icc (2 : ℕ) 1 = ∅ by decide]
    · refine hRows.2.1.congr_deriv ?_
      norm_num [J, Uj, show Finset.Icc (2 : ℕ) 2 = {2} by decide, Nat.choose]
    · refine hRows.2.2.1.congr_deriv ?_
      norm_num [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide, Finset.sum_insert, Nat.choose]
      ring
    · refine hRows.2.2.2.congr_deriv ?_
      norm_num [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide, Finset.sum_insert, Nat.choose]
      ring
  have hSum :
      H ^ (k - 1) * (∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * Uj j * J (k + 1 - j) t) =
        ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * H ^ (j - 1) * Uj j * V (k + 1 - j) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjBounds := Finset.mem_Icc.mp hj
    have hExp : (j - 1) + (k + 1 - j - 1) = k - 1 := by omega
    have hPower : H ^ (k - 1) = H ^ (j - 1) * H ^ (k + 1 - j - 1) := by
      rw [← pow_add, hExp]
    change H ^ (k - 1) * ((k.choose j : ℝ) * Uj j * J (k + 1 - j) t) =
      (k.choose j : ℝ) * H ^ (j - 1) * Uj j * (H ^ (k + 1 - j - 1) * J (k + 1 - j) t)
    conv_lhs => rw [hPower]
    ring
  have hWeight := hasDerivWithinAt_labelBracket_pow
    (hFlow t ht s (mem_ball_self hr)) (k - 1)
  have hU₁ : Uj 1 = deriv (U t) (L t s) := by simp only [Uj, velocityJet, iteratedDeriv_one]
  rw [← hU₁]
  refine (hWeight.fun_mul hJet).congr_deriv ?_
  change (((k - 1 : ℕ) : ℝ) * L t s * U t (L t s) / H ^ 2 * H ^ (k - 1)) * J k t +
      H ^ (k - 1) * ((a t - (k : ℝ) * Uj 1) * J k t -
        ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * Uj j * J (k + 1 - j) t) =
    weightedDiagonal k (a t) (L t s) (U t (L t s)) (Uj 1) * V k t -
        ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * H ^ (j - 1) * Uj j * V (k + 1 - j) t
  rw [mul_sub, hSum, Nat.cast_sub hk]
  change _ =
    (a t - (k : ℝ) * Uj 1 + ((k : ℝ) - 1) * L t s * U t (L t s) / H ^ 2) *
      (H ^ (k - 1) * J k t) -
      ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * H ^ (j - 1) * Uj j * V (k + 1 - j) t
  ring

end DropFormation.Manuscript.S08.BootstrapSignedWeightedEquation
