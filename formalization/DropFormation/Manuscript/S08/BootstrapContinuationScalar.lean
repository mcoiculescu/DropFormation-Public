import DropFormation.Manuscript.S08.BootstrapContinuation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-!
# The scalar inequalities in §8

The maximum of the four excesses represents the scalar bounds
`boot:bounds-scalar` on the fixed whole-period label set. The modulation
integral is evaluated in logarithmic time, while the other fields are
evaluated in physical time.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapContinuationScalar

/-- The accumulated absolute modulation in logarithmic time. -/
def modulationIntegral (M₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..u, |M₁ r|

/-- The four scalar inequalities with the chosen strict or weak comparison. -/
def ScalarBounds {X : Type*} (cmp : ℝ → ℝ → Prop)
    (ηp μ η₀ εM κT γ₀ a Λbar : ℝ) (σ p : ℝ → ℝ) (e : ℝ → X → ℝ)
    (Λhat M₁ : ℝ → ℝ) (K : Set X) (t : ℝ) : Prop :=
  cmp |p t| (ηp * Real.exp (-μ * σ t)) ∧
    (∀ s ∈ K, cmp |e t s| η₀) ∧
    cmp (modulationIntegral M₁ (σ t)) (εM / κT) ∧
    cmp (Λhat t) (Real.exp (γ₀ * σ t + a + 1) * Λbar)

/-- The largest excess over the four scalar bounds at a time and label. -/
def scalarResidual {X : Type*} (ηp μ η₀ εM κT γ₀ a Λbar : ℝ)
    (σ p : ℝ → ℝ) (e : ℝ → X → ℝ) (Λhat M₁ : ℝ → ℝ) (t : ℝ) (s : X) : ℝ :=
  max (|p t| - ηp * Real.exp (-μ * σ t))
    (max (|e t s| - η₀)
      (max (modulationIntegral M₁ (σ t) - εM / κT)
        (Λhat t - Real.exp (γ₀ * σ t + a + 1) * Λbar)))

private theorem forall_bounds_iff {X : Type*} {K : Set X} (hK : K.Nonempty)
    {A C D : Prop} {B : X → Prop} :
    (∀ s ∈ K, A ∧ B s ∧ C ∧ D) ↔ A ∧ (∀ s ∈ K, B s) ∧ C ∧ D := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hK
    exact ⟨(h s hs).1, fun r hr => (h r hr).2.1, (h s hs).2.2⟩
  · rintro ⟨hA, hB, hCD⟩ s hs
    exact ⟨hA, hB s hs, hCD⟩

theorem all_scalarResidual_le_zero_iff {X : Type*} {K : Set X} (hK : K.Nonempty)
    {ηp μ η₀ εM κT γ₀ a Λbar : ℝ} {σ p : ℝ → ℝ} {e : ℝ → X → ℝ}
    {Λhat M₁ : ℝ → ℝ} {t : ℝ} :
    (∀ s ∈ K, scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ t s ≤ 0) ↔
      ScalarBounds (· ≤ ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t := by
  simp only [scalarResidual, max_le_iff, sub_nonpos, ScalarBounds]
  exact forall_bounds_iff hK

theorem all_scalarResidual_lt_zero_iff {X : Type*} {K : Set X} (hK : K.Nonempty)
    {ηp μ η₀ εM κT γ₀ a Λbar : ℝ} {σ p : ℝ → ℝ} {e : ℝ → X → ℝ}
    {Λhat M₁ : ℝ → ℝ} {t : ℝ} :
    (∀ s ∈ K, scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ t s < 0) ↔
      ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t := by
  simp only [scalarResidual, max_lt_iff, sub_neg, ScalarBounds]
  exact forall_bounds_iff hK

theorem continuousOn_modulationIntegral {M₁ : ℝ → ℝ}
    (hM₁ : ContinuousOn M₁ (Ici (0 : ℝ))) :
    ContinuousOn (modulationIntegral M₁) (Ici (0 : ℝ)) := by
  let extended : ℝ → ℝ := fun r => M₁ (max 0 r)
  have hExtended : Continuous extended := hM₁.comp_continuous
    (continuous_const.max continuous_id) (fun r => mem_Ici.mpr (le_max_left 0 r))
  have hPrimitive : Continuous (modulationIntegral extended) :=
    intervalIntegral.continuous_primitive hExtended.abs.intervalIntegrable 0
  refine hPrimitive.continuousOn.congr fun u hu => ?_
  unfold modulationIntegral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show 0 ≤ u from hu)] at hr
  change |M₁ r| = |M₁ (max 0 r)|
  rw [max_eq_right hr.1]

private theorem continuousOn_max_real {Y : Type*} [TopologicalSpace Y]
    {D : Set Y} {f g : Y → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun z => max (f z) (g z)) D :=
  continuous_max.comp_continuousOn' (hf.prodMk hg)

/-- The four excesses are jointly continuous on the time and label domain. -/
theorem continuousOn_scalarResidual {X : Type*} [TopologicalSpace X]
    (ηp μ η₀ εM κT γ₀ a Λbar : ℝ) {D : Set ℝ} {K : Set X}
    {σ p : ℝ → ℝ} {e : ℝ → X → ℝ} {Λhat M₁ : ℝ → ℝ}
    (hσ : ContinuousOn σ D) (hσ₀ : ∀ t ∈ D, 0 ≤ σ t)
    (hp : ContinuousOn p D) (he : ContinuousOn (fun z : ℝ × X => e z.1 z.2) (D ×ˢ K))
    (hΛhat : ContinuousOn Λhat D) (hM₁ : ContinuousOn M₁ (Ici (0 : ℝ))) :
    ContinuousOn (fun z : ℝ × X =>
      scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ z.1 z.2) (D ×ˢ K) := by
  have hσ' : ContinuousOn (fun z : ℝ × X => σ z.1) (D ×ˢ K) :=
    hσ.comp' continuous_fst.continuousOn fun _ hz => hz.1
  have hp' : ContinuousOn (fun z : ℝ × X => p z.1) (D ×ˢ K) :=
    hp.comp' continuous_fst.continuousOn fun _ hz => hz.1
  have hΛhat' : ContinuousOn (fun z : ℝ × X => Λhat z.1) (D ×ˢ K) :=
    hΛhat.comp' continuous_fst.continuousOn fun _ hz => hz.1
  have hMod : ContinuousOn (fun z : ℝ × X => modulationIntegral M₁ (σ z.1)) (D ×ˢ K) :=
    (continuousOn_modulationIntegral hM₁).comp' hσ' fun _ hz => hσ₀ _ hz.1
  have hPBound : ContinuousOn (fun z : ℝ × X => ηp * Real.exp (-μ * σ z.1)) (D ×ˢ K) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn'
      (continuousOn_const.mul hσ'))
  have hLBound : ContinuousOn (fun z : ℝ × X =>
      Real.exp (γ₀ * σ z.1 + a + 1) * Λbar) (D ×ˢ K) :=
    (Real.continuous_exp.comp_continuousOn'
      (((continuousOn_const.mul hσ').add continuousOn_const).add continuousOn_const)).mul
      continuousOn_const
  exact continuousOn_max_real (hp'.abs.sub hPBound)
    (continuousOn_max_real (he.abs.sub continuousOn_const)
      (continuousOn_max_real (hMod.sub continuousOn_const) (hΛhat'.sub hLBound)))

/-- The scalar improvements of Proposition 8.1 give strict slack in each
inequality. The error bound is `1/400`, and the provisional
error tolerance in §8 is `3/200`. -/
theorem strict_scalarBounds_of_improvement {X : Type*} {K : Set X}
    {ηp μ εM κT γ₀ a Λbar Θ aW : ℝ}
    {σ p : ℝ → ℝ} {e : ℝ → X → ℝ} {Λhat M₁ : ℝ → ℝ} {t : ℝ}
    (hηp : 0 < ηp) (hBudget : 0 < εM / κT) (hΛbar : 0 < Λbar)
    (hΘ : Θ < 1) (haW : aW < 1)
    (hp : |p t| ≤ Θ * (ηp * Real.exp (-μ * σ t)))
    (he : ∀ s ∈ K, |e t s| ≤ 1 / 400)
    (hM₁ : modulationIntegral M₁ (σ t) ≤ (1 - Real.exp (-κT * σ t)) * (εM / κT))
    (hΛhat : Λhat t ≤ Real.exp (aW - 1) * (Real.exp (γ₀ * σ t + a + 1) * Λbar)) :
    ScalarBounds (· < ·) ηp μ (3 / 200) εM κT γ₀ a Λbar σ p e Λhat M₁ K t := by
  refine ⟨hp.trans_lt ?_, fun s hs => (he s hs).trans_lt (by norm_num),
    hM₁.trans_lt ?_, hΛhat.trans_lt ?_⟩
  · simpa only [one_mul] using mul_lt_mul_of_pos_right hΘ (mul_pos hηp (Real.exp_pos _))
  · have hFactor : 1 - Real.exp (-κT * σ t) < 1 :=
      sub_lt_self _ (Real.exp_pos _)
    simpa only [one_mul] using mul_lt_mul_of_pos_right hFactor hBudget
  · have hFactor : Real.exp (aW - 1) < 1 :=
      Real.exp_lt_one_iff.mpr (sub_neg.mpr haW)
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right hFactor (mul_pos (Real.exp_pos _) hΛbar)

/-- The scalar family closes on the physical lifespan when the chart can be
recovered and each weak scalar bound can be made strict. -/
theorem compact_scalar_bounds_close {X : Type*} [TopologicalSpace X]
    {T : WithTop ℝ} {K : Set X} (hK : IsCompact K) (hK₀ : K.Nonempty)
    {ηp μ η₀ εM κT γ₀ a Λbar : ℝ} {σ p : ℝ → ℝ} {e : ℝ → X → ℝ}
    {Λhat M₁ : ℝ → ℝ} {Regular : ℝ → Prop}
    (hInitial : Regular 0 ∧
      ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K 0)
    (hRecover : ∀ t ∈ BootstrapContinuation.lifespan T, 0 < t →
      (∀ u ∈ Ico 0 t, Regular u ∧
        ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K u) → Regular t)
    (hRegOpen : ∀ t ∈ BootstrapContinuation.lifespan T, Regular t →
      ∀ᶠ u in 𝓝[BootstrapContinuation.lifespan T] t, Regular u)
    (hJoint : ∀ t ∈ BootstrapContinuation.lifespan T, Regular t → ∀ s ∈ K,
      ContinuousWithinAt (fun z : ℝ × X =>
        scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ z.1 z.2)
        (BootstrapContinuation.lifespan T ×ˢ K) (t, s))
    (hImprove : ∀ t ∈ BootstrapContinuation.lifespan T, 0 < t →
      (∀ u ∈ Icc 0 t, Regular u ∧
        ScalarBounds (· ≤ ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K u) →
      ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t) :
    ∀ t ∈ BootstrapContinuation.lifespan T, Regular t ∧
      ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t := by
  let F := scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁
  have hWeak (t : ℝ) : (∀ s ∈ K, F t s ≤ 0) ↔
      ScalarBounds (· ≤ ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t :=
    all_scalarResidual_le_zero_iff hK₀
  have hStrict (t : ℝ) : (∀ s ∈ K, F t s < 0) ↔
      ScalarBounds (· < ·) ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ K t :=
    all_scalarResidual_lt_zero_iff hK₀
  have hAll := BootstrapContinuation.compact_family_closes (T := T) (F := F) (Regular := Regular) hK
    ⟨hInitial.1, (hStrict 0).mpr hInitial.2⟩
    (fun t ht hPos hBefore => hRecover t ht hPos fun u hu =>
      ⟨(hBefore u hu).1, (hStrict u).mp (hBefore u hu).2⟩)
    hRegOpen hJoint
    (fun t ht hPos hBefore => (hStrict t).mpr (hImprove t ht hPos fun u hu =>
      ⟨(hBefore u hu).1, (hWeak u).mp (hBefore u hu).2⟩))
  intro t ht
  exact ⟨(hAll t ht).1, (hStrict t).mp (hAll t ht).2⟩

end DropFormation.Manuscript.S08.BootstrapContinuationScalar
