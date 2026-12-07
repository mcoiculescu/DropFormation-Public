import DropFormation.Manuscript.AppF.Prop01SignedChartOnCollar
import DropFormation.Manuscript.AppF.Prop01SignedChartJets
import DropFormation.Manuscript.AppF.Prop01InitialChartMarginsOpen

/-!
# A common inverse collar for profiles near the model

On the model collar the normalized height is the similarity profile, so
its signed chart is the identity. Joint continuity of the Taylor factor
and forward slope gives uniform strict margins on a smaller compact collar.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01SignedChartFactor

open Filter Set Similarity
open scoped Topology
open Lemma06ChartLimit (signedChart)

/-- The model's positive Taylor factor and unit slope persist on a fixed
closed collar for profiles in a neighborhood of the model. -/
theorem eventually_normalized_signedChart_factor_slope {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets ((n + 1) + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    {a₀ : A} {R Rmodel c : ℝ} (hCollar : R < Rmodel) (hc : c < 1)
    (hModel : ∀ x, |x| < Rmodel → X a₀ x = profile δ hδ x) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, |x| ≤ R →
      0 < normalizedChartSquareTaylorFactor δ (X a) x ∧
        c < deriv (fun ζ => signedChart δ 0 (X a ζ) ζ) x := by
  let V : Set ℝ := {x | |x| < Rmodel}
  let K := Icc (-R) R
  let D : Set (A × ℝ) := {p | 0 < normalizedChartSquareTaylorFactor δ (X p.1) p.2}
  let S (p : A × ℝ) := deriv (fun ζ => signedChart δ 0 (X p.1 ζ) ζ) p.2
  have hV : IsOpen V := isOpen_lt continuous_abs continuous_const
  have hD : IsOpen D := isOpen_normalizedChartSquareTaylorFactor_pos hδ hX hHeight
  have hS : ContinuousOn S D := by
    simpa only [S, iteratedDeriv_one] using
      continuousOn_iteratedDeriv_normalized_signedChart hδ hX hHeight hMin hCritical
        (Nat.succ_le_succ (Nat.zero_le n))
  have hChart (x : ℝ) (hx : x ∈ V) : signedChart δ 0 (X a₀ x) x = x := by
    rw [hModel x hx, signedChart, heightCoordinate_profile]
    by_cases h : x < 0
    · rw [ite_eq_left h, abs_of_neg h, neg_neg]
    · rw [ite_eq_right h, abs_of_nonneg (le_of_not_gt h)]
  have hSlope (x : ℝ) (hx : x ∈ V) : S (a₀, x) = 1 := by
    have hGerm : (fun ζ => signedChart δ 0 (X a₀ ζ) ζ) =ᶠ[𝓝 x] id := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact hChart y hy
    exact hGerm.deriv_eq.trans (deriv_id x)
  have hX₂ := hX.of_le (show 2 ≤ (n + 1) + 2 from Nat.le_add_left 2 (n + 1))
  have hFactor (x : ℝ) (hx : x ∈ V) : (a₀, x) ∈ D := by
    change 0 < normalizedChartSquareTaylorFactor δ (X a₀) x
    by_cases hx₀ : x = 0
    · subst x
      have hGerm : X a₀ =ᶠ[𝓝 (0 : ℝ)] profile δ hδ := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact hModel y hy
      rw [normalizedChartSquareTaylorFactor_at_zero hδ (hX₂.slices a₀)
        (hHeight a₀) (hMin a₀) (hCritical a₀) hGerm.deriv.deriv_eq]
      exact zero_lt_one
    · have hForward := signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor hδ (hX₂.slices a₀)
        (hHeight a₀) (hMin a₀) (hCritical a₀) x
      have hRoot : Real.sqrt (normalizedChartSquareTaylorFactor δ (X a₀) x) = 1 := by
        apply mul_left_cancel₀ hx₀
        rw [← hForward, hChart x hx, mul_one]
      exact Real.sqrt_pos.mp (by rw [hRoot]; exact zero_lt_one)
  have hNear := eventually_forall_compact (a₀ := a₀) (K := K) (U := D ∩ S ⁻¹' Ioi c)
    isCompact_Icc (hS.isOpen_inter_preimage hD isOpen_Ioi)
      (fun x hx => by
        have hxV : x ∈ V := (abs_le.mpr hx).trans_lt hCollar
        exact ⟨hFactor x hxV, show c < S (a₀, x) by rw [hSlope x hxV]; exact hc⟩)
  exact hNear.mono fun a ha x hx => ha x (abs_le.mp hx)

private theorem jointSpatialJets_restrict_parameter {A : Type*} [TopologicalSpace A]
    {n : ℕ} {X : A → ℝ → ℝ} (hX : JointSpatialJets n X) (U : Set A) :
    JointSpatialJets n (fun (a : U) => X a) :=
  ⟨fun a => hX.slices a, fun j hj => (hX.joint j hj).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

/-- For a nearby open family, the exact normalized chart and its inverse
are restrictions of jointly regular order isomorphisms on a common collar. -/
theorem exists_normalized_signedChart_orderIso_near_model {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets ((n + 1) + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    {a₀ : A} {r R Rmodel : ℝ} (hr : 0 < r) (hR : r < R) (hCollar : R < Rmodel)
    (hModel : ∀ x, |x| < Rmodel → X a₀ x = profile δ hδ x) :
    ∃ U : Set A, IsOpen U ∧ a₀ ∈ U ∧ ∃ e : U → ℝ ≃o ℝ,
      JointSpatialJets (n + 1) (fun a x => e a x) ∧ JointSpatialJets (n + 1) (fun a x => (e a).symm x) ∧
      (∀ (a : U) x, |x| ≤ r → e a x = signedChart δ 0 (X a x) x) ∧
      (∀ (a : U) x, |x| ≤ r → (e a).symm (signedChart δ 0 (X a x) x) = x) := by
  have hNear := eventually_normalized_signedChart_factor_slope hδ hX hHeight hMin hCritical
    hCollar (show (1 / 2 : ℝ) < 1 by norm_num) hModel
  obtain ⟨U, hU, hOpen, ha₀⟩ := eventually_nhds_iff.mp hNear
  obtain ⟨e, he, heInv, heChart, heRecovery⟩ := exists_normalized_signedChart_orderIso_of_radii hδ
    (jointSpatialJets_restrict_parameter hX U) (fun a => hHeight a) (fun a => hMin a)
    (fun a => hCritical a) hr hR (fun a x hx => (hU a a.property x hx.le).1)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) (fun a x hx => (hU a a.property x hx.le).2.le)
  exact ⟨U, hOpen, ha₀, e, he, heInv, heChart, heRecovery⟩

end DropFormation.Manuscript.AppF.Prop01SignedChartFactor
