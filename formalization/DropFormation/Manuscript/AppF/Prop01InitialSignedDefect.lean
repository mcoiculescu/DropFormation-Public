import DropFormation.Manuscript.AppF.Prop01InitialSlopeDefect
import DropFormation.Manuscript.AppF.Prop01ParametricJets

/-!
# The geometric initial signed defect

The initial defect only uses the inverse chart, the signed radius and
the initial weight. The compact unit interval accommodates the moving
signed radius. The extension at the center gives joint continuity of
the quotient used in its supremum.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter Set Similarity
open scoped Topology
open DropFormation.Manuscript.S03.Prop01 (deltaZero)
open DropFormation.Manuscript.S04.Prop02 (Chart)

/-- The initial slope defect of an inverse chart on the signed interval. -/
def initialSignedDefect (S : ℝ → ℝ) (Λ θ : ℝ) : ℝ :=
  sSup ((fun u : Icc (-(1 : ℝ)) 1 =>
    slopeDefectQuotient (deriv S) θ (Λ * (u : ℝ))) '' univ)

private theorem mul_unitInterval_mem_signed {Λ u : ℝ} (hΛ : 0 ≤ Λ)
    (hu : u ∈ Icc (-(1 : ℝ)) 1) : Λ * u ∈ Icc (-Λ) Λ := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg hΛ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr hu) hΛ

/-- Joint second derivatives give a locally uniform bound for the
extended weighted slope quotient at the center. -/
theorem continuous_slopeDefectQuotient_of_jointSpatialJets
    {P : Type*} [TopologicalSpace P] {S : P → ℝ → ℝ} {θ : ℝ}
    (hS : JointSpatialJets 2 S) (hUnit : ∀ p, deriv (S p) 0 = 1)
    (hθ : θ < 1) :
    Continuous (fun q : P × ℝ => slopeDefectQuotient (deriv (S q.1)) θ q.2) := by
  have hD₁ : JointSpatialJets 1 (fun p => deriv (S p)) := hS.deriv
  have hD₂ : JointSpatialJets 0 (fun p => deriv (deriv (S p))) := hD₁.deriv
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, y₀⟩
  by_cases hy₀ : y₀ = 0
  · subst y₀
    let B := |deriv (deriv (S p₀)) 0| + 1
    have hB : 0 ≤ B := by
      dsimp only [B]
      positivity
    have hOpen : IsOpen {q : P × ℝ | |deriv (deriv (S q.1)) q.2| < B} :=
      isOpen_lt hD₂.continuous.abs continuous_const
    have hNear : {q : P × ℝ | |deriv (deriv (S q.1)) q.2| < B} ∈ 𝓝 (p₀, (0 : ℝ)) := by
      apply hOpen.mem_nhds
      change |deriv (deriv (S p₀)) 0| < B
      dsimp only [B]
      linarith
    obtain ⟨U, hU, V, hV, hRect⟩ := mem_nhds_prod_iff.mp hNear
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
    apply continuousAt_slopeDefectQuotient_family_center
      (v := fun p => deriv (S p)) (p₀ := p₀) hθ hB (half_pos hε)
    filter_upwards [hU] with p hp
    refine ⟨hUnit p, ?_⟩
    intro y hy
    have hyV : y ∈ V := hεV (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hy).trans_lt (half_lt_self hε)))
    have hBound : |deriv (deriv (S p)) y| < B :=
      hRect (show (p, y) ∈ U ×ˢ V from ⟨hp, hyV⟩)
    exact ⟨(hS.slices p).differentiable_deriv_two y, hBound.le⟩
  · exact continuousAt_slopeDefectQuotient_family_of_ne
      (v := fun p => deriv (S p)) (p₀ := p₀) hy₀ hD₁.continuous.continuousAt

/-- The pure initial defect varies continuously with the inverse chart
jets and with the signed endpoint. -/
theorem continuous_initialSignedDefect {P : Type*} [TopologicalSpace P]
    {S : P → ℝ → ℝ} {Λ : P → ℝ} {θ : ℝ}
    (hS : JointSpatialJets 2 S) (hUnit : ∀ p, deriv (S p) 0 = 1)
    (hΛ : Continuous Λ) (hθ : θ < 1) :
    Continuous (fun p => initialSignedDefect (S p) (Λ p) θ) := by
  let Q (p : P) (u : Icc (-(1 : ℝ)) 1) :=
    slopeDefectQuotient (deriv (S p)) θ (Λ p * (u : ℝ))
  have hRescale : Continuous (fun q : P × Icc (-(1 : ℝ)) 1 =>
      (q.1, Λ q.1 * (q.2 : ℝ))) :=
    continuous_fst.prodMk ((hΛ.comp' continuous_fst).mul
      (continuous_subtype_val.comp' continuous_snd))
  have hQ : Continuous (fun q : P × Icc (-(1 : ℝ)) 1 => Q q.1 q.2) :=
    Continuous.comp' (f := fun q : P × Icc (-(1 : ℝ)) 1 => (q.1, Λ q.1 * (q.2 : ℝ)))
      (continuous_slopeDefectQuotient_of_jointSpatialJets hS hUnit hθ) hRescale
  change Continuous (fun p => sSup (Q p '' univ))
  exact isCompact_univ.continuous_sSup (f := Q) hQ

/-- The geometric defect is exactly the quantity used in the scalar
stability proposition when the chart stores the actual inverse slope. -/
theorem initialSignedDefect_eq_chart (C : Chart) (μ : ℝ)
    (hL : 0 < C.Lh) (hθ : μ / responseRate deltaZero ≤ 1)
    (hS : ContDiff ℝ 2 (C.S 0)) (hZero : deriv (C.S 0) 0 = 1)
    (hSlope : EqOn (C.slope 0) (deriv (C.S 0)) (Icc (-C.Lh) C.Lh)) :
    initialSignedDefect (C.S 0) C.Lh (μ / responseRate deltaZero) = C.initialSlopeDefect μ := by
  have hD₁ : ContDiff ℝ 1 (deriv (C.S 0)) := hS.deriv'
  have hD₂ : Continuous (fun y : ℝ => |deriv (deriv (C.S 0)) y|) :=
    hD₁.continuous_deriv_one.abs
  obtain ⟨B, hBound⟩ := (isCompact_Icc (a := -C.Lh) (b := C.Lh)).bddAbove_image
    hD₂.continuousOn
  have hSecond (y : ℝ) (hy : y ∈ Icc (-C.Lh) C.Lh) :
      |deriv (deriv (C.S 0)) y| ≤ max B 0 :=
    (show |deriv (deriv (C.S 0)) y| ≤ B from hBound ⟨y, hy, rfl⟩).trans
      (le_max_left _ _)
  have hZero' : C.slope 0 0 = 1 :=
    (hSlope ⟨neg_nonpos.mpr hL.le, hL.le⟩).trans hZero
  obtain ⟨hDefBound, _⟩ := initialSlopeDefect_le_of_second_deriv_bound C μ (max B 0)
    hL (le_max_right _ _) hθ hZero' hS hSlope hSecond
  rw [initialSlopeDefect_eq_sSup_rescaled C μ hL hDefBound, initialSignedDefect]
  apply congrArg sSup
  apply congrArg (fun f : Icc (-(1 : ℝ)) 1 → ℝ => f '' univ)
  funext u
  have hu := mul_unitInterval_mem_signed hL.le u.property
  change slopeDefectQuotient (deriv (C.S 0)) (μ / responseRate deltaZero) (C.Lh * (u : ℝ)) =
    slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero) (C.Lh * (u : ℝ))
  unfold slopeDefectQuotient
  rw [hSlope hu]

/-- Unit inverse slope on the closed neck makes the initial defect zero. -/
theorem initialSignedDefect_eq_zero_of_unitSlope {S : ℝ → ℝ} {Λ θ : ℝ}
    (hΛ : 0 ≤ Λ) (hSlope : EqOn (deriv S) (fun _ => 1) (Icc (-Λ) Λ)) :
    initialSignedDefect S Λ θ = 0 := by
  have hZero : (fun u : Icc (-(1 : ℝ)) 1 =>
      slopeDefectQuotient (deriv S) θ (Λ * (u : ℝ))) = fun _ => 0 := by
    funext u
    have hu := mul_unitInterval_mem_signed hΛ u.property
    by_cases h : Λ * (u : ℝ) = 0
    · simp only [h, slopeDefectQuotient_zero]
    · simp only [slopeDefectQuotient, ite_eq_right h, hSlope hu, sub_self, abs_zero, zero_div]
  have hNonempty : (univ : Set (Icc (-(1 : ℝ)) 1)).Nonempty :=
    ⟨⟨0, by norm_num⟩, mem_univ _⟩
  rw [initialSignedDefect, hZero, hNonempty.image_const, csSup_singleton]

/-- The exact model is the identity on an open signed neck. Continuity
of the derivative gives unit slope at both endpoints as well. -/
theorem initialSignedDefect_eq_zero_of_identity {S : ℝ → ℝ} {Λ θ : ℝ}
    (hΛ : 0 < Λ) (hS : ContDiff ℝ 1 S) (hId : ∀ y : ℝ, |y| < Λ → S y = y) :
    initialSignedDefect S Λ θ = 0 := by
  have hIdOpen : EqOn S (id : ℝ → ℝ) (Ioo (-Λ) Λ) :=
    fun y hy => hId y (abs_lt.mpr hy)
  have hSlopeOpen : EqOn (deriv S) (fun _ => 1) (Ioo (-Λ) Λ) := by
    simpa only [deriv_id'] using hIdOpen.deriv isOpen_Ioo
  have hSlopeClosed := hSlopeOpen.closure hS.continuous_deriv_one continuous_const
  rw [closure_Ioo ((neg_lt_zero.mpr hΛ).trans hΛ).ne] at hSlopeClosed
  exact initialSignedDefect_eq_zero_of_unitSlope hΛ.le hSlopeClosed

end DropFormation.Manuscript.AppF
