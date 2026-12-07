import DropFormation.Manuscript.AppF.Lemma05Minimizer
import DropFormation.Manuscript.AppF.Lemma05Suprema
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import DropFormation.Manuscript.S03.ProfileRegularity

/-!
# Minimum height and curvature scale on a bootstrap prefix

The minimum height is defined even when the minimizing label is not
unique. On a regular compact prefix the gap forces continuity of the
chosen minimizing label. The curvature normalization then gives the
positive length in the signed chart.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum

open Filter Set
open scoped ContDiff Topology
open DropFormation.Manuscript.AppF.Lemma05Minimizer (labelCurvature)
open DropFormation.Manuscript.AppF.Lemma05Suprema (continuous_sSup_range_of_compact)

theorem continuous_compactMinimum {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {F : T → X → ℝ} {m : T → ℝ}
    (hF : Continuous (fun p : T × X => F p.1 p.2))
    (hMin : ∀ t, ∃ x, F t x = m t ∧ ∀ y, m t ≤ F t y) : Continuous m := by
  have hNeg : Continuous (fun p : T × X => -F p.1 p.2) := continuous_neg.comp' hF
  apply (continuous_sSup_range_of_compact (F := fun t x => -F t x) hNeg).neg.congr
  intro t
  obtain ⟨x, hx, hLow⟩ := hMin t
  have hMax : IsGreatest (range (fun y => -F t y)) (-m t) := by
    refine ⟨⟨x, congrArg Neg.neg hx⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact neg_le_neg (hLow y)
  change -sSup (range (fun y => -F t y)) = m t
  rw [hMax.csSup_eq, neg_neg]

/-- A unique minimum of a jointly continuous family on a compact domain
has a continuous location. -/
theorem continuous_unique_minimizer {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] {F : T → X → ℝ} {center : T → X}
    (hF : Continuous (fun p : T × X => F p.1 p.2))
    (hMin : ∀ t x, F t (center t) ≤ F t x)
    (hStrict : ∀ t x, x ≠ center t → F t (center t) < F t x) : Continuous center := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply continuousAt_def.mpr
  intro U hU
  obtain ⟨V, hVU, hV, hCV⟩ := mem_nhds_iff.mp hU
  have hC : Continuous (F t₀) := hF.comp' (continuous_const.prodMk continuous_id)
  obtain ⟨d, hd, hGap⟩ := (isCompact_univ.diff hV).exists_forall_le' hC.continuousOn
    (by
      intro x hx
      exact hStrict t₀ x (fun e => hx.2 (e.symm ▸ hCV)))
  let ε := (d - F t₀ (center t₀)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hDist : Continuous (fun p : T × X => dist (F p.1 p.2) (F t₀ p.2)) :=
    hF.dist (hC.comp continuous_snd)
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set X), dist (F t x) (F t₀ x) < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (hDist.continuousAt (x := (t₀, x))).eventually_mem
      (Iio_mem_nhds (by simpa only [dist_self] using hε))
  change ∀ᶠ t in 𝓝 t₀, center t ∈ U
  filter_upwards [hNear] with t ht
  apply hVU
  by_contra hOutside
  have hLower := hGap (center t) ⟨mem_univ _, hOutside⟩
  have h₁ := ht (center t) (mem_univ _)
  have h₂ := ht (center t₀) (mem_univ _)
  have hAtMin := hMin t (center t₀)
  simp only [Real.dist_eq, abs_lt] at h₁ h₂
  dsimp [ε] at h₁ h₂
  linarith

noncomputable def curvatureLength (δ : ℝ) (hδ : 2 < δ) (H : ℝ → ℝ → ℝ)
    (center mass : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (mass t * deriv (deriv (Similarity.profile δ hδ)) 0 / labelCurvature H t (center t))

theorem continuous_positive_curvatureLength {D : Set ℝ} {δ : ℝ} (hδ : 2 < δ)
    {H : ℝ → ℝ → ℝ} {center mass : ℝ → ℝ}
    (hH : JointSpatialJets 2 (fun (t : D) => H t))
    (hCenter : Continuous (fun t : D => center t))
    (hMass : Continuous (fun t : D => mass t)) (hPos : ∀ t ∈ D, 0 < mass t)
    (hCurv : ∀ t ∈ D, 0 < labelCurvature H t (center t)) :
    Continuous (fun t : D => curvatureLength δ hδ H center mass t) ∧
      ∀ t ∈ D, 0 < curvatureLength δ hδ H center mass t := by
  have hC : Continuous (fun t : D => labelCurvature H t (center t)) := by
    have hEq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_succ' (n := 1) (f := f))
    change Continuous (fun t : D => deriv (deriv (H t)) (center t))
    simpa only [hEq, id_eq] using
      (hH.joint 2 le_rfl).comp' (continuous_id.prodMk hCenter)
  have hProfile : 0 < deriv (deriv (Similarity.profile δ hδ)) 0 := by
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hQ := (hMass.mul (continuous_const (y := deriv (deriv (Similarity.profile δ hδ)) 0))).div
    hC (fun (t : D) => (hCurv t t.2).ne')
  exact ⟨hQ.sqrt, fun t ht => Real.sqrt_pos.2 (div_pos (mul_pos (hPos t ht) hProfile) (hCurv t ht))⟩

end DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
