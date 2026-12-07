import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Persistence of the minimum in Lemma F.5

The scalar implicit equation is `H_s = 0`. A gap on the complement of
the implicit-function neighbourhood identifies its solution with the
unique minimum over a compact label period.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Minimizer

open Filter Set
open scoped ContDiff Topology

/-- `H_s` for a height with time as its first argument. -/
noncomputable def labelSlope (H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  deriv (H t) s

/-- `H_{ss}` on the lift of the label circle. -/
noncomputable def labelCurvature (H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  deriv (labelSlope H t) s

private theorem realCLM_apply_eq_mul (B : ℝ →L[ℝ] ℝ) (x : ℝ) : B x = x * B 1 := by
  calc
    B x = B (x • (1 : ℝ)) := by simp
    _ = x • B 1 := B.map_smul x 1

private theorem realCLM_isInvertible (B : ℝ →L[ℝ] ℝ) (hB : B 1 ≠ 0) : B.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (B 1)⁻¹) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change B (x * (B 1)⁻¹) = x
    rw [realCLM_apply_eq_mul B]
    field_simp [hB]
  · apply ContinuousLinearMap.ext
    intro x
    change B x * (B 1)⁻¹ = x
    rw [realCLM_apply_eq_mul B]
    field_simp [hB]

/-- The critical label persists as a `C¹` function. Its derivative is
`-H_{st}/H_{ss}`, and the defining equation has no other nearby root. -/
theorem exists_contDiffAt_criticalLabel {H : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ}
    (hSlope : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => labelSlope H p.1 p.2) (t₀, s₀))
    (hStationary : labelSlope H t₀ s₀ = 0)
    (hCurvature : 0 < labelCurvature H t₀ s₀) :
    ∃ s : ℝ → ℝ, s t₀ = s₀ ∧ ContDiffAt ℝ 1 s t₀ ∧
      (∀ᶠ t in 𝓝 t₀, labelSlope H t (s t) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s₀), labelSlope H p.1 p.2 = 0 ↔ s p.1 = p.2) ∧
      HasDerivAt s (-(deriv (fun t => labelSlope H t s₀) t₀ /
        labelCurvature H t₀ s₀)) t₀ := by
  let F (p : ℝ × ℝ) := labelSlope H p.1 p.2
  let D := fderiv ℝ F (t₀, s₀)
  let A := D ∘L ContinuousLinearMap.inl ℝ ℝ ℝ
  let B := D ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hOne : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hF : ContDiffAt ℝ 1 F (t₀, s₀) := hSlope
  have hD : HasFDerivAt F D (t₀, s₀) := (hF.differentiableAt hOne).hasFDerivAt
  have hA : A 1 = deriv (fun t => labelSlope H t s₀) t₀ := by
    have hPath : HasDerivAt (fun t : ℝ => (t, s₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₀)
    exact (hD.comp_hasDerivAt t₀ hPath).deriv.symm
  have hB : B 1 = labelCurvature H t₀ s₀ := by
    have hPath : HasDerivAt (fun s : ℝ => (t₀, s)) (0, 1) s₀ :=
      (hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id s₀)
    exact (hD.comp_hasDerivAt s₀ hPath).deriv.symm
  have hInv : B.IsInvertible := realCLM_isInvertible B (by rw [hB]; exact hCurvature.ne')
  let s := hF.implicitFunction hOne hInv
  have hs₀ : s t₀ = s₀ := hF.implicitFunction_apply_self hOne hInv
  have hSC1 : ContDiffAt ℝ 1 s t₀ := hF.contDiffAt_implicitFunction hOne hInv
  have hs : ∀ᶠ t in 𝓝 t₀, labelSlope H t (s t) = 0 := by
    simpa only [F, hStationary] using hF.eventually_apply_implicitFunction hOne hInv
  have hsUnique : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s₀),
      labelSlope H p.1 p.2 = 0 ↔ s p.1 = p.2 := by
    simpa only [F, hStationary] using hF.eventually_apply_eq_iff_implicitFunction hOne hInv
  have hQuotient : B.inverse (A 1) = A 1 / labelCurvature H t₀ s₀ := by
    apply hInv.inverse_apply_eq.mpr
    rw [realCLM_apply_eq_mul B, hB]
    field_simp [hCurvature.ne']
  have hDeriv : HasDerivAt s (-(B.inverse (A 1))) t₀ :=
    (hF.hasStrictFDerivAt_implicitFunction hOne hInv).hasFDerivAt.hasDerivAt
  rw [hQuotient, hA] at hDeriv
  exact ⟨s, hs₀, hSC1, hs, hsUnique, hDeriv⟩

/-- Uniform convergence and the strict gap at the minimum force every
nearby minimizer into any prescribed open neighbourhood. -/
private theorem eventually_minimizers_mem {H : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ}
    {K V : Set ℝ} {l : Filter ℝ} (hK : IsCompact K) (hs₀ : s₀ ∈ K)
    (hV : IsOpen V) (hsV : s₀ ∈ V)
    (hBase : ContinuousOn (H t₀) K)
    (hStrict : ∀ s ∈ K, s ≠ s₀ → H t₀ s₀ < H t₀ s)
    (hUnif : TendstoUniformlyOn H (H t₀) l K) :
    ∀ᶠ t in l, ∀ s ∈ K, IsMinOn (H t) K s → s ∈ V := by
  obtain ⟨b, hb, hGap⟩ := (hK.diff hV).exists_forall_le' (hBase.mono sdiff_subset)
    (fun s hs => hStrict s hs.1 (fun he => hs.2 (he.symm ▸ hsV)))
  let ε := (b - H t₀ s₀) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hevent := Metric.tendstoUniformlyOn_iff.mp hUnif ε hε
  filter_upwards [hevent] with t hclose s hs hmin
  by_contra hsV'
  have hsGap := hGap s ⟨hs, hsV'⟩
  have hMin : H t s ≤ H t s₀ := hmin hs₀
  have hsc := hclose s hs
  have hzc := hclose s₀ hs₀
  simp only [Real.dist_eq, abs_lt] at hsc hzc
  dsimp [ε] at hsc hzc
  linarith

/-- The implicit critical label is the unique minimum over the chosen compact
period, with the height evaluated on that same branch. -/
theorem exists_contDiffAt_minimizingLabel {H : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hs₀ : s₀ ∈ interior K) (hBase : ContinuousOn (H t₀) K)
    (hFibre : ∀ᶠ t in 𝓝 t₀, ContinuousOn (H t) K)
    (hStrict : ∀ s ∈ K, s ≠ s₀ → H t₀ s₀ < H t₀ s)
    (hUnif : TendstoUniformlyOn H (H t₀) (𝓝 t₀) K)
    (hHeight : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (t₀, s₀))
    (hSlope : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => labelSlope H p.1 p.2) (t₀, s₀))
    (hCurvature : 0 < labelCurvature H t₀ s₀) :
    ∃ s : ℝ → ℝ, s t₀ = s₀ ∧ ContDiffAt ℝ 1 s t₀ ∧
      ContDiffAt ℝ 1 (fun t => H t (s t)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
        ∀ x ∈ K, IsMinOn (H t) K x → x = s t) ∧
      HasDerivAt s (-(deriv (fun t => labelSlope H t s₀) t₀ /
        labelCurvature H t₀ s₀)) t₀ := by
  have hsK := interior_subset hs₀
  have hmin₀ : IsMinOn (H t₀) K s₀ := by
    intro x hx
    change H t₀ s₀ ≤ H t₀ x
    by_cases hx₀ : x = s₀
    · rw [hx₀]
    · exact (hStrict x hx hx₀).le
  have hStationary : labelSlope H t₀ s₀ = 0 :=
    (hmin₀.isLocalMin (mem_interior_iff_mem_nhds.mp hs₀)).deriv_eq_zero
  obtain ⟨s, hs, hS, _, hUnique, hDeriv⟩ :=
    exists_contDiffAt_criticalLabel hSlope hStationary hCurvature
  obtain ⟨U, V, hU, htU, hV, hsV, hProduct⟩ := mem_nhds_prod_iff'.mp hUnique
  let W := V ∩ interior K
  have hW : IsOpen W := hV.inter isOpen_interior
  have hsW : s₀ ∈ W := ⟨hsV, hs₀⟩
  have hLocate := eventually_minimizers_mem hK hsK hW hsW hBase hStrict hUnif
  have hMin : ∀ᶠ t in 𝓝 t₀, s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
      ∀ x ∈ K, IsMinOn (H t) K x → x = s t := by
    filter_upwards [hFibre, hLocate, hU.mem_nhds htU] with t hFt hFind ht
    have hSame (x : ℝ) (hx : x ∈ K) (hmin : IsMinOn (H t) K x) : x = s t := by
      have hxW := hFind x hx hmin
      have hcrit : labelSlope H t x = 0 :=
        (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxW.2)).deriv_eq_zero
      exact ((hProduct (show (t, x) ∈ U ×ˢ V from ⟨ht, hxW.1⟩)).mp hcrit).symm
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨s₀, hsK⟩ hFt
    have hxW := hFind x hx hmin
    rw [hSame x hx hmin] at hxW hmin
    exact ⟨hxW.2, hmin, hSame⟩
  have hCompose : ContDiffAt ℝ 1 (fun t => H t (s t)) t₀ := by
    have hPair : ContDiffAt ℝ 1 (fun t => (t, s t)) t₀ := contDiffAt_id.prodMk hS
    rw [← hs] at hHeight
    exact hHeight.comp t₀ hPair
  exact ⟨s, hs, hS, hCompose, hMin, hDeriv⟩

end DropFormation.Manuscript.AppF.Lemma05Minimizer
