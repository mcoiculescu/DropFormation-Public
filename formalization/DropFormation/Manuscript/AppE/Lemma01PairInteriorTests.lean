import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Testing the material equation on the interior of a history

Time test functions vanish near both history endpoints. Integration by
parts therefore uses only the derivatives on the open interval.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairInteriorTests

open Filter MeasureTheory Set Function
open scoped Topology ContDiff

/-- The material derivative gives the compact time test identity without
assuming a derivative at the initial endpoint. -/
theorem compact_time_test_of_interiorDerivative {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℂ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hSupport : tsupport ψ ⊆ Ioo s t)
    (hDerivative : ∀ u ∈ Ioo s t, HasDerivAt p (q u) u)
    (hLeft : IntervalIntegrable (fun u => deriv ψ u • p u) volume s t)
    (hRight : IntervalIntegrable (fun u => ψ u • q u) volume s t) :
    (∫ u in Ioo s t, deriv ψ u • p u) = -(∫ u in Ioo s t, ψ u • q u) := by
  let F (u : ℝ) := ψ u • p u
  let F' (u : ℝ) := deriv ψ u • p u + ψ u • q u
  have hZero (u : ℝ) (hu : u ∉ Ioo s t) : ψ u = 0 :=
    image_eq_zero_of_notMem_tsupport fun hv => hu (hSupport hv)
  have hD (u : ℝ) (_ : u ∈ uIcc s t) : HasDerivAt F (F' u) u := by
    by_cases hu : u ∈ Ioo s t
    · exact ((hψ.differentiable (by simp) u).hasDerivAt.smul (hDerivative u hu)).congr_deriv
        (add_comm _ _)
    · have hNot : u ∉ tsupport ψ := fun hv => hu (hSupport hv)
      have hZero' : deriv ψ u = 0 := deriv_of_notMem_tsupport hNot
      have hEvent : F =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot] with v hv
        change ψ v • p v = 0
        rw [image_eq_zero_of_notMem_tsupport hv, zero_smul]
      change HasDerivAt F (deriv ψ u • p u + ψ u • q u) u
      rw [hZero u hu, hZero', zero_smul, zero_smul, add_zero]
      exact (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hEvent
  have hI : (∫ u in s..t, F' u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hLeft.add hRight)]
    simp only [F, hZero s (fun hs => (lt_irrefl s) hs.1), hZero t (fun ht => (lt_irrefl t) ht.2),
      zero_smul, sub_self]
  have hEq : (∫ u in s..t, deriv ψ u • p u) + (∫ u in s..t, ψ u • q u) = 0 := by
    rw [← intervalIntegral.integral_add hLeft hRight]
    exact hI
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_of_le hst]
  exact eq_neg_of_add_eq_zero_left hEq

/-- Integrating the pointwise material derivative against a compact
spatial test gives the spacetime test identity. -/
theorem compact_spacetime_test_of_interiorDerivative {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℝ → ℂ} {ψ : ℝ → ℝ} {g : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hSupport : tsupport ψ ⊆ Ioo s t)
    (hDerivative : ∀ x u, u ∈ Ioo s t → HasDerivAt (fun v => p v x) (q u x) u)
    (hLeft : Integrable (fun z : ℝ × ℝ => deriv ψ z.2 • (p z.2 z.1 * g z.1))
      ((volume : Measure ℝ).prod (volume.restrict (Ioo s t))))
    (hRight : Integrable (fun z : ℝ × ℝ => ψ z.2 • (q z.2 z.1 * g z.1))
      ((volume : Measure ℝ).prod (volume.restrict (Ioo s t)))) :
    (∫ u in Ioo s t, deriv ψ u • (∫ x, p u x * g x)) =
      -(∫ u in Ioo s t, ψ u • (∫ x, q u x * g x)) := by
  let L (x u : ℝ) := deriv ψ u • (p u x * g x)
  let R (x u : ℝ) := ψ u • (q u x * g x)
  have hSwapL := integral_integral_swap (f := L) hLeft
  have hSwapR := integral_integral_swap (f := R) hRight
  have hSlice : ∀ᵐ x ∂volume, (∫ u in Ioo s t, L x u) = -(∫ u in Ioo s t, R x u) := by
    filter_upwards [hLeft.prod_right_ae, hRight.prod_right_ae] with x hL hR
    have hLI : IntervalIntegrable (L x) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (by
        rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
        exact hL)
    have hRI : IntervalIntegrable (R x) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (by
        rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
        exact hR)
    exact compact_time_test_of_interiorDerivative hst hψ hSupport
      (fun u hu => (hDerivative x u hu).mul_const (g x)) hLI hRI
  calc
    _ = ∫ u in Ioo s t, ∫ x, L x u := by simp only [L, integral_smul]
    _ = ∫ x, ∫ u in Ioo s t, L x u := hSwapL.symm
    _ = -(∫ x, ∫ u in Ioo s t, R x u) := by
      rw [← integral_neg]
      exact integral_congr_ae hSlice
    _ = _ := by rw [hSwapR]; simp only [R, integral_smul]

private theorem integrable_history_profile_against_tests {s t : ℝ} {p : ℝ → ℝ → ℂ}
    {ψ : ℝ → ℝ} {g : ℝ → ℂ} (hψ : Continuous ψ) (hg : Continuous g)
    (hψc : HasCompactSupport ψ) (hgc : HasCompactSupport g) (hψs : tsupport ψ ⊆ Ioo s t)
    (hp : ContinuousOn (fun z : ℝ × ℝ => p z.2 z.1) (univ ×ˢ Ioo s t)) :
    Integrable (fun z : ℝ × ℝ => ψ z.2 • (p z.2 z.1 * g z.1))
      ((volume : Measure ℝ).prod (volume.restrict (Ioo s t))) := by
  let K := tsupport g ×ˢ tsupport ψ
  have hK : IsCompact K := hgc.prod hψc
  have hSub : K ⊆ univ ×ˢ Ioo s t := fun _ hz => ⟨mem_univ _, hψs hz.2⟩
  have hF : ContinuousOn (fun z : ℝ × ℝ => ψ z.2 • (p z.2 z.1 * g z.1)) K :=
    (hψ.comp continuous_snd).continuousOn.smul ((hp.mono hSub).mul (hg.comp continuous_fst).continuousOn)
  refine (hF.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  by_cases hx : z.1 ∈ tsupport g
  · have ht : z.2 ∉ tsupport ψ := fun h => hz ⟨hx, h⟩
    rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, smul_zero]

/-- Smoothness inside the history gives the two joint integrability
conditions for compact time and space tests. -/
theorem compact_spacetime_test_of_continuous_interiorDerivative {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℝ → ℂ} {ψ : ℝ → ℝ} {g : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hSupport : tsupport ψ ⊆ Ioo s t)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hp : ContinuousOn (fun z : ℝ × ℝ => p z.2 z.1) (univ ×ˢ Ioo s t))
    (hq : ContinuousOn (fun z : ℝ × ℝ => q z.2 z.1) (univ ×ˢ Ioo s t))
    (hDerivative : ∀ x u, u ∈ Ioo s t → HasDerivAt (fun v => p v x) (q u x) u) :
    (∫ u in Ioo s t, deriv ψ u • (∫ x, p u x * g x)) =
      -(∫ u in Ioo s t, ψ u • (∫ x, q u x * g x)) := by
  have hCd := (contDiff_infty_iff_deriv.mp hψ).2.continuous
  have hCdCompact : HasCompactSupport (deriv ψ) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_subset
  exact compact_spacetime_test_of_interiorDerivative hst hψ hSupport hDerivative
    (integrable_history_profile_against_tests hCd hg hCdCompact hgc (tsupport_deriv_subset.trans hSupport) hp)
    (integrable_history_profile_against_tests hψ.continuous hg hψc hgc hSupport hq)

/-- A compact time test can be integrated on either history interval
once its support lies inside both. This permits passage to the limit of
the moving initial times on a fixed measure space. -/
theorem compact_time_test_on_commonSupport {s₁ t₁ s₂ t₂ : ℝ} {ψ : ℝ → ℝ} {P Q : ℝ → ℂ}
    (h₁ : tsupport ψ ⊆ Ioo s₁ t₁) (h₂ : tsupport ψ ⊆ Ioo s₂ t₂)
    (hTest : (∫ u in Ioo s₁ t₁, deriv ψ u • P u) = -(∫ u in Ioo s₁ t₁, ψ u • Q u)) :
    (∫ u in Ioo s₂ t₂, deriv ψ u • P u) = -(∫ u in Ioo s₂ t₂, ψ u • Q u) := by
  have hLeft {s t : ℝ} (h : tsupport ψ ⊆ Ioo s t) :
      (∫ u in Ioo s t, deriv ψ u • P u) = ∫ u, deriv ψ u • P u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [deriv_of_notMem_tsupport (fun hv => hu (h hv)), zero_smul]
  have hRight {s t : ℝ} (h : tsupport ψ ⊆ Ioo s t) :
      (∫ u in Ioo s t, ψ u • Q u) = ∫ u, ψ u • Q u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport (fun hv => hu (h hv)), zero_smul]
  rw [hLeft h₁, hRight h₁] at hTest
  rw [hLeft h₂, hRight h₂]
  exact hTest

end DropFormation.Manuscript.AppE.Lemma01PairInteriorTests
