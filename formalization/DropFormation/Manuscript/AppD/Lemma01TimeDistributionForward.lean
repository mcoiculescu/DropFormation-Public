import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The forward scalar time-trace identity in Lemma D.1

A time observable given by an interval primitive satisfies the distributional
time equation against each smooth test supported in the open interval.
-/

set_option autoImplicit false

open Function Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01TimeDistributionForward

private theorem integral_mul_time_test {s t : ℝ} (hst : s ≤ t) {ψ f : ℝ → ℝ}
    (hψs : tsupport ψ ⊆ Ioo s t) :
    (∫ u, ψ u * f u) = ∫ u in s..t, ψ u * f u := by
  rw [intervalIntegral.integral_of_le hst]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
    rw [image_eq_zero_of_notMem_tsupport (fun hv => hu (Ioo_subset_Ioc_self (hψs hv))), zero_mul]

private theorem real_distributional_derivative_of_trace {s t c : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℝ} (hq : IntervalIntegrable q volume s t)
    (hp : ∀ v ∈ Icc s t, p v = c + ∫ u in s..v, q u)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo s t) :
    (∫ u, deriv ψ u * p u) = -(∫ u, ψ u * q u) := by
  let P : ℝ → ℝ := fun v => c + ∫ u in s..v, q u
  have hc : AbsolutelyContinuousOnInterval (fun _ => c) s t :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  have hPac : AbsolutelyContinuousOnInterval P s t :=
    hc.add (hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hPderiv : ∀ᵐ u, u ∈ uIcc s t → deriv P u = q u :=
    hq.ae_hasDerivAt_integral.mono fun _ hh hu => ((hh hu s left_mem_uIcc).const_add c).deriv
  have hψac : AbsolutelyContinuousOnInterval ψ s t :=
    (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hψs0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun hs => (lt_irrefl s) (hψs hs).1
  have hψt0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun ht => (lt_irrefl t) (hψs ht).2
  have hparts := hPac.integral_mul_deriv_eq_deriv_mul hψac
  simp only [hψs0, hψt0, mul_zero, sub_self, zero_sub] at hparts
  have hderiv_int : (∫ u in s..t, deriv P u * ψ u) = ∫ u in s..t, ψ u * q u :=
    intervalIntegral.integral_congr_ae (hPderiv.mono fun _ hh hx => by
      rw [hh (uIoc_subset_uIcc hx), mul_comm])
  rw [hderiv_int] at hparts
  calc
    _ = ∫ u in s..t, deriv ψ u * p u :=
      integral_mul_time_test hst (tsupport_deriv_subset.trans hψs)
    _ = ∫ u in s..t, P u * deriv ψ u := intervalIntegral.integral_congr fun u hu => by
      have huv : u ∈ Icc s t := by simpa only [uIcc_of_le hst] using hu
      rw [hp u huv]
      exact mul_comm _ _
    _ = -(∫ u in s..t, ψ u * q u) := hparts
    _ = _ := by rw [← integral_mul_time_test hst hψs]

private theorem integrable_test_smul {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume s t) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ Ioo s t) : Integrable (fun x => ψ x • f x) volume := by
  apply (hf.continuousOn_smul (uIcc_of_le hst ▸ hψ.continuousOn)).1.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (Ioo_subset_Ioc_self (hψs hx'))), zero_smul]

/-- The trace of the time primitive obeys the compact-test distributional identity. -/
theorem distributional_derivative_of_trace {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℂ} {c : ℂ} (hq : IntervalIntegrable q volume s t)
    (hp : ∀ v ∈ Icc s t, p v = c + ∫ u in s..v, q u) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
      (∫ u, deriv ψ u • p u) = -(∫ u, ψ u • q u) := by
  intro ψ hψ _ hψs
  have hpcon : ContinuousOn p (Icc s t) := by
    have hprim : ContinuousOn (fun v => ∫ u in s..v, q u) (Icc s t) := by
      simpa only [uIcc_of_le hst] using intervalIntegral.continuousOn_primitive_interval' hq left_mem_uIcc
    exact (continuousOn_const.add hprim).congr hp
  have hpi : IntervalIntegrable p volume s t := hpcon.intervalIntegrable_of_Icc hst
  have hψd := (contDiff_infty_iff_deriv.mp hψ).2
  have hpInt := integrable_test_smul hst hpi hψd.continuous (tsupport_deriv_subset.trans hψs)
  have hqInt := integrable_test_smul hst hq hψ.continuous hψs
  have hproject (L : ℂ →L[ℝ] ℝ) :
      L (∫ u, deriv ψ u • p u) = L (-(∫ u, ψ u • q u)) := by
    have hqL : IntervalIntegrable (fun v => L (q v)) volume s t :=
      ⟨L.integrable_comp hq.1, L.integrable_comp hq.2⟩
    have hpL (v : ℝ) (hv : v ∈ Icc s t) : L (p v) = L c + ∫ u in s..v, L (q u) := by
      have hqv := hq.mono_set (by rw [uIcc_of_le hv.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hv.2)
      rw [hp v hv, L.map_add, ← L.intervalIntegral_comp_comm hqv]
    rw [L.map_neg, ← L.integral_comp_comm hpInt, ← L.integral_comp_comm hqInt]
    simpa only [L.map_smul, smul_eq_mul] using
      real_distributional_derivative_of_trace hst hqL hpL hψ hψs
  apply Complex.ext
  · exact hproject Complex.reCLM
  · exact hproject Complex.imCLM

end DropFormation.Manuscript.AppD.Lemma01TimeDistributionForward
