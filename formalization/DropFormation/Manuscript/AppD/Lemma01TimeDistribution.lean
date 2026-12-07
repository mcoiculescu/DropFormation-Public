import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Scalar time traces in Lemma D.1

A continuous representative with an integrable distributional time derivative
satisfies the time-integral identity at each point of the closed interval.
-/

set_option autoImplicit false

open Function Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01TimeDistribution

private theorem exists_compact_primitive {s t : ℝ} (hst : s < t) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioo s t)
    (hzero : ∫ x, f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo s t ∧
      deriv F = f := by
  let K := insert ((s + t) / 2) (tsupport f)
  have hK : IsCompact K := (show IsCompact (tsupport f) from hfc).insert _
  have hKi : K ⊆ Ioo s t := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ⟨by linarith, by linarith⟩
    · exact hfs hx
  obtain ⟨a, haK, ha⟩ := hK.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨b, hbK, hb⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have ha' := (hKi haK).1
  have hb' := (hKi hbK).2
  have hsub : tsupport f ⊆ Icc a b := by
    intro x hx
    exact ⟨ha (mem_insert_of_mem _ hx), hb (mem_insert_of_mem _ hx)⟩
  let F : ℝ → ℝ := fun y => ∫ x in s..y, f x
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt
  have hd : deriv F = f := funext fun x => (hF x).deriv
  have hFsm : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hF x).differentiableAt, hd.symm ▸ hf⟩
  have hleft (x : ℝ) (hx : x < a) : F x = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hyt
    have hy' : y ≤ max s x := (uIoc_subset_uIcc hy).2
    exact (not_le_of_gt (hy'.trans_lt (max_lt ha' hx))) (hsub hyt).1
  have hright (x : ℝ) (hx : b < x) : F x = 0 := by
    rw [show F x = ∫ y in s..x, f y from rfl,
      intervalIntegral.integral_of_le ((hKi hbK).1.trans hx).le]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_), hzero]
    apply image_eq_zero_of_notMem_tsupport
    intro hyt
    exact hy ⟨ha'.trans_le (hsub hyt).1, (hsub hyt).2.trans hx.le⟩
  have hFsub : tsupport F ⊆ Icc a b := closure_minimal (fun x hx => by
    have hne := mem_support.mp hx
    exact ⟨le_of_not_gt fun h => hne (hleft x h), le_of_not_gt fun h => hne (hright x h)⟩)
    isClosed_Icc
  exact ⟨F, hFsm, isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hFsub,
    hFsub.trans (Icc_subset_Ioo ha' hb'), hd⟩

private theorem integrable_mul_time_test {s t : ℝ} {ψ f : ℝ → ℝ}
    (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ Ioo s t) (hf : ContinuousOn f (Icc s t)) :
    Integrable (fun x => ψ x * f x) volume := by
  have hi : IntegrableOn (fun x => ψ x * f x) (Ioc s t) volume :=
    (hψ.continuousOn.mul hf).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (Ioo_subset_Ioc_self (hψs hx'))), zero_mul]

private theorem real_trace_of_distributional_derivative {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc s t)) (hq : IntervalIntegrable q volume s t)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
      (∫ u, deriv ψ u * p u) = -(∫ u, ψ u * q u)) :
    ∀ v ∈ Icc s t, p v = p s + ∫ u in s..v, q u := by
  rcases hst.lt_or_eq with hlt | rfl
  swap
  · intro v hv
    have hvs : v = s := le_antisymm hv.2 hv.1
    subst v
    simp
  let P : ℝ → ℝ := fun v => ∫ u in s..v, q u
  have hPac : AbsolutelyContinuousOnInterval P s t :=
    hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hP : ContinuousOn P (Icc s t) := by
    simpa only [uIcc_of_le hlt.le] using hPac.continuousOn
  have hPderiv : ∀ᵐ u, u ∈ uIcc s t → deriv P u = q u :=
    hq.ae_hasDerivAt_integral.mono fun _ hh hu => (hh hu s left_mem_uIcc).deriv
  have hz {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo s t) {u : ℝ} (hu : u ∉ Ioc s t) : f u = 0 :=
    image_eq_zero_of_notMem_tsupport fun hv => hu (Ioo_subset_Ioc_self (hf hv))
  have hzeroDeriv (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ Ioo s t) :
      ∫ x, deriv ψ x * (p x - P x) = 0 := by
    have hψd := (contDiff_infty_iff_deriv.mp hψ).2
    have hψds : tsupport (deriv ψ) ⊆ Ioo s t := tsupport_deriv_subset.trans hψs
    have hpInt := integrable_mul_time_test hψd.continuous hψds hp
    have hPInt := integrable_mul_time_test hψd.continuous hψds hP
    have hψac : AbsolutelyContinuousOnInterval ψ s t :=
      (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have hψs0 : ψ s = 0 := hz hψs (by simp)
    have hψt0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
      (lt_irrefl t) (hψs hx).2
    have hparts := hPac.integral_mul_deriv_eq_deriv_mul hψac
    simp only [hψs0, hψt0, mul_zero, sub_self, zero_sub] at hparts
    have hderiv_int : (∫ x in s..t, deriv P x * ψ x) = ∫ x in s..t, q x * ψ x :=
      intervalIntegral.integral_congr_ae (hPderiv.mono fun _ hh hx => by rw [hh (uIoc_subset_uIcc hx)])
    rw [hderiv_int] at hparts
    have hPfull : (∫ x in s..t, P x * deriv ψ x) = ∫ x, deriv ψ x * P x := by
      calc
        _ = ∫ x in s..t, deriv ψ x * P x := intervalIntegral.integral_congr fun x _ => mul_comm _ _
        _ = _ := by
          rw [intervalIntegral.integral_of_le hlt.le]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz hψds hx]
    have hqfull : (∫ x in s..t, q x * ψ x) = ∫ x, ψ x * q x := by
      calc
        _ = ∫ x in s..t, ψ x * q x := intervalIntegral.integral_congr fun x _ => mul_comm _ _
        _ = _ := by
          rw [intervalIntegral.integral_of_le hlt.le]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz hψs hx]
    have hparts' : (∫ x, deriv ψ x * P x) = -(∫ x, ψ x * q x) := by
      rw [← hPfull, ← hqfull, hparts]
    simp only [mul_sub]
    rw [integral_sub hpInt hPInt, hweak ψ hψ hψc hψs, hparts', sub_self]
  let D : ℝ → ℝ := fun x => p x - P x
  have hD : ContinuousOn D (Icc s t) := hp.sub hP
  let c := (s + t) / 2
  let bump : ContDiffBump c := ⟨(t - s) / 8, (t - s) / 4, by linarith, by linarith⟩
  let χ : ℝ → ℝ := bump.normed volume
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff_normed
  have hχc : HasCompactSupport χ := bump.hasCompactSupport_normed
  have hχs : tsupport χ ⊆ Ioo s t := by
    change tsupport (bump.normed volume) ⊆ Ioo s t
    rw [bump.tsupport_normed_eq]
    intro x hx
    have hx₀ : |x - c| ≤ bump.rOut := by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hx
    have hx' := abs_le.mp hx₀
    dsimp [bump, c] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hχone : ∫ x, χ x = 1 := bump.integral_normed
  let C := ∫ x, χ x * D x
  have hConst : ∀ᵐ x, x ∈ Ioo s t → D x - C = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((hD.mono Ioo_subset_Icc_self).sub continuousOn_const).locallyIntegrableOn measurableSet_Ioo
    intro ψ hψ hψc hψs
    let m := ∫ x, ψ x
    let f : ℝ → ℝ := fun x => ψ x - m * χ x
    have hf : ContDiff ℝ ∞ f := hψ.sub (contDiff_const.mul hχ)
    have hfc : HasCompactSupport f := hψc.sub (hχc.mul_left (f := fun _ => m))
    have hfs : tsupport f ⊆ Ioo s t :=
      (tsupport_binop_subset (· - ·) (sub_self 0) ψ (fun x => m * χ x)).trans
        (union_subset hψs (tsupport_mul_subset_right.trans hχs))
    have hfi : ∫ x, f x = 0 := by
      rw [show (fun x => f x) = (fun x => ψ x - m * χ x) from rfl,
        integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψc)
          (bump.integrable_normed.const_mul m), integral_const_mul, hχone, mul_one, sub_self]
    obtain ⟨F, hF, hFc, hFs, hFd⟩ := exists_compact_primitive hlt hf hfc hfs hfi
    have hzero := hzeroDeriv F hF hFc hFs
    rw [hFd] at hzero
    have hψD := integrable_mul_time_test hψ.continuous hψs hD
    have hχD := integrable_mul_time_test hχ.continuous hχs hD
    change (∫ x, f x * D x) = 0 at hzero
    simp only [f, sub_mul, mul_assoc] at hzero
    rw [integral_sub hψD (hχD.const_mul m), integral_const_mul] at hzero
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hψD ((hψ.continuous.integrable_of_hasCompactSupport hψc).mul_const C),
      integral_mul_const]
    exact hzero
  have hEq : D =ᵐ[volume.restrict (Icc s t)] fun _ => C := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (hConst.mono fun _ hh hx => sub_eq_zero.mp (hh hx))
  have htrace := Measure.eqOn_Icc_of_ae_eq volume hlt.ne hEq hD continuousOn_const
  have hs : D s = C := htrace (left_mem_Icc.mpr hlt.le)
  intro v hv
  have hV : D v = D s := (htrace hv).trans hs.symm
  simpa only [D, P, intervalIntegral.integral_same, sub_zero] using (sub_eq_iff_eq_add.mp hV)

private theorem integrable_test_smul {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume s t) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ Ioo s t) : Integrable (fun x => ψ x • f x) volume := by
  apply (hf.continuousOn_smul (uIcc_of_le hst ▸ hψ.continuousOn)).1.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (Ioo_subset_Ioc_self (hψs hx'))), zero_smul]

/-- Distributional differentiation on the open interval gives the integral identity
for a continuous trace, including both endpoints. -/
theorem trace_of_distributional_derivative {s t : ℝ} (hst : s ≤ t)
    {p q : ℝ → ℂ} (hp : ContinuousOn p (Icc s t)) (hq : IntervalIntegrable q volume s t)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
      (∫ u, deriv ψ u • p u) = -(∫ u, ψ u • q u)) :
    ∀ v ∈ Icc s t, p v = p s + ∫ u in s..v, q u := by
  have hpi : IntervalIntegrable p volume s t := hp.intervalIntegrable_of_Icc hst
  have project_identity (L : ℂ →L[ℝ] ℝ) :
      ∀ v ∈ Icc s t, L (p v) = L (p s) + ∫ u in s..v, L (q u) := by
    apply real_trace_of_distributional_derivative hst (L.continuous.comp_continuousOn hp)
      ⟨L.integrable_comp hq.1, L.integrable_comp hq.2⟩
    intro ψ hψ hψc hψs
    have hψd := (contDiff_infty_iff_deriv.mp hψ).2
    have hp' := integrable_test_smul hst hpi hψd.continuous (tsupport_deriv_subset.trans hψs)
    have hq' := integrable_test_smul hst hq hψ.continuous hψs
    have hh := congrArg L (hweak ψ hψ hψc hψs)
    rw [L.map_neg, ← L.integral_comp_comm hp', ← L.integral_comp_comm hq'] at hh
    simpa only [Function.comp_apply, L.map_smul, smul_eq_mul] using hh
  intro v hv
  have hqv := hq.mono_set (by rw [uIcc_of_le hv.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hv.2)
  have hproject (L : ℂ →L[ℝ] ℝ) : L (p v) = L (p s + ∫ u in s..v, q u) := by
    rw [L.map_add, ← L.intervalIntegral_comp_comm hqv]
    exact project_identity L v hv
  apply Complex.ext
  · exact hproject Complex.reCLM
  · exact hproject Complex.imCLM

end DropFormation.Manuscript.AppD.Lemma01TimeDistribution
