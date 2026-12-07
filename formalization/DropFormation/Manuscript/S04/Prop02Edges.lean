import DropFormation.Manuscript.S04.Lemma01Decay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Characteristic and physical endpoint bounds for Proposition 4.2

The signed label velocity is a scalar dilation with an integrable
coefficient perturbation. On the physical endpoints the additional quotient
of the signed forcing is controlled before a first exit.
-/

noncomputable section

open MeasureTheory Set
open scoped Interval Topology

namespace DropFormation.Manuscript.S04.Prop02Edges

open Similarity

/-- The part of the signed label velocity present for the interior flow. -/
def transportVelocity (δ : ℝ) (hδ : 2 < δ) (p : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (responseRate δ + p r * (1 + responseModulation δ hδ x)) * x

private theorem abs_one_add_responseModulation_le (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    |1 + responseModulation δ hδ x| ≤ δ := by
  have hx := one_le_profile δ hδ x
  have hd : 0 < profile δ hδ x + (2 * δ - 1) := by linarith
  have hb := responseModulation_nonneg δ hδ x
  rw [abs_of_nonneg (by linarith)]
  have hle : responseModulation δ hδ x ≤ δ - 1 := by
    unfold responseModulation
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show 0 ≤ δ - 1 by linarith) (show 0 ≤ 2 * δ by linarith)]
  linarith

private theorem integral_exp_neg_mul_le_inv {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    (s : ℝ) : (∫ t in r..s, Real.exp (-μ * t)) ≤ μ⁻¹ := by
  have hExp : Continuous (fun t : ℝ => Real.exp (-μ * t)) := by fun_prop
  have hD (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-μ * x) / (-μ))
      (Real.exp (-μ * t)) t := by
    refine ((((hasDerivAt_id t).const_mul (-μ)).exp).div_const (-μ)).congr_deriv ?_
    simp [hμ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (hExp.intervalIntegrable r s)]
  have hp : Real.exp (-μ * r) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hr)
  have hx : 0 ≤ Real.exp (-μ * s) := Real.exp_nonneg _
  rw [div_neg, div_neg, ← one_div μ]
  apply (le_div_iff₀ hμ).mpr
  have hId : (- (Real.exp (-μ * s) / μ) - -(Real.exp (-μ * r) / μ)) * μ =
      Real.exp (-μ * r) - Real.exp (-μ * s) := by field_simp [hμ.ne']; ring
  rw [hId]
  linarith

/-- The perturbation in the logarithmic equation integrates to at most
`3δ/20` on each subinterval of the working interval. -/
theorem abs_integral_transport_perturbation_le {δ μ η r s : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20) (hr : 0 ≤ r)
    (hrs : r ≤ s) {p x : ℝ → ℝ} (hp : ContinuousOn p (Icc r s))
    (hx : ContinuousOn x (Icc r s))
    (hpη : ∀ t ∈ Icc r s, |p t| ≤ η * Real.exp (-μ * t)) :
    |∫ t in r..s, p t * (1 + responseModulation δ hδ (x t))| ≤ 3 * δ / 20 := by
  let q : ℝ → ℝ := fun t => p t * (1 + responseModulation δ hδ (x t))
  have hq : ContinuousOn q (Icc r s) := hp.mul
    (continuousOn_const.add ((continuous_responseModulation δ hδ).comp_continuousOn hx))
  have hExp : Continuous (fun t : ℝ => Real.exp (-μ * t)) := by fun_prop
  have hd : 0 ≤ δ := by linarith
  have hη₀ : 0 ≤ η := by
    have hh := (abs_nonneg (p r)).trans (hpη r ⟨le_rfl, hrs⟩)
    exact nonneg_of_mul_nonneg_left hh (Real.exp_pos _)
  have hpoint (t : ℝ) (ht : t ∈ Icc r s) : |q t| ≤ (δ * η) * Real.exp (-μ * t) := by
    dsimp only [q]
    rw [abs_mul]
    calc
      _ ≤ (η * Real.exp (-μ * t)) * δ :=
        mul_le_mul (hpη t ht) (abs_one_add_responseModulation_le δ hδ (x t))
          (abs_nonneg _) (mul_nonneg hη₀ (Real.exp_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∫ t in r..s, |q t| := intervalIntegral.abs_integral_le_integral_abs hrs
    _ ≤ ∫ t in r..s, (δ * η) * Real.exp (-μ * t) := by
      apply intervalIntegral.integral_mono_on hrs
        (hq.abs.intervalIntegrable_of_Icc hrs) ((hExp.const_mul _).intervalIntegrable r s)
      exact hpoint
    _ = (δ * η) * ∫ t in r..s, Real.exp (-μ * t) := intervalIntegral.integral_const_mul _ _
    _ ≤ (δ * η) * μ⁻¹ :=
      mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le_inv hμ hr s) (mul_nonneg hd hη₀)
    _ ≤ 3 * δ / 20 := by
      have hημ : η * μ⁻¹ ≤ 3 / 20 := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ hμ).2 (by linarith)
      calc
        _ = δ * (η * μ⁻¹) := by ring
        _ ≤ δ * (3 / 20) := mul_le_mul_of_nonneg_left hημ hd
        _ = _ := by ring

private theorem linear_characteristic_eq {q x : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (hq : Continuous q)
    (hx : ∀ t ∈ Icc r s, HasDerivAt x (q t * x t) t) :
    x s = Real.exp (∫ t in r..s, q t) * x r := by
  let A : ℝ → ℝ := fun t => ∫ u in r..t, q u
  have hzero (t : ℝ) (ht : t ∈ Icc r s) :
      HasDerivAt (fun z => Real.exp (-A z) * x z) 0 t := by
    have hA : HasDerivAt A (q t) t := intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable _ _) hq.aestronglyMeasurable.stronglyMeasurableAtFilter
      hq.continuousAt
    exact (hA.neg.exp.mul (hx t ht)).congr_deriv (by ring)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := s)
    (fun t ht => hzero t (by simpa [uIcc_of_le hrs] using ht))
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero] at hI
  have hE : Real.exp (-A s) * x s = x r := by
    have hAr : A r = 0 := intervalIntegral.integral_same
    rw [hAr, neg_zero, Real.exp_zero, one_mul] at hI
    linarith
  calc
    x s = (Real.exp (A s) * Real.exp (-A s)) * x s := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (A s) * x r := by rw [mul_assoc, hE]

private theorem abs_endpoint_eq_exp_integral {q x w : ℝ → ℝ} {γ r s : ℝ}
    (hrs : r ≤ s) (hxne : ∀ t ∈ Icc r s, x t ≠ 0)
    (hq : ContinuousOn q (Icc r s)) (hw : ContinuousOn w (Icc r s))
    (hxc : ContinuousOn x (Icc r s))
    (hx : ∀ t ∈ Ioo r s, HasDerivAt x ((γ + q t) * x t + w t) t) :
    |x s| = Real.exp (γ * (s - r) + (∫ t in r..s, q t) +
      (∫ t in r..s, w t / x t)) * |x r| := by
  let f : ℝ → ℝ := fun t => γ + q t + w t / x t
  have hDiv : ContinuousOn (fun t => w t / x t) (Icc r s) := hw.div hxc hxne
  have hf : ContinuousOn f (Icc r s) := (continuousOn_const.add hq).add hDiv
  have hd (t : ℝ) (ht : t ∈ Ioo r s) :
      HasDerivAt (fun u => Real.log (x u)) (f t) t := by
    have hxt := hxne t (Ioo_subset_Icc_self ht)
    refine ((Real.hasDerivAt_log hxt).comp t (hx t ht)).congr_deriv ?_
    change (x t)⁻¹ * ((γ + q t) * x t + w t) = γ + q t + w t / x t
    field_simp [hxt]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs
    (hxc.log hxne) hd (hf.intervalIntegrable_of_Icc hrs)
  have h₁ : IntervalIntegrable (fun _ : ℝ => γ) volume r s := intervalIntegrable_const
  have h₂ : IntervalIntegrable q volume r s := hq.intervalIntegrable_of_Icc hrs
  have h₃ : IntervalIntegrable (fun t => w t / x t) volume r s := hDiv.intervalIntegrable_of_Icc hrs
  dsimp only [f] at hI
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - r) γ] at hI
  rw [hI, Real.exp_sub, ← Real.log_abs (x s), ← Real.log_abs (x r),
    Real.exp_log (abs_pos.mpr (hxne s ⟨hrs, le_rfl⟩)),
    Real.exp_log (abs_pos.mpr (hxne r ⟨le_rfl, hrs⟩)),
    div_mul_cancel₀ _ (abs_ne_zero.mpr (hxne r ⟨le_rfl, hrs⟩))]

/-- The characteristic multiplier has the forward and backward bounds
from the time integral of the dilation perturbation. -/
theorem transport_characteristic_bounds {δ μ η r s : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20) (hr : 0 ≤ r) (hrs : r ≤ s)
    {p x : ℝ → ℝ} (hp : Continuous p) (hxc : Continuous x)
    (hpη : ∀ t ∈ Icc r s, |p t| ≤ η * Real.exp (-μ * t))
    (hx : ∀ t ∈ Icc r s, HasDerivAt x (transportVelocity δ hδ p t (x t)) t) :
    Real.exp (responseRate δ * (s - r) - 3 * δ / 20) * |x r| ≤ |x s| ∧
    |x s| ≤ Real.exp (responseRate δ * (s - r) + 3 * δ / 20) * |x r| ∧
    |x r| ≤ Real.exp (3 * δ / 20) * Real.exp (-responseRate δ * (s - r)) * |x s| := by
  let q (t : ℝ) : ℝ := p t * (1 + responseModulation δ hδ (x t))
  let c (t : ℝ) : ℝ := responseRate δ + q t
  have hq : Continuous q := hp.mul
    (continuous_const.add ((continuous_responseModulation δ hδ).comp hxc))
  have hc : Continuous c := continuous_const.add hq
  have heq := linear_characteristic_eq hrs hc (fun t ht => hx t ht)
  have hI : (∫ t in r..s, c t) = responseRate δ * (s - r) + ∫ t in r..s, q t := by
    dsimp only [c]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hq.intervalIntegrable r s),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - r) (responseRate δ)]
  have habs := abs_integral_transport_perturbation_le hδ hμ hη hr hrs hp.continuousOn
    hxc.continuousOn hpη
  change |∫ t in r..s, q t| ≤ 3 * δ / 20 at habs
  have heq' : |x s| = Real.exp (responseRate δ * (s - r) + ∫ t in r..s, q t) * |x r| := by
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _), hI]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hForward :
      Real.exp (responseRate δ * (s - r) - 3 * δ / 20) * |x r| ≤ |x s| := by
    rw [heq']
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  refine ⟨hForward, ?_, ?_⟩
  · rw [heq']
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  · let u : ℝ := responseRate δ * (s - r) - 3 * δ / 20
    have h := mul_le_mul_of_nonneg_left hForward (Real.exp_nonneg (-u))
    change Real.exp (-u) * (Real.exp u * |x r|) ≤ Real.exp (-u) * |x s| at h
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
    have hneg : -u = 3 * δ / 20 + -responseRate δ * (s - r) := by dsimp only [u]; ring
    simpa only [hneg, Real.exp_add] using h

/-- A strict improvement on every closed prefix excludes a first contact. -/
private theorem strict_bounds_of_prefix_improvement {x lower upper : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hl : ContinuousOn lower (Icc 0 T))
    (hu : ContinuousOn upper (Icc 0 T))
    (hl₀ : lower 0 < x 0) (hu₀ : x 0 < upper 0)
    (himprove : ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 t, lower r ≤ x r ∧ x r ≤ upper r) →
      lower t < x t ∧ x t < upper t) :
    ∀ t ∈ Icc 0 T, lower t < x t ∧ x t < upper t := by
  intro t ht
  by_contra! htBad
  let bad : Set ℝ := Icc 0 T ∩ ({v | x v ≤ lower v} ∪ {v | upper v ≤ x v})
  have hcompact : IsCompact bad := by
    let _ : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    let badOn : Set (Icc (0 : ℝ) T) := {v | x v ≤ lower v} ∪ {v | upper v ≤ x v}
    have hx' : Continuous (fun v : Icc (0 : ℝ) T => x v) := hx.domRestrict
    have hl' : Continuous (fun v : Icc (0 : ℝ) T => lower v) := hl.domRestrict
    have hu' : Continuous (fun v : Icc (0 : ℝ) T => upper v) := hu.domRestrict
    have hClosed : IsClosed badOn := (isClosed_le hx' hl').union (isClosed_le hu' hx')
    have hEq : (fun v : Icc (0 : ℝ) T => (v : ℝ)) '' badOn = bad := by
      ext v
      constructor
      · rintro ⟨u, huBad, rfl⟩
        exact ⟨u.2, huBad⟩
      · rintro ⟨hv, hvBad⟩
        exact ⟨⟨v, hv⟩, hvBad, rfl⟩
    rw [← hEq]
    exact hClosed.isCompact.image continuous_subtype_val
  have htFail : x t ≤ lower t ∨ upper t ≤ x t := by
    by_cases h : x t ≤ lower t
    · exact Or.inl h
    · exact Or.inr (htBad (lt_of_not_ge h))
  obtain ⟨v, hv, hvLeast⟩ := hcompact.exists_isLeast ⟨t, ht, htFail⟩
  obtain ⟨hvI, hvBad⟩ := hv
  have hvLower : lower v ≤ x v := by
    by_contra! hvFail
    have hIV := intermediate_value_Icc' hvI.1 (f := fun r => x r - lower r)
      ((hx.sub hl).mono (Icc_subset_Icc_right hvI.2))
    have hzero : (0 : ℝ) ∈ Icc (x v - lower v) (x 0 - lower 0) := by
      exact ⟨(sub_neg.mpr hvFail).le, (sub_pos.mpr hl₀).le⟩
    obtain ⟨u, huI, huEq⟩ := hIV hzero
    have huFail : u ∈ bad := ⟨⟨huI.1, huI.2.trans hvI.2⟩, Or.inl (sub_nonpos.mp huEq.le)⟩
    have huv : u = v := huI.2.antisymm (hvLeast huFail)
    subst u
    exact (sub_ne_zero.mpr (ne_of_lt hvFail)) huEq
  have hvUpper : x v ≤ upper v := by
    by_contra! hvFail
    have hIV := intermediate_value_Icc hvI.1 (f := fun r => x r - upper r)
      ((hx.sub hu).mono (Icc_subset_Icc_right hvI.2))
    have hzero : (0 : ℝ) ∈ Icc (x 0 - upper 0) (x v - upper v) := by
      exact ⟨(sub_neg.mpr hu₀).le, (sub_pos.mpr hvFail).le⟩
    obtain ⟨u, huI, huEq⟩ := hIV hzero
    have huFail : u ∈ bad := ⟨⟨huI.1, huI.2.trans hvI.2⟩, Or.inr (sub_nonneg.mp huEq.ge)⟩
    have huv : u = v := huI.2.antisymm (hvLeast huFail)
    subst u
    exact (sub_ne_zero.mpr (ne_of_gt hvFail)) huEq
  have hprefix (r : ℝ) (hr : r ∈ Icc 0 v) : lower r ≤ x r ∧ x r ≤ upper r := by
    rcases hr.2.eq_or_lt with rfl | hrlt
    · exact ⟨hvLower, hvUpper⟩
    · have hrNot : r ∉ bad := fun hrBad => hrlt.not_ge (hvLeast hrBad)
      exact ⟨le_of_not_gt (fun h => hrNot ⟨⟨hr.1, hr.2.trans hvI.2⟩, Or.inl h.le⟩),
        le_of_not_gt (fun h => hrNot ⟨⟨hr.1, hr.2.trans hvI.2⟩, Or.inr h.le⟩)⟩
  obtain ⟨hstrictL, hstrictU⟩ := himprove v hvI hprefix
  exact hvBad.elim hstrictL.not_ge hstrictU.not_ge

/-- The physical endpoint bounds use the workload `aW` on the provisional
range and close that range by strict improvement. -/
theorem physical_endpoint_bounds_on {δ μ η T Lh Lb aW : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20)
    (hLh : Real.exp (3 * δ / 20 + 1) ≤ Lh) (haW : aW < 1)
    {p x w : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 T)) (hxc : ContinuousOn x (Icc 0 T))
    (hwc : ContinuousOn w (Icc 0 T))
    (hInitialLo : Lh ≤ |x 0|) (hInitialHi : |x 0| ≤ Lb)
    (hpη : ∀ t ∈ Icc 0 T, |p t| ≤ η * Real.exp (-μ * t))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (transportVelocity δ hδ p t (x t) + w t) t)
    (hforcing : ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 t, 1 ≤ |x r| ∧
        |x r| ≤ Real.exp (responseRate δ * r + 3 * δ / 20 + 1) * Lb) →
      |∫ r in (0 : ℝ)..t, w r / x r| ≤ aW) :
    ∀ t ∈ Icc 0 T,
      Real.exp (responseRate δ * t - 3 * δ / 20 - aW) * Lh ≤ |x t| ∧
      |x t| ≤ Real.exp (responseRate δ * t + 3 * δ / 20 + aW) * Lb := by
  let a : ℝ := 3 * δ / 20
  let γ : ℝ := responseRate δ
  let lower (t : ℝ) := Real.exp (γ * t - a - 1) * Lh
  let upper (t : ℝ) := Real.exp (γ * t + a + 1) * Lb
  have hγ := responseRate_pos hδ
  have hLh₀ : 0 < Lh := (Real.exp_pos _).trans_le hLh
  have hLb₀ : 0 < Lb := hLh₀.trans_le (hInitialLo.trans hInitialHi)
  have ha : 0 < a := by dsimp only [a]; linarith
  have hl₁ (t : ℝ) (ht : 0 ≤ t) : 1 ≤ lower t := by
    unfold lower
    have h := mul_le_mul_of_nonneg_left hLh (Real.exp_nonneg (γ * t - a - 1))
    rw [← Real.exp_add] at h
    have hsum : γ * t - a - 1 + (a + 1) = γ * t := by ring
    rw [hsum] at h
    exact (Real.one_le_exp (mul_nonneg hγ.le ht)).trans h
  have hl₀ : lower 0 < |x 0| := by
    have hE : Real.exp (γ * 0 - a - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact (by simpa only [one_mul] using mul_lt_mul_of_pos_right hE hLh₀ :
      lower 0 < Lh).trans_le hInitialLo
  have hu₀ : |x 0| < upper 0 := by
    have hE : 1 < Real.exp (γ * 0 + a + 1) := Real.one_lt_exp_iff.mpr (by linarith)
    exact hInitialHi.trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hE hLb₀ : Lb < upper 0)
  have hImprove (t : ℝ) (ht : t ∈ Icc 0 T)
      (hprefix : ∀ r ∈ Icc 0 t, lower r ≤ |x r| ∧ |x r| ≤ upper r) :
      Real.exp (γ * t - a - aW) * Lh ≤ |x t| ∧
      |x t| ≤ Real.exp (γ * t + a + aW) * Lb := by
    have hsafe (r : ℝ) (hr : r ∈ Icc 0 t) : 1 ≤ |x r| ∧ |x r| ≤ upper r :=
      ⟨(hl₁ r hr.1).trans (hprefix r hr).1, (hprefix r hr).2⟩
    have hxne (r : ℝ) (hr : r ∈ Icc 0 t) : x r ≠ 0 := by
      have hh := (hsafe r hr).1
      intro H
      exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa only [H, abs_zero] using hh)
    have hwbound := hforcing t ht hsafe
    let q (r : ℝ) := p r * (1 + responseModulation δ hδ (x r))
    have hq : ContinuousOn q (Icc 0 T) := hp.mul
      (continuousOn_const.add ((continuous_responseModulation δ hδ).comp_continuousOn hxc))
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hqbound := abs_integral_transport_perturbation_le hδ hμ hη le_rfl ht.1
      (hp.mono hsub) (hxc.mono hsub) (fun r hr => hpη r (hsub hr))
    change |∫ r in (0 : ℝ)..t, q r| ≤ a at hqbound
    have hside := abs_endpoint_eq_exp_integral ht.1 hxne (hq.mono hsub) (hwc.mono hsub)
      (hxc.mono hsub) (fun r hr => hx r ⟨hr.1, hr.2.trans_le ht.2⟩)
    obtain ⟨hqL, hqU⟩ := abs_le.mp hqbound
    obtain ⟨hwL, hwU⟩ := abs_le.mp hwbound
    have hdec : γ * t - a - aW ≤ γ * (t - 0) + (∫ r in (0 : ℝ)..t, q r) +
        (∫ r in (0 : ℝ)..t, w r / x r) := by
      rw [sub_zero]
      linarith only [hqL, hwL]
    have hinc : γ * (t - 0) + (∫ r in (0 : ℝ)..t, q r) +
        (∫ r in (0 : ℝ)..t, w r / x r) ≤ γ * t + a + aW := by
      rw [sub_zero]
      linarith only [hqU, hwU]
    rw [hside]
    exact ⟨mul_le_mul (Real.exp_le_exp.mpr hdec) hInitialLo hLh₀.le (Real.exp_nonneg _),
      mul_le_mul (Real.exp_le_exp.mpr hinc) hInitialHi (abs_nonneg _) (Real.exp_nonneg _)⟩
  have hl : Continuous lower := by unfold lower; fun_prop
  have hu : Continuous upper := by unfold upper; fun_prop
  have hAll := strict_bounds_of_prefix_improvement hxc.abs hl.continuousOn hu.continuousOn hl₀ hu₀
    (T := T) (fun t ht hprefix => by
      obtain ⟨hlo, hhi⟩ := hImprove t ht hprefix
      have hE₁ : Real.exp (γ * t - a - 1) < Real.exp (γ * t - a - aW) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hE₂ : Real.exp (γ * t + a + aW) < Real.exp (γ * t + a + 1) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact ⟨(mul_lt_mul_of_pos_right hE₁ hLh₀).trans_le hlo,
        hhi.trans_lt (mul_lt_mul_of_pos_right hE₂ hLb₀)⟩)
  intro t ht
  exact hImprove t ht (fun r hr =>
    let ⟨hlo, hhi⟩ := hAll r ⟨hr.1, hr.2.trans ht.2⟩
    ⟨hlo.le, hhi.le⟩)

/-- The endpoint bounds for trajectories given by globally continuous functions. -/
theorem physical_endpoint_bounds {δ μ η T Lh Lb aW : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20)
    (hLh : Real.exp (3 * δ / 20 + 1) ≤ Lh) (haW : aW < 1)
    {p x w : ℝ → ℝ} (hp : Continuous p) (hxc : Continuous x) (hwc : Continuous w)
    (hInitialLo : Lh ≤ |x 0|) (hInitialHi : |x 0| ≤ Lb)
    (hpη : ∀ t ∈ Icc 0 T, |p t| ≤ η * Real.exp (-μ * t))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (transportVelocity δ hδ p t (x t) + w t) t)
    (hforcing : ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 t, 1 ≤ |x r| ∧
        |x r| ≤ Real.exp (responseRate δ * r + 3 * δ / 20 + 1) * Lb) →
      |∫ r in (0 : ℝ)..t, w r / x r| ≤ aW) :
    ∀ t ∈ Icc 0 T,
      Real.exp (responseRate δ * t - 3 * δ / 20 - aW) * Lh ≤ |x t| ∧
      |x t| ≤ Real.exp (responseRate δ * t + 3 * δ / 20 + aW) * Lb :=
  physical_endpoint_bounds_on hδ hμ hη hLh haW hp.continuousOn hxc.continuousOn hwc.continuousOn
    hInitialLo hInitialHi hpη (fun t ht => hx t (Ioo_subset_Icc_self ht)) hforcing

/-- The inner flow stays inside the physical edges. An inner characteristic
starting at either edge has at least the claimed signed-label magnitude. -/
theorem inner_flow_interval {γ a aW Lh r y : ℝ}
    (hLh : 0 < Lh) (haW : aW ≤ 1)
    (h₀ : |y| ≤ Real.exp (-2 * a - aW) * Lh)
    {x : ℝ}
    (hxLo : Real.exp (γ * r - a) * |y| ≤ |x|)
    (hxHi : |x| ≤ Real.exp (γ * r + a) * |y|) :
    |x| ≤ Real.exp (γ * r - a - aW) * Lh ∧
    (|y| = Real.exp (-2 * a - aW) * Lh →
      Real.exp (γ * r - 3 * a - 1) * Lh ≤ |x|) := by
  constructor
  · calc
      _ ≤ Real.exp (γ * r + a) * |y| := hxHi
      _ ≤ Real.exp (γ * r + a) * (Real.exp (-2 * a - aW) * Lh) :=
        mul_le_mul_of_nonneg_left h₀ (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · intro hy
    rw [hy, ← mul_assoc, ← Real.exp_add] at hxLo
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hLh.le).trans hxLo

private theorem positive_of_no_zero {x : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hx : ContinuousOn x (Icc 0 r)) (hx₀ : 0 < x 0)
    (hne : ∀ t ∈ Icc 0 r, x t ≠ 0) : 0 < x r := by
  by_contra! H
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hr hx ⟨H, hx₀.le⟩
  exact hne t ht heq

/-- The physical edge sign is preserved while its magnitude is bounded away
from zero. -/
theorem physical_edges_sign {left right : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hl : ContinuousOn left (Icc 0 r)) (hu : ContinuousOn right (Icc 0 r))
    (hleft0 : left 0 < 0) (hright0 : 0 < right 0)
    (hleft : ∀ t ∈ Icc 0 r, 0 < |left t|)
    (hright : ∀ t ∈ Icc 0 r, 0 < |right t|) :
    left r < 0 ∧ 0 < right r := by
  have hleft' : 0 < -left r :=
    positive_of_no_zero (x := fun t => -left t) (r := r) hr hl.neg (neg_pos.mpr hleft0)
      (fun t ht => neg_ne_zero.mpr (abs_pos.mp (hleft t ht)))
  exact ⟨neg_pos.mp hleft',
    positive_of_no_zero hr hu hright0 (fun t ht => abs_pos.mp (hright t ht))⟩

/-- The enlarged modulus bound for an inner characteristic places it in the
physical chart interval whenever both physical edges obey their lower bound. -/
theorem inner_flow_mem_chart {γ a aW Lh r x left right : ℝ}
    (hleft : left ≤ 0) (hright : 0 ≤ right)
    (hlo : Real.exp (γ * r - a - aW) * Lh ≤ |left|)
    (hhi : Real.exp (γ * r - a - aW) * Lh ≤ |right|)
    (hx : |x| ≤ Real.exp (γ * r - a - aW) * Lh) : x ∈ Icc left right := by
  rw [abs_of_nonpos hleft] at hlo
  rw [abs_of_nonneg hright] at hhi
  exact ⟨by linarith [neg_abs_le x], (le_abs_self x).trans (hx.trans hhi)⟩

/-- The inner flow image is an interval inside the physical chart, with the
edge lower bound used in the tail estimates. -/
theorem inner_flow_chart_image {γ a aW Lh r left right : ℝ} {X : ℝ → ℝ}
    (hLh : 0 < Lh) (haW : aW ≤ 1)
    (hleft : left ≤ 0) (hright : 0 ≤ right)
    (hlo : Real.exp (γ * r - a - aW) * Lh ≤ |left|)
    (hhi : Real.exp (γ * r - a - aW) * Lh ≤ |right|)
    (hCont : ContinuousOn X (Icc (-(Real.exp (-2 * a - aW) * Lh)) (Real.exp (-2 * a - aW) * Lh)))
    (hMono : MonotoneOn X (Icc (-(Real.exp (-2 * a - aW) * Lh)) (Real.exp (-2 * a - aW) * Lh)))
    (hTraj : ∀ y ∈ Icc (-(Real.exp (-2 * a - aW) * Lh)) (Real.exp (-2 * a - aW) * Lh),
      Real.exp (γ * r - a) * |y| ≤ |X y| ∧ |X y| ≤ Real.exp (γ * r + a) * |y|) :
    let L := Real.exp (-2 * a - aW) * Lh
    X '' Icc (-L) L = Icc (X (-L)) (X L) ∧
      X '' Icc (-L) L ⊆ Icc left right ∧
      Real.exp (γ * r - 3 * a - 1) * Lh ≤ |X (-L)| ∧
      Real.exp (γ * r - 3 * a - 1) * Lh ≤ |X L| := by
  intro L
  have hL : 0 ≤ L := mul_nonneg (Real.exp_nonneg _) hLh.le
  have hdom : -L ≤ L := by linarith
  have hBound (y : ℝ) (hy : y ∈ Icc (-L) L) :=
    inner_flow_interval (γ := γ) (a := a) (r := r) hLh haW (abs_le.mpr hy) (hTraj y hy).1 (hTraj y hy).2
  refine ⟨hCont.image_Icc_of_monotoneOn hdom hMono, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact inner_flow_mem_chart hleft hright hlo hhi (hBound y hy).1
  · exact (hBound (-L) ⟨le_rfl, hdom⟩).2 (by rw [abs_neg, abs_of_nonneg hL])
  · exact (hBound L ⟨hdom, le_rfl⟩).2 (abs_of_nonneg hL)

/-- The slope bounds and the chart's value at the centre control its size. -/
theorem abs_chart_le_of_slope
    {D : Set ℝ} {a₁ A₁ Λ : ℝ} {S S' : ℝ → ℝ}
    (hD : Convex ℝ D) (ha₁ : 0 < a₁) (hZero : 0 ∈ D) (hΛ : Λ ∈ D) (hS : S 0 = 0)
    (hDeriv : ∀ x ∈ D, HasDerivWithinAt S (S' x) D x)
    (hSlope : ∀ x ∈ D, a₁ ≤ S' x ∧ S' x ≤ A₁) :
    |S Λ| ≤ A₁ * |Λ| := by
  have hNorm (x : ℝ) (hx : x ∈ D) : ‖S' x‖ ≤ A₁ := by
    rw [Real.norm_eq_abs, abs_of_pos (ha₁.trans_le (hSlope x hx).1)]
    exact (hSlope x hx).2
  simpa only [hS, sub_zero, Real.norm_eq_abs] using
    hD.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hNorm hZero hΛ

/-- A time envelope for the forcing in the logarithm of the endpoint labels. -/
noncomputable def endpointForcingEnvelope (a₁ A₁ εM εW κ θ γ a Lb r : ℝ) : ℝ :=
  a₁⁻¹ * (εM * (1 + A₁) * Real.exp (-κ * r) +
    (2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ *
      Real.exp (-(κ - θ * γ) * r))

/-- The integral of the endpoint forcing envelope is the constant `a_W`. -/
noncomputable def endpointForcingBudget (a₁ A₁ εM εW κ θ γ a Lb : ℝ) : ℝ :=
  a₁⁻¹ * (εM * (1 + A₁) / κ +
    (2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ / (κ - θ * γ))

private theorem pow_bracket_le
    {θ γ a Lb r Λ : ℝ} (hθ : 0 ≤ θ) (hΛ : 1 ≤ |Λ|)
    (hUpper : |Λ| ≤ Real.exp (γ * r + a + 1) * Lb) :
    (1 + Λ ^ 2) ^ (θ / 2) ≤
      (2 : ℝ) ^ (θ / 2) * (Real.exp (a + 1) * Lb) ^ θ * Real.exp (θ * γ * r) := by
  have hLb : 0 < Lb := pos_of_mul_pos_right
    (lt_of_lt_of_le zero_lt_one (hΛ.trans hUpper)) (Real.exp_nonneg _)
  have hB : 0 ≤ Real.exp (a + 1) * Lb := by positivity
  have hLambdaSq : (1 : ℝ) ≤ |Λ| ^ 2 := by nlinarith [sq_nonneg (|Λ| - 1)]
  have hsquare : 1 + Λ ^ 2 ≤ 2 * |Λ| ^ 2 := by
    rw [sq_abs] at hLambdaSq ⊢
    linarith
  have hpow : (|Λ| ^ 2 : ℝ) ^ (θ / 2) = |Λ| ^ θ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg Λ)]
    congr 1
    ring
  have hsplit : Real.exp (γ * r + a + 1) * Lb =
      Real.exp (γ * r) * (Real.exp (a + 1) * Lb) := by
    rw [show γ * r + a + 1 = γ * r + (a + 1) by ring, Real.exp_add, mul_assoc]
  calc
    (1 + Λ ^ 2) ^ (θ / 2) ≤ (2 * |Λ| ^ 2) ^ (θ / 2) :=
      Real.rpow_le_rpow (by positivity) hsquare (by positivity)
    _ = (2 : ℝ) ^ (θ / 2) * |Λ| ^ θ := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), hpow]
    _ ≤ (2 : ℝ) ^ (θ / 2) * (Real.exp (γ * r + a + 1) * Lb) ^ θ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg Λ) hUpper hθ)
        (by positivity)
    _ = _ := by
      rw [hsplit, Real.mul_rpow (Real.exp_nonneg _) hB, ← Real.exp_mul]
      rw [show γ * r * θ = θ * γ * r by ring]
      ring

theorem abs_endpoint_forcing_div_le
    {a₁ A₁ εM εW κ α θ γ a Lb r Λ S dS W M₀ M₁ : ℝ}
    (ha₁ : 0 < a₁) (hεW : 0 ≤ εW) (hθ : 0 ≤ θ)
    (hΛ : 1 ≤ |Λ|) (hUpper : |Λ| ≤ Real.exp (γ * r + a + 1) * Lb)
    (hSlope : a₁ ≤ dS) (hChart : |S| ≤ A₁ * |Λ|)
    (hM : |M₀| + |M₁| ≤ εM * Real.exp (-κ * r))
    (hW : |W| ≤ εW * Real.exp (-κ * r) * |Λ| *
      (min |Λ| 1) ^ α * (1 + Λ ^ 2) ^ (θ / 2)) :
    |(W + M₀ + M₁ * S) / (dS * Λ)| ≤ endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb r := by
  have hΛpos : 0 < |Λ| := zero_lt_one.trans_le hΛ
  have hdS : 0 < dS := ha₁.trans_le hSlope
  have hM₀ : |M₀| ≤ εM * Real.exp (-κ * r) := by linarith [abs_nonneg M₁]
  have hM₁ : |M₁| ≤ εM * Real.exp (-κ * r) := by linarith [abs_nonneg M₀]
  have hεMexp : 0 ≤ εM * Real.exp (-κ * r) := (abs_nonneg M₀).trans hM₀
  let C := εM * (1 + A₁) * Real.exp (-κ * r) +
    (2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ * Real.exp (-(κ - θ * γ) * r)
  rw [min_eq_right hΛ, Real.one_rpow, mul_one] at hW
  have hW' : |W| ≤
      ((2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ *
        Real.exp (-(κ - θ * γ) * r)) * |Λ| := by
    refine hW.trans ((mul_le_mul_of_nonneg_left (pow_bracket_le hθ hΛ hUpper)
      (by positivity)).trans_eq ?_)
    rw [show -(κ - θ * γ) * r = -κ * r + θ * γ * r by ring, Real.exp_add (-κ * r) (θ * γ * r)]
    ring
  have hModulation : |M₀ + M₁ * S| ≤
      (εM * (1 + A₁) * Real.exp (-κ * r)) * |Λ| := by
    calc
      |M₀ + M₁ * S| ≤ |M₀| + |M₁ * S| := abs_add_le _ _
      _ ≤ εM * Real.exp (-κ * r) * |Λ| +
          (εM * Real.exp (-κ * r)) * (A₁ * |Λ|) := by
        rw [abs_mul]
        exact add_le_add
          (hM₀.trans (le_mul_of_one_le_right hεMexp hΛ))
          (mul_le_mul hM₁ hChart (abs_nonneg S) hεMexp)
      _ = _ := by ring
  have hNum : |W + M₀ + M₁ * S| ≤ C * |Λ| := by
    rw [add_assoc]
    calc
      |W + (M₀ + M₁ * S)| ≤ |W| + |M₀ + M₁ * S| := abs_add_le _ _
      _ ≤ ((2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ *
            Real.exp (-(κ - θ * γ) * r)) * |Λ| +
          (εM * (1 + A₁) * Real.exp (-κ * r)) * |Λ| := add_le_add hW' hModulation
      _ = C * |Λ| := by dsimp only [C]; ring
  have hC : 0 ≤ C := by
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hNum) hΛpos
  rw [abs_div, abs_mul, abs_of_pos hdS]
  calc
    |W + M₀ + M₁ * S| / (dS * |Λ|) ≤ C * |Λ| / (dS * |Λ|) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ = C / dS := by field_simp
    _ ≤ C / a₁ := div_le_div_of_nonneg_left hC ha₁ hSlope
    _ = endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb r := by
      rw [div_eq_inv_mul]
      rfl

theorem integrableOn_endpointForcingEnvelope
    {a₁ A₁ εM εW κ θ γ a Lb : ℝ} (hκ : 0 < κ) (hκθ : θ * γ < κ) :
    IntegrableOn (endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb) (Ioi (0 : ℝ)) := by
  have h₁ := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) 0).const_mul
    (εM * (1 + A₁))
  have h₂ := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hκθ)) 0).const_mul
    ((2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ)
  exact (h₁.add h₂).const_mul a₁⁻¹

theorem integral_endpointForcingEnvelope
    {a₁ A₁ εM εW κ θ γ a Lb : ℝ} (hκ : 0 < κ) (hκθ : θ * γ < κ) :
    (∫ r in Ioi (0 : ℝ), endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb r) =
      endpointForcingBudget a₁ A₁ εM εW κ θ γ a Lb := by
  let M := εM * (1 + A₁)
  let W := (2 : ℝ) ^ (θ / 2) * εW * (Real.exp (a + 1) * Lb) ^ θ
  have h₁ := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) (0 : ℝ)).const_mul M
  have h₂ := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hκθ)) (0 : ℝ)).const_mul W
  change (∫ r in Ioi (0 : ℝ), a₁⁻¹ * (M * Real.exp (-κ * r) +
    W * Real.exp (-(κ - θ * γ) * r))) = a₁⁻¹ * (M / κ + W / (κ - θ * γ))
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hκ), integral_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hκθ))]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  simp only [div_eq_mul_inv, one_mul]

theorem integral_abs_endpoint_forcing_le
    {a₁ A₁ εM εW κ θ γ a Lb t : ℝ} {g : ℝ → ℝ}
    (ha₁ : 0 < a₁) (hA₁ : 0 ≤ A₁) (hεM : 0 ≤ εM) (hεW : 0 ≤ εW) (hLb : 0 ≤ Lb)
    (hκ : 0 < κ) (hκθ : θ * γ < κ) (ht : 0 ≤ t)
    (hg : IntervalIntegrable g volume 0 t)
    (hbound : ∀ r ∈ Icc (0 : ℝ) t,
      |g r| ≤ endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb r) :
    (∫ r in (0 : ℝ)..t, |g r|) ≤ endpointForcingBudget a₁ A₁ εM εW κ θ γ a Lb := by
  have hEnv := integrableOn_endpointForcingEnvelope (a₁ := a₁) (A₁ := A₁) (εM := εM)
    (εW := εW) (a := a) (Lb := Lb) hκ hκθ
  have hsub : Ioc (0 : ℝ) t ⊆ Ioi 0 := fun _ h => h.1
  have hNonneg (r : ℝ) : 0 ≤ endpointForcingEnvelope a₁ A₁ εM εW κ θ γ a Lb r := by
    unfold endpointForcingEnvelope
    positivity
  rw [intervalIntegral.integral_of_le ht, ← integral_endpointForcingEnvelope hκ hκθ]
  exact (setIntegral_mono_on (hg.abs.1) (hEnv.mono_set hsub) measurableSet_Ioc
    (fun r hr => hbound r ⟨hr.1.le, hr.2⟩)).trans
      (setIntegral_mono_set hEnv (Filter.Eventually.of_forall hNonneg) (Filter.Eventually.of_forall hsub))

/-- The manuscript's endpoint forcing hypotheses supply the workload used
in the first-exit estimate. The chart and its derivative in this statement
are evaluated along the endpoint. -/
theorem physical_endpoint_bounds_of_forcing_on
    {δ μ η T Lh Lb a₁ A₁ εM εW κ α θ : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20)
    (hLh : Real.exp (3 * δ / 20 + 1) ≤ Lh)
    (ha₁ : 0 < a₁) (hA₁ : 0 ≤ A₁) (hεM : 0 ≤ εM) (hεW : 0 ≤ εW)
    (hθ : 0 ≤ θ) (hκθ : θ * responseRate δ < κ)
    {p x w chart chartDeriv W M₀ M₁ : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 T)) (hxc : ContinuousOn x (Icc 0 T))
    (hwc : ContinuousOn w (Icc 0 T))
    (hInitialLo : Lh ≤ |x 0|) (hInitialHi : |x 0| ≤ Lb)
    (hpη : ∀ t ∈ Icc 0 T, |p t| ≤ η * Real.exp (-μ * t))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (transportVelocity δ hδ p t (x t) + w t) t)
    (hWRelation : ∀ t ∈ Icc 0 T, w t = (W t + M₀ t + M₁ t * chart t) / chartDeriv t)
    (hSlope : ∀ t ∈ Icc 0 T, a₁ ≤ chartDeriv t)
    (hChart : ∀ t ∈ Icc 0 T, |chart t| ≤ A₁ * |x t|)
    (hM : ∀ t ∈ Icc 0 T, |M₀ t| + |M₁ t| ≤ εM * Real.exp (-κ * t))
    (hW : ∀ t ∈ Icc 0 T, |W t| ≤ εW * Real.exp (-κ * t) * |x t| *
      (min |x t| 1) ^ α * (1 + x t ^ 2) ^ (θ / 2)) :
    let aW := endpointForcingBudget a₁ A₁ εM εW κ θ (responseRate δ) (3 * δ / 20) Lb
    aW < 1 → ∀ t ∈ Icc 0 T,
      Real.exp (responseRate δ * t - 3 * δ / 20 - aW) * Lh ≤ |x t| ∧
      |x t| ≤ Real.exp (responseRate δ * t + 3 * δ / 20 + aW) * Lb := by
  intro aW haW
  have hLb : 0 ≤ Lb := (Real.exp_nonneg _).trans (hLh.trans (hInitialLo.trans hInitialHi))
  have hκ : 0 < κ := (mul_nonneg hθ (responseRate_pos hδ).le).trans_lt hκθ
  refine physical_endpoint_bounds_on hδ hμ hη hLh haW hp hxc hwc hInitialLo hInitialHi hpη hx ?_
  intro t ht hprefix
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hxne (r : ℝ) (hr : r ∈ Icc 0 t) : x r ≠ 0 :=
    abs_pos.mp (zero_lt_one.trans_le (hprefix r hr).1)
  have hInt : IntervalIntegrable (fun r => w r / x r) volume 0 t :=
    ((hwc.mono hsub).div (hxc.mono hsub) hxne).intervalIntegrable_of_Icc ht.1
  have hEnv (r : ℝ) (hr : r ∈ Icc 0 t) :
      |w r / x r| ≤ endpointForcingEnvelope a₁ A₁ εM εW κ θ
        (responseRate δ) (3 * δ / 20) Lb r := by
    have hrT := hsub hr
    rw [hWRelation r hrT, div_div]
    exact abs_endpoint_forcing_div_le ha₁ hεW hθ (hprefix r hr).1 (hprefix r hr).2
      (hSlope r hrT) (hChart r hrT) (hM r hrT) (hW r hrT)
  exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (integral_abs_endpoint_forcing_le ha₁ hA₁ hεM hεW hLb hκ hκθ ht.1 hInt hEnv)

/-- The forcing estimate for endpoint trajectories given by globally continuous functions. -/
theorem physical_endpoint_bounds_of_forcing
    {δ μ η T Lh Lb a₁ A₁ εM εW κ α θ : ℝ}
    (hδ : 2 < δ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20)
    (hLh : Real.exp (3 * δ / 20 + 1) ≤ Lh)
    (ha₁ : 0 < a₁) (hA₁ : 0 ≤ A₁) (hεM : 0 ≤ εM) (hεW : 0 ≤ εW)
    (hθ : 0 ≤ θ) (hκθ : θ * responseRate δ < κ)
    {p x w chart chartDeriv W M₀ M₁ : ℝ → ℝ}
    (hp : Continuous p) (hxc : Continuous x) (hwc : Continuous w)
    (hInitialLo : Lh ≤ |x 0|) (hInitialHi : |x 0| ≤ Lb)
    (hpη : ∀ t ∈ Icc 0 T, |p t| ≤ η * Real.exp (-μ * t))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (transportVelocity δ hδ p t (x t) + w t) t)
    (hWRelation : ∀ t ∈ Icc 0 T, w t = (W t + M₀ t + M₁ t * chart t) / chartDeriv t)
    (hSlope : ∀ t ∈ Icc 0 T, a₁ ≤ chartDeriv t)
    (hChart : ∀ t ∈ Icc 0 T, |chart t| ≤ A₁ * |x t|)
    (hM : ∀ t ∈ Icc 0 T, |M₀ t| + |M₁ t| ≤ εM * Real.exp (-κ * t))
    (hW : ∀ t ∈ Icc 0 T, |W t| ≤ εW * Real.exp (-κ * t) * |x t| *
      (min |x t| 1) ^ α * (1 + x t ^ 2) ^ (θ / 2)) :
    let aW := endpointForcingBudget a₁ A₁ εM εW κ θ (responseRate δ) (3 * δ / 20) Lb
    aW < 1 → ∀ t ∈ Icc 0 T,
      Real.exp (responseRate δ * t - 3 * δ / 20 - aW) * Lh ≤ |x t| ∧
      |x t| ≤ Real.exp (responseRate δ * t + 3 * δ / 20 + aW) * Lb :=
  physical_endpoint_bounds_of_forcing_on hδ hμ hη hLh ha₁ hA₁ hεM hεW hθ hκθ
    hp.continuousOn hxc.continuousOn hwc.continuousOn hInitialLo hInitialHi hpη
    (fun t ht => hx t (Ioo_subset_Icc_self ht)) hWRelation hSlope hChart hM hW

end DropFormation.Manuscript.S04.Prop02Edges
