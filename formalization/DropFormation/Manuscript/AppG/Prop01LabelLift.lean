import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the Eulerian lift in Proposition G.1

The inverse-square height has an integrable singularity in the signed
label. Its convergence in `L¹` controls all interval primitives at once.
-/

namespace DropFormation.Manuscript.AppG.Prop01LabelLift

open Filter MeasureTheory Set
open scoped Topology

theorem integrableOn_abs_rpow {B r : ℝ} (hB : 0 ≤ B) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => |x| ^ r) (Icc (-B) B) := by
  have hPositive := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := B) hr
  have hNegative : IntervalIntegrable (fun x : ℝ => (-x) ^ r) volume 0 (-B) := by
    simpa only [neg_zero] using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hPositive
  have hPos := (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mp hPositive
  have hNeg := (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hB)).mp hNegative.symm
  have hPos' : IntegrableOn (fun x : ℝ => |x| ^ r) (Icc 0 B) :=
    hPos.congr_fun (fun x hx => by rw [abs_of_nonneg hx.1]) measurableSet_Icc
  have hNeg' : IntegrableOn (fun x : ℝ => |x| ^ r) (Icc (-B) 0) :=
    hNeg.congr_fun (fun x hx => by rw [abs_of_nonpos hx.2]) measurableSet_Icc
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hB) hB]
  exact hNeg'.union hPos'

theorem integrableOn_exterior_majorant {B c p : ℝ} (hB : 0 ≤ B) (hp : 2 < p) :
    IntegrableOn (fun x : ℝ => (c ^ 2)⁻¹ * |x| ^ (-2 / p)) (Icc (-B) B) := by
  have hp₀ : 0 < p := zero_lt_two.trans hp
  have hExponent : -1 < -2 / p := by
    apply (lt_div_iff₀ hp₀).mpr
    linarith
  exact (integrableOn_abs_rpow hB hExponent).const_mul _

/-- The Eulerian derivative of the lift at a height `H`. -/
noncomputable def liftDerivative (H : ℝ → ℝ) (x : ℝ) : ℝ := (H x ^ 2)⁻¹

private theorem liftDerivative_le_majorant {c p x : ℝ} {H : ℝ → ℝ}
    (hc : 0 < c) (hx : x ≠ 0) (h : c * |x| ^ (1 / p : ℝ) ≤ H x) :
    ‖liftDerivative H x‖ ≤ (c ^ 2)⁻¹ * |x| ^ (-2 / p) := by
  have hBase : 0 < |x| ^ (1 / p : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  have hHx : 0 < H x := (mul_pos hc hBase).trans_le h
  unfold liftDerivative
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_two (H x), ← Real.rpow_neg hHx.le]
  calc
    _ ≤ (c * |x| ^ (1 / p : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc hBase) h (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hc.le hBase.le, ← Real.rpow_mul (abs_nonneg x),
        Real.rpow_neg hc.le, Real.rpow_two]
      congr 2
      ring

private theorem ae_ne_zero_restrict (s : Set ℝ) : ∀ᵐ x ∂volume.restrict s, x ≠ (0 : ℝ) := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem liftDerivative_L1_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {H : ι → ℝ → ℝ} {Hlim : ℝ → ℝ} {B c p : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hp : 2 < p)
    (hH : ∀ᶠ t in l, AEMeasurable (H t) (volume.restrict (Icc (-B) B)))
    (hHlim : AEMeasurable Hlim (volume.restrict (Icc (-B) B)))
    (hLower : ∀ᶠ t in l, ∀ x ∈ Icc (-B) B, c * |x| ^ (1 / p : ℝ) ≤ H t x)
    (hLim : ∀ x ∈ Icc (-B) B, Tendsto (fun t => H t x) l (𝓝 (Hlim x))) :
    IntegrableOn (liftDerivative Hlim) (Icc (-B) B) ∧
      (∀ᶠ t in l, IntegrableOn (liftDerivative (H t)) (Icc (-B) B)) ∧
      Tendsto (fun t => ∫ x in Icc (-B) B, ‖liftDerivative (H t) x - liftDerivative Hlim x‖) l (𝓝 0) := by
  let I := Icc (-B) B
  let μ := volume.restrict I
  let M := fun x : ℝ => (c ^ 2)⁻¹ * |x| ^ (-2 / p)
  have hA : ∀ᵐ x ∂μ, x ∈ I ∧ x ≠ (0 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).and (ae_ne_zero_restrict I)
  have hHlimLower (x : ℝ) (hx : x ∈ I) : c * |x| ^ (1 / p : ℝ) ≤ Hlim x :=
    ge_of_tendsto (hLim x hx) (hLower.mono fun _ ht => ht x hx)
  have hM : Integrable M μ := integrableOn_exterior_majorant hB hp
  have hMeas {g : ℝ → ℝ} (hg : AEMeasurable g μ) : AEStronglyMeasurable (liftDerivative g) μ :=
    ((hg.pow_const (2 : ℕ)).inv).aestronglyMeasurable
  have hFlimBound : ∀ᵐ x ∂μ, ‖liftDerivative Hlim x‖ ≤ M x :=
    hA.mono fun x hx => liftDerivative_le_majorant hc hx.2 (hHlimLower x hx.1)
  have hFlimInt : Integrable (liftDerivative Hlim) μ := hM.mono' (hMeas hHlim) hFlimBound
  have hFBound : ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖liftDerivative (H t) x‖ ≤ M x :=
    hLower.mono fun _ ht => hA.mono fun _ hx => liftDerivative_le_majorant hc hx.2 (ht _ hx.1)
  have hFInt : ∀ᶠ t in l, Integrable (liftDerivative (H t)) μ := by
    filter_upwards [hFBound, hH] with t ht hm
    exact hM.mono' (hMeas hm) ht
  refine ⟨hFlimInt, hFInt, ?_⟩
  have hDiffMeas : ∀ᶠ t in l, AEStronglyMeasurable
      (fun x => ‖liftDerivative (H t) x - liftDerivative Hlim x‖) μ :=
    hH.mono fun _ ht => ((hMeas ht).sub (hMeas hHlim)).norm
  have hDiffBound : ∀ᶠ t in l, ∀ᵐ x ∂μ,
      ‖‖liftDerivative (H t) x - liftDerivative Hlim x‖‖ ≤ 2 * M x := by
    filter_upwards [hFBound] with t hBt
    filter_upwards [hBt, hFlimBound] with x ht hx
    rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ht hx)
  have hDiffLim : ∀ᵐ x ∂μ, Tendsto (fun t => ‖liftDerivative (H t) x - liftDerivative Hlim x‖) l (𝓝 0) := by
    filter_upwards [hA] with x hx
    have hHx : 0 < Hlim x := (mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr hx.2) _)).trans_le
      (hHlimLower x hx.1)
    have ht : Tendsto (fun t => liftDerivative (H t) x) l (𝓝 (liftDerivative Hlim x)) :=
      ((hLim x hx.1).pow 2).inv₀ (pow_ne_zero _ hHx.ne')
    have hz := ht.sub_const (liftDerivative Hlim x)
    rw [sub_self] at hz
    simpa only [norm_zero] using hz.norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * M x) hDiffMeas hDiffBound (hM.const_mul 2) hDiffLim

theorem interval_primitives_uniform {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {Flim : ℝ → ℝ}
    {A B : ℝ} (hF : ∀ᶠ t in l, IntegrableOn (F t) (Icc A B))
    (hFlim : IntegrableOn Flim (Icc A B))
    (hLim : Tendsto (fun t => ∫ x in Icc A B, ‖F t x - Flim x‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun t x => ∫ y in A..x, F t y) (fun x => ∫ y in A..x, Flim y) l (Icc A B) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hF, hLim.eventually_lt_const hε] with t ht hεt x hx
  have htInt := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
    (ht.mono_set (Icc_subset_Icc_right hx.2))
  have hFlimInt := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
    (hFlim.mono_set (Icc_subset_Icc_right hx.2))
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub htInt hFlimInt]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_).trans_lt hεt
  refine setIntegral_mono_set ((ht.sub hFlim).norm) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  rw [uIoc_of_le hx.1]
  exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)).eventuallyLE

theorem interval_primitive_lower_slope {F : ℝ → ℝ} {A B k : ℝ}
    (hF : IntegrableOn F (Icc A B)) (hlower : ∀ᵐ x ∂volume.restrict (Icc A B), k ≤ F x)
    {x y : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : x ≤ y) :
    k * (y - x) ≤ (∫ u in A..y, F u) - ∫ u in A..x, F u := by
  have hAx := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
    (hF.mono_set (Icc_subset_Icc_right hx.2))
  have hxyInt := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
    (hF.mono_set (Icc_subset_Icc hx.1 hy.2))
  have h := intervalIntegral.integral_mono_ae_restrict hxy intervalIntegrable_const hxyInt
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hy.2) hlower)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  linarith only [h, intervalIntegral.integral_add_adjacent_intervals hAx hxyInt]

theorem strictMonoOn_interval_primitive {F : ℝ → ℝ} {A B k : ℝ}
    (hF : IntegrableOn F (Icc A B)) (hk : 0 < k)
    (hlower : ∀ᵐ x ∂volume.restrict (Icc A B), k ≤ F x) :
    StrictMonoOn (fun x => ∫ u in A..x, F u) (Icc A B) := by
  intro x hx y hy hxy
  apply sub_pos.mp
  exact (mul_pos hk (sub_pos.mpr hxy)).trans_le (interval_primitive_lower_slope hF hlower hx hy hxy.le)

/-- Recover the additive constant of a lift from its fixed integral over
one label period. -/
noncomputable def liftWithPeriodIntegral (A B total : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (total - ∫ y in A..B, ∫ u in A..y, F u) / (B - A) + ∫ u in A..x, F u

theorem lift_eq_liftWithPeriodIntegral {F z : ℝ → ℝ} {A B total : ℝ} (hAB : A < B)
    (hF : IntegrableOn F (Icc A B))
    (hFTC : ∀ x ∈ Icc A B, z x = z A + ∫ u in A..x, F u)
    (hTotal : (∫ x in A..B, z x) = total) :
    EqOn z (liftWithPeriodIntegral A B total F) (Icc A B) := by
  have hF' : IntegrableOn F (uIcc A B) := by rwa [uIcc_of_le hAB.le]
  have hPInt : IntervalIntegrable (fun x => ∫ u in A..x, F u) volume A B :=
    (intervalIntegral.continuousOn_primitive_interval hF').intervalIntegrable
  have hEq : (∫ x in A..B, z x) = ∫ x in A..B, z A + ∫ u in A..x, F u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hAB.le]
    exact hFTC
  rw [intervalIntegral.integral_add intervalIntegrable_const hPInt, intervalIntegral.integral_const,
    smul_eq_mul] at hEq
  have hAnchor : (total - ∫ x in A..B, ∫ u in A..x, F u) / (B - A) = z A := by
    rw [← hTotal, hEq, add_sub_cancel_right, mul_div_cancel_left₀ _ (sub_pos.mpr hAB).ne']
  intro x hx
  unfold liftWithPeriodIntegral
  rw [hFTC x hx, hAnchor]

theorem liftWithPeriodIntegral_uniform {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {Flim : ℝ → ℝ}
    {A B total : ℝ} (hAB : A < B) (hF : ∀ᶠ t in l, IntegrableOn (F t) (Icc A B))
    (hFlim : IntegrableOn Flim (Icc A B))
    (hLim : Tendsto (fun t => ∫ x in Icc A B, ‖F t x - Flim x‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun t => liftWithPeriodIntegral A B total (F t))
      (liftWithPeriodIntegral A B total Flim) l (Icc A B) := by
  let P := fun (g : ℝ → ℝ) (x : ℝ) => ∫ y in A..x, g y
  let I := fun (g : ℝ → ℝ) => ∫ y in A..B, P g y
  have hP : TendstoUniformlyOn (fun t => P (F t)) (P Flim) l (Icc A B) :=
    interval_primitives_uniform hF hFlim hLim
  have hPIntegrable {g : ℝ → ℝ} (hg : IntegrableOn g (Icc A B)) : IntervalIntegrable (P g) volume A B := by
    have h := (intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := A) (b := B))
    rw [uIcc_of_le hAB.le] at h
    exact (h hg).intervalIntegrable_of_Icc hAB.le
  have hI : Tendsto (fun t => I (F t)) l (𝓝 (I Flim)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hLength := sub_pos.mpr hAB
    let e := (ε / 2) / (B - A)
    have he : 0 < e := div_pos (by linarith) hLength
    filter_upwards [hF, (Metric.tendstoUniformlyOn_iff.mp hP) e he] with t ht hεt
    change dist (∫ y in A..B, P (F t) y) (∫ y in A..B, P Flim y) < ε
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hPIntegrable ht) (hPIntegrable hFlim)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e) ?_).trans_lt ?_
    · intro x hx
      have hx' : x ∈ uIcc A B := uIoc_subset_uIcc hx
      rw [uIcc_of_le hAB.le] at hx'
      rw [← dist_eq_norm, dist_comm]
      exact (hεt x hx').le
    · rw [abs_of_pos hLength]
      change (ε / 2) / (B - A) * (B - A) < ε
      rw [div_mul_cancel₀ _ hLength.ne']
      linarith
  exact ((((hI.const_sub total).div_const (B - A)).tendstoUniformlyOn_const (Icc A B)).add hP)

theorem liftWithPeriodIntegral_lower_slope {F : ℝ → ℝ} {A B total k : ℝ}
    (hF : IntegrableOn F (Icc A B)) (hLower : ∀ᵐ x ∂volume.restrict (Icc A B), k ≤ F x)
    {x y : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : x ≤ y) :
    k * (y - x) ≤ liftWithPeriodIntegral A B total F y - liftWithPeriodIntegral A B total F x := by
  unfold liftWithPeriodIntegral
  linarith only [interval_primitive_lower_slope hF hLower hx hy hxy]

theorem height_lift_lower_slope {H : ℝ → ℝ} {A B total C : ℝ}
    (hF : IntegrableOn (liftDerivative H) (Icc A B))
    (hH : ∀ᵐ x ∂volume.restrict (Icc A B), 0 < H x ∧ H x ≤ C)
    {x y : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : x ≤ y) :
    (C ^ 2)⁻¹ * (y - x) ≤ liftWithPeriodIntegral A B total (liftDerivative H) y -
      liftWithPeriodIntegral A B total (liftDerivative H) x := by
  apply liftWithPeriodIntegral_lower_slope hF _ hx hy hxy
  filter_upwards [hH] with u hu
  exact inv_anti₀ (pow_pos hu.1 2) (pow_le_pow_left₀ hu.1.le hu.2 2)

end DropFormation.Manuscript.AppG.Prop01LabelLift
