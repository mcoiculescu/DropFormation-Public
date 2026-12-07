import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.S03.Prop01MomentFormula
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Parameter continuity in Proposition 3.1

After integration by parts, a parameter neighborhood with upper endpoint
\(d<3\) gives an integrable majorant proportional to \(x^{d-k-1}\).
-/

namespace DropFormation.Similarity

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def heightMomentIntegrand (k : ℕ) (δ x : ℝ) : ℝ :=
  heightCoordinate δ x * x ^ (-(k : ℝ) - 1)

/-- The positive-side moment, expressed in the height variable. -/
def heightMoment (k : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) * ∫ x in Ioi (1 : ℝ), heightMomentIntegrand k δ x

theorem half_moment_eq_heightMoment (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (hk : δ < (k : ℝ)) :
    (∫ y in Ioi (0 : ℝ), (profile δ hδ y ^ k)⁻¹) = heightMoment k δ :=
  half_moment_eq_integral_heightCoordinate δ hδ k hk

private theorem heightMomentIntegrand_le {δ d x : ℝ} {k : ℕ}
    (hδ : 2 < δ) (hδd : δ ≤ d) (hd : d < 3) (hx : 1 < x) :
    ‖heightMomentIntegrand k δ x‖ ≤ (6 : ℝ) ^ (d - 1 / 2) * x ^ (d - (k : ℝ) - 1) := by
  have hx0 : 0 < x := by linarith
  have hbase : 0 ≤ x + (2 * δ - 1) := by linarith
  have hbase' : x + (2 * δ - 1) ≤ 6 * x := by linarith
  have hα : 0 ≤ (2 * δ - 1) / 2 := by linarith
  have hpow :
      (x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) ≤ (6 * x) ^ (d - 1 / 2) :=
    (Real.rpow_le_rpow hbase hbase' hα).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hsq : Real.sqrt (x - 1) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hZ : heightCoordinate δ x ≤ (6 : ℝ) ^ (d - 1 / 2) * x ^ d := by
    unfold heightCoordinate
    calc
      _ ≤ x ^ (1 / 2 : ℝ) * (6 * x) ^ (d - 1 / 2) :=
        mul_le_mul hsq hpow (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hx0.le]
        rw [← mul_assoc, mul_comm (x ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add hx0]
        ring_nf
  have hpow₀ : 0 ≤ x ^ (-(k : ℝ) - 1) := Real.rpow_nonneg hx0.le _
  rw [heightMomentIntegrand, Real.norm_of_nonneg
    (mul_nonneg (heightCoordinate_nonneg hδ hx.le) hpow₀)]
  calc
    _ ≤ ((6 : ℝ) ^ (d - 1 / 2) * x ^ d) * x ^ (-(k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hZ hpow₀
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx0, show d + (-(k : ℝ) - 1) = d - (k : ℝ) - 1 by ring]

/-- The height expression for \(J_k\) is continuous at each admissible parameter. -/
theorem continuousAt_heightMoment {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : δ ∈ Ioo (2 : ℝ) 3) : ContinuousAt (heightMoment k) δ := by
  let d : ℝ := (δ + 3) / 2
  have hδ₁ : 2 < δ := hδ.1
  have hδ₂ : δ < 3 := hδ.2
  have hd : d < 3 := by dsimp [d]; linarith
  have hδd : δ < d := by dsimp [d]; linarith
  let bound := fun x : ℝ => (6 : ℝ) ^ (d - 1 / 2) * x ^ (d - (k : ℝ) - 1)
  have hbound : IntegrableOn bound (Ioi (1 : ℝ)) := by
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : d - (k : ℝ) - 1 < -1)
      zero_lt_one).const_mul _
  have hn : Ioo (2 : ℝ) d ∈ 𝓝 δ := Ioo_mem_nhds hδ₁ hδd
  unfold heightMoment
  apply ContinuousAt.const_mul
  apply continuousAt_of_dominated (bound := bound)
  · filter_upwards [hn] with δ' hδ'
    have hc := continuous_heightCoordinate hδ'.1
    exact (hc.continuousOn.mul (continuous_id.continuousOn.rpow_const
      (fun x hx ↦ Or.inl (ne_of_gt (zero_lt_one.trans hx))))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [hn] with δ' hδ'
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with x hx
    exact heightMomentIntegrand_le hδ'.1 hδ'.2.le hd hx
  · exact hbound
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with x hx
    unfold heightMomentIntegrand heightCoordinate
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
    apply ContinuousAt.rpow (continuousAt_const.add
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const))
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div_const 2)
    exact Or.inl (ne_of_gt (by change 0 < x + (2 * δ - 1); linarith [show 1 < x from hx]))

theorem continuousOn_heightMoment {k : ℕ} (hk : 3 ≤ k) :
    ContinuousOn (heightMoment k) (Ioo (2 : ℝ) 3) :=
  fun _ hδ ↦ (continuousAt_heightMoment hk hδ).continuousWithinAt

/-- The residual \(J_3-qJ_4\), with \(q=(2\delta-1)/(2(\delta-1))\). -/
def selectionResidual (δ : ℝ) : ℝ :=
  heightMoment 3 δ - ((2 * δ - 1) / (2 * (δ - 1))) * heightMoment 4 δ

theorem continuousOn_selectionResidual :
    ContinuousOn selectionResidual (Ioo (2 : ℝ) 3) := by
  intro δ hδ
  have hnum : ContinuousAt (fun t : ℝ ↦ 2 * t - 1) δ :=
    (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have hden : ContinuousAt (fun t : ℝ ↦ 2 * (t - 1)) δ :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  have hden₀ : 2 * (δ - 1) ≠ 0 := ne_of_gt (by linarith [hδ.1])
  exact ((continuousAt_heightMoment le_rfl hδ).sub
    ((hnum.div hden hden₀).mul (continuousAt_heightMoment (by decide) hδ))).continuousWithinAt

theorem full_moment_eq_two_mul_heightMoment (δ : ℝ) (hδ : 2 < δ) (k : ℕ)
    (hk : δ < (k : ℝ)) :
    (∫ y : ℝ, momentIntegrand δ hδ k y) = 2 * heightMoment k δ := by
  let f := momentIntegrand δ hδ k
  have heven : Function.Even f := by
    intro x
    simp only [f, momentIntegrand, profile_even δ hδ x]
  have hAbs : (fun y : ℝ ↦ f |y|) = f := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy), heven y]
  calc
    _ = ∫ y : ℝ, f |y| := by rw [hAbs]
    _ = 2 * ∫ y in Ioi (0 : ℝ), f y := integral_comp_abs
    _ = _ := by rw [show (∫ y in Ioi (0 : ℝ), f y) = heightMoment k δ from
      half_moment_eq_heightMoment δ hδ k hk]

theorem heightMoment_pos (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (hk : δ < (k : ℝ)) :
    0 < heightMoment k δ := by
  have hpos : 0 < ∫ y : ℝ, momentIntegrand δ hδ k y :=
    integral_inv_profile_pow_pos δ hδ k hk
  rw [full_moment_eq_two_mul_heightMoment δ hδ k hk] at hpos
  linarith

/-- The ratio used to select the exponent is continuous on its finite-moment domain. -/
theorem continuousOn_momentRatio :
    ContinuousOn (fun δ ↦ heightMoment 3 δ / heightMoment 4 δ) (Ioo (2 : ℝ) 3) := by
  apply (continuousOn_heightMoment le_rfl).div (continuousOn_heightMoment (by decide : 3 ≤ 4))
  intro δ hδ
  exact (heightMoment_pos δ hδ.1 4 (by norm_num; linarith [hδ.2])).ne'

theorem isSelectedExponent_iff_selectionResidual_eq_zero {δ : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) :
    IsSelectedExponent δ hδ ↔ selectionResidual δ = 0 := by
  have hδ₃ : δ < ((3 : ℕ) : ℝ) := by exact_mod_cast hδ'
  have hδ₄ : δ < ((4 : ℕ) : ℝ) := by norm_num; linarith
  have hI3 : Integrable (momentIntegrand δ hδ 3) :=
    (integrable_inv_profile_pow_iff δ hδ 3).mpr hδ₃
  have hI4 : Integrable (momentIntegrand δ hδ 4) :=
    (integrable_inv_profile_pow_iff δ hδ 4).mpr hδ₄
  have hfull3 := full_moment_eq_two_mul_heightMoment δ hδ 3 hδ₃
  have hfull4 := full_moment_eq_two_mul_heightMoment δ hδ 4 hδ₄
  have hpos : 0 < ∫ y : ℝ, momentIntegrand δ hδ 4 y :=
    integral_inv_profile_pow_pos δ hδ 4 hδ₄
  unfold IsSelectedExponent selectionResidual
  simp only [hδ', hI3, hI4, true_and]
  rw [div_eq_iff hpos.ne', hfull3, hfull4, sub_eq_zero]
  constructor <;> intro h <;> linarith only [h]

/-- Strict opposite residual signs on an admissible interval give a selected exponent. -/
theorem exists_selectedExponent_of_signs {a b : ℝ} (ha : 2 < a) (hb : b < 3)
    (hab : a ≤ b) (hneg : selectionResidual a < 0) (hpos : 0 < selectionResidual b) :
    ∃ δ ∈ Ioo a b, ∃ hδ : 2 < δ, IsSelectedExponent δ hδ := by
  have hc : ContinuousOn selectionResidual (Icc a b) :=
    continuousOn_selectionResidual.mono (fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩)
  obtain ⟨δ, hδ, hzero⟩ := intermediate_value_Icc hab hc ⟨hneg.le, hpos.le⟩
  have hleft : a < δ := hδ.1.lt_of_ne (by rintro rfl; exact hneg.ne hzero)
  have hright : δ < b := hδ.2.lt_of_ne (by rintro rfl; exact hpos.ne' hzero)
  have hδ' : 2 < δ := ha.trans hleft
  exact ⟨δ, ⟨hleft, hright⟩, hδ',
    (isSelectedExponent_iff_selectionResidual_eq_zero hδ' (hright.trans hb)).mpr hzero⟩

end

end DropFormation.Similarity
