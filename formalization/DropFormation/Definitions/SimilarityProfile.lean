import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The volume-label similarity profile

The implicit profile in the introduction and §3 is obtained by inverting its
defining coordinate on the half-line of normalized heights.
-/

namespace DropFormation
namespace Similarity

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The value of the coordinate on the nonnegative branch, with
the manuscript's constant \(c=2\delta-1\). -/
noncomputable def heightCoordinate (δ x : ℝ) : ℝ :=
  Real.sqrt (x - 1) * (x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)

theorem heightCoordinate_one (δ : ℝ) : heightCoordinate δ 1 = 0 := by
  simp [heightCoordinate]

theorem heightCoordinate_nonneg_wide {δ x : ℝ} (hδ : 1 < δ) (hx : 1 ≤ x) :
    0 ≤ heightCoordinate δ x := by
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)

theorem continuous_heightCoordinate_wide {δ : ℝ} (hδ : 1 < δ) :
    Continuous (heightCoordinate δ) := by
  unfold heightCoordinate
  exact ((continuous_id.sub continuous_const).sqrt).mul <|
    (Real.continuous_rpow_const (by linarith : 0 ≤ (2 * δ - 1) / 2)).comp
      (continuous_id.add continuous_const)

theorem strictMonoOn_heightCoordinate_wide {δ : ℝ} (hδ : 1 < δ) :
    StrictMonoOn (heightCoordinate δ) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : 1 ≤ x := hx
  have hsqrt : Real.sqrt (x - 1) < Real.sqrt (y - 1) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hbase : 0 < x + (2 * δ - 1) := by linarith
  have hpowlt : (x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) ≤
      (y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
    Real.rpow_le_rpow hbase.le (by linarith) (by linarith)
  unfold heightCoordinate
  calc
    _ ≤ Real.sqrt (x - 1) * (y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
      mul_le_mul_of_nonneg_left hpowlt (Real.sqrt_nonneg _)
    _ < _ := mul_lt_mul_of_pos_right hsqrt (Real.rpow_pos_of_pos (by linarith) _)

theorem exists_heightCoordinate_eq_wide {δ y : ℝ} (hδ : 1 < δ) (hy : 0 ≤ y) :
    ∃ x ∈ Ici 1, heightCoordinate δ x = y := by
  have hb : 1 ≤ 1 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  have hupper : y ≤ heightCoordinate δ (1 + y ^ 2) := by
    unfold heightCoordinate
    rw [show 1 + y ^ 2 - 1 = y ^ 2 by ring, Real.sqrt_sq hy]
    have hpow : 1 ≤ (1 + y ^ 2 + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg y]) (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hy
  have hinterval : y ∈ Icc (heightCoordinate δ 1) (heightCoordinate δ (1 + y ^ 2)) :=
    ⟨by simpa only [heightCoordinate_one] using hy, hupper⟩
  obtain ⟨x, hx, hxy⟩ :=
    intermediate_value_Icc hb (continuous_heightCoordinate_wide hδ).continuousOn hinterval
  exact ⟨x, hx.1, hxy⟩

/-- The coordinate identifies normalized heights with nonnegative labels. -/
noncomputable def heightCoordinateWideIso (δ : ℝ) (hδ : 1 < δ) :
    Ici (1 : ℝ) ≃o Ici (0 : ℝ) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono
      (fun x : Ici (1 : ℝ) => ⟨heightCoordinate δ x, heightCoordinate_nonneg_wide hδ x.property⟩)
      (fun x y hxy => strictMonoOn_heightCoordinate_wide hδ x.property y.property hxy))
    (by
      intro y
      obtain ⟨x, hx, hxy⟩ := exists_heightCoordinate_eq_wide hδ y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

/-- The profile \(f_\delta\) on the full line, even in the volume label. -/
noncomputable def wideProfile (δ : ℝ) (hδ : 1 < δ) (y : ℝ) : ℝ :=
  ((heightCoordinateWideIso δ hδ).symm ⟨|y|, abs_nonneg y⟩ : Ici (1 : ℝ)).val

theorem one_le_wideProfile (δ : ℝ) (hδ : 1 < δ) (y : ℝ) :
    1 ≤ wideProfile δ hδ y :=
  ((heightCoordinateWideIso δ hδ).symm ⟨|y|, abs_nonneg y⟩).property

theorem heightCoordinate_wideProfile (δ : ℝ) (hδ : 1 < δ) (y : ℝ) :
    heightCoordinate δ (wideProfile δ hδ y) = |y| :=
  congrArg Subtype.val ((heightCoordinateWideIso δ hδ).apply_symm_apply ⟨|y|, abs_nonneg y⟩)

theorem eq_wideProfile_of_heightCoordinate_eq {δ x y : ℝ} (hδ : 1 < δ) (hx : 1 ≤ x)
    (hxy : heightCoordinate δ x = |y|) : x = wideProfile δ hδ y :=
  (strictMonoOn_heightCoordinate_wide hδ).injOn hx (one_le_wideProfile δ hδ y)
    (hxy.trans (heightCoordinate_wideProfile δ hδ y).symm)

theorem wideProfile_zero (δ : ℝ) (hδ : 1 < δ) : wideProfile δ hδ 0 = 1 := by
  symm
  apply eq_wideProfile_of_heightCoordinate_eq hδ le_rfl
  simp [heightCoordinate_one]

theorem wideProfile_even (δ : ℝ) (hδ : 1 < δ) : Function.Even (wideProfile δ hδ) := by
  intro y
  apply eq_wideProfile_of_heightCoordinate_eq hδ (one_le_wideProfile δ hδ (-y))
  rw [heightCoordinate_wideProfile, abs_neg]

theorem continuous_wideProfile (δ : ℝ) (hδ : 1 < δ) : Continuous (wideProfile δ hδ) :=
  continuous_subtype_val.comp <|
    (heightCoordinateWideIso δ hδ).symm.continuous.comp <|
      continuous_abs.subtype_mk (fun y => abs_nonneg y)

theorem tendsto_wideProfile_atTop (δ : ℝ) (hδ : 1 < δ) :
    Tendsto (wideProfile δ hδ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨heightCoordinate δ (max 1 b), ?_⟩
  intro y hy
  have hb : 1 ≤ max 1 b := le_max_left _ _
  have hy₀ : 0 ≤ y := (heightCoordinate_nonneg_wide hδ hb).trans hy
  refine (le_max_right 1 b).trans ?_
  by_contra! h
  have hlt := strictMonoOn_heightCoordinate_wide hδ (one_le_wideProfile δ hδ y) hb h
  rw [heightCoordinate_wideProfile, abs_of_nonneg hy₀] at hlt
  exact (not_lt_of_ge hy) hlt

/-- The large-height asymptotic of the coordinate used in Proposition 3.1. -/
theorem heightCoordinate_isEquivalent_wide (δ : ℝ) (hδ : 1 < δ) :
    heightCoordinate δ ~[atTop] (fun x : ℝ => x ^ δ) := by
  let c : ℝ := 2 * δ - 1
  refine isEquivalent_iff_exists_eq_mul.mpr
    ⟨fun x : ℝ => Real.sqrt (1 - x⁻¹) * (1 + c * x⁻¹) ^ (c / 2), ?_, ?_⟩
  · have h₁ : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
          tendsto_inv_atTop_zero)
    have h₂ : Tendsto (fun x : ℝ => 1 + c * x⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
          (tendsto_inv_atTop_zero.const_mul c))
    have h₁' := Real.continuous_sqrt.continuousAt.tendsto.comp h₁
    have h₂' :=
      (Real.continuousAt_rpow_const 1 (c / 2) (Or.inl one_ne_zero)).tendsto.comp h₂
    simpa only [Real.sqrt_one, Real.one_rpow, one_mul, Function.comp_def] using h₁'.mul h₂'
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx₀ : 0 < x := by linarith
    have h₁ : x - 1 = (1 - x⁻¹) * x := by
      field_simp
    have h₂ : x + c = (1 + c * x⁻¹) * x := by
      field_simp
    have h₁' : 0 ≤ 1 - x⁻¹ := by
      have h := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num)
        (show 0 < (1 : ℝ) by norm_num) (show 1 ≤ x by linarith)
      simpa only [one_div, inv_one, sub_nonneg] using h
    have h₂' : 0 ≤ 1 + c * x⁻¹ := by
      exact add_nonneg zero_le_one (mul_nonneg (by dsimp [c]; linarith) (inv_nonneg.mpr hx₀.le))
    have hexp : (1 / 2 : ℝ) + c / 2 = δ := by dsimp [c]; ring
    change Real.sqrt (x - 1) * (x + c) ^ (c / 2) =
      (Real.sqrt (1 - x⁻¹) * (1 + c * x⁻¹) ^ (c / 2)) * x ^ δ
    rw [h₁, h₂, Real.sqrt_eq_rpow, Real.mul_rpow h₁' hx₀.le,
      Real.mul_rpow h₂' hx₀.le, ← hexp, Real.rpow_add hx₀, Real.sqrt_eq_rpow]
    ring

/-- The profile grows as the inverse power of its coordinate on the positive half-line.
Evenness gives the corresponding negative-half-line asymptotic. -/
theorem wideProfile_isEquivalent (δ : ℝ) (hδ : 1 < δ) :
    wideProfile δ hδ ~[atTop] (fun y : ℝ => y ^ (1 / δ)) := by
  have h := (heightCoordinate_isEquivalent_wide δ hδ).comp_tendsto (tendsto_wideProfile_atTop δ hδ)
  have hy : (fun y : ℝ => y) ~[atTop] (fun y : ℝ => wideProfile δ hδ y ^ δ) := by
    refine h.congr_left ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (heightCoordinate_wideProfile δ hδ y).trans (abs_of_nonneg hy)
  have hpower := Asymptotics.IsEquivalent.rpow
    (fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_wideProfile δ hδ y)) δ) hy
    (r := 1 / δ)
  refine (hpower.congr_right ?_).symm
  refine Eventually.of_forall fun y => ?_
  change (wideProfile δ hδ y ^ δ) ^ (1 / δ) = wideProfile δ hδ y
  rw [← Real.rpow_mul (zero_le_one.trans (one_le_wideProfile δ hδ y))]
  rw [show δ * (1 / δ) = 1 by field_simp, Real.rpow_one]

/-- The moment integrand has the power-law tail used in Proposition 3.1. -/
theorem inv_wideProfile_pow_isEquivalent (δ : ℝ) (hδ : 1 < δ) (k : ℕ) :
    (fun y : ℝ => (wideProfile δ hδ y ^ k)⁻¹) ~[atTop] (fun y : ℝ => y ^ (-(k : ℝ) / δ)) := by
  have habs : wideProfile δ hδ ~[atTop] (fun y : ℝ => |y| ^ (1 / δ)) := by
    refine (wideProfile_isEquivalent δ hδ).congr_right ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [abs_of_nonneg hy]
  have hpow := Asymptotics.IsEquivalent.rpow
    (fun y => Real.rpow_nonneg (abs_nonneg y) (1 / δ)) habs (r := -(k : ℝ))
  refine (hpow.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun y => ?_
    change wideProfile δ hδ y ^ (-(k : ℝ)) = (wideProfile δ hδ y ^ k)⁻¹
    rw [Real.rpow_neg (zero_le_one.trans (one_le_wideProfile δ hδ y)), Real.rpow_natCast]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    change (|y| ^ (1 / δ : ℝ)) ^ (-(k : ℝ)) = y ^ (-(k : ℝ) / δ)
    rw [abs_of_nonneg hy, ← Real.rpow_mul hy]
    congr 1
    ring

/-- The full-line moment of order \(k\) exists precisely when \(k>\delta\). -/
theorem integrable_inv_wideProfile_pow_iff (δ : ℝ) (hδ : 1 < δ) (k : ℕ) :
    Integrable (fun y : ℝ => (wideProfile δ hδ y ^ k)⁻¹) ↔ δ < (k : ℝ) := by
  let f := fun y : ℝ => (wideProfile δ hδ y ^ k)⁻¹
  have hfcont : Continuous f := ((continuous_wideProfile δ hδ).pow k).inv₀ (fun y =>
    (pow_pos (zero_lt_one.trans_le (one_le_wideProfile δ hδ y)) k).ne')
  have hsymm : norm ∘ f =ᵐ[volume] norm ∘ f ∘ Neg.neg := by
    refine Eventually.of_forall fun y => ?_
    simp only [Function.comp_apply, f, wideProfile_even δ hδ y]
  have hdecay := inv_wideProfile_pow_isEquivalent δ hδ k
  have hδpos : 0 < δ := by linarith
  have hexp : (-(k : ℝ) / δ < -1) ↔ δ < (k : ℝ) := by
    rw [div_lt_iff₀ hδpos]
    constructor <;> intro h <;> linarith
  refine ⟨fun hf => hexp.mp ?_, fun hk => ?_⟩
  · apply integrableAtFilter_rpow_atTop_iff.mp
    refine hdecay.symm.isBigO.integrableAtFilter ?_ (hf.integrableAtFilter atTop)
    have hc : ContinuousOn (fun y : ℝ => y ^ (-(k : ℝ) / δ)) (Ioi 1) :=
      continuous_id.continuousOn.rpow_const fun y hy =>
        Or.inl (zero_lt_one.trans (show 1 < y from hy)).ne'
    exact ⟨Ioi 1, Ioi_mem_atTop 1, hc.aestronglyMeasurable measurableSet_Ioi⟩
  · exact hfcont.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
      hsymm hdecay.isBigO (integrableAtFilter_rpow_atTop_iff.mpr (hexp.mpr hk))

theorem integral_inv_wideProfile_pow_pos (δ : ℝ) (hδ : 1 < δ) (k : ℕ) (hk : δ < (k : ℝ)) :
    0 < ∫ y : ℝ, (wideProfile δ hδ y ^ k)⁻¹ := by
  let f := fun y : ℝ => (wideProfile δ hδ y ^ k)⁻¹
  have hfpos (y : ℝ) : 0 < f y :=
    inv_pos.mpr (pow_pos (zero_lt_one.trans_le (one_le_wideProfile δ hδ y)) k)
  have hsup : Function.support f = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hfpos y).ne'
  apply (integral_pos_iff_support_of_nonneg (fun y => (hfpos y).le)
    ((integrable_inv_wideProfile_pow_iff δ hδ k).mpr hk)).mpr
  rw [hsup, Real.volume_univ]
  exact ENNReal.zero_lt_top

/- The introduction uses the restriction \(2<\delta\). The profile and its
coordinate on this range are the restrictions of the same maps. -/

theorem heightCoordinate_nonneg {δ x : ℝ} (hδ : 2 < δ) (hx : 1 ≤ x) :
    0 ≤ heightCoordinate δ x :=
  heightCoordinate_nonneg_wide (one_lt_two.trans hδ) hx

theorem continuous_heightCoordinate {δ : ℝ} (hδ : 2 < δ) :
    Continuous (heightCoordinate δ) :=
  continuous_heightCoordinate_wide (one_lt_two.trans hδ)

theorem strictMonoOn_heightCoordinate {δ : ℝ} (hδ : 2 < δ) :
    StrictMonoOn (heightCoordinate δ) (Ici 1) :=
  strictMonoOn_heightCoordinate_wide (one_lt_two.trans hδ)

theorem exists_heightCoordinate_eq {δ y : ℝ} (hδ : 2 < δ) (hy : 0 ≤ y) :
    ∃ x ∈ Ici 1, heightCoordinate δ x = y :=
  exists_heightCoordinate_eq_wide (one_lt_two.trans hδ) hy

/-- The coordinate on the exponent range used in the introduction. -/
noncomputable abbrev heightCoordinateIso (δ : ℝ) (hδ : 2 < δ) :
    Ici (1 : ℝ) ≃o Ici (0 : ℝ) :=
  heightCoordinateWideIso δ (one_lt_two.trans hδ)

/-- The profile on the exponent range used in the introduction. -/
noncomputable abbrev profile (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  wideProfile δ (one_lt_two.trans hδ) y

theorem one_le_profile (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    1 ≤ profile δ hδ y :=
  one_le_wideProfile δ (one_lt_two.trans hδ) y

theorem heightCoordinate_profile (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    heightCoordinate δ (profile δ hδ y) = |y| :=
  heightCoordinate_wideProfile δ (one_lt_two.trans hδ) y

theorem eq_profile_of_heightCoordinate_eq {δ x y : ℝ} (hδ : 2 < δ) (hx : 1 ≤ x)
    (hxy : heightCoordinate δ x = |y|) : x = profile δ hδ y :=
  eq_wideProfile_of_heightCoordinate_eq (one_lt_two.trans hδ) hx hxy

theorem profile_zero (δ : ℝ) (hδ : 2 < δ) : profile δ hδ 0 = 1 :=
  wideProfile_zero δ (one_lt_two.trans hδ)

theorem profile_even (δ : ℝ) (hδ : 2 < δ) : Function.Even (profile δ hδ) :=
  wideProfile_even δ (one_lt_two.trans hδ)

theorem continuous_profile (δ : ℝ) (hδ : 2 < δ) : Continuous (profile δ hδ) :=
  continuous_wideProfile δ (one_lt_two.trans hδ)

theorem tendsto_profile_atTop (δ : ℝ) (hδ : 2 < δ) :
    Tendsto (profile δ hδ) atTop atTop :=
  tendsto_wideProfile_atTop δ (one_lt_two.trans hδ)

theorem heightCoordinate_isEquivalent (δ : ℝ) (hδ : 2 < δ) :
    heightCoordinate δ ~[atTop] (fun x : ℝ => x ^ δ) :=
  heightCoordinate_isEquivalent_wide δ (one_lt_two.trans hδ)

theorem profile_isEquivalent (δ : ℝ) (hδ : 2 < δ) :
    profile δ hδ ~[atTop] (fun y : ℝ => y ^ (1 / δ)) :=
  wideProfile_isEquivalent δ (one_lt_two.trans hδ)

theorem inv_profile_pow_isEquivalent (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    (fun y : ℝ => (profile δ hδ y ^ k)⁻¹) ~[atTop] (fun y : ℝ => y ^ (-(k : ℝ) / δ)) :=
  inv_wideProfile_pow_isEquivalent δ (one_lt_two.trans hδ) k

theorem integrable_inv_profile_pow_iff (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    Integrable (fun y : ℝ => (profile δ hδ y ^ k)⁻¹) ↔ δ < (k : ℝ) :=
  integrable_inv_wideProfile_pow_iff δ (one_lt_two.trans hδ) k

theorem integral_inv_profile_pow_pos (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (hk : δ < (k : ℝ)) :
    0 < ∫ y : ℝ, (profile δ hδ y ^ k)⁻¹ :=
  integral_inv_wideProfile_pow_pos δ (one_lt_two.trans hδ) k hk

theorem hasDerivAt_heightCoordinate {δ x : ℝ} (hδ : 1 < δ) (hx : 1 < x) :
    HasDerivAt (heightCoordinate δ)
      (heightCoordinate δ x *
        (1 / (2 * (x - 1)) + (2 * δ - 1) / (2 * (x + (2 * δ - 1))))) x := by
  let c : ℝ := 2 * δ - 1
  have hx₁ : 0 < x - 1 := by linarith
  have hxc : 0 < x + c := by dsimp [c]; linarith
  have h₁ := ((hasDerivAt_id x).sub_const 1).rpow_const (p := 1 / 2) (Or.inl hx₁.ne')
  have h₂ := ((hasDerivAt_id x).add_const c).rpow_const (p := c / 2) (Or.inl hxc.ne')
  change HasDerivAt (fun y : ℝ => Real.sqrt (y - 1) * (y + c) ^ (c / 2))
    (Real.sqrt (x - 1) * (x + c) ^ (c / 2) *
      (1 / (2 * (x - 1)) + c / (2 * (x + c)))) x
  have hmul := h₁.mul h₂
  simp only [id_eq, one_mul] at hmul
  rw [Real.rpow_sub_one hx₁.ne', Real.rpow_sub_one hxc.ne'] at hmul
  simp only [Real.sqrt_eq_rpow]
  have hvalue :
      (1 / 2 : ℝ) * ((x - 1) ^ (1 / 2 : ℝ) / (x - 1)) * (x + c) ^ (c / 2) +
        (x - 1) ^ (1 / 2 : ℝ) * (c / 2 * ((x + c) ^ (c / 2) / (x + c))) =
      (x - 1) ^ (1 / 2 : ℝ) * (x + c) ^ (c / 2) *
        (1 / (2 * (x - 1)) + c / (2 * (x + c))) := by
    field_simp [hx₁.ne', hxc.ne']
  rwa [hvalue] at hmul

/-- The unforced normalized law of §3 after conjugation by the height coordinate. -/
theorem deriv_heightCoordinate_mul_particleLaw {q x : ℝ} (hq : 1 < q) (hx : 1 < x) :
    let δ : ℝ := 1 + 1 / (2 * (q - 1))
    deriv (heightCoordinate δ) x * ((q - 1) * x + 1 - q / x) =
      δ * (q - 1) * heightCoordinate δ x := by
  dsimp only
  set δ : ℝ := 1 + 1 / (2 * (q - 1)) with hδ
  have hq₀ : 0 < q - 1 := by linarith
  have hδ₀ : 1 < δ := lt_add_of_pos_right 1 (one_div_pos.mpr (by positivity))
  rw [(hasDerivAt_heightCoordinate hδ₀ hx).deriv]
  suffices h :
      (1 / (2 * (x - 1)) + (2 * δ - 1) / (2 * (x + (2 * δ - 1)))) *
        ((q - 1) * x + 1 - q / x) = δ * (q - 1) by
    rw [mul_assoc, h, mul_comm]
  let c : ℝ := 2 * δ - 1
  change (1 / (2 * (x - 1)) + c / (2 * (x + c))) * ((q - 1) * x + 1 - q / x) =
    δ * (q - 1)
  have hqc : c * (q - 1) = q := by
    rw [show c = 2 * (1 + 1 / (2 * (q - 1))) - 1 by rfl]
    field_simp
    ring
  have hc₀ : 0 < x + c := by dsimp [c]; linarith
  have hu :
      (q - 1) * x + 1 - q / x = (q - 1) * (x - 1) * (x + c) / x := by
    have hx₀ : x ≠ 0 := by positivity
    field_simp
    linear_combination -(x - 1) * hqc
  rw [hu]
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hx₁ : 0 < x - 1 := by linarith
  field_simp [hx₀.ne', hx₁.ne', hc₀.ne']
  dsimp [c]
  ring

end Similarity
end DropFormation
